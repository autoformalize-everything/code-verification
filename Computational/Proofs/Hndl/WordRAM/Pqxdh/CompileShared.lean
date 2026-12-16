/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles

/-!
# Shared Word-RAM Compilation Sidecars for HNDL `KemIndCca` & `HkdfPrf` (`CompileShared`)

Untrusted, proof-side only (`std3` axioms only). Provides shared compilation bridges reused by
`CompileKemCca` and `CompileHkdfPrf`:

1. **`HSerIT` & `hndlHandlePC` `NatInvAt` / `< B` Touched Bounds (§1):**
   - `hndlDesSerOK_handleVR_at`, `hndlDesSerOKG_step_at`: `NatInvAt`-parameterized `DesSerOKV` /
     `DesSerOKG` for `DhRespSer.hndlHandlePC`.
   - `HSerIT`, `hserIT_ofNSerI`, `hserPrefixed_t`, `hserProd_t`, `hserBranch_t`, `hserListBase_t`,
     `dhSecretsSer_t`, `hndlKeyIndRSer_t`, `hwSer_block_spec_touched`, `hndlSerHaltT_spec`,
     `pairHndlSerSuf_suffix_spec_touched`, `hndlHandlePC_touched_where_at`, and one-shot
     `hndlStep_phaseOKG_and_touched_at`.
2. **Query Serializer Touched Bounds, `RedGenOK1HT`, & `HndlTightCert1 (2 ^ 27)` (§2):**
   - `pqKemCcaQuerySer_t`, `pqHkdfPrfQuerySer_t`, `pqKemCca_pqEMF_redGenOK1HT`,
     `pqHkdfPrf_pqEMF_redGenOK1HT`.
   - `natInitPC_phaseOK20_kem`, `natInitPC_phaseOK20_unit`, `hndlHandlePC_phaseOK20`,
     `natFinishPC_phaseOK20_bool`, and the unified `hndlTightCert1_of_ksb` certificate builder at
     `D_tight = 2 ^ 27`.
3. **Honest-Response Induction, Answer-Fit Bridges, `RAMWidthOK` Extraction, & `reSampR` Advantage
   Preservation (§3):**
   - `hndlHandleLoopHonestResp_of_inv`, `hndlHandleChainHonestResp_of_inv`.
   - `kemCcaAnsHonest_shortAnsAt`, `hkdfPrfAnsHonest_shortAnsAt`,
     `shortAnsAt_implies_kemCcaNativeAnsA`, `shortAnsAt_implies_hkdfPrfNativeAnsA`.
   - `hndlKeyIndRSer_time_le_tsMax`, `ramWidthOK_two_ramTimeMin_of_ctx`,
     `eval_reSampR_kemIndCca_eq`, and `eval_reSampR_hkdfPrf_eq`.
4. **Shared Oracle-Independent Phase, Loop, and Kernel-Simulation Helpers (§4):**
   - `ramWordWindow_{pos,ge64,ge8,le192}`, `inOK_of_le_nIO_hndl`, `boolLay_ndesSlopeTD_le`,
     `card_touched_le_of_lt`, `wireEval_wk1_loc`, `envGet_{zero,succ}_loc`,
     `mem_gsupp_dispatchKeyIndQ_ro`, `phaseOKG_mono_rel`.
   - `natFin_phaseOKG_bits_and_touched_at`, `hndlHp_step{0,1}_arith`,
     `compilePhase_hndlHandlePC_tS_eq`, `reSampR_handle_eq`, `queries_reSampR_parts`.
   - `evalDistEq_bind_right_of_support_loc`, `evalRAMPhase_withKindFuels_{init,handle}`,
     `runRAMHandleLoop_coup_byKind`, and `kernelSim1_of_arm1PhaseFacts`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer RAMBinOp
  RAMCfg RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  TransducerWireSpec ansBudgetSum evalRAMPhase natFieldBits packBits ramLoad ramRunPhase stepFuel
  wordsFor writeWords)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops Sig Ty pqAtomicOps
  pqAtomicSig pqKeyIndCodec bits)
open _root_.SignalPqxdh (Bytes CryptoWellFormedPrimitivesδ DRKey KeyIndQuery KeyIndResponse
  Primitives QueryBudget Setup kyberCtLen kyberPkLen primImpl primSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhAddrBudget primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfQuery KemCcaQuery KemIndCca KemIndCcaAdv
  hkdfPrfAnsBudget hkdfPrfExp hkdfPrfSpec instBitCodecHkdfPrfQuery instBitCodecHkdfPrfSigma
  instBitCodecKemCcaQuery instBitCodecKemCcaSigma kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_drKey_len_of_32
  encode_option_none_len encode_option_some_len primImpl_shortAnsAt shortAnsAt_sigmaCodec_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred BlobAt EnvFitsW FrameDiscipline
  FrameRepr Repr ValFitsW cellPtr gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer Safe SafeAll
  exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (NavIn navCode navFrom navFrom_append
  navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesPost DesPre InOK LayoutOK SerHaltPost
  desStore_facts det_post fits_mono loadCfg pairLoadCode pairLoadCode_exec pairLoadCode_safe
  ramLoad_eq regC regLen regOut regSt regT regX serPreCode serPreCode_exec serPreCode_safe
  stStoreCode stStoreCode_safe writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes wideBits wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK compKSB
  compKS_bounds_of_ksb compLen_pqECNatReSamp_le compLitW_le_two_size_nodes compLitW_reSampC
  compNodes_reSampC compOpW_reSampC compQueries_reSampC compReq_pqECNatReSamp_le_nodes
  compSamps_reSampC pqOpW1954 pqTightCompLen pqTightCompLen_reSampC wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (PhaseCodeNoQHM QuerySerNoQHM
  noQHM_natFinishPC noQHM_natInitPC noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (compilePhase_raw_pqEMF
  rawStats1_of_compileRedB)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 countHalt countMacro
  countQuery)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.QueryG (aEnc envHead envHead_cons qEnc qSeg1 regQ
  writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths QueriesArgIn
  RedQueriesArgIn ansBridgeReSamp decode_encode_of_retract queriesArgIn_reSampC querySerReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps
  natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (primOKCOnG_of_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT gen_of_asmOps_argOnHT
  phaseOKG_of_genOKCF pqCanonTSMax pqQuerySer_queryCodeOKArgOnHT querySerReSamp_t wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG nativeQueryCodeG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqChalAnsBudget pqxdhRAMTimeMin
  supportHonest)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.BitsWr (WrInv lenR_ne loopC_parts wrBlobOK wrConstOK
  wrConst_det wrInv_init)
open Computational.Proofs.WordRAM.Native.Code (loopC wrBlob wrBlob_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layMaxK layPhaseDesLen
  ndesPhaseCode ndesPhase_desOK ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPost WrPre)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len layW_bool
  layW_keyIndQ layW_unit natDesLen natFinishPC natFinishPC_size_wide natInitPC natInitPC_size_wide
  natSerHalt_spec NatSerHaltPre sp_boolSer sp_unitSer
  unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay boolSer idxFlatArm keyIndQLay
  keyIndQLay_layMaxK keyIndQLay_noList keyIndQLay_phaseDesLen_le unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer regQ_ge_13)
open Computational.Proofs.WordRAM.Native.SerI (NSerI NSerPre SerKeepN nwSerPost nwSerPost_facts
  nwSerPost_safe nwSerPre nwSerPre_facts nwSerPre_safe serKeepN_regFp_regQ wrConstSeq
  wrConstSeq_length wrPre_after_post wrPre_goto wrPre_mono)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched BlockTouched
  InstrTouchedBelow InstrsTouchedBelow TouchedBelow blockExitsTouched_of_blockSpec
  blockExitsTouched_seq_of_left repr_prod_bounds simple_blockExitsTouched simple_blockTouched
  touchedBelow_of_blockSpec)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (pqEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT detBT_ite_false detBT_ite_true
  detBT_loopK detBT_point detBT_seq detBT_straight detBT_vac navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT nserBase_t nserPrefixed_t
  wrBlob_blockTouched wrConstSeq_detBT wrConst_blockTouched wrConst_detBT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKV_touched_where
  desStore_prefix_spec_touched glue_suf_spec_touched ndesPhase_desOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (pairLoadCode_instrsTouchedBelow
  pairLoadCode_isSimpleAll ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT PqIfaceQuerySerT PrimOKCOnHT
  QueryCodeOKArgOnHT authPTagDomSer_t codeQueryN_haltTouched_at_suf pqBridge_desFOKNT_of_fits
  pqBridge_lenGuard_aGuardTagHT pqFlatSer_t pqQuerySer_serFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (HkdfPrfAnsHonest KemCcaAnsHonest hkdfPrfOracle
  pqHkdfPrfAnsBridge pqHkdfPrfIface pqHkdfPrfQuerySer pqKemCcaAnsBridge pqKemCcaIface
  pqKemCcaQuerySer pqChalAnsBudget_eq_hkdfPrf pqChalAnsBudget_eq_kemCca noQHM_pqHkdfPrfQuerySer
  noQHM_pqKemCcaQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (CanonHkdfPrfTag CanonKemCcaTag
  lawful_primHkdfPrf_domain lawful_primKemCca_domain pqECNatHkdfPrf pqECNatKemCca
  pqHkdfPrfW_ofQ_toQ pqHkdfPrfWireSecW pqKemCcaW_ofQ_toQ pqKemCcaWireSecW)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (HSerI HSerNoQHM HSerPre dhSecretsSer
  hndlHandlePC hndlHandlePC_size_wide hndlKeyIndRSer hndlKeyIndRSer_root_len_le
  hndlKeyIndRSer_time_le hndlSerHalt_spec hndlSerSuf hndlSerSuf_length hserBranch hserListBase
  hserPrefixed hserProd hwSerCode hwSerCode_length hwSer_block_spec kemInLay kemInLay_layMaxK
  kemInLay_noList kemInLay_phaseDesLen layW_kemIn listBaseBits listBaseBody listBaseBody_length
  listBaseCode listBaseLoopTime listBasePreBits noQHM_hndlHandlePC noQHM_hndlKeyIndRSer
  regLen_ge14 regOut_ne_lenR sp_hndlKeyIndRSer wrBlob_ok_keep_rI)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1 (HndlLinkGameCtx HndlRAMHandleChainHonestResp
  HndlRAMHandleLoopHonestResp HndlTightCert1)

/-! ## §1. `HSerIT` & `hndlHandlePC` `NatInvAt` + Touched Bounds -/

section HndlPhaseAt

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`NatInvAt`-parameterized `DesSerOKV` for `hndlHandlePC`** (exact mirror of
`PqPhaseCodecAt.natDesSerOK_handleVR_at`). -/
theorem hndlDesSerOK_handleVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : HSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) G := by
  set pc := hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst with hpcDef
  set P := phaseProg pc body with hPdef
  set lD := natDesLen enc hw LQ hLQ with hlD
  set oS := lD + 5 + lB + 7 with hoS
  have hWH : Fits w (Hm + tS) := hW.2
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hinv1 : HB ≤ snap.data.regs regHp := hinv.1
  have hinv2 : snap.data.regs regHp ≤ hp_cur := hinv.2.1
  have hinv3 : hp_cur ≤ Hm := hinv.2.2.1
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hload := ramLoad_eq w HB snap bs hin (fits_mono (by omega) hWH)
  set c0 := loadCfg w snap bs
  have h0 : BlockAt P 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (hndlSerSuf SR oS ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, hndlHandlePC, hlD, hoS, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := oS) (by simp [pairLoadCode, hoS])
  have hDes : Computational.Proofs.WordRAM.Compile.Phase.DesOK (spec := wireSpec I) w M enc P 0 lD
      HB tD Qt (fun bs' q' => bs' = bs ∧ q' = q) :=
    ndesPhase_desOK (spec := wireSpec I) LQ hLQ hnQ hw M P 0 HB tD
      (fun bs' q' => bs' = bs ∧ q' = q)
      (fun _ _ ⟨hb', hq'⟩ => ⟨hb' ▸ hq' ▸ hqEnc, hq' ▸ hqOK, hq' ▸ hqFit, hb' ▸ htD⟩) h0.left
  obtain ⟨gD, hD⟩ := hDes bs q ⟨rfl, rfl⟩
  have hDpre : DesPre w HB tD bs c0 :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv.1,
      fits_mono (by change snap.data.regs regHp + tD ≤ Hm + tS; omega) hWH⟩
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0)
      (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hG := straight_spec (spec := wireSpec I) w M P (stStoreCode FB) lD h1.left
  have hPre := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (o := 0) hD' (by simpa using hG)
    (fun c _ h _ hpost => by
      subst h
      exact stStoreCode_safe w FB _ (fits_mono (by omega) hFm))
  have hpc0 : c0.pc = 0 := ramLoad_pc hload
  obtain ⟨-, hPpost, -⟩ := det_post hPre hpc0 rfl
  obtain ⟨f1, f2, f3, f4, -, f6, f7, f8⟩ := desStore_facts w enc FB HB tD Qt q c0 hPpost (by omega)
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : c0.data.regs regSt = snap.data.regs regSt := rfl
  rw [hhp0] at f3 f4 f8; rw [hst0] at f6
  set c1 := execs (stStoreCode FB) (gD c0) with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w enc HB ((gD c0).data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w enc hagree (by omega) σ s _ hinv.2.2.2
  have hFP : FramePre w enc (.cons s (.cons q .nil) : Env [σ, Qt]) pc.offs HB pc.dst pc.room tB c1 := by
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons q .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons q .nil))
    rw [f1, f2]
    exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono (by omega) hFm,
      ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ σ s _ hs,
       Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w enc _ _ _ Qt q _ f7, trivial⟩⟩
  have hLBlk := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (lD + 5 + lB) h3.left
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ := hndlSerHalt_spec (spec := wireSpec I) hw M enc P oS HB Hm tS SR
    Pser (fun bs' u => bs' = SR.bits u) htS (fun _ _ => rfl) h4.left
  let FD : (Rt.denote × σ.denote) → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (.prod Rt σ) HB dst room tB c1 v c' ∧ G v
  have hSfx := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq
    (block_mono hLBlk (Pre' := fun c => ∃ v, FD v c)
      (fun c _ ⟨v, ⟨d1, d2, d3, d4, _⟩, _⟩ => by
        rw [f2] at d2 d3; rw [f1] at d1 d4
        have hpairBound : c.data.mem (FB + dst) + 2 ≤ c.data.regs regHp := d4.2.2.1
        exact pairLoadCode_safe w dst c (fits_mono (by omega) hFm)
          (by rw [d1]; exact fits_mono (by omega) hFm)
          (by rw [d1]; exact fits_mono (by omega) hFm))
      (fun _ _ _ _ _ h => h) le_rfl)
    hH
    (by
      rintro c - ⟨v, ⟨d1, d2, d3, d4, _⟩, hGv⟩ - -
      rw [f2] at d2 d3; rw [f1] at d4
      obtain ⟨g1, _, g3, -, g5⟩ := pairLoadCode_exec dst c
      exact ⟨v.1, hPG v hGv, ⟨by rw [g1, g3, g5, d1]; exact d4.2.2.2.1,
        by rw [g3]; omega, by rw [g3]; omega, hWH⟩⟩)
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, hndlHandlePC, hlD, stStoreCode]
  have hsl : pc.suf.length = 7 + (hndlSerSuf SR oS).length := by
    simp [hpcDef, hndlHandlePC, pairLoadCode, hoS, hndlSerSuf_length]; omega
  refine ⟨c0, tD + 5, 7 + tSH', hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by dsimp [pc, hndlHandlePC]; omega, ?_, hFP, ?_, ?_⟩
  · rw [hpl]; exact block_mono hPre (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hv hGv
    rw [hpl] at hpc
    have hv' : FrameDiscipline w enc (.prod Rt σ) HB dst room tB c1 v c' :=
      frameDiscipline_mono hv htm
    have ⟨d1, d2, d3, d4, _⟩ := hv'
    rw [f2] at d2 d3; rw [f1] at d4
    obtain ⟨g1, g2, g3, -, g5⟩ := pairLoadCode_exec dst c'
    have hSH : NatSerHaltPre w enc HB Hm tS Rt v.1 (execs (pairLoadCode dst) c') :=
      ⟨by rw [g1, g3, g5, d1]; exact d4.2.2.2.1, by rw [g3]; omega, by rw [g3]; omega, hWH⟩
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hGv⟩).2
    obtain ⟨o1, o2, o3, _, o5, o6, o7⟩ := hHpost v.1 (hPG v hGv) hSH
    refine ⟨⟨v, hv', hGv⟩, o2, o7, ?_, ?_⟩
    · dsimp only [pc, hndlHandlePC]; rw [o1]; exact hOut v hGv
    · simp only [NatInvAt, haltSnap]; rw [o3, g3, o5, g2, d1]
      exact ⟨by omega, by omega, hHm,
        Repr_stable w enc (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha), g5]) σ v.2 _ d4.2.2.2.2⟩

/-- **`NatInvAt`-parameterized `DesSerOKG` for `hndlHandlePC`** (exact mirror of
`PqPhaseCodecAt.natDesSerOKG_step_at`). -/
theorem hndlDesSerOKG_step_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : HSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKG I w M enc A (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) :=
  desSerOKG_of_V (hndlDesSerOK_handleVR_at hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD
    tS LQ hLQ hnQ SR body hlB (fun bs' r => dec bs' = rd r) Pser _ hPG hW hL hΔ hHm htS
    (fun v hv => hOut v.1 (hPG v hv)) snap s hinv bs hin hqEnc hqOK hqFit htD)

end HndlPhaseAt

/-! ### `HSerIT` Touched-Address Sidecar for `HSerI` & `hndlKeyIndRSer` -/

section HSerTouched

/-- Touched-address sidecar for an `HSerI` block (exact mirror of `Touched.Native.NSerIT`). -/
@[expose] def HSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : HSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool), BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (HSerPre w enc lenR hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem HSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : HSerI w enc lenR t π} (hT : HSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (HSerPre w enc lenR hb H R t v π acc (S0.bits v).length) g
      (WrPost w lenR acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

theorem hserIT_ofNSerI {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : NSerI w enc lenR t π} (hT : NSerIT S0) :
    HSerIT (HSerI.ofNSerI S0) := by
  intro ι spec _ _ M p o hb H R v acc hc
  exact (hT M p o hb H R v acc hc).mono (fun _ _ h => h.1) (fun _ _ _ => le_rfl)

private theorem hserPre_after_nav {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m : Nat} {c : RAMCfg numRegs}
    (hc : HSerPre w enc lenR hb H R t v π acc m c) :
    HSerPre w enc lenR hb H R t v π acc m (execs (navCode π) c) := by
  have h13 : 13 ≤ lenR.val := by omega
  have hnav := Computational.Proofs.WordRAM.Native.SerI.nserPre_after_nav h13 hc.1
  have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data π c hc.1.wrPre.one
  refine ⟨hnav.1, ?_⟩
  simp only [hd, RAMData.set, Function.update, show regOut ≠ rX by decide,
    show rC ≠ rX by decide, ↓reduceDIte, hc.2]

private theorem hserPre_after_post {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc new : List Bool} {m : Nat} {c c' : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (new.length + m) c) (hR : c.data.regs rR = R)
    (hH : H ≤ c.data.regs rC) (hIn : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hout : c.data.regs regOut = c.data.regs rC)
    (hq : WrPost w lenR acc new c c') :
    HSerPre w enc lenR hb H R t v π (acc ++ new) m c' := by
  have h13 : 13 ≤ lenR.val := by omega
  refine ⟨Computational.Proofs.WordRAM.Native.SerI.nserPre_after_post h13 hpre hR hH hIn hrep hq, ?_⟩
  rw [hq.2.2 regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (regOut_ne_lenR h14),
    hq.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm]
  exact hout

private theorem blockTouched_after_navHSer {S : Sig} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h14 : 14 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => HSerPre w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (HSerPre w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := HSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_safe w H hc.1.fitsH π _
      hc.1.wrPre.one (hc.1.root ▸ hc.1.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := HSerPre w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (Computational.Proofs.WordRAM.Compile.Touched.MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => navCode_instrsTouchedBelow π hc.1.wrPre.one (hc.1.root ▸ hc.1.navIn)
      (le_trans hc.1.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1
      have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data π c hc.1.wrPre.one
      exact ⟨⟨hserPre_after_nav h14 hc,
        by simp [hd, RAMData.set, Function.update, hc.1.root]⟩,
        by simp [hd, RAMData.set, Function.update]⟩)).toBlockTouched

theorem hserPrefixed_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val) (pre : List Bool)
    {A : HSerI w enc lenR t π} (hA : HSerIT A) :
    HSerIT (hserPrefixed h14 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  have h1' := h1.mono
    (Pre' := HSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.1.wrPre (by simp))
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact hserPre_after_post h14 (hlen ▸ hc'.1.wrPre) hc'.1.root hc'.1.hpLeC hc'.1.navIn
        hc'.1.repr hc'.2 hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem hserProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    {A : HSerI w enc lenR t (π ++ [false])} {B : HSerI w enc lenR u (π ++ [true])}
    (hA : HSerIT A) (hB : HSerIT B) :
    HSerIT (hserProd h14 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := HSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.1.repr
      exact ⟨⟨wrPre_mono hc'.1.wrPre (by simp), hc'.1.root, hc'.1.hpLeC,
        navIn_append _ _ _ _ false hc'.1.navIn (by simp; omega),
        by rw [navFrom_append]; simpa using hr1⟩, hc'.2⟩)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.1.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact hserPre_after_post h14 (hlen ▸ hc'.1.wrPre) hc'.1.root hc'.1.hpLeC
        (navIn_append _ _ _ _ true hc'.1.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hc'.2 hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem hserBranch_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h14 : 14 ≤ lenR.val)
    {A : HSerI w enc lenR t (π ++ [true])} {B : HSerI w enc lenR u (π ++ [true])}
    (hA : HSerIT A) (hB : HSerIT B) :
    HSerIT (hserBranch h14 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code)
      from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => HSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.1.repr.2.2.1
      have hHC := hc'.1.hpLeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      HSerPre w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      HSerPre w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨⟨hc'.1.wrPre.wpos, by simp [exec, hc'.1.wrPre.one],
      by simp [exec, hc'.1.wrPre.zero], by simp [exec, hc'.1.wrPre.wr],
      by simpa [exec] using hc'.1.wrPre.words, by simp [exec, hneL, hc'.1.wrPre.len],
      by simpa [exec] using hc'.1.wrPre.fit⟩,
      by simp [exec, hc'.1.root], by simpa [exec] using hc'.1.hpLeC,
      by simpa [exec] using hc'.1.navIn, by simpa [exec] using hc'.1.repr⟩,
      by simp [exec, RAMData.set, Function.update, show regOut ≠ rT by decide,
        show rC ≠ rT by decide, hc'.2]⟩,
      by simp [exec, hX]⟩
  cases v with
  | inl a =>
      let oA := o + ((navCode π).length + [RAMInstr.load rT rX].length) +
        (B.code (o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1)).length + 2
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p oA hb H R a acc hT
      have h2' := DetBT.len_eq h2 (A.code_length oA).symm
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => HSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.1.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.1.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.1.repr
          exact ⟨⟨wrPre_goto _ hc'.1.wrPre, hc'.1.root, hc'.1.hpLeC,
            navIn_append _ _ _ _ true hc'.1.navIn (by simp; omega),
            by rw [navFrom_append]; simpa using hr⟩, hc'.2⟩)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navHSer h14 hnav
        (DetBT.len_eq hLI (by simp [A.code_length, B.code_length])).toBlockExitsTouched
  | inr b =>
      let oB := o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1
      obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p oB hb H R b acc hE
      have h2' := DetBT.len_eq h2 (B.code_length oB).symm
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => HSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.1.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.1.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.1.repr
          exact ⟨⟨wrPre_goto _ hc'.1.wrPre, hc'.1.root, hc'.1.hpLeC,
            navIn_append _ _ _ _ true hc'.1.navIn (by simp; omega),
            by rw [navFrom_append]; simpa using hr⟩, hc'.2⟩)
        (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navHSer h14 hnav
        (DetBT.len_eq hLI (by simp [A.code_length, B.code_length])).toBlockExitsTouched

private def listCellPtr (m : Nat → Nat) (head : Nat) : Nat → Nat
  | 0 => head
  | k + 1 => m (listCellPtr m head k + 1)

private theorem listCellPtr_succ (m : Nat → Nat) (head k : Nat) :
    listCellPtr m head (k + 1) = m (listCellPtr m head k + 1) := rfl

private theorem listBasePreBits_app {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l₁ l₂ : List (S.den b)),
      listBasePreBits enc b (l₁ ++ l₂) = listBasePreBits enc b l₁ ++ listBasePreBits enc b l₂
  | [], _ => rfl
  | _ :: xs, l₂ => by simp [listBasePreBits, listBasePreBits_app enc b xs l₂, List.append_assoc]

private theorem listBaseBits_eq_pre_false {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) : ∀ (l : List (S.den b)),
      listBaseBits enc b l = listBasePreBits enc b l ++ [false]
  | [] => rfl
  | _ :: xs => by simp [listBaseBits, listBasePreBits, listBaseBits_eq_pre_false enc b xs]

private theorem listBaseBits_len_split {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) (l : List (S.den b)) (k : Nat) :
    (listBaseBits enc b l).length =
      (listBasePreBits enc b (l.take k)).length + (listBaseBits enc b (l.drop k)).length := by
  rw [listBaseBits_eq_pre_false, listBaseBits_eq_pre_false, ← List.length_append,
    ← List.append_assoc, ← listBasePreBits_app, List.take_append_drop]

private def ListBaseInvT {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (m0 : Nat → Nat) (r0 : Fin numRegs → Nat) (hb H x : Nat)
    (b : S.Base) (l : List (S.den b)) (acc : List Bool) (j : Nat) (c : RAMCfg numRegs) : Prop :=
  j ≤ l.length ∧
  c.data.regs rI = j ∧
  c.data.regs regOut = listCellPtr m0 (m0 (x + 1)) (l.length - j) ∧
  H ≤ r0 rC ∧
  Repr w enc hb H m0 (.list (.base b)) l x ∧
  WrPre w lenR (acc ++ listBasePreBits enc b (l.take (l.length - j)))
    (listBaseBits enc b (l.drop (l.length - j))).length c ∧
  c.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ listBasePreBits enc b (l.take (l.length - j)))) ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → i ≠ regOut →
    c.data.regs i = r0 i

private theorem repr_list_cell_eq {S : Sig} {w hb H x : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {m0 : Nat → Nat} {b : S.Base} {l : List (S.den b)}
    (hRep : Repr w enc hb H m0 (.list (.base b)) l x) :
    ∀ k (hk : k < l.length),
      let p := listCellPtr m0 (m0 (x + 1)) k
      hb ≤ p ∧ p + 2 ≤ H ∧ Repr w enc hb H m0 (.base b) (l[k]'hk) (m0 p) := by
  have hEq : ∀ k, listCellPtr m0 (m0 (x + 1)) k = cellPtr m0 (m0 (x + 1)) k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [listCellPtr_succ, Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer.cellPtr_succ_step, ih]
  intro k hk
  rw [hEq k]
  exact hRep.2.2.2.2.2 k hk

private theorem writeWords_writeWords_le_local {m : Nat → Nat} {a : Nat} {ws₁ ws₂ : List Nat}
    (hle : ws₁.length ≤ ws₂.length) :
    writeWords (writeWords m a ws₁) a ws₂ = writeWords m a ws₂ := by
  funext k; simp only [writeWords]; split_ifs <;> first | rfl | omega

private theorem packBits_len_mono_local {w : Nat} (hw : 0 < w) {bs₁ bs₂ : List Bool}
    (hle : bs₁.length ≤ bs₂.length) :
    (packBits w bs₁).length ≤ (packBits w bs₂).length := by
  rw [packBits_length hw, packBits_length hw]
  exact Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono hle

private theorem wordsAt_writeWords_local (m : Nat → Nat) (a : Nat) (ws : List Nat) :
    WordsAt (writeWords m a ws) a ws := by
  intro k hk
  simp only [writeWords, Nat.le_add_right, true_and, show a + k < a + ws.length by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

private theorem writeWords_self_local {m : Nat → Nat} {a : Nat} {ws : List Nat}
    (hw : WordsAt m a ws) :
    writeWords m a ws = m := by
  funext k; simp only [writeWords]; split_ifs with h
  · have hlt : k - a < ws.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa [Nat.add_sub_of_le h.1] using (hw (k - a) hlt).symm
  · rfl

private theorem loopT_listBaseLoopTime {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (b : S.Base) (l : List (S.den b)) :
    Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT
      (fun j => if h : j < l.length then 24 * (enc b l[l.length - 1 - j]).length + 32 else 0)
      l.length = listBaseLoopTime enc b l + 1 := by
  induction l with
  | nil => exact Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT_zero _
  | cons hd tl ih =>
      simp only [List.length_cons]
      rw [Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT_succ]
      have hSub : ∀ k (hk : k < tl.length),
          (if h : k < tl.length + 1 then
            24 * (enc b ((hd :: tl)[tl.length + 1 - 1 - k]'(by simp only [List.length_cons]; omega))).length + 32
          else 0) =
          (if h : k < tl.length then
            24 * (enc b tl[tl.length - 1 - k]).length + 32 else 0) := by
        intro k hk
        have hk1 : k < tl.length + 1 := by omega
        simp only [hk, hk1, ↓reduceDIte]
        have hidx : tl.length + 1 - 1 - k = (tl.length - 1 - k) + 1 := by omega
        have hget : (hd :: tl)[tl.length + 1 - 1 - k]'(by simp only [List.length_cons]; omega) =
            tl[tl.length - 1 - k] := by
          simp only [hidx, List.getElem_cons_succ]
        rw [hget]
      have hEqPre : Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT
          (fun j => if h : j < tl.length + 1 then
            24 * (enc b ((hd :: tl)[tl.length + 1 - 1 - j]'(by simp only [List.length_cons]; omega))).length + 32
          else 0) tl.length =
          Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT
            (fun j => if h : j < tl.length then 24 * (enc b tl[tl.length - 1 - j]).length + 32 else 0)
            tl.length := by
        unfold Computational.Proofs.WordRAM.Compile.MacroWord.LoopV.loopT
        congr 1; congr 1
        refine List.map_congr_left fun k hk => ?_
        dsimp only
        rw [hSub k (List.mem_range.mp hk)]
      rw [hEqPre, ih]
      simp only [Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self,
        List.getElem_cons_zero, listBaseLoopTime]
      omega

theorem hserListBase_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h14 : 14 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    HSerIT (hserListBase (S := S) (w := w) (enc := enc) h14 b π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hnav, hrest0⟩ := blockAt_app hc rfl
  obtain ⟨hInit, hrest1⟩ := blockAt_app
    (b₁ := [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT]) hrest0 rfl
  have hLoopLen : (loopC (.eq rI rZ) (o + (navCode π).length + 3) (listBaseBody lenR)).length = 45 := by
    simp [loopC, listBaseBody_length]
  obtain ⟨hLoopB, hrest2⟩ := blockAt_app
    (b₁ := loopC (.eq rI rZ) (o + (navCode π).length + 3) (listBaseBody lenR))
    (by simpa [Nat.add_assoc] using hrest1) hLoopLen
  obtain ⟨hEnd0, hRestCopy⟩ := blockAt_app
    (b₁ := wrConst lenR false (o + (navCode π).length + 48))
    (by simpa [Nat.add_assoc] using hrest2) (wrConst_length lenR false _)
  have hEnd0' : BlockAt p (o + (navCode π).length + 48)
      (wrConst lenR false (o + (navCode π).length + 48)) := by simpa [Nat.add_assoc] using hEnd0
  have hCopyB : BlockAt p (o + (navCode π).length + 60) [RAMInstr.copy regOut rC] := by
    simpa [Nat.add_assoc] using hRestCopy
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hLoopB
  have hbody' : BlockAt p (o + (navCode π).length + 3 + 1)
      (listBaseBody lenR (o + (navCode π).length + 3 + 1)) := by simpa [Nat.add_assoc] using hbody
  have hP : ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length) 61
      (fun c => HSerPre w enc lenR hb H R (.list (.base b)) l π acc (listBaseBits enc b l).length c ∧
        c.data.regs rX = navFrom c.data.mem R π) g (fun _ _ => True)
      (17 + listBaseLoopTime enc b l)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (listBaseBits enc b l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    set m0 := c0.data.mem
    set r0 := c0.data.regs
    set x := navFrom m0 R π
    set B₀ := r0 rC + wordsFor w (acc.length + (listBaseBits enc b l).length)
    have hIBlk := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rI rX, .bin .add rT rX rONE, .load regOut rT] _
      (Pre := fun c => c = c0) (B := fun _ => B₀) hInit
      (fun c ec => by
        subst c
        obtain ⟨_, _, hxH, _⟩ := hc0.1.repr
        have hX0' : c0.data.regs rX = navFrom c0.data.mem R π := hX0
        simp only [SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne (show rX ≠ rI by decide),
          Function.update_of_ne (show rONE ≠ rI by decide), hX0', hc0.1.wrPre.one,
          and_true, true_and]
        exact fits_mono (by omega) hc0.1.fitsH)
      (fun c ec => by
        subst c
        obtain ⟨_, _, hxH, _⟩ := hc0.1.repr
        have hX0' : c0.data.regs rX = navFrom c0.data.mem R π := hX0
        have hHC := hc0.1.hpLeC
        have hBge : c0.data.regs rC ≤ B₀ := Nat.le_add_right _ _
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
          Function.update_self, Function.update_of_ne (show rX ≠ rI by decide),
          Function.update_of_ne (show rONE ≠ rI by decide), hX0', hc0.1.wrPre.one,
          and_true, true_and]
        exact ⟨by omega, by omega⟩)) (rfl : _ = 3)
    -- Loop body `DetBT` at each `j`
    set q0 := o + (navCode π).length + 3 + 1
    obtain ⟨hb1, hr1⟩ := blockAt_app hbody' (wrConst_length lenR true q0)
    obtain ⟨hb2, hr2⟩ := blockAt_app (b₁ := [RAMInstr.load rN regOut]) hr1 rfl
    obtain ⟨hb3, hb4⟩ := blockAt_app (b₁ := wrBlob lenR (q0 + 13))
      (by simpa [Nat.add_assoc] using hr2) (wrBlob_length lenR _)
    have hb4' : BlockAt p (q0 + 40)
        [RAMInstr.bin .add regOut regOut rONE, .load regOut regOut, .bin .sub rI rI rONE] := by
      simpa [Nat.add_assoc] using hb4
    obtain ⟨g1, h1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true q0 hb1
    have h1_len := DetBT.len_eq h1 (wrConst_length lenR true q0)
    have h2 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rN regOut] (q0 + 12)
      (Pre := fun c => c.data.regs regOut < H ∧ H ≤ B₀) (B := fun _ => B₀) hb2
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ h => by simp [InstrsTouchedBelow, InstrTouchedBelow]; omega)) (rfl : _ = 1)
    have h4 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.bin .add regOut regOut rONE, .load regOut regOut, .bin .sub rI rI rONE] (q0 + 40)
      (Pre := fun c => Fits w (c.data.regs regOut + c.data.regs rONE) ∧
        Fits w (c.data.regs rI - c.data.regs rONE) ∧ c.data.regs regOut + c.data.regs rONE < B₀)
      (B := fun _ => B₀) hb4'
      (fun _ ⟨h1s, h2s, _⟩ => by
        simp only [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
          show rI ≠ regOut by decide, show rONE ≠ regOut by decide, ↓reduceDIte, and_true, true_and]
        exact ⟨h1s, h2s⟩)
      (fun _ ⟨_, _, hlt⟩ => by
        simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
          RAMBinOp.eval, hlt])) (rfl : _ = 3)
    have hStepBT : ∀ j, ∃ gB, DetBT (spec := spec) w M p q0 43
        (ListBaseInvT w enc lenR m0 r0 hb H x b l acc (j + 1)) gB
        (fun _ c' => ListBaseInvT w enc lenR m0 r0 hb H x b l acc j c')
        (if h : j < l.length then 24 * (enc b l[l.length - 1 - j]).length + 32 else 0)
        (fun _ => B₀) := fun j => by
      by_cases hj : j < l.length
      · have hklt : l.length - (j + 1) < l.length := by omega
        have hkIdx : l.length - 1 - j = l.length - (j + 1) := by omega
        set k := l.length - (j + 1)
        set e := l[k]'hklt
        set preK := listBasePreBits enc b (l.take k)
        set elemPtr := m0 (listCellPtr m0 (m0 (x + 1)) k)
        have hDropEq : l.drop k = e :: l.drop (k + 1) := List.drop_eq_getElem_cons hklt
        have hTakeSucc : l.take (k + 1) = l.take k ++ [e] := by
          rw [List.take_add_one]; simp [hklt, e]
        have hPreSucc : listBasePreBits enc b (l.take (k + 1)) = preK ++ (true :: enc b e) := by
          rw [hTakeSucc, listBasePreBits_app]; simp [listBasePreBits, preK]
        have hDropLen : (listBaseBits enc b (l.drop k)).length =
            1 + (enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length := by
          rw [hDropEq]; simp [listBaseBits]; omega
        have hSplitLen := listBaseBits_len_split enc b l k
        have h1' := h1_len.mono
          (Pre' := ListBaseInvT w enc lenR m0 r0 hb H x b l acc (j + 1))
          (Q' := fun c c' => ∀ m0' r0' acc' new' k', WrInv w lenR m0' r0' acc' new' (k' + 1) c →
            WrInv w lenR m0' r0' acc' (new' ++ [true]) k' c' ∧
            ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
          (B' := fun _ => B₀)
          (fun c hc => ⟨c.data.mem, c.data.regs, acc ++ preK, [],
            (enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length,
            wrInv_init (wrPre_mono (hDropLen ▸ hc.2.2.2.2.2.1) (by omega))⟩)
          (fun _ _ _ hq => hq)
          (fun c _ hc => by
            have hC_r0 : c.data.regs rC = r0 rC :=
              hc.2.2.2.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (lenR_ne h13 (by decide)).symm (by decide)
            rw [hC_r0, hc.2.2.2.2.2.1.len]
            have hpreEq : (listBasePreBits enc b (l.take (l.length - (j + 1)))).length =
                (listBasePreBits enc b (l.take k)).length := rfl
            exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono
              (by simp only [List.length_append, hpreEq]; omega)) _)
          le_rfl
        have h12 := detBT_seq h1' h2
          (fun c _ hc hq => by
            obtain ⟨hjLe, hI, hOut, hHC, hRep, hPre, hMem, hFr⟩ := hc
            have ha := hq c.data.mem c.data.regs (acc ++ preK) []
              ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
              (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
            have hOut1 : (g1 c).data.regs regOut = listCellPtr m0 (m0 (x + 1)) k := by
              rw [ha.2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut]
            have hCell := repr_list_cell_eq hRep k hklt
            exact ⟨by rw [hOut1]; omega, by omega⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        obtain ⟨g3, h3_det⟩ := wrBlob_ok_keep_rI (spec := spec) (w := w) (M := M) (p := p) lenR hb H
          elemPtr (enc b e) (acc ++ preK ++ [true]) (q0 + 13) h13
          (by simpa [Nat.add_assoc] using hb3)
        have h3_tch := wrBlob_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR hb H
          elemPtr (enc b e) (acc ++ preK ++ [true]) (q0 + 13) h13
          (by simpa [Nat.add_assoc] using hb3)
        have h3_len := DetBT.len_eq (DetBT.of_detB_blockTouched h3_det h3_tch) (wrBlob_length lenR _)
        have h123 := detBT_seq h12 h3_len
          (fun c _ hc hq => by
            obtain ⟨hjLe, hI, hOut, hHC, hRep, hPre, hMem, hFr⟩ := hc
            have ha := hq.1 c.data.mem c.data.regs (acc ++ preK) []
              ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
              (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
            have hOut1 : (g1 c).data.regs regOut = listCellPtr m0 (m0 (x + 1)) k := by
              rw [ha.2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut]
            have hC_r0 : c.data.regs rC = r0 rC :=
              hFr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm (by decide)
            have hC1 : (g1 c).data.regs rC = r0 rC := by
              rw [ha.2 rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hC_r0]
            have hMem1 : (g1 c).data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preK ++ [true])) := by
              have hm := ha.1.mem; rw [hMem, hC_r0] at hm; rw [hm]
              exact writeWords_writeWords_le_local (packBits_len_mono_local hPre.wpos (by simp [preK, k]))
            have hCell := repr_list_cell_eq hRep k hklt
            have hBl0 : BlobAt w m0 hb H elemPtr (enc b e) := hCell.2.2.2.2
            have hBl1 : BlobAt w (g1 c).data.mem hb H elemPtr (enc b e) := by
              refine ⟨?_, hBl0.2.1, hBl0.2.2.1, ?_⟩
              · rw [hMem1, writeWords_below _ _ _ (by have := hBl0.2.2.1; omega)]; exact hBl0.1
              · have hSub := Repr_stable (w := w) (enc := enc) (mem' := (g1 c).data.mem) (fun a _ ha' => by
                  rw [hMem1, writeWords_below _ _ _ (by omega)]) (.base b) e elemPtr hCell.2.2
                exact hSub.2.2.2.2.2
            have hLoadN : (execs [RAMInstr.load rN regOut] (g1 c)).data.regs rN = elemPtr := by
              simp only [execs, exec, RAMData.set, Function.update, ↓reduceDIte, hOut1, hMem1]
              exact writeWords_below _ _ _ (by have := hCell.2.1; omega)
            have hWrPre1 : WrPre w lenR (acc ++ preK ++ [true]) (enc b e).length
                (execs [RAMInstr.load rN regOut] (g1 c)) := by
              have hP := wrPre_mono ha.1.pre (by omega : (enc b e).length ≤ _)
              have hneLN : lenR ≠ rN := lenR_ne h13 (show rN.val < 13 by decide)
              exact ⟨hP.wpos, by simp [execs, exec, RAMData.set, Function.update, hP.one],
                by simp [execs, exec, RAMData.set, Function.update, hP.zero],
                by simp [execs, exec, RAMData.set, Function.update, hP.wr],
                by simpa [execs, exec, RAMData.set, Function.update] using hP.words,
                by simp [execs, exec, RAMData.set, Function.update, hneLN, hP.len],
                by simpa [execs, exec, RAMData.set, Function.update] using hP.fit⟩
            refine ⟨hWrPre1, hLoadN, by simpa [execs, exec] using hBl1,
              by simp [execs, exec, RAMData.set, Function.update, hC1, hHC], ?_⟩
            have := hBl0.2.2.1
            have hF := hWrPre1.fit
            simp only [execs, exec, RAMData.set, Function.update, show rC ≠ rN by decide, ↓reduceDIte, hC1] at hF
            exact fits_mono (by omega) hF)
          (fun _ _ _ => le_rfl)
          (fun c _ hc hq => by
            obtain ⟨_, _, _, _, _, hPre, _, hFr⟩ := hc
            have ha := hq.1 c.data.mem c.data.regs (acc ++ preK) []
              ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
              (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
            have hC_r0 : c.data.regs rC = r0 rC :=
              hFr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm (by decide)
            have hC1 : (g1 c).data.regs rC = r0 rC := by
              rw [ha.2 rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hC_r0]
            simp only [execs, exec, RAMData.set, Function.update, show rC ≠ rN by decide, ↓reduceDIte, hC1]
            exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Native.BitsRdBase.wordsFor_mono
              (by simp only [List.length_append, List.length_singleton, preK]; omega)) _)
        have h1234 := detBT_seq h123 h4
          (fun c _ hc hq => by
            obtain ⟨hjLe, hI, hOut, hHC, hRep, hPre, hMem, hFr⟩ := hc
            have ha := hq.1.1 c.data.mem c.data.regs (acc ++ preK) []
              ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
              (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
            have h1_one : (g1 c).data.regs rONE = 1 := by
              rw [ha.2 rONE (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hPre.one]
            have h3_one : (g3 (execs [RAMInstr.load rN regOut] (g1 c))).data.regs rONE = 1 := by
              rw [hq.2.1.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm]
              simpa [execs, exec, RAMData.set, Function.update] using h1_one
            have h3_out : (g3 (execs [RAMInstr.load rN regOut] (g1 c))).data.regs regOut =
                listCellPtr m0 (m0 (x + 1)) k := by
              rw [hq.2.1.2.2 regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (regOut_ne_lenR h14)]
              simp only [execs, exec, RAMData.set, Function.update, show regOut ≠ rN by decide, ↓reduceDIte]
              rw [ha.2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut]
            have h3_I : (g3 (execs [RAMInstr.load rN regOut] (g1 c))).data.regs rI = j + 1 := by
              rw [hq.2.2]
              simp only [execs, exec, RAMData.set, Function.update, show rI ≠ rN by decide, ↓reduceDIte]
              rw [ha.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hI]
            have hCell := repr_list_cell_eq hRep k hklt
            have hFitsH : Fits w H := fits_mono (by
              rw [hFr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (lenR_ne h13 (by decide)).symm (by decide)]; omega) hPre.fit
            have hFitsJ : Fits w j := fits_mono (by omega) hRep.2.2.2.2.1
            exact ⟨by rw [h3_out, h3_one]; exact fits_mono (by have := hCell.2.1; omega) hFitsH,
              by rw [h3_I, h3_one]; simpa using hFitsJ,
              by rw [h3_out, h3_one]; have := hCell.2.1; omega⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, DetBT.len_eq (h1234.mono (fun _ h => h) (fun c _ hc hq => ?_)
          (fun _ _ _ => le_rfl) ?_) (by decide)⟩
        · obtain ⟨hjLe, hI, hOut, hHC, hRep, hPre, hMem, hFr⟩ := hc
          have ha := hq.1.1.1 c.data.mem c.data.regs (acc ++ preK) []
            ((enc b e).length + (listBaseBits enc b (l.drop (k + 1))).length)
            (wrInv_init (wrPre_mono (hDropLen ▸ hPre) (by omega)))
          have h3p := hq.1.2.1
          have h3I := hq.1.2.2
          have hCell := repr_list_cell_eq hRep k hklt
          have hC_r0 : c.data.regs rC = r0 rC :=
            hFr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide)
          have hC1 : (g1 c).data.regs rC = r0 rC := by
            rw [ha.2 rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hC_r0]
          set c2 := execs [RAMInstr.load rN regOut] (g1 c)
          have hc2_eq : c2 = execs [RAMInstr.load rN regOut] (g1 c) := rfl
          have h3_fr : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → i ≠ regOut →
              (g3 c2).data.regs i = r0 i := by
            intro i i1 i2 i3 i4 i5 i6 i7 i8
            rw [h3p.2.2 i i1 i2 i3 i4 i5 i6 i7, hc2_eq]
            simp only [execs, exec, RAMData.set, Function.update_of_ne i5]
            rw [ha.2 i i4 i1 i2 i7, hFr i i1 i2 i3 i4 i5 i6 i7 i8]
          have h3_one : (g3 c2).data.regs rONE = 1 := by
            rw [h3_fr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide),
              ← hFr rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide), hPre.one]
          have h3_zero : (g3 c2).data.regs rZ = 0 := by
            rw [h3_fr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide),
              ← hFr rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide), hPre.zero]
          have h3_wr : (g3 c2).data.regs rWR = w := by
            rw [h3_fr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide),
              ← hFr rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide), hPre.wr]
          have h3_out : (g3 c2).data.regs regOut = listCellPtr m0 (m0 (x + 1)) k := by
            rw [h3p.2.2 regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (regOut_ne_lenR h14), hc2_eq]
            simp only [execs, exec, RAMData.set, Function.update_of_ne (show regOut ≠ rN by decide)]
            rw [ha.2 regOut (by decide) (by decide) (by decide) (regOut_ne_lenR h14), hOut]
          have h3_I : (g3 c2).data.regs rI = j + 1 := by
            rw [h3I, hc2_eq]
            simp only [execs, exec, RAMData.set, Function.update_of_ne (show rI ≠ rN by decide)]
            rw [ha.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm, hI]
          have h3_mem : (g3 c2).data.mem =
              writeWords m0 (r0 rC) (packBits w (acc ++ listBasePreBits enc b (l.take (k + 1)))) := by
            have hm1 : (g1 c).data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preK ++ [true])) := by
              have hm := ha.1.mem; rw [hMem, hC_r0] at hm; rw [hm]
              exact writeWords_writeWords_le_local (packBits_len_mono_local hPre.wpos (by simp [preK, k]))
            have hc2_rC : c2.data.regs rC = r0 rC := by
              rw [hc2_eq]; simp only [execs, exec, RAMData.set, Function.update_of_ne (show rC ≠ rN by decide), hC1]
            have hc2_mem : c2.data.mem = writeWords m0 (r0 rC) (packBits w (acc ++ preK ++ [true])) := by
              rw [hc2_eq]; simp only [execs, exec, RAMData.set, hm1]
            have hm3 : (g3 c2).data.mem =
                writeWords c2.data.mem (c2.data.regs rC) (packBits w ((acc ++ preK ++ [true]) ++ enc b e)) :=
              h3p.2.1
            rw [hm3, hc2_rC, hc2_mem, hPreSucc]
            have hEq : (acc ++ preK ++ [true]) ++ enc b e = acc ++ (preK ++ (true :: enc b e)) := by
              simp [List.append_assoc]
            rw [hEq]
            exact writeWords_writeWords_le_local (packBits_len_mono_local hPre.wpos (by simp))
          have hSuccEq : l.length - j = k + 1 := by omega
          have h3_rC : (g3 c2).data.regs rC = r0 rC :=
            h3_fr rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (lenR_ne h13 (by decide)).symm (by decide)
          have h3_len : (g3 c2).data.regs lenR = (acc ++ preK ++ [true]).length + (enc b e).length := by
            rw [h3p.1]; simp only [List.length_append, List.length_cons, List.length_nil]
          have hneLI : lenR ≠ rI := lenR_ne h13 (show rI.val < 13 by decide)
          unfold ListBaseInvT
          rw [hSuccEq]
          change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
          refine ⟨by omega, ?_, ?_, hHC, hRep, ?_, ?_, ?_⟩
          · change (execs _ (g3 c2)).data.regs rI = j
            simp only [execs, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne (show rI ≠ regOut by decide),
              Function.update_of_ne (show rONE ≠ regOut by decide), h3_I, h3_one]
            omega
          · change (execs _ (g3 c2)).data.regs regOut = listCellPtr m0 (m0 (x + 1)) (k + 1)
            simp only [execs, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne (show regOut ≠ rI by decide), h3_out, h3_one, h3_mem]
            rw [writeWords_below _ _ _ (by have := hCell.2.1; omega), listCellPtr_succ]
          · refine ⟨hPre.wpos,
              by change (execs _ (g3 c2)).data.regs rONE = 1
                 simp only [execs, exec, RAMData.set, Function.update_of_ne (show rONE ≠ rI by decide),
                   Function.update_of_ne (show rONE ≠ regOut by decide), h3_one],
              by change (execs _ (g3 c2)).data.regs rZ = 0
                 simp only [execs, exec, RAMData.set, Function.update_of_ne (show rZ ≠ rI by decide),
                   Function.update_of_ne (show rZ ≠ regOut by decide), h3_zero],
              by change (execs _ (g3 c2)).data.regs rWR = w
                 simp only [execs, exec, RAMData.set, Function.update_of_ne (show rWR ≠ rI by decide),
                   Function.update_of_ne (show rWR ≠ regOut by decide), h3_wr], ?_, ?_, ?_⟩
            · change WordsAt (execs _ (g3 c2)).data.mem ((execs _ (g3 c2)).data.regs rC) _
              simp only [execs, exec, RAMData.set, Function.update_of_ne (show rC ≠ rI by decide),
                Function.update_of_ne (show rC ≠ regOut by decide), h3_mem, h3_rC]
              exact wordsAt_writeWords_local _ _ _
            · change (execs _ (g3 c2)).data.regs lenR = _
              simp only [execs, exec, RAMData.set, Function.update_of_ne hneLI,
                Function.update_of_ne (regOut_ne_lenR h14).symm, h3_len, hPreSucc]
              simp only [List.length_append, List.length_cons, List.length_nil]; omega
            · change Fits w ((execs _ (g3 c2)).data.regs rC + _ + _)
              simp only [execs, exec, RAMData.set, Function.update_of_ne (show rC ≠ rI by decide),
                Function.update_of_ne (show rC ≠ regOut by decide), h3_rC, hPreSucc]
              have hf := hPre.fit; rw [hC_r0, hDropLen] at hf
              have hpreEq : (listBasePreBits enc b (l.take (l.length - (j + 1)))).length = preK.length := rfl
              rw [List.length_append, hpreEq] at hf
              exact fits_mono (by simp only [List.length_append, List.length_cons]; omega) hf
          · change (execs _ (g3 c2)).data.mem = _
            simpa [execs, exec] using h3_mem
          · intro i i1 i2 i3 i4 i5 i6 i7 i8
            change (execs _ (g3 c2)).data.regs i = r0 i
            simp only [execs, exec, RAMData.set, Function.update_of_ne i3, Function.update_of_ne i8]
            exact h3_fr i i1 i2 i3 i4 i5 i6 i7 i8
        · simp only [hj, ↓reduceDIte, hkIdx, List.length_cons, List.length_nil]
          change 12 + 1 + (24 * (enc b e).length + 16) + 3 ≤ 24 * (enc b e).length + 32; omega
      · refine ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) q0 43 0 id (fun _ _ => False)
          (fun _ => B₀)).mono (fun _ hc => absurd hc.1 (by omega))
          (fun _ _ hc _ => absurd hc.1 (by omega)) (fun _ _ _ => le_rfl) (by simp [hj])⟩
    obtain ⟨gLoop, hLoopBT⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (o := o + (navCode π).length + 3) (lb := 43)
      (fun j => if h : j < l.length then 24 * (enc b l[l.length - 1 - j]).length + 32 else 0)
      (.eq rI rZ)
      (ListBaseInvT w enc lenR m0 r0 hb H x b l acc)
      (fun c => c.data.regs rI) B₀
      (by rw [← Nat.add_assoc] at hbr; simpa [listBaseBody_length] using hbr)
      (by rw [← Nat.add_assoc] at hj; simpa [listBaseBody_length] using hj)
      (fun _ c _ h => ⟨h.1, by simpa [goto_data] using h.2.1,
        by simpa [goto_data] using h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        ⟨h.2.2.2.2.2.1.wpos, by simpa [goto_data] using h.2.2.2.2.2.1.one,
         by simpa [goto_data] using h.2.2.2.2.2.1.zero,
         by simpa [goto_data] using h.2.2.2.2.2.1.wr,
         by simpa [goto_data] using h.2.2.2.2.2.1.words,
         by simpa [goto_data] using h.2.2.2.2.2.1.len,
         by simpa [goto_data] using h.2.2.2.2.2.1.fit⟩,
        by simpa [goto_data] using h.2.2.2.2.2.2.1,
        by simpa [goto_data] using h.2.2.2.2.2.2.2⟩)
      (fun c _ h => by simp [condHolds, h.2.1, h.2.2.2.2.2.1.zero])
      (fun _ c _ h => by simp [condHolds, h.2.1, h.2.2.2.2.2.1.zero])
      (fun _ _ h => h.2.1)
      hStepBT l.length
    have hIL := detBT_seq hIBlk hLoopBT
      (fun c _ ec _ => by
        subst c
        have hRep := hc0.1.repr
        have hX0' : c0.data.regs rX = x := hX0
        have hneLT : lenR ≠ rT := lenR_ne h13 (show rT.val < 13 by decide)
        have hneLI : lenR ≠ rI := lenR_ne h13 (show rI.val < 13 by decide)
        refine ⟨le_rfl,
          by simp only [execs, exec, RAMData.set, Function.update_self,
              Function.update_of_ne (show rI ≠ regOut by decide),
              Function.update_of_ne (show rI ≠ rT by decide), hX0']
             exact hRep.2.2.2.1,
          by simp only [execs, exec, RAMData.set, RAMBinOp.eval, Function.update_self,
              Function.update_of_ne (show rX ≠ rI by decide),
              Function.update_of_ne (show rONE ≠ rI by decide), hX0', hc0.1.wrPre.one,
              Nat.sub_self, listCellPtr]
             rfl,
          hc0.1.hpLeC, hRep, ?_, ?_, ?_⟩
        · simp only [Nat.sub_self, List.take_zero, List.drop_zero, listBasePreBits, List.append_nil]
          exact ⟨hc0.1.wrPre.wpos,
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (show rONE ≠ regOut by decide),
                Function.update_of_ne (show rONE ≠ rT by decide),
                Function.update_of_ne (show rONE ≠ rI by decide), hc0.1.wrPre.one],
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (show rZ ≠ regOut by decide),
                Function.update_of_ne (show rZ ≠ rT by decide),
                Function.update_of_ne (show rZ ≠ rI by decide), hc0.1.wrPre.zero],
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (show rWR ≠ regOut by decide),
                Function.update_of_ne (show rWR ≠ rT by decide),
                Function.update_of_ne (show rWR ≠ rI by decide), hc0.1.wrPre.wr],
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (show rC ≠ regOut by decide),
                Function.update_of_ne (show rC ≠ rT by decide),
                Function.update_of_ne (show rC ≠ rI by decide)]; exact hc0.1.wrPre.words,
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (regOut_ne_lenR h14).symm,
                Function.update_of_ne hneLT, Function.update_of_ne hneLI, hc0.1.wrPre.len],
            by simp only [execs, exec, RAMData.set,
                Function.update_of_ne (show rC ≠ regOut by decide),
                Function.update_of_ne (show rC ≠ rT by decide),
                Function.update_of_ne (show rC ≠ rI by decide)]; exact hc0.1.wrPre.fit⟩
        · simp only [Nat.sub_self, List.take_zero, listBasePreBits, List.append_nil]
          simpa [execs, exec] using (writeWords_self_local hc0.1.wrPre.words).symm
        · intro i _ i2 i3 _ _ _ _ i8
          simp only [execs, exec, RAMData.set, Function.update_of_ne i8, Function.update_of_ne i2,
            Function.update_of_ne i3]; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    obtain ⟨gF, hF⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false
      (o + (navCode π).length + 48) hEnd0'
    have hF' := (DetBT.len_eq hF (wrConst_length lenR false _)).mono
      (Pre' := ListBaseInvT w enc lenR m0 r0 hb H x b l acc 0)
      (Q' := fun _ _ => True) (B' := fun _ => B₀)
      (fun c hc => by
        refine ⟨c.data.mem, c.data.regs, acc ++ listBasePreBits enc b l, [], 0, ?_⟩
        have hP := hc.2.2.2.2.2.1
        simp only [Nat.sub_zero, List.take_length, List.drop_length, listBaseBits,
          List.length_singleton] at hP
        exact wrInv_init hP)
      (fun _ _ _ _ => trivial)
      (fun c _ hc => by
        have hC_r0 : c.data.regs rC = r0 rC :=
          hc.2.2.2.2.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm (by decide)
        have hP := hc.2.2.2.2.2.1
        simp only [Nat.sub_zero, List.take_length] at hP
        rw [hC_r0, hP.len]
        dsimp only [B₀]
        rw [listBaseBits_eq_pre_false]
        simp only [List.length_append, List.length_singleton, Nat.add_assoc]; exact le_rfl)
      le_rfl
    have hIL_len := DetBT.len_eq hIL (show 3 + (43 + 2) = 48 by decide)
    have hILF := detBT_seq hIL_len hF' (fun _ _ _ hq => hq.2) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    have hILF_len := DetBT.len_eq hILF (show 48 + 12 = 60 by decide)
    have hCp := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.copy regOut rC] (o + (navCode π).length + 60)
      (Pre := fun _ => True) (B := fun _ => B₀) hCopyB
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hAll := detBT_seq hILF_len hCp (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => le_rfl)
    have hLoopEq := loopT_listBaseLoopTime enc b l
    exact ⟨_, DetBT.len_eq (hAll.mono (fun _ h => h) (fun _ _ _ _ => fun _ => trivial)
      (fun _ _ ec => by subst ec; exact le_rfl)
      (by simp only [List.length_cons, List.length_nil]; rw [hLoopEq]; omega)) (by decide)⟩
  obtain ⟨_, hP'⟩ := hP
  exact blockTouched_after_navHSer h14 hnav hP'.toBlockExitsTouched

theorem dhSecretsSer_t (w : Nat) (π : List Bool) : HSerIT (dhSecretsSer w π) :=
  hserPrefixed_t regLen_ge14 _
    (hserProd_t regLen_ge14 (hserListBase_t regLen_ge14 _ _)
      (hserProd_t regLen_ge14 (hserListBase_t regLen_ge14 _ _)
        (hserProd_t regLen_ge14 (hserListBase_t regLen_ge14 _ _)
          (hserListBase_t regLen_ge14 _ _))))

private theorem idxFlatArm_t (w idx : Nat) (t : Ty pqAtomicSig)
    (ht : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat t) (π : List Bool) :
    NSerIT (idxFlatArm w idx t ht (π := π)) :=
  nserPrefixed_t (le_trans (by decide : 13 ≤ 14) regLen_ge14) (BitCodec.encode idx)
    (pqFlatSer_t (le_trans (by decide : 13 ≤ 14) regLen_ge14) t ht π)

theorem hndlKeyIndRSer_t (w : Nat) (π : List Bool := []) : HSerIT (hndlKeyIndRSer w π) := by
  unfold hndlKeyIndRSer
  repeat (first
    | refine hserBranch_t regLen_ge14 ?_ ?_
    | exact hserIT_ofNSerI (idxFlatArm_t _ _ _ _ _)
    | exact dhSecretsSer_t _ _)

/-- Touched-address sidecar for `hwSerCode S0 src o` (mirroring `Touched.Native.nwSer_serFOKT_of`). -/
theorem hwSerCode_blockTouched {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (hw : 0 < w) (h14 : 14 ≤ lenR.val)
    (S0 : HSerI w enc lenR t []) (hS0 : HSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs) (v : t.denote) (hc : BlockAt p o (hwSerCode S0 src o)) :
    BlockTouched (spec := spec) w M p o (5 + S0.len + 5)
      (fun c => Computational.Proofs.WordRAM.Compile.Codec.SerFPre w enc hb src rC
          (5 + S0.time v + 5) t v c ∧
        c.data.regs regOut = c.data.regs rC)
      (fun c => c.data.regs rC + (5 + S0.time v + 5)) := by
  have h13 : 13 ≤ lenR.val := by omega
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (show (nwSerPre w src lenR).length = 5 by rfl)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [Nat.add_assoc] at hbE
  have hP : ∃ g, DetBT (spec := spec) w M p o (5 + S0.len + 5)
      (fun c => Computational.Proofs.WordRAM.Compile.Codec.SerFPre w enc hb src rC
          (5 + S0.time v + 5) t v c ∧
        c.data.regs regOut = c.data.regs rC) g (fun _ _ => True) (5 + S0.time v + 5)
      (fun c => c.data.regs rC + (5 + S0.time v + 5)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hpre0, hOut0⟩ => ?_)
    set B₀ := c0.data.regs rC + (5 + S0.time v + 5)
    have hPre := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (nwSerPre w src lenR) o (Pre := fun c => c = c0) (B := fun _ => B₀) hbP
      (fun c ec => by subst c; exact nwSerPre_safe hw src lenR c0)
      (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 5)
    obtain ⟨gMid, hMid0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb
      ((execs (nwSerPre w src lenR) c0).data.regs regHp)
      ((execs (nwSerPre w src lenR) c0).data.regs rR) v [] hbS
    have hMid' := hMid0.mono
      (Pre' := fun c => c = execs (nwSerPre w src lenR) c0)
      (Q' := WrPost w lenR [] (S0.bits v)) (B' := fun _ => B₀)
      (fun c ec => by
        subst c
        obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
        have rHp1 : (execs (nwSerPre w src lenR) c0).data.regs regHp = c0.data.regs regHp :=
          ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have rC1 : (execs (nwSerPre w src lenR) c0).data.regs rC = c0.data.regs rC :=
          ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have rOut1 : (execs (nwSerPre w src lenR) c0).data.regs regOut = c0.data.regs regOut :=
          ro1 regOut (by decide) (by decide) (by decide) (by decide) (regOut_ne_lenR h14)
        have hbt := S0.bits_le_time v
        have hW0 : WordsAt
            (execs (nwSerPre w src lenR) c0).data.mem
            ((execs (nwSerPre w src lenR) c0).data.regs rC) (packBits w []) := by
          intro _ hk
          have h0 : wordsFor w 0 = 0 := by
            simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
          have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
          simp [h0] at hk'
        exact ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1,
          by rw [rC1]; exact fits_mono (by simp only [List.length_nil]; omega) hpre0.2.2⟩,
          rfl, by rw [rHp1, rC1]; exact hpre0.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre0.1⟩,
          by rw [rOut1, rC1, hOut0]⟩)
      (fun _ _ _ hq => hq)
      (fun c _ ec => by
        subst c
        obtain ⟨_, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c0
        have rC1 : (execs (nwSerPre w src lenR) c0).data.regs rC = c0.data.regs rC :=
          ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have hbt := S0.bits_le_time v
        have hwf := Computational.Proofs.WordRAM.Native.DesCost.wordsFor_le_self w (S0.bits v).length
        rw [rC1]; simp only [List.length_nil, Nat.zero_add]; omega)
      le_rfl
    have h12 := detBT_seq hPre hMid' (fun c _ ec _ => by subst c; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hPost := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (nwSerPost lenR) (o + (5 + S0.len))
      (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
      (B := fun _ => B₀) (by simpa [Nat.add_assoc] using hbE)
      (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
      (fun _ _ => by simp [nwSerPost, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 5)
    have h123 := detBT_seq h12 hPost
      (fun c _ ec ⟨_, hq1⟩ => by
        subst c
        obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c0
        have rC1 : (execs (nwSerPre w src lenR) c0).data.regs rC = c0.data.regs rC :=
          ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
        have rWR2 : (gMid (execs (nwSerPre w src lenR) c0)).data.regs rWR = w := by
          rw [hq1.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, rWR1]
        have rC2 : (gMid (execs (nwSerPre w src lenR) c0)).data.regs rC = c0.data.regs rC := by
          rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, rC1]
        have hbt := S0.bits_le_time v
        exact ⟨rWR2, by rw [rC2, hq1.1]; simp only [List.nil_append]; exact fits_mono (by omega) hpre0.2.2⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, h123.mono (fun _ h => h) (fun _ _ _ _ => fun _ => trivial)
      (fun c _ ec => by subst c; exact le_rfl) le_rfl⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

private theorem serKeepN_regOut_hndl : SerKeepN regLen regOut :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Touched-address spec for `hndlSerSuf S0 o` (exact mirror of `Touched.NativePhase.natSerHaltT_spec`). -/
theorem hndlSerHaltT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o Hm tS B : Nat) (hB : Hm + tS ≤ B)
    {St : Ty S} (S0 : HSerI w enc regLen St []) (hS0 : HSerIT S0)
    (Pser : St.denote → Prop) (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS)
    (hblk : BlockAt p o (hndlSerSuf S0 o)) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (hndlSerSuf S0 o).length
        (fun c => ∃ u, Pser u ∧ NatSerHaltPre w enc 0 Hm tS St u c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (hndlSerSuf S0 o).length
        (fun c => ∃ u, Pser u ∧ NatSerHaltPre w enc 0 Hm tS St u c) (fun _ => B) := by
  have hpre : BlockAt p o serPreCode := hblk.left
  have hserB : BlockAt p (o + 2) (hwSerCode S0 regX (o + 2)) :=
    blockAt_cons_right hblk (by simp [serPreCode])
  let Pre1 : { u : St.denote // Pser u } → RAMCfg numRegs → Prop :=
    fun up c => NatSerHaltPre w enc 0 Hm tS St up.1 c
  obtain ⟨gH, hgH⟩ := Computational.Proofs.WordRAM.Compile.Phase.blockSpec_choose
      (spec := spec) (w := w) (M := M) (p := p)
      (V := { u : St.denote // Pser u }) (o := o) (len := 2 + (5 + S0.len + 5)) (t := 2 + tS)
      (Pre := Pre1)
      (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      (fun ⟨u, huP⟩ => by
        obtain ⟨gS, hS⟩ := hwSer_block_spec (spec := spec) hw regLen_ge14 S0 M p (o + 2) 0 regX u hserB
        have htu : 5 + S0.time u + 5 ≤ tS := htS u huP
        have h1 : BlockSpec (spec := spec) w M p o 2 (Pre1 ⟨u, huP⟩)
            (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
          block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
            (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
        have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h1
          (block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) htu) (by
            rintro c - ⟨hr, -, hH, hF⟩ - -
            obtain ⟨e1, e2, e3, -, -, e6, e7⟩ := serPreCode_exec c
            have hRC : rC = regC := rfl
            refine ⟨⟨by rw [e3, e6, e7]; exact hr, by rw [hRC, e2, e3],
              by rw [hRC, e2]; exact fits_mono (by omega) hF⟩, by rw [hRC, e1, e2]⟩)
        refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
        rintro c c'' - ⟨-, -, hH, -⟩ - ⟨-, rfl, ws, ⟨rfl, hlenR⟩, hwsL, -, -, -, -, hKeep⟩
        obtain ⟨e1, -, -, -, -, -, -⟩ := serPreCode_exec c
        have hOutR := hKeep regOut serKeepN_regOut_hndl
        have hwf : wordsFor w (S0.bits u).length = (packBits w (S0.bits u)).length :=
          (packBits_length hw (S0.bits u)).symm
        have htu' := htS u huP
        rw [hOutR, e1, hlenR, hwf]
        omega)
  have hS1 : BlockSpec (spec := spec) w M p o 2
      (fun c => ∃ u, Pser u ∧ NatSerHaltPre w enc 0 Hm tS St u c)
      (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
    block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
      (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 2
      (fun c => ∃ u, Pser u ∧ NatSerHaltPre w enc 0 Hm tS St u c) (fun _ => B) :=
    (simple_blockExitsTouched serPreCode hpre rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) (5 + S0.len + 5)
      (fun d => ∃ u, Pser u ∧
        Computational.Proofs.WordRAM.Compile.Codec.SerFPre w enc 0 regX rC (5 + S0.time u + 5) St u d ∧
        d.data.regs regOut = d.data.regs rC ∧ d.data.regs rC + (5 + S0.time u + 5) ≤ B)
      (fun _ => B) := by
    intro T' d c' hpc ⟨u, huP, hpreU, hOutU, hBU⟩ hm
    obtain ⟨gSu, hSu⟩ := hwSer_block_spec (spec := spec) hw regLen_ge14 S0 M p (o + 2) 0 regX u hserB
    have hTch := hwSerCode_blockTouched (spec := spec) hw regLen_ge14 S0 hS0 M p (o + 2) 0 regX u hserB
    have hEx := blockExitsTouched_of_blockSpec hSu
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hSu hTch hpc₁ hpreB hc₂)
    obtain ⟨hpc', ht⟩ := hEx T' d c' hpc ⟨hpreU, hOutU⟩ hm
    exact ⟨hpc', ht.mono hBU⟩
  have hT12 := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨u, huP, hr, -, hH, hF⟩ _ h'
    rw [h']
    obtain ⟨e1, e2, e3, -, -, e6, e7⟩ := serPreCode_exec c
    have hRC : rC = regC := rfl
    have htu := htS u huP
    exact ⟨⟨u, huP, ⟨by rw [e3, e6, e7]; exact hr, by rw [hRC, e2, e3],
      by rw [hRC, e2]; exact fits_mono (by omega) hF⟩, by rw [hRC, e1, e2],
      by rw [hRC, e2]; omega⟩, le_rfl⟩)).toBlockTouched
  have hlenEq : (hndlSerSuf S0 o).length = 2 + (5 + S0.len + 5) := by
    rw [hndlSerSuf_length]; omega
  refine ⟨2 + tS, gH, ?_, hlenEq ▸ hT12⟩
  rw [hlenEq]
  exact block_mono hgH (fun _ _ ⟨u, huP, hpreU⟩ => ⟨⟨u, huP⟩, hpreU⟩)
    (fun _ _ _ ⟨u, huP, hpreU⟩ _ hpost => hpost ⟨u, huP⟩ hpreU) le_rfl

/-- `pairLoadCode dst ++ hndlSerSuf S0 _` suffix witness (`[o, lS)`). -/
theorem pairHndlSerSuf_suffix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS dst Hm tS B : Nat}
    {Rt σ : Ty S} (S0 : HSerI w enc regLen Rt []) (hS0 : HSerIT S0)
    (hlS : lS = 7 + (hndlSerSuf S0 (o + 7)).length)
    (hB : Hm + tS ≤ B) (Pser : Rt.denote → Prop)
    (htS : ∀ r, Pser r → 5 + S0.time r + 5 ≤ tS)
    (hld : BlockAt p o (pairLoadCode dst))
    (hser : BlockAt p (o + 7) (hndlSerSuf S0 (o + 7))) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
              (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
              (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (Fits w dst ∧ c₂.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c₂.data.regs regHp) c₂.data.mem (.prod Rt σ) v
              (c₂.data.mem (c₂.data.regs regFp + dst)) ∧
            c₂.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  obtain ⟨tSH', gH, hH_sp, hH_tch⟩ :=
    hndlSerHaltT_spec (spec := spec) hw M enc p (o + 7) Hm tS B hB S0 hS0 Pser htS hser
  refine glue_suf_spec_touched hlS (pairLoadCode dst) rfl (pairLoadCode_isSimpleAll dst) hld
    (fun c ⟨hd1, hd2, v, hvP, hr, hhp, hF⟩ => ?_) hH_sp hH_tch
  have hpb := repr_prod_bounds hr
  have ht0 := htS v.1 hvP
  obtain ⟨e1, _, e3, _, e5⟩ := pairLoadCode_exec dst c
  refine ⟨pairLoadCode_safe w dst c hd1 (fits_mono (by omega) hF) (fits_mono (by omega) hF),
    pairLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
    ⟨v.1, hvP, by rw [e1, e3, e5]; exact hpb.2.2.2.1, Nat.zero_le _, by rw [e3]; exact hhp, hF⟩⟩

/-- **`hndlHandlePC` phase touched bound at explicit `(hp_cur, hp_next, Hm)`** (exact mirror of
`Touched.NatInvAt.natHandlePC_touched_where_at`). -/
theorem hndlHandlePC_touched_where_at {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : HSerI w enc regLen Rt []) (hSR : HSerIT SR)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {s : σ.denote} {q : Qt.denote} (Pser : Rt.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body)
      (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := hndlHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst with hpcDef
  set Pprog := phaseProg pc body with hPdef
  set lD := natDesLen enc hw LQ hLQ with hlD
  have hWH := hW.2
  have hdst := hL.1; have hHB0 := hL.2.1; have hFB := hL.2.2
  have hinv1 := hinv.1; have hinv2 := hinv.2.1
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hDS := hndlDesSerOK_handleVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB
    tB tD tS LQ hLQ hnQ SR body hlB (fun _ _ => True) Pser
    (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil)))) hPG hW hL hΔ hHm htS
    (fun _ _ => trivial) snap s hinv bs hin hqEnc hqOK hqFit htD
  have h0 : BlockAt Pprog 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
        (hndlSerSuf SR (lD + 5 + lB + 7) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, hndlHandlePC, hlD, List.append_assoc]
    exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, natDesLen])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 5 + lB + 7) (by simp [pairLoadCode])
  have hDesT := ndesPhase_desOKT (spec := wireSpec I) LQ hLQ hnQ hw M Pprog 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = q)
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hqEnc, hq ▸ hqOK, hq ▸ hqFit, hb ▸ htD⟩) h0.left
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, hndlHandlePC, hlD, stStoreCode]
  have hsl : pc.suf.length = 7 + (hndlSerSuf SR (lD + 5 + lB + 7)).length := by
    simp [hpcDef, hndlHandlePC, hlD, pairLoadCode]; omega
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Qt q (c₁.data.mem (FB + 1)))
    (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm)
      rw [hload0, Option.some.injEq] at hload; subst hload
      have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1,
          fits_mono (by show snap.data.regs regHp + tD ≤ Hm + tS; omega) hWH⟩
      exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT h1.left
        (fits_mono (by omega) hFm) (by omega) ⟨rfl, rfl⟩ hDpre
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    (by
      rw [hpl]
      exact pairHndlSerSuf_suffix_spec_touched (spec := wireSpec I) (M := M) (σ := σ)
        hw SR hSR hsl hB Pser htS h3.left h4.left)
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv => by
      have hpcDst : pc.dst = dst := by rw [hpcDef]; rfl
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, v, hPG v hv,
        by rw [d1, ← hpcDst]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4,
        by omega, hWH⟩)
    fuel

/-- **`hndlHandlePC` (1-stage `step`) one-shot `PhaseOKG` + `touched < B` closer** from
`GenOKCFHT (wireAnsPred Ans)` (exact mirror of `PqCanonTouchedAt.natStep_phaseOKG_and_touched_at`). -/
theorem hndlStep_phaseOKG_and_touched_at {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : ExtCodeC O I)
    (FB HB dst room hp_cur hp_next Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S_sig} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : HSerI w enc regLen Rt []) (hSR : HSerIT SR)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {F : Env [σ, Qt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    (htB : F (.cons s (.cons q .nil)) ≤ tB)
    (hfuel : (hndlHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tPre + tB +
      (hndlHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil))) :
    let pc := hndlHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel snap bs cm (.cons s (.cons q .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := hndlHandlePC hw FB room xMax (compLen E EC cm) tD tS LQ hLQ SR dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := hndlDesSerOKG_step_at (I := I) hw M enc Ans FB HB dst room hp_cur hp_next Hm xMax
    (compLen E EC cm) tB tD tS LQ hLQ hnQ SR _ hlB cm rd dec Pser hPG hW hL hΔ hHm htS hOut hinv
    hin hqEnc hqOK hqFit htD
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons q .nil)) htB hfuel id _
    hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  exact hndlHandlePC_touched_where_at (wireAnsPred Ans) hw M enc Ans FB HB dst room hp_cur hp_next
    Hm xMax (compLen E EC cm) tB tD tS hB LQ hLQ hnQ SR hSR _ hlB cm Pser hPG hW hL hΔ hHm htS
    snap hsnap_tch hinv bs hin hqEnc hqOK hqFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

end HSerTouched

/-! ## §2. Query Serializer Touched Bounds, `RedGenOK1HT`, & `HndlTightCert1 (2 ^ 27)` -/

section TightCompileCert

theorem pqKemCcaQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (pqKemCcaQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr () => nserPrefixed_t regQ_ge_13 [true]
      (nserBase_t (S := pqAtomicSig) (w := w) regQ_ge_13 (.pbytes 1568) [])

theorem pqHkdfPrfQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (pqHkdfPrfQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr false => nserPrefixed_t regQ_ge_13 (true :: BitCodec.encode (0 : Nat))
      (pqFlatSer_t regQ_ge_13 (hkdfPrfOracle.dom false) ⟨trivial, trivial, trivial⟩ [])
  | .inr true => nserPrefixed_t regQ_ge_13 (true :: BitCodec.encode (1 : Nat))
      (pqFlatSer_t regQ_ge_13 (hkdfPrfOracle.dom true) ⟨trivial, trivial, trivial, trivial⟩ [])

/-- Non-AEAD/SPQR canonical query tag predicate on `pqKemCcaIface`. -/
@[expose] def HndlKemCcaQueryTag (W : CanonWidths) : pqKemCcaIface.Tag → Prop
  | .inl (.inl t) => CanonAuthPTag W (.inl t)
  | .inl (.inr _) => False
  | .inr () => True

/-- Non-AEAD/SPQR canonical query tag predicate on `pqHkdfPrfIface`. -/
@[expose] def HndlHkdfPrfQueryTag (W : CanonWidths) : pqHkdfPrfIface.Tag → Prop
  | .inl (.inl t) => CanonAuthPTag W (.inl t)
  | .inl (.inr _) => False
  | .inr _ => True

/-- Native answer guard on `pqKemCcaIface` (`nativeAnsA cap` on all 15 fixed-size `PrimTag`s and
`kemCcaSpec`; vacuously `True` on unused `FirstMsgPTag`s). -/
@[expose] def hndlKemCcaNativeAns (cap : ℕ) : AnsPred pqKemCcaIface
  | .inl (.inl t), x, y => pqKemCcaAnsBridge.nativeAnsA cap (.inl (.inl t)) x y
  | .inl (.inr _), _, _ => True
  | .inr (), x, y => pqKemCcaAnsBridge.nativeAnsA cap (.inr ()) x y

/-- Native answer guard on `pqHkdfPrfIface` (`nativeAnsA cap` on all 15 fixed-size `PrimTag`s and
`hkdfPrfSpec`; vacuously `True` on unused `FirstMsgPTag`s). -/
@[expose] def hndlHkdfPrfNativeAns (cap : ℕ) : AnsPred pqHkdfPrfIface
  | .inl (.inl t), x, y => pqHkdfPrfAnsBridge.nativeAnsA cap (.inl (.inl t)) x y
  | .inl (.inr _), _, _ => True
  | .inr c, x, y => pqHkdfPrfAnsBridge.nativeAnsA cap (.inr c) x y

/-- Per-tag `PrimOKCOnHT` transport along a tag-local answer-guard equivalence `hAg` for uniform
`Sr.nativeQueryCode hw cap` (exact mirror of `CanonKiSimLeavesT.primOKCOnG_of_iff_HT`). -/
private theorem primOKCOn_of_iff_HT {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (hSr : PqIfaceQuerySerT Sr)
    {A : AnsPred I} {cap : ℕ} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w cap) (Qx : (I.dom g).denote → Prop)
    (hAg : ∀ x y, B.nativeAnsA cap g x y ↔ A g x y)
    (hencQ : ∀ x, qEnc I g x = BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (qEnc I g x) = some (⟨g, x⟩, [])) :
    PrimOKCOnHT (O := pqAtomicOps) (wireAnsPred A) Qx w M sEnc A
      ((Sr.nativeQueryCode hw cap).gQ g)
      ((Sr.nativeQueryCode hw cap).lQ g)
      ((Sr.nativeQueryCode hw cap).rQ g)
      (fun _ => Comp.query g (.var .zero))
      ((Sr.nativeQueryCode hw cap).XQ g) := by
  have hOn := primOKCOnG_of_iff (O := pqAtomicOps) (M := M) (capG := fun _ => cap)
    Sr hw g hcap Qx hAg hencQ hsplit hdec
  refine ⟨hOn.1, fun Δ => ?_⟩
  obtain ⟨time, htb, okOn⟩ := hOn.2 Δ
  refine ⟨fun ρ => (Sr.nativeQueryCode hw cap).XQ g (envHead ρ),
    fun x ρ' => by simp only [envHead_cons]; exact le_rfl, ?_⟩
  intro p offs dst room o hroom hblk x hxQ ρ' hb
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hEq, hJ⟩ := okOn p offs dst room o hroom hblk x hxQ ρ' hb
    have hle := htb x ρ'
    exact ⟨F, hEq,
      (hJ.mono (fun _ hc => ⟨Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hc.1 hle, hc.2⟩)
        (fun _ _ _ _ hp => ⟨frameDiscipline_mono hp.1 hle, hp.2⟩) hle)⟩
  · simp only [envHead_cons]
    dsimp only [PqIfaceQuerySer.nativeQueryCode] at hroom hblk ⊢
    have hBS : BlockAt p (o + 4) (Sr.serCode g (o + 4)) :=
      Computational.Proofs.WordRAM.Compile.ExprCompile.blockAt_cast _ hblk.left.left.left.left.left.right
        (by simp only [qSeg1, Computational.Proofs.WordRAM.Compile.Prims.loadSlot,
          List.length_append, List.length_cons, List.length_nil])
    have hBG : BlockAt p (o + (4 + Sr.serLen g) + 1)
        (pqLenGuardBlk cap (o + (4 + Sr.serLen g) + 1)) := by
      have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact Computational.Proofs.WordRAM.Compile.ExprCompile.blockAt_cast _ hb'.left.left.left.right
        (by simp only [qSeg1, Computational.Proofs.WordRAM.Compile.Prims.loadSlot,
          List.length_append, List.length_cons, List.length_nil, Sr.serCode_length]; omega)
    have hBD : BlockAt p (o + (4 + Sr.serLen g) + 1 + (5 + 4))
        (B.desCode w hw g (o + (4 + Sr.serLen g) + 1 + 5 + 4)) := by
      have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
      have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
      exact Computational.Proofs.WordRAM.Compile.ExprCompile.blockAt_cast _ hb'.left.right
        (by simp only [qSeg1, qSeg3N, Computational.Proofs.WordRAM.Compile.Prims.loadSlot,
          List.length_append, List.length_cons, List.length_nil, Sr.serCode_length,
          pqLenGuardBlk_length]; omega)
    rw [show o + (4 + Sr.serLen g) + 1 + 5 + 4 = o + (4 + Sr.serLen g) + 1 + (5 + 4) by omega]
      at hBD
    have hG_tag : AGuardTagHT (wireAnsPred A) w M A g p (o + (4 + Sr.serLen g) + 1) 5
        regQ regC regT (fun _ => 4) :=
      AGuardTagHT.iff_tag (fun x' y' => hAg x' y')
        (pqBridge_lenGuard_aGuardTagHT B (wireAnsPred A) hsplit hcap hBG
          (fun x' y' hy => (hAg x' y').mpr hy))
    exact codeQueryN_haltTouched_at_suf (KeepD := (· = regFp)) (wireAnsPred A) hw g
      (Sr.serCode_length g) (pqLenGuardBlk_length cap) (B.desCode_length w hw g)
      serKeepN_regFp_regQ rfl hroom hblk x ρ' _
      (pqQuerySer_serFOKT Sr hSr hw g M p (o + 4) hb hBS)
      (fun n ws ⟨hws, hn⟩ => by
        rw [← hencQ x] at hws hn
        obtain ⟨k, -, he⟩ :=
          Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_spec hw (qEnc I g x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn, he]; simpa using hdec x hxQ)
      hG_tag
      (pqBridge_desFOKNT_of_fits B hw g M p _ hb hBD)
      (Lsuf := fun _ => cap)
      (fun y hy => ⟨layEnc sEnc (B.codLay g) y,
        ⟨rfl, fits_mono ((hAg x y).mpr hy) hcap⟩, (hAg x y).mpr hy, hsplit g x y⟩)
      (L := fun z => (BitCodec.encode (B.toQ g z)).length + cap)
      (tG := fun _ => 4)
      (fun y hy => by
        rw [hsplit g x y, List.length_append, hencQ x]
        exact Nat.add_le_add_left ((hAg x y).mpr hy) _)
      (ndesSlopeTD_mono (B.codLay g) w) le_rfl

/-- Closed `RedGenOK1HT 35` for any 1-stage `pqKemCcaIface` reduction at `hndlKemCcaNativeAns cap`
compiled with `(pqEMF w, pqECNatKemCca w hw0 cap)`. -/
theorem pqKemCca_pqEMF_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqKemCcaIface G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (HndlKemCcaQueryTag W) R)
    (hO : redOpsB pqMFOpB R = true) :
    let hw0 : 0 < w := by omega
    letI := ((pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)).pairCodec
    RedGenOK1HT (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) 35 w RAMMacros.none sEnc
      (hndlKemCcaNativeAns cap) (pqEMF w) (pqECNatKemCca w hw0 cap)
      (reSampR (pqBaseSampFn w hw0) R) := by
  intro hw0
  let f : SampFn pqKemCcaIface := pqBaseSampFn w hw0
  let hI : (reSampI pqKemCcaIface f).smp = pqSampR w hw0 := rfl
  let ws := (pqKemCcaWireSecW W).reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hO' : redOpsB pqMFOpB (reSampR f R) = true := by
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim.redOpsB_reSampR]; exact hO
  have hQ : RedQueriesArgIn (I := reSampI pqKemCcaIface f) (fun g _ => HndlKemCcaQueryTag W g)
      (reSampR f R) :=
    ⟨(queriesArgIn_reSampC (I := pqKemCcaIface) f R.init).mpr
        (QueriesArgIn.of_queriesIn _ hU.init),
     (queriesArgIn_reSampC (I := pqKemCcaIface) f R.handle).mpr
        (QueriesArgIn.of_queriesIn _ hU.handle),
     (queriesArgIn_reSampC (I := pqKemCcaIface) f R.finish).mpr
        (QueriesArgIn.of_queriesIn _ hU.finish)⟩
  have hqc0 := pqQuerySer_queryCodeOKArgOnHT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primKemCca_domain (querySerReSamp (pqKemCcaQuerySer hw0) f)
    (querySerReSamp_t _ f (pqKemCcaQuerySer_t hw0)) ws
    (fun g _ => by rcases g with _ | ⟨⟩ <;> rfl)
    (fun g _ _ => by rcases g with _ | ⟨⟩ <;> rfl) hw0 hcap
    (fun g _ => CanonKemCcaTag W g) (fun g x hg => pqKemCcaW_ofQ_toQ W g hg x)
  have hqc : QueryCodeOKArgOnHT (O := pqAtomicOps) (I := reSampI pqKemCcaIface f)
      (wireAnsPred (hndlKemCcaNativeAns cap)) w RAMMacros.none sEnc
      (hndlKemCcaNativeAns cap) 35 (fun g _ => HndlKemCcaQueryTag W g)
      ((querySerReSamp (pqKemCcaQuerySer hw0) f).nativeQueryCode hw0 cap) := by
    intro g
    cases g with
    | inl tg =>
      cases tg with
      | inl t =>
        exact (primOKCOn_of_iff_HT (A := hndlKemCcaNativeAns cap) (M := RAMMacros.none)
          (querySerReSamp (pqKemCcaQuerySer hw0) f)
          (querySerReSamp_t _ f (pqKemCcaQuerySer_t hw0)) hw0 (.inl (.inl t)) hcap
          (fun _ => HndlKemCcaQueryTag W (.inl (.inl t))) (fun _ _ => Iff.rfl)
          (fun _ => rfl) (fun g' x y => by
            show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
              BitCodec.encode (ws.toQ g' x) ++
                layEnc sEnc ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay g') y
            have hp : BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
                BitCodec.encode (⟨(ansBridgeReSamp pqKemCcaAnsBridge f).toQ g' x,
                  (ansBridgeReSamp pqKemCcaAnsBridge f).ansFwd g' x y⟩ : Σ q : _, _) := by
              rcases g' with _ | ⟨⟩ <;> rfl
            have ht : ws.toQ g' x = (ansBridgeReSamp pqKemCcaAnsBridge f).toQ g' x := by
              rcases g' with _ | ⟨⟩ <;> rfl
            rw [hp, ht]
            exact (ansBridgeReSamp pqKemCcaAnsBridge f).pair_encode_split g' x y)
          (fun x hx => decode_encode_of_retract lawful_primKemCca_domain ws
            (pqKemCcaW_ofQ_toQ W (.inl (.inl t)) hx x))).mono_time
          (fun _ => Nat.le_add_left _ _)
      | inr fm =>
        refine ⟨(hqc0 (.inl (.inr fm))).1, fun Δ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩⟩
        intro _ _ _ _ _ _ _ _ hx; exact hx.elim
    | inr u =>
      cases u
      exact (primOKCOn_of_iff_HT (A := hndlKemCcaNativeAns cap) (M := RAMMacros.none)
        (querySerReSamp (pqKemCcaQuerySer hw0) f)
        (querySerReSamp_t _ f (pqKemCcaQuerySer_t hw0)) hw0 (.inr ()) hcap
        (fun _ => HndlKemCcaQueryTag W (.inr ())) (fun _ _ => Iff.rfl)
        (fun _ => rfl) (fun g' x y => by
          show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
            BitCodec.encode (ws.toQ g' x) ++
              layEnc sEnc ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay g') y
          have hp : BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
              BitCodec.encode (⟨(ansBridgeReSamp pqKemCcaAnsBridge f).toQ g' x,
                (ansBridgeReSamp pqKemCcaAnsBridge f).ansFwd g' x y⟩ : Σ q : _, _) := by
            rcases g' with _ | ⟨⟩ <;> rfl
          have ht : ws.toQ g' x = (ansBridgeReSamp pqKemCcaAnsBridge f).toQ g' x := by
            rcases g' with _ | ⟨⟩ <;> rfl
          rw [hp, ht]
          exact (ansBridgeReSamp pqKemCcaAnsBridge f).pair_encode_split g' x y)
        (fun x hx => decode_encode_of_retract lawful_primKemCca_domain ws
          (pqKemCcaW_ofQ_toQ W (.inr ()) hx x))).mono_time
        (fun _ => Nat.le_add_left _ _)
  exact gen_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w hw0 hI) _ concreteCompMapCfmCode
    (fun g _ => HndlKemCcaQueryTag W g) (reSampR f R)
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

/-- Closed `RedGenOK1HT 35` for any 1-stage `pqHkdfPrfIface` reduction at `hndlHkdfPrfNativeAns cap`
compiled with `(pqEMF w, pqECNatHkdfPrf w hw0 cap)`. -/
theorem pqHkdfPrf_pqEMF_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqHkdfPrfIface G Cd rIn aIn aOut out)
    (hU : RedQueriesIn (HndlHkdfPrfQueryTag W) R)
    (hO : redOpsB pqMFOpB R = true) :
    let hw0 : 0 < w := by omega
    letI := ((pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)).pairCodec
    RedGenOK1HT (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0)) 35 w RAMMacros.none sEnc
      (hndlHkdfPrfNativeAns cap) (pqEMF w) (pqECNatHkdfPrf w hw0 cap)
      (reSampR (pqBaseSampFn w hw0) R) := by
  intro hw0
  let f : SampFn pqHkdfPrfIface := pqBaseSampFn w hw0
  let hI : (reSampI pqHkdfPrfIface f).smp = pqSampR w hw0 := rfl
  let ws := (pqHkdfPrfWireSecW W).reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hO' : redOpsB pqMFOpB (reSampR f R) = true := by
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim.redOpsB_reSampR]; exact hO
  have hQ : RedQueriesArgIn (I := reSampI pqHkdfPrfIface f) (fun g _ => HndlHkdfPrfQueryTag W g)
      (reSampR f R) :=
    ⟨(queriesArgIn_reSampC (I := pqHkdfPrfIface) f R.init).mpr
        (QueriesArgIn.of_queriesIn _ hU.init),
     (queriesArgIn_reSampC (I := pqHkdfPrfIface) f R.handle).mpr
        (QueriesArgIn.of_queriesIn _ hU.handle),
     (queriesArgIn_reSampC (I := pqHkdfPrfIface) f R.finish).mpr
        (QueriesArgIn.of_queriesIn _ hU.finish)⟩
  have hqc0 := pqQuerySer_queryCodeOKArgOnHT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primHkdfPrf_domain (querySerReSamp (pqHkdfPrfQuerySer hw0) f)
    (querySerReSamp_t _ f (pqHkdfPrfQuerySer_t hw0)) ws
    (fun g _ => by rcases g with _ | (_ | _) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | _) <;> rfl) hw0 hcap
    (fun g _ => CanonHkdfPrfTag W g) (fun g x hg => pqHkdfPrfW_ofQ_toQ W g hg x)
  have hsplit' : ∀ g' x y, aEnc (reSampI pqHkdfPrfIface f) g' x y =
      qEnc (reSampI pqHkdfPrfIface f) g' x ++
        layEnc sEnc ((ansBridgeReSamp pqHkdfPrfAnsBridge f).codLay g') y := fun g' x y => by
    show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
      BitCodec.encode (ws.toQ g' x) ++
        layEnc sEnc ((ansBridgeReSamp pqHkdfPrfAnsBridge f).codLay g') y
    have hp : BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
        BitCodec.encode (⟨(ansBridgeReSamp pqHkdfPrfAnsBridge f).toQ g' x,
          (ansBridgeReSamp pqHkdfPrfAnsBridge f).ansFwd g' x y⟩ : Σ q : _, _) := by
      rcases g' with _ | (_ | _) <;> rfl
    have ht : ws.toQ g' x = (ansBridgeReSamp pqHkdfPrfAnsBridge f).toQ g' x := by
      rcases g' with _ | (_ | _) <;> rfl
    rw [hp, ht]
    exact (ansBridgeReSamp pqHkdfPrfAnsBridge f).pair_encode_split g' x y
  have hqc : QueryCodeOKArgOnHT (O := pqAtomicOps) (I := reSampI pqHkdfPrfIface f)
      (wireAnsPred (hndlHkdfPrfNativeAns cap)) w RAMMacros.none sEnc
      (hndlHkdfPrfNativeAns cap) 35 (fun g _ => HndlHkdfPrfQueryTag W g)
      ((querySerReSamp (pqHkdfPrfQuerySer hw0) f).nativeQueryCode hw0 cap) := by
    intro g
    cases g with
    | inl tg =>
      cases tg with
      | inl t =>
        exact (primOKCOn_of_iff_HT (A := hndlHkdfPrfNativeAns cap) (M := RAMMacros.none)
          (querySerReSamp (pqHkdfPrfQuerySer hw0) f)
          (querySerReSamp_t _ f (pqHkdfPrfQuerySer_t hw0)) hw0 (.inl (.inl t)) hcap
          (fun _ => HndlHkdfPrfQueryTag W (.inl (.inl t))) (fun _ _ => Iff.rfl)
          (fun _ => rfl) hsplit'
          (fun x hx => decode_encode_of_retract lawful_primHkdfPrf_domain ws
            (pqHkdfPrfW_ofQ_toQ W (.inl (.inl t)) hx x))).mono_time
          (fun _ => Nat.le_add_left _ _)
      | inr fm =>
        refine ⟨(hqc0 (.inl (.inr fm))).1, fun Δ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, ?_⟩⟩
        intro _ _ _ _ _ _ _ _ hx; exact hx.elim
    | inr c =>
      exact (primOKCOn_of_iff_HT (A := hndlHkdfPrfNativeAns cap) (M := RAMMacros.none)
        (querySerReSamp (pqHkdfPrfQuerySer hw0) f)
        (querySerReSamp_t _ f (pqHkdfPrfQuerySer_t hw0)) hw0 (.inr c) hcap
        (fun _ => HndlHkdfPrfQueryTag W (.inr c)) (fun _ _ => Iff.rfl)
        (fun x => by cases c <;> rfl) hsplit'
        (fun x hx => decode_encode_of_retract lawful_primHkdfPrf_domain ws
          (pqHkdfPrfW_ofQ_toQ W (.inr c) hx x))).mono_time
        (fun _ => Nat.le_add_left _ _)
  exact gen_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w hw0 hI) _ concreteCompMapCfmCode
    (fun g _ => HndlHkdfPrfQueryTag W g) (reSampR f R)
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

/-! ### `NatPhaseOK (2 ^ 20)` for HNDL `init`, `handle` (`hndlHandlePC`), & `finish`, and `HndlTightCert1 (2 ^ 27)` -/

theorem natInitPC_phaseOK20_kem {w FB HB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hdst : dst ≤ 680000) (hlB : lB ≤ 905000) :
    NatPhaseOK (2 ^ 20) 12000 776 dst
      (natInitPC (by omega) FB HB room xMax lB tD tS kemInLay (layW_kemIn (by omega))
        (unitSer w []) dst) := by
  obtain ⟨hsz, hwS, hoffs⟩ := natInitPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB HB room xMax lB tD tS kemInLay (layW_kemIn (by omega))
    kemInLay_noList (by rw [kemInLay_layMaxK]; decide) (unitSer w [])
    (by omega) (fun o ho => sp_unitSer [] o ho)
    (by rw [kemInLay_phaseDesLen, unitSer_len]; omega)
  have hbH := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regHp hHB
  have hbF := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regFp hFB
  rw [kemInLay_phaseDesLen, unitSer_len] at hsz
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

theorem natInitPC_phaseOK20_unit {w FB HB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hdst : dst ≤ 680000) (hlB : lB ≤ 905000) :
    NatPhaseOK (2 ^ 20) 12000 776 dst
      (natInitPC (by omega) FB HB room xMax lB tD tS unitLay (layW_unit w)
        (unitSer w []) dst) := by
  obtain ⟨hsz, hwS, hoffs⟩ := natInitPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB HB room xMax lB tD tS unitLay (layW_unit w)
    rfl (by decide) (unitSer w [])
    (by omega) (fun o ho => sp_unitSer [] o ho)
    (by rw [unitLay_phaseDesLen, unitSer_len]; omega)
  have hbH := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regHp hHB
  have hbF := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regFp hFB
  rw [unitLay_phaseDesLen, unitSer_len] at hsz
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

theorem hndlHandlePC_phaseOK20 (S : Setup) {w FB room xMax lB tD tS dst : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hdst : dst ≤ 680000) (hlB : lB ≤ 905000) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (hndlHandlePC (by omega) FB room xMax lB tD tS (keyIndQLay S) (layW_keyIndQ S hw)
        (hndlKeyIndRSer w []) dst) := by
  have hdQ := keyIndQLay_phaseDesLen_le S
  have hsR := hndlKeyIndRSer_root_len_le w
  obtain ⟨hsz, hwS, hoffs⟩ := hndlHandlePC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS (keyIndQLay S) (layW_keyIndQ S hw)
    (keyIndQLay_noList S) (by rw [keyIndQLay_layMaxK]; decide) (hndlKeyIndRSer w [])
    (by omega) (fun o ho => sp_hndlKeyIndRSer [] o ho) (by omega)
  have hbF := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

theorem natFinishPC_phaseOK20_bool {w FB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hdst : dst ≤ 680000) (hlB : lB ≤ 905000) :
    NatPhaseOK (2 ^ 20) 12000 388 dst
      (natFinishPC (by omega) FB room xMax lB tD tS boolLay (layW_bool w)
        (boolSer w []) dst) := by
  obtain ⟨hsz, hwS, hoffs⟩ := natFinishPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB room xMax lB tD tS boolLay (layW_bool w)
    rfl (by decide) (boolSer w [])
    (by omega) (fun o ho => sp_boolSer [] o ho)
    (by rw [boolLay_phaseDesLen, boolSer_len]; omega)
  have hbF := Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight.wideBits_const_le_388
    (2 ^ 20) regFp hFB
  rw [boolLay_phaseDesLen, boolSer_len] at hsz
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

/-- Unified `RawStats1 (2 ^ 20)` builder from single-pass `compKSB` stats for any 1-stage
HNDL reduction compiled with `(pqEMF w, pqECNatReSamp w hw0 f hI Sr cap)`. -/
theorem rawStats1_of_ksb {ιT ιW κ : Type} {T : OracleSpec ιT} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {I : Iface pqAtomicSig T} {B : PqIfaceAnsBridge I Wspec}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {w cap L1 L2 L3 W_sum Q_cnt H_cnt : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : cap ≤ 2 ^ 20)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (R₀ : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hpc1 : NatPhaseOK (2 ^ 20) 12000 776 3 rc.init)
    (hpc2 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.step)
    (hpc3 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.fin)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true)
    (hk3 : compKSB K3 R₀.finish = true)
    {litW : Nat} (hLit : compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish ≤ litW)
    (hL1 : K1.len + 420 * K1.qrys + 12001 ≤ L1)
    (hL2 : K2.len + 420 * K2.qrys + 12001 ≤ L2)
    (hL3 : K3.len + 420 * K3.qrys + 12001 ≤ L3)
    (hL20 : L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20)
    (hR1 : 3 + 7 * K1.nodes ≤ 2 ^ 20)
    (hR2 : 3 + 7 * K2.nodes ≤ 2 ^ 20)
    (hR3 : 3 + 7 * K3.nodes ≤ 2 ^ 20)
    (hW : 1552 + litW + (K1.opW + K2.opW + K3.opW) +
      (K1.samps + K2.samps + K3.samps) * (47 * 386) +
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W_sum)
    (hQ : K1.qrys + K2.qrys + K3.qrys ≤ Q_cnt)
    (hH : Q_cnt + 3 ≤ H_cnt) :
    RawStats1 (2 ^ 20) L1 L2 L3 W_sum Q_cnt H_cnt 0
      (withKindFuels (compileRedB 35 w (pqEMF w)
        (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f R₀) rc) ks) := by
  have hw0 : 0 < w := by omega
  have hcapFit : cap < 2 ^ w := by
    calc cap ≤ 2 ^ 20 := hcap
      _ < 2 ^ 64 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  obtain ⟨hN₀, hwN₀, hNN, hcapWC, hnfbN⟩ := wordCap_bounds_of_w64 hw64 hw192 hcapFit
  have hcapN : cap ≤ wordCap w := le_trans hcap hNN
  have mkP : ∀ {Γ t Wpc L} (c : Comp pqAtomicOps I Γ t) (pc : PhaseCode) {K : KStats},
      NatPhaseOK (2 ^ 20) 12000 Wpc 3 pc → PhaseCodeNoQHM pc → compKSB K c = true →
      K.len + 420 * K.qrys + 12001 ≤ L → L ≤ 2 ^ 20 → 3 + 7 * K.nodes ≤ 2 ^ 20 →
      let cm := reSampC f c
      let EC := pqECNatReSamp w hw0 f hI Sr cap
      (compilePhase w (pqEMF w) EC pc cm).length ≤ L ∧
        wideSum (2 ^ 20) (compilePhase w (pqEMF w) EC pc cm) ≤
          Wpc + compLitW c + K.opW +
            K.samps * (47 * 386) + K.qrys * (5 * 386) ∧
        countQuery (compilePhase w (pqEMF w) EC pc cm) ≤ K.qrys ∧
        countHalt (compilePhase w (pqEMF w) EC pc cm) ≤ K.qrys + 1 ∧
        countMacro (compilePhase w (pqEMF w) EC pc cm) = 0 := by
    intro Γ t Wpc L c pc K hpc hno hk hll hL hrr cm EC
    obtain ⟨hN, hLen, hS, hQ', hO⟩ := compKS_bounds_of_ksb hk
    change compOpW pqOpW1954 c ≤ K.opW at hO
    have hcl := compLen_pqECNatReSamp_le (cap := cap) hw64 f hI Sr cm
    have hcr := compReq_pqECNatReSamp_le_nodes (cap := cap) hw64 f hI Sr cm
    rw [pqTightCompLen_reSampC, compQueries_reSampC] at hcl
    rw [compNodes_reSampC] at hcr
    obtain ⟨pl, pw, pq, ph, pm⟩ :=
      compilePhase_raw_pqEMF hw64 hw192 hN₀ hwN₀ hNN le_rfl hcapN f hI Sr hSr hpc hno cm
        (by omega) (by omega)
    rw [compLitW_reSampC, compOpW_reSampC, compSamps_reSampC, compQueries_reSampC] at pw
    rw [compQueries_reSampC] at pq ph
    have hmS : compSamps c * (47 * natFieldBits (wordCap w)) ≤ K.samps * (47 * 386) :=
      Nat.mul_le_mul hS (Nat.mul_le_mul_left 47 hnfbN)
    have hmQ : compQueries c * (5 * natFieldBits (wordCap w)) ≤ K.qrys * (5 * 386) :=
      Nat.mul_le_mul hQ' (Nat.mul_le_mul_left 5 hnfbN)
    dsimp only [cm, EC] at *
    exact ⟨by omega, by omega, by omega, by omega, pm⟩
  obtain ⟨l1, w1, q1, h1, m1⟩ := mkP R₀.init rc.init hpc1 hno1 hk1 hL1 hL20.1 hR1
  obtain ⟨l2, w2, q2, h2, m2⟩ := mkP R₀.handle rc.step hpc2 hno2 hk2 hL2 hL20.2.1 hR2
  obtain ⟨l3, w3, q3, h3, m3⟩ := mkP R₀.finish rc.fin hpc3 hno3 hk3 hL3 hL20.2.2 hR3
  exact rawStats1_of_compileRedB 35 w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap)
    (reSampR f R₀) rc ks l1 l2 l3
    (show wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          wideSum (2 ^ 20) (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ W_sum by
      omega)
    (show countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countQuery (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ Q_cnt by
      omega)
    (show countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countHalt (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ H_cnt by
      omega)
    (show countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.init (reSampC f R₀.init)) +
          countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.step (reSampC f R₀.handle)) +
          countMacro (compilePhase w (pqEMF w) (pqECNatReSamp w hw0 f hI Sr cap) rc.fin (reSampC f R₀.finish)) ≤ 0 by
      rw [m1, m2, m3])

/-- Unified `HndlTightCert1 (2 ^ 27)` builder from single-pass `compKSB` stats for any 1-stage
HNDL reduction compiled with `(pqEMF w, pqECNatReSamp w hw0 f hI Sr cap)`. -/
theorem hndlTightCert1_of_ksb {ιT ιW κ : Type} {T : OracleSpec ιT} {Wspec : OracleSpec ιW}
    [BitCodec Wspec.Domain] [BitCodec (Σ q : Wspec.Domain, Wspec.Range q)]
    {I : Iface pqAtomicSig T} {B : PqIfaceAnsBridge I Wspec}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {w cap L1 L2 L3 W_sum Q_cnt H_cnt : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : cap ≤ 2 ^ 20)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega))
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (R₀ : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hpc1 : NatPhaseOK (2 ^ 20) 12000 776 3 rc.init)
    (hpc2 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.step)
    (hpc3 : NatPhaseOK (2 ^ 20) 12000 388 3 rc.fin)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    {K1 K2 K3 : KStats}
    (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true)
    (hk3 : compKSB K3 R₀.finish = true)
    {litW : Nat} (hLit : compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish ≤ litW)
    (hL1 : K1.len + 420 * K1.qrys + 12001 ≤ L1)
    (hL2 : K2.len + 420 * K2.qrys + 12001 ≤ L2)
    (hL3 : K3.len + 420 * K3.qrys + 12001 ≤ L3)
    (hL20 : L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20)
    (hR1 : 3 + 7 * K1.nodes ≤ 2 ^ 20)
    (hR2 : 3 + 7 * K2.nodes ≤ 2 ^ 20)
    (hR3 : 3 + 7 * K3.nodes ≤ 2 ^ 20)
    (hW : 1552 + litW + (K1.opW + K2.opW + K3.opW) +
      (K1.samps + K2.samps + K3.samps) * (47 * 386) +
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W_sum)
    (hQ : K1.qrys + K2.qrys + K3.qrys ≤ Q_cnt)
    (hH : Q_cnt + 3 ≤ H_cnt)
    (hReloc : 2 * (L1 + L2 + L3) + 32 * Q_cnt + 3 * H_cnt + 221 < 2 ^ 20)
    (hDTight : max (max 76 (18 + 42)) (33 + (2 * 20 + 2)) * (L1 + L2 + L3) + W_sum +
      (1500 + 2 * 192 + 15 * (2 * 20 + 2)) * Q_cnt +
      (140 + 2 * (2 * 20 + 2)) * H_cnt ≤ 2 ^ 27) :
    HndlTightCert1 (2 ^ 27)
      (withKindFuels (compileRedB 35 w (pqEMF w)
        (pqECNatReSamp w (by omega) f hI Sr cap) (reSampR f R₀) rc) ks) :=
  HndlTightCert1.of_raw
    (rawStats1_of_ksb hw64 hw192 hcap f hI Sr hSr R₀ rc ks hpc1 hpc2 hpc3 hno1 hno2 hno3
      hk1 hk2 hk3 hLit hL1 hL2 hL3 hL20 hR1 hR2 hR3 hW hQ hH)
    natFieldBits_two_pow_20_le (by decide) (by decide) hReloc hDTight

end TightCompileCert

/-! ## §3. Honest-Response Induction, Answer-Fit Bridges, `RAMWidthOK`, & `reSampR` Preservation -/

section SharedRuntimeBridges

/-- Generic fuel induction proving `HndlRAMHandleLoopHonestResp` from any snapshot invariant
`Inv fuel rem snap` preserved across honest-oracle handler steps. -/
theorem hndlHandleLoopHonestResp_of_inv {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ) (ansA : G.Domain → ℕ)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop)
    (Inv : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hStep : ∀ fuel rem snap, Inv (fuel + 1) rem snap →
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW
            (evalRAMPhase (spec := W_chal) wd M R.handleP
              (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ ansA t ∧
          Inv fuel (Function.update rem k (rem k - 1)) p.2) :
    ∀ fuel rem snap, Inv fuel rem snap →
      HndlRAMHandleLoopHonestResp w R wd M K n ansA honestW fuel rem snap
  | 0, _, _, _ => trivial
  | fuel + 1, rem, snap, hInv => fun t k hkind hrem hq p hp => by
      obtain ⟨hCan, hLen, hInv'⟩ := hStep fuel rem snap hInv t k hkind hrem hq p hp
      exact ⟨hCan, hLen, hndlHandleLoopHonestResp_of_inv w R wd M K n ansA honestW Inv hStep
        fuel (Function.update rem k (rem k - 1)) p.2 hInv'⟩

/-- Generic `HndlRAMHandleChainHonestResp` constructor from an init invariant + step preservation. -/
theorem hndlHandleChainHonestResp_of_inv {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (n : ℕ) (ansA : G.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W_chal.Domain) → W_chal.Range q → Prop)
    (Inv : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hInit : ∀ x : In, honestIn x →
      ∀ p₀ ∈ supportHonest honestW
          (evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
            (w.cIn.encode x)),
        Inv qFuel counts p₀.2)
    (hStep : ∀ fuel rem snap, Inv (fuel + 1) rem snap →
      ∀ (t : G.Domain) (k : Fin K),
        w.game.kind t = k.val → 0 < rem k → (w.game.encQ t).length ≤ n →
        ∀ p ∈ supportHonest honestW
            (evalRAMPhase (spec := W_chal) wd M R.handleP
              (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
          p.1 = BitCodec.encode (w.game.decR t p.1) ∧
          p.1.length ≤ ansA t ∧
          Inv fuel (Function.update rem k (rem k - 1)) p.2) :
    HndlRAMHandleChainHonestResp w R wd M K qFuel counts n ansA honestIn honestW :=
  fun x hx p₀ hp₀ =>
    hndlHandleLoopHonestResp_of_inv w R wd M K n ansA honestW Inv hStep qFuel counts p₀.2
      (hInit x hx p₀ hp₀)

/-- Every `KemCcaAnsHonest` oracle answer satisfies `ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget`. -/
theorem kemCcaAnsHonest_shortAnsAt :
    ∀ (q : (primSpec + kemCcaSpec).Domain) (a : (primSpec + kemCcaSpec).Range q),
      KemCcaAnsHonest q a → ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget q a := by
  intro q a hH
  rw [pqChalAnsBudget_eq_kemCca]
  rcases q with q | q
  · rw [shortAnsAt_sum_inl_iff]
    obtain ⟨P, hP, hSpqr, ha⟩ := hH
    exact primImpl_shortAnsAt hP hSpqr q a ha
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sigmaCodec_iff]
    rcases a with _ | ss
    · change (BitCodec.encode (none : Option Bytes)).length ≤ 2 ^ 17
      decide
    · change (BitCodec.encode (some ss : Option Bytes)).length ≤ 2 ^ 17
      rw [encode_option_some_len]
      have hb := encode_bytes_len ss
      have hss : ss.length = 32 := hH
      omega

/-- Every `HkdfPrfAnsHonest` oracle answer satisfies `ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget`. -/
theorem hkdfPrfAnsHonest_shortAnsAt :
    ∀ (q : (primSpec + hkdfPrfSpec).Domain) (a : (primSpec + hkdfPrfSpec).Range q),
      HkdfPrfAnsHonest q a → ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget q a := by
  intro q a hH
  rw [pqChalAnsBudget_eq_hkdfPrf]
  rcases q with q | q
  · rw [shortAnsAt_sum_inl_iff]
    obtain ⟨P, hP, hSpqr, ha⟩ := hH
    exact primImpl_shortAnsAt hP hSpqr q a ha
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_sigmaCodec_iff]
    rcases a with ⟨rk, ck, pq⟩
    obtain ⟨h1, h2, h3⟩ := hH
    have hd := encode_drKey_len_of_32 (dk := ⟨rk, ck, pq⟩) ⟨h1, h2, h3⟩
    change (BitCodec.encode (⟨rk, ck, pq⟩ : DRKey)).length ≤ 2 ^ 17
    omega

/-- `ShortAnsAt` pullback into `hndlKemCcaNativeAns keyIndAnsCap` (`2 ^ 17`) along
`((pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)).wireIso`. -/
theorem shortAnsAt_pqChal_to_hndlKemCcaNativeAns (W : CanonWidths) {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + kemCcaSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      ShortAnsAt (primSpec + kemCcaSpec) pqChalAnsBudget (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlKemCcaNativeAns keyIndAnsCap g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws g x a' hSA
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let e := ws.wireIso
  let y := e.ansBack ⟨g, x⟩ a'
  have hiff : (BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ :
        Σ q : (primSpec + kemCcaSpec).Domain, _)).length ≤
      (BitCodec.encode (ws.toQ g x)).length + pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    (shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x⟩ a').mp hSA
  have hp : BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ :
        Σ q : (primSpec + kemCcaSpec).Domain, _) =
      BitCodec.encode (⟨(ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).toQ g x,
        (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).ansFwd g x y⟩ :
          Σ q : (primSpec + kemCcaSpec).Domain, _) := by
    rcases g with _ | ⟨⟩ <;> rfl
  have ht : ws.toQ g x =
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).toQ g x := by
    rcases g with _ | ⟨⟩ <;> rfl
  have hc : (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).codLay g =
      pqKemCcaAnsBridge.codLay g := by
    rcases g with _ | ⟨⟩ <;> rfl
  rw [hp, ht, (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).pair_encode_split g x y,
    hc, List.length_append] at hiff
  have hlay : (layEnc sEnc (pqKemCcaAnsBridge.codLay g) y).length ≤
      pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    Nat.le_of_add_le_add_left hiff
  rcases g with (t | fm) | ⟨⟩
  · have hbud : pqChalAnsBudget (e.toQ ⟨.inl (.inl t), x⟩) ≤ keyIndAnsCap := by
      cases t with
      | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | _ => show 2 ^ 17 ≤ keyIndAnsCap; decide
    exact hlay.trans hbud
  · trivial
  · exact hlay.trans (show 2 ^ 17 ≤ keyIndAnsCap by decide)

/-- `ShortAnsAt` pullback into `hndlHkdfPrfNativeAns keyIndAnsCap` (`2 ^ 17`) along
`((pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)).wireIso`. -/
theorem shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns (W : CanonWidths) {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + hkdfPrfSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      ShortAnsAt (primSpec + hkdfPrfSpec) pqChalAnsBudget (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlHkdfPrfNativeAns keyIndAnsCap g x (ws.wireIso.ansBack ⟨g, x⟩ a') := by
  intro ws g x a' hSA
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let e := ws.wireIso
  let y := e.ansBack ⟨g, x⟩ a'
  have hiff : (BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ :
        Σ q : (primSpec + hkdfPrfSpec).Domain, _)).length ≤
      (BitCodec.encode (ws.toQ g x)).length + pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    (shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x⟩ a').mp hSA
  have hp : BitCodec.encode (⟨ws.toQ g x, ws.ansFwd g x y⟩ :
        Σ q : (primSpec + hkdfPrfSpec).Domain, _) =
      BitCodec.encode (⟨(ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)).toQ g x,
        (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)).ansFwd g x y⟩ :
          Σ q : (primSpec + hkdfPrfSpec).Domain, _) := by
    rcases g with _ | (_ | _) <;> rfl
  have ht : ws.toQ g x =
      (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)).toQ g x := by
    rcases g with _ | (_ | _) <;> rfl
  have hc : (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)).codLay g =
      pqHkdfPrfAnsBridge.codLay g := by
    rcases g with _ | (_ | _) <;> rfl
  rw [hp, ht, (ansBridgeReSamp pqHkdfPrfAnsBridge (pqBaseSampFn w hw0)).pair_encode_split g x y,
    hc, List.length_append] at hiff
  have hlay : (layEnc sEnc (pqHkdfPrfAnsBridge.codLay g) y).length ≤
      pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    Nat.le_of_add_le_add_left hiff
  rcases g with (t | fm) | (⟨⟩ | ⟨⟩)
  · have hbud : pqChalAnsBudget (e.toQ ⟨.inl (.inl t), x⟩) ≤ keyIndAnsCap := by
      cases t with
      | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | _ => show 2 ^ 17 ≤ keyIndAnsCap; decide
    exact hlay.trans hbud
  · trivial
  · exact hlay.trans (show 2 ^ 17 ≤ keyIndAnsCap by decide)
  · exact hlay.trans (show 2 ^ 17 ≤ keyIndAnsCap by decide)

theorem kemCcaAnsHonest_to_hndlKemCcaNativeAns (W : CanonWidths) {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqKemCcaWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + kemCcaSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      KemCcaAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlKemCcaNativeAns keyIndAnsCap g x (ws.wireIso.ansBack ⟨g, x⟩ a') :=
  fun g x a' hH => shortAnsAt_pqChal_to_hndlKemCcaNativeAns W hw0 g x a'
    (kemCcaAnsHonest_shortAnsAt _ _ hH)

theorem hkdfPrfAnsHonest_to_hndlHkdfPrfNativeAns (W : CanonWidths) {w : ℕ} (hw0 : 0 < w) :
    let ws := (pqHkdfPrfWireSecW W).reSamp (pqBaseSampFn w hw0)
    letI := ws.domCodec
    letI := ws.pairCodec
    ∀ g x (a' : (primSpec + hkdfPrfSpec).Range (ws.wireIso.toQ ⟨g, x⟩)),
      HkdfPrfAnsHonest (ws.wireIso.toQ ⟨g, x⟩) a' →
      hndlHkdfPrfNativeAns keyIndAnsCap g x (ws.wireIso.ansBack ⟨g, x⟩ a') :=
  fun g x a' hH => shortAnsAt_pqChal_to_hndlHkdfPrfNativeAns W hw0 g x a'
    (hkdfPrfAnsHonest_shortAnsAt _ _ hH)

/-- Any DSL `KeyIndResponse` whose exact-bit length is `≤ nIO + 10000000` serializes via
`hndlKeyIndRSer` well within `pqCanonTSMax nIO = 100 * (nIO + 1) + 3400000000`. -/
theorem hndlKeyIndRSer_time_le_tsMax {S : Setup} {w nIO : ℕ}
    (r : ((pqKeyIndCodec S).R).denote)
    (hlen : ((hndlKeyIndRSer w []).bits r).length ≤ nIO + 10000000) :
    5 + (hndlKeyIndRSer w []).time r + 5 ≤ pqCanonTSMax nIO := by
  have ht := hndlKeyIndRSer_time_le w (S := S) (by decide : ([] : List Bool).length ≤ 2)
    (KeyIndQuery.roQuery (S := S) []) r
  rw [← Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer.hndlKeyIndRSer_bits w []
    (KeyIndQuery.roQuery (S := S) []) r] at ht
  dsimp only [pqCanonTSMax]
  omega

/-- Extract `RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO` directly from any
`HndlLinkGameCtx` (`RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO`) whenever
`q_off ≤ b.q_ro + b.q_roRoot`. -/
theorem ramWidthOK_two_ramTimeMin_of_addr {S : Setup} {b : QueryBudget}
    {w q_off T_A nIO : ℕ} (hq : q_off ≤ b.q_ro + b.q_roRoot)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) :
    RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO := by
  unfold RAMWidthOK at hOK ⊢
  have hle : 2 * pqxdhRAMTimeMin S b q_off nIO ≤ 16 * pqxdhAddrBudget S b T_A nIO := by
    have h2 := Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge.pqxdhRAMTimeMin_le_addrBudget
      S b hq T_A nIO
    omega
  have hmul : (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1) ≤
      (16 * pqxdhAddrBudget S b T_A nIO + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul_right (w + 1) (by omega)
  exact le_trans (Nat.succ_le_succ (Nat.log_mono_right hmul)) hOK

/-- `DEqS` preservation for `reSampR (pqBaseSampFn w hw0)` on any `pqKemCcaIface` reduction. -/
theorem eval_reSampR_deq_kemCca {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {w : ℕ} (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps pqKemCcaIface G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => pqKemCcaIface.fwdU n)
      ((reSampR (pqBaseSampFn w hw0) R).eval A x) (R.eval A x) :=
  eval_reSampR (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0) R A x

/-- `DEqS` preservation for `reSampR (pqBaseSampFn w hw0)` on any `pqHkdfPrfIface` reduction. -/
theorem eval_reSampR_deq_hkdfPrf {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {w : ℕ} (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps pqHkdfPrfIface G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => pqHkdfPrfIface.fwdU n)
      ((reSampR (pqBaseSampFn w hw0) R).eval A x) (R.eval A x) :=
  eval_reSampR (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0) R A x

end SharedRuntimeBridges

/-! ## §4. Shared Oracle-Independent Phase, Loop, and Kernel-Simulation Helpers -/

section SharedCompilationHelpers

theorem ramWordWindow_pos {w : ℕ} (h : RAMWordWindow w) : 0 < w := by
  have := h.1; omega

theorem ramWordWindow_ge64 {w : ℕ} (h : RAMWordWindow w) : 64 ≤ w := h.1

theorem ramWordWindow_ge8 {w : ℕ} (h : RAMWordWindow w) : 8 ≤ w := by
  have := h.1; omega

theorem ramWordWindow_le192 {w : ℕ} (h : RAMWordWindow w) : w ≤ 192 := h.2

theorem inOK_of_le_nIO_hndl {S : Setup} {b : QueryBudget} {w nIO : ℕ}
    (hw64 : 64 ≤ w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (bs : List Bool) (hbs : bs.length ≤ nIO) :
    InOK w (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.pqCanonHB w nIO) bs := by
  have hsp := Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have hlt : nIO < Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace S b b.q_ro nIO := by
    unfold Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec.canonSpace; omega
  have hFit : Fits w bs.length := by unfold Fits; omega
  have hp : (packBits w bs).length = wordsFor w bs.length :=
    packBits_length (W := w) (by omega) bs
  have hwf : wordsFor w bs.length ≤ wordsFor w nIO := by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]
    exact Nat.div_le_div_right (by omega)
  refine ⟨hFit, ?_⟩
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.pqCanonHB,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.pqCanonFB]
  omega

theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD boolLay w 1 ≤ 70 * (nIO + 1) + 30000 := by
  simp only [ndesSlopeTD, boolLay,
    Computational.Proofs.WordRAM.Native.DesSlope.laySlope,
    Computational.Proofs.WordRAM.Native.DesSlope.layConst]
  omega

theorem card_touched_le_of_lt {s : Finset ℕ} {B : ℕ} (h : ∀ a ∈ s, a < B) :
    s.card ≤ B := by
  have hsub : s ⊆ Finset.range B := fun a ha => Finset.mem_range.mpr (h a ha)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

theorem wireEval_wk1_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 c)
      (.cons a (.cons b ρ)) = wireEval c (.cons a ρ) :=
  Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c _ (.cons a ρ)
    (.cons a (.cons b ρ)) (fun v => by cases v <;> rfl)

theorem envGet_zero_loc {A : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (a : A.denote) (ρ : Env Γ) : (Env.cons a ρ).get .zero = a := rfl

theorem envGet_succ_loc {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (a : A.denote) (ρ : Env Γ) (v : _root_.ReductionDsl.Var Γ B) :
    (Env.cons a ρ).get (.succ v) = ρ.get v := rfl

theorem mem_gsupp_dispatchKeyIndQ_ro {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {A : AnsPred I} (S : Setup)
    {σ R : Ty pqAtomicSig}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    {st : σ.denote} (sec : Bytes) {v : R.denote}
    (hv : v ∈ gsupp I A (wireEval
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.dispatchKeyIndQ
        S (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))) :
    v ∈ gsupp I A (wireEval a10 (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)))) := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.dispatchKeyIndQ,
    wireEval, pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc,
    _root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0, envGet_zero_loc, envGet_succ_loc] at hv
  simp only [wireEval_wk1_loc] at hv
  exact hv

theorem phaseOKG_mono_rel {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {Ans : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cm : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel Rel' : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hR : ∀ a b, Rel a b → Rel' a b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel' := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, hF, hsuf⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, hF, fun v c' hpc hf hv =>
      let r := hsuf v c' hpc hf hv
      ⟨r.1, r.2.1, r.2.2.1, hR _ _ r.2.2.2⟩⟩

/-- Generic `natFinishPC` `PhaseOKG ∧ (touched < B)` closer returning exact bit equality
`p.1 = SO.bits o` (mirror of `CanonKiSimLeavesT.natFin_phaseOKG_bits_and_touched_at`). -/
theorem natFin_phaseOKG_bits_and_touched_at
    {ι : Type} {T : OracleSpec ι} {J : Iface pqAtomicSig T}
    [cDom : BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [cPair : BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : ℕ} (hw : 0 < w) (Ans : AnsPred J)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps J)
    (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty pqAtomicSig} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w sEnc regLen Ot []) (hSO : NSerIT SO)
    (cm : Comp pqAtomicOps J [σ, Bt] Ot) {F : Env [σ, Bt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w RAMMacros.none sEnc Ans
      (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room)
    (Pser : Ot.denote → Prop) {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp J Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w sEnc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc sEnc LB b) (hbOK : LayOK sEnc LB b) (hbFit : ValFitsW w sEnc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD)
    (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tPre +
      tB + (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w sEnc Ans cm (.cons s (.cons b .nil))) :
    let pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
    PhaseOKG w RAMMacros.none sEnc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => p.1 = SO.bits o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := desSerOKG_of_V
    (Computational.Proofs.WordRAM.Native.PqPhaseCodecAt.natDesSerOK_finishVR_at
      hw RAMMacros.none sEnc FB HB dst room hp_cur Hm xMax (compLen E EC cm) tB tD tS LB hLB hnB SO _
      hlB (fun bs' o => bs' = SO.bits o) Pser _ hPG hW hL hΔ htS (fun _ _ => rfl) snap s hinv bs
      hin hbEnc hbOK hbFit htD)
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq
    snap bs (.cons s (.cons b .nil)) htB hfuel id _ hds hfits, ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) :=
    blockAt_append _ _ _
  exact Computational.Proofs.WordRAM.Compile.Touched.NatInvAt.natFinishPC_touched_where_at
    (wireAnsPred Ans) hw RAMMacros.none sEnc Ans FB HB dst room hp_cur Hm xMax (compLen E EC cm)
    tB tD tS hB LB hLB hnB SO hSO _ hlB cm Pser hPG hW hL hΔ htS snap hsnap_tch hinv bs hin
    hbEnc hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk) fuel

theorem hndlHp_step0_arith {base c0 c1 mOn n cHdl : ℕ}
    (hHdl : cHdl ≤ 50000 * (mOn + 1)) :
    let d0 := 8000 * (1000 * (mOn + 1)) + 4000000000 * (mOn + 1) + 250 * (n + 1) + 6800050000 + 18 * (n + 1)
    let d1 := 8000 * 1000 + 400000000 + 150 * (n + 1) + 400000 + 18 * (n + 1)
    (base + c0 * d0 + c1 * d1) +
      ((70 * (n + 1) + 30000) + (35 * cHdl + (3999000000 * (mOn + 1) + 150 * (n + 1)))) ≤
    base + (c0 + 1) * d0 + c1 * d1 := by
  intro d0 d1
  have hm : (c0 + 1) * d0 = c0 * d0 + d0 := by rw [Nat.add_mul, one_mul]
  rw [hm]
  dsimp only [d0]
  omega

theorem hndlHp_step1_arith {base c0 c1 mOn n : ℕ} :
    let d0 := 8000 * (1000 * (mOn + 1)) + 4000000000 * (mOn + 1) + 250 * (n + 1) + 6800050000 + 18 * (n + 1)
    let d1 := 8000 * 1000 + 400000000 + 150 * (n + 1) + 400000 + 18 * (n + 1)
    (base + c0 * d0 + c1 * d1) +
      ((70 * (n + 1) + 30000) + (35 * 500 + (49 * (n + 1) + 9100000))) ≤
    base + c0 * d0 + (c1 + 1) * d1 := by
  intro d0 d1
  have hm : (c1 + 1) * d1 = c1 * d1 + d1 := by rw [Nat.add_mul, one_mul]
  rw [hm]
  dsimp only [d1]
  omega

theorem compilePhase_hndlHandlePC_tS_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {w : ℕ} (hw : 0 < w)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (FB room xMax lB tD tS₁ tS₂ : ℕ) {Qt Rt : Ty pqAtomicSig}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (SR : HSerI w sEnc regLen Rt [])
    (dst : ℕ) {σ : Ty pqAtomicSig} (cm : Comp pqAtomicOps I [σ, Qt] (.prod Rt σ)) :
    compilePhase w E EC (hndlHandlePC hw FB room xMax lB tD tS₁ LQ hLQ SR dst) cm =
      compilePhase w E EC (hndlHandlePC hw FB room xMax lB tD tS₂ LQ hLQ SR dst) cm := rfl

theorem reSampR_handle_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    (reSampR f R).handle = reSampC f R.handle := rfl

theorem queries_reSampR_parts {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (f : SampFn I) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    (reSampR f R).init.queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
      R.init.queries (fun _ => 1) (fun _ => 0) ∧
    (reSampR f R).handle.queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
      R.handle.queries (fun _ => 1) (fun _ => 0) ∧
    (reSampR f R).finish.queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
      R.finish.queries (fun _ => 1) (fun _ => 0) :=
  ⟨Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC (f := f) _ _ R.init,
   Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC (f := f) _ _ R.handle,
   Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC (f := f) _ _ R.finish⟩

theorem evalDistEq_bind_right_of_support_loc {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (hfg : ∀ a ∈ support mx, f a =ᵈ g a) :
    mx >>= f =ᵈ mx >>= g := by
  classical
  have hEq : mx >>= f = mx >>= fun a => if a ∈ support mx then f a else g a :=
    bind_congr_of_forall_mem_support mx fun a ha => by simp [ha]
  rw [hEq]
  refine EvalDistEq.bind_right mx fun a => ?_
  by_cases ha : a ∈ support mx
  · simp [ha, hfg a ha]
  · simp [ha]

theorem evalRAMPhase_withKindFuels_init {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (c w : ℕ) (M : RAMMacros)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List ℕ) (bs : List Bool) :
    evalRAMPhase (spec := W) w M
      (withKindFuels (compileRedB c w E EC R rc) ks).initP
      (withKindFuels (compileRedB c w E EC R rc) ks).tInit
      (RAMSnapshot.empty (withKindFuels (compileRedB c w E EC R rc) ks).r) bs =
    evalRAMPhase (spec := W) w M
      (compileRedB c w E EC R rc).initP (compileRedB c w E EC R rc).tInit
      (RAMSnapshot.empty numRegs) bs := rfl

theorem evalRAMPhase_withKindFuels_handle {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    (c w : ℕ) (M : RAMMacros)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List ℕ)
    (game : GameWireCodec G) (t : G.Domain) (snap : RAMSnapshot numRegs) :
    evalRAMPhase (spec := W) w M
      (withKindFuels (compileRedB c w E EC R rc) ks).handleP
      (stepFuel w (withKindFuels (compileRedB c w E EC R rc) ks).tStep
        (withKindFuels (compileRedB c w E EC R rc) ks).tStepK game t)
      snap (game.encQ t) =
    evalRAMPhase (spec := W) w M
      (compilePhase w E EC rc.step R.handle)
      (stepFuel w (Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel c rc.step R.handle) ks game t)
      snap (game.encQ t) := rfl

theorem runRAMHandleLoop_coup_byKind {ιG ιW : Type} {G' : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {aOut' σ ιD : Type} {D : OracleSpec ιD} {r : ℕ}
    (w : ℕ) (M : RAMMacros) (handleP : MainSecurity.RAMProgram r) (tStep : G'.Domain → ℕ)
    (game : GameWireCodec G') (hK2 : ∀ t, game.kind t < 2)
    (cAOut : MainSecurity.WireCodec aOut')
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop) (InvR : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ k rem t (kk : Fin 2) snap s, game.kind t = kk.val → 0 < rem kk → Q_in t →
      InvR (k + 1) rem snap s →
      WordRAM.Compile.Simulation.Coup
        (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvR k (Function.update rem kk (rem kk - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) k →
      (∀ kk : Fin 2, IsQueryBoundP oa
        (fun q => WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind game kk.val q = true) (rem kk)) →
      WordRAM.Compile.CompileSim.AllGameQueries Q_in oa → InvR k rem snap s →
      WordRAM.Compile.Simulation.Coup
        (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ k' rem', InvR k' rem' p.2 q.2)
        (simulateQ gd (_root_.MainSecurity.runRAMHandleLoop (W_chal := W) w M handleP tStep game
          cAOut oa k snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ _ _ hI
    simp only [WordRAM.Compile.Simulation.runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact WordRAM.Compile.Simulation.Coup.pure ⟨rfl, k, rem, hI⟩
  | query_bind q mx ih =>
    intro k rem snap s hb hrem hG hI
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hb
    simp only [WordRAM.Compile.CompileSim.AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [WordRAM.Compile.Simulation.runRAMHandleLoop_inl]
      simp [simulateQ_query, StateT.run_bind, hwu]
      exact (WordRAM.Compile.Simulation.Coup.refl _).bind fun a b hab => by
        subst hab
        refine ih a k rem snap s (by simpa using hb.2 a) (fun kk => ?_) (hG a) hI
        have hk := hrem kk; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk
        simpa [WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind] using hk.2 a
    · obtain ⟨k', rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp at hb; omega⟩
      let kk : Fin 2 := ⟨game.kind t, hK2 t⟩
      have hkk_eq : game.kind t = kk.val := rfl
      have hk_rem := hrem kk; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk_rem
      have hpos : 0 < rem kk := by
        simpa [WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hkk_eq] using hk_rem.1
      rw [WordRAM.Compile.Simulation.runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep k' rem t kk snap s hkk_eq hpos hG.1 hI).bind fun p q hpq => ?_
      rw [hpq.1]
      refine ih q.1 k' (Function.update rem kk (rem kk - 1)) p.2 q.2
        (by simpa using hb.2 q.1) (fun j => ?_) (hG.2 q.1) hpq.2
      have hj := hrem j; rw [OracleComp.isQueryBoundP_query_bind_iff] at hj
      by_cases hjk : j = kk
      · subst hjk; simp only [Function.update_self]
        simpa [WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hkk_eq] using hj.2 q.1
      · simp only [Function.update_of_ne hjk]
        have hneq : game.kind t ≠ j.val := fun he => hjk (Fin.ext he.symm)
        simpa [WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind, hneq] using hj.2 q.1

theorem kernelSim1_of_arm1PhaseFacts {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (ws : WordRAM.Form1.Pqxdh.WireIso.WireSec W T I)
    (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (hK2 : ∀ t : G.Domain, wire.game.kind t < 2)
    {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {B : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {E : WordRAM.Compile.ExprCompile.ExtCode pqAtomicOps}
    {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {rc : RedCode} {ks : List ℕ}
    (P : letI := (ws.reSamp f).domCodec
      letI := (ws.reSamp f).pairCodec
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles.Arm1PhaseFacts
        b w n nIO counts wire
        (WordRAM.Session.LiftCompile.wireBridgeT (reSampI I f)) B enc Ans E EC
        (reSampR f Rd) rc ks)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hx : (wire.cIn.encode x).length ≤ nIO)
    (hcAOut : ∀ c₀ : Bool, (wire.cAOut.encode c₀).length ≤ n)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hKind : ∀ kk : Fin 2, IsQueryBoundP oa
      (fun q => WordRAM.Form1.Pqxdh.UnboundedAssembly.isGameKind wire.game kk.val q = true)
      (counts kk))
    (hFit : WordRAM.Compile.CompileSim.AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1 ws f Ans Rd wire
      (withKindFuels (compileRedB B w E EC (reSampR f Rd) rc) ks) w b.q_total oa x := by
  let J := reSampI I f
  let AnsJ : AnsPred J := Ans
  let _ := (ws.reSamp f).domCodec; let _ := (ws.reSamp f).pairCodec
  let R' := reSampR f Rd
  let P_tr := withKindFuels (compileRedB B w E EC R' rc) ks
  let wB := wire.withBridge (WordRAM.Session.LiftCompile.wireBridgeT J)
  let gd := WordRAM.Compile.Simulation.liftImpl (WordRAM.Compile.StatefulChal.implA J AnsJ)
  have hAns : WordRAM.Compile.Guard.AnswersIn (WordRAM.Compile.StatefulChal.implA J AnsJ) AnsJ :=
    WordRAM.Compile.StatefulChal.answersIn_implA AnsJ
  suffices hK : simulateQ gd (P_tr.evalKernel w RAMMacros.none wB (fun _ => oa) x b.q_total) =
      simulateQ gd (WordRAM.Compile.Simulation.wireRedR R' (fun _ => oa) x) by
    show simulateQ (WordRAM.Compile.StatefulChal.implA J AnsJ) _ =
      simulateQ (WordRAM.Compile.StatefulChal.implA J AnsJ) _
    rw [WordRAM.Compile.Simulation.simulateQ_liftImpl,
      WordRAM.Compile.Simulation.simulateQ_liftImpl] at hK
    exact WordRAM.Compile.Simulation.optionT_lift_inj wB.cOut.defaultVal hK
  apply WordRAM.Compile.Simulation.Coup.eq
  simp only [OracleRAMTransducer.evalKernel, WordRAM.Compile.Simulation.wireRedR,
    WordRAM.Compile.Simulation.wireRed, simulateQ_bind, simulateQ_pure]
  have hinitC0 := WordRAM.Compile.CompileSim.phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ
    P_tr.initP P_tr.tInit (RAMSnapshot.empty numRegs) (wB.cIn.encode x) R'.init (.cons x .nil) id _
    (P.init x hx) (WordRAM.Compile.StatefulChal.implA J AnsJ) hAns
  have hinitCR : WordRAM.Compile.Simulation.Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × R'.σ.denote) =>
        wB.cAIn.decodeOut p.1 = q.1 ∧ P.Inv b.q_total counts p.2 q.2 ∧ P.Reach b.q_total counts q.2)
      (simulateQ gd (evalRAMPhase (spec := wireSpec J) w RAMMacros.none P_tr.initP P_tr.tInit
        (RAMSnapshot.empty numRegs) (wB.cIn.encode x)))
      (simulateQ gd (wireEval R'.init (.cons x .nil))) := by
    have h1 := WordRAM.Compile.Compiled.coup_restrict_map
      (WordRAM.Compile.StatefulChal.implA J AnsJ) AnsJ hAns _ _ id
      (fun q : Unit × R'.σ.denote => P.Reach b.q_total counts q.2) (P.reachInit x hx) hinitC0
    rw [id_map] at h1; exact h1.mono fun _ _ ⟨hpq, hR0⟩ => ⟨hpq.1, hpq.2, hR0⟩
  refine hinitCR.bind fun p₀ q₀ hpq₀ => ?_
  have hloop := runRAMHandleLoop_coup_byKind (D := _) w RAMMacros.none P_tr.handleP
    (stepFuel w P_tr.tStep P_tr.tStepK wB.game) wB.game hK2 wB.cAOut gd
    (WordRAM.Compile.Simulation.wireHandlerImpl R'.handle)
    (fun t => (wB.game.encQ t).length ≤ n) (fun k rem snap s => P.Inv k rem snap s ∧ P.Reach k rem s)
    (fun _ => rfl)
    (fun k rem t kk snap s hkind hpos hlen ⟨hInv, hRch⟩ => by
      have hs0 := WordRAM.Compile.CompileSim.phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ
        P_tr.handleP (stepFuel w P_tr.tStep P_tr.tStepK wB.game t) snap (wB.game.encQ t) R'.handle
        (.cons s (.cons (Cd.qenc t) .nil)) id _
        (P.step k rem snap s t kk hkind hpos hlen hInv hRch)
        (WordRAM.Compile.StatefulChal.implA J AnsJ) hAns
      have hs1 := WordRAM.Compile.Compiled.coup_restrict_map
        (WordRAM.Compile.StatefulChal.implA J AnsJ) AnsJ hAns _ _ id
        (fun v : Cd.R.denote × R'.σ.denote => P.Reach k (Function.update rem kk (rem kk - 1)) v.2)
        (P.reachStep k rem s t kk hkind hpos hlen hRch) hs0
      rw [id_map] at hs1; dsimp only [WordRAM.Compile.Simulation.wireHandlerImpl]
      change WordRAM.Compile.Simulation.Coup _ _ (simulateQ gd ((fun v => (Cd.rdec t v.1, v.2)) <$>
        wireEval R'.handle (.cons s (.cons (Cd.qenc t) .nil))))
      rw [← id_map (simulateQ gd (evalRAMPhase (spec := wireSpec J) w RAMMacros.none P_tr.handleP
        (stepFuel w P_tr.tStep P_tr.tStepK wB.game t) snap (wB.game.encQ t))), simulateQ_map]
      exact hs1.map fun _ _ ⟨⟨hdecR, hInv'⟩, hR'⟩ => ⟨hdecR, hInv', hR'⟩)
    oa b.q_total counts p₀.2 q₀.2 hQ hKind hFit ⟨hpq₀.2.1, hpq₀.2.2⟩
  refine hloop.bind fun p₁ q₁ hpq₁ => ?_
  rw [← hpq₁.1]; obtain ⟨k', rem', hInvF, hRchF⟩ := hpq₁.2
  have hfinC := WordRAM.Compile.CompileSim.phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ
    P_tr.finishP P_tr.tFin p₁.2 (wB.cAOut.encode p₁.1) R'.finish (.cons q₁.2 (.cons p₁.1 .nil)) id _
    (P.fin k' rem' p₁.2 q₁.2 p₁.1 (hcAOut p₁.1) hInvF hRchF)
    (WordRAM.Compile.StatefulChal.implA J AnsJ) hAns
  rw [id_map] at hfinC
  rw [← bind_pure (simulateQ gd (wireEval R'.finish (.cons q₁.2 (.cons p₁.1 .nil))))]
  exact hfinC.bind fun _ _ h => WordRAM.Compile.Simulation.Coup.pure h

end SharedCompilationHelpers

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
