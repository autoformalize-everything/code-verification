/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBvXor
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineLitBnd
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineScalarOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps2
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Templates.BitCopy
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.TargetRAMBudget
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Tight `N₀ = 2 ^ 25` Compiler, Query-Codec, Wrapper, & Unlifted-AST `descBits` Bounds

Untrusted, proofs only (`std3` axioms only). Sharp per-op, per-query, shifted-threshold
(`N₀ = 2 ^ 25`, `98` bits/instr) compiler bounds valid unconditionally for all `ℓ : ℕ`
and `64 ≤ w ≤ 192` under `RAMWidthOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMInstr
  RAMWidthOK RAMWordWindow natFieldBits ramProgramBits)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128
  BV256 BV512 Comp CostedReduction E2ESessionTag Expr Iface Ops PB PK PU32 PlainT PtT Sig
  TwoStageCostedReduction Ty U8 U32 U64 Var atomicE2EOps atomicPureOps atomicSig bits liftRen
  prefixCtxT recvResultT)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr wk1Comp wk1Expr wk1Ren)
open Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl TEmbed
  guardQ liftC liftE liftIface qFree withOpQ)
open Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2ePbTake e2eRawTbl e2eRest modelRawTbl
  pqxdhRawEntry pqxdhRawPost)
open Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Proofs.ReductionDsl.OpQuerySess (noStbl)
open Compile.CodeSize (compLitW compNodes exprLitW exprNodes wideBits wideSum
  wideSum_append wideSum_cons)
open Compile.CodeSizeCompile (GenW SmallF SmallP genW_un offs_cons smallP_append
  sp_copyFin wideSum_of_smallP)
open Compile.CodeSizeComp (ExtWC)
open Compile.CodeSizeCompHoles (sp_storeSlot_regX)
open Compile.CodeSizeDepth (CompOps ExprOps ExtWOp compOpW compileExpr_genW_op exprOpW genW_mono_L)
open Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Compile.CompCompile (ExtCodeC compLen compReq compileComp compileComp.compLen)
open Compile.CompGen (codePrim)
open Compile.CompMFTable (compMFTbl compMFTbl0 compMFTbl0_bnd compPreKeyTbl compSz
  compSz_append_ge compSz_bytes_ge compSz_plain_ge compSz_spqrJoin_ge compSz_varint_ge
  compSz_wrapPreKey_ge compSz_wrapWhisper_ge)
open Compile.CompileRed (PhaseCode compilePhase compilePhase_length phaseProg)
open Compile.CompileSim (compileRedB)
open Compile.CompileSim2 (compileRed2B)
open Compile.ExprCompile (ExtCode Gen exprLen)
open Compile.ExtAssembleC (QueryCode SampCode concreteExtCodeC concreteExtCodeC_extRC
  concreteExtCodeC_extWC)
open Compile.InlineBlobEq (inlineE)
open Compile.InlineOps (InlineOp InlineTbl withInlineE withInlineE_opLen_none withInlineE_opLen_some)
open Compile.InlineTblBnd (TblBnd orElse_some)
open Compile.Interface (Slots numRegs regFp regHp)
open Compile.LoopBaseW (loopBase_extWOp)
open Compile.Phase (regC regT regX)
open Compile.PqSampR (atomicSampCodeR_L64)
open Compile.Prims (storeSlot)
open Compile.QueryG (regD regQ)
open Compile.QueryGN (qSeg3N)
open Compile.ReSamp (SampFn reSampC)
open Compile.Templates.Scalar (copyFin_length)
open Compile.UnifSamp (wordCap)
open Compile.UnifSampRandAtomic (atomicSampCodeR_R atomicSampCodeR_W)
open CompGameDesSer (bhQueryDesLen bhRespPairSer_len_le boolLayA boolLayA_layMaxK
  boolLayA_noList boolLayA_phaseDesLen boolPairLayA boolPairLayA_layMaxK boolPairLayA_noList
  boolPairLayA_phaseDesLen boolSerA compHandlePC
  compHandlePC_size_wide compInitPC compNatRC compNatRC2SaveQ
  compPreSaveQPC_size_wide compPreSumSer_len_le compResPairPC_size_wide
  prefixCtxSerA prefixCtxSerA_len_le sp_boolSerA sp_prefixCtxSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open CompQuerySer (NSerS codeQueryNS compKindQueryCode e2eOpCod_adm e2eOpGuardCap
  e2eOpGuardCap_le_18ell_23 e2eOpSer e2eOpSer_stk_le e2eSessChalSer e2eSessChalSer_len_le
  frameMax isPow8E2EOp keyIndChalSer keyIndChalSer_len_le keyIndRespDesCode_length
  keyIndRespDesLen keyIndRespDesLen_le keyIndRespLay_frameMax_le layFrameMax ndesStaticLenB
  ndesStaticLen_sLayK_le ndes_len_eq_static nwSerCodeS nwSerCodeS_length
  optBaseTailDesCode_length optBaseTailDesLen pqxdhOpDomSer_len_le prefixLiftQueryCode
  ptWidth qSeg1S_length rrGuardBlk rrGuardBlk_length rrGuardLen sLayK sLayKDesCode
  sLayKDesCode_length sLayKDesLen sLayK_frameMax_le sp_e2eOpSer sp_e2eSessChalSer
  sp_keyIndChalSer sp_ndes_all sp_nwCode sp_nwSerCodeS sp_optBaseTailDesCode sp_qSeg1S
  sp_rrGuardBlk sp_wordBaseDesCode sp_zeroLenGuardBlk spqrAddEpochSer_len_le
  wordBaseDesCode wordBaseDesCode_length wordBaseDesLen zeroLenGuardBlk
  zeroLenGuardBlk_length)
open HaltedCompBounds (atomicLitTbl_opSize_bounds compFullEMF_extBounds_193
  nine_ell_le_of_ramWidthOK)
open HaltedCompNativeChain (mpArgsOfBundle)
open HaltedCompPureKit (compExtraTblInst compExtraTblInst_bnd1600 compFullEMFInst compTwoOpsInst)
open HaltedInst (e2eTargetGameCodecSat haltedPureKindRedSat)
open HaltedKindCostInst (kindNatRC kindXF kindXI kindXS)
open HaltedKindSimExpr (compKindQueryCode17 compKindQueryCodecSpec17)
open HaltedNativeHolesInst (eighteen_ell_add_26_le_sessionIOBound extraTblOfTwoOps
  extraTblOfTwoOps_len extraTblOfTwoOps_req extraTblOfTwoOps_w
  fits_and_succ_le_193_of_ramWidthOK)
open HaltedPhaseWrappers (compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTDS
  compNatTSC compNatTSF compNatTSI compNatTSS)
open HaltedPrefixGuardedClose (guardedRC2Of guardedTDS guardedTSO guardedTSP guardedTSR)
open HaltedPrefixGuardedDefs (bundle32OkPureE haltedPurePrefixRed2Guarded
  qEncBundle32OkPureE)
open HaltedQueryCodecInst (hwFour prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Inst1 (compKindSampCode hwPos zeroStepAtZero zeroStepAtZero_descBits)
open Inst2 (isNonHmacE2EOp prefixSampCode)
open PureifyOps (IsInlOp IsPureE2EOp compFullEMF compFullTbl compOpSizeCap compUnInl exprUnInl)
open Form1.KindFuel (withKindFuels withKindFuels2 withKindFuels_descBits)
open Form1.Pqxdh.Desc (compSamps isPqMFTbl0Op natFieldBits_le_of_lt_two_pow
  ramProgramBits_le_44_wide wideSum_le_of_smallP)
open Form1.TargetRAMBudget (withKindFuels2_descBits)
open Native.PqLay (aEnc)
open Native.PqPhaseCodec (natCdPC_size_wide natFin2PC_size_wide natFinishPC_size_wide
  natInitPC_size_wide)
open Native.PqQuerySer (sp_qSeg3N)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessQuerySer (regQ_ge13)

/-! ## §0. Numerical Field-Width Lemmas (`N₀ = 2 ^ 25`, `N = 2 ^ 193`) -/

private theorem natFieldBits_25_le : natFieldBits (2 ^ 25) ≤ 54 := by
  have := natFieldBits_le_of_lt_two_pow (k := 26) (by bound_solve : (2 : ℕ) ^ 25 < 2 ^ 26); omega

private theorem natFieldBits_193_le : natFieldBits (2 ^ 193) ≤ 390 := by
  have := natFieldBits_le_of_lt_two_pow (k := 194) (by bound_solve : (2 : ℕ) ^ 193 < 2 ^ 194); omega

theorem wideBits_const_25_le_390 (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    wideBits (2 ^ 25) (RAMInstr.const r v) ≤ 390 := by
  have hws := wideSum_le_of_smallP (N₀ := 2 ^ 25) (by bound_solve : 15 ≤ (2 : ℕ) ^ 193)
    (by simp only [SmallP, SmallF, and_true]; exact hv : SmallP (2 ^ 193) [RAMInstr.const r v])
  have hnf := natFieldBits_193_le
  simp only [wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_singleton, Nat.one_mul, Nat.add_zero] at hws; omega

theorem wideSum_le_390_of_smallP_193 {p : List (RAMInstr numRegs)} (hp : SmallP (2 ^ 193) p) :
    wideSum (2 ^ 25) p ≤ p.length * 390 := by
  have hws := wideSum_le_of_smallP (N₀ := 2 ^ 25) (by bound_solve) hp
  exact hws.trans (Nat.mul_le_mul_left _ natFieldBits_193_le)

/-! ## §1. Exact Per-Op Length & `N₀ = 2 ^ 25` Wide-Bit Bounds on `compFullEMFInst` -/

/-- Exact per-op instruction-length upper bound matching all 24 inline tables of `compFullEMFInst`. -/
@[expose] def compOpLen (o : AtomicPureOp) : ℕ :=
  match isPqMFTbl0Op o with
  | true => 48
  | false => match o with
    | .pbytesLit _ v | .bytesLit _ v => 14 + v.length
    | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ => 30
    | .bv512Lit _ => 71
    | .spqrAssembleMsg => 111
    | .spqrParsePreamble => 274
    | .wrapPreKeyWire => 1060
    | .ghostStateJoin | .ghostStateSplit => 2214
    | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes | .spqrStateJoin
    | .signalMsgParse | .isValidSignalWire | .spqrStateSplit | .encodeSessionRecord => 4221
    | _ => 94

/-- Exact per-op `N₀ = 2 ^ 25` wide-bit upper bound matching all 24 inline tables of `compFullEMFInst`. -/
@[expose] def compOpW25 (o : AtomicPureOp) : ℕ :=
  match isPqMFTbl0Op o with
  | true => 16
  | false => match o with
    | .pbytesLit _ v | .bytesLit _ v => 10 + 54 * v.length
    | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _
    | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => 1540
    | .spqrAssembleMsg => 62
    | .spqrParsePreamble | .ghostStateJoin | .ghostStateSplit
    | .spqrStateSplit | .encodeSessionRecord => 0
    | .plainDefault | .plainToBytes | .bytesToPlain | .fitPlain => 33930
    | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes | .spqrStateJoin
    | .signalMsgParse | .isValidSignalWire => 29322
    | _ => 386

section OpBoundsPriv

variable {ℓ : ℕ} {Pt : Type}

private structure OpBnd25 (t : InlineTbl (atomicPureOps ℓ Pt)) : Prop where
  len_le : ∀ o io, t o = some io → ∀ la, io.len la ≤ la + compOpLen o
  genW : ∀ o io, t o = some io → ∀ ga la ra La,
    GenW (2 ^ 25) ga la ra La →
    GenW (2 ^ 25) (io.code ga la) (io.len la) (io.req ra) (compOpW25 o + La)

private theorem OpBnd25.orElse {t₁ t₂ : InlineTbl (atomicPureOps ℓ Pt)}
    (h₁ : OpBnd25 t₁) (h₂ : OpBnd25 t₂) : OpBnd25 (t₁.orElse t₂) where
  len_le o io h la := (orElse_some h).elim (fun h1 => h₁.len_le o io h1 la) (fun h2 => h₂.len_le o io h2 la)
  genW o io h ga la ra La hA :=
    (orElse_some h).elim (fun h1 => h₁.genW o io h1 ga la ra La hA) (fun h2 => h₂.genW o io h2 ga la ra La hA)

private theorem opBnd25_of_tblBnd {t : InlineTbl (atomicPureOps ℓ Pt)}
    {X : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ}
    {R L : ℕ} {W : AtomicPureOp → ℕ} (hb : TblBnd t X R L (2 ^ 25) W)
    (hLW : ∀ o io, t o = some io → L ≤ compOpLen o ∧ W o ≤ compOpW25 o) : OpBnd25 t where
  len_le o io h la := (hb.len_le o io h la).trans (Nat.add_le_add_left (hLW o io h).1 la)
  genW o io h ga la ra La hA := genW_mono_L (hb.genW o io h ga la ra La hA) (Nat.add_le_add_right (hLW o io h).2 La)

local macro "tbl25!" hb:term "," tbl:term : term =>
  `(opBnd25_of_tblBnd $hb (fun o _ h => by
      cases o <;> simp only [$tbl:term, reduceCtorEq] at h <;>
        exact ⟨by dsimp only [compOpLen, isPqMFTbl0Op]; omega,
               by dsimp only [compOpW25, isPqMFTbl0Op]; omega⟩))

private theorem bits_capK_le_w {w k : ℕ} (hw : 0 < w) :
    bits (Compile.InlineBytesOps.capK w k) ≤ w := by
  have hlt : Compile.InlineBytesOps.capK w k < 2 ^ w := by bound_solve [Compile.InlineBytesOps.capK]
  unfold bits
  by_cases h0 : Compile.InlineBytesOps.capK w k = 0
  · rw [h0, Nat.log_zero_right]; omega
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt; omega

private theorem atomicPlainTbl_opBnd25 [BitCodec Pt]
    (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (Compile.InlinePlainOps.atomicPlainTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  have hw25 : w ≤ 2 ^ 25 := by bound_solve
  have h193 : 511 ≤ (2 : ℕ) ^ 193 ∧ w ≤ 2 ^ 193 ∧ (2 : ℕ) ^ 25 ≤ 2 ^ 193 := by bound_solve
  have hb0 := Compile.InlinePlainOps.atomicPlainTbl_bnd ℓ Pt w (by omega) h15 hw25
    (compSz ℓ Pt w) (compSz_plain_ge ℓ Pt w)
  have hW : ∀ (c : List (RAMInstr numRegs)) (l : ℕ), c.length = l → l ≤ 87 → SmallP (2 ^ 193) c →
      c.length = l ∧ wideSum (2 ^ 25) c ≤ 33930 := fun c l hl hle hp =>
    ⟨hl, by have := wideSum_le_390_of_smallP_193 hp; bound_solve⟩
  have hwf8 := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 8 * ℓ) (by omega)
  have hwf9 := Compile.Templates.ConvFin.wordsFor_le_self (w := w) (L := 9 * ℓ + 1) (by omega)
  refine ⟨fun o io h la => ?_, fun o io h ga la ra La hA => ?_⟩
  · have hl := hb0.len_le o io h la
    cases o <;> simp only [Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq] at h <;>
      exact hl.trans (by show la + 87 ≤ la + compOpLen _; dsimp only [compOpLen, isPqMFTbl0Op]; omega)
  · cases o <;> simp only [Compile.InlinePlainOps.atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals
      refine genW_un (rf := 2) (Lf := 33930) hA (fun _ dst oF hd ho => ?_)
        (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    · exact hW _ _ (Compile.InlinePlainOps.plainDefaultFin_length w ℓ dst oF) (by omega) (by
        simp only [Compile.InlinePlainOps.plainDefaultFin, Compile.InlinePlainOps.plainDefaultSetup,
          Compile.InlinePlainOps.zeroLoop, Compile.InlinePlainOps.zeroBodyCode,
          Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
          SmallP, SmallF, true_and, and_true]; omega)
    · exact hW _ _ (Compile.Templates.ConvFin.convFin_length w ℓ dst oF) (by omega) (by
        simp only [Compile.Templates.ConvFin.convFin, Compile.Templates.ConvFin.openCode,
          Compile.Templates.ConvLoop.convLoop, Compile.Templates.ConvLoop.cbodyCode,
          Compile.Templates.BitCopy.rdCode, Compile.Templates.ConvLoop.fixCode,
          Compile.Templates.BitCopy.wrCode, Compile.Templates.ConvLoop.step8Code,
          Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
          SmallP, SmallF, true_and, and_true]; omega)
    · have hlen := Compile.InlinePlainOps.btpFin_length w ℓ dst oF
      by_cases hcond : 9 * ℓ + 1 < 2 ^ w
      · simp only [Compile.InlinePlainOps.btpFin, Compile.InlinePlainOps.btpLen, hcond, ↓reduceIte] at ho hlen ⊢
        exact hW _ _ hlen (by omega) (by
          simp only [Compile.InlinePlainOps.btpSomeFin, Compile.InlinePlainOps.btpCheckCode,
            Compile.InlinePlainOps.btpValidArm, Compile.InlinePlainOps.btpValidSetup,
            Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
            Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
            Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
            Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
            SmallP, SmallF, true_and, and_true]; omega)
      · simp only [Compile.InlinePlainOps.btpFin, Compile.InlinePlainOps.btpLen, hcond, ↓reduceIte] at hlen ⊢
        exact hW _ _ hlen (by omega) (by
          simp only [Compile.InlinePlainOps.btpNoneFin, SmallP, SmallF, true_and, and_true]; omega)
    · exact hW _ _ (Compile.Templates.DeconvLoop.deconvFin_length w ℓ dst oF) (by omega) (by
        simp only [Compile.Templates.DeconvLoop.deconvFin, Compile.Templates.DeconvLoop.dopenCode,
          Compile.Templates.DeconvLoop.deconvLoop, Compile.Templates.DeconvLoop.dbodyCode,
          Compile.Templates.BitCopy.rdCode, Compile.Templates.DeconvLoop.dfixCode,
          Compile.Templates.BitCopy.wrCode, Compile.Templates.DeconvLoop.dstepCode,
          Compile.Templates.ConvFin.closeCode, List.cons_append, List.nil_append,
          SmallP, SmallF, true_and, and_true]; omega)

private theorem atomicLitTbl_opBnd25 [BitCodec Pt] (w K : ℕ) (hw : 64 ≤ w) :
    OpBnd25 (Compile.InlineLitOps.atomicLitTbl ℓ Pt w K) where
  len_le o io h la := by
    have hb := (atomicLitTbl_opSize_bounds ℓ Pt w K hw (N := 2 ^ 25) (by bound_solve) o io h).2.1 la
    cases o <;> simp only [Compile.InlineLitOps.atomicLitTbl, reduceCtorEq] at h <;>
      exact hb.trans (by dsimp only [atomicPureOps, AtomicPureOp.opSize, compOpLen, isPqMFTbl0Op]; omega)
  genW o io h ga la ra La hA := by
    have hb := (atomicLitTbl_opSize_bounds ℓ Pt w K hw (N := 2 ^ 25) (by bound_solve) o io h).2.2 ga la ra La hA
    cases o <;> simp only [Compile.InlineLitOps.atomicLitTbl, reduceCtorEq] at h <;>
      exact genW_mono_L hb (by dsimp only [atomicPureOps, AtomicPureOp.opSize, compOpW25, isPqMFTbl0Op]; omega)

private theorem atomicBytesTbl_opBnd25 [BitCodec Pt] (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) :
    OpBnd25 (Compile.InlineBytesOps.atomicBytesTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  have hw25 : w ≤ 2 ^ 25 := by bound_solve
  have hb0 := Compile.InlineBytesOps.atomicBytesTbl_bnd ℓ Pt w h15 hw25 (compSz ℓ Pt w) (compSz_bytes_ge ℓ Pt w)
  refine ⟨fun o io h la => by
      have hl := hb0.len_le o io h la
      cases o <;> simp only [Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq] at h <;>
        exact hl.trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega),
    fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [Compile.InlineBytesOps.atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact genW_mono_L (Compile.InlineBytesOps.genW_cons h15 hw25 _ ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_drop h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_cat h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    | exact genW_mono_L (Compile.InlineBytesOps.genW_takeN h15 hw25 ga la ra La hA) (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)
    | (rename_i _ k; have hbk := (bits_capK_le_w (w := w) (k := k) (by omega)).trans hw192
       exact genW_mono_L (Compile.InlineBytesOps.genW_take h15 hw25 _ ga la ra La hA)
         (by dsimp only [compOpW25, isPqMFTbl0Op, Compile.InlineBytesOps.pbytesTakeKSpec,
               Compile.InlineBytesOps.bytesTakeKSpec]; omega))

private theorem compMFTbl0_isPq [BitCodec Pt] (w : ℕ) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : compMFTbl0 ℓ Pt w o = some io) :
    isPqMFTbl0Op o = true := by
  rcases orElse_some h with h1 | h2
  · rcases orElse_some h1 with hB | hL
    · cases o <;> simp only [Compile.CompMFTable.compBlobEqTbl, Compile.InlineBlobEq.blobEqTbl,
        Compile.CompMFTable.compBlobEq?, Compile.Templates.BlobEqW.atomicPureBlobEq?,
        Option.map_none, Option.map_some, reduceCtorEq] at hB <;> rfl
    · rcases Compile.InlineWordOps2.atomicL1bTbl_cases ℓ Pt w o io hL with hW | hS | hE
      · cases o <;> simp only [Compile.InlineWordOps.atomicWordTbl, reduceCtorEq] at hW <;> rfl
      · cases o <;> simp only [Compile.InlineWordOps2.atomicScalarTbl, reduceCtorEq] at hS <;> rfl
      · cases o <;> simp only [Compile.InlineWordOps2.atomicScalarEqTbl, Compile.InlineBlobEq.blobEqTbl,
          Compile.InlineWordOps2.atomicScalarEq?, Option.map_none, Option.map_some, reduceCtorEq] at hE <;> rfl
  · rcases orElse_some h2 with hSW | h3
    · cases o <;> simp only [Compile.InlineScalarOps.atomicScalarWordTbl, reduceCtorEq] at hSW <;> rfl
    · rcases orElse_some h3 with hC | hX
      · cases o <;> simp only [Compile.InlineCheckShortCt.atomicCheckShortCtTbl, reduceCtorEq] at hC; rfl
      · cases o <;> simp only [Compile.InlineBvXor.atomicBvXorTbl, reduceCtorEq] at hX; rfl

private theorem compMFTbl_opBnd25 [BitCodec Pt]
    (w : ℕ) (hw : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (compMFTbl ℓ Pt w) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  have hw25 : w ≤ 2 ^ 25 := by bound_solve
  let sz := compSz ℓ Pt w
  have h0 : OpBnd25 (compMFTbl0 ℓ Pt w) := opBnd25_of_tblBnd (compMFTbl0_bnd ℓ Pt w hw h15 hw25)
    (fun o io h => ⟨by simp [compOpLen, compMFTbl0_isPq w o io h],
      by simp [compOpW25, compMFTbl0_isPq w o io h]⟩)
  unfold compMFTbl Compile.CompMFTable.compLitAllTbl Compile.CompMFTable.compMFTblX compPreKeyTbl
  refine OpBnd25.orElse (OpBnd25.orElse h0 ?_) ?_
  all_goals repeat' apply OpBnd25.orElse
  · exact atomicLitTbl_opBnd25 w Compile.CompMFTable.compLitK hw
  · exact tbl25! (Compile.InlineFixedLitOps.atomicFixedLitTbl_bnd ℓ Pt w hw h15 sz), Compile.InlineFixedLitOps.atomicFixedLitTbl
  · exact tbl25! (Compile.InlineBv512Lit.atomicBv512LitTbl_bnd1540 ℓ Pt w hw h15 sz), Compile.InlineBv512Lit.atomicBv512LitTbl
  · exact tbl25! (Compile.InlineFinVal.atomicFinValTbl_bnd ℓ Pt w h15 hw25 sz (fun _ _ => le_rfl)), Compile.InlineFinVal.atomicFinValTbl
  · exact tbl25! (Compile.InlineConvOps.atomicConvTbl_bnd ℓ Pt w (by omega) h15 hw25 sz), Compile.InlineConvOps.atomicConvTbl
  · exact tbl25! (Compile.InlineBeConvOps.atomicBeConvTbl_bnd16 ℓ Pt w h15 sz), Compile.InlineBeConvOps.atomicBeConvTbl
  · exact tbl25! (Compile.InlineKeySerOps.atomicKeySerTbl_bnd ℓ Pt w (by omega) h15 hw25 sz), Compile.InlineKeySerOps.atomicKeySerTbl
  · exact tbl25! (Compile.InlineKeyDeserOps.atomicKeyDeserTbl_bnd84 ℓ Pt w (by omega) h15 hw25 sz), Compile.InlineKeyDeserOps.atomicKeyDeserTbl
  · exact tbl25! (Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl_bnd22 ℓ Pt w h15 hw25 sz (fun _ => le_rfl)), Compile.InlineSplitWhisperOps.atomicSplitWhisperTbl
  · exact atomicPlainTbl_opBnd25 w hw hw192 hℓ
  · have hb0 := Compile.InlineWrapWhisper.atomicWrapWhisperTbl_bnd ℓ Pt w h15 hw25 sz (compSz_wrapWhisper_ge ℓ Pt w)
    refine ⟨fun o io h la => by
        cases o <;> simp only [Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq] at h
        exact (hb0.len_le _ io h la).trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega),
      fun o io h ga la ra La hA => by
        cases o <;> simp only [Compile.InlineWrapWhisper.atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h; subst h
        have hbk := (bits_capK_le_w (w := w) (k := (Compile.InlineWrapWhisper.wrapWhisperWireSpec ℓ Pt).k) (by omega)).trans hw192
        exact genW_mono_L (Compile.InlineWrapWhisper.genW_wrap_small h15 hw25
          (by show 1 + 2 * CryptoVerification.E2E.wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
          (by dsimp only [Compile.InlineWrapWhisper.wrapWhisperWireSpec, compOpW25, isPqMFTbl0Op] at hbk ⊢; omega)⟩
  · exact tbl25! (Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl_bnd ℓ Pt w hw h15 hw25 sz), Compile.InlineSpqrAssemble.atomicSpqrAssembleTbl
  · exact tbl25! (Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl_bnd0 ℓ Pt w h15 hw25 sz (fun _ => le_rfl)), Compile.InlineSpqrPreamble.atomicSpqrPreambleTbl
  · have hb0 := Compile.InlineWrapPreKey.atomicWrapPreKeyTbl_bnd ℓ Pt w hw h15 hw25 sz (compSz_wrapPreKey_ge ℓ Pt w)
    refine ⟨fun o io h la => by
        cases o <;> simp only [Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq] at h
        exact (hb0.len_le _ io h la).trans (by dsimp only [compOpLen, isPqMFTbl0Op]; omega),
      fun o io h ga la ra La hA => by
        cases o <;> simp only [Compile.InlineWrapPreKey.atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h; subst h
        have hbk := (bits_capK_le_w (w := w) (k := Compile.InlineWrapPreKey.preKeyCap ℓ) (by omega)).trans hw192
        exact genW_mono_L (Compile.InlineWrapPreKey.genW_wrapPreKey hw h15 hw25 ga la ra La hA)
          (by dsimp only [compOpW25, isPqMFTbl0Op]; omega)⟩
  · exact tbl25! (Compile.InlineGhostStateSplit.atomicGhostStateFullTbl_bnd0 ℓ Pt w h15 hw25 sz (fun _ => le_rfl) (fun _ => le_rfl)), Compile.InlineGhostStateSplit.atomicGhostStateFullTbl
  · exact tbl25! (Compile.InlineWireInner.atomicWireInnerTbl_bnd ℓ Pt w h15 hw25 sz (fun _ => le_rfl)), Compile.InlineWireInner.atomicWireInnerTbl
  · exact tbl25! (Compile.InlineParsePreKey.atomicParsePreKeyTbl_bnd ℓ Pt w h15 hw25 sz (fun _ => le_rfl)), Compile.InlineParsePreKey.atomicParsePreKeyTbl
  · exact tbl25! (Compile.InlinePartneredInner.atomicPartneredInnerTbl_bnd ℓ Pt w h15 hw25 sz (fun _ => le_rfl)), Compile.InlinePartneredInner.atomicPartneredInnerTbl
  · exact tbl25! (Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl_bnd ℓ Pt w hw h15 hw25 sz (compSz_spqrJoin_ge ℓ Pt w)), Compile.InlineSpqrStateJoin.atomicSpqrStateJoinTbl
  · exact tbl25! (Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl_bnd ℓ Pt w hw hw25 sz (fun _ => le_rfl) (fun _ => le_rfl)), Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl
  · exact atomicBytesTbl_opBnd25 w hw hw192
  · exact tbl25! (Compile.InlineBytesLt.atomicBytesLtTbl_bnd ℓ Pt w h15 hw25 sz (fun _ _ _ => le_rfl)), Compile.InlineBytesLt.atomicBytesLtTbl
  · exact tbl25! (Compile.InlineDeconvOps.atomicDeconvTbl_bnd ℓ Pt w (by omega) h15 hw25 sz), Compile.InlineDeconvOps.atomicDeconvTbl
  · exact tbl25! (Compile.InlineVarintOps.atomicVarintTbl_bnd ℓ Pt w h15 hw25 sz (compSz_varint_ge ℓ Pt w)), Compile.InlineVarintOps.atomicVarintTbl
  · exact tbl25! (Compile.InlineWordConvExtra.atomicWordConvExtraTbl_bnd ℓ Pt w hw h15 hw25 sz), Compile.InlineWordConvExtra.atomicWordConvExtraTbl
  · exact tbl25! (Compile.InlineBytesAppend.atomicBytesAppendTbl_bnd ℓ Pt w h15 hw25 sz (compSz_append_ge ℓ Pt w)), Compile.InlineBytesAppend.atomicBytesAppendTbl

private theorem compFullTblInst_opBnd25 [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    OpBnd25 (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) :=
  OpBnd25.orElse (OpBnd25.orElse (compMFTbl_opBnd25 w hWin.1 hWin.2 hℓ)
    (atomicLitTbl_opBnd25 w compOpSizeCap hWin.1))
    (opBnd25_of_tblBnd (compExtraTblInst_bnd1600 ℓ Pt w hWin (hWin.2.trans (by norm_num)))
      (fun o _ h => ⟨by
        rw [HaltedCompPureKit.compExtraTblInst_eq_orElse] at h
        cases o <;> simp only [InlineTbl.orElse, Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl, reduceCtorEq] at h <;>
          (dsimp only [compOpLen, isPqMFTbl0Op]; omega), Nat.zero_le _⟩))

end OpBoundsPriv

/-- Exact per-op instruction-length bound for `compFullEMFInst ℓ Pt w hWin`. -/
theorem compFullEMFInst_opLen_tight (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (o : AtomicPureOp) (la : ℕ) :
    (compFullEMFInst ℓ Pt w hWin).opLen o la ≤ la + compOpLen o := by
  have hb := compFullTblInst_opBnd25 (ℓ := ℓ) (Pt := Pt) w hWin hℓ
  dsimp only [compFullEMFInst, compFullEMF, inlineE]
  cases h : compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin) o with
  | none => rw [withInlineE_opLen_none _ _ h]; exact Nat.le_add_right _ _
  | some io => rw [withInlineE_opLen_some _ _ h]; exact hb.len_le o io h la

/-- Exact per-op `N₀ = 2 ^ 25` `ExtWOp` bound for `compFullEMFInst ℓ Pt w hWin`. -/
theorem compFullEMFInst_extWOp_25 (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ExtWOp (2 ^ 25) compOpW25 (compFullEMFInst ℓ Pt w hWin) := by
  have hb := compFullTblInst_opBnd25 (ℓ := ℓ) (Pt := Pt) w hWin hℓ
  have hLoopW := loopBase_extWOp (atomicPureOps ℓ Pt) (by norm_num : 15 ≤ (2 : ℕ) ^ 25) compOpW25
  refine ⟨hLoopW.findB, hLoopW.anyB, hLoopW.mapB, hLoopW.foldrB, fun o ga la ra La hA => ?_⟩
  dsimp only [compFullEMFInst, compFullEMF, inlineE, withInlineE]
  cases h : compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin) o with
  | none => exact hLoopW.op o ga la ra La hA
  | some io => exact hb.genW o io h ga la ra La hA

/-! ## §2. Per-Tag Query Lengths & Shifted `PrimWShift (2 ^ 25)` Bounds -/

/-- Shifted primitive-block wide-bit contract at threshold `N₀` with constant wide-bit cap `W`. -/
@[expose] def PrimWShift (N₀ W : ℕ) (g : Gen) (len req : ℕ) : Prop :=
  ∀ (offs : Slots) (dst o : ℕ), (∀ k ∈ offs, k ≤ N₀) → dst + req ≤ N₀ → o + len ≤ N₀ →
    (g offs dst o).length = len ∧ wideSum N₀ (g offs dst o) ≤ W

/-- Per-tag shifted `QueryCode` wide-bit contract at threshold `N₀`. -/
@[expose] def QueryWShift {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N₀ : ℕ) (qW : I.Tag → ℕ) (qc : QueryCode I) : Prop :=
  ∀ g, PrimWShift N₀ (qW g) (qc.gQ g) (qc.lQ g) (qc.rQ g)

/-- Exact per-op query-code length bound (`lQ + 6`) for active `atomicE2EOps` primitives. -/
@[expose] def aOpQL {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inr (.inr (.inr (.inl .spqrChainFromVn))) | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => 3600
  | _ => 1000

/-- Exact per-op shifted `N₀ = 2 ^ 25` wide-bit bound for active `atomicE2EOps` primitives. -/
@[expose] def aOpQW {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inr (.inr (.inl .aes256CbcDec)) => 2340 + 117000
  | _ => 2340

/-- Per-tag shifted `N₀ = 2 ^ 25` query wide-bit bound on `prefixLiftIface`. -/
@[expose] def prefixTagQW {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    (Inst2.prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => aOpQW o
  | .inl (.inr (.inl s)) => nomatch s
  | .inl (.inr (.inr .tr)) | .inl (.inr (.inr .ch)) | .inl (.inr (.inr .cr)) => 2340
  | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) => 2340 + 234000
  | .inr _ => 0

section QueryPriv

private def kindTagQW {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    (Inst1.compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => aOpQW o
  | .inl (.inr (.inl s)) => nomatch s
  | .inl (.inr (.inr .keyInd)) => 0
  | .inr _ => 0

private theorem primWShift_codeQueryNS {N₀ stk lS lG lD wG wD : ℕ}
    {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    (hN₀ : 15 ≤ N₀) (hstk : stk ≤ N₀)
    (hS : ∀ o, o + lS ≤ N₀ → (serC o).length = lS ∧ SmallP N₀ (serC o))
    (hG : ∀ o, o + lG ≤ N₀ → (guardC o).length = lG ∧ wideSum N₀ (guardC o) ≤ wG)
    (hD : ∀ o, o + lD ≤ N₀ → (desC o).length = lD ∧ wideSum N₀ (desC o) ≤ wD) :
    PrimWShift N₀ (wG + wD) (codeQueryNS stk serC guardC desC lS lG) (lS + lG + lD + 14) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 6) (by omega)
  obtain ⟨hlG, hwG⟩ := hG (o + 6 + lS + 1) (by omega)
  obtain ⟨hlD, hwD⟩ := hD (o + 6 + lS + 1 + lG + 4) (by omega)
  have hQ : SmallP N₀ [.query regHp regQ regC regT] := by simp [SmallP, SmallF]
  exact ⟨by simp only [codeQueryNS, qSeg1S_length, qSeg3N, storeSlot, List.length_append,
        List.length_cons, List.length_nil, hlS, hlG, hlD]; omega,
    by simp only [codeQueryNS, wideSum_append, wideSum_of_smallP hN₀ (sp_qSeg1S hstk ho),
        wideSum_of_smallP hN₀ hsS, wideSum_of_smallP hN₀ hQ, wideSum_of_smallP hN₀ sp_qSeg3N,
        wideSum_of_smallP hN₀ (sp_storeSlot_regX (dst := dst) (by omega))]; omega⟩

private theorem primWShift_storeSlot_dummy {N₀ W : ℕ} (hN₀ : 15 ≤ N₀) :
    PrimWShift N₀ W (fun _ dst _ => storeSlot regX regD dst) 3 1 := fun _ _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN₀ (sp_storeSlot_regX (by omega))).le.trans (Nat.zero_le W)⟩

private theorem zeroLenGuardBlk_wide25 {cap o : ℕ} (hcap : cap ≤ 2 ^ 193) (ho : o + 6 ≤ 2 ^ 25) :
    (zeroLenGuardBlk cap o).length = 6 ∧ wideSum (2 ^ 25) (zeroLenGuardBlk cap o) ≤ 2340 :=
  ⟨zeroLenGuardBlk_length cap o,
    (wideSum_le_390_of_smallP_193
      (sp_zeroLenGuardBlk (N := 2 ^ 193) hcap (by bound_solve)).2).trans
      (by rw [zeroLenGuardBlk_length])⟩

private theorem rrGuardBlk_wide25 {w cap o : ℕ} (hw192 : w ≤ 192) (hcap : cap ≤ 2 ^ 193)
    (ho : o + rrGuardLen ≤ 2 ^ 25) :
    (rrGuardBlk w cap o).length = rrGuardLen ∧ wideSum (2 ^ 25) (rrGuardBlk w cap o) ≤ 2340 := by
  have htail' := (smallP_append.mp (show SmallP (2 ^ 25)
    (zeroLenGuardBlk 0 o ++ (CompQuerySer.rrCheckBody w (o + 6) ++ CompQuerySer.rrExit (o + 151)))
    from (sp_rrGuardBlk (N := 2 ^ 25) (w := w) (cap := 0) (o := o) (by bound_solve)
      (by bound_solve) (Nat.zero_le _) ho).2)).2
  have hz := zeroLenGuardBlk_wide25 (o := o) hcap (by unfold rrGuardLen at ho; omega)
  refine ⟨rrGuardBlk_length w cap o, ?_⟩
  unfold rrGuardBlk; rw [wideSum_append, wideSum_of_smallP (by bound_solve) htail', Nat.add_zero]; exact hz.2

private theorem sLayKDesLen_le_ndes {ℓ kPt w : ℕ} (Pt : Type) [BitCodec Pt]
    (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    sLayKDesLen ℓ kPt w Pt hw t h ≤ 9 + ndesStaticLenB t := by
  unfold sLayKDesLen; rw [ndes_len_eq_static]
  have := ndesStaticLen_sLayK_le ℓ kPt Pt t h; omega

private theorem sessDomSer_len_le_noTbl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (o : SessionPrim.SessOp)
    (ho : Native.SessQuerySer.sessOpFlat o = true) (hnh : CompQuerySer.isNonHmacSessOp o = true) :
    (Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true] o ho).len ≤
      264 + CompQuerySer.noTblLenB (Native.SessQuerySer.sessDomTy ℓ Pt o) 0 := by
  have htag := CompQuerySer.sessOpTagBits_len_le o hnh
  have hf := CompQuerySer.sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13
    (Native.SessQuerySer.sessDomTy ℓ Pt o) (Native.SessQuerySer.sessDom_tyFlat o ho) []
  simp only [Native.SessQuerySer.sessDomSer, Native.SessQuerySer.prefixedFlatSer,
    Native.SerI.nserPrefixed, List.length_append, List.length_cons, List.length_nil] at hf ⊢; omega

local macro "simp_op_ty" h:ident : tactic =>
  `(tactic| (
    simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, aOpQL, Bool.false_eq_true, ↓reduceIte,
      e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, _root_.ReductionDsl.atomicPtEncOps,
      _root_.ReductionDsl.atomicPtDecOps, modelRawTbl, e2eRawTbl, AtomicSymOp.cod,
      AtomicSpqrKemOp.cod, pqxdhRawEntry, AtomicPqxdhOp.cod, _root_.ReductionDsl.drKeyT,
      _root_.ReductionDsl.signalHdrT, _root_.ReductionDsl.spqrParamsT,
      _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
      _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
      _root_.ReductionDsl.spqrChainT, PB, B, PK, PtT, PU32, U8, U32, U64, BV128, BV256,
      BV512, PlainT, ndesStaticLenB] at $h ⊢
    omega))

private theorem e2eOp_ser_des_len_tight {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (5 + (e2eOpSer MP J w o ho hnh).2.len + 5) + 6 +
      (if isPow8E2EOp o then wordBaseDesLen
       else sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
         (adm_noTbl _ (e2eOpCod_adm MP J o ho))) + 14 + 6 ≤ aOpQL o := by
  have hDes := sLayKDesLen_le_ndes (ℓ := ℓ) (kPt := kPt) Pt hw _ (adm_noTbl _ (e2eOpCod_adm MP J o ho))
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.curve cc)
      (by cases cc <;> rfl) (by cases cc <;> rfl)
    cases cc <;> (dsimp only [Native.SessQuerySer.sessDomTy, PK, B, CompQuerySer.noTblLenB] at hs; simp_op_ty hDes)
  · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptEnc rfl rfl
    dsimp only [Native.SessQuerySer.sessDomTy, PtT, CompQuerySer.noTblLenB] at hs; simp_op_ty hDes
  · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptDec rfl rfl
    dsimp only [Native.SessQuerySer.sessDomTy, PK, B, CompQuerySer.noTblLenB] at hs; simp_op_ty hDes
  · have hnh' : CompQuerySer.isNonHmacSessOp (.sym os) = true := by
      cases os <;> first | exact Bool.noConfusion hnh | rfl
    have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.sym os) rfl hnh'
    cases os <;> first | exact Bool.noConfusion hnh | (
      dsimp only [Native.SessQuerySer.sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64,
        BV128, BV256, BV512, PlainT, _root_.ReductionDsl.signalHdrT, CompQuerySer.noTblLenB] at hs; simp_op_ty hDes)
  · by_cases hE : osp = .spqrChainAddEpoch
    · subst hE; have hs := spqrAddEpochSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13; simp_op_ty hDes
    · have hs := sessDomSer_len_le_noTbl (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.spqr osp)
        (by cases osp <;> first | exact absurd rfl hE | rfl) rfl
      cases osp <;> first | exact absurd rfl hE | (
        dsimp only [Native.SessQuerySer.sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8,
          U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
          _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT, CompQuerySer.noTblLenB] at hs; simp_op_ty hDes)
  · have hs := pqxdhOpDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 op
    cases op with
    | pow8 => simp only [e2eOpSer, NSerS.ofNSerI, isPow8E2EOp, wordBaseDesLen, aOpQL, ↓reduceIte]; omega
    | _ => simp_op_ty hDes

private theorem compKindQueryCode17_lQ_tight (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    (∀ o ho, isNonHmacE2EOp o = true →
      (compKindQueryCode17 S ℓ Pt MP w hw hw4).lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o) ∧
    (compKindQueryCode17 S ℓ Pt MP w hw hw4).lQ (.inl (.inr (.inr .keyInd))) + 6 ≤ 16000 :=
  ⟨fun o ho hnh => by
    have h := e2eOp_ser_des_len_tight (kPt := ptWidth Pt) hw MP
      (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) o ho hnh
    dsimp only [compKindQueryCode17, compKindQueryCode]; simp only [hnh, ↓reduceDIte]
    split_ifs at h ⊢ <;> omega,
   by dsimp only [compKindQueryCode17, compKindQueryCode, NSerS.ofNSerI]
      have := keyIndChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13
      have := keyIndRespDesLen_le ℓ w Pt hw4; omega⟩

private theorem sLayKDesCode_wide25_of_frameMax {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (hw192 : w ≤ 192) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (hf : layFrameMax (sLayK ℓ kPt Pt t h) ≤ 2 ^ 25) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 25) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw t h off) ≤ 0 :=
  ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off, (wideSum_of_smallP (by bound_solve)
    (sp_nwCode _ regC regQ regX off (by bound_solve) (by bound_solve) hoff
      (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8) hf (by unfold sLayKDesLen at hoff; omega)))).le⟩

private theorem sLayKDesCode_wide25_193 {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (hw192 : w ≤ 192) (hkPt : kPt ≤ 512) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) {L : ℕ}
    (hL : sLayKDesLen ℓ kPt w Pt hw t h ≤ L) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 25) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw t h off) ≤ L * 390 := by
  have hf : layFrameMax (sLayK ℓ kPt Pt t h) ≤ 2 ^ 193 := by
    have := sLayK_frameMax_le ℓ kPt Pt t h; bound_solve
  have hoff193 : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ 2 ^ 193 := by bound_solve
  have hsp : SmallP (2 ^ 193) (sLayKDesCode ℓ kPt w Pt hw t h off) :=
    sp_nwCode _ regC regQ regX off (by bound_solve) (by bound_solve) hoff193
      (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8) hf (by unfold sLayKDesLen at hoff193; omega))
  exact ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off, by
    have := wideSum_le_390_of_smallP_193 hsp; rw [sLayKDesCode_length] at this; bound_solve⟩

private def tyNoPlain {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base .plain => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => tyNoPlain t
  | .prod t u | .sum t u => tyNoPlain t && tyNoPlain u

private theorem layFrameMax_sLayK_noPlain (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      tyNoPlain t = true → layFrameMax (sLayK ℓ kPt Pt t h) ≤ max 512 kPt
  | .unit, _, _ | .nat, _, _ => Nat.zero_le _
  | .bool, _, _ => le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _)
  | .base b, _, hnp => by
      cases b <;> first | exact Bool.noConfusion hnp |
        (simp only [sLayK, CompQuerySer.aFrameK, Option.getD, layFrameMax, frameMax]
         first | exact le_trans (by decide) (Nat.le_max_left _ _) | exact Nat.le_max_right _ _)
  | .opt t, h, hnp | .list t, h, hnp =>
      max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _))
        (layFrameMax_sLayK_noPlain ℓ kPt Pt t h hnp)
  | .prod t u, h, hnp => by
      simp only [tyNoPlain, Bool.and_eq_true] at hnp
      exact max_le (layFrameMax_sLayK_noPlain ℓ kPt Pt t h.1 hnp.1)
        (layFrameMax_sLayK_noPlain ℓ kPt Pt u h.2 hnp.2)
  | .sum t u, h, hnp => by
      simp only [tyNoPlain, Bool.and_eq_true] at hnp
      exact max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _))
        (max_le (layFrameMax_sLayK_noPlain ℓ kPt Pt t h.1 hnp.1)
          (layFrameMax_sLayK_noPlain ℓ kPt Pt u h.2 hnp.2))
  | .tbl _, h, _ => h.elim

private theorem nwSer_small25 {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀}
    (hw192 : w ≤ 192) (S : NSerS w enc lenR stk t [])
    (hsp : ∀ off, off + S.len ≤ 2 ^ 25 → SmallP (2 ^ 25) (S.code off))
    (off : ℕ) (hoff : off + (5 + S.len + 5) ≤ 2 ^ 25) :
    (nwSerCodeS S regX off).length = 5 + S.len + 5 ∧ SmallP (2 ^ 25) (nwSerCodeS S regX off) :=
  ⟨nwSerCodeS_length S regX off,
    sp_nwSerCodeS S regX off (by bound_solve) (by bound_solve) (hsp (off + 5) (by omega))⟩

private theorem e2eOpCod_desCode_wide25 {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (hw192 : w ≤ 192) (hkPt : kPt ≤ 512) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (off : ℕ) :
    let cod := (e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))
    let hnt := adm_noTbl _ (e2eOpCod_adm MP J o ho)
    off + sLayKDesLen ℓ kPt w Pt hw cod hnt ≤ 2 ^ 25 →
    (sLayKDesCode ℓ kPt w Pt hw cod hnt off).length = sLayKDesLen ℓ kPt w Pt hw cod hnt ∧
      wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw cod hnt off) ≤ aOpQW o - 2340 := by
  intro cod hnt hoff
  have h512 : max 512 kPt ≤ 2 ^ 25 := by bound_solve
  have hNoPlain : tyNoPlain cod = true →
      (sLayKDesCode ℓ kPt w Pt hw cod hnt off).length = sLayKDesLen ℓ kPt w Pt hw cod hnt ∧
        wideSum (2 ^ 25) (sLayKDesCode ℓ kPt w Pt hw cod hnt off) ≤ aOpQW o - 2340 := fun hnp =>
    let h0 := sLayKDesCode_wide25_of_frameMax hw hw192 _ _
      ((layFrameMax_sLayK_noPlain ℓ kPt Pt _ _ hnp).trans h512) off hoff
    ⟨h0.1, h0.2.trans (Nat.zero_le _)⟩
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · exact hNoPlain rfl
  · cases os with
    | aes256CbcDec =>
      have hL : sLayKDesLen ℓ kPt w Pt hw cod hnt ≤ 300 := by
        have := sLayKDesLen_le_ndes (ℓ := ℓ) (kPt := kPt) Pt hw cod hnt
        dsimp only [cod, e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get,
          modelRawTbl, e2eRawTbl, AtomicSymOp.cod, PlainT, ndesStaticLenB] at this ⊢; omega
      have h0 := sLayKDesCode_wide25_193 hw hw192 hkPt h8ℓ cod hnt hL off hoff
      exact ⟨h0.1, h0.2.trans (by dsimp only [aOpQW]; omega)⟩
    | _ => exact hNoPlain rfl
  · cases osp <;> exact hNoPlain rfl
  · cases op <;> exact hNoPlain rfl

private theorem e2eOp_queryWShift_25 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw : 0 < w) (hw192 : w ≤ 192) (hPt : ptWidth Pt ≤ 512) (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    let S0 := e2eOpSer MP J w o ho hnh
    let cod := (e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))
    let hnt := adm_noTbl _ (e2eOpCod_adm MP J o ho)
    let desC := if isPow8E2EOp o then wordBaseDesCode w else sLayKDesCode ℓ (ptWidth Pt) w Pt hw cod hnt
    let lD := if isPow8E2EOp o then wordBaseDesLen else sLayKDesLen ℓ (ptWidth Pt) w Pt hw cod hnt
    PrimWShift (2 ^ 25) (aOpQW o)
      (codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk (e2eOpGuardCap ℓ o)) desC (5 + S0.2.len + 5) 6)
      (5 + S0.2.len + 5 + 6 + lD + 14) 1 := by
  intro S0 cod hnt desC lD
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  have hg193 : e2eOpGuardCap ℓ o ≤ 2 ^ 193 := (e2eOpGuardCap_le_18ell_23 ℓ o).trans hGuard193
  have hge : 2340 ≤ aOpQW o := by
    rcases o with (_ | _) | (_ | os | (_ | _)) <;>
      first | exact le_rfl | (cases os <;> dsimp only [aOpQW] <;> omega)
  have hDes : ∀ off, off + lD ≤ 2 ^ 25 → (desC off).length = lD ∧ wideSum (2 ^ 25) (desC off) ≤ aOpQW o - 2340 := by
    intro off hoff; by_cases hpow : isPow8E2EOp o = true
    · simp only [desC, lD, hpow, ↓reduceIte] at hoff ⊢
      exact ⟨wordBaseDesCode_length w off, (wideSum_of_smallP h15
        (sp_wordBaseDesCode (by bound_solve) (by bound_solve) (by unfold wordBaseDesLen at hoff; omega))).le.trans (Nat.zero_le _)⟩
    · simp only [desC, lD, hpow] at hoff ⊢; exact e2eOpCod_desCode_wide25 hw hw192 hPt (by omega) MP J o ho off hoff
  have hP := primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := aOpQW o - 2340)
    h15 (le_trans (e2eOpSer_stk_le MP J w o ho hnh) (by bound_solve))
    (nwSer_small25 hw192 S0.2 (fun off hoff => sp_e2eOpSer MP J (by bound_solve) o ho hnh off hoff))
    (fun _ hoff => zeroLenGuardBlk_wide25 hg193 hoff) hDes
  intro offs dst off hof hd hl; obtain ⟨hl1, hw1⟩ := hP offs dst off hof hd hl; exact ⟨hl1, hw1.trans (by omega)⟩

private theorem compKindQueryCode17_queryWShift_25 {S : Setup} {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hPt : ptWidth Pt ≤ 512) (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193) :
    QueryWShift (2 ^ 25) (kindTagQW MP w hw) (compKindQueryCode17 S ℓ Pt MP w hw hw4) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  rintro ((⟨o, ho⟩ | (s | gK)) | _)
  · by_cases hnh : isNonHmacE2EOp o = true
    · have h := e2eOp_queryWShift_25 MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) hw hw192 hPt hGuard193 o ho hnh
      simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW, hnh, ↓reduceDIte]
      dsimp only at h; split_ifs at h ⊢ <;> exact h
    · simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW, hnh, Bool.false_eq_true, ↓reduceDIte]
      exact primWShift_storeSlot_dummy h15
  · nomatch s
  · cases gK; simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW]
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    simpa only [Nat.add_zero] using primWShift_codeQueryNS (N₀ := 2 ^ 25)
      (lD := keyIndRespDesLen ℓ w Pt hw4) (wG := 0) (wD := 0) h15 (Nat.zero_le _)
      (nwSer_small25 hw192 S0 (fun off hoff => sp_keyIndChalSer S regQ_ge13 [true] off hoff))
      (fun _ hoff => let hsp := sp_zeroLenGuardBlk (N := 2 ^ 25) (cap := 2 ^ 17) (by bound_solve) hoff
        ⟨hsp.1, (wideSum_of_smallP h15 hsp.2).le⟩)
      (fun off hoff => ⟨keyIndRespDesCode_length ℓ w Pt hw4 off,
        (wideSum_of_smallP h15 (sp_nwCode _ regC regQ regX off (by bound_solve) (by bound_solve) hoff
          (sp_ndes_all (aEnc ℓ Pt) (by omega) _ _ (off + 8)
            ((keyIndRespLay_frameMax_le ℓ Pt).trans (by bound_solve))
            (by unfold keyIndRespDesLen at hoff; omega)))).le⟩)
  · simp +zeta only [compKindQueryCode17, compKindQueryCode, kindTagQW]
    exact primWShift_storeSlot_dummy h15

end QueryPriv

/-- Tight per-tag `lQ + 6` bound for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_lQ_tight (ℓ w capM capS : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    (∀ o ho, isNonHmacE2EOp o = true →
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o) ∧
    (∀ gS : E2ESessionTag,
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).lQ (.inl (.inr (.inr gS))) + 6 ≤ 1100) :=
  ⟨fun o ho hnh => by
    have h := e2eOp_ser_des_len_tight (kPt := ptWidth Pt) hw0 MP
      (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) o ho hnh
    dsimp only [prefixLiftQueryCode]; simp only [hnh, ↓reduceDIte]; split_ifs at h ⊢ <;> omega,
   fun gS => by
    have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 gS
    cases gS with
    | tr | ch =>
      have hD := sLayKDesLen_le_ndes (ℓ := ℓ) (kPt := ptWidth Pt) Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl)
      have hN : ndesStaticLenB (S := atomicSig ℓ Pt) (.opt (B 32)) = 106 := rfl
      dsimp only [prefixLiftQueryCode, NSerS.ofNSerI]; omega
    | dl | ij =>
      have hD := sLayKDesLen_le_ndes (ℓ := ℓ) (kPt := ptWidth Pt) Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
      have hN : ndesStaticLenB (S := atomicSig ℓ Pt) (.opt recvResultT) ≤ 590 := by
        dsimp only [recvResultT, PlainT, ndesStaticLenB]; omega
      dsimp only [prefixLiftQueryCode, NSerS.ofNSerI, rrGuardLen]; omega
    | cr => dsimp only [prefixLiftQueryCode, NSerS.ofNSerI, optBaseTailDesLen]; omega⟩

/-- Shifted `QueryWShift (2 ^ 25)` for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_queryWShift_25 {ℓ w capM capS : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hPt : ptWidth Pt ≤ 512) (hcapS : capS ≤ 2 ^ 193)
    (hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193) :
    QueryWShift (2 ^ 25) (prefixTagQW MP w hw0)
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  rintro ((⟨o, ho⟩ | (s | gS)) | _)
  · by_cases hnh : isNonHmacE2EOp o = true
    · have h := e2eOp_queryWShift_25 MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) hw0 hw192 hPt hGuard193 o ho hnh
      simp +zeta only [prefixLiftQueryCode, prefixTagQW, hnh, ↓reduceDIte]; dsimp only at h; split_ifs at h ⊢ <;> exact h
    · simp +zeta only [prefixLiftQueryCode, prefixTagQW, hnh, Bool.false_eq_true, ↓reduceDIte]
      exact primWShift_storeSlot_dummy h15
  · nomatch s
  · have hS0 := fun tg => nwSer_small25 hw192
      (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] tg))
      (fun off hoff => sp_e2eSessChalSer regQ_ge13 [true] tg off hoff)
    cases gS with
    | tr | ch =>
      simpa only [prefixLiftQueryCode, prefixTagQW, Nat.add_zero] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 0) h15 (Nat.zero_le _) (hS0 _)
          (fun _ hoff => zeroLenGuardBlk_wide25 hcapS hoff)
          (fun off hoff => sLayKDesCode_wide25_of_frameMax hw0 hw192 (.opt (B 32)) (adm_noTbl _ rfl)
            ((layFrameMax_sLayK_noPlain ℓ (ptWidth Pt) Pt (.opt (B 32)) _ rfl).trans (by bound_solve)) off hoff)
    | dl | ij =>
      have hL : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤ 600 := by
        have hD := sLayKDesLen_le_ndes (ℓ := ℓ) (kPt := ptWidth Pt) Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
        have hN : ndesStaticLenB (S := atomicSig ℓ Pt) (.opt recvResultT) ≤ 590 := by
          dsimp only [recvResultT, PlainT, ndesStaticLenB]; omega
        omega
      simpa only [prefixLiftQueryCode, prefixTagQW] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 600 * 390) h15 (Nat.zero_le _) (hS0 _)
          (fun _ hoff => rrGuardBlk_wide25 hw192 hcapS hoff)
          (fun off hoff => sLayKDesCode_wide25_193 hw0 hw192 hPt (by omega) (.opt recvResultT) (adm_noTbl _ rfl) hL off hoff)
    | cr =>
      simpa only [prefixLiftQueryCode, prefixTagQW, Nat.add_zero] using
        primWShift_codeQueryNS (N₀ := 2 ^ 25) (wG := 2340) (wD := 0) h15 (Nat.zero_le _) (hS0 _)
          (fun _ hoff => zeroLenGuardBlk_wide25 hcapS hoff)
          (fun off hoff => ⟨optBaseTailDesCode_length w off,
            (wideSum_of_smallP h15 (sp_optBaseTailDesCode (by bound_solve) (by bound_solve)
              (by unfold optBaseTailDesLen at hoff; omega))).le⟩)
  · simp +zeta only [prefixLiftQueryCode, prefixTagQW]; exact primWShift_storeSlot_dummy h15

/-! ## §3. Shifted `compileComp`, `compilePhase`, & Wrapper Bounds -/

section ShiftedCompile

/-- Sum of `qW g` over all `.query g e` nodes in `cm`. -/
@[expose] def compQW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query g _ => qW g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQW qW c + compQW qW k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQW qW b

private theorem genW_codePrim_shift {N₀ : ℕ} (hN₀ : 15 ≤ N₀)
    {gE gP : Gen} {lE rE La lP rP Wp : ℕ}
    (hE : GenW N₀ gE lE rE La) (hP : PrimWShift N₀ Wp gP lP rP) :
    GenW N₀ (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) (La + Wp) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hP ((dst + 1) :: offs) (dst + 2) (o + lE) (offs_cons (by omega) ho) (by omega) (by omega)
  have eF := wideSum_of_smallP hN₀ (sp_copyFin (N := N₀) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]; exact ⟨by omega, by omega⟩

private def dummyEC25 {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) : ExtCodeC O I :=
  concreteExtCodeC ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩
    ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩

private theorem dummyEC25_extWC {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ExtWC (2 ^ 25) (dummyEC25 O I) :=
  concreteExtCodeC_extWC _ _ (by norm_num)
    ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩ ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩

/-- Shifted `GenW (2 ^ 25)` for `compileComp w E (concreteExtCodeC sc qc) cm`. -/
theorem compileComp_concreteExtCodeC_genW_shift {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} (hw192 : w ≤ 192)
    (E : ExtCode O) (opW : O.Op → ℕ) (hEW : ExtWOp (2 ^ 25) opW E)
    (sc : SampCode I) (hSmp : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s))
    (qc : QueryCode I) (qW : I.Tag → ℕ) (hQ : QueryWShift (2 ^ 25) qW qc) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW (2 ^ 25) (compileComp w E (concreteExtCodeC sc qc) cm)
        (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
        (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 25 := by bound_solve
  have hw25 : w ≤ 2 ^ 25 := by bound_solve
  have hDum := dummyEC25_extWC O I
  have hE := fun {Γ t} (e : Expr O Γ t) => compileExpr_genW_op E h15 hw25 hEW e
  intro Γ t cm
  have hM : ∀ {p L R W W'}, GenW (2 ^ 25) p L R W → W ≤ W' → GenW (2 ^ 25) p L R W' := genW_mono_L
  induction cm with
  | ret e => exact hM (hE e) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | bind _ _ ihc ihk => exact hM (Compile.CodeSizeCompile.genW_let h15 ihc ihk) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | ite b _ _ ihc ihd => exact hM (hDum.ite _ _ _ _ _ _ _ _ _ _ _ _ (hE b) ihc ihd) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | caseOpt e _ _ ihn ihs => exact hM (hDum.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (hE e) ihn ihs) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | caseSum e _ _ ihl ihr => exact hM (hDum.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (hE e) ihl ihr) (by simp only [compLitW, compOpW, compSamps, compQW, Nat.add_mul]; omega)
  | sample s e => exact hM (genW_codePrim_shift h15 (hE e) (hSmp s)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | query g e => exact hM (genW_codePrim_shift h15 (hE e) (hQ g)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | iter n e _ ih => exact hM (hDum.iter n _ _ _ _ _ _ _ _ (hE e) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | findM K l _ ih => exact hM (hDum.findM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | anyM K l _ ih => exact hM (hDum.anyM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | mapM K l _ ih => exact hM (hDum.mapM K _ _ _ _ _ _ _ _ (hE l) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | consumeFirstM K l _ mk ih => exact hM (hDum.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _ (hE l) ih (hE mk)) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)
  | foldM K l z _ ih => exact hM (hDum.foldM K _ _ _ _ _ _ _ _ _ _ _ _ (hE l) (hE z) ih) (by simp only [compLitW, compOpW, compSamps, compQW]; omega)

/-- Shifted `PrimWShift (2 ^ 25) 18330` for `atomicSampCodeR` (`64 ≤ w ≤ 192`). -/
theorem atomicSampCodeR_primWShift_25 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hI : I.smp = Compile.UnifSampRand.unifSamplersR _root_.ReductionDsl.AtomicBaseUnif.cost
      (Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (by omega))) :
    ∀ s, PrimWShift (2 ^ 25) 18330
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.gS s)
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.lS s)
      (Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI |>.rS s) := by
  have hCapW : wordCap w ≤ 2 ^ 193 := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hw192
    have h2 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by bound_solve
    unfold wordCap; omega
  have hSmpW := atomicSampCodeR_W (I := I) (N := 2 ^ 193) (w := w) (by omega) (by bound_solve) hCapW (by bound_solve) hI
  have hSmpL := atomicSampCodeR_L64 (I := I) (C := 47) hw le_rfl hI
  intro s offs dst o ho hd hl
  obtain ⟨h1, hsp⟩ := hSmpW.1 s offs dst o (fun k hk => by have := ho k hk; bound_solve) (by bound_solve) (by bound_solve)
  have hsl := hSmpL.1 s
  exact ⟨h1, by have := wideSum_le_390_of_smallP_193 hsp; rw [h1] at this; bound_solve⟩

/-- Joint length, shifted `wideSum (2 ^ 25)`, and `ramProgramBits` bound for `compilePhase`. -/
theorem compilePhase_len_wide_bits_25 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w cP Wpc Wcm : ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    (hGen : GenW (2 ^ 25) (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) Wcm)
    (hp1 : pc.pre.length + pc.suf.length ≤ cP)
    (hp2 : wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf ≤ Wpc)
    (hp3 : ∀ k ∈ pc.offs, k ≤ 2 ^ 25)
    (hd : pc.dst + compReq E EC cm ≤ 2 ^ 25)
    (hl : pc.pre.length + compLen E EC cm ≤ 2 ^ 25)
    (hpLen : cP + compLen E EC cm + 1 ≤ 2 ^ 25) :
    (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 ∧
    wideSum (2 ^ 25) (compilePhase w E EC pc cm) ≤ Wpc + Wcm ∧
    ramProgramBits (compilePhase w E EC pc cm) ≤ 66 + 98 * (cP + compLen E EC cm + 1) + Wpc + Wcm := by
  obtain ⟨h1, h2⟩ := hGen pc.offs pc.dst pc.pre.length hp3 hd hl
  have hlen : (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 := by
    rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 25) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, Compile.CodeSize.fmax]
    exact ite_eq_left_iff.2 fun h => absurd (by bound_solve) h
  have h0 : wideSum (2 ^ 25) ([] : List (RAMInstr numRegs)) = 0 := rfl
  have hwide : wideSum (2 ^ 25) (compilePhase w E EC pc cm) ≤ Wpc + Wcm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega
  have hprog := ramProgramBits_le_44_wide (N₀ := 2 ^ 25) (by bound_solve) (compilePhase w E EC pc cm)
  have hnf := natFieldBits_25_le
  have hnfLen : natFieldBits (compilePhase w E EC pc cm).length ≤ 54 := by
    have hlt : (compilePhase w E EC pc cm).length < 2 ^ 26 := by bound_solve
    have := natFieldBits_le_of_lt_two_pow hlt; omega
  have hmul : (compilePhase w E EC pc cm).length * (44 + natFieldBits (2 ^ 25)) ≤
      98 * (cP + compLen E EC cm + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (by omega) hlen
  exact ⟨hlen, hwide, by omega⟩

private abbrev Wrap25 (pc : PhaseCode) (d : ℕ) : Prop :=
  pc.pre.length + pc.suf.length ≤ 16000 ∧ wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf ≤ 1560 ∧
    (∀ k ∈ pc.offs, k ≤ 2 ^ 25) ∧ pc.dst = d

private theorem wrap25_of_nat {pc : PhaseCode} {d L W K : ℕ}
    (h : pc.pre.length + pc.suf.length = L ∧ wideSum (2 ^ 25) pc.pre + wideSum (2 ^ 25) pc.suf = W ∧
      ∀ k ∈ pc.offs, k ≤ K) (hL : L ≤ 16000) (hW : W ≤ 1560) (hK : K ≤ 2 ^ 25) (hd : pc.dst = d) :
    Wrap25 pc d := ⟨by omega, by omega, fun k hk => (h.2.2 k hk).trans hK, hd⟩

section WrapHelpers
variable {S : Setup} {ℓ w FB HB r x lB tD tS : ℕ} {Pt : Type} [BitCodec Pt]

private theorem compInitPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (hHB : HB ≤ 2 ^ 193) (hl : lB ≤ 30000000) :
    Wrap25 (compInitPC ℓ w Pt (by omega) FB HB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hwHB := wideBits_const_25_le_390 regHp hHB
  have huLen : (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by decide) (hw192.trans (by decide)) FB HB r x lB tD tS
    (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (dst := 3) (by decide) (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, huLen]; omega)
  rw [unitLayA_phaseDesLen, huLen] at hsz; exact wrap25_of_nat hsz (by decide) (by omega) (by decide) rfl

private theorem compHandlePC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hl : lB ≤ 30000000) :
    Wrap25 (compHandlePC S ℓ w Pt hw4 FB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hw8ℓ := wideBits_const_25_le_390 Compile.MacroWord.Nav.rN h8ℓ
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp); have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 25) Pt hw4 (by decide) (hw192.trans (by decide))
    FB r x lB tD tS (dst := 3) (by decide) (by rw [hbhLen]; omega)
  exact ⟨hsz.1, hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by decide), rfl⟩

private theorem compPreSaveQPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hl : lB ≤ 30000000) :
    Wrap25 (CompGameDesSer.compPreSaveQPC S ℓ w Pt hw4 FB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hw8ℓ := wideBits_const_25_le_390 Compile.MacroWord.Nav.rN h8ℓ
  have hsL := compPreSumSer_len_le S ℓ w Pt; have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compPreSaveQPC_size_wide S ℓ w (2 ^ 25) Pt hw4 (by decide) (hw192.trans (by decide))
    FB r x lB tD tS (dst := 3) (by decide) (by rw [hbhLen]; omega)
  exact ⟨hsz.1, hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by decide), rfl⟩

private theorem compCdPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (hl : lB ≤ 30000000) :
    Wrap25 (CompGameDesSer.compCdPC ℓ w Pt (by omega) FB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB
  have hsL := prefixCtxSerA_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := []) (by simp)
  have hsz := natCdPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by decide) (hw192.trans (by decide)) FB r x lB tD tS
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList (by rw [boolLayA_layMaxK]; decide)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) (dst := 3) (by decide) (fun o ho => sp_prefixCtxSerA [] o ho)
    (by rw [boolLayA_phaseDesLen]; omega)
  rw [boolLayA_phaseDesLen] at hsz; exact wrap25_of_nat hsz (by omega) (by omega) (by decide) rfl

private theorem compResPairPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (hl : lB ≤ 30000000) :
    Wrap25 (CompGameDesSer.compResPairPC S ℓ w Pt (by omega) FB r x lB tD tS) 4 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsz := compResPairPC_size_wide S ℓ w (2 ^ 25) Pt (by omega) (by decide) (hw192.trans (by decide))
    FB r x lB tD tS (dst := 4) (by decide) (by omega)
  exact ⟨hsz.1.trans (by decide), hsz.2.1.le.trans (by omega), fun k hk => (hsz.2.2.1 k hk).trans (by decide), rfl⟩

private theorem compFinBoolPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (hl : lB ≤ 30000000) :
    Wrap25 (CompGameDesSer.compFinishPC ℓ w Pt (by omega) FB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hbLen : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by decide) (hw192.trans (by decide)) FB r x lB tD tS
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList (by rw [boolLayA_layMaxK]; decide)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (dst := 3) (by decide) (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, hbLen]; omega)
  rw [boolLayA_phaseDesLen, hbLen] at hsz; exact wrap25_of_nat hsz (by decide) (by omega) (by decide) rfl

private theorem compFinBoolPairPC_wrap25 (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 193)
    (hl : lB ≤ 30000000) :
    Wrap25 (CompGameDesSer.compFin2PC ℓ w Pt (by omega) FB r x lB tD tS) 3 := by
  have hwFB := wideBits_const_25_le_390 regFp hFB; have hbLen : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl
  have hsz := natFin2PC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
    (by omega) (by decide) (hw192.trans (by decide)) FB r x lB tD tS
    (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; decide)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (dst := 3) (by decide) (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolPairLayA_phaseDesLen, hbLen]; omega)
  rw [boolPairLayA_phaseDesLen, hbLen] at hsz; exact wrap25_of_nat hsz (by decide) (by omega) (by decide) rfl

private theorem compNatRC_wrappers_25 {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (hlI : compLen E EC R.init ≤ 30000000) (hlS : compLen E EC R.handle ≤ 30000000)
    (hlF : compLen E EC R.finish ≤ 30000000) (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    let rc := compNatRC hw4 E EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
    Wrap25 rc.init 3 ∧ Wrap25 rc.step 3 ∧ Wrap25 rc.fin 3 :=
  ⟨compInitPC_wrap25 hw4 hw192 hFB hHB hlI,
   compHandlePC_wrap25 hw4 hw192 hFB h8ℓ hlS,
   compFinBoolPC_wrap25 hw4 hw192 hFB hlF⟩

/-- Shifted `N₀ = 2 ^ 25` wrapper bounds for all 6 phases of `compNatRC2SaveQ`. -/
private theorem compNatRC2SaveQ_wrappers_25 {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (hl1 : compLen E EC R.init ≤ 30000000) (hl2 : compLen E EC R.handlePre ≤ 30000000)
    (hl3 : compLen E EC R.chDone ≤ 30000000) (hl4 : compLen E EC R.resume ≤ 30000000)
    (hl5 : compLen E EC R.handlePost ≤ 30000000) (hl6 : compLen E EC R.finish ≤ 30000000)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) :
    let rc := compNatRC2SaveQ hw4 E EC R FB HB xI xP xC xR xO xF
      tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    Wrap25 rc.init 3 ∧ Wrap25 rc.pre 3 ∧ Wrap25 rc.cd 3 ∧
      Wrap25 rc.res 4 ∧ Wrap25 rc.post 3 ∧ Wrap25 rc.fin 3 :=
  ⟨compInitPC_wrap25 hw4 hw192 hFB hHB hl1,
   compPreSaveQPC_wrap25 hw4 hw192 hFB h8ℓ hl2,
   compCdPC_wrap25 hw4 hw192 hFB hl3,
   compResPairPC_wrap25 hw4 hw192 hFB hl4,
   compHandlePC_wrap25 hw4 hw192 hFB h8ℓ hl5,
   compFinBoolPairPC_wrap25 hw4 hw192 hFB hl6⟩
end WrapHelpers

end ShiftedCompile

/-! ## §4. Unlifted-AST `uExprG` / `uCompG` & `compLitW_liftC_le` (`≤ 6 * c.size`) -/

/-- Upper-bound summary of lifting an `Expr` through `OpQuery.liftE` and compiling it. -/
structure URes where
  qf : Bool
  nodes : ℕ
  len : ℕ
  opW : ℕ
  mprimQ : ℕ
  qLen : ℕ
  deriving Repr, DecidableEq

/-- `compNodes` of `liftE e`: `nodes + 1` when `qFree` (wrapped in `.ret`), else `nodes`. -/
@[expose] def URes.compN (s : URes) : ℕ := if s.qf then s.nodes + 1 else s.nodes

/-- Upper-bound summary of lifting a `Comp` through `OpQuery.liftC` and compiling it. -/
structure CRes where
  nodes : ℕ
  len : ℕ
  opW : ℕ
  samps : ℕ
  mprimQ : ℕ
  gameQ : ℕ
  qLen : ℕ
  deriving Repr, DecidableEq

@[expose] def CRes.add (a b : CRes) : CRes :=
  ⟨a.nodes + b.nodes, a.len + b.len, a.opW + b.opW, a.samps + b.samps,
   a.mprimQ + b.mprimQ, a.gameQ + b.gameQ, a.qLen + b.qLen⟩

abbrev uUn (lQ : ℕ) (sa : URes) : URes :=
  if sa.qf then ⟨true, sa.nodes + 1, sa.len + lQ, sa.opW, 0, 0⟩
  else ⟨false, sa.compN + 4, sa.len + (lQ + 12), sa.opW, sa.mprimQ, sa.qLen⟩

abbrev uBin (nE lQ lE : ℕ) (sa sb : URes) : URes :=
  if sa.qf && sb.qf then
    ⟨true, sa.nodes + sb.nodes + 1, sa.len + sb.len + lQ, sa.opW + sb.opW, 0, 0⟩
  else
    ⟨false, sa.compN + sb.compN + nE, sa.len + sb.len + lE, sa.opW + sb.opW,
     sa.mprimQ + sb.mprimQ, sa.qLen + sb.qLen⟩

abbrev uTri (nE lQ lE : ℕ) (sa sb sc : URes) : URes :=
  if sa.qf && sb.qf && sc.qf then
    ⟨true, sa.nodes + sb.nodes + sc.nodes + 1, sa.len + sb.len + sc.len + lQ,
     sa.opW + sb.opW + sc.opW, 0, 0⟩
  else
    ⟨false, sa.compN + sb.compN + sc.compN + nE, sa.len + sb.len + sc.len + lE,
     sa.opW + sb.opW + sc.opW, sa.mprimQ + sb.mprimQ + sc.mprimQ, sa.qLen + sb.qLen + sc.qLen⟩

abbrev cBranch (lQ lE : ℕ) (se : URes) (sc sd : CRes) : CRes :=
  ⟨(if se.qf then se.nodes + 1 else se.compN + 3) + sc.nodes + sd.nodes,
   se.len + sc.len + sd.len + (if se.qf then lQ else lE), se.opW + sc.opW + sd.opW,
   sc.samps + sd.samps, se.mprimQ + sc.mprimQ + sd.mprimQ, sc.gameQ + sd.gameQ,
   se.qLen + sc.qLen + sd.qLen⟩

abbrev cLoop1 (lQ lE : ℕ) (se : URes) (sb : CRes) : CRes :=
  ⟨(if se.qf then se.nodes + 1 else se.compN + 3) + sb.nodes,
   se.len + sb.len + (if se.qf then lQ else lE), se.opW + sb.opW, sb.samps,
   se.mprimQ + sb.mprimQ, sb.gameQ, se.qLen + sb.qLen⟩

/-- Structural `URes` evaluator on any unlifted `Expr O Γ t`. -/
@[expose] def uExprG {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → URes
  | _, _, .var _ => ⟨true, 1, 6, 0, 0, 0⟩
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => ⟨true, 1, 4, 0, 0, 0⟩
  | _, _, .nil => ⟨true, 1, 11, 0, 0, 0⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b =>
      uBin 6 10 34 (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a =>
      uUn 8 (uExprG isC opL opW opQL opQW a)
  | _, _, .lt a b => uBin 6 11 35 (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .eqN a b => uBin 6 15 39 (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .ite c a b =>
      uTri 3 6 18 (uExprG isC opL opW opQL opQW c) (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .pair a b => uBin 6 18 42 (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .fst a | _, _, .snd a => uUn 9 (uExprG isC opL opW opQL opQW a)
  | _, _, .inl a | _, _, .inr a | _, _, .some a => uUn 16 (uExprG isC opL opW opQL opQW a)
  | _, _, .caseOpt e n s =>
      uTri 3 21 33 (uExprG isC opL opW opQL opQW e) (uExprG isC opL opW opQL opQW n) (uExprG isC opL opW opQL opQW s)
  | _, _, .caseSum e l r =>
      uTri 3 39 51 (uExprG isC opL opW opQL opQW e) (uExprG isC opL opW opQL opQW l) (uExprG isC opL opW opQL opQW r)
  | _, _, .letE e b => uBin 1 6 6 (uExprG isC opL opW opQL opQW e) (uExprG isC opL opW opQL opQW b)
  | _, _, .op o a =>
      let sa := uExprG isC opL opW opQL opQW a
      if isC o then
        ⟨false, sa.compN + 35, sa.len + 450, sa.opW + 1400 + opQW o, sa.mprimQ + 1, sa.qLen + opQL o⟩
      else if sa.qf then ⟨true, sa.nodes + 1, sa.len + opL o, sa.opW + opW o, 0, 0⟩
      else ⟨false, sa.compN + 4, sa.len + 12 + opL o, sa.opW + opW o, sa.mprimQ, sa.qLen⟩
  | _, _, .cons x l => uBin 6 28 52 (uExprG isC opL opW opQL opQW x) (uExprG isC opL opW opQL opQW l)
  | _, _, .len l => uUn 5 (uExprG isC opL opW opQL opQW l)
  | _, _, .take n l => uBin 6 19 43 (uExprG isC opL opW opQL opQW n) (uExprG isC opL opW opQL opQW l)
  | _, _, .appendL _ a b => uBin 6 37 61 (uExprG isC opL opW opQL opQW a) (uExprG isC opL opW opQL opQW b)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      uBin 3 52 64 (uExprG isC opL opW opQL opQW l) (uExprG isC opL opW opQL opQW p)
  | _, _, .foldrB _ l z f =>
      uTri 13 52 181 (uExprG isC opL opW opQL opQW l) (uExprG isC opL opW opQL opQW z) (uExprG isC opL opW opQL opQW f)
  | _, _, .tconst a => uUn 40 (uExprG isC opL opW opQL opQW a)
  | _, _, .tget m i => uBin 6 40 64 (uExprG isC opL opW opQL opQW m) (uExprG isC opL opW opQL opQW i)
  | _, _, .tset m i a =>
      uTri 8 52 88 (uExprG isC opL opW opQL opQW m) (uExprG isC opL opW opQL opQW i) (uExprG isC opL opW opQL opQW a)

/-- Structural `CRes` evaluator on any unlifted `Comp O I Γ t`. -/
@[expose] def uCompG {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (gQ : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → CRes
  | _, _, .ret e => let se := uExprG isC opL opW opQL opQW e; ⟨se.compN, se.len, se.opW, 0, se.mprimQ, 0, se.qLen⟩
  | _, _, .bind c k =>
      let sc := uCompG isC opL opW opQL opQW gQ c; let sk := uCompG isC opL opW opQL opQW gQ k
      ⟨sc.nodes + sk.nodes + 1, sc.len + sk.len + 6, sc.opW + sk.opW, sc.samps + sk.samps,
       sc.mprimQ + sk.mprimQ, sc.gameQ + sk.gameQ, sc.qLen + sk.qLen⟩
  | _, _, .ite b c d => cBranch 6 18 (uExprG isC opL opW opQL opQW b) (uCompG isC opL opW opQL opQW gQ c) (uCompG isC opL opW opQL opQW gQ d)
  | _, _, .caseOpt e n s => cBranch 21 33 (uExprG isC opL opW opQL opQW e) (uCompG isC opL opW opQL opQW gQ n) (uCompG isC opL opW opQL opQW gQ s)
  | _, _, .caseSum e l r => cBranch 39 51 (uExprG isC opL opW opQL opQW e) (uCompG isC opL opW opQL opQW gQ l) (uCompG isC opL opW opQL opQW gQ r)
  | _, _, .sample _ e =>
      let se := uExprG isC opL opW opQL opQW e
      ⟨if se.qf then se.nodes + 1 else se.compN + 3, se.len + (if se.qf then 53 else 65), se.opW, 1, se.mprimQ, 0, se.qLen⟩
  | _, _, .query _ e =>
      let se := uExprG isC opL opW opQL opQW e
      ⟨if se.qf then se.nodes + 1 else se.compN + 3, se.len + (if se.qf then 0 else 12), se.opW, 0, se.mprimQ, 1, se.qLen + gQ⟩
  | _, _, .iter _ e b => cLoop1 28 40 (uExprG isC opL opW opQL opQW e) (uCompG isC opL opW opQL opQW gQ b)
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      cLoop1 52 64 (uExprG isC opL opW opQL opQW e) (uCompG isC opL opW opQL opQW gQ b)
  | _, _, .consumeFirstM _ l p mk =>
      let sl := uExprG isC opL opW opQL opQW l; let sp := uCompG isC opL opW opQL opQW gQ p
      let sm := uExprG isC opL opW opQL opQW mk
      ⟨(if sl.qf && sm.qf then sl.nodes + sm.nodes + 1 else sl.compN + sm.compN + 30) + sp.nodes,
       sl.len + sp.len + sm.len + (if sl.qf && sm.qf then 104 else 410),
       sl.opW + sp.opW + sm.opW, sp.samps, sl.mprimQ + sp.mprimQ + sm.mprimQ, sp.gameQ, sl.qLen + sp.qLen + sm.qLen⟩
  | _, _, .foldM _ l z f =>
      let sl := uExprG isC opL opW opQL opQW l; let sz := uExprG isC opL opW opQL opQW z
      let sf := uCompG isC opL opW opQL opQW gQ f
      ⟨(if sl.qf && sz.qf then sl.nodes + sz.nodes + 1 else sl.compN + sz.compN + 5) + sf.nodes,
       sl.len + sz.len + sf.len + (if sl.qf && sz.qf then 47 else 71),
       sl.opW + sz.opW + sf.opW, sf.samps, sl.mprimQ + sz.mprimQ + sf.mprimQ, sf.gameQ, sl.qLen + sz.qLen + sf.qLen⟩

section OpMeta
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

@[expose] def aIsC : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool | .inl (.inl _) => false | _ => true
@[expose] def aOpL : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ | .inl (.inl o) => compOpLen o | _ => 0
@[expose] def aOpW : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ | .inl (.inl o) => compOpW25 o | _ => 0
@[expose] def eIsC (o : (e2eOps ℓ P C K decT encT).Op) : Bool := aIsC (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpL (o : (e2eOps ℓ P C K decT encT).Op) : ℕ := aOpL (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpW (o : (e2eOps ℓ P C K decT encT).Op) : ℕ := aOpW (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpQL (o : (e2eOps ℓ P C K decT encT).Op) : ℕ := aOpQL (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
@[expose] def eOpQW (o : (e2eOps ℓ P C K decT encT).Op) : ℕ := aOpQW (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o)
end OpMeta

local macro "uEA(" e:term ")" : term => `(uExprG aIsC aOpL aOpW aOpQL aOpQW $e)
local macro "uCA(" g:term "," c:term ")" : term => `(uCompG aIsC aOpL aOpW aOpQL aOpQW $g $c)

/-! ### 4.1 Invariance under renamings, casts, and `e2eOps → atomicE2EOps` lifters -/

section UInvariance
variable {S : Sig} {O : Ops S} (isC : O.Op → Bool) (opL opW opQL opQW : O.Op → ℕ)
  {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[simp] theorem uExprG_renameM {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    uExprG isC opL opW opQL opQW (e.renameM ξ) = uExprG isC opL opW opQL opQW e := by
  induction e generalizing Δ <;> simp [Expr.renameM, uExprG, *]

@[simp] private theorem uExprG_renExpr {Γ Δ : List (Ty S)} (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    uExprG isC opL opW opQL opQW (renExpr f e) = uExprG isC opL opW opQL opQW e := by
  induction e generalizing Δ <;> simp [renExpr, uExprG, *]

@[simp] theorem uExprG_wk1Expr {a b : Ty S} {Γ : List (Ty S)} (e : Expr O [a] b) :
    uExprG isC opL opW opQL opQW (wk1Expr (Γ := Γ) e) = uExprG isC opL opW opQL opQW e :=
  uExprG_renExpr isC opL opW opQL opQW wk1Ren e

@[simp] theorem uCompG_renComp (gQ : ℕ) {Γ Δ : List (Ty S)} (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    uCompG isC opL opW opQL opQW gQ (renComp f c) = uCompG isC opL opW opQL opQW gQ c := by
  induction c generalizing Δ <;> simp [renComp, uCompG, uExprG_renExpr, *]

@[simp] theorem uCompG_wk1Comp (gQ : ℕ) {a b : Ty S} {Γ : List (Ty S)} (c : Comp O I [a] b) :
    uCompG isC opL opW opQL opQW gQ (wk1Comp (Γ := Γ) c) = uCompG isC opL opW opQL opQW gQ c :=
  uCompG_renComp isC opL opW opQL opQW gQ wk1Ren c

@[simp] private theorem uExprG_castExpr {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl

@[simp] private theorem uExprG_castExprTy_start {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl

@[simp] private theorem uExprG_castExprTy_dr {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    uExprG isC opL opW opQL opQW (Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) =
      uExprG isC opL opW opQL opQW e := by cases h; rfl

@[simp] private theorem uCompG_reSampC (f : SampFn I) (gQ : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    uCompG isC opL opW opQL opQW gQ (reSampC f c) = uCompG isC opL opW opQL opQW gQ c := by
  induction c <;> simp [reSampC, uCompG, *] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end UInvariance

section ULiftInvariance
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem liftE2EOp_start_eq_aux (o : (e2eOps ℓ P C K decT encT).Op) :
    Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EOp (Pt := Pt) o =
      Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c <;> [cases o; cases cc; cases c] <;> rfl

private theorem liftE2EOp_dr_eq_aux (o : (e2eOps ℓ P C K decT encT).Op) :
    Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o =
      Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o := by
  rcases o with o | cc | c <;> [cases o; cases cc; cases c] <;> rfl

@[simp] theorem uExprG_liftE2EExpr_aux {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uEA(Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, uExprG_castExpr, uExprG, ih, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, uExprG, *]

@[simp] theorem uExprG_liftE2EExpr_start {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uEA(Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, uExprG_castExprTy_start, uExprG, ih, liftE2EOp_start_eq_aux, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, uExprG, *]

@[simp] theorem uExprG_liftE2EExpr_dr {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    uEA(Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e) =
      uExprG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e := by
  induction e with
  | op o a ih => simp only [Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, uExprG_castExprTy_dr, uExprG, ih, liftE2EOp_dr_eq_aux, eIsC, eOpL, eOpW, eOpQL, eOpQW]; rfl
  | _ => simp [Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, uExprG, *]

@[simp] private theorem uCompG_castComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (gQ : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)} (h : t₁ = t₂)
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t₁) :
    uCA(gQ, Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) = uCA(gQ, c) := by cases h; rfl

@[simp] theorem uCompG_liftSessionComp (gQ : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) :
    uCA(gQ, Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) c) =
      uCompG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c := by
  induction c <;> simp [Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp, uCompG, *]

@[simp] private theorem uCompG_liftSampleComp {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (gQ : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (s : _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase)
    (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ .unit) :
    uCA(gQ, Proofs.E2E.Dsl.HaltedDrSessionLifter.liftSampleComp I hsmp s a) =
      let ra := uEA(a)
      CRes.mk (if ra.qf then ra.nodes + 1 else ra.compN + 3) (ra.len + if ra.qf then 53 else 65)
        ra.opW 1 ra.mprimQ 0 ra.qLen := by
  rcases I with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp; rcases s with _ | N | (_ | _) <;> rfl

@[simp] theorem uCompG_liftE2ECoinComp {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (gQ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT)
      (Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t) :
    uCA(gQ, Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c) =
      uCompG (eIsC (Pt := Pt)) (eOpL (Pt := Pt)) (eOpW (Pt := Pt)) (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c := by
  induction c with
  | query q _ => exact Empty.elim q
  | _ => simp [Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp, uCompG, *]
end ULiftInvariance

/-! ### 4.2 Exact transfer from `uExprG` / `uCompG` to compiled stats -/

section StatsHelpers
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {Γ Δ : List (Ty S)} {t : Ty S}

section RenameM
variable (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
private theorem exprNodes_renameM (e : Expr O Γ t) : exprNodes (e.renameM ξ) = exprNodes e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprNodes, *]
private theorem exprLen_renameM (E : ExtCode O) (e : Expr O Γ t) : exprLen E (e.renameM ξ) = exprLen E e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprLen, *]
private theorem exprOpW_renameM (opW : O.Op → ℕ) (e : Expr O Γ t) : exprOpW opW (e.renameM ξ) = exprOpW opW e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprOpW, *]
private theorem exprLitW_renameM (e : Expr O Γ t) : exprLitW (e.renameM ξ) = exprLitW e := by
  induction e generalizing Δ <;> simp [Expr.renameM, exprLitW, *]
private theorem compNodes_renameM (c : Comp O I Γ t) : compNodes (c.renameM ξ) = compNodes c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compNodes, exprNodes_renameM, *]
private theorem compLen_renameM (E : ExtCode O) (EC : ExtCodeC O I) (c : Comp O I Γ t) :
    compileComp.compLen E EC (c.renameM ξ) = compileComp.compLen E EC c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compileComp.compLen, exprLen_renameM, *]
private theorem compOpW_renameM (opW : O.Op → ℕ) (c : Comp O I Γ t) : compOpW opW (c.renameM ξ) = compOpW opW c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compOpW, exprOpW_renameM, *]
private theorem compSamps_renameM (c : Comp O I Γ t) : compSamps (c.renameM ξ) = compSamps c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compSamps, *]
private theorem compQW_renameM (qW : I.Tag → ℕ) (c : Comp O I Γ t) : compQW qW (c.renameM ξ) = compQW qW c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compQW, *]
private theorem compLitW_renameM (c : Comp O I Γ t) : compLitW (c.renameM ξ) = compLitW c := by
  induction c generalizing Δ <;> simp [Comp.renameM, compLitW, exprLitW_renameM, *]
end RenameM

private theorem compOps_inlR_iff {R : RestQ S T} {P : O.Op → Prop} (c : Comp O I Γ t) :
    CompOps P (Comp.inlR I R c) ↔ CompOps P c := by
  induction c with | query _ _ => exact Iff.rfl | _ => simp [Comp.inlR, CompOps, *]

private theorem compOps_inlR_of_renameM {R : RestQ S T} {P : O.Op → Prop}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) (h : CompOps P (Comp.inlR I R (c.renameM ξ))) :
    CompOps P (Comp.inlR I R c) :=
  (compOps_inlR_iff c).2 ((Compile.LiftOpsOn.compOps_renameM c ξ).1 ((compOps_inlR_iff _).1 h))

private theorem compLitW_inlR {R : RestQ S T} (c : Comp O I Γ t) : compLitW (Comp.inlR I R c) = compLitW c := by
  induction c with | query _ _ => rfl | _ => simp [Comp.inlR, compLitW, *]

private theorem compQW_inlR (Rt : RestQ S T) (qC : (Iface.addRest I Rt).Tag → ℕ)
    (c : Comp O I Γ t) : compQW qC (Comp.inlR I Rt c) = compQW (fun g => qC (.inl g)) c := by
  induction c <;> simp [Comp.inlR, compQW, *]

section ECLen
variable (sc : SampCode I) (qc : QueryCode I)
private theorem ec_iteLen (lb lc ld : ℕ) : (concreteExtCodeC (O := O) sc qc).iteLen lb lc ld = lb + 4 + (ld + 2 + lc) := rfl
private theorem ec_iteLen_le (lb lc ld : ℕ) : (concreteExtCodeC (O := O) sc qc).iteLen lb lc ld ≤ lb + lc + ld + 6 := by rw [ec_iteLen]; omega
private theorem ec_caseOptLen (le ln ls : ℕ) : (concreteExtCodeC (O := O) sc qc).caseOptLen le ln ls = le + 4 + (ln + 2 + (9 + ls + 6)) := rfl
private theorem ec_caseOptLen_le (le ln ls : ℕ) : (concreteExtCodeC (O := O) sc qc).caseOptLen le ln ls ≤ le + ln + ls + 21 := by rw [ec_caseOptLen]; omega
private theorem ec_caseSumLen (le ll lr : ℕ) : (concreteExtCodeC (O := O) sc qc).caseSumLen le ll lr = le + 7 + (9 + ll + 6 + 2 + (9 + lr + 6)) := rfl
private theorem ec_caseSumLen_le (le ll lr : ℕ) : (concreteExtCodeC (O := O) sc qc).caseSumLen le ll lr ≤ le + ll + lr + 39 := by rw [ec_caseSumLen]; omega
private theorem ec_iterLen (n le lb) : (concreteExtCodeC (O := O) sc qc).iterLen n le lb = le + lb + 28 := rfl
private theorem ec_findMLen (K le lp) : (concreteExtCodeC (O := O) sc qc).findMLen K le lp = le + lp + 47 := rfl
private theorem ec_anyMLen (K le lp) : (concreteExtCodeC (O := O) sc qc).anyMLen K le lp = le + lp + 47 := rfl
private theorem ec_mapMLen (K le lf) : (concreteExtCodeC (O := O) sc qc).mapMLen K le lf = le + lf + 52 := rfl
private theorem ec_consumeFirstMLen (K ll lp lm) : (concreteExtCodeC (O := O) sc qc).consumeFirstMLen K ll lp lm = ll + lp + lm + 104 := rfl
private theorem ec_foldMLen (K ll lz lf) : (concreteExtCodeC (O := O) sc qc).foldMLen K ll lz lf = ll + lz + lf + 47 := rfl
end ECLen
end StatsHelpers

private theorem exprLitW_exprUnInl {S : Sig} {O₁ O₂ : Ops S} {Γ t}
    (e : Expr (Ops.sum O₁ O₂) Γ t) (he : ExprOps IsInlOp e) : exprLitW (exprUnInl e he) = exprLitW e := by
  induction e with
  | op o _ ih => rcases o with _ | _; exact ih he.2; exact nomatch he.1
  | _ => dsimp only [ExprOps] at he; simp_all [exprUnInl, exprLitW]

private theorem compLitW_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) :
    compLitW (compUnInl c h) = compLitW c := by
  induction c <;> (dsimp only [CompOps] at h; simp_all [compUnInl, compLitW, exprLitW_exprUnInl])

private theorem compQW_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qC : I.Tag → ℕ) {Γ t} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) :
    compQW qC (compUnInl c h) = compQW qC c := by
  induction c <;> simp_all [compUnInl, compQW]

private theorem bits_pos (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

private theorem exprLitW_le_6_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : exprLitW e ≤ 6 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [exprLitW]
  | nat n => have := bits_pos n; simp only [exprLitW, Expr.size]; omega
  | mulK k _ ih | divK k _ ih | modK k _ ih => have := bits_pos k; simp only [exprLitW, Expr.size]; omega
  | _ => simp only [exprLitW, Expr.size] at *; omega

private theorem compLitW_liftE_le_6_size {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPost0 : ∀ o (h : (tbl o).isSome = true), exprLitW ((tbl o).get h).post = 0)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : compLitW (liftE I E tbl stbl e) ≤ 6 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp [liftE, compLitW, exprLitW]
  | nat n => have := bits_pos n; simp only [liftE, compLitW, exprLitW, Expr.size]; omega
  | op o a iha =>
      dsimp only [liftE]; split_ifs with h1
      · change compLitW (liftE I E tbl stbl a) + (0 + exprLitW (Expr.renameM ReductionDsl.top2Ren ((tbl o).get h1).post)) ≤ _
        rw [exprLitW_renameM, hPost0 o h1]; simp only [Expr.size]; omega
      · dsimp only [guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, exprLitW, Expr.size]; omega
  | mulK k _ iha | divK k _ iha | modK k _ iha =>
      have := bits_pos k; dsimp only [liftE, guardQ]; split_ifs; exact exprLitW_le_6_size _; simp only [compLitW, exprLitW, Expr.size]; omega
  | _ =>
      dsimp only [liftE, guardQ]; split_ifs
      · exact exprLitW_le_6_size _
      · simp only [compLitW, Comp.wk1, Comp.wk2, compLitW_renameM, exprLitW, Expr.size] at *; omega

/-- Sharp literal-wide-bits bound: `compLitW (liftC ... c) ≤ 6 * c.size`. -/
theorem compLitW_liftC_le_6_size {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPost0 : ∀ o (h : (tbl o).isSome = true), exprLitW ((tbl o).get h).post = 0)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (liftC I E tbl stbl c) ≤ 6 * c.size := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') => compLitW_liftE_le_6_size I E tbl stbl hPost0 e
  have h0 := fun {Γ' t'} (e : Expr O Γ' t') => exprLitW_le_6_size e
  induction c with
  | ret e => exact (hE e).trans (by simp only [Comp.size]; omega)
  | bind _ _ ihc ihk => simp only [liftC, compLitW, Comp.size]; omega
  | sample s e =>
      have he := hE e; have he0 := h0 e
      by_cases hst : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp only [liftC, hst, hq, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, compLitW, exprLitW] <;>
        first | exact he0.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size))
              | exact (Nat.add_zero _).le.trans (he.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size)))
  | query _ e =>
      have he := hE e; have he0 := h0 e
      by_cases hq : qFree tbl e = true <;>
        simp only [liftC, hq, ↓reduceIte, Bool.false_eq_true, compLitW, exprLitW]
      · exact he0.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size))
      · exact (Nat.add_zero _).le.trans (he.trans (Nat.mul_le_mul_left 6 (Nat.le_succ e.size)))
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
      have := hE b; have := h0 b
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, Comp.wk1, compLitW_renameM, exprLitW, Comp.size] <;> omega
  | consumeFirstM _ l _ mk _ =>
      have := hE l; have := h0 l; have := hE mk; have := h0 mk
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, compLitW_renameM, exprLitW, Comp.size] <;> omega
  | foldM _ l z _ _ =>
      have := hE l; have := h0 l; have := hE z; have := h0 z
      dsimp only [liftC]; split_ifs <;> simp only [compLitW, Comp.wk1, compLitW_renameM, exprLitW, Comp.size] <;> omega

private theorem uUn_qf (d : ℕ) (s : URes) : (uUn d s).qf = s.qf := by
  dsimp only [uUn]; cases s.qf <;> rfl
private theorem uBin_qf (n lQ lE : ℕ) (a b : URes) : (uBin n lQ lE a b).qf = (a.qf && b.qf) := by
  dsimp only [uBin]; cases a.qf <;> cases b.qf <;> rfl
private theorem uTri_qf (n lQ lE : ℕ) (a b c : URes) : (uTri n lQ lE a b c).qf = (a.qf && b.qf && c.qf) := by
  dsimp only [uTri]; cases a.qf <;> cases b.qf <;> cases c.qf <;> rfl
private theorem ures_compN_mk_false (n l w m q : ℕ) : (URes.mk false n l w m q).compN = n := rfl

private abbrev pureE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) :
    Expr (atomicPureOps ℓ Pt) Γ t :=
  exprUnInl (exprUnInl e (PureifyOps.exprOps_isInl_of_pure e h).1)
    (PureifyOps.exprOps_exprUnInl e (PureifyOps.exprOps_isInl_of_pure e h).1
      (PureifyOps.exprOps_isInl_of_pure e h).2)

private abbrev pureC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t) (h : CompOps IsPureE2EOp c) :
    Comp (atomicPureOps ℓ Pt) I Γ t :=
  compUnInl (compUnInl c (PureifyOps.compOps_isInl_of_pure c h).1)
    (PureifyOps.compOps_compUnInl c (PureifyOps.compOps_isInl_of_pure c h).1
      (PureifyOps.compOps_isInl_of_pure c h).2)

private abbrev ESt {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I) (qW : I.Tag → ℕ)
    {Γ t} (cm : Comp (atomicPureOps ℓ Pt) I Γ t) (u : URes) : Prop :=
  compNodes cm ≤ u.compN ∧ compileComp.compLen E EC cm ≤ u.len + u.qLen ∧
  compOpW compOpW25 cm + compQW qW cm ≤ u.opW ∧ compSamps cm = 0

private abbrev CSt {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I) (qW : I.Tag → ℕ)
    (gQW : ℕ) {Γ t} (cm : Comp (atomicPureOps ℓ Pt) I Γ t) (u : CRes) : Prop :=
  compNodes cm ≤ u.nodes ∧ compileComp.compLen E EC cm ≤ u.len + u.qLen ∧
  compOpW compOpW25 cm + compQW qW cm ≤ u.opW + u.gameQ * gQW ∧ compSamps cm ≤ u.samps

section PureTransfer
variable {ℓ : ℕ} {Pt : Type}

private theorem pure_un_step {n uN l uL w uW k1 k2 : ℕ}
    (hn : n = uN) (hl : l ≤ uL) (hw : w ≤ uW) (hk : k1 ≤ k2) :
    True ∧ 1 + n = uN + 1 ∧ l + k1 ≤ uL + k2 ∧ w ≤ uW :=
  ⟨trivial, (Nat.add_comm 1 n).trans (congrArg (· + 1) hn), Nat.add_le_add hl hk, hw⟩

private theorem pure_bin_step {n1 uN1 l1 uL1 w1 uW1 n2 uN2 l2 uL2 w2 uW2 k1 k2 : ℕ}
    (hn1 : n1 = uN1) (hl1 : l1 ≤ uL1) (hw1 : w1 ≤ uW1)
    (hn2 : n2 = uN2) (hl2 : l2 ≤ uL2) (hw2 : w2 ≤ uW2) (hk : k1 ≤ k2) :
    True ∧ 1 + n1 + n2 = uN1 + uN2 + 1 ∧ l1 + l2 + k1 ≤ uL1 + uL2 + k2 ∧ w1 + w2 ≤ uW1 + uW2 :=
  ⟨trivial, by omega, Nat.add_le_add (Nat.add_le_add hl1 hl2) hk, Nat.add_le_add hw1 hw2⟩

private theorem pure_tri_step {n1 uN1 l1 uL1 w1 uW1 n2 uN2 l2 uL2 w2 uW2 n3 uN3 l3 uL3 w3 uW3 k1 k2 : ℕ}
    (hn1 : n1 = uN1) (hl1 : l1 ≤ uL1) (hw1 : w1 ≤ uW1)
    (hn2 : n2 = uN2) (hl2 : l2 ≤ uL2) (hw2 : w2 ≤ uW2)
    (hn3 : n3 = uN3) (hl3 : l3 ≤ uL3) (hw3 : w3 ≤ uW3) (hk : k1 ≤ k2) :
    True ∧ 1 + n1 + n2 + n3 = uN1 + uN2 + uN3 + 1 ∧
      l1 + l2 + l3 + k1 ≤ uL1 + uL2 + uL3 + k2 ∧ w1 + w2 + w3 ≤ uW1 + uW2 + uW3 :=
  ⟨trivial, by omega, Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl1 hl2) hl3) hk,
   Nat.add_le_add (Nat.add_le_add hw1 hw2) hw3⟩

private theorem pure_ite_step {n1 uN1 l1 uL1 w1 uW1 n2 uN2 l2 uL2 w2 uW2 n3 uN3 l3 uL3 w3 uW3 : ℕ}
    (hn1 : n1 = uN1) (hl1 : l1 ≤ uL1) (hw1 : w1 ≤ uW1)
    (hn2 : n2 = uN2) (hl2 : l2 ≤ uL2) (hw2 : w2 ≤ uW2)
    (hn3 : n3 = uN3) (hl3 : l3 ≤ uL3) (hw3 : w3 ≤ uW3) :
    True ∧ 1 + n1 + n2 + n3 = uN1 + uN2 + uN3 + 1 ∧
      l1 + 4 + (l3 + 2 + l2) ≤ uL1 + uL2 + uL3 + 6 ∧ w1 + w2 + w3 ≤ uW1 + uW2 + uW3 :=
  ⟨trivial, by omega, by omega, Nat.add_le_add (Nat.add_le_add hw1 hw2) hw3⟩

private theorem pure_caseOpt_step {n1 uN1 l1 uL1 w1 uW1 n2 uN2 l2 uL2 w2 uW2 n3 uN3 l3 uL3 w3 uW3 : ℕ}
    (hn1 : n1 = uN1) (hl1 : l1 ≤ uL1) (hw1 : w1 ≤ uW1)
    (hn2 : n2 = uN2) (hl2 : l2 ≤ uL2) (hw2 : w2 ≤ uW2)
    (hn3 : n3 = uN3) (hl3 : l3 ≤ uL3) (hw3 : w3 ≤ uW3) :
    True ∧ 1 + n1 + n2 + n3 = uN1 + uN2 + uN3 + 1 ∧
      l1 + 4 + (l2 + 2 + (9 + l3 + 6)) ≤ uL1 + uL2 + uL3 + 21 ∧ w1 + w2 + w3 ≤ uW1 + uW2 + uW3 :=
  ⟨trivial, by omega, by omega, Nat.add_le_add (Nat.add_le_add hw1 hw2) hw3⟩

private theorem pure_caseSum_step {n1 uN1 l1 uL1 w1 uW1 n2 uN2 l2 uL2 w2 uW2 n3 uN3 l3 uL3 w3 uW3 : ℕ}
    (hn1 : n1 = uN1) (hl1 : l1 ≤ uL1) (hw1 : w1 ≤ uW1)
    (hn2 : n2 = uN2) (hl2 : l2 ≤ uL2) (hw2 : w2 ≤ uW2)
    (hn3 : n3 = uN3) (hl3 : l3 ≤ uL3) (hw3 : w3 ≤ uW3) :
    True ∧ 1 + n1 + n2 + n3 = uN1 + uN2 + uN3 + 1 ∧
      l1 + 7 + ((9 + l2 + 6) + 2 + (9 + l3 + 6)) ≤ uL1 + uL2 + uL3 + 39 ∧ w1 + w2 + w3 ≤ uW1 + uW2 + uW3 :=
  ⟨trivial, by omega, by omega, Nat.add_le_add (Nat.add_le_add hw1 hw2) hw3⟩

private theorem exprLen_exprUnInl [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) :
    ∀ {Γ t} (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e),
      let u := uEA(e)
      u.qf = true ∧ exprNodes (pureE e h) = u.nodes ∧
      exprLen (compFullEMFInst ℓ Pt w hWin) (pureE e h) ≤ u.len ∧
      exprOpW compOpW25 (pureE e h) ≤ u.opW := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, le_rfl, Nat.zero_le _⟩
  | op o a ih =>
      rcases o with (o | _) | _
      · obtain ⟨hq, hn, hl, hw⟩ := ih h.2
        have hOpL := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ o
          (exprLen (compFullEMFInst ℓ Pt w hWin) (pureE a h.2))
        simp only [uExprG, aIsC, aOpL, aOpW, Bool.false_eq_true, ↓reduceIte, hq, pureE,
          exprUnInl, exprNodes, exprLen, exprOpW]
        exact ⟨trivial, (Nat.add_comm 1 _).trans (congrArg (· + 1) hn),
          hOpL.trans (Nat.add_le_add_right hl _), (Nat.add_comm _ _).le.trans (Nat.add_le_add_right hw _)⟩
      · exact nomatch h.1
      · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      obtain ⟨hq, hn, hl, hw⟩ := ih h; dsimp only [pureE] at hn hl hw
      simp only [uExprG, uUn, hq, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_un_step hn hl hw (by decide)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      obtain ⟨hqa, hna, hla, hwa⟩ := iha h.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2
      dsimp only [pureE] at hna hla hwa hnb hlb hwb
      simp only [uExprG, uBin, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_bin_step hna hla hwa hnb hlb hwb (by decide)
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqp, hnp, hlp, hwp⟩ := ihp h.2
      dsimp only [pureE] at hnl hll hwl hnp hlp hwp
      simp only [uExprG, uBin, hql, hqp, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_bin_step hnl hll hwl hnp hlp hwp (by decide)
  | mapB _ _ _ ihl ihp =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqp, hnp, hlp, hwp⟩ := ihp h.2
      dsimp only [pureE] at hnl hll hwl hnp hlp hwp
      simp only [uExprG, uBin, hql, hqp, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_bin_step hnl hll hwl hnp hlp hwp le_rfl
  | ite _ _ _ ihc iha ihb =>
      obtain ⟨hqc, hnc, hlc, hwc⟩ := ihc h.1; obtain ⟨hqa, hna, hla, hwa⟩ := iha h.2.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2.2
      dsimp only [pureE] at hnc hlc hwc hna hla hwa hnb hlb hwb
      simp only [uExprG, uTri, hqc, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_ite_step hnc hlc hwc hna hla hwa hnb hlb hwb
  | caseOpt _ _ _ ihc iha ihb =>
      obtain ⟨hqc, hnc, hlc, hwc⟩ := ihc h.1; obtain ⟨hqa, hna, hla, hwa⟩ := iha h.2.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2.2
      dsimp only [pureE] at hnc hlc hwc hna hla hwa hnb hlb hwb
      simp only [uExprG, uTri, hqc, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_caseOpt_step hnc hlc hwc hna hla hwa hnb hlb hwb
  | caseSum _ _ _ ihc iha ihb =>
      obtain ⟨hqc, hnc, hlc, hwc⟩ := ihc h.1; obtain ⟨hqa, hna, hla, hwa⟩ := iha h.2.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2.2
      dsimp only [pureE] at hnc hlc hwc hna hla hwa hnb hlb hwb
      simp only [uExprG, uTri, hqc, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_caseSum_step hnc hlc hwc hna hla hwa hnb hlb hwb
  | tset _ _ _ ihc iha ihb =>
      obtain ⟨hqc, hnc, hlc, hwc⟩ := ihc h.1; obtain ⟨hqa, hna, hla, hwa⟩ := iha h.2.1; obtain ⟨hqb, hnb, hlb, hwb⟩ := ihb h.2.2
      dsimp only [pureE] at hnc hlc hwc hna hla hwa hnb hlb hwb
      simp only [uExprG, uTri, hqc, hqa, hqb, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_tri_step hnc hlc hwc hna hla hwa hnb hlb hwb (by decide)
  | foldrB _ _ _ _ ihl ihz ihf =>
      obtain ⟨hql, hnl, hll, hwl⟩ := ihl h.1; obtain ⟨hqz, hnz, hlz, hwz⟩ := ihz h.2.1; obtain ⟨hqf, hnf, hlf, hwf⟩ := ihf h.2.2
      dsimp only [pureE] at hnl hll hwl hnz hlz hwz hnf hlf hwf
      simp only [uExprG, uTri, hql, hqz, hqf, Bool.and_self, ↓reduceIte, pureE, exprUnInl, exprNodes, exprLen, exprOpW]
      exact pure_tri_step hnl hll hwl hnz hlz hwz hnf hlf hwf (by decide)

private theorem isSome_modelRawTbl_eq_aIsC {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) :
    (modelRawTbl ℓ Pt W MP o).isSome = aIsC o := by
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
  · rfl
  · cases cc <;> rfl
  · rfl
  · rfl
  · cases os <;> rfl
  · cases osp <;> rfl
  · cases op <;> rfl

private theorem qFree_modelRawTbl_eq {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ t} (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt W MP) e = (uEA(e)).qf := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have his := isSome_modelRawTbl_eq_aIsC (W := W) MP o
      dsimp only [qFree, uExprG]; rw [his, ih]; cases aIsC o <;> [cases (uEA(a)).qf; skip] <;> rfl
  | _ => simp [qFree, uExprG, uUn_qf, uBin_qf, uTri_qf, *]

private theorem modelRawTbl_post_bounds {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (h : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    let p := ((modelRawTbl ℓ Pt W MP o).get h).post; let u := uEA(p)
    u.qf = true ∧ u.nodes ≤ 13 ∧ u.len ≤ 381 ∧ u.opW ≤ 1158 ∧ exprLitW p = 0 := by
  rcases o with (_ | cc) | ((⟨⟩ | ⟨⟩) | os | osp | op)
  · exact Bool.noConfusion h
  · cases cc <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩
  · dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩
  · cases os <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · cases osp <;> (dsimp only [modelRawTbl, e2eRawTbl, Option.get, uExprG, exprLitW]; exact ⟨rfl, by omega, by omega, by omega, rfl⟩)
  · cases op <;> (
      simp only [modelRawTbl, e2eRawTbl, pqxdhRawEntry, Option.get, pqxdhRawPost, e2ePbTake,
        uExprG, uUn, uBin, uTri, aIsC, aOpL, aOpW, compOpLen, compOpW25, isPqMFTbl0Op, exprLitW,
        Bool.false_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨trivial, by omega, by omega, by omega, trivial⟩)

private theorem pureC_inlR_renameM {ιW : Type} {W : OracleSpec ιW} {MP : ModelPrimArgs ℓ Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    (h1 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)))
    (h2 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) c)) :
    pureC (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)) h1 =
      (pureC (Comp.inlR _ (e2eRest ℓ Pt W) c) h2).renameM ξ :=
  HaltedKindSimBase.pureifyComp_congr_renameM ξ (HaltedKindSimBase.inlR_renameM _ (e2eRest ℓ Pt W) ξ c) h1 h2

private theorem est_of_rename {ιW : Type} {W : OracleSpec ιW} {MP : ModelPrimArgs ℓ Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) (e2eIface ℓ Pt W MP I))
    (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    (h1 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)))
    (h2 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) c))
    {u : URes} (h : ESt E EC qW (pureC (Comp.inlR _ (e2eRest ℓ Pt W) c) h2) u) :
    ESt E EC qW (pureC (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)) h1) u := by
  simpa only [ESt, pureC_inlR_renameM ξ c h1 h2, compNodes_renameM, compLen_renameM,
    compOpW_renameM, compQW_renameM, compSamps_renameM] using h

private theorem cst_of_rename {ιW : Type} {W : OracleSpec ιW} {MP : ModelPrimArgs ℓ Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) (e2eIface ℓ Pt W MP I))
    (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ) (gQW : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    (h1 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)))
    (h2 : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W) c))
    {u : CRes} (h : CSt E EC qW gQW (pureC (Comp.inlR _ (e2eRest ℓ Pt W) c) h2) u) :
    CSt E EC qW gQW (pureC (Comp.inlR _ (e2eRest ℓ Pt W) (c.renameM ξ)) h1) u := by
  simpa only [CSt, pureC_inlR_renameM ξ c h1 h2, compNodes_renameM, compLen_renameM,
    compOpW_renameM, compQW_renameM, compSamps_renameM] using h
end PureTransfer

section LiftStepsPure
variable {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {E : ExtCode (atomicPureOps ℓ Pt)} {EC : ExtCodeC (atomicPureOps ℓ Pt) I} {qW : I.Tag → ℕ}

private theorem est_un_step {Γ a t} {cA : Comp (atomicPureOps ℓ Pt) I Γ a}
    {e1 : Expr (atomicPureOps ℓ Pt) (a :: Γ) t} {uA : URes} (lQ : ℕ) (hqf : uA.qf = false)
    (hA : ESt E EC qW cA uA) (hn : exprNodes e1 = 2) (hl : exprLen E e1 ≤ 6 + lQ)
    (hw : exprOpW compOpW25 e1 = 0) : ESt E EC qW (.bind cA (.ret e1)) (uUn lQ uA) := by
  obtain ⟨_, _, _, _⟩ := hA
  simp only [ESt, uUn, hqf, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, compNodes,
    compileComp.compLen, compOpW, compQW, compSamps, hn, hw]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem est_bin_step {Γ a b t} {cA : Comp (atomicPureOps ℓ Pt) I Γ a}
    {cB : Comp (atomicPureOps ℓ Pt) I (a :: Γ) b} {e2 : Expr (atomicPureOps ℓ Pt) (b :: a :: Γ) t}
    {uA uB : URes} (lQ : ℕ) (hqf : (uA.qf && uB.qf) = false) (hA : ESt E EC qW cA uA)
    (hB : ESt E EC qW cB uB) (hn : exprNodes e2 = 3) (hl : exprLen E e2 ≤ 6 + 6 + lQ)
    (hw : exprOpW compOpW25 e2 = 0) :
    ESt E EC qW (.bind cA (.bind cB (.ret e2))) (uBin 6 lQ (lQ + 24) uA uB) := by
  obtain ⟨_, _, _, _⟩ := hA; obtain ⟨_, _, _, _⟩ := hB
  simp only [ESt, uBin, hqf, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, compNodes,
    compileComp.compLen, compOpW, compQW, compSamps, hn, hw]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem est_branch_step {Γ a b Γa Γb} {cC : Comp (atomicPureOps ℓ Pt) I Γ a}
    {body : Comp (atomicPureOps ℓ Pt) I (a :: Γ) b}
    {cA : Comp (atomicPureOps ℓ Pt) I Γa b} {cB : Comp (atomicPureOps ℓ Pt) I Γb b}
    {uC uA uB : URes} (lQ lE kL : ℕ)
    (hqf : (uC.qf && uA.qf && uB.qf) = false) (hC : ESt E EC qW cC uC)
    (hA : ESt E EC qW cA uA) (hB : ESt E EC qW cB uB)
    (hN : compNodes body = 1 + 1 + compNodes cA + compNodes cB)
    (hL : compileComp.compLen E EC body ≤ 6 + compileComp.compLen E EC cA + compileComp.compLen E EC cB + kL)
    (hkL : kL + 12 ≤ lE)
    (hW : compOpW compOpW25 body = 0 + compOpW compOpW25 cA + compOpW compOpW25 cB)
    (hQ : compQW qW body = compQW qW cA + compQW qW cB)
    (hS : compSamps body = compSamps cA + compSamps cB) :
    ESt E EC qW (.bind cC body) (uTri 3 lQ lE uC uA uB) := by
  obtain ⟨_, _, _, _⟩ := hC; obtain ⟨_, _, _, _⟩ := hA; obtain ⟨_, _, _, _⟩ := hB
  simp only [ESt, uTri, hqf, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, compNodes,
    compileComp.compLen, compOpW, compQW, compSamps, hN, hW, hQ, hS]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem est_loop2_step {Γ a b Γp tP} {cL : Comp (atomicPureOps ℓ Pt) I Γ a}
    {body : Comp (atomicPureOps ℓ Pt) I (a :: Γ) b} {cP : Comp (atomicPureOps ℓ Pt) I Γp tP}
    {uL uP : URes} (kL : ℕ) (hqf : (uL.qf && uP.qf) = false)
    (hL : ESt E EC qW cL uL) (hP : ESt E EC qW cP uP)
    (hN : compNodes body = 1 + 1 + compNodes cP)
    (hLen : compileComp.compLen E EC body ≤ 6 + compileComp.compLen E EC cP + kL) (hkL : kL + 12 ≤ 64)
    (hW : compOpW compOpW25 body = 0 + compOpW compOpW25 cP)
    (hQ : compQW qW body = compQW qW cP)
    (hS : compSamps body = compSamps cP) :
    ESt E EC qW (.bind cL body) (uBin 3 52 64 uL uP) := by
  obtain ⟨_, _, _, _⟩ := hL; obtain ⟨_, _, _, _⟩ := hP
  simp only [ESt, uBin, hqf, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, compNodes,
    compileComp.compLen, compOpW, compQW, compSamps, hN, hW, hQ, hS]; exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_branch_qf {gQW lQ lE kL : ℕ} {Γ t Γc Γd tB}
    {cm : Comp (atomicPureOps ℓ Pt) I Γ t} {eB : Expr (atomicPureOps ℓ Pt) Γ tB}
    {cC : Comp (atomicPureOps ℓ Pt) I Γc t} {cD : Comp (atomicPureOps ℓ Pt) I Γd t}
    {uB : URes} {uC uD : CRes} (hqf : uB.qf = true)
    (hBn : exprNodes eB = uB.nodes) (hBl : exprLen E eB ≤ uB.len) (hBw : exprOpW compOpW25 eB ≤ uB.opW)
    (hC : CSt E EC qW gQW cC uC) (hD : CSt E EC qW gQW cD uD)
    (hN : compNodes cm = 1 + exprNodes eB + compNodes cC + compNodes cD)
    (hL : compileComp.compLen E EC cm ≤ exprLen E eB + compileComp.compLen E EC cC + compileComp.compLen E EC cD + kL)
    (hkL : kL ≤ lQ)
    (hW : compOpW compOpW25 cm = exprOpW compOpW25 eB + compOpW compOpW25 cC + compOpW compOpW25 cD)
    (hQ : compQW qW cm = compQW qW cC + compQW qW cD)
    (hS : compSamps cm = compSamps cC + compSamps cD) : CSt E EC qW gQW cm (cBranch lQ lE uB uC uD) := by
  obtain ⟨_, _, _, _⟩ := hC; obtain ⟨_, _, _, _⟩ := hD
  dsimp only [CSt, cBranch]; simp only [hqf, ↓reduceIte, hN, hW, hQ, hS, Nat.add_mul]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_branch_nqf {gQW lQ lE kL : ℕ} {Γ a t Γc Γd}
    {cB : Comp (atomicPureOps ℓ Pt) I Γ a} {body : Comp (atomicPureOps ℓ Pt) I (a :: Γ) t}
    {cC : Comp (atomicPureOps ℓ Pt) I Γc t} {cD : Comp (atomicPureOps ℓ Pt) I Γd t}
    {uB : URes} {uC uD : CRes} (hqf : uB.qf = false) (hB : ESt E EC qW cB uB)
    (hC : CSt E EC qW gQW cC uC) (hD : CSt E EC qW gQW cD uD)
    (hN : compNodes body = 1 + 1 + compNodes cC + compNodes cD)
    (hL : compileComp.compLen E EC body ≤ 6 + compileComp.compLen E EC cC + compileComp.compLen E EC cD + kL)
    (hkL : kL + 12 ≤ lE)
    (hW : compOpW compOpW25 body = 0 + compOpW compOpW25 cC + compOpW compOpW25 cD)
    (hQ : compQW qW body = compQW qW cC + compQW qW cD)
    (hS : compSamps body = compSamps cC + compSamps cD) : CSt E EC qW gQW (.bind cB body) (cBranch lQ lE uB uC uD) := by
  obtain ⟨_, _, _, _⟩ := hB; obtain ⟨_, _, _, _⟩ := hC; obtain ⟨_, _, _, _⟩ := hD
  dsimp only [CSt, cBranch, compNodes, compileComp.compLen, compOpW, compQW, compSamps]
  simp only [hqf, Bool.false_eq_true, ↓reduceIte, hN, hW, hQ, hS, Nat.add_mul]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_loop1_qf {gQW lQ lE kL : ℕ} {Γ t tE Γb tB}
    {cm : Comp (atomicPureOps ℓ Pt) I Γ t} {eE : Expr (atomicPureOps ℓ Pt) Γ tE}
    {cB : Comp (atomicPureOps ℓ Pt) I Γb tB} {uE : URes} {uB : CRes} (hqf : uE.qf = true)
    (hEn : exprNodes eE = uE.nodes) (hEl : exprLen E eE ≤ uE.len) (hEw : exprOpW compOpW25 eE ≤ uE.opW)
    (hB : CSt E EC qW gQW cB uB)
    (hN : compNodes cm = 1 + exprNodes eE + compNodes cB)
    (hL : compileComp.compLen E EC cm ≤ exprLen E eE + compileComp.compLen E EC cB + kL)
    (hkL : kL ≤ lQ)
    (hW : compOpW compOpW25 cm = exprOpW compOpW25 eE + compOpW compOpW25 cB)
    (hQ : compQW qW cm = compQW qW cB)
    (hS : compSamps cm = compSamps cB) : CSt E EC qW gQW cm (cLoop1 lQ lE uE uB) := by
  obtain ⟨_, _, _, _⟩ := hB
  dsimp only [CSt, cLoop1]; simp only [hqf, ↓reduceIte, hN, hW, hQ, hS]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_loop1_nqf {gQW lQ lE kL : ℕ} {Γ a t Γb tB}
    {cE : Comp (atomicPureOps ℓ Pt) I Γ a} {body : Comp (atomicPureOps ℓ Pt) I (a :: Γ) t}
    {cB : Comp (atomicPureOps ℓ Pt) I Γb tB} {uE : URes} {uB : CRes}
    (hqf : uE.qf = false) (hE : ESt E EC qW cE uE) (hB : CSt E EC qW gQW cB uB)
    (hN : compNodes body = 1 + 1 + compNodes cB)
    (hL : compileComp.compLen E EC body ≤ 6 + compileComp.compLen E EC cB + kL)
    (hkL : kL + 12 ≤ lE)
    (hW : compOpW compOpW25 body = 0 + compOpW compOpW25 cB)
    (hQ : compQW qW body = compQW qW cB)
    (hS : compSamps body = compSamps cB) : CSt E EC qW gQW (.bind cE body) (cLoop1 lQ lE uE uB) := by
  obtain ⟨_, _, _, _⟩ := hE; obtain ⟨_, _, _, _⟩ := hB
  dsimp only [CSt, cLoop1, compNodes, compileComp.compLen, compOpW, compQW, compSamps]
  simp only [hqf, Bool.false_eq_true, ↓reduceIte, hN, hW, hQ, hS]
  exact ⟨by omega, by omega, by omega, by omega⟩
end LiftStepsPure

section LiftCore
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
  {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
  {sc : SampCode (e2eIface ℓ Pt W MP I)} {qc : QueryCode (e2eIface ℓ Pt W MP I)}
  {qW : (e2eIface ℓ Pt W MP I).Tag → ℕ}

private abbrev LCOps {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
private abbrev LCHQL {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (e2eIface ℓ Pt W MP I)) : Prop :=
  ∀ o ho, Inst1.isNonHmacE2EOp o = true → qc.lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o
private abbrev LCHQW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qW : (e2eIface ℓ Pt W MP I).Tag → ℕ) : Prop :=
  ∀ o ho, qW (.inl (.inl ⟨o, ho⟩)) ≤ aOpQW o

local notation "AO" => LCOps MP
local notation "lE" => liftE I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)
local notation "lC" => liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)
local notation "inR" => Comp.inlR _ (e2eRest ℓ Pt W)
local notation "NH" => (fun o => Inst1.isNonHmacE2EOp o = true)
local notation "HQL" => LCHQL qc
local notation "HQW" => LCHQW qW
local notation "ECi" => concreteExtCodeC sc qc

private theorem est_qfree (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    {Γ t} (e : Expr AO Γ t) (hP : CompOps IsPureE2EOp (inR (.ret e))) :
    ESt (compFullEMFInst ℓ Pt w hWin) ECi qW (pureC (inR (.ret e)) hP) (uEA(e)) := by
  obtain ⟨hq, hn, hl, hw⟩ := exprLen_exprUnInl w hWin hℓ e hP; dsimp only [pureE] at hn hl hw
  exact ⟨by simp only [pureC, Comp.inlR, compUnInl, compNodes, URes.compN, hq, ↓reduceIte]; omega,
    by simp only [pureC, Comp.inlR, compUnInl, compileComp.compLen]; exact hl.trans (Nat.le_add_right _ _),
    by simp only [pureC, Comp.inlR, compUnInl, compOpW, compQW, Nat.add_zero]; exact hw, rfl⟩

private theorem est_op_step (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hQL : HQL) (hQW : HQW) {Γ} {o : (AO).Op} {a : Expr AO Γ _}
    (hNH : Inst1.isNonHmacE2EOp o = true ∧ ExprOps NH a)
    (hPure : CompOps IsPureE2EOp (inR (lE (.op o a))))
    (iha : ∀ hP, ESt (compFullEMFInst ℓ Pt w hWin) ECi qW (pureC (inR (lE a)) hP) (uEA(a))) :
    ESt (compFullEMFInst ℓ Pt w hWin) ECi qW (pureC (inR (lE (.op o a))) hPure) (uEA(.op o a)) := by
  by_cases htbl : (modelRawTbl ℓ Pt W MP o).isSome = true
  · have hisC : aIsC o = true := (isSome_modelRawTbl_eq_aIsC (W := W) MP o).symm.trans htbl
    simp only [liftE, htbl, ↓reduceDIte, Comp.inlR] at hPure ⊢
    obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hPure.1
    obtain ⟨_, hnp, hlp, hwp, _⟩ := modelRawTbl_post_bounds (W := W) MP o htbl
    obtain ⟨_, hnP, hlP, hwP⟩ := exprLen_exprUnInl w hWin hℓ _ hPure.2.2; dsimp only [pureE] at hnP hlP hwP
    have hrm := uExprG_renameM (O := AO) aIsC aOpL aOpW aOpQL aOpQW (ReductionDsl.top2Ren (Γ := Γ)) ((modelRawTbl ℓ Pt W MP o).get htbl).post
    have := (le_of_eq (hnP.trans (congrArg URes.nodes hrm))).trans hnp
    have := (hlP.trans (le_of_eq (congrArg URes.len hrm))).trans hlp
    have := (hwP.trans (le_of_eq (congrArg URes.opW hrm))).trans hwp
    have := hQL o htbl hNH.1; have := hQW o htbl
    have hqL_eq : (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).queryLen (.inl (.inl ⟨o, htbl⟩)) 6 =
      6 + qc.lQ (.inl (.inl ⟨o, htbl⟩)) + 6 := rfl
    simp only [ESt, uExprG, hisC, ↓reduceIte, ures_compN_mk_false, pureC, compUnInl, exprUnInl,
      compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW] at *
    rw [hqL_eq]; exact ⟨by omega, by omega, by omega, by omega⟩
  · have hisC : aIsC o = false := Bool.eq_false_iff.mpr fun h => htbl ((isSome_modelRawTbl_eq_aIsC (W := W) MP o).trans h)
    simp only [liftE, htbl, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
    split_ifs at hPure ⊢ with hqf
    · exact est_qfree hWin hℓ _ hPure
    · rcases o with (o | _) | _
      · have hqaF : (uEA(a)).qf = false := by cases h : (uEA(a)).qf; rfl; exfalso; exact hqf (by simp [uExprG, hisC, h])
        obtain ⟨hnA, hlA, hwA, hsA⟩ := iha hPure.1
        have := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ o 6
        simp only [ESt, uExprG, hisC, hqaF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false,
          aOpL, aOpW, pureC, Comp.inlR, compUnInl, exprUnInl, compNodes, compileComp.compLen,
          compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW] at *
        exact ⟨by omega, by omega, by omega, by omega⟩
      · exact Bool.noConfusion hisC
      · exact Bool.noConfusion hisC

private theorem liftE_pure_uExprG_le (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hQL : HQL) (hQW : HQW) :
    ∀ {Γ t} (e : Expr AO Γ t), ExprOps NH e → ∀ (hPure : CompOps IsPureE2EOp (inR (lE e))),
      ESt (compFullEMFInst ℓ Pt w hWin) ECi qW (pureC (inR (lE e)) hPure) (uEA(e)) := by
  intro Γ t e hNH hPure
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact est_qfree hWin hℓ _ hPure
  | op _ _ iha => exact est_op_step hWin hℓ hQL hQW hNH hPure (fun hP => iha hNH.2 hP)
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uUn_qf] at hqf
        exact est_un_step _ (Bool.eq_false_iff.mpr hqf) (iha hNH hPure.1) rfl (by dsimp only [exprUnInl, exprLen]; decide) rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf; dsimp only [Comp.wk1] at hPure ⊢
        have hPb := compOps_inlR_of_renameM _ _ hPure.2.1
        exact est_bin_step _ (Bool.eq_false_iff.mpr hqf) (iha hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.1 hPb (ihb hNH.2 hPb)) rfl (by dsimp only [exprUnInl, exprLen]; decide) rfl
  | letE _ _ iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf; have hF := Bool.eq_false_iff.mpr hqf
        obtain ⟨_, _, _, _⟩ := iha hNH.1 hPure.1; obtain ⟨_, _, _, _⟩ := ihb hNH.2 hPure.2
        simp only [ESt, uBin, hF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, pureC,
          Comp.inlR, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps] at *
        exact ⟨by omega, by omega, by omega, by omega⟩
  | ite _ _ _ ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf; dsimp only [Comp.wk1] at hPure ⊢
        have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPb := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact est_branch_step _ _ 6 (Bool.eq_false_iff.mpr hqf) (ihc hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2.1 hPa (iha hNH.2.1 hPa))
          (est_of_rename _ _ qW _ _ hPure.2.2.2 hPb (ihb hNH.2.2 hPb))
          rfl (ec_iteLen_le ..) (by decide) rfl rfl rfl
  | caseOpt _ _ _ ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf; dsimp only [Comp.wk1] at hPure ⊢
        have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPb := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact est_branch_step _ _ 21 (Bool.eq_false_iff.mpr hqf) (ihc hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2.1 hPa (iha hNH.2.1 hPa))
          (est_of_rename _ _ qW _ _ hPure.2.2.2 hPb (ihb hNH.2.2 hPb))
          rfl (ec_caseOptLen_le ..) (by decide) rfl rfl rfl
  | caseSum _ _ _ ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf
        have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPb := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact est_branch_step _ _ 39 (Bool.eq_false_iff.mpr hqf) (ihc hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2.1 hPa (iha hNH.2.1 hPa))
          (est_of_rename _ _ qW _ _ hPure.2.2.2 hPb (ihb hNH.2.2 hPb))
          rfl (ec_caseSumLen_le ..) (by decide) rfl rfl rfl
  | findB _ _ _ ihl ihp =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf
        have hPp := compOps_inlR_of_renameM _ _ hPure.2.2
        exact est_loop2_step 47 (Bool.eq_false_iff.mpr hqf) (ihl hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2 hPp (ihp hNH.2 hPp))
          rfl (ec_findMLen ..).le (by decide) rfl rfl rfl
  | anyB _ _ _ ihl ihp =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf
        have hPp := compOps_inlR_of_renameM _ _ hPure.2.2
        exact est_loop2_step 47 (Bool.eq_false_iff.mpr hqf) (ihl hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2 hPp (ihp hNH.2 hPp))
          rfl (ec_anyMLen ..).le (by decide) rfl rfl rfl
  | mapB _ _ _ ihl ihp =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf
        have hPp := compOps_inlR_of_renameM _ _ hPure.2.2
        exact est_loop2_step 52 (Bool.eq_false_iff.mpr hqf) (ihl hNH.1 hPure.1)
          (est_of_rename _ _ qW _ _ hPure.2.2 hPp (ihp hNH.2 hPp))
          rfl (ec_mapMLen ..).le (by decide) rfl rfl rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf; have hF := Bool.eq_false_iff.mpr hqf; dsimp only [Comp.wk2] at hPure ⊢
        have hPz := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPf := compOps_inlR_of_renameM _ _ hPure.2.2.2.2.2
        obtain ⟨_, _, _, _⟩ := ihl hNH.1 hPure.1
        obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.2.1 hPz (ihz hNH.2.1 hPz)
        obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.2.2.2.2 hPf (ihf hNH.2.2 hPf)
        simp only [ESt, uTri, hF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, pureC, Comp.inlR,
          compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes,
          exprLen, exprOpW, ec_foldMLen] at *
        exact ⟨by omega, by omega, by omega, by omega⟩
  | tset _ _ _ ihm ihi iha =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; split_ifs at hPure ⊢ with hqf
      · exact est_qfree hWin hℓ _ hPure
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf; have hF := Bool.eq_false_iff.mpr hqf; dsimp only [Comp.wk1, Comp.wk2] at hPure ⊢
        have hPi := compOps_inlR_of_renameM _ _ hPure.2.1; have hPa := compOps_inlR_of_renameM _ _ hPure.2.2.1
        obtain ⟨_, _, _, _⟩ := ihm hNH.1 hPure.1
        obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.1 hPi (ihi hNH.2.1 hPi)
        obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.2.1 hPa (iha hNH.2.2 hPa)
        simp only [ESt, uTri, hF, Bool.false_eq_true, ↓reduceIte, ures_compN_mk_false, pureC, Comp.inlR,
          compUnInl, exprUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes,
          exprLen, exprOpW] at *
        exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_sample_step {gQ gQW : ℕ} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hSmpL : ∀ s, sc.lS s ≤ 47) (hQL : HQL) (hQW : HQW)
    {Γ} (s : I.smp.Samp) (e : Expr AO Γ (I.smp.sDom s))
    (hNH : ExprOps NH e) (hPure : CompOps IsPureE2EOp (inR (lC (.sample s e)))) :
    CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW (pureC (inR (lC (.sample s e))) hPure) (uCA(gQ, Comp.sample s e)) := by
  simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
  have hsL := hSmpL s
  have hsl : ∀ l, (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).sampleLen s l = l + sc.lS s + 6 := fun _ => rfl
  by_cases hqf : (uEA(e)).qf = true
  · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
    obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl w hWin hℓ e hPure
    simp only [CSt, uCompG, hqf, ↓reduceIte, pureC, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, hsl]
    exact ⟨(Nat.add_comm 1 _).le.trans (Nat.add_le_add_right hne.le 1),
      (Nat.add_le_add_right (Nat.add_le_add_right hle _) _).trans (by omega),
      hwe.trans (by omega), le_rfl⟩
  · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW e hNH hPure.1
    simp only [CSt, uCompG, hqf, Bool.false_eq_true, ↓reduceIte, pureC, compUnInl, exprUnInl,
      compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, hsl] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_query_step {gQ gQW : ℕ} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hQL : HQL) (hQW : HQW) (hGQL : ∀ g : I.Tag, qc.lQ (.inl (.inr (.inr g))) + 6 ≤ gQ)
    (hGQW : ∀ g : I.Tag, qW (.inl (.inr (.inr g))) ≤ gQW)
    {Γ} (g : I.Tag) (e : Expr AO Γ (I.dom g))
    (hNH : ExprOps NH e) (hPure : CompOps IsPureE2EOp (inR (lC (.query g e)))) :
    CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW (pureC (inR (lC (.query g e))) hPure) (uCA(gQ, Comp.query g e)) := by
  simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
  have hgl := hGQL g; have hgw := hGQW g
  have hql : ∀ l, (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc).queryLen (.inl (.inr (.inr g))) l =
    l + qc.lQ (.inl (.inr (.inr g))) + 6 := fun _ => rfl
  by_cases hqf : (uEA(e)).qf = true
  · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
    obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl w hWin hℓ e hPure
    simp only [CSt, uCompG, hqf, ↓reduceIte, pureC, compUnInl, compNodes, compileComp.compLen, compOpW, compQW, compSamps, hql]
    exact ⟨(Nat.add_comm 1 _).le.trans (Nat.add_le_add_right hne.le 1),
      (Nat.add_le_add_right (Nat.add_le_add_right hle _) _).trans (by omega),
      (Nat.add_le_add hwe hgw).trans (by omega), le_rfl⟩
  · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW e hNH hPure.1
    simp only [CSt, uCompG, hqf, Bool.false_eq_true, ↓reduceIte, pureC, compUnInl, exprUnInl,
      compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, hql] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_consumeFirst_step {gQ gQW : ℕ} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hQL : HQL) (hQW : HQW) {Γ a} (K : ℕ) (l : Expr AO Γ (.list a)) (p : Comp AO I (a :: Γ) .bool)
    (mk : Expr AO (a :: Γ) a) (hNH : CompOps NH (.consumeFirstM K l p mk))
    (hPure : CompOps IsPureE2EOp (inR (lC (.consumeFirstM K l p mk))))
    (ih : ∀ hP, CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW (pureC (inR (lC p)) hP) (uCA(gQ, p))) :
    CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW
      (pureC (inR (lC (.consumeFirstM K l p mk))) hPure) (uCA(gQ, Comp.consumeFirstM K l p mk)) := by
  simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
  by_cases hqf : ((uEA(l)).qf && (uEA(mk)).qf) = true
  · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := exprLen_exprUnInl w hWin hℓ l hPure.1
    obtain ⟨_, _, _, _⟩ := ih hPure.2.1; obtain ⟨_, _, _, _⟩ := exprLen_exprUnInl w hWin hℓ mk hPure.2.2
    simp only [CSt, uCompG, hqf, ↓reduceIte, pureE, pureC, compUnInl, compNodes,
      compileComp.compLen, compOpW, compQW, compSamps, ec_consumeFirstMLen] at *
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW l hNH.1 hPure.1
    have hPmk := compOps_inlR_of_renameM _ _ hPure.2.1.2.1
    have hPp := compOps_inlR_of_renameM _ _ hPure.2.2.1.2.1.2
    obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.1.2.1 hPmk
      (liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW mk hNH.2.2 hPmk)
    obtain ⟨_, _, _, _⟩ := cst_of_rename _ _ qW gQW _ _ hPure.2.2.1.2.1.2 hPp (ih hPp)
    have hMap : (compFullEMFInst ℓ Pt w hWin).mapBLen K (6 + 9) (6 + 9) ≤ (6 + 9) + (6 + 9) + 52 := by
      show (6 + 9) + (6 + 9) + 52 ≤ _; omega
    simp only [CSt, uCompG, hqf, Bool.false_eq_true, ↓reduceIte, pureC, compUnInl, exprUnInl,
      compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW,
      ec_mapMLen, ec_consumeFirstMLen] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem cst_foldM_step {gQ gQW : ℕ} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hQL : HQL) (hQW : HQW) {Γ a b} (K : ℕ) (l : Expr AO Γ (.list a)) (z : Expr AO Γ b)
    (f : Comp AO I (a :: b :: Γ) b) (hNH : CompOps NH (.foldM K l z f))
    (hPure : CompOps IsPureE2EOp (inR (lC (.foldM K l z f))))
    (ih : ∀ hP, CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW (pureC (inR (lC f)) hP) (uCA(gQ, f))) :
    CSt (compFullEMFInst ℓ Pt w hWin) ECi qW gQW
      (pureC (inR (lC (.foldM K l z f))) hPure) (uCA(gQ, Comp.foldM K l z f)) := by
  simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢
  by_cases hqf : ((uEA(l)).qf && (uEA(z)).qf) = true
  · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := exprLen_exprUnInl w hWin hℓ l hPure.1
    obtain ⟨_, _, _, _⟩ := exprLen_exprUnInl w hWin hℓ z hPure.2.1; obtain ⟨_, _, _, _⟩ := ih hPure.2.2
    simp only [CSt, uCompG, hqf, ↓reduceIte, pureE, pureC, compUnInl, compNodes,
      compileComp.compLen, compOpW, compQW, compSamps, ec_foldMLen] at *
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hqf, ↓reduceIte, Bool.false_eq_true, Comp.inlR, Comp.wk1] at hPure ⊢
    obtain ⟨_, _, _, _⟩ := liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW l hNH.1 hPure.1
    have hPz := compOps_inlR_of_renameM _ _ hPure.2.1; have hPf := compOps_inlR_of_renameM _ _ hPure.2.2.2.2
    obtain ⟨_, _, _, _⟩ := est_of_rename _ _ qW _ _ hPure.2.1 hPz
      (liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW z hNH.2.1 hPz)
    obtain ⟨_, _, _, _⟩ := cst_of_rename _ _ qW gQW _ _ hPure.2.2.2.2 hPf (ih hPf)
    simp only [CSt, uCompG, hqf, Bool.false_eq_true, ↓reduceIte, pureC, compUnInl, exprUnInl,
      compNodes, compileComp.compLen, compOpW, compQW, compSamps, exprNodes, exprLen, exprOpW, ec_foldMLen] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

local macro "cst_loop1_tac" rwLen:term:max W:ident MP:ident sc:ident qc:ident qW:ident gQW:ident
    hWin:ident hℓ:ident hQL:ident hQW:ident e:ident hNH:ident hPure:ident ih:ident : tactic => `(tactic| (
  simp only [liftC, qFree_modelRawTbl_eq (W := $W) $MP] at $hPure ⊢; dsimp only [uCompG]
  by_cases hqf : (uEA($e)).qf = true
  · simp only [hqf, ↓reduceIte, Comp.inlR] at $hPure ⊢
    obtain ⟨_, hne, hle, hwe⟩ := exprLen_exprUnInl _ $hWin $hℓ $e ($hPure).1
    exact cst_loop1_qf hqf hne hle hwe ($ih ($hPure).2) rfl ($rwLen:term ..).le (by decide) rfl rfl rfl
  · have hF := Bool.eq_false_iff.mpr hqf
    simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.inlR] at $hPure ⊢
    have hPb := compOps_inlR_of_renameM _ _ ($hPure).2.2
    exact cst_loop1_nqf hF (liftE_pure_uExprG_le (sc := $sc) (qc := $qc) (qW := $qW) $hWin $hℓ $hQL $hQW $e ($hNH).1 ($hPure).1)
      (cst_of_rename _ _ $qW $gQW _ _ ($hPure).2.2 hPb ($ih hPb)) rfl ($rwLen:term ..).le (by decide) rfl rfl rfl))

private theorem liftC_pure_uCompG_le {gQ gQW : ℕ} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hSmpL : ∀ s, sc.lS s ≤ 47) (hQL : HQL) (hQW : HQW)
    (hGQL : ∀ g : I.Tag, qc.lQ (.inl (.inr (.inr g))) + 6 ≤ gQ)
    (hGQW : ∀ g : I.Tag, qW (.inl (.inr (.inr g))) ≤ gQW) :
    ∀ {Γ t} (c : Comp AO I Γ t), CompOps NH c → ∀ (hPure : CompOps IsPureE2EOp (inR (lC c))),
      let cm := pureC (inR (lC c)) hPure
      CSt (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qc) qW gQW cm (uCA(gQ, c)) ∧
      compLitW cm ≤ 6 * c.size := by
  intro Γ t c hNH hPure
  suffices hAll : CSt (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qc) qW gQW
      (pureC (inR (lC c)) hPure) (uCA(gQ, c)) by
    refine ⟨hAll, ?_⟩
    rw [compLitW_compUnInl, compLitW_compUnInl, compLitW_inlR]
    exact compLitW_liftC_le_6_size I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)
      (fun o ho => (modelRawTbl_post_bounds (W := W) MP o ho).2.2.2.2) c
  have hE := fun {Γ' t'} (e : Expr _ Γ' t') hN hP =>
    liftE_pure_uExprG_le (sc := sc) (qc := qc) (qW := qW) hWin hℓ hQL hQW e hN hP
  induction c with
  | ret e =>
      obtain ⟨hn, hl, hw, hs⟩ := hE e hNH hPure
      exact ⟨hn, hl, by simp only [liftC, uCompG]; omega, by simp only [liftC, uCompG]; omega⟩
  | bind _ _ ihc ihk =>
      obtain ⟨c1, c2, c3, c4⟩ := ihc hNH.1 hPure.1; obtain ⟨k1, k2, k3, k4⟩ := ihk hNH.2 hPure.2
      dsimp only [pureC] at c1 c2 c3 c4 k1 k2 k3 k4
      simp only [CSt, liftC, Comp.inlR, pureC, compUnInl, uCompG, compNodes, compileComp.compLen,
        compOpW, compQW, compSamps]
      exact ⟨by omega, by omega, by rw [Nat.add_mul]; omega, by omega⟩
  | ite b _ _ ihc ihd =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; dsimp only [uCompG]
      by_cases hqf : (uEA(b)).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnb, hlb, hwb⟩ := exprLen_exprUnInl w hWin hℓ b hPure.1
        exact cst_branch_qf (kL := 6) hqf hnb hlb hwb (ihc hNH.2.1 hPure.2.1) (ihd hNH.2.2 hPure.2.2)
          rfl (ec_iteLen_le ..) (by decide) rfl rfl rfl
      · have hF := Bool.eq_false_iff.mpr hqf
        simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1] at hPure ⊢
        have hPc := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPd := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact cst_branch_nqf (kL := 6) hF (hE b hNH.1 hPure.1)
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.1 hPc (ihc hNH.2.1 hPc))
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.2 hPd (ihd hNH.2.2 hPd))
          rfl (ec_iteLen_le ..) (by decide) rfl rfl rfl
  | caseOpt b _ _ ihc ihd =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; dsimp only [uCompG]
      by_cases hqf : (uEA(b)).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnb, hlb, hwb⟩ := exprLen_exprUnInl w hWin hℓ b hPure.1
        exact cst_branch_qf (kL := 21) hqf hnb hlb hwb (ihc hNH.2.1 hPure.2.1) (ihd hNH.2.2 hPure.2.2)
          rfl (ec_caseOptLen_le ..) (by decide) rfl rfl rfl
      · have hF := Bool.eq_false_iff.mpr hqf
        simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1] at hPure ⊢
        have hPc := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPd := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact cst_branch_nqf (kL := 21) hF (hE b hNH.1 hPure.1)
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.1 hPc (ihc hNH.2.1 hPc))
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.2 hPd (ihd hNH.2.2 hPd))
          rfl (ec_caseOptLen_le ..) (by decide) rfl rfl rfl
  | caseSum b _ _ ihc ihd =>
      simp only [liftC, qFree_modelRawTbl_eq (W := W) MP] at hPure ⊢; dsimp only [uCompG]
      by_cases hqf : (uEA(b)).qf = true
      · simp only [hqf, ↓reduceIte, Comp.inlR] at hPure ⊢
        obtain ⟨_, hnb, hlb, hwb⟩ := exprLen_exprUnInl w hWin hℓ b hPure.1
        exact cst_branch_qf (kL := 39) hqf hnb hlb hwb (ihc hNH.2.1 hPure.2.1) (ihd hNH.2.2 hPure.2.2)
          rfl (ec_caseSumLen_le ..) (by decide) rfl rfl rfl
      · have hF := Bool.eq_false_iff.mpr hqf
        simp only [hF, Bool.false_eq_true, ↓reduceIte, Comp.inlR] at hPure ⊢
        have hPc := compOps_inlR_of_renameM _ _ hPure.2.2.1; have hPd := compOps_inlR_of_renameM _ _ hPure.2.2.2
        exact cst_branch_nqf (kL := 39) hF (hE b hNH.1 hPure.1)
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.1 hPc (ihc hNH.2.1 hPc))
          (cst_of_rename _ _ qW gQW _ _ hPure.2.2.2 hPd (ihd hNH.2.2 hPd))
          rfl (ec_caseSumLen_le ..) (by decide) rfl rfl rfl
  | sample s e => exact cst_sample_step hWin hℓ hSmpL hQL hQW s e hNH hPure
  | query g e => exact cst_query_step hWin hℓ hQL hQW hGQL hGQW g e hNH hPure
  | iter K e b ih =>
      have ih' := fun hP => ih hNH.2 hP
      cst_loop1_tac ec_iterLen W MP sc qc qW gQW hWin hℓ hQL hQW e hNH hPure ih'
  | findM K e b ih =>
      have ih' := fun hP => ih hNH.2 hP
      cst_loop1_tac ec_findMLen W MP sc qc qW gQW hWin hℓ hQL hQW e hNH hPure ih'
  | anyM K e b ih =>
      have ih' := fun hP => ih hNH.2 hP
      cst_loop1_tac ec_anyMLen W MP sc qc qW gQW hWin hℓ hQL hQW e hNH hPure ih'
  | mapM K e b ih =>
      have ih' := fun hP => ih hNH.2 hP
      cst_loop1_tac ec_mapMLen W MP sc qc qW gQW hWin hℓ hQL hQW e hNH hPure ih'
  | consumeFirstM K l p mk ih => exact cst_consumeFirst_step hWin hℓ hQL hQW K l p mk hNH hPure (fun hP => ih hNH.2.1 hP)
  | foldM K l z f ih => exact cst_foldM_step hWin hℓ hQL hQW K l z f hNH hPure (fun hP => ih hNH.2.2 hP)
end LiftCore

private theorem guardPurePhase_tight_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    {I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (sc : SampCode I) (qc : QueryCode I) (qW : I.Tag → ℕ) {σ t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] t)
    (eF : Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] t)
    (hFN : exprNodes eF ≤ 12) (hFL : exprLen (compFullEMFInst ℓ Pt w hWin) eF ≤ 94)
    (hFW : exprOpW compOpW25 eF = 0) (hFLit : exprLitW eF = 0) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc
    let cm' : Comp (atomicPureOps ℓ Pt) I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] t :=
      .ite (qEncBundle32OkPureE S ℓ Pt (σ := σ)) cm (.ret eF)
    compNodes cm' ≤ compNodes cm + 125 ∧ compLen E EC cm' ≤ compLen E EC cm + 1300 ∧
    compOpW compOpW25 cm' + compQW qW cm' ≤ compOpW compOpW25 cm + compQW qW cm + 400 ∧
    compSamps cm' = compSamps cm ∧ compLitW cm' ≤ compLitW cm + 100 := by
  have hOp := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ (.pbytesLen 32)
  have hOpLen : compOpLen (.pbytesLen 32) = 48 := rfl
  have hOpW : compOpW25 (.pbytesLen 32) = 16 := rfl
  have hGN : exprNodes (Γ := [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 110 := by
    dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprNodes]; decide
  have hGL : exprLen (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (Γ := [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 1200 := by
    change exprLen (compFullEMFInst ℓ Pt w hWin) (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 1200
    dsimp only [qEncBundle32OkPureE, bundle32OkPureE, HaltedPrefixGuardedDefs.pbytesLen32PureOp, exprLen]
    have h1 := hOp (6 + 9); have h2 := hOp (6 + 9 + 9 + 9); have h3 := hOp (6 + 9)
    rw [hOpLen] at h1 h2 h3; omega
  have hGW : exprOpW compOpW25 (Γ := [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 400 := by
    dsimp only [qEncBundle32OkPureE, bundle32OkPureE, HaltedPrefixGuardedDefs.pbytesLen32PureOp, exprOpW, hOpW]; decide
  have hGLit : exprLitW (Γ := [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 100 := by
    dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprLitW, bits]; decide
  have hFL' : exprLen (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))) eF ≤ 94 := hFL
  refine ⟨by dsimp only [compNodes]; omega,
    by dsimp only [compLen, compileComp.compLen]; rw [ec_iteLen]; omega,
    by dsimp only [compOpW, compQW]; omega, by dsimp only [compSamps]; omega, by dsimp only [compLitW]; omega⟩

/-! ## §5. Master Tight Raw-Stats Closers (`kindRed`, `prefixRedG`) -/

private theorem phase_le_of_sum3 {a b c a1 b1 c1 B : ℕ}
    (ha : a ≤ a1) (hb : b ≤ b1) (hc : c ≤ c1) (hs : a1 + (b1 + c1) ≤ B) :
    a ≤ B ∧ b ≤ B ∧ c ≤ B := ⟨by omega, by omega, by omega⟩

private theorem phase_le_of_sum6 {n1 n2 n3 n4 n5 n6 a1 a2 a3 a4 a5 a6 B : ℕ}
    (h1 : n1 ≤ a1) (h2 : n2 ≤ a2) (h3 : n3 ≤ a3) (h4 : n4 ≤ a4) (h5 : n5 ≤ a5) (h6 : n6 ≤ a6)
    (hs : a1 + (a2 + (a3 + (a4 + (a5 + a6)))) ≤ B) :
    n1 ≤ B ∧ n2 ≤ B ∧ n3 ≤ B ∧ n4 ≤ B ∧ n5 ≤ B ∧ n6 ≤ B :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem phase_le_of_sum6_pad {n1 n2 n3 n4 n5 n6 a1 a2 a3 a4 a5 a6 p B : ℕ}
    (h1 : n1 ≤ a1) (h2 : n2 ≤ a2 + p) (h3 : n3 ≤ a3) (h4 : n4 ≤ a4) (h5 : n5 ≤ a5 + p) (h6 : n6 ≤ a6)
    (hs : a1 + (a2 + (a3 + (a4 + (a5 + a6)))) + p ≤ B) :
    n1 ≤ B ∧ n2 ≤ B ∧ n3 ≤ B ∧ n4 ≤ B ∧ n5 ≤ B ∧ n6 ≤ B :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

section MasterHelpers

private theorem compNatFB_HB_le_193 {w nIO : ℕ} (hWin : RAMWordWindow w) (hFits : Fits w nIO) :
    compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 := by
  have h192 := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
  have h193 : (2 : ℕ) ^ 192 + 756000016 ≤ 2 ^ 193 := by bound_solve
  unfold compNatFB compNatHB; unfold Fits at hFits; omega

private theorem compQW_liftE_le {ℓ cM : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W))
    (qC : (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)).Tag → ℕ)
    (hM : ∀ o ho, qC (.inl ⟨o, ho⟩) ≤ cM) :
    ∀ {Γ t} (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      compQW qC (liftE I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) e) ≤ (uEA(e)).mprimQ * cM := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [liftE, compQW]; exact Nat.zero_le _
  | op o a ih =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]
      have his := isSome_modelRawTbl_eq_aIsC (W := W) MP o
      split_ifs with h1 h2
      · have ha : aIsC o = true := his.symm.trans h1; have := hM o h1
        simp only [compQW, uExprG, ha, ↓reduceIte]; rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [compQW]; exact Nat.zero_le _
      · have ha : aIsC o = false := Bool.eq_false_iff.mpr fun h => h1 (his.trans h)
        have hqaf : (uEA(a)).qf = false := by
          cases h : (uEA(a)).qf; rfl; exfalso; exact h2 (by simp [uExprG, ha, h])
        simp only [compQW, uExprG, ha, hqaf, Bool.false_eq_true, ↓reduceIte]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · dsimp only [uExprG] at hqf ⊢; rw [uUn_qf] at hqf
        simp only [compQW, uUn, Bool.eq_false_iff.mpr hqf, Bool.false_eq_true, ↓reduceIte]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · dsimp only [uExprG] at hqf ⊢; rw [uBin_qf] at hqf
        simp only [compQW, Comp.wk1, compQW_renameM, uBin, Bool.eq_false_iff.mpr hqf, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mul]; omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [liftE, guardQ, qFree_modelRawTbl_eq (W := W) MP]; split_ifs with hqf
      · simp only [compQW]; exact Nat.zero_le _
      · dsimp only [uExprG] at hqf ⊢; rw [uTri_qf] at hqf
        simp only [compQW, Comp.wk1, Comp.wk2, compQW_renameM, uTri, Bool.eq_false_iff.mpr hqf, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mul, Nat.add_mul]; omega

private theorem compQW_liftC_le {ℓ cM cG gQ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W))
    (qC : (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)).Tag → ℕ)
    (hM : ∀ o ho, qC (.inl ⟨o, ho⟩) ≤ cM) (hG : ∀ g : I.Tag, qC (.inr (.inr g)) ≤ cG) :
    ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t),
      compQW qC (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c) ≤
        (uCA(gQ, c)).mprimQ * cM + (uCA(gQ, c)).gameQ * cG := by
  intro Γ t c
  induction c with
  | ret e => have := compQW_liftE_le MP I qC hM e; simp only [liftC, uCompG, Nat.zero_mul, Nat.add_zero]; exact this
  | bind _ _ ihc ihk => simp only [liftC, compQW, uCompG]; rw [Nat.add_mul, Nat.add_mul]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have := compQW_liftE_le MP I qC hM b; simp only [liftC, uCompG, cBranch]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | sample _ e =>
      have := compQW_liftE_le MP I qC hM e
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, uCompG]
      cases qFree (modelRawTbl ℓ Pt W MP) e <;> simp only [Bool.false_eq_true, ↓reduceIte, compQW] <;> omega
  | query g e =>
      have := compQW_liftE_le MP I qC hM e; have := hG g; simp only [liftC, uCompG]
      cases qFree (modelRawTbl ℓ Pt W MP) e <;> simp only [Bool.false_eq_true, ↓reduceIte, compQW] <;> omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := compQW_liftE_le MP I qC hM e; simp only [liftC, uCompG, cLoop1]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | consumeFirstM _ l _ mk ih =>
      have := compQW_liftE_le MP I qC hM l; have := compQW_liftE_le MP I qC hM mk; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega
  | foldM _ l z _ ih =>
      have := compQW_liftE_le MP I qC hM l; have := compQW_liftE_le MP I qC hM z; simp only [liftC, uCompG]
      split_ifs <;> simp only [compQW, Comp.wk1, compQW_renameM] <;> (repeat rw [Nat.add_mul]) <;> omega

private theorem compQW_pureC_liftC_reSamp_le {ℓ cM cG gQ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) {I₀ : Iface (atomicSig ℓ Pt) (_root_.unifSpec + W)}
    (sf : SampFn I₀) (qC : (e2eIface ℓ Pt W MP (Compile.ReSamp.reSampI I₀ sf)).Tag → ℕ)
    (hM : ∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) (hG : ∀ g : (Compile.ReSamp.reSampI I₀ sf).Tag, qC (.inl (.inr (.inr g))) ≤ cG)
    {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t)
    (hPure : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W)
      (liftC (Compile.ReSamp.reSampI I₀ sf) (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl (Compile.ReSamp.reSampI I₀ sf)) (reSampC sf c)))) :
    compQW qC (pureC (Comp.inlR _ (e2eRest ℓ Pt W)
      (liftC (Compile.ReSamp.reSampI I₀ sf) (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl (Compile.ReSamp.reSampI I₀ sf)) (reSampC sf c))) hPure) ≤
      (uCA(gQ, c)).mprimQ * cM + (uCA(gQ, c)).gameQ * cG := by
  dsimp only [pureC]; rw [compQW_compUnInl, compQW_compUnInl, compQW_inlR]
  exact (compQW_liftC_le (gQ := gQ) MP (Compile.ReSamp.reSampI I₀ sf) (fun g => qC (.inl g)) hM hG (reSampC sf c)).trans
    (le_of_eq (congrArg (fun r => r.mprimQ * cM + r.gameQ * cG) (uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW sf gQ c)))

private theorem zeroStepAtZero_apply_eq (qTot : ℕ) (R : OracleRAMTransducer)
    (f : OracleRAMTransducer → ℕ) (h : f { R with tStep := 0 } = f R) : f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero; by_cases hq : qTot = 0 <;> simp only [hq, ↓reduceIte]; exact h

private theorem phase_compile_25 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w d : ℕ} (hw192 : w ≤ 192) (E : ExtCode O) (opW : O.Op → ℕ) (sc : SampCode I) (qc : QueryCode I) (qW : I.Tag → ℕ)
    (hER : ExtR 7 E) (hEW : ExtWOp (2 ^ 25) opW E) (hECR : ExtRC 7 (concreteExtCodeC (O := O) sc qc))
    (hSmp25 : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s)) (hQ25 : QueryWShift (2 ^ 25) qW qc)
    (pc : PhaseCode) {Γ t} (cm : Comp O I Γ t)
    (hWr : Wrap25 pc d) (hd : d ≤ 4) (hN : compNodes cm ≤ 500200)
    (hL : compLen E (concreteExtCodeC (O := O) sc qc) cm ≤ 4002000) :
    (compilePhase w E (concreteExtCodeC (O := O) sc qc) pc cm).length ≤ 16000 + compLen E (concreteExtCodeC (O := O) sc qc) cm + 1 ∧
    wideSum (2 ^ 25) (compilePhase w E (concreteExtCodeC (O := O) sc qc) pc cm) ≤ 1560 + (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC (O := O) sc qc) pc cm) ≤
      66 + 98 * (16000 + compLen E (concreteExtCodeC (O := O) sc qc) cm + 1) + 1560 + (compLitW cm + compOpW opW cm + compSamps cm * 18330 + compQW qW cm) := by
  have hReq := compReq_le_nodes E (concreteExtCodeC (O := O) sc qc) (by decide) hER hECR cm
  have hG := compileComp_concreteExtCodeC_genW_shift (w := w) hw192 E opW hEW sc hSmp25 qc qW hQ25 cm
  obtain ⟨hpre, hwpc, hoffs, hdst⟩ := hWr
  exact compilePhase_len_wide_bits_25 E (concreteExtCodeC (O := O) sc qc) pc cm hG hpre hwpc hoffs (by rw [hdst]; omega) (by omega) (by omega)

private theorem nonHmac_of_inst1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {o : (atomicE2EOps ℓ P C K decT encT).Op} (h : Inst1.isNonHmacE2EOp o = true) : isNonHmacE2EOp o = true := by
  rcases o with (_ | _) | (_ | os | (_ | _)) <;> first | rfl | (cases os <;> exact h)

private theorem guard193_of_fitsIO {ℓ qep w n : ℕ} (hWin : RAMWordWindow w)
    (hFitsIO : Fits w (sessionIOBound ℓ qep n)) : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193 ∧ 8 * ℓ ≤ 2 ^ 193 := by
  have h1 := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
  have h192 := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2
  have h193 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by bound_solve
  unfold Fits at hFitsIO; omega

private abbrev PhaseBnd {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) I) (qW : I.Tag → ℕ)
    {Γ t} (cm : Comp (atomicPureOps ℓ Pt) I Γ t) (nC lC wC sC litC : ℕ) : Prop :=
  compNodes cm ≤ nC ∧ compLen E EC cm ≤ lC ∧ compOpW compOpW25 cm + compQW qW cm ≤ wC ∧
  compSamps cm ≤ sC ∧ compLitW cm ≤ litC

private theorem pureC_liftC_reSamp_bnd {ℓ w gQ gQW : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (MP : ModelPrimArgs ℓ Pt) {I₀ : Iface (atomicSig ℓ Pt) (unifSpec + W)} (sf : SampFn I₀)
    (sc : SampCode (e2eIface ℓ Pt W MP (Compile.ReSamp.reSampI I₀ sf))) (hSmpL : ∀ s, sc.lS s ≤ 47)
    (qc : QueryCode (e2eIface ℓ Pt W MP (Compile.ReSamp.reSampI I₀ sf)))
    (qW : (e2eIface ℓ Pt W MP (Compile.ReSamp.reSampI I₀ sf)).Tag → ℕ)
    (hQL : ∀ o ho, Inst1.isNonHmacE2EOp o = true → qc.lQ (.inl (.inl ⟨o, ho⟩)) + 6 ≤ aOpQL o)
    (hQW : ∀ o ho, qW (.inl (.inl ⟨o, ho⟩)) ≤ aOpQW o)
    (hGQL : ∀ g : (Compile.ReSamp.reSampI I₀ sf).Tag, qc.lQ (.inl (.inr (.inr g))) + 6 ≤ gQ)
    (hGQW : ∀ g : (Compile.ReSamp.reSampI I₀ sf).Tag, qW (.inl (.inr (.inr g))) ≤ gQW)
    {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t)
    (hNH : CompOps (fun o => Inst1.isNonHmacE2EOp o = true) (reSampC sf c))
    (hPure : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt W)
      (liftC (Compile.ReSamp.reSampI I₀ sf) (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP)
        (noStbl (Compile.ReSamp.reSampI I₀ sf)) (reSampC sf c)))) :
    let u := uCA(gQ, c)
    PhaseBnd (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qc) qW
      (pureC (Comp.inlR _ (e2eRest ℓ Pt W)
        (liftC (Compile.ReSamp.reSampI I₀ sf) (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP)
          (noStbl (Compile.ReSamp.reSampI I₀ sf)) (reSampC sf c))) hPure)
      u.nodes (u.len + u.qLen) (u.opW + u.gameQ * gQW) u.samps (6 * c.size) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := liftC_pure_uCompG_le (MP := MP)
    (I := Compile.ReSamp.reSampI I₀ sf) (sc := sc) (qc := qc) (qW := qW)
    (gQ := gQ) (gQW := gQW) hWin hℓ hSmpL hQL hQW hGQL hGQW (reSampC sf c) hNH hPure
  have hUc := uCompG_reSampC aIsC aOpL aOpW aOpQL aOpQW sf gQ c
  have hSc := Compile.ReSamp.size_reSampC sf c
  exact ⟨h1.trans (le_of_eq (congrArg CRes.nodes hUc)),
    h2.trans (le_of_eq (congrArg (fun r => r.len + r.qLen) hUc)),
    h3.trans (le_of_eq (congrArg (fun r => r.opW + r.gameQ * gQW) hUc)),
    h4.trans (le_of_eq (congrArg CRes.samps hUc)),
    h5.trans (le_of_eq (congrArg (6 * ·) hSc))⟩

section MasterCore
variable {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w)
  {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
  (E : ExtCode (atomicPureOps ℓ Pt)) (sc : SampCode J) (qc : QueryCode J) (qW : J.Tag → ℕ)
  (hER : ExtR 7 E) (hEW : ExtWOp (2 ^ 25) compOpW25 E)
  (hECR : ExtRC 7 (concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc))
  (hSmp25 : ∀ s, PrimWShift (2 ^ 25) 18330 (sc.gS s) (sc.lS s) (sc.rS s))
  (hQ25 : QueryWShift (2 ^ 25) qW qc)
  {FB HB : ℕ} (hFB193 : FB ≤ 2 ^ 193) (hHB193 : HB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
include hER hEW hECR hSmp25 hQ25 hFB193 hHB193 h8ℓ

private theorem kindRed_3phase_stats_core
    (Rk : CostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool .bool)
    (xI xS xF tDI tSI tDS tSS tDF tSF qTot f0 f1 : ℕ) (u1 u2 u3 : CRes) (sz1 sz2 sz3 : ℕ)
    (h1 : PhaseBnd E (concreteExtCodeC sc qc) qW Rk.init u1.nodes (u1.len + u1.qLen) (u1.opW + u1.gameQ * 0) u1.samps (6 * sz1))
    (h2 : PhaseBnd E (concreteExtCodeC sc qc) qW Rk.handle u2.nodes (u2.len + u2.qLen) (u2.opW + u2.gameQ * 0) u2.samps (6 * sz2))
    (h3 : PhaseBnd E (concreteExtCodeC sc qc) qW Rk.finish u3.nodes (u3.len + u3.qLen) (u3.opW + u3.gameQ * 0) u3.samps (6 * sz3))
    (hSzSum : sz1 + sz2 + sz3 ≤ 611760)
    (hNodesU : (u1.add (u2.add u3)).nodes ≤ 500000)
    (hLenU : (u1.add (u2.add u3)).len + (u1.add (u2.add u3)).qLen ≤ 4000000) :
    let tot := u1.add (u2.add u3)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc
    let rc := compNatRC (hwFour hWin) E EC Rk FB HB xI xS xF tDI tSI tDS tSS tDF tSF
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 3 * 16000 + tot.len + tot.qLen + 3 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤
      3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 ∧
    R_kind.descBits ≤ 3 * 66 + 98 * (3 * 16000 + tot.len + tot.qLen + 3) +
      3 * 1560 + 6 * 611760 + tot.opW + tot.samps * 18330 := by
  intro tot EC rc R_kind; dsimp only [tot, CRes.add] at hNodesU hLenU ⊢
  obtain ⟨hN1, hL1, hW1, hS1, hLit1⟩ := h1; obtain ⟨hN2, hL2, hW2, hS2, hLit2⟩ := h2; obtain ⟨hN3, hL3, hW3, hS3, hLit3⟩ := h3
  obtain ⟨hNb1, hNb2, hNb3⟩ := phase_le_of_sum3 hN1 hN2 hN3 (hNodesU.trans (by decide : 500000 ≤ 500200))
  obtain ⟨hLb1, hLb2, hLb3⟩ := phase_le_of_sum3 hL1 hL2 hL3 (by clear * - hLenU; omega : _ ≤ 4002000)
  have hWr := compNatRC_wrappers_25 (hwFour hWin) hWin.2 E (concreteExtCodeC sc qc) Rk
    hFB193 hHB193 h8ℓ (hLb1.trans (by decide)) (hLb2.trans (by decide)) (hLb3.trans (by decide))
    xI xS xF tDI tSI tDS tSS tDF tSF
  have hPh := fun pc {Γ t} (cm : Comp _ _ Γ t) (hW : Wrap25 pc 3) hN hL =>
    phase_compile_25 (d := 3) hWin.2 E compOpW25 sc qc qW hER hEW hECR hSmp25 hQ25 pc cm hW (by decide) hN hL
  obtain ⟨hPL1, hPW1, hPB1⟩ := hPh rc.init Rk.init hWr.1 hNb1 hLb1
  obtain ⟨hPL2, hPW2, hPB2⟩ := hPh rc.step Rk.handle hWr.2.1 hNb2 hLb2
  obtain ⟨hPL3, hPW3, hPB3⟩ := hPh rc.fin Rk.finish hWr.2.2 hNb3 hLb3
  have hDescEq : R_kind.descBits = ramProgramBits (compilePhase w E EC rc.init Rk.init) +
      ramProgramBits (compilePhase w E EC rc.step Rk.handle) + ramProgramBits (compilePhase w E EC rc.fin Rk.finish) := by
    dsimp only [R_kind]; rw [zeroStepAtZero_descBits, withKindFuels_descBits]; rfl
  refine ⟨?_, ?_, by
    dsimp only [EC] at hDescEq ⊢; rw [hDescEq]
    clear * - hPB1 hPB2 hPB3 hL1 hL2 hL3 hW1 hW2 hW3 hS1 hS2 hS3 hLit1 hLit2 hLit3 hSzSum; omega⟩
  · dsimp only [R_kind]
    rw [zeroStepAtZero_apply_eq qTot _ (fun X => X.initP.length) rfl,
        zeroStepAtZero_apply_eq qTot _ (fun X => X.handleP.length) rfl,
        zeroStepAtZero_apply_eq qTot _ (fun X => X.finishP.length) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]
    clear * - hPL1 hPL2 hPL3 hL1 hL2 hL3; omega
  · dsimp only [R_kind]
    rw [zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.initP) rfl,
        zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.handleP) rfl,
        zeroStepAtZero_apply_eq qTot _ (fun X => wideSum (2 ^ 25) X.finishP) rfl]
    dsimp only [withKindFuels, compileRedB, Compile.Transducer.mkTransducer, EC]
    clear * - hPW1 hPW2 hPW3 hW1 hW2 hW3 hS1 hS2 hS3 hLit1 hLit2 hLit3 hSzSum; omega

private theorem prefixRed2_6phase_stats_core
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF a₁ b₁ a₂ b₂ : ℕ)
    (u1 u2 u3 u4 u5 u6 : CRes) (sz1 sz2 sz3 sz4 sz5 sz6 : ℕ)
    (h1 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.init u1.nodes (u1.len + u1.qLen) (u1.opW + u1.gameQ * 236340) u1.samps (6 * sz1))
    (h2 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.handlePre (u2.nodes + 125) (u2.len + u2.qLen + 1300) (u2.opW + u2.gameQ * 236340 + 400) u2.samps (6 * sz2 + 100))
    (h3 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.chDone u3.nodes (u3.len + u3.qLen) (u3.opW + u3.gameQ * 236340) u3.samps (6 * sz3))
    (h4 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.resume u4.nodes (u4.len + u4.qLen) (u4.opW + u4.gameQ * 236340) u4.samps (6 * sz4))
    (h5 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.handlePost (u5.nodes + 125) (u5.len + u5.qLen + 1300) (u5.opW + u5.gameQ * 236340 + 400) u5.samps (6 * sz5 + 100))
    (h6 : PhaseBnd E (concreteExtCodeC sc qc) qW Rp'.finish u6.nodes (u6.len + u6.qLen) (u6.opW + u6.gameQ * 236340) u6.samps (6 * sz6))
    (hSzSum : sz1 + sz2 + sz3 + sz4 + sz5 + sz6 ≤ 1349600)
    (hNodesU : (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).nodes ≤ 500000)
    (hLenU : (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).len +
      (u1.add (u2.add (u3.add (u4.add (u5.add u6))))).qLen ≤ 4000000) :
    let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qc
    let rc := compNatRC2SaveQ (hwFour hWin) E EC Rp' FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length + R.handlePostP.length + R.finishP.length ≤
      6 * 16000 + tot.len + tot.qLen + 2600 + 6 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP +
      wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤
      6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 ∧
    R.descBits ≤ 6 * 66 + 98 * (6 * 16000 + tot.len + tot.qLen + 2600 + 6) +
      6 * 1560 + 6 * 1349600 + tot.opW + tot.gameQ * 236340 + tot.samps * 18330 + 1000 := by
  intro tot EC rc R; dsimp only [tot, CRes.add] at hNodesU hLenU ⊢
  obtain ⟨hN1, hL1, hW1, hS1, hLit1⟩ := h1; obtain ⟨hN2, hL2, hW2, hS2, hLit2⟩ := h2
  obtain ⟨hN3, hL3, hW3, hS3, hLit3⟩ := h3; obtain ⟨hN4, hL4, hW4, hS4, hLit4⟩ := h4
  obtain ⟨hN5, hL5, hW5, hS5, hLit5⟩ := h5; obtain ⟨hN6, hL6, hW6, hS6, hLit6⟩ := h6
  obtain ⟨hNb1, hNb2, hNb3, hNb4, hNb5, hNb6⟩ :=
    phase_le_of_sum6_pad hN1 hN2 hN3 hN4 hN5 hN6
      (by clear * - hNodesU; omega : u1.nodes + (u2.nodes + (u3.nodes + (u4.nodes + (u5.nodes + u6.nodes)))) + 125 ≤ 500200)
  obtain ⟨hLb1, hLb2, hLb3, hLb4, hLb5, hLb6⟩ :=
    phase_le_of_sum6_pad hL1 hL2 hL3 hL4 hL5 hL6
      (by clear * - hLenU; omega : (u1.len + u1.qLen) + ((u2.len + u2.qLen) + ((u3.len + u3.qLen) + ((u4.len + u4.qLen) + ((u5.len + u5.qLen) + (u6.len + u6.qLen))))) + 1300 ≤ 4002000)
  have hWr := compNatRC2SaveQ_wrappers_25 (hwFour hWin) hWin.2 E (concreteExtCodeC sc qc) Rp'
    hFB193 hHB193 h8ℓ (hLb1.trans (by decide)) (hLb2.trans (by decide)) (hLb3.trans (by decide))
    (hLb4.trans (by decide)) (hLb5.trans (by decide)) (hLb6.trans (by decide))
    xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
  have hPh := fun (d : ℕ) pc {Γ t} (cm : Comp _ _ Γ t) (hW : Wrap25 pc d) (hd : d ≤ 4) hN hL =>
    phase_compile_25 (d := d) hWin.2 E compOpW25 sc qc qW hER hEW hECR hSmp25 hQ25 pc cm hW hd hN hL
  obtain ⟨hPL1, hPW1, hPB1⟩ := hPh 3 rc.init Rp'.init hWr.1 (by decide) hNb1 hLb1
  obtain ⟨hPL2, hPW2, hPB2⟩ := hPh 3 rc.pre Rp'.handlePre hWr.2.1 (by decide) hNb2 hLb2
  obtain ⟨hPL3, hPW3, hPB3⟩ := hPh 3 rc.cd Rp'.chDone hWr.2.2.1 (by decide) hNb3 hLb3
  obtain ⟨hPL4, hPW4, hPB4⟩ := hPh 4 rc.res Rp'.resume hWr.2.2.2.1 (by decide) hNb4 hLb4
  obtain ⟨hPL5, hPW5, hPB5⟩ := hPh 3 rc.post Rp'.handlePost hWr.2.2.2.2.1 (by decide) hNb5 hLb5
  obtain ⟨hPL6, hPW6, hPB6⟩ := hPh 3 rc.fin Rp'.finish hWr.2.2.2.2.2 (by decide) hNb6 hLb6
  have hDescEq : R.descBits = ramProgramBits (compilePhase w E EC rc.init Rp'.init) +
      ramProgramBits (compilePhase w E EC rc.pre Rp'.handlePre) + ramProgramBits (compilePhase w E EC rc.cd Rp'.chDone) +
      ramProgramBits (compilePhase w E EC rc.res Rp'.resume) + ramProgramBits (compilePhase w E EC rc.post Rp'.handlePost) +
      ramProgramBits (compilePhase w E EC rc.fin Rp'.finish) := by dsimp only [R]; rw [withKindFuels2_descBits]; rfl
  refine ⟨?_, ?_, by
    dsimp only [EC] at hDescEq ⊢; rw [hDescEq]
    clear * - hPB1 hPB2 hPB3 hPB4 hPB5 hPB6 hL1 hL2 hL3 hL4 hL5 hL6 hW1 hW2 hW3 hW4 hW5 hW6 hS1 hS2 hS3 hS4 hS5 hS6 hLit1 hLit2 hLit3 hLit4 hLit5 hLit6 hSzSum; omega⟩
  · dsimp only [R, withKindFuels2, compileRed2B, Compile.TwoStage.mkTwoStage, EC]
    clear * - hPL1 hPL2 hPL3 hPL4 hPL5 hPL6 hL1 hL2 hL3 hL4 hL5 hL6; omega
  · dsimp only [R, withKindFuels2, compileRed2B, Compile.TwoStage.mkTwoStage, EC]
    clear * - hPW1 hPW2 hPW3 hPW4 hPW5 hPW6 hW1 hW2 hW3 hW4 hW5 hW6 hS1 hS2 hS3 hS4 hS5 hS6 hLit1 hLit2 hLit3 hLit4 hLit5 hLit6 hSzSum; omega
end MasterCore
end MasterHelpers

private theorem kindRed_raw_stats_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (hFitsIO : Fits w (sessionIOBound ℓ qep n)) (qTot f0 f1 : ℕ)
    (rk : _root_.ReductionDsl.CostedReduction
      (atomicE2EOps ℓ MP_args.P MP_args.sp.C MP_args.sp.K MP_args.sp.decT MP_args.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hNH : Compile.CodeSizeDepth.RedOps (fun o => Inst1.isNonHmacE2EOp o = true) rk)
    (hSzUn : rk.size ≤ 611760)
    (hU0 : let tot := (uCA(16000, rk.init)).add ((uCA(16000, rk.handle)).add (uCA(16000, rk.finish)))
      tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
      tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200) :
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MP_args hWin hLaw hPtW
    let Rk := HaltedInst.withCodecSat w (Inst1.pureKindRedOf S ℓ Pt MP_args w (hwPos hWin) rk)
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := compNatRC (hwFour hWin) E EC Rk
      (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      HaltedKindCostInst.kindXI (HaltedKindCostInst.kindXS rk.handle.cost (sessionIOBound ℓ qep n))
      (HaltedKindCostInst.kindXF rk.finish.cost)
      (HaltedPhaseWrappers.compNatTDI w) HaltedPhaseWrappers.compNatTSI
      (HaltedPhaseWrappers.compNatTDS w (sessionIOBound ℓ qep n)) (HaltedPhaseWrappers.compNatTSS ℓ)
      (HaltedPhaseWrappers.compNatTDF w) HaltedPhaseWrappers.compNatTSF
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤ 5210220 ∧
    R_kind.descBits ≤ 64030312 ∧
    (∀ (qC : (Inst1.compKindIface S ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rk.init + compQW qC Rk.handle + compQW qC Rk.finish ≤ 80 * cM + 3 * cG) := by
  intro twoOps qcs Rk E EC rc R_kind
  obtain ⟨hN, hL, hW0, hS, hM, hG, hQ⟩ := hU0
  let sf := Form1.ReSampModelLink.atomicSampFn ℓ Pt w (hwPos hWin)
  let sc := compKindSampCode S ℓ Pt MP_args w (hwPos hWin)
  obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
  obtain ⟨hGuard193, h8ℓ⟩ := guard193_of_fitsIO hWin hFitsIO
  obtain ⟨hFB193, hHB193⟩ := compNatFB_HB_le_193 hWin hFitsIO
  have hSmpL47 : ∀ s, sc.lS s ≤ 47 := fun s =>
    le_trans (Nat.le_add_right _ 6) ((atomicSampCodeR_L64 (I := Inst1.compKindIface S ℓ Pt MP_args w (hwPos hWin)) (C := 47) hWin.1 le_rfl rfl).len_le s)
  obtain ⟨hQLm, hQLk⟩ := compKindQueryCode17_lQ_tight S ℓ w Pt MP_args (hwPos hWin) (hwFour hWin)
  have hPureK := Inst1.redOps_isPure_liftRestRed ℓ Pt (keyIndSpec S) MP_args
    (Compile.ReSamp.reSampR (I := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) sf rk)
  have hBnd := fun {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t) hNHc hPc =>
    pureC_liftC_reSamp_bnd (gQ := 16000) (gQW := 0) hWin hℓ MP_args sf sc hSmpL47
      qcs.qc (kindTagQW MP_args w (hwPos hWin))
      (fun o ho h1 => hQLm o ho (nonHmac_of_inst1 h1)) (fun _ _ => le_rfl)
      (fun g => by cases g; exact hQLk) (fun g => by cases g; exact le_rfl) c
      ((Compile.ReSamp.compOps_reSampC sf _ c).2 hNHc) hPc
  have hCore := kindRed_3phase_stats_core hWin E sc qcs.qc (kindTagQW MP_args w (hwPos hWin))
    (compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 hℓ (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)).1
    (compFullEMFInst_extWOp_25 ℓ Pt w hWin hℓ)
    (concreteExtCodeC_extRC _ _ (by decide) (atomicSampCodeR_R (hwPos hWin) (by decide) rfl) qcs.qc_r)
    (atomicSampCodeR_primWShift_25 (I := Inst1.compKindIface S ℓ Pt MP_args w (hwPos hWin)) hWin.1 hWin.2 rfl)
    (compKindQueryCode17_queryWShift_25 (S := S) MP_args (hwPos hWin) (hwFour hWin) hWin.2 hPt512 hGuard193)
    hFB193 hHB193 h8ℓ Rk kindXI (kindXS rk.handle.cost (sessionIOBound ℓ qep n)) (kindXF rk.finish.cost)
    (compNatTDI w) compNatTSI (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ)
    (compNatTDF w) compNatTSF qTot f0 f1 _ _ _ _ _ _
    (hBnd rk.init hNH.1 hPureK.1) (hBnd rk.handle hNH.2.1 hPureK.2.1) (hBnd rk.finish hNH.2.2 hPureK.2.2) hSzUn
    (by omega) (by omega)
  refine ⟨hCore.1.trans (by dsimp only [CRes.add] at hL hQ ⊢; clear * - hL hQ; omega),
    hCore.2.1.trans (by dsimp only [CRes.add] at hW0 hS ⊢; clear * - hW0 hS; omega),
    hCore.2.2.trans (by dsimp only [CRes.add] at hL hQ hW0 hS ⊢; clear * - hL hQ hW0 hS; omega), fun qC cM cG hMc hGc => ?_⟩
  let hq := fun {Γ t} (c : Comp _ _ Γ t) hP => compQW_pureC_liftC_reSamp_le (gQ := 16000) MP_args sf qC hMc hGc c hP
  have hq1 : compQW qC Rk.init ≤ _ := hq rk.init hPureK.1
  have hq2 : compQW qC Rk.handle ≤ _ := hq rk.handle hPureK.2.1
  have hq3 : compQW qC Rk.finish ≤ _ := hq rk.finish hPureK.2.2
  have hMAdd := Nat.mul_le_mul_right cM (show _ ≤ 80 from hM)
  have hGAdd := Nat.mul_le_mul_right cG (show _ ≤ 3 from hG)
  dsimp only [CRes.add] at hMAdd hGAdd; simp only [Nat.add_mul] at hMAdd hGAdd
  clear * - hq1 hq2 hq3 hMAdd hGAdd; omega

/-- Master `#66` (`kindRed`) raw length, `wideSum (2 ^ 25)`, `descBits`, and `compQW` theorem. -/
theorem kindTransducer_raw_stats_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (qTot f0 f1 : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rk := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
      let tot := u1.add (u2.add u3)
      tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
      tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1])
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    wideSum (2 ^ 25) R_kind.initP + wideSum (2 ^ 25) R_kind.handleP + wideSum (2 ^ 25) R_kind.finishP ≤ 5210220 ∧
    R_kind.descBits ≤ 64030312 ∧
    (∀ (qC : (Inst1.compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rk.init + compQW qC Rk.handle + compQW qC Rk.finish ≤ 80 * cM + 3 * cG) :=
  kindRed_raw_stats_gen S ℓ (mpArgsOfBundle MP) qep w n hWin hLaw hPtW
    (nine_ell_le_of_ramWidthOK hWin.2 hW) (fits_and_succ_le_193_of_ramWidthOK hWin hW).1 qTot f0 f1 _
    (HaltedCompCaps.redsHalted_kindRed_nonHmac (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart _ _)
    (HaltedCompBounds.redsHalted_kindRed_size_le S ℓ Pt MP.P MP.sP.C MP.sP.K (decT := MP.sP.decT) (encT := MP.sP.encT)
      qep w (sessionIOBound ℓ qep n) hWin.2 b qStart qs hW) hU

private theorem prefixRed2_raw_stats_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : _root_.SignalPqxdh.CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193) (hFitsIO : Fits w (sessionIOBound ℓ qep n))
    (hio193 : sessionIOBound ℓ qep n + 1 ≤ 2 ^ 193) (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (rp : _root_.ReductionDsl.TwoStageCostedReduction
      (atomicE2EOps ℓ MP_args.P MP_args.sp.C MP_args.sp.K MP_args.sp.decT MP_args.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (_root_.ReductionDsl.prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hNH : Compile.CodeSizeFuel.Red2Ops (fun o => Inst1.isNonHmacE2EOp o = true)
      (Compile.ReSamp.reSampR2 (Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)) rp))
    (hSzUn : rp.size ≤ 1349600)
    (hU0 : let tot := (uCA(1100, rp.init)).add ((uCA(1100, rp.handlePre)).add ((uCA(1100, rp.chDone)).add
         ((uCA(1100, rp.resume)).add ((uCA(1100, rp.handlePost)).add (uCA(1100, rp.finish))))))
      tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
      tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900) :
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let f := Inst2.e2eSessionReSampFn ℓ Pt w (hwPos hWin)
    let Rp := Inst2.liftPureRed2 MP_args (HaltedInst.withCodec2Sat w (Compile.ReSamp.reSampR2 f rp))
    let Rp' := HaltedPrefixGuardedDefs.guardPurePrefixRed2 S ℓ w Rp
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length +
      R.handlePostP.length + R.finishP.length ≤ 2183506 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP +
      wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 15707790 ∧
    R.descBits ≤ 229691774 ∧
    (∀ (qC : (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rp'.init + compQW qC Rp'.handlePre + compQW qC Rp'.chDone + compQW qC Rp'.resume +
        compQW qC Rp'.handlePost + compQW qC Rp'.finish ≤ 436 * cM + 5 * cG) := by
  intro twoOps qcs f Rp Rp' E EC rc R
  obtain ⟨hN, hL, hW0, hS, hM, hG, hQ⟩ := hU0
  let sc := prefixSampCode ℓ Pt MP_args w (hwPos hWin)
  have hSmpL47 : ∀ s, sc.lS s ≤ 47 := fun s =>
    le_trans (Nat.le_add_right _ 6) ((atomicSampCodeR_L64 (I := Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) (C := 47) hWin.1 le_rfl rfl).len_le s)
  obtain ⟨hQLm, hQLs⟩ := prefixLiftQueryCode_lQ_tight ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) Pt MP_args (hwPos hWin) (hwFour hWin)
  have hGQW : ∀ gS : E2ESessionTag, prefixTagQW MP_args w (hwPos hWin) (.inl (.inr (.inr gS))) ≤ 236340 :=
    fun gS => by cases gS <;> dsimp only [prefixTagQW] <;> omega
  have hPureP := Inst2.red2Ops_isPure_liftRestRed2 (MP := MP_args) (HaltedInst.withCodec2Sat w (Compile.ReSamp.reSampR2 f rp))
  have hBnd := fun {Γ t} (c : Comp _ (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ t) hNHc hPc =>
    pureC_liftC_reSamp_bnd (gQ := 1100) (gQW := 236340) hWin hℓ MP_args f sc hSmpL47
      qcs.qc (prefixTagQW MP_args w (hwPos hWin))
      (fun o ho h1 => hQLm o ho (nonHmac_of_inst1 h1)) (fun _ _ => le_rfl) hQLs hGQW c hNHc hPc
  have hGuardPh : ∀ {σ t} (cm : Comp (atomicPureOps ℓ Pt) (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin))
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] t)
      (eF : Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] t) (nC lC wC sC litC : ℕ),
      PhaseBnd (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qcs.qc) (prefixTagQW MP_args w (hwPos hWin)) cm nC lC wC sC litC →
      exprNodes eF ≤ 12 → exprLen (compFullEMFInst ℓ Pt w hWin) eF ≤ 94 →
      exprOpW compOpW25 eF = 0 → exprLitW eF = 0 →
      PhaseBnd (compFullEMFInst ℓ Pt w hWin) (concreteExtCodeC sc qcs.qc) (prefixTagQW MP_args w (hwPos hWin))
        (.ite (qEncBundle32OkPureE S ℓ Pt) cm (.ret eF)) (nC + 125) (lC + 1300) (wC + 400) sC (litC + 100) := by
    intro σ t cm eF nC lC wC sC litC ⟨h1, h2, h3, h4, h5⟩ hFN hFL hFW hFLit
    obtain ⟨g1, g2, g3, g4, g5⟩ := guardPurePhase_tight_bounds S ℓ w hWin hℓ sc qcs.qc
      (prefixTagQW MP_args w (hwPos hWin)) cm eF hFN hFL hFW hFLit
    exact ⟨g1.trans (Nat.add_le_add_right h1 125), g2.trans (Nat.add_le_add_right h2 1300),
      g3.trans (Nat.add_le_add_right h3 400), g4.le.trans h4, g5.trans (Nat.add_le_add_right h5 100)⟩
  obtain ⟨_, hPt512, _⟩ := ptWidth_eq_and_le hPtW
  obtain ⟨hGuard193, h8ℓ⟩ := guard193_of_fitsIO hWin hFitsIO
  obtain ⟨hFB193, hHB193⟩ := compNatFB_HB_le_193 hWin hFitsIO
  have hCore := prefixRed2_6phase_stats_core hWin E sc qcs.qc (prefixTagQW MP_args w (hwPos hWin))
    (compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 hℓ (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)).1
    (compFullEMFInst_extWOp_25 ℓ Pt w hWin hℓ)
    (concreteExtCodeC_extRC _ _ (by decide) (atomicSampCodeR_R (hwPos hWin) (by decide) rfl) qcs.qc_r)
    (atomicSampCodeR_primWShift_25 (I := Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)) hWin.1 hWin.2 rfl)
    (prefixLiftQueryCode_queryWShift_25 (capM := 9 * ℓ + 2 ^ 23) (capS := sessionIOBound ℓ qep n)
      MP_args (hwPos hWin) (hwFour hWin) hWin.2 hPt512 ((Nat.le_succ _).trans hio193) hGuard193)
    hFB193 hHB193 h8ℓ Rp' 0 xP 250000 0 xO xF (compNatTDI w) compNatTSI
    (guardedTDS w (sessionIOBound ℓ qep n)) (guardedTSP (sessionIOBound ℓ qep n))
    (compNatTDC w) compNatTSC (compNatTDR w) guardedTSR
    (guardedTDS w (sessionIOBound ℓ qep n)) (guardedTSO (sessionIOBound ℓ qep n))
    (compNatTDF w) compNatTSF a₁ b₁ a₂ b₂ _ _ _ _ _ _ _ _ _ _ _ _
    (hBnd rp.init hNH.1 hPureP.1)
    (hGuardPh Rp.handlePre (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))) _ _ _ _ _
      (hBnd rp.handlePre hNH.2.1 hPureP.2.1) (by simp only [exprNodes]; omega) (by simp only [exprLen]; omega) rfl rfl)
    (hBnd rp.chDone hNH.2.2.1 hPureP.2.2.1) (hBnd rp.resume hNH.2.2.2.1 hPureP.2.2.2.1)
    (hGuardPh Rp.handlePost (.pair (.inl (.inl (.inl .unit))) (.var .zero)) _ _ _ _ _
      (hBnd rp.handlePost hNH.2.2.2.2.1 hPureP.2.2.2.2.1) (by simp only [exprNodes]; omega) (by simp only [exprLen]; omega) rfl rfl)
    (hBnd rp.finish hNH.2.2.2.2.2 hPureP.2.2.2.2.2) hSzUn (by omega) (by omega)
  refine ⟨hCore.1.trans (by dsimp only [CRes.add] at hL hQ ⊢; clear * - hL hQ; omega),
    hCore.2.1.trans (by dsimp only [CRes.add] at hW0 hS hG ⊢; clear * - hW0 hS hG; omega),
    hCore.2.2.trans (by dsimp only [CRes.add] at hL hQ hW0 hS hG ⊢; clear * - hL hQ hW0 hS hG; omega), fun qC cM cG hMc hGc => ?_⟩
  let hq := fun {Γ t} (c : Comp _ _ Γ t) hP => compQW_pureC_liftC_reSamp_le (gQ := 1100) MP_args f qC hMc hGc c hP
  have hq1 : compQW qC Rp'.init ≤ _ := hq rp.init hPureP.1
  have hq2 : compQW qC Rp.handlePre ≤ _ := hq rp.handlePre hPureP.2.1
  have hq3 : compQW qC Rp'.chDone ≤ _ := hq rp.chDone hPureP.2.2.1
  have hq4 : compQW qC Rp'.resume ≤ _ := hq rp.resume hPureP.2.2.2.1
  have hq5 : compQW qC Rp.handlePost ≤ _ := hq rp.handlePost hPureP.2.2.2.2.1
  have hq6 : compQW qC Rp'.finish ≤ _ := hq rp.finish hPureP.2.2.2.2.2
  have hgp1 : compQW qC Rp'.handlePre = compQW qC Rp.handlePre := by change compQW qC (.ite _ Rp.handlePre (.ret _)) = _; simp only [compQW, Nat.add_zero]
  have hgp2 : compQW qC Rp'.handlePost = compQW qC Rp.handlePost := by change compQW qC (.ite _ Rp.handlePost (.ret _)) = _; simp only [compQW, Nat.add_zero]
  have hMAdd := Nat.mul_le_mul_right cM (show _ ≤ 436 from hM)
  have hGAdd := Nat.mul_le_mul_right cG (show _ ≤ 5 from hG)
  dsimp only [CRes.add] at hMAdd hGAdd; simp only [Nat.add_mul] at hMAdd hGAdd
  rw [hgp1, hgp2]; clear * - hq1 hq2 hq3 hq4 hq5 hq6 hMAdd hGAdd; omega

/-- Master `#67` (`prefixRedG`) raw length, `wideSum (2 ^ 25)`, `descBits`, and `compQW` theorem. -/
theorem prefixGuarded_raw_stats_of_uCompG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : _root_.SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (k : ℕ) (hk : k < qStart) (xP xO xF a₁ b₁ a₂ b₂ : ℕ)
    (hU :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let rp := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt)
        S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
      let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
      let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
      let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
      let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
      let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
      let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
      let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
      tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
      tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900) :
    let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP_args qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    R.initP.length + R.handlePreP.length + R.chDoneP.length + R.resumeP.length +
      R.handlePostP.length + R.finishP.length ≤ 2183506 ∧
    wideSum (2 ^ 25) R.initP + wideSum (2 ^ 25) R.handlePreP + wideSum (2 ^ 25) R.chDoneP +
      wideSum (2 ^ 25) R.resumeP + wideSum (2 ^ 25) R.handlePostP + wideSum (2 ^ 25) R.finishP ≤ 15707790 ∧
    R.descBits ≤ 229691774 ∧
    (∀ (qC : (Inst2.prefixLiftIface ℓ Pt MP_args w (hwPos hWin)).Tag → ℕ) (cM cG : ℕ),
      (∀ o ho, qC (.inl (.inl ⟨o, ho⟩)) ≤ cM) → (∀ g, qC (.inl (.inr (.inr g))) ≤ cG) →
      compQW qC Rp'.init + compQW qC Rp'.handlePre + compQW qC Rp'.chDone + compQW qC Rp'.resume +
        compQW qC Rp'.handlePost + compQW qC Rp'.finish ≤ 436 * cM + 5 * cG) :=
  let hIO := fits_and_succ_le_193_of_ramWidthOK hWin hW
  prefixRed2_raw_stats_gen S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin hLaw hPtW hP hSpqr
    (nine_ell_le_of_ramWidthOK hWin.2 hW) hIO.1 hIO.2 xP xO xF a₁ b₁ a₂ b₂ _
    (HaltedCompCaps.redsHalted_reSampR2_prefixRed_nonHmac (Pt := Pt) S ℓ P C K qep decT encT b qStart _ _ k _)
    (HaltedCompBounds.redsHalted_prefixRed_size_le S ℓ Pt P C K (decT := decT) (encT := encT) qep w
      (sessionIOBound ℓ qep n) hWin.2 b qStart qs hk hW) hU

end Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
