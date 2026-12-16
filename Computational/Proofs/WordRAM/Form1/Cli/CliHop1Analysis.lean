/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`cliAdapterHop1PureSat`, `adapterCompileIfaceR`, `hop1EMF` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (`activeAnsPred`, `GsuppFiniteAll` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`bhQueryTD` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
-- proof-setup: allow-public-import (`WireQDom` in statements)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.WalkerTactic
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Unified Single-Pass Static Analysis for `cliAdapterHop1PureSat` (`CliHop1Analysis`)

Untrusted proof-only module instantiating `SimplePipeline` and `AutoAbsInt` for
`cliAdapterHop1PureSat`, projecting `CompXB`, `exactX`, `Hop1Reach`, `compFitsW`, `WireQDom`,
response bit-length bounds, and per-kind step budgets.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow
  natToBits ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState MessageKeyGenerator ReceiverChain)
open CryptoVerification.SignalSession (stdinCapBytes)
open CryptoVerification.E2E (BHDRCtlQuery Bytes bhCtlUnStart bhQueryKind e2eBhAdapterCodec
  e2eBhAdapterIface)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA cliGameAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG SessG)
open CryptoVerification.E2E.Costed (B BV128 BV256 BV512 BinStT E2EAdapterTag E2EPureOp E2ESort
  GhostStT PB PU32 PlainT U32 U64 U8 bundleT bundleV drKeyT e2eAdapterCodec e2eAdapterIface
  e2eAdapterOps e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg e2ePartneredInnerBytes e2ePureOps e2eSig
  hdrT hdrV keyIndQT keyIndQenc keyIndRT recvResultT sidT sidV smQT smRdec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicPureOps atomicSig
  binStIo bits boolToParty bundleOfV drKeyOfV e2eEncodeSessionRecord ghostStIo hdrOfV keyIndRdec
  keyIndRenc recvResultDec recvResultEnc sidOfV)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (adapterCodecHom adapterIfaceHom adapterOpsHom
  castDen cast_toVal_ιSort mapComp mapCostedReduction mapEnv mapTy mapTy_ιSort_denote
  pureOp_cost_eq pureOp_dom_eq pureOp_eval_eq toAtomicVal toDen toVal ιPureOp ιSort)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm cliAdapterIjArm
  cliAdapterStateTy cliAdapterTrArm cliToModelAdapterProg drvMirrorTy opkOkPredExpr sidEqExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery initRegIdExpr)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm adapterInstMetaT cost_adapterPureOp)
open Computational.Proofs.MainSecurity.BitCodecProofs (encodeRawBits encode_bitVec_length
  lawfulBitCodec_bitVec lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum adapterTbl curveTbl
  noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (SimpleComp compFitsW_gsupp_valFitsW_simple)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (SimplePipeline
  castCompCtx_eq_self valFitsW_castDen)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compSz
  encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX sitesOK_true)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl
  atomicEncodeSessionRecordTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_tblBnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp opFitsK wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (TblPostOps compOps_inlR
  compOps_liftC_of_untabled tblPostOps_of_opFree)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (encode_eq_fl fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (encode_ghostState_eq
  encode_list_cons encode_list_nil encode_messageKey_eq encode_pk_len encode_receiverChain_eq)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterToQ keyIndRenc_keyIndRdec
  recvResultEnc_recvResultDec)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (adapterCompileIfaceR adapterSampCodeR
  adapterWireBijR cliAdapterHop1PureSat cliAdapterHop1PureSat_costAtS_roQuery_le
  cliAdapterHop1PureSat_exact_metrics cliAdapterHop1PureSat_queriesIn_active e2eBhAdapterCodecSat
  e2eBhAdapterIfaceR hop1ActiveTag hop1EMF hop1ExtraTbl hop1KFuel0 hop1KFuel1
  redOps_isLeft_cliAdapterHop1Prog)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (DrvMirrorBounded M_id_on M_opk_on
  M_send_on M_spk_on cliAdapterHop1Atomic cliAdapterHop1Handle cliAdapterHop1Prog
  cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch guardPromoteHop1Expr stepBaseMirrorHop1Expr)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (fits_iff_encode_nat_le
  keyIndRespLay_layEnc keyIndRespLay_valFitsW optRecvResult_valFitsW rrFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred
  compXB_exactX_on exactX_le_dynX_size_on gsuppFiniteAll_activeAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compFullTbl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_sigma)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)

local notation "AtS" ℓ:max => atomicSig ℓ X25519Pt
local notation "AtO" ℓ:max => atomicPureOps ℓ X25519Pt
local notation "sEncA" ℓ:max => @sEnc (atomicSig ℓ X25519Pt) _
local notation "AIf" S:max ℓ:max w:max h:max => adapterCompileIfaceR S ℓ w h
local notation "AIfW" S:max ℓ:max w:max hw:max => adapterCompileIfaceR S ℓ w (hwPos hw)
local notation "SatC" S:max ℓ:max w:max => e2eBhAdapterCodecSat S ℓ X25519Pt w
local notation "PSat" S:max ℓ:max b:max q:max w:max h:max => cliAdapterHop1PureSat S ℓ b q w h
local notation "PSatW" S:max ℓ:max b:max q:max w:max hw:max => cliAdapterHop1PureSat S ℓ b q w (hwPos hw)
local notation "HProg" S:max ℓ:max b:max q:max => cliAdapterHop1Prog S ℓ b q x25519DecT x25519EncT
local notation "HHand" S:max ℓ:max b:max q:max => cliAdapterHop1Handle S ℓ b q x25519DecT x25519EncT
local notation "E2EO" ℓ:max => e2eAdapterOps ℓ x25519DecT x25519EncT
local notation "E2EI" S:max ℓ:max => e2eAdapterIface S ℓ BHDRCtlQuery.startDR
local notation "E2EC" S:max ℓ:max => e2eAdapterCodec S ℓ bhCtlUnStart
local notation "CliSt" S:max ℓ:max => cliAdapterStateTy S ℓ
local notation "ExtC" S:max ℓ:max w:max h:max qc:max =>
  concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w h) qc
local notation "HEnv" S:max ℓ:max w:max s:max gq:max =>
  Env.cons s (Env.cons (_root_.ReductionDsl.GameCodec.qenc (e2eBhAdapterCodecSat S ℓ X25519Pt w) gq) Env.nil)
local notation "RLen" S:max ℓ:max w:max gq:max v:max =>
  List.length (@encode (OracleSpec.Range (BhCliGA S ℓ) gq) (OracleRangeCodec.codec gq)
    (_root_.ReductionDsl.GameCodec.rdec (e2eBhAdapterCodecSat S ℓ X25519Pt w) gq v))

/-! ## §1. Answer & Query-Extra Specs, Active-Tag Finiteness, `cliNatTSS`, & `OpTableOKSize` -/

@[expose] def Hop1AnsPredSpec (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (AIf S ℓ w hw0)) : Prop :=
  (∀ x y, A (.inl (.inr (.inr .ki))) x y →
    (encode (ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17) ∧
  (∀ x y, A (.inl (.inr (.inr .ctl))) x y →
    (encode (α := Option ℕ) y).length ≤ 2 * w + 3) ∧
  (∀ x y, A (.inl (.inr (.inr .tr))) x y →
    (encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
  (∀ x y, A (.inl (.inr (.inr .ch))) x y →
    (encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
  (∀ x y, A (.inl (.inr (.inr .dl))) x y →
    (encode (y.map (ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
      18 * ℓ + 2 ^ 26 ∧
    rrFitsW w (y.map (ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
  (∀ x y, A (.inl (.inr (.inr .ij))) x y →
    (encode (y.map (ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
      18 * ℓ + 2 ^ 26 ∧
    rrFitsW w (y.map (ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
  (∀ x y, A (.inl (.inr (.inr .cr))) x y →
    (encode (α := Option (GhostState Bytes)) y).length ≤ 18 * ℓ + 2 ^ 26)

@[expose] def Hop1QueryXQSpec (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (qc : QueryCode (AIf S ℓ w hw0)) : Prop :=
  let Bij := adapterWireBijR S ℓ w hw0
  let capS := 18 * ℓ + 2 ^ 26
  (∀ x, qc.XQ (.inl (.inr (.inr .ki))) x ≤
    97 * (encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000000) ∧
  (∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x,
    qc.XQ g x ≤ 130 * (encode (Bij.toQ g x)).length + 390 * capS + 60000000)

@[expose] def cliNatTSS (ℓ : ℕ) : ℕ :=
  64 * (18 * ℓ + 2 ^ 26 + 2 ^ 23) + 50000

@[expose] def hop1DomPred (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w)
    (g : (AIf S ℓ w hw0).Tag)
    (x : ((AIf S ℓ w hw0).dom g).denote) : Prop :=
  (encode (⟨g, x⟩ : (wireSpec (AIf S ℓ w hw0)).Domain)).length ≤ nIO + 1 ∧
  ∃ bq : (BhGA S ℓ).Domain,
    encode (⟨g, x⟩ : (wireSpec (AIf S ℓ w hw0)).Domain) =
      true :: encode bq

@[expose] def hop1KindMatchDomPred (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w) (k : Fin 2)
    (g : (AIf S ℓ w hw0).Tag)
    (x : ((AIf S ℓ w hw0).dom g).denote) : Prop :=
  (encode (⟨g, x⟩ : (wireSpec (AIf S ℓ w hw0)).Domain)).length ≤ nIO + 1 ∧
  ∃ bq : (BhGA S ℓ).Domain,
    bhQueryKind bq = k ∧
    encode (⟨g, x⟩ : (wireSpec (AIf S ℓ w hw0)).Domain) =
      true :: encode bq

section ActiveAndOpTable

private theorem finite_of_inj_encode_le {α β : Type} [BitCodec β] (hLaw : LawfulBitCodec β)
    (toB : α → β) (ofB : β → α) (hRetr : ∀ y, ofB (toB y) = y)
    (K : ℕ) {P : α → Prop} (hLen : ∀ y, P y → (encode (toB y)).length ≤ K) :
    { y | P y }.Finite := by
  have hinj : Function.Injective (fun y => encode (toB y)) := by
    intro y₁ y₂ hEq
    have hd1 := hLaw (toB y₁) []; have hd2 := hLaw (toB y₂) []
    simp only [List.append_nil] at hd1 hd2
    have hDec := congrArg (BitCodec.decode (α := β)) hEq; rw [hd1, hd2] at hDec
    exact (hRetr y₁).symm.trans ((congrArg ofB (Prod.mk.inj (Option.some.inj hDec)).1).trans (hRetr y₂))
  exact ((List.finite_length_le Bool K).preimage hinj.injOn).subset hLen

private theorem finite_of_sessG_range {ℓ : ℕ} (q : (SessG ℓ).Domain) {α : Type}
    (toR : α → (SessG ℓ).Range q) (ofR : (SessG ℓ).Range q → α)
    (hRetr : ∀ y, ofR (toR y) = y) (C K : ℕ)
    (hPhi : ∀ r : (SessG ℓ).Range q,
      (encode (⟨q, r⟩ : Σ q' : (SessG ℓ).Domain, (SessG ℓ).Range q')).length ≤
        C + (@encode ((SessG ℓ).Range q) (OracleRangeCodec.codec q) r).length)
    {P : α → Prop} (hLen : ∀ y, P y →
      (@encode ((SessG ℓ).Range q) (OracleRangeCodec.codec q) (toR y)).length ≤ K) :
    { y | P y }.Finite := by
  have hSig := lawful_sessG_sigma ℓ
  have hinj : Function.Injective
      (fun y => encode (⟨q, toR y⟩ : Σ q' : (SessG ℓ).Domain, (SessG ℓ).Range q')) := by
    intro y₁ y₂ hEq
    have hd1 := hSig ⟨q, toR y₁⟩ []; have hd2 := hSig ⟨q, toR y₂⟩ []
    simp only [List.append_nil] at hd1 hd2
    have hDec := congrArg (BitCodec.decode (α := Σ q' : (SessG ℓ).Domain, (SessG ℓ).Range q')) hEq
    rw [hd1, hd2] at hDec
    have hR := eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj (Option.some.inj hDec)).1).2
    exact (hRetr y₁).symm.trans ((congrArg ofR hR).trans (hRetr y₂))
  exact ((List.finite_length_le Bool (C + K)).preimage hinj.injOn).subset fun y hy =>
    (hPhi (toR y)).trans (Nat.add_le_add_left (hLen y hy) C)

theorem hop1ActiveAns_finite {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (AIfW S ℓ w hwWin)}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ g, (@hop1ActiveTag S ℓ w (hwPos hwWin)) g → ∀ x, { y | A g x y }.Finite := by
  obtain ⟨hKi, hCtl, hTr, hCh, hDl, hIj, hCr⟩ := hA
  let qDl : (SessG ℓ).Domain := .inl (.inl (.inr (Party.A, [])))
  let qCr : (SessG ℓ).Domain := .inr Party.A
  have hFinOptB := fun {P : Option Bytes → Prop} (h : ∀ y, P y → (encode y).length ≤ 18 * ℓ + 2 ^ 26) =>
    finite_of_inj_encode_le (lawfulBitCodec_option (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)))
      id id (fun _ => rfl) (18 * ℓ + 2 ^ 26) h
  have hFinRr := fun {P : Option _ → Prop}
      (h : ∀ y, P y → (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ 18 * ℓ + 2 ^ 26) =>
    finite_of_sessG_range (ℓ := ℓ) qDl (Option.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
      (Option.map (recvResultEnc (ℓ := ℓ) (Pt := X25519Pt)))
      (fun y => by cases y with | none => rfl | some r => exact congrArg some (recvResultEnc_recvResultDec r))
      5 (18 * ℓ + 2 ^ 26) (fun r => by
        change (false :: false :: true :: false :: false ::
          @encode ((SessG ℓ).Range qDl) (OracleRangeCodec.codec qDl) r).length ≤ _
        simp only [List.length_cons]; omega) h
  rintro ((_ | (_ | g₀)) | _) hg x
  · exact False.elim hg
  · exact False.elim hg
  · cases g₀ with
    | ki =>
        exact finite_of_inj_encode_le lawful_keyIndResponse
          (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt)) (keyIndRenc (ℓ := ℓ) (Pt := X25519Pt))
          keyIndRenc_keyIndRdec (2 ^ 17) (hKi x)
    | ctl =>
        exact finite_of_inj_encode_le (lawfulBitCodec_option lawfulBitCodec_nat)
          id id (fun _ => rfl) (2 * w + 3) (hCtl x)
    | tr => exact hFinOptB (hTr x)
    | ch => exact hFinOptB (hCh x)
    | dl => exact hFinRr fun y hy => (hDl x y hy).1
    | ij => exact hFinRr fun y hy => (hIj x y hy).1
    | cr =>
        exact finite_of_sessG_range (ℓ := ℓ) qCr id id (fun _ => rfl) 2 (18 * ℓ + 2 ^ 26)
          (fun r => by
            change (true :: false ::
              @encode ((SessG ℓ).Range qCr) (OracleRangeCodec.codec qCr) r).length ≤ _
            simp only [List.length_cons]; omega) (hCr x)
  · exact False.elim hg

theorem hop1ActiveAns_valFitsW {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    (_hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (AIfW S ℓ w hwWin)}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) :
    ∀ g x y, (@hop1ActiveTag S ℓ w (hwPos hwWin)) g → A g x y →
      ValFitsW w (sEncA ℓ)
        ((AIfW S ℓ w hwWin).cod g) y := by
  obtain ⟨hKi, hCtl, hTr, hCh, hDl, hIj, hCr⟩ := hA
  have hCapFit : 18 * ℓ + 2 ^ 26 < 2 ^ w :=
    lt_of_lt_of_le (by have : 18 * 10 ^ 6 + 2 ^ 26 < 2 ^ 64 := (by norm_num); omega)
      (Nat.pow_le_pow_right (by decide) hwWin.1)
  have h17Fit : 2 ^ 17 < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (by decide : 17 < 64) hwWin.1)
  have hOptCap : ∀ {α : Type} [BitCodec α] (v : α),
      (encode (some v)).length ≤ 18 * ℓ + 2 ^ 26 → (encode v).length < 2 ^ w := fun v ho => by
    have hsome : (encode (some v)).length = (encode v).length + 1 := rfl; omega
  rintro ((_ | (_ | g₀)) | _) x y hg hy
  · exact False.elim hg
  · exact False.elim hg
  · cases g₀ with
    | ki =>
        refine keyIndRespLay_valFitsW ℓ w X25519Pt y ?_
        rw [keyIndRespLay_layEnc ℓ X25519Pt y]; exact lt_of_le_of_lt (hKi x y hy) h17Fit
    | ctl =>
        cases y with
        | none => trivial
        | some idx =>
            have hlen := hCtl x (some idx) hy
            have hsome : (encode (some idx)).length = (encode idx).length + 1 := rfl
            exact (fits_iff_encode_nat_le w idx).2 (by omega)
    | tr => cases y with | none => trivial | some v => exact hOptCap v (hTr x (some v) hy)
    | ch => cases y with | none => trivial | some v => exact hOptCap v (hCh x (some v) hy)
    | dl => exact optRecvResult_valFitsW y (hDl x y hy).2 (lt_of_le_of_lt (hDl x y hy).1 hCapFit)
    | ij => exact optRecvResult_valFitsW y (hIj x y hy).2 (lt_of_le_of_lt (hIj x y hy).1 hCapFit)
    | cr => cases y with | none => trivial | some v => exact hOptCap v (hCr x (some v) hy)
  · exact False.elim hg

private theorem hop1ExtraTbl_eq_atomicEncodeSessionRecordTbl (ℓ w : ℕ) :
    hop1ExtraTbl ℓ X25519Pt w = atomicEncodeSessionRecordTbl ℓ X25519Pt w := by
  funext o; unfold hop1ExtraTbl; split_ifs with h
  · subst h; rfl
  · cases o <;> simp_all [atomicEncodeSessionRecordTbl]

theorem hop1EMF_opTableOKSize (ℓ w : ℕ) (hwWin : RAMWordWindow w) :
    OpTableOKSize (hop1EMF ℓ w).opX (fun _ => True) 1600 1600 (compSz ℓ X25519Pt w) := by
  have hw64 := hwWin.1; have h15 : 15 ≤ w := by omega
  let X1600 := fun o v => 1600 * (AtO ℓ).cost o + 1600 * compSz ℓ X25519Pt w o v
  let Lcap := max 4221 (4 * ((9 * compOpSizeCap + 1) / 64) + 14)
  let Wcap : AtomicPureOp → ℕ := fun o => 88 + 770 * (AtO ℓ).cost o
  have hMF : TblBnd (compMFTbl ℓ X25519Pt w) X1600 7 Lcap w Wcap :=
    (compMFTbl_bnd ℓ X25519Pt w hw64 h15 le_rfl).mono
      (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_left _ _) (fun _ => le_rfl)
  have hLit : TblBnd (atomicLitTbl ℓ X25519Pt w compOpSizeCap) X1600 7 Lcap w Wcap :=
    (atomicLitTbl_tblBnd ℓ X25519Pt w compOpSizeCap hw64 h15 (compSz ℓ X25519Pt w)).mono
      (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_right _ _)
      (fun _ => by dsimp only [Wcap]; omega)
  have hEx : TblBnd (hop1ExtraTbl ℓ X25519Pt w) X1600 7 Lcap w Wcap := by
    rw [hop1ExtraTbl_eq_atomicEncodeSessionRecordTbl ℓ w]
    exact (atomicEncodeSessionRecordTbl_bnd0 ℓ X25519Pt w h15 le_rfl
      (compSz ℓ X25519Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_left _ _) (fun _ => Nat.zero_le _)
  have hComb := withInlineE_opTableOKSize (P := fun _ => True) (loopBase (AtO ℓ))
    (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)) (fun _ _ _ => Nat.zero_le _)
    (TblBnd.orElse (TblBnd.orElse hMF hLit) hEx)
  intro o _ x; exact hComb o (Or.inr trivial) x

end ActiveAndOpTable

/-! ## §2. 5-Stage `SimplePipeline` Instantiation (`cliHop1Pipeline`) -/

section PipelineInst

@[expose] def IsPureLeftOp (ℓ : ℕ) : (E2EO ℓ).Op → Prop
  | .inl .spqrStateSplit => False
  | .inl _ => True
  | .inr _ => False

private theorem cast_inj_eq {α β : Type} (h : α = β) {u v : α} (huv : cast h u = cast h v) : u = v := by
  cases h; exact huv

private noncomputable def cliHop1Pipeline (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) : SimplePipeline where
  S₁ := e2eSig ℓ
  S₂ := AtS ℓ
  O₁ := E2EO ℓ
  O₂ := AtO ℓ
  O₃ := ReductionDsl.atomicCurveCheckOps ℓ x25519DecT x25519EncT
  ι := _
  T := unifSpec + BhG S ℓ
  ι' := _
  To := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)
  I₁ := E2EI S ℓ
  I₂ := e2eBhAdapterIface S ℓ X25519Pt
  H := adapterOpsHom ℓ x25519DecT x25519EncT
  HI := adapterIfaceHom S ℓ X25519Pt
  PLeft := IsPureLeftOp ℓ
  fLeftOp := fun o ho => match o, ho with | .inl p, _ => ιPureOp p | .inr _, ho => False.elim ho
  hLeftOp := fun o ho => by
    rcases o with p | _
    · cases p <;> first | exact False.elim ho | rfl
    · exact False.elim ho
  ofDen := fun b y => cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y
  ofDen_toDen := fun b x => cast_toVal_ιSort ℓ X25519Pt (.base b) x
  toDen_ofDen := fun b y => cast_inj_eq (mapTy_ιSort_denote ℓ X25519Pt (.base b))
    (cast_toVal_ιSort ℓ X25519Pt (.base b) (cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y))
  fS := atomicSampFn ℓ X25519Pt w hw0
  Emb := modelE ℓ X25519Pt (BhG S ℓ)
  tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
  stbl := noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
  Rt := adapterRest ℓ X25519Pt (BhG S ℓ)
  hTblNone := fun o ho => by rcases o with _ | _ <;> [rfl; exact nomatch ho]
  hPostInl := fun c => (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled
    (tblPostOps_of_opFree fun o e he => by
      rcases o with _ | o₂
      · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
      · cases o₂ <;> cases he <;> rfl)
    (fun o hNone => by
      rcases o with _ | o₂
      · trivial
      · cases o₂ <;> simp [modelAdapterTbl, adapterTbl, curveTbl, OpQTbl.sum] at hNone) _)

@[expose] def e2eEnc (ℓ : ℕ) (b₀ : (e2eSig ℓ).Base) (v : (e2eSig ℓ).den b₀) : List Bool :=
  (sEncA ℓ) (ιSort b₀) (toDen ℓ X25519Pt b₀ v)

@[expose] def ofAtomicVal (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ))
    (y : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t).denote) : t.denote :=
  cast (mapTy_ιSort_denote ℓ Pt t) y

private theorem toAtomicVal_ofAtomicVal (ℓ : ℕ) (t : Ty (e2eSig ℓ))
    (y : (mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort t).denote) :
    toAtomicVal ℓ X25519Pt t (ofAtomicVal ℓ X25519Pt t y) = y :=
  cast_inj_eq (mapTy_ιSort_denote ℓ X25519Pt t)
    (cast_toVal_ιSort ℓ X25519Pt t (ofAtomicVal ℓ X25519Pt t y))

private theorem ty_io_toAtomicVal (ℓ : ℕ) :
    ∀ (t : Ty (e2eSig ℓ)) (x : t.denote),
      (mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort t).io
        (toAtomicVal ℓ X25519Pt t x) = t.io x
  | .base b₀, _ => by cases b₀ <;> rfl
  | .unit, _ | .bool, _ | .nat, _ | .tbl _, _ | .opt _, none => rfl
  | .opt t, some a => congrArg (1 + ·) (ty_io_toAtomicVal ℓ t a)
  | .prod t u, (a, b) =>
      congrArg₂ (fun x y => 1 + x + y) (ty_io_toAtomicVal ℓ t a) (ty_io_toAtomicVal ℓ u b)
  | .sum t _, .inl a => congrArg (1 + ·) (ty_io_toAtomicVal ℓ t a)
  | .sum _ u, .inr b => congrArg (1 + ·) (ty_io_toAtomicVal ℓ u b)
  | .list t, xs => by
      dsimp only [mapTy, toAtomicVal, toVal, Ty.io]; rw [List.map_map]
      exact congrArg (fun l => 1 + l.sum) (List.map_congr_left fun a _ => ty_io_toAtomicVal ℓ t a)

private theorem ty_io_castDen {S₀ : Sig} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (x : t₁.denote) :
    t₂.io (castDen h x) = t₁.io x := by cases h; rfl

private theorem pureOp_ioW_eq (ℓ : ℕ) (p : E2EPureOp) (x : ((e2ePureOps ℓ).dom p).denote) :
    (AtO ℓ).ioW (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
    (e2ePureOps ℓ).ioW p x := by
  let x' := castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)
  change ((AtO ℓ).dom (ιPureOp p)).io x' +
      ((AtO ℓ).cod (ιPureOp p)).io ((AtO ℓ).eval (ιPureOp p) x') = _
  rw [pureOp_eval_eq ℓ X25519Pt p x]; dsimp only [x']
  rw [ty_io_castDen, ty_io_toAtomicVal, ty_io_castDen, ty_io_toAtomicVal]; rfl

private theorem pipeline_hIoW (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (o : (cliHop1Pipeline S ℓ w hw0).O₁.Op) (ho : (cliHop1Pipeline S ℓ w hw0).PLeft o)
    (x : ((cliHop1Pipeline S ℓ w hw0).O₁.dom o).denote) :
    (cliHop1Pipeline S ℓ w hw0).O₂.ioW ((cliHop1Pipeline S ℓ w hw0).fLeftOp o ho)
      (castDen ((cliHop1Pipeline S ℓ w hw0).leftOp_dom_eq o ho)
        (toVal (cliHop1Pipeline S ℓ w hw0).H.fSort (cliHop1Pipeline S ℓ w hw0).H.toDen _ x)) =
    (cliHop1Pipeline S ℓ w hw0).O₁.ioW o x := by
  rcases o with p | _
  · exact pureOp_ioW_eq ℓ p x
  · exact False.elim ho

@[expose] def e2eOpWeight (ℓ w : ℕ) :
    (o : (E2EO ℓ).Op) →
      ((E2EO ℓ).dom o).denote → ℕ
  | .inl p, x =>
      let x' := castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)
      1600 * (AtO ℓ).cost (ιPureOp p) +
        1600 * compSz ℓ X25519Pt w (ιPureOp p) x'
  | .inr _, _ => 0

private theorem pipeline_hOpW (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (wq : ∀ g : (AIf S ℓ w hw0).Tag, ((AIf S ℓ w hw0).dom g).denote → ℕ)
    (o : (cliHop1Pipeline S ℓ w hw0).O₁.Op) (ho : (cliHop1Pipeline S ℓ w hw0).PLeft o)
    (x : ((cliHop1Pipeline S ℓ w hw0).O₁.dom o).denote) :
    (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq).f
      ((cliHop1Pipeline S ℓ w hw0).fLeftOp o ho)
      (castDen ((cliHop1Pipeline S ℓ w hw0).leftOp_dom_eq o ho)
        (toVal (cliHop1Pipeline S ℓ w hw0).H.fSort (cliHop1Pipeline S ℓ w hw0).H.toDen _ x)) =
    e2eOpWeight ℓ w o x := by
  rcases o with _ | _ <;> [rfl; exact False.elim ho]

private theorem pSat_handle_eq_lift (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).handle =
      (cliHop1Pipeline S ℓ w hw0).liftComp
        (HProg S ℓ b qStart).handle := by
  have hAt : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (HProg S ℓ b qStart).handle := by
    dsimp only [cliAdapterHop1Atomic, mapCostedReduction]; exact castCompCtx_eq_self _ _ _
  change (cliHop1Pipeline S ℓ w hw0).liftMidComp
      (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle = _
  rw [hAt]; rfl

private theorem simpleComp_cliAdapterHop1Prog (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := HProg S ℓ b qStart
    SimpleComp R.init ∧ SimpleComp R.handle ∧ SimpleComp R.finish := by
  refine ⟨trivial, ?_, trivial⟩
  simp only [cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
    cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
    adapterCrArm, cliQuery, SimpleComp, and_self]

private theorem castDen_toAtomicVal_eq {ℓ : ℕ} {t₁ : Ty (e2eSig ℓ)} {t₂ : Ty (AtS ℓ)}
    (ht : mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort t₁ = t₂)
    (hD : t₂.denote = t₁.denote) (x : t₁.denote) :
    cast hD (castDen ht (toAtomicVal ℓ X25519Pt t₁ x)) = x := by
  cases ht; rw [show hD = mapTy_ιSort_denote ℓ X25519Pt t₁ from Subsingleton.elim _ _]
  exact cast_toVal_ιSort ℓ X25519Pt t₁ x

private def toAtTag : E2EAdapterTag → _root_.ReductionDsl.E2EAdapterTag
  | .ki => .ki | .ctl => .ctl | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

private def implDlProbe (S : Setup) (ℓ : ℕ) :
    QueryImpl (unifSpec + CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512)) Option
  | .inr (.inr (_, .inl (.inl (.inr _)))) => some none
  | _ => none

private def atCodRank {ℓ : ℕ} : Ty (AtS ℓ) → ℕ
  | .sum _ _ => 0 | .opt .nat => 1 | .opt (.base (.bytes _)) => 2
  | .opt (.sum _ _) => 3 | .opt (.base .ghostSt) => 4 | _ => 5

private def atDomRank {ℓ : ℕ} : Ty (AtS ℓ) → ℕ
  | .prod .nat (.prod .bool (.prod (.base .plain) (.opt _))) => 1
  | .prod .nat (.prod .bool (.prod (.base .plain) (.prod _ _))) => 2
  | _ => 0

private theorem adapterIfaceHom_fTag_eq (S : Setup) (ℓ : ℕ) (g : E2EAdapterTag) :
    (adapterIfaceHom S ℓ X25519Pt).fTag g = toAtTag g := by
  have hd := congrArg atDomRank ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g)
  have hc := congrArg atCodRank ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g)
  cases g with
  | ki | ctl | cr =>
      cases h : (adapterIfaceHom S ℓ X25519Pt).fTag _ <;>
        (rw [h] at hc; first | rfl | exact nomatch hc)
  | tr | ch =>
      cases h : (adapterIfaceHom S ℓ X25519Pt).fTag _ <;>
        (rw [h] at hd; first | rfl | exact nomatch hd)
  | dl | ij =>
      have hProbe : ∀ (g₀ : E2EAdapterTag) (g₁ : _root_.ReductionDsl.E2EAdapterTag),
          (adapterIfaceHom S ℓ X25519Pt).fTag g₀ = g₁ →
          (g₀ = .ij ∧ g₁ = .dl) ∨ (g₀ = .dl ∧ g₁ = .ij) →
          ((E2EI S ℓ).dom g₀).denote → False := by
        intro g₀ g₁ hEq hPair x₀
        have hq := congrArg (fun oa => (simulateQ (implDlProbe S ℓ) oa).isSome)
          ((adapterIfaceHom S ℓ X25519Pt).query_eq g₀ x₀)
        generalize (adapterIfaceHom S ℓ X25519Pt).qDom_eq g₀ = hd' at hq
        generalize (adapterIfaceHom S ℓ X25519Pt).qCod_eq g₀ = hc' at hq
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (revert hd' hc' hq; rw [hEq]; intro hd' _ hq
           rw [show hd' = rfl from Subsingleton.elim _ _] at hq
           dsimp only [e2eBhAdapterIface, _root_.ReductionDsl.e2eAdapterIface, e2eAdapterIface] at hq
           simp only [simulateQ_map, simulateQ_query, implDlProbe] at hq; exact nomatch hq)
      cases h : (adapterIfaceHom S ℓ X25519Pt).fTag _
      case dl => first | rfl | exact False.elim (hProbe .ij .dl h (.inl ⟨rfl, rfl⟩) (0, false, []))
      case ij => first | rfl | exact False.elim (hProbe .dl .ij h (.inr ⟨rfl, rfl⟩) (0, false, []))
      all_goals rw [h] at hc; exact nomatch hc

private theorem eq_cast_symm_of_cast_eq {α β : Type} (h : α = β) {u : α} {v : β}
    (huv : cast h u = v) : u = cast h.symm v := by cases h; exact huv

section PipelinePull
variable (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
local notation "PIF" => adapterCompileIfaceR S ℓ w hw0
local notation "EIF" => e2eAdapterIface S ℓ BHDRCtlQuery.startDR
local notation "PPL" => cliHop1Pipeline S ℓ w hw0

private noncomputable def hop1E2EAns (A : AnsPred PIF) : AnsPred EIF := (PPL).pullAns A

private noncomputable def hop1E2EQDom (Q : ∀ g : (PIF).Tag, ((PIF).dom g).denote → Prop)
    (g : E2EAdapterTag) (x : ((EIF).dom g).denote) : Prop := (PPL).pullQDom Q g x

private noncomputable def hop1E2ESiteD (wq : ∀ g : (PIF).Tag, ((PIF).dom g).denote → ℕ) :
    SiteD (E2EO ℓ) EIF :=
  (PPL).pullSiteD (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq) (e2eOpWeight ℓ w)

private theorem hop1_pull_arg_eq (g : E2EAdapterTag) (g' : _root_.ReductionDsl.E2EAdapterTag)
    (hTag : (adapterIfaceHom S ℓ X25519Pt).fTag g = g') :
    (PPL).toCompTag g = .inl (.inr (.inr g')) :=
  congrArg (fun t => (Sum.inl (Sum.inr (Sum.inr t)) : (PIF).Tag)) hTag

private theorem hop1E2EAns_iff (A : AnsPred PIF)
    (g : E2EAdapterTag) (g' : _root_.ReductionDsl.E2EAdapterTag)
    (hTag : (adapterIfaceHom S ℓ X25519Pt).fTag g = g')
    (hDom : ((PIF).dom (.inl (.inr (.inr g')))).denote = ((EIF).dom g).denote)
    (hCod : ((PIF).cod (.inl (.inr (.inr g')))).denote = ((EIF).cod g).denote)
    (x : ((EIF).dom g).denote) (y : ((EIF).cod g).denote) :
    hop1E2EAns S ℓ w hw0 A g x y ↔ A (.inl (.inr (.inr g'))) (cast hDom.symm x) (cast hCod.symm y) := by
  dsimp only [hop1E2EAns, SimplePipeline.pullAns]
  generalize (PPL).toCompTag_dom_eq g = hd; generalize (PPL).toCompTag_cod_eq g = hc
  revert hd hc; rw [hop1_pull_arg_eq S ℓ w hw0 g g' hTag]; intro hd hc
  exact iff_of_eq (congrArg₂ (A (.inl (.inr (.inr g'))))
    (eq_cast_symm_of_cast_eq hDom (castDen_toAtomicVal_eq hd hDom x))
    (eq_cast_symm_of_cast_eq hCod (castDen_toAtomicVal_eq hc hCod y)))

private theorem hop1E2EQDom_iff (Q : ∀ g : (PIF).Tag, ((PIF).dom g).denote → Prop)
    (g : E2EAdapterTag) (g' : _root_.ReductionDsl.E2EAdapterTag)
    (hTag : (adapterIfaceHom S ℓ X25519Pt).fTag g = g')
    (hDom : ((PIF).dom (.inl (.inr (.inr g')))).denote = ((EIF).dom g).denote)
    (x : ((EIF).dom g).denote) :
    hop1E2EQDom S ℓ w hw0 Q g x ↔ Q (.inl (.inr (.inr g'))) (cast hDom.symm x) := by
  dsimp only [hop1E2EQDom, SimplePipeline.pullQDom]
  generalize (PPL).toCompTag_dom_eq g = hd; revert hd; rw [hop1_pull_arg_eq S ℓ w hw0 g g' hTag]; intro hd
  exact iff_of_eq (congrArg (Q (.inl (.inr (.inr g'))))
    (eq_cast_symm_of_cast_eq hDom (castDen_toAtomicVal_eq hd hDom x)))

private theorem hop1E2ESiteD_q_eq (wq : ∀ g : (PIF).Tag, ((PIF).dom g).denote → ℕ)
    (g : E2EAdapterTag) (g' : _root_.ReductionDsl.E2EAdapterTag)
    (hTag : (adapterIfaceHom S ℓ X25519Pt).fTag g = g')
    (hDom : ((PIF).dom (.inl (.inr (.inr g')))).denote = ((EIF).dom g).denote)
    (x : ((EIF).dom g).denote) :
    (hop1E2ESiteD S ℓ w hw0 wq).q g x = wq (.inl (.inr (.inr g'))) (cast hDom.symm x) := by
  dsimp only [hop1E2ESiteD, SimplePipeline.pullSiteD]
  generalize (PPL).toCompTag_dom_eq g = hd; revert hd; rw [hop1_pull_arg_eq S ℓ w hw0 g g' hTag]; intro hd
  exact congrArg (wq (.inl (.inr (.inr g'))))
    (eq_cast_symm_of_cast_eq hDom (castDen_toAtomicVal_eq hd hDom x))

end PipelinePull

private def clampSatGq {S : Setup} {ℓ : ℕ} (w : ℕ) : (BhCliGA S ℓ).Domain → (BhCliGA S ℓ).Domain
  | .inl q => .inl q
  | .inr ⟨i, sq⟩ => .inr ⟨min i (2 ^ (w - 2)), sq⟩

private theorem qenc_sat_eq_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (SatC S ℓ w).qenc gq =
      toAtomicVal ℓ X25519Pt (E2EC S ℓ).Q
        ((E2EC S ℓ).qenc (clampSatGq w gq)) := by
  have hsat : (SatC S ℓ w).qenc gq =
      (e2eBhAdapterCodec S ℓ X25519Pt).qenc (clampSatGq w gq) := by cases gq <;> rfl
  have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (clampSatGq w gq)
  rw [show (adapterCodecHom S ℓ X25519Pt).Q_eq = rfl from Subsingleton.elim _ _] at h0
  exact hsat.trans h0

private theorem rdec_sat_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (E2EC S ℓ).R.denote) :
    (SatC S ℓ w).rdec gq
      (toAtomicVal ℓ X25519Pt (E2EC S ℓ).R r) =
    (E2EC S ℓ).rdec gq r := by
  have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq gq r
  rwa [show (adapterCodecHom S ℓ X25519Pt).R_eq = rfl from Subsingleton.elim _ _] at h0

end PipelineInst

private abbrev ofSt (S : Setup) (ℓ : ℕ) := ofAtomicVal ℓ X25519Pt (CliSt S ℓ)

/-! ## §3. Width Headroom, Reachable State, Codec Bounds, & Unified Op Specs -/

section WidthAndOps

private theorem two_pow_eq_1048576_mul {w : ℕ} (hw : 64 ≤ w) :
    2 ^ w = 1048576 * 2 ^ (w - 20) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  conv_lhs => rw [show w = 20 + (w - 20) by omega, Nat.pow_add, h20]

private theorem encode_bytes_length (bs : Bytes) : (encode bs).length = 9 * bs.length + 1 := by
  rw [encode_eq_fl, List.length_append, fl_length, List.length_singleton]

private theorem encode_pbytes_length (pb : SignalPqxdh.Bytes) :
    (encode pb).length = 9 * pb.length + 1 := bytes_encode_length pb

private theorem lt_two_pow_natToBits_len : ∀ m : ℕ, m < 2 ^ (natToBits m).length := fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      cases m with
      | zero => simp [natToBits]
      | succ l =>
          have ih0 := ih ((l + 1) / 2) (Nat.div_lt_self (Nat.succ_pos l) (by decide))
          unfold natToBits; simp only [List.length_cons, Nat.pow_succ]; omega

private theorem bits_le_natToBits_succ (k : ℕ) : bits k ≤ (natToBits k).length + 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [bits, natToBits]
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 (lt_two_pow_natToBits_len k)
    unfold bits; omega

private theorem encode_nat_len_formula (k : ℕ) :
    (encode k).length = 2 * (natToBits k).length + 2 := by
  have hRaw : ∀ bs : List Bool, (encodeRawBits bs).length = 2 * bs.length + 2 := fun bs => by
    induction bs with
    | nil => rfl
    | cons _ _ ih =>
        simp only [encodeRawBits, List.flatMap_cons, List.cons_append, List.nil_append,
          List.length_cons] at ih ⊢; omega
  exact hRaw (natToBits k)

private theorem natToBits_len_le_of_lt_pow : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by have : m = 0 := (by omega); subst this; simp [natToBits]
  | _ + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, hm => by
      unfold natToBits; simp only [List.length_cons]; rw [Nat.pow_succ] at hm
      exact Nat.succ_le_succ (natToBits_len_le_of_lt_pow k ((n + 1) / 2) (by omega))

private theorem encode_nat_len_le_of_lt_190 {i : ℕ} (hi : i < 2 ^ 190) :
    (encode i).length ≤ 382 := by
  have := natToBits_len_le_of_lt_pow 190 i hi; have := encode_nat_len_formula i; omega

private theorem bits_lt_256_of_lt_two_pow_192 {k : ℕ} (hk : k < 2 ^ 192) : bits k / 256 = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [bits]
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 hk; unfold bits; omega

private theorem three_mul_nat_io_le_encode (k : ℕ) :
    3 * (bits k / 256 + 1) ≤ (encode k).length + 1 := by
  have hb := bits_le_natToBits_succ k; have he := encode_nat_len_formula k
  generalize (natToBits k).length = L at hb he; omega

private theorem mks_io_three_mul_le :
    ∀ mks : List MessageKeyGenerator,
      1 ≤ (encode mks).length ∧
      3 * (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum ≤ (encode mks).length
  | [] => by simp [encode_list_nil]
  | mk :: mks => by
      obtain ⟨_, ih⟩ := mks_io_three_mul_le mks
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        encode_messageKey_eq, List.length_append, List.length_append, fl_length, List.length_singleton,
        show (encode mk.counter).length = 32 from rfl]
      simp only [List.map_cons, List.sum_cons]; omega

private theorem encode_opt_len_pos {α : Type} [BitCodec α] (o : Option α) :
    1 ≤ (encode o).length := by
  cases o <;> [exact Nat.le_refl 1; exact Nat.succ_le_succ (Nat.zero_le _)]

private theorem rcs_io_and_count_le :
    ∀ rcs : List ReceiverChain,
      258 * rcs.length ≤ (encode rcs).length ∧
      3 * (rcs.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
        (encode rcs).length
  | [] => by simp [encode_list_nil]
  | rc :: rcs => by
      obtain ⟨ihC, ihS⟩ := rcs_io_and_count_le rcs
      obtain ⟨hmk1, hmk3⟩ := mks_io_three_mul_le rc.messageKeys
      have hck1 := encode_opt_len_pos rc.chainKey
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem ces_io_three_mul_le :
    ∀ ces : List ℕ, 3 * (ces.map fun e => bits e / 256 + 1).sum ≤ (encode ces).length
  | [] => by simp [encode_list_nil]
  | e :: ces => by
      have ih := ces_io_three_mul_le ces; have he := three_mul_nat_io_le_encode e
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]
      simp only [List.map_cons, List.sum_cons]; omega

private theorem ghostStIo_three_mul_le (g : GhostState Bytes) :
    3 * ghostStIo g ≤ (encode g).length + 60 := by
  have hrcs := (rcs_io_and_count_le g.session.receiverChains).2
  have hces := ces_io_three_mul_le g.chainEpochs
  have hep := three_mul_nat_io_le_encode g.epoch
  have henc := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append, List.length_singleton, fl_length,
    show (encode g.session.localIdentity).length = 256 from
      encode_pk_len g.session.localIdentity.publicKey] at henc
  unfold ghostStIo; omega

private theorem encode_zip_srks_ces_le :
    ∀ (rcs : List ReceiverChain) (ces : List ℕ),
      (encode ((rcs.map (·.senderRatchetKey)).zip ces)).length ≤
        (encode rcs).length + (encode ces).length
  | [], _ => by
      simp only [List.map_nil, List.zip_nil_left, encode_list_nil, List.length_singleton]
      have : 1 ≤ (encode ([] : List ReceiverChain)).length := by simp [encode_list_nil]
      omega
  | _, [] => by
      simp only [List.zip_nil_right, encode_list_nil, List.length_singleton]
      have : 1 ≤ (encode ([] : List ℕ)).length := by simp [encode_list_nil]
      omega
  | rc :: rcs, e :: ces => by
      have ih := encode_zip_srks_ces_le rcs ces
      have hck1 := encode_opt_len_pos rc.chainKey
      have hmk1 := (mks_io_three_mul_le rc.messageKeys).1
      simp only [List.map_cons, List.zip_cons_cons]
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        show (encode (rc.senderRatchetKey, e)).length = 256 + (encode e).length by
          change (encode rc.senderRatchetKey ++ encode e).length = _
          rw [List.length_append, encode_pk_len],
        encode_list_cons (x := rc), encode_list_cons (x := e)]
      simp only [List.length_append, List.length_singleton]
      rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]; omega

private theorem zip_chains_io_le :
    ∀ (rcs : List ReceiverChain) (ces : List ℕ),
      (((rcs.map (·.senderRatchetKey)).zip ces).map fun p => 3 + bits p.2 / 256).sum ≤
        3 * rcs.length + (ces.map fun e => bits e / 256 + 1).sum
  | [], _ | _, [] => by simp
  | rc :: rcs, e :: ces => by
      have ih := zip_chains_io_le rcs ces
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons]; omega

private theorem e2eEncodeSessionRecord_bounds {ℓ : ℕ} {Pt : Type}
    (inp : ((_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote ×
      (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt := Pt)).denote) × GhostState Bytes) :
    (encode (e2eEncodeSessionRecord inp)).length ≤ (encode inp.2).length + 6912002 ∧
    3 * binStIo (e2eEncodeSessionRecord inp) ≤ (encode inp.2).length + 72030 := by
  rcases inp with ⟨⟨rA, rB, bR, hdr⟩, g⟩
  let bs := e2eEncodeSessionRecord ((rA, (rB, (bR, hdr))), g)
  have hp_len : (encode bs.party).length = 1 := by cases bs.party <;> rfl
  have hby_take : bs.bytes.length ≤ 32 * 24000 := List.length_take_le _ _
  have hzip := encode_zip_srks_ces_le g.session.receiverChains g.chainEpochs
  have hzipIo := zip_chains_io_le g.session.receiverChains g.chainEpochs
  have hrcs := (rcs_io_and_count_le g.session.receiverChains).1
  have hces := ces_io_three_mul_le g.chainEpochs; have hep := three_mul_nat_io_le_encode g.epoch
  have hgh := congrArg List.length (encode_ghostState_eq g); simp only [List.length_append] at hgh
  have hbs_enc : (encode bs).length =
      (encode bs.party).length + ((encode bs.bytes).length +
        ((encode bs.epochs.epoch).length + (encode bs.epochs.chains).length)) := by
    change (encode bs.party ++ (encode bs.bytes ++
      (encode bs.epochs.epoch ++ encode bs.epochs.chains))).length = _
    simp only [List.length_append]
  have hepoch : bs.epochs.epoch = g.epoch := rfl
  have hchains : bs.epochs.chains = (g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs := rfl
  refine ⟨?_, ?_⟩
  · change (encode bs).length ≤ (encode g).length + 6912002
    rw [hbs_enc, hp_len, encode_bytes_length bs.bytes, hepoch, hchains]; omega
  · change 3 * binStIo bs ≤ (encode g).length + 72030
    unfold binStIo; rw [hepoch, hchains]; omega

@[expose] def Hop1WidthCore (w ℓ qep n bq qStart qDR : ℕ) : Prop :=
  qStart ≤ 2 ^ (w - 2) ∧ bq + qStart + qDR + 1 < 2 ^ w ∧ sessionIOBound ℓ qep n < 2 ^ (w - 20)

theorem hop1WidthCore_of_ramWidthOK {w c_exec bq qStart qDR ℓ qep n : ℕ}
    (hwWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * ramTime c_exec (bq + qStart + qDR) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    Hop1WidthCore w ℓ qep n bq qStart qDR := by
  let nIO := sessionIOBound ℓ qep n; have hw64 := hwWin.1
  let T := 16 * ramTime c_exec (bq + qStart + qDR) nIO
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
      (Nat.lt_of_succ_le hW)
  have hT_ge : 16384 * ((bq + qStart + qDR + 1) * (nIO + 1)) ≤ T := by
    dsimp only [T, ramTime, ramTimeK, ramQueryIOK, ramTime0]; omega
  have hProd : 1064960 * ((bq + qStart + qDR + 1) * (nIO + 1)) < 2 ^ w :=
    lt_of_le_of_lt ((by omega : _ ≤ (16384 * ((bq + qStart + qDR + 1) * (nIO + 1))) * 65).trans
      (Nat.mul_le_mul (by omega) (by omega))) hlt
  have h1_r : bq + qStart + qDR + 1 ≤ (bq + qStart + qDR + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h1_l : nIO + 1 ≤ (bq + qStart + qDR + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hqSub2 : qStart ≤ 2 ^ (w - 2) := by
    have hpow2 : 2 ^ w = 4 * 2 ^ (w - 2) := by
      conv_lhs => rw [show w = 2 + (w - 2) by omega, Nat.pow_add]
    generalize 2 ^ (w - 2) = P2 at hpow2; omega
  have hnIO_sub20 : nIO < 2 ^ (w - 20) := by
    have hpow20 := two_pow_eq_1048576_mul hw64
    have h2 : 1048576 * (nIO + 1) ≤ 1064960 * ((bq + qStart + qDR + 1) * (nIO + 1)) :=
      (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_le_mul_left _ h1_l)
    generalize 2 ^ (w - 20) = P20 at hpow20; omega
  exact ⟨hqSub2, by omega, hnIO_sub20⟩

private theorem hop1WidthCore_bounds {w ℓ qep n bq qStart qDR : ℕ}
    (hwWin : RAMWordWindow w) (hWC : Hop1WidthCore w ℓ qep n bq qStart qDR) :
    let nIO := sessionIOBound ℓ qep n
    qStart ≤ 2 ^ (w - 2) ∧ Fits w nIO ∧ bq + qStart + qDR + 1 < 2 ^ w ∧
    n ≤ nIO ∧ 2 ^ 28 ≤ nIO ∧ nIO < 2 ^ (w - 20) ∧
    (∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1))) ∧
    (∀ L, L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1)) := by
  intro nIO; obtain ⟨hqSub2, hqTotFit, hnIO_sub20⟩ := hWC
  have hpow20 := two_pow_eq_1048576_mul hwWin.1
  have hn_le_nIO : n ≤ nIO := by dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound; omega
  have h28_le_nIO : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    generalize (2 : ℕ) ^ 28 = P28; generalize (2 : ℕ) ^ 23 = P23; omega
  have hnIOFit : Fits w nIO := by show nIO < 2 ^ w; generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20; omega
  refine ⟨hqSub2, hnIOFit, hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, ?_, ?_⟩
  · intro io hio; show opFitsK * w * (io + 1) < 2 ^ w
    have h1 : io + 1 ≤ 3 * (nIO + 1) := by generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hio; omega
    have h2 : opFitsK * w ≤ 3072 := by unfold opFitsK; have := hwWin.2; omega
    have h3 := Nat.mul_le_mul h2 h1
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20; omega
  · intro L hL; show 9 * L + 1 < 2 ^ w
    have h1 : 9 * L + 1 ≤ 27 * (nIO + 1) := by generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hL; omega
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20; omega

private theorem fits_of_lt_64 {w k : ℕ} (hwWin : RAMWordWindow w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)

@[expose] def HdrBytesBounded (K : ℕ) {ℓ : ℕ} (h : (hdrT (ℓ := ℓ)).denote) : Prop :=
  h.1.length ≤ K ∧ h.2.1.length ≤ K ∧ h.2.2.2.2.2.length ≤ K

@[expose] def BundleBytesBounded (K : ℕ) {ℓ : ℕ} (bnd : (bundleT (ℓ := ℓ)).denote) : Prop :=
  bnd.1.length ≤ K ∧ bnd.2.2.1.length ≤ K ∧ bnd.2.2.2.1.length ≤ K ∧
  (∀ p, bnd.2.2.2.2.1 = some p → p.2.length ≤ K) ∧
  bnd.2.2.2.2.2.2.1.length ≤ K ∧ bnd.2.2.2.2.2.2.2.length ≤ K

@[expose] def DrvBytesBounded (w : ℕ) {S : Setup} {ℓ : ℕ} (d : (drvMirrorTy S ℓ).denote) : Prop :=
  (∀ e ∈ d.1, e.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.1, e.2.1.length ≤ 15000 ∧ e.2.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.1, e.2.length ≤ 15000) ∧
  (∀ e ∈ d.2.2.2, BundleBytesBounded (2 ^ (w - 20)) e.2.1 ∧ HdrBytesBounded 15000 e.2.2)

@[expose] def InstTblBytesBounded (w : ℕ) {ℓ : ℕ} (m : ℕ → Option (adapterInstMetaT (ℓ := ℓ)).denote) : Prop :=
  ∀ i, Fits w i → ∀ inst, m i = some inst → HdrBytesBounded 15000 inst.1.2.2.2

abbrev hop1SatStateTy (S : Setup) (ℓ : ℕ) : Ty (AtS ℓ) :=
  mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort (CliSt S ℓ)

theorem pSat_σ_eq (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ = hop1SatStateTy S ℓ := rfl

@[expose] def Hop1ReachState (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ)
    (s : (hop1SatStateTy S ℓ).denote) : Prop :=
  let s₀ := ofAtomicVal ℓ X25519Pt (CliSt S ℓ) s
  ValFitsW w (sEncA ℓ) (hop1SatStateTy S ℓ) s ∧
  DrvMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
  DrvBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
  InstTblBytesBounded w (ℓ := ℓ) s₀.1

private theorem hop1ReachState_iff_e2e (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (s : (hop1SatStateTy S ℓ).denote) :
    Hop1ReachState S ℓ b w s ↔
      let s₀ := ofSt S ℓ s
      ValFitsW w (e2eEnc ℓ) (CliSt S ℓ) s₀ ∧
      DrvMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) s₀.1 := by
  dsimp only [Hop1ReachState]
  have h1 : ValFitsW w (sEncA ℓ) (hop1SatStateTy S ℓ) s ↔
      ValFitsW w (e2eEnc ℓ) (CliSt S ℓ) (ofSt S ℓ s) := by
    conv_lhs => rw [← toAtomicVal_ofAtomicVal ℓ (CliSt S ℓ) s]
    exact (cliHop1Pipeline S ℓ w hw0).valFitsW_toVal_iff (fun _ _ => rfl) (CliSt S ℓ) _
  exact and_congr_left' h1

@[expose] def Hop1Reach (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w)
    (_m : ℕ) (s : (cliAdapterHop1PureSat S ℓ b qStart w hw0).σ.denote) : Prop :=
  Hop1ReachState S ℓ b w (castDen (pSat_σ_eq S ℓ b qStart w hw0) s)

private theorem rho_finish_state_eq_mapEnv (S : Setup) (ℓ : ℕ)
    (s : (hop1SatStateTy S ℓ).denote) (bOut : Bool) :
    (Env.cons s (.cons bOut .nil) : Env [hop1SatStateTy S ℓ, .bool]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort (toDen ℓ X25519Pt)
      (.cons (ofSt S ℓ s) (.cons bOut .nil) :
        Env [CliSt S ℓ, .bool]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ (CliSt S ℓ) s).symm rfl

private theorem rho_handle_state_eq_mapEnv (S : Setup) (ℓ w : ℕ)
    (s : (hop1SatStateTy S ℓ).denote) (gq : (BhCliGA S ℓ).Domain) :
    (Env.cons s (.cons ((SatC S ℓ w).qenc gq) .nil) :
      Env [hop1SatStateTy S ℓ, (SatC S ℓ w).Q]) =
    mapEnv (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort (toDen ℓ X25519Pt)
      (.cons (ofSt S ℓ s)
        (.cons ((E2EC S ℓ).qenc (clampSatGq w gq)) .nil) :
        Env [CliSt S ℓ,
          (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterCodec S ℓ).Q]) :=
  congrArg₂ Env.cons (toAtomicVal_ofAtomicVal ℓ (CliSt S ℓ) s).symm
    (congrArg₂ Env.cons (qenc_sat_eq_toAtomicVal S ℓ w gq) rfl)

private theorem hdr_io_le_of_bounded {ℓ : ℕ} {h : (hdrT (ℓ := ℓ)).denote}
    (hh : HdrBytesBounded 15000 h) : (hdrT (ℓ := ℓ)).io h ≤ 1500 := by
  obtain ⟨_, _, _⟩ := hh
  have hopk : (Ty.opt PU32).io h.2.2.2.1 ≤ 2 := by
    cases h.2.2.2.1 <;> [exact Nat.le_succ 1; exact Nat.le_refl 2]
  dsimp only [hdrT, Ty.io, e2eSig, E2ESort.io] at hopk ⊢; omega

private theorem bundleBytesBounded_of_encode_le {ℓ K : ℕ} (b : SignalPqxdh.PreKeyBundleInput)
    (hLen : (encode b).length ≤ 9 * K + 1) :
    BundleBytesBounded K (bundleV (ℓ := ℓ) b) := by
  have henc : (encode b).length =
      (encode b.ikB).length + (encode b.spkId).length +
      (encode b.spkB).length + (encode b.spkSig).length +
      (encode b.opkB?).length + (encode b.pqspkId).length +
      (encode b.pqspkB).length + (encode b.pqspkSig).length := by
    change (encode b.ikB ++ encode b.spkId ++ encode b.spkB ++
      encode b.spkSig ++ encode b.opkB? ++ encode b.pqspkId ++
      encode b.pqspkB ++ encode b.pqspkSig).length = _
    simp only [List.length_append]
  rw [encode_pbytes_length, encode_pbytes_length, encode_pbytes_length,
    encode_pbytes_length, encode_pbytes_length] at henc
  dsimp only [BundleBytesBounded, bundleV]
  refine ⟨by omega, by omega, by omega, fun p hp => ?_, by omega, by omega⟩
  rw [hp] at henc
  have hopk_len : (encode (some p)).length = 1 + 32 + (9 * p.2.length + 1) := by
    change (true :: (encode p.1 ++ encode p.2)).length = _
    simp only [List.length_cons, List.length_append, show (encode p.1).length = 32 from rfl]
    rw [encode_pbytes_length p.2]; omega
  rw [hopk_len] at henc; omega

private theorem hdrBytesBounded_of_encode_le {ℓ K : ℕ} (h : SignalPqxdh.HandshakeHdr)
    (hLen : (encode h).length ≤ 9 * K + 1) :
    HdrBytesBounded K (hdrV (ℓ := ℓ) h) := by
  have henc : (encode h).length =
      (encode h.ikAPk).length + (encode h.ekAPk).length +
      (encode h.spkId).length + (encode h.opkId?).length +
      (encode h.pqspkId).length + (encode h.kemCt).length := by
    change (encode h.ikAPk ++ encode h.ekAPk ++ encode h.spkId ++
      encode h.opkId? ++ encode h.pqspkId ++ encode h.kemCt).length = _
    simp only [List.length_append]
  rw [encode_pbytes_length, encode_pbytes_length, encode_pbytes_length] at henc
  dsimp only [HdrBytesBounded, hdrV]; exact ⟨by omega, by omega, by omega⟩

private theorem hop1KindMatchDomPred_of_bhAdapterToQ {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w}
    {k : Fin 2} (g₀ : _root_.ReductionDsl.E2EAdapterTag)
    (x : ((AIf S ℓ w hw0).dom (.inl (.inr (.inr g₀)))).denote)
    (hk : bhQueryKind (bhAdapterToQ S ℓ X25519Pt g₀ x) = k)
    (hlen : (encode (bhAdapterToQ S ℓ X25519Pt g₀ x)).length ≤ nIO) :
    hop1KindMatchDomPred S ℓ w nIO hw0 k (.inl (.inr (.inr g₀))) x := by
  have heq : encode (⟨.inl (.inr (.inr g₀)), x⟩ :
      (wireSpec (AIf S ℓ w hw0)).Domain) =
      true :: encode (bhAdapterToQ S ℓ X25519Pt g₀ x) := rfl
  exact ⟨by rw [heq, List.length_cons]; omega, bhAdapterToQ S ℓ X25519Pt g₀ x, hk, heq⟩

private theorem encode_opt_bv512_len_le (r : Option (BitVec 512)) : (encode r).length ≤ 513 := by
  cases r with
  | none => decide
  | some bv => change (true :: encode bv).length ≤ 513; rw [List.length_cons, encode_bitVec_length]

private def cliHop1TightRespBound (S : Setup) (ℓ : ℕ) : (BhCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ => 8 * ℓ + 1024
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23

theorem cliGameAnsBudget_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ)
    (gq : (BhCliGA S ℓ).Domain) :
    cliGameAnsBudget S ℓ qep gq ≤ sessionGameAnsBound ℓ qep n := by
  unfold sessionGameAnsBound sessionAnsSlack
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [cliGameAnsBudget] <;> omega

private def RespBitsLe (S : Setup) (ℓ : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (E2EC S ℓ).R.denote) : Prop :=
  (@encode ((BhCliGA S ℓ).Range gq) (OracleRangeCodec.codec gq)
    ((E2EC S ℓ).rdec gq r)).length ≤ cliHop1TightRespBound S ℓ gq

private theorem parsePreKeyWire_out_props {ℓ : ℕ} (c : Bytes)
    (out : ((U32 (ℓ := ℓ)).denote × (hdrT (ℓ := ℓ)).denote × Bytes))
    (h : (e2ePureOps ℓ).eval .parsePreKeyWire c = some out) :
    HdrBytesBounded 15000 out.2.1 ∧ out.2.2.length ≤ c.length := by
  dsimp only [e2ePureOps, E2EPureOp.eval] at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨⟨?_, ?_, ?_⟩, List.length_take_le _ _⟩ <;>
    simp [hdrV, e2eHdrOfPreKeyMsg, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8]

private theorem partneredInnerBytes_length_le {ℓ : ℕ}
    (x : ((e2ePureOps ℓ).dom .partneredInnerBytes).denote) (out : Bytes)
    (h : (e2ePureOps ℓ).eval .partneredInnerBytes x = some out) :
    out.length ≤ x.2.2.2.length := by
  rcases x with ⟨bobAcc, _, _, c⟩
  dsimp only [e2ePureOps, E2EPureOp.eval, e2ePartneredInnerBytes] at h
  cases bobAcc
  · simp only [Bool.not_false, ↓reduceIte] at h
    cases hm : e2eDecodePreKeyMsg c with
    | none => rw [hm] at h; exact nomatch h
    | some _ => rw [hm] at h; dsimp only at h; split_ifs at h; injection h with hEq; rw [← hEq]; exact List.length_take_le _ _
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : e2eDecodePreKeyMsg c with
    | some _ => rw [hm] at h; dsimp only at h; split_ifs at h; injection h with hEq; rw [← hEq]; exact List.length_take_le _ _
    | none =>
        rw [hm] at h; cases c with
        | nil => exact nomatch h
        | cons _ _ => dsimp only at h; split_ifs at h; injection h with hEq; rw [← hEq]; simp

private theorem e2eOpWeight_other_eq' {ℓ w : ℕ} {p : E2EPureOp}
    (hp : (match p with | .bytesEq _ _ | .pbytesEq _ _ => false | _ => true) = true)
    (x : ((e2ePureOps ℓ).dom p).denote) :
    e2eOpWeight ℓ w (.inl p) x = 1600 * (e2ePureOps ℓ).cost p + 1600 * (e2ePureOps ℓ).ioW p x := by
  have hsz : compSz ℓ X25519Pt w (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
      (AtO ℓ).ioW (ιPureOp p)
        (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) := by
    cases p <;> first | rfl | exact nomatch hp
  change 1600 * (AtO ℓ).cost (ιPureOp p) + 1600 * compSz _ _ _ _ _ = _
  rw [pureOp_cost_eq ℓ X25519Pt p, hsz, pureOp_ioW_eq ℓ p x]

private theorem fits_small_op_io {w io : ℕ} (hwWin : RAMWordWindow w) (hio : io ≤ 16) :
    Fits w (opFitsK * w * (io + 1)) := by
  show opFitsK * w * (io + 1) < 2 ^ w; have hw192 := hwWin.2
  have h1 : opFitsK * w * (io + 1) ≤ 16 * 192 * 17 := by
    unfold opFitsK; exact Nat.mul_le_mul (by omega) (by omega)
  exact fits_of_lt_64 hwWin (lt_of_le_of_lt h1 (by norm_num))

private theorem cliAdapterHop1Handle_cost_ge (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (HProg S ℓ b qStart).handle.cost := by
  have h1 : 10 * M_send_on S b + 3200 * M_spk_on S b + 64 * M_id_on S b + 96 * M_opk_on S b ≤
      (guardPromoteHop1Expr S b (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), CliSt S ℓ,
          (E2EC S ℓ).Q])
        (.snd (.snd .v4)) .v2).cost := by
    have hSend : 9 ≤ (sidEqExpr (S := S) (ℓ := ℓ) (decT := x25519DecT) (encT := x25519EncT)
        (Γ := .prod (sidT S) (.prod bundleT hdrT) :: .prod (drvMirrorTy S ℓ) (sidT S) ::
          [.nat, .opt .nat, sidT S, .sum (keyIndQT S) (sidT S), CliSt S ℓ,
            (E2EC S ℓ).Q])
        (.fst .v0) (.snd .v1)).cost := by
      dsimp [sidEqExpr, Expr.cost, cost_adapterPureOp, E2EPureOp.cost]; omega
    have hSendM := Nat.mul_le_mul_left (M_send_on S b) (Nat.add_le_add_right hSend 1)
    dsimp only [guardPromoteHop1Expr, opkOkPredExpr, initRegIdExpr, Expr.v0, Expr.v1, Expr.v2,
      Expr.v3, Expr.v4, Expr.cost, cost_adapterPureOp, E2EPureOp.cost] at hSendM ⊢
    rw [show ((32 : ℕ+) : ℕ) = 32 from rfl, show ((1568 : ℕ+) : ℕ) = 1568 from rfl]; omega
  dsimp only [Expr.v2, Expr.v4] at h1
  dsimp only [cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1, Comp.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.cost]; omega

private theorem m_on_le_qtotal (S : Setup) (b : QueryBudget) :
    M_id_on S b ≤ b.q_total ∧ M_spk_on S b ≤ b.q_total ∧
    M_opk_on S b ≤ b.q_total ∧ M_send_on S b ≤ b.q_total :=
  ⟨(Nat.min_le_left _ _).trans (Nat.min_le_right _ _),
   (Nat.min_le_left _ _).trans (Nat.min_le_right _ _),
   (Nat.min_le_left _ _).trans (Nat.min_le_right _ _),
   (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)⟩

end WidthAndOps

/-! ## §4. Abstract Domain (`e2eBaseAbs`), Hooks, & Automated Analysis via `AutoAbsInt` -/

section AbsIntAnalysis

open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks analyzeExpr autoExpr_fst autoExpr_var_zero)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (OptAbsEnv OptAbsEnv.get
  analyzeDynExpr autoDyn_of_checkDynRefined autoOKAcc_caseOpt_acc autoOKAcc_caseSum_acc
  autoOKAcc_ite_acc autoOK_of_checkCompRefined checkCompRefined checkDynRefined)

private theorem encode_fin_len_le {m : ℕ} (k : Fin m) :
    (encode k).length ≤ 2 * bits m + 2 := by
  have hlt : k.val < 2 ^ bits m := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [show bits m = Nat.log 2 m + 1 by unfold bits; simp]; exact lt_trans k.isLt hlog
  have := natToBits_len_le_of_lt_pow (bits m) k.val hlt
  have := encode_nat_len_formula k.val; change (encode k.val).length ≤ _; omega

private theorem bits_le_33_of_le_pow32 {m : ℕ} (hm : m ≤ 2 ^ 32) : bits m ≤ 33 := by
  by_cases hm0 : m = 0
  · subst hm0; decide
  · have := Nat.log_mono_right (b := 2) hm
    rw [Nat.log_pow (by decide : 1 < 2) 32] at this; unfold bits; simp; omega

@[reducible] private def e2eBaseAbs (ℓ : ℕ) : BaseAbs (e2eSig ℓ) (e2eEnc ℓ) where
  Dom
    | .pbytes _ | .bytes _ | .ghostSt | .binSt => ℕ
    | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain => Unit
  bot
    | .pbytes _ | .bytes _ | .ghostSt | .binSt => 0
    | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .fin _ | .pk | .idKey | .plain => ()
  join
    | .pbytes _, a, b | .bytes _, a, b | .ghostSt, a, b | .binSt, a, b => max a b
    | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
    | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _ => ()
  sub
    | .pbytes _, a, b | .bytes _, a, b | .ghostSt, a, b | .binSt, a, b => a - b
    | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
    | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _ => ()
  addMul
    | .pbytes _, a, k, d | .bytes _, a, k, d | .ghostSt, a, k, d | .binSt, a, k, d => a + k * d
    | .pu32, _, _, _ | .u8, _, _, _ | .u32, _, _, _ | .u64, _, _, _ | .bv128, _, _, _ | .bv256, _, _, _
    | .bv512, _, _, _ | .fin _, _, _, _ | .pk, _, _, _ | .idKey, _, _, _ | .plain, _, _, _ => ()
  Le
    | .pbytes _, a, b | .bytes _, a, b | .ghostSt, a, b | .binSt, a, b => a ≤ b
    | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
    | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _ => True
  encCap
    | .pbytes _, a | .bytes _, a => 9 * a + 1
    | .ghostSt, a | .binSt, a => a
    | .pu32, _ | .u32, _ => 32
    | .u8, _ => 8
    | .u64, _ => 64
    | .bv128, _ => 128
    | .bv256, _ | .pk, _ | .idKey, _ => 256
    | .bv512, _ => 512
    | .fin m, _ => 2 * bits m + 2
    | .plain, _ => 8 * ℓ
  Sat
    | .pbytes _, a, x | .bytes _, a, x => x.length ≤ a
    | .ghostSt, a, x | .binSt, a, x => (encode x).length ≤ a
    | _, _, _ => True
  le_refl := fun b _ => by cases b <;> first | exact Nat.le_refl _ | trivial
  le_trans := fun b _ _ _ h1 h2 => by cases b <;> first | exact Nat.le_trans h1 h2 | trivial
  le_join_left := fun b _ _ => by cases b <;> first | exact Nat.le_max_left _ _ | trivial
  le_join_right := fun b _ _ => by cases b <;> first | exact Nat.le_max_right _ _ | trivial
  addMul_mono := fun b _ _ _ _ h => by
    cases b <;> first | exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _ | trivial
  le_addMul := fun b _ _ _ => by cases b <;> first | exact Nat.le_add_right _ _ | trivial
  sat_mono := fun b _ _ _ h hs => by cases b <;> first | exact Nat.le_trans hs h | trivial
  enc_le := fun b a v hs => by
    cases b with
    | pbytes _ => change (encode v).length ≤ 9 * a + 1; rw [encode_pbytes_length]; omega
    | bytes _ => change (encode v).length ≤ 9 * a + 1; rw [encode_bytes_length]; omega
    | ghostSt | binSt => exact hs
    | pu32 => exact Nat.le_refl 32
    | u8 | u32 | u64 | bv128 | bv256 | bv512 => exact le_of_eq (encode_bitVec_length v)
    | fin _ => exact encode_fin_len_le v
    | pk => exact le_of_eq (encode_pk_len v)
    | idKey => exact le_of_eq (encode_pk_len v.publicKey)
    | plain => exact le_of_eq (encode_plain_length ℓ v)

local notation "AV" ℓ:max t:max => AbsVal (e2eBaseAbs ℓ) t

private abbrev hdrAbs (ℓ K : ℕ) : AV ℓ hdrT := (K, (K, ((), ((.any, ()), ((), K)))))
private abbrev bundleAbs6 (ℓ b1 b2 b3 b4 b5 b6 : ℕ) : AV ℓ bundleT :=
  (b1, ((), (b2, (b3, ((.any, ((), b4)), ((), (b5, b6)))))))
private abbrev bundleAbs (ℓ K : ℕ) : AV ℓ bundleT := bundleAbs6 ℓ K K K K K K
private abbrev sidAbs (S : Setup) (ℓ : ℕ) : AV ℓ (sidT S) :=
  (.any, ((), ()), (.any, ((), ()), (.any, ((), ((), ())), ((), ((), ())))))
private abbrev instMetaAbs (ℓ : ℕ) : AV ℓ (adapterInstMetaT (ℓ := ℓ)) :=
  (((), ((), ((), hdrAbs ℓ 15000))), BoolAbs.top)
private abbrev drvMirrorAbs (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ) :
    AV ℓ (drvMirrorTy S ℓ) :=
  ((M_id_on S b, ((), 15000)), ((M_spk_on S b, (((), ()), (15000, 15000))),
    ((M_opk_on S b, (((), ((), ())), 15000)),
     (M_send_on S b, (sidAbs S ℓ, (bundleAbs ℓ (2 ^ (w - 20)), hdrAbs ℓ 15000))))))
private abbrev hop1StateAbs (S : Setup) (ℓ : ℕ) (b : QueryBudget) (w : ℕ) :
    AV ℓ (CliSt S ℓ) :=
  ((.any, instMetaAbs ℓ), (BoolAbs.top, drvMirrorAbs S ℓ b w))
private abbrev keyIndRAbs (ℓ : ℕ) : AV ℓ keyIndRT :=
  (.any, (), (.any, (15000, 15000), (.any, 15000, (.any, (15000, 15000),
    (.any, bundleAbs ℓ 15000, (.any, hdrAbs ℓ 15000,
      (.any, ((15000, (15000, 15000)), hdrAbs ℓ 15000),
        (.any, (), (.any, (15000, (15000, 15000)),
          (.any, ((2 ^ 17, 15000), ((2 ^ 17, 15000), ((2 ^ 17, 15000), (2 ^ 17, 15000)))),
            15000))))))))))
private abbrev rrValAbs (ℓ w : ℕ) : AV ℓ recvResultT :=
  (.any, (), (⟨2 ^ w - 1, false⟩, (⟨2 ^ w - 1, false⟩, (.any, ()))))
private abbrev hop1RespAbs (S : Setup) (ℓ w : ℕ) : AV ℓ (E2EC S ℓ).R :=
  (.any, (.any, keyIndRAbs ℓ, (.any, ⟨2 ^ w - 1, false⟩)),
    ((.any, (2 * ℓ + 2688 : ℕ)), ((.any, rrValAbs ℓ w), (.any, (18 * ℓ + 2 ^ 26 + 6912002 : ℕ)))))
private abbrev kiRoAbs (S : Setup) (ℓ secCap : ℕ) : AV ℓ (keyIndQT S) :=
  (.inr, (), (.inr, (), (.inr, ((), ()), (.inr, ((), ((), ())),
    (.inr, ((), ((), bundleAbs ℓ 0)), (.inr, ((), ((), bundleAbs ℓ 0)),
      (.inr, ((), ((), ((), hdrAbs ℓ 0))), (.inr, ((), ((), ((), hdrAbs ℓ 0))),
        (.inr, sidAbs S ℓ, (.inl, secCap, (.any, (), (.any, sidAbs S ℓ, (.any, 0, ((), ()))))))))))))))
private abbrev kiNonRoAbs (S : Setup) (ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap : ℕ) :
    AV ℓ (keyIndQT S) :=
  (.any, (), (.any, (), (.any, ((), ()), (.any, ((), ((), ())),
    (.any, ((), ((), bundleAbs6 ℓ b1 b2 b3 b4 b5 b6)),
     (.any, ((), ((), bundleAbs6 ℓ b1 b2 b3 b4 b5 b6)),
      (.any, ((), ((), ((), (h1, (h2, ((), ((.any, ()), ((), h3)))))))),
       (.any, ((), ((), ((), (h1, (h2, ((), ((.any, ()), ((), h3)))))))),
        (.any, sidAbs S ℓ, (.inr, 0, (.any, (), (.any, sidAbs S ℓ, (.any, regCap, ((), ()))))))))))))))
private abbrev smQAbs (ℓ cCap : ℕ) : AV ℓ smQT :=
  (.any, (BoolAbs.top, ((), (.any, ()))), (.any, (BoolAbs.top, ((), ((), (.any, ())))),
    (.any, (BoolAbs.top, cCap), (.any, (BoolAbs.top, cCap), BoolAbs.top))))
private abbrev hop1QueryAbsKind1 (S : Setup) (ℓ secCap : ℕ) :
    AV ℓ (E2EC S ℓ).Q :=
  (.inl, (.inl, kiRoAbs S ℓ secCap, sidAbs S ℓ), (⟨0, false⟩, smQAbs ℓ 0))
private abbrev hop1QueryAbsKind0 (S : Setup) (ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap : ℕ) :
    AV ℓ (E2EC S ℓ).Q :=
  (.any, (.any, kiNonRoAbs S ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap, sidAbs S ℓ),
    (⟨2 ^ (w - 2), false⟩, smQAbs ℓ cCap))

private theorem caps_keyIndRAbs {ℓ w : ℕ} (hwWin : RAMWordWindow w) :
    AbsVal.Caps (e2eBaseAbs ℓ) w keyIndRT (keyIndRAbs ℓ) := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f15k : Fits w (9 * 15000 + 1) := fits_of_lt_64 hwWin (by norm_num)
  have f217 : Fits w (2 ^ 17) := fits_of_lt_64 hwWin (by norm_num)
  dsimp only [keyIndRAbs, hdrAbs, bundleAbs, bundleAbs6, AbsVal.Caps, e2eBaseAbs]
  repeat' first | apply And.intro | (apply Or.inr; apply Or.inr)
  all_goals trivial

private theorem sat_hdrAbs_iff {ℓ w K : ℕ} {h : (hdrT (ℓ := ℓ)).denote} :
    AbsVal.Sat (e2eBaseAbs ℓ) w hdrT (hdrAbs ℓ K) h ↔ HdrBytesBounded K h :=
  ⟨fun ⟨h1, h2, _, _, _, h3⟩ => ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, trivial, by cases h.2.2.2.1 <;> trivial, trivial, h3⟩⟩

private theorem sat_bundleAbs_iff {ℓ w K : ℕ} {bnd : (bundleT (ℓ := ℓ)).denote} :
    AbsVal.Sat (e2eBaseAbs ℓ) w bundleT (bundleAbs ℓ K) bnd ↔ BundleBytesBounded K bnd := by
  refine ⟨fun ⟨h1, _, h2, h3, hop, _, h5, h6⟩ => ⟨h1, h2, h3, fun p hp => by rw [hp] at hop; exact hop.2, h5, h6⟩,
    fun ⟨h1, h2, h3, hop, h5, h6⟩ => ⟨h1, trivial, h2, h3, ?_, trivial, h5, h6⟩⟩
  cases h : bnd.2.2.2.2.1 with | none => trivial | some p => exact ⟨trivial, hop p h⟩

private abbrev capR {P Q R : Prop} (h : R) : P ∨ Q ∨ R := .inr (.inr h)

private theorem sat_sidAbs {S : Setup} {ℓ w : ℕ} (s : (sidT S).denote) :
    AbsVal.Sat (e2eBaseAbs ℓ) w (sidT S) (sidAbs S ℓ) s := by
  rcases s with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [AbsVal.Sat]

private theorem sat_hop1StateAbs_iff {S : Setup} {ℓ w : ℕ} {b : QueryBudget}
    {s₀ : (CliSt S ℓ).denote} :
    AbsVal.Sat (e2eBaseAbs ℓ) w (CliSt S ℓ) (hop1StateAbs S ℓ b w) s₀ ↔
      DrvMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧ InstTblBytesBounded w (ℓ := ℓ) s₀.1 := by
  constructor
  · intro ⟨hInst, _, ⟨hL1, hE1⟩, ⟨hL2, hE2⟩, ⟨hL3, hE3⟩, ⟨hL4, hE4⟩⟩
    refine ⟨⟨hL1, hL2, hL3, hL4⟩,
      ⟨fun e he => (hE1 e he).2, fun e he => (hE2 e he).2, fun e he => (hE3 e he).2,
       fun e he => ⟨sat_bundleAbs_iff.1 (hE4 e he).2.1, sat_hdrAbs_iff.1 (hE4 e he).2.2⟩⟩,
      fun i hi inst hget => by have := hInst i hi; rw [hget] at this; exact sat_hdrAbs_iff.1 this.1.2.2.2⟩
  · intro ⟨⟨hL1, hL2, hL3, hL4⟩, ⟨hB1, hB2, hB3, hB4⟩, hInst⟩
    refine ⟨fun i hi => by
        cases hget : s₀.1 i with
        | none => trivial
        | some inst => exact ⟨⟨trivial, trivial, trivial, sat_hdrAbs_iff.2 (hInst i hi inst hget)⟩, trivial⟩,
      fun _ _ => trivial, ⟨hL1, fun e he => ⟨trivial, hB1 e he⟩⟩,
      ⟨hL2, fun e he => ⟨⟨trivial, trivial⟩, hB2 e he⟩⟩,
      ⟨hL3, fun e he => ⟨⟨trivial, trivial, trivial⟩, hB3 e he⟩⟩,
      ⟨hL4, fun e he => ⟨sat_sidAbs e.1, sat_bundleAbs_iff.2 (hB4 e he).1, sat_hdrAbs_iff.2 (hB4 e he).2⟩⟩⟩

private theorem caps_hop1StateAbs {S : Setup} {ℓ w : ℕ} {b : QueryBudget}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hbFit : b.q_total + 1 < 2 ^ w) :
    AbsVal.Caps (e2eBaseAbs ℓ) w (CliSt S ℓ) (hop1StateAbs S ℓ b w) := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f15k : Fits w (9 * 15000 + 1) := fits_of_lt_64 hwWin (by norm_num)
  have fFin : ∀ {m : ℕ}, m ≤ 2 ^ 32 → Fits w (2 * bits m + 2) := fun hm =>
    fits_of_lt_64 hwWin (lt_of_le_of_lt (show 2 * bits _ + 2 ≤ 68 by have := bits_le_33_of_le_pow32 hm; omega) (by norm_num))
  have fSub20 : Fits w (9 * 2 ^ (w - 20) + 1) := by
    show 9 * 2 ^ (w - 20) + 1 < 2 ^ w
    have hpow20 := two_pow_eq_1048576_mul hwWin.1; have hpos : 0 < 2 ^ (w - 20) := Nat.pow_pos (by decide)
    generalize 2 ^ (w - 20) = P at hpow20 hpos; omega
  have hM : ∀ x, x ≤ b.q_total → Fits w x := fun _ hx => lt_of_le_of_lt hx (Nat.lt_of_succ_lt hbFit)
  have fHdr : AbsVal.Caps (e2eBaseAbs ℓ) w hdrT (hdrAbs ℓ 15000) := ⟨f15k, f15k, f32, capR f32, f32, f15k⟩
  have fSid : AbsVal.Caps (e2eBaseAbs ℓ) w (sidT S) (sidAbs S ℓ) :=
    ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.1⟩, capR ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.2⟩,
      capR ⟨capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.1⟩, capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.2.1⟩⟩⟩⟩
  have ⟨hMid, hMspk, hMopk, hMsend⟩ := m_on_le_qtotal S b
  refine ⟨capR ⟨⟨f32, f32, f32, fHdr⟩, trivial⟩, trivial,
    ⟨hM _ hMid, fFin hS.1, f15k⟩, ⟨hM _ hMspk, ⟨fFin hS.1, fFin hS.2.1⟩, f15k, f15k⟩,
    ⟨hM _ hMopk, ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.1⟩, f15k⟩,
    ⟨hM _ hMsend, fSid, ⟨fSub20, f32, fSub20, fSub20, capR ⟨f32, fSub20⟩, f32, fSub20, fSub20⟩, fHdr⟩⟩

/-! ### §4c. Operator Hooks (`hop1OpHooks`) & Interface Hooks (`hop1IfHooks`) -/

private def noOpHooks (ℓ : ℕ) : OpAbsHooks (E2EO ℓ) (e2eBaseAbs ℓ) where
  opVal := fun o _ => AbsVal.bot (e2eBaseAbs ℓ) ((E2EO ℓ).cod o)
  opIo := fun _ _ => 0
  opWork := fun _ _ => 0
  opCond := fun _ _ => False

private def hop1PureOpVal (tightWrap : Bool) (ℓ : ℕ) :
    (p : E2EPureOp) → AV ℓ (p.dom ℓ) → AV ℓ (p.cod ℓ)
  | .finEq _, _ | .pu32Eq, _ | .pbytesEq _ _, _ | .checkShortCiphertext, _ => BoolAbs.top
  | .finVal m, _ => ⟨m, false⟩
  | .pu32OfNat, _ | .u32OfNat, _ | .u32Lit _, _ => ()
  | .pu32ToNat, _ => ⟨2 ^ 32, false⟩
  | .bytesLen _, a => ⟨a, false⟩
  | .wrapWhisperWire, a => match tightWrap with
      | true => (2 * ℓ + 832 : ℕ) | false => @HAdd.hAdd ℕ ℕ ℕ _ a 1
  | .wrapPreKeyWire, _ => (2 * ℓ + 2688 : ℕ)
  | .splitWhisperWire, a => (.any, a)
  | .parsePreKeyWire, a => (.any, ((), (hdrAbs ℓ 15000, a)))
  | .partneredInnerBytes, a => (.any, a.2.2.2)
  | .encodeSessionRecord, a => @HAdd.hAdd ℕ ℕ ℕ _ a.2 6912002
  | p, _ => AbsVal.bot (e2eBaseAbs ℓ) (p.cod ℓ)

private def hop1PureOpIo (ℓ w nIO : ℕ) : (p : E2EPureOp) → AV ℓ (p.dom ℓ) → ℕ
  | .finEq _, _ | .finVal _, _ | .pu32OfNat, _ | .u32OfNat, _
  | .pu32ToNat, _ | .pu32Eq, _ | .u32Lit _, _ => 16
  | .pbytesEq _ _, _ => 475 + 2 ^ (w - 20) / 32
  | .bytesLen _, _ => nIO + 16
  | .wrapWhisperWire, _ => 2 * nIO + 2 ^ 28
  | .wrapPreKeyWire, _ => 2 ^ 28
  | .splitWhisperWire, _ | .checkShortCiphertext, _ => 2 * nIO + 16
  | .parsePreKeyWire, _ | .partneredInnerBytes, _ => 2 * nIO + 2000
  | .encodeSessionRecord, _ => 60000000
  | _, _ => 0

private def hop1PureOpWork (ℓ : ℕ) : (p : E2EPureOp) → AV ℓ (p.dom ℓ) → ℕ
  | .finEq _, _ | .finVal _, _ | .pu32OfNat, _ | .u32OfNat, _ | .pu32Eq, _ => 10000
  | .pu32ToNat, _ => 60000
  | .u32Lit _, _ => 25000
  | .pbytesEq m₁ m₂, _ => 1600 * (m₁ + m₂) + 376000
  | .bytesLen _, a => @HMul.hMul ℕ ℕ ℕ _ 50 a + 30000
  | .wrapWhisperWire, a => @HMul.hMul ℕ ℕ ℕ _ 100 a + 101000000
  | .wrapPreKeyWire, _ => 900000000
  | .splitWhisperWire, a => @HMul.hMul ℕ ℕ ℕ _ 100 a + 20000
  | .parsePreKeyWire, a => @HMul.hMul ℕ ℕ ℕ _ 100 a + 2700000
  | .checkShortCiphertext, a => @HMul.hMul ℕ ℕ ℕ _ 50 a.1 + @HMul.hMul ℕ ℕ ℕ _ 50 a.2.2 + 25000
  | .partneredInnerBytes, a => @HMul.hMul ℕ ℕ ℕ _ 100 a.2.2.2 + 2800000
  | .encodeSessionRecord, _ => 91000000000
  | _, _ => 0

private def hop1PureOpCond (ℓ w nIO : ℕ) : (p : E2EPureOp) → AV ℓ (p.dom ℓ) → Prop
  | .finEq m, _ | .finVal m, _ => m ≤ 2 ^ 32
  | .pu32OfNat, _ | .u32OfNat, _ | .pu32ToNat, _ | .pu32Eq, _ | .u32Lit _, _ => True
  | .pbytesEq _ _, a => a.1 ≤ 15000 ∧ a.2 ≤ 2 ^ (w - 20)
  | .bytesLen m, a => m = 32 ∧ a ≤ nIO
  | .splitWhisperWire, a | .parsePreKeyWire, a => a ≤ nIO
  | .wrapWhisperWire, a => a ≤ 2 * nIO + 2 ^ 26
  | .wrapPreKeyWire, a => a.2.1.1 ≤ 15000 ∧ a.2.1.2.1 ≤ 15000 ∧ a.2.1.2.2.2.2.2 ≤ 15000 ∧ a.2.2 ≤ 9500000
  | .checkShortCiphertext, a => a.1 ≤ nIO ∧ a.2.2 ≤ nIO
  | .partneredInnerBytes, a => a.2.2.1.1 ≤ 15000 ∧ a.2.2.1.2.1 ≤ 15000 ∧ a.2.2.1.2.2.2.2.2 ≤ 15000 ∧ a.2.2.2 ≤ nIO
  | .encodeSessionRecord, a =>
      a.1.2.2.2.1 ≤ 15000 ∧ a.1.2.2.2.2.1 ≤ 15000 ∧ a.1.2.2.2.2.2.2.2.2 ≤ 15000 ∧ a.2 ≤ 85108864
  | _, _ => False

private def hop1OpHooks (ℓ w nIO : ℕ) (tightWrap : Bool := false) :
    OpAbsHooks (E2EO ℓ) (e2eBaseAbs ℓ) where
  opVal | .inl p => hop1PureOpVal tightWrap ℓ p | .inr _ => fun _ => AbsVal.bot (e2eBaseAbs ℓ) _
  opIo | .inl p => hop1PureOpIo ℓ w nIO p | .inr _ => fun _ => 0
  opWork | .inl p => hop1PureOpWork ℓ p | .inr _ => fun _ => 0
  opCond | .inl p => hop1PureOpCond ℓ w nIO p | .inr _ => fun _ => False

local macro "rw_opW" : tactic => `(tactic| focus (rw [e2eOpWeight_other_eq']; swap; exact rfl))
local macro "op_io_omega" : tactic =>
  `(tactic| (dsimp only [hop1PureOpIo, hop1PureOpWork, Ops.ioW, e2ePureOps, E2EPureOp.cost,
    E2EPureOp.dom, E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, E2ESort.io]; omega))

local macro "op_dsimp" : tactic =>
  `(tactic| (rw_opW; dsimp only [hop1PureOpVal, hop1PureOpIo, hop1PureOpWork, Ops.ioW, e2ePureOps, E2EPureOp.cost]))

private theorem hop1OpHooks_sound {ℓ w nIO : ℕ} {tightWrap : Bool}
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    (hop1OpHooks ℓ w nIO tightWrap).Sound w (e2eOpWeight ℓ w) := by
  intro o a x hxFit hxSat hCond
  rcases o with p | _
  · dsimp only [Ops.ioW, e2eAdapterOps, Ops.sum, e2ePureOps, Sum.elim, hop1OpHooks, hop1PureOpCond]
      at a x hxFit hxSat hCond ⊢
    cases p with
    | finEq m =>
        rcases x with ⟨x1, x2⟩
        have h1 := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x1.isLt (hCond.trans (by norm_num)))
        have h2 := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x2.isLt (hCond.trans (by norm_num)))
        rw_opW; refine ⟨trivial, ?_, ?_⟩ <;> op_io_omega
    | finVal m =>
        have h1 := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le x.isLt (hCond.trans (by norm_num)))
        rw_opW; refine ⟨Nat.le_of_lt x.isLt, ?_, ?_⟩ <;> op_io_omega
    | pu32OfNat | u32OfNat =>
        have hb := bits_lt_256_of_lt_two_pow_192 (lt_of_lt_of_le hxFit (Nat.pow_le_pow_right (by decide) hwWin.2))
        rw_opW; refine ⟨trivial, ?_, ?_⟩ <;> op_io_omega
    | pu32ToNat =>
        have hu : x.toNat < 2 ^ 32 := x.toBitVec.isLt
        have hb := bits_lt_256_of_lt_two_pow_192 (lt_trans hu (by norm_num))
        rw_opW; refine ⟨Nat.le_of_lt hu, ?_, ?_⟩ <;> op_io_omega
    | pu32Eq | u32Lit _ => rw_opW; refine ⟨trivial, ?_, ?_⟩ <;> op_io_omega
    | pbytesEq m₁ m₂ =>
        rcases x with ⟨x1, x2⟩
        have h1 : x1.length ≤ 15000 := Nat.le_trans hxSat.1 hCond.1
        have h2 : x2.length ≤ 2 ^ (w - 20) := Nat.le_trans hxSat.2 hCond.2
        have hmin : min x1.length x2.length / w + 1 ≤ 235 := by
          have := (Nat.div_le_div_right ((Nat.min_le_left x1.length x2.length).trans h1)).trans
            (Nat.div_le_div_left hwWin.1 (by norm_num : 0 < 64)); omega
        refine ⟨trivial, ?_, ?_⟩
        · dsimp only [hop1PureOpIo, E2EPureOp.dom, E2EPureOp.cod, Ty.io, e2eSig, E2ESort.io]
          generalize 2 ^ (w - 20) = P at h2 ⊢; omega
        · dsimp only [hop1PureOpWork]
          change 1600 * (m₁ + m₂) + 1600 * (min x1.length x2.length / w + 1) ≤ _; omega
    | bytesLen m =>
        obtain ⟨rfl, hA_le⟩ := hCond
        have hlen : x.length ≤ nIO := Nat.le_trans hxSat hA_le
        have hv : x.length < 2 ^ 192 := by
          have henc : (encode x).length < 2 ^ w := hxFit; rw [encode_bytes_length] at henc
          have hw := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hwWin.2
          generalize (2 : ℕ) ^ 192 = P192 at hw ⊢; omega
        have hxl : x.length ≤ a := hxSat; have hb := bits_lt_256_of_lt_two_pow_192 hv
        rw_opW; refine ⟨hxSat, by op_io_omega, ?_⟩
        dsimp only [hop1PureOpWork, e2ePureOps, E2EPureOp.cost, Ops.ioW, E2EPureOp.dom,
          E2EPureOp.cod, E2EPureOp.eval, Ty.io, e2eSig, E2ESort.io]
        rw [show bits (32 : ℕ+) = 6 by decide, show ((32 : ℕ+) : ℕ) = 32 from rfl]; omega
    | wrapWhisperWire =>
        have hxn : x.length ≤ 2 * nIO + 2 ^ 26 := Nat.le_trans hxSat hCond
        have hout : (E2EPureOp.eval ℓ .wrapWhisperWire x).length ≤ x.length + 1 := by
          dsimp only [E2EPureOp.eval]; split_ifs <;> [simp; exact (List.length_take_le' _ _).trans (by simp)]
        have houtT : (E2EPureOp.eval ℓ .wrapWhisperWire x).length ≤ 2 * ℓ + 832 := by
          dsimp only [E2EPureOp.eval]; split_ifs <;> [simp; exact (List.length_take_le _ _).trans (by omega)]
        have hdom : (E2EPureOp.dom ℓ .wrapWhisperWire).io x = (x.length + 31) / 32 + 1 := rfl
        have hcod : (E2EPureOp.cod ℓ .wrapWhisperWire).io (E2EPureOp.eval ℓ .wrapWhisperWire x) =
            ((E2EPureOp.eval ℓ .wrapWhisperWire x).length + 31) / 32 + 1 := rfl
        have hxl : x.length ≤ a := hxSat; rw_opW
        refine ⟨by cases tightWrap <;> [exact hout.trans (Nat.add_le_add_right hxSat 1); exact houtT], ?_,
          by dsimp only [hop1PureOpWork, Ops.ioW, e2ePureOps, E2EPureOp.cost]; rw [hdom, hcod]; omega⟩
        dsimp only [hop1PureOpIo]; rw [hdom, hcod]
        have h26 : (2 : ℕ) ^ 26 + 10 ≤ 2 ^ 28 := by norm_num
        generalize (2 : ℕ) ^ 26 = P26 at hxn h26; generalize (2 : ℕ) ^ 28 = P28 at h26 ⊢; omega
    | wrapPreKeyWire =>
        dsimp only [hop1PureOpCond] at hCond; rcases x with ⟨regA, hdr, inner⟩
        have hout : (E2EPureOp.eval ℓ .wrapPreKeyWire (regA, hdr, inner)).length ≤ 2 * ℓ + 2688 := by
          dsimp only [E2EPureOp.eval]; split_ifs <;> [simp; exact (List.length_take_le _ _).trans (by omega)]
        have hhio := hdr_io_le_of_bounded ⟨hxSat.2.1.1.trans hCond.1,
          hxSat.2.1.2.1.trans hCond.2.1, hxSat.2.1.2.2.2.2.2.trans hCond.2.2.1⟩
        dsimp only at hhio
        have hinner : inner.length ≤ 9500000 := hxSat.2.2.trans hCond.2.2.2
        have hdom : (E2EPureOp.dom ℓ .wrapPreKeyWire).io (regA, hdr, inner) =
            1 + 1 + (1 + hdrT.io hdr + ((inner.length + 31) / 32 + 1)) := rfl
        have hcod : (E2EPureOp.cod ℓ .wrapPreKeyWire).io (E2EPureOp.eval ℓ .wrapPreKeyWire (regA, hdr, inner)) =
            ((E2EPureOp.eval ℓ .wrapPreKeyWire (regA, hdr, inner)).length + 31) / 32 + 1 := rfl
        rw_opW; refine ⟨hout, ?_,
          by dsimp only [hop1PureOpWork, Ops.ioW, e2ePureOps, E2EPureOp.cost]; rw [hdom, hcod]; omega⟩
        dsimp only [hop1PureOpIo]; rw [hdom, hcod]
        have h28 : (10000000 : ℕ) ≤ 2 ^ 28 := (by norm_num); generalize (2 : ℕ) ^ 28 = P28 at h28 ⊢; omega
    | splitWhisperWire =>
        have hxn : x.length ≤ nIO := hxSat.trans hCond; have hxl : x.length ≤ a := hxSat
        have hdom : (E2EPureOp.dom ℓ .splitWhisperWire).io x = (x.length + 31) / 32 + 1 := rfl
        op_dsimp
        cases hout : E2EPureOp.eval ℓ .splitWhisperWire x with
        | none =>
            refine ⟨trivial, by rw [hdom]; change _ + 1 ≤ _; omega,
              by rw [hdom]; change 1600 * 2 + 1600 * (_ + 1) ≤ _; omega⟩
        | some body =>
            have hbl : body.length ≤ x.length := by
              cases x with
              | nil => exact nomatch hout
              | cons _ _ => dsimp only [E2EPureOp.eval] at hout; split_ifs at hout; injection hout with hEq; subst hEq; simp
            refine ⟨hbl.trans hxSat, by rw [hdom]; change _ + (1 + ((body.length + 31) / 32 + 1)) ≤ _; omega,
              by rw [hdom]; change 1600 * 2 + 1600 * (_ + (1 + ((body.length + 31) / 32 + 1))) ≤ _; omega⟩
    | parsePreKeyWire =>
        have hxn : x.length ≤ nIO := hxSat.trans hCond; have hxl : x.length ≤ a := hxSat
        have hdom : (E2EPureOp.dom ℓ .parsePreKeyWire).io x = (x.length + 31) / 32 + 1 := rfl
        op_dsimp
        cases hout : E2EPureOp.eval ℓ .parsePreKeyWire x with
        | none =>
            refine ⟨trivial, by rw [hdom]; change _ + 1 ≤ _; omega,
              by rw [hdom]; change 1600 * 96 + 1600 * (_ + 1) ≤ _; omega⟩
        | some out =>
            obtain ⟨hhdr, hin⟩ := parsePreKeyWire_out_props x out hout
            have hhio := hdr_io_le_of_bounded hhdr
            refine ⟨⟨trivial, sat_hdrAbs_iff.2 hhdr, hin.trans hxSat⟩,
              by rw [hdom]; change _ + (1 + (1 + 1 + (1 + hdrT.io out.2.1 + ((out.2.2.length + 31) / 32 + 1)))) ≤ _; omega,
              by rw [hdom]; change 1600 * 96 + 1600 * (_ + (1 + (1 + 1 + (1 + hdrT.io out.2.1 + ((out.2.2.length + 31) / 32 + 1))))) ≤ _; omega⟩
    | checkShortCiphertext =>
        rcases x with ⟨c, inner?⟩
        have hcn : c.length ≤ nIO := hxSat.1.trans hCond.1; have hcl : c.length ≤ a.1 := hxSat.1
        op_dsimp
        cases inner? with
        | none =>
            refine ⟨trivial, by change (1 + ((c.length + 31) / 32 + 1) + 1) + 1 ≤ _; omega,
              by change 1600 * 4 + 1600 * ((1 + ((c.length + 31) / 32 + 1) + 1) + 1) ≤ _; omega⟩
        | some inner =>
            have hin : inner.length ≤ a.2.2 := by
              rcases a with ⟨_, tg, _⟩; have h2 := hxSat.2; cases tg <;> first | exact False.elim h2 | exact h2
            have hinn : inner.length ≤ nIO := hin.trans hCond.2
            refine ⟨trivial,
              by change (1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1 ≤ _; omega,
              by change 1600 * 4 + 1600 * ((1 + ((c.length + 31) / 32 + 1) + (1 + ((inner.length + 31) / 32 + 1))) + 1) ≤ _; omega⟩
    | partneredInnerBytes =>
        rcases x with ⟨bobAcc, regA, hdr, c⟩
        have hcn : c.length ≤ nIO := hxSat.2.2.2.trans hCond.2.2.2; have hcl : c.length ≤ a.2.2.2 := hxSat.2.2.2
        have hhio := hdr_io_le_of_bounded ⟨hxSat.2.2.1.1.trans hCond.1,
          hxSat.2.2.1.2.1.trans hCond.2.1, hxSat.2.2.1.2.2.2.2.2.trans hCond.2.2.1⟩
        dsimp only at hhio
        have hdom : (E2EPureOp.dom ℓ .partneredInnerBytes).io (bobAcc, regA, hdr, c) =
            1 + 1 + (1 + 1 + (1 + hdrT.io hdr + ((c.length + 31) / 32 + 1))) := rfl
        op_dsimp
        cases hout : E2EPureOp.eval ℓ .partneredInnerBytes (bobAcc, regA, hdr, c) with
        | none =>
            refine ⟨trivial, by rw [hdom]; change _ + 1 ≤ _; omega,
              by rw [hdom]; change 1600 * 128 + 1600 * (_ + 1) ≤ _; omega⟩
        | some out =>
            have houtLe := partneredInnerBytes_length_le (bobAcc, regA, hdr, c) out hout
            dsimp only at houtLe
            refine ⟨houtLe.trans hxSat.2.2.2,
              by rw [hdom]; change _ + (1 + ((out.length + 31) / 32 + 1)) ≤ _; omega,
              by rw [hdom]; change 1600 * 128 + 1600 * (_ + (1 + ((out.length + 31) / 32 + 1))) ≤ _; omega⟩
    | encodeSessionRecord =>
        rcases x with ⟨⟨regA, regB, bobR, hdr⟩, g⟩
        obtain ⟨hbs_len, hbio⟩ := e2eEncodeSessionRecord_bounds (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g)
        have hhio := hdr_io_le_of_bounded ⟨hxSat.1.2.2.2.1.trans hCond.1,
          hxSat.1.2.2.2.2.1.trans hCond.2.1, hxSat.1.2.2.2.2.2.2.2.2.trans hCond.2.2.1⟩
        have hgio := ghostStIo_three_mul_le g
        have hg_cap : (encode g).length ≤ 85108864 := hxSat.2.trans hCond.2.2.2
        have hdom : (E2EPureOp.dom ℓ .encodeSessionRecord).io ((regA, (regB, (bobR, hdr))), g) =
            1 + (1 + 1 + (1 + 1 + (1 + 1 + hdrT.io hdr))) + ghostStIo g := rfl
        have hcod : (E2EPureOp.cod ℓ .encodeSessionRecord).io
            (E2EPureOp.eval ℓ .encodeSessionRecord ((regA, (regB, (bobR, hdr))), g)) =
            binStIo (e2eEncodeSessionRecord (ℓ := ℓ) (Pt := X25519Pt) ((regA, (regB, (bobR, hdr))), g)) := rfl
        op_dsimp
        refine ⟨hbs_len.trans (Nat.add_le_add_right hxSat.2 6912002),
          by rw [hdom, hcod]; linarith, by rw [hdom, hcod]; linarith⟩
    | _ => exact False.elim hCond
  · exact False.elim hCond

private def Hop1WqBound (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (wq : ∀ g : (AIf S ℓ w hw0).Tag, ((AIf S ℓ w hw0).dom g).denote → ℕ) : Prop :=
  let Bij := adapterWireBijR S ℓ w hw0; let capS := 18 * ℓ + 2 ^ 26
  (∀ x, wq (.inl (.inr (.inr .ki))) x ≤
    97 * (encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000006) ∧
  (∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x,
    wq g x ≤ 130 * (encode (Bij.toQ g x)).length + 390 * capS + 60000006)

private def kiAbsIsRo {S : Setup} {ℓ : ℕ} (a : AV ℓ (keyIndQT S)) : Bool :=
  a.1 == .inr && a.2.2.1 == .inr && a.2.2.2.2.1 == .inr && a.2.2.2.2.2.2.1 == .inr &&
  a.2.2.2.2.2.2.2.2.1 == .inr && a.2.2.2.2.2.2.2.2.2.2.1 == .inr &&
  a.2.2.2.2.2.2.2.2.2.2.2.2.1 == .inr && a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 == .inr &&
  a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 == .inr && a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 == .inl

private def kiAbsIsNonRo {S : Setup} {ℓ : ℕ} (a : AV ℓ (keyIndQT S)) : Bool :=
  a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 == .inr

private def kiAbsRoSecCap {S : Setup} {ℓ : ℕ} (a : AV ℓ (keyIndQT S)) : ℕ :=
  a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def bndAbsSum {ℓ : ℕ} (b : AV ℓ bundleT) : ℕ :=
  b.1 + b.2.2.1 + b.2.2.2.1 + b.2.2.2.2.1.2.2 + b.2.2.2.2.2.2.1 + b.2.2.2.2.2.2.2

private def hdrAbsSum {ℓ : ℕ} (h : AV ℓ hdrT) : ℕ := h.1 + h.2.1 + h.2.2.2.2.2

private def kiAbsNonRoBitBound {S : Setup} {ℓ : ℕ} (n : ℕ)
    (a : AV ℓ (keyIndQT S)) : Prop :=
  9 * bndAbsSum a.2.2.2.2.2.2.2.2.2.1.2.2 ≤ n ∧ 9 * bndAbsSum a.2.2.2.2.2.2.2.2.2.2.2.1.2.2 ≤ n ∧
  9 * hdrAbsSum a.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 ≤ n ∧
  9 * hdrAbsSum a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 ≤ n ∧
  9 * a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ≤ n

private theorem encode_nat_len_le_10 {k : ℕ} (hk : k ≤ 15) : (encode k).length ≤ 10 := by
  have := natToBits_len_le_of_lt_pow 4 k (by omega); have := encode_nat_len_formula k; omega

private theorem encode_nat9_len : (encode (9 : ℕ)).length = 10 := by
  rw [encode_nat_len_formula]
  have h1 : natToBits 1 = [true] := by unfold natToBits; simp [natToBits]
  have h2 : natToBits 2 = [false, true] := by conv_lhs => unfold natToBits; simp [h1]
  have h4 : natToBits 4 = [false, false, true] := by conv_lhs => unfold natToBits; simp [h2]
  have h9 : natToBits 9 = [true, false, false, true] := by conv_lhs => unfold natToBits; simp [h4]
  rw [h9]; rfl

private theorem encode_sid_len_le_220 {S : Setup} (hS : SetupFits32 S)
    (sid : SignalPqxdh.SessionId S) : (encode sid).length ≤ 220 := by
  have fFin : ∀ {m : ℕ} (k : Fin m), m ≤ 2 ^ 32 → (encode k).length ≤ 68 := fun k hm => by
    have := encode_fin_len_le k; have := bits_le_33_of_le_pow32 hm; omega
  have h10 : ∀ {k : ℕ}, k ≤ 3 → (encode k).length ≤ 10 := fun hk => encode_nat_len_le_10 (by omega)
  cases sid with
  | sendOPK u i =>
      change (encode (0 : ℕ) ++ encode u ++ encode i).length ≤ 220
      simp only [List.length_append]; have := h10 (by decide : 0 ≤ 3); have := fFin u hS.1; have := fFin i hS.2.2.2.2.1; omega
  | sendNoOPK u i =>
      change (encode (1 : ℕ) ++ encode u ++ encode i).length ≤ 220
      simp only [List.length_append]; have := h10 (by decide : 1 ≤ 3); have := fFin u hS.1; have := fFin i hS.2.2.2.2.2; omega
  | recvOPK k j o =>
      change (encode (2 : ℕ) ++ encode k ++ encode j ++ encode o).length ≤ 220
      simp only [List.length_append]; have := h10 (by decide : 2 ≤ 3); have := fFin k hS.1; have := fFin j hS.2.1; have := fFin o hS.2.2.1; omega
  | recvNoOPK k j o =>
      change (encode (3 : ℕ) ++ encode k ++ encode j ++ encode o).length ≤ 220
      simp only [List.length_append]; have := h10 (by decide : 3 ≤ 3); have := fFin k hS.1; have := fFin j hS.2.1; have := fFin o hS.2.2.2.1; omega

private theorem encode_bh_ki_ro_of_sat {S : Setup} {ℓ w : ℕ}
    {a : AV ℓ (keyIndQT S)} {x : (keyIndQT S).denote}
    (hSat : AbsVal.Sat (e2eBaseAbs ℓ) w (keyIndQT S) a x) (hRo : kiAbsIsRo a = true) :
    bhQueryKind (bhAdapterToQ S ℓ X25519Pt .ki x) = 1 ∧
    (encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length ≤ 9 * kiAbsRoSecCap a + 13 := by
  rcases a with ⟨t0, _, t1, _, t2, _, t3, _, t4, _, t5, _, t6, _, t7, _, t8, _, t9, a9, _⟩
  simp only [kiAbsIsRo, Bool.and_eq_true, beq_iff_eq] at hRo
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hRo
  rcases x with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (sec | _)))))))))
  all_goals first | exact False.elim hSat | (
    have hsec : sec.length ≤ a9 := hSat; have h9len := encode_nat9_len
    refine ⟨rfl, ?_⟩
    change (false :: false :: (encode (9 : ℕ) ++ encode sec)).length ≤ 9 * a9 + 13
    simp only [List.length_cons, List.length_append, h9len]; rw [encode_pbytes_length]; omega)

private theorem encode_bh_ki_nonRo_of_sat {S : Setup} {ℓ w n : ℕ} (hS : SetupFits32 S)
    {a : AV ℓ (keyIndQT S)} {x : (keyIndQT S).denote}
    (hSat : AbsVal.Sat (e2eBaseAbs ℓ) w (keyIndQT S) a x)
    (hNonRo : kiAbsIsNonRo a = true) (hCap : kiAbsNonRoBitBound n a) :
    bhQueryKind (bhAdapterToQ S ℓ X25519Pt .ki x) = 0 ∧
    (encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length ≤ n + 350 := by
  have fFin : ∀ {m : ℕ} (k : Fin m), m ≤ 2 ^ 32 → (encode k).length ≤ 68 := fun k hm => by
    have := encode_fin_len_le k; have := bits_le_33_of_le_pow32 hm; omega
  have hBndEnc : ∀ (ba : AV ℓ bundleT) (bv : (bundleT (ℓ := ℓ)).denote),
      AbsVal.Sat (e2eBaseAbs ℓ) w bundleT ba bv →
      (encode (bundleOfV (ℓ := ℓ) (Pt := X25519Pt) bv)).length ≤ 9 * bndAbsSum ba + 110 := by
    intro ba bv hs
    have hop : (encode bv.2.2.2.2.1).length ≤ 9 * ba.2.2.2.2.1.2.2 + 34 := by
      cases h : bv.2.2.2.2.1 with
      | none => change 1 ≤ _; omega
      | some p =>
          have hsop := hs.2.2.2.2.1; rw [h] at hsop
          have hp2 : p.2.length ≤ ba.2.2.2.2.1.2.2 := by
            rcases ba with ⟨_, _, _, _, ⟨tg, _⟩, _, _, _⟩; cases tg <;> first | exact False.elim hsop | exact hsop.2
          change (true :: (encode p.1 ++ encode p.2)).length ≤ _
          simp only [List.length_cons, List.length_append, show (encode p.1).length = 32 from rfl]
          rw [encode_pbytes_length]; omega
    have hpu : ∀ u : UInt32, (encode u).length = 32 := fun _ => rfl
    change (encode bv.1 ++ encode bv.2.1 ++ encode bv.2.2.1 ++
      encode bv.2.2.2.1 ++ encode bv.2.2.2.2.1 ++ encode bv.2.2.2.2.2.1 ++
      encode bv.2.2.2.2.2.2.1 ++ encode bv.2.2.2.2.2.2.2).length ≤ _
    simp only [List.length_append, hpu]
    rw [encode_pbytes_length bv.1, encode_pbytes_length bv.2.2.1, encode_pbytes_length bv.2.2.2.1,
      encode_pbytes_length bv.2.2.2.2.2.2.1, encode_pbytes_length bv.2.2.2.2.2.2.2]
    have := hs.1; have := hs.2.2.1; have := hs.2.2.2.1; have := hs.2.2.2.2.2.2.1
    have := hs.2.2.2.2.2.2.2; dsimp only [AbsVal.Sat, e2eBaseAbs] at *; unfold bndAbsSum; omega
  have hHdrEnc : ∀ (ha : AV ℓ hdrT) (hv : (hdrT (ℓ := ℓ)).denote),
      AbsVal.Sat (e2eBaseAbs ℓ) w hdrT ha hv →
      (encode (hdrOfV (ℓ := ℓ) (Pt := X25519Pt) hv)).length ≤ 9 * hdrAbsSum ha + 100 := by
    intro ha hv hs
    have hop : (encode hv.2.2.2.1).length ≤ 33 := by
      cases hv.2.2.2.1 <;> [exact Nat.le_add_right 1 32; exact Nat.le_refl 33]
    have hpu : ∀ u : UInt32, (encode u).length = 32 := fun _ => rfl
    change (encode hv.1 ++ encode hv.2.1 ++ encode hv.2.2.1 ++
      encode hv.2.2.2.1 ++ encode hv.2.2.2.2.1 ++ encode hv.2.2.2.2.2).length ≤ _
    simp only [List.length_append, hpu]
    rw [encode_pbytes_length hv.1, encode_pbytes_length hv.2.1, encode_pbytes_length hv.2.2.2.2.2]
    have := hs.1; have := hs.2.1; have := hs.2.2.2.2.2
    dsimp only [AbsVal.Sat, e2eBaseAbs] at *; unfold hdrAbsSum; omega
  have hStep : ∀ {α β : Ty (e2eSig ℓ)} {t : SumTag} {al : AV ℓ α} {ar : AV ℓ β}
      {y : β.denote}, AbsVal.Sat (e2eBaseAbs ℓ) w (.sum α β) (t, al, ar) (.inr y) →
      AbsVal.Sat (e2eBaseAbs ℓ) w β ar y := fun {α β t al ar y} hs => by
    cases t <;> simp [AbsVal.Sat] at hs <;> exact hs
  have hInl : ∀ {α β : Ty (e2eSig ℓ)} {t : SumTag} {al : AV ℓ α} {ar : AV ℓ β}
      {y : α.denote}, AbsVal.Sat (e2eBaseAbs ℓ) w (.sum α β) (t, al, ar) (.inl y) →
      AbsVal.Sat (e2eBaseAbs ℓ) w α al y := fun {α β t al ar y} hs => by
    cases t <;> simp [AbsVal.Sat] at hs <;> exact hs
  have hTag : ∀ k : ℕ, k ≤ 13 → (encode k).length ≤ 10 := fun _ hk => encode_nat_len_le_10 (by omega)
  have h1 : ∀ (k : ℕ) (hk : k ≤ 13) (u : Fin S.N_id), (false :: false :: (encode k ++ encode u)).length ≤ n + 350 := fun k hk u => by
    simp only [List.length_cons, List.length_append]; have := hTag k hk; have := fFin u hS.1; omega
  have h2 : ∀ (k : ℕ) (hk : k ≤ 13) (u : Fin S.N_id) (j : Fin S.N_recv),
      (false :: false :: (encode k ++ encode u ++ encode j)).length ≤ n + 350 := fun k hk u j => by
    simp only [List.length_cons, List.length_append]; have := hTag k hk; have := fFin u hS.1; have := fFin j hS.2.1; omega
  have hSid : ∀ (k : ℕ) (hk : k ≤ 13) (sid : (sidT (ℓ := ℓ) S).denote),
      (false :: false :: (encode k ++ encode (sidOfV (ℓ := ℓ) (Pt := X25519Pt) sid))).length ≤ n + 350 := fun k hk sid => by
    simp only [List.length_cons, List.length_append]; have := hTag k hk; have := encode_sid_len_le_220 hS (sidOfV (ℓ := ℓ) (Pt := X25519Pt) sid); omega
  have hBndArm : ∀ (k : ℕ) (hk : k ≤ 13) {m1 m2 : ℕ} (u : Fin m1) (i : Fin m2)
      (hm1 : m1 ≤ 2 ^ 32) (hm2 : m2 ≤ 2 ^ 32)
      (ba : AV ℓ bundleT) (bv : (bundleT (ℓ := ℓ)).denote),
      AbsVal.Sat (e2eBaseAbs ℓ) w bundleT ba bv → 9 * bndAbsSum ba ≤ n →
      (false :: false :: (encode k ++ encode u ++ encode i ++
        encode (bundleOfV (ℓ := ℓ) (Pt := X25519Pt) bv))).length ≤ n + 350 := by
    intro k hk _ _ u i hm1 hm2 ba bv hs hc
    have hb := (hBndEnc ba bv hs).trans (Nat.add_le_add_right hc 110)
    have ht := hTag k hk; have hu := fFin u hm1; have hi := fFin i hm2
    simp only [List.length_cons, List.length_append]; omega
  have hHdrArm : ∀ (k : ℕ) (hk : k ≤ 13) {m1 m2 m3 : ℕ} (u : Fin m1) (j : Fin m2) (o : Fin m3)
      (hm1 : m1 ≤ 2 ^ 32) (hm2 : m2 ≤ 2 ^ 32) (hm3 : m3 ≤ 2 ^ 32)
      (ha : AV ℓ hdrT) (hv : (hdrT (ℓ := ℓ)).denote),
      AbsVal.Sat (e2eBaseAbs ℓ) w hdrT ha hv → 9 * hdrAbsSum ha ≤ n →
      (false :: false :: (encode k ++ encode u ++ encode j ++ encode o ++
        encode (hdrOfV (ℓ := ℓ) (Pt := X25519Pt) hv))).length ≤ n + 350 := by
    intro k hk _ _ _ u j o hm1 hm2 hm3 ha hv hs hc
    have hh := (hHdrEnc ha hv hs).trans (Nat.add_le_add_right hc 100)
    have ht := hTag k hk; have hu := fFin u hm1; have hj := fFin j hm2; have ho := fFin o hm3
    simp only [List.length_cons, List.length_append]; omega
  simp only [kiAbsIsNonRo, beq_iff_eq] at hNonRo
  rcases x with u | (u | (⟨u, j⟩ | (⟨u, j, o⟩ | (⟨u, i, b⟩ | (⟨u, i, b⟩ |
    (⟨k, j, o, h⟩ | (⟨k, j, l, h⟩ | (sid | (sec | (⟨⟩ | (sid | (sk | ⟨u, j⟩))))))))))))
  · exact ⟨rfl, h1 0 (by decide) u⟩
  · exact ⟨rfl, h1 1 (by decide) u⟩
  · exact ⟨rfl, h2 2 (by decide) u j⟩
  · refine ⟨rfl, ?_⟩; change (false :: false :: (encode (3 : ℕ) ++ encode u ++ encode j ++ encode o)).length ≤ _
    simp only [List.length_cons, List.length_append]; have := hTag 3 (by decide); have := fFin u hS.1; have := fFin j hS.2.1; have := fFin o hS.2.2.1; omega
  · exact ⟨rfl, hBndArm 4 (by decide) u i hS.1 hS.2.2.2.2.1 _ b (hInl (hStep (hStep (hStep (hStep hSat))))).2.2 hCap.1⟩
  · exact ⟨rfl, hBndArm 5 (by decide) u i hS.1 hS.2.2.2.2.2 _ b (hInl (hStep (hStep (hStep (hStep (hStep hSat)))))).2.2 hCap.2.1⟩
  · exact ⟨rfl, hHdrArm 6 (by decide) k j o hS.1 hS.2.1 hS.2.2.1 _ h (hInl (hStep (hStep (hStep (hStep (hStep (hStep hSat))))))).2.2.2 hCap.2.2.1⟩
  · exact ⟨rfl, hHdrArm 7 (by decide) k j l hS.1 hS.2.1 hS.2.2.2.1 _ h (hInl (hStep (hStep (hStep (hStep (hStep (hStep (hStep hSat)))))))).2.2.2 hCap.2.2.2.1⟩
  · exact ⟨rfl, hSid 8 (by decide) sid⟩
  · have hs := hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep hSat))))))))
    rcases h9 : a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨t9, _, _⟩
    rw [h9] at hNonRo hs; dsimp only at hNonRo; subst hNonRo; exact False.elim hs
  · refine ⟨rfl, ?_⟩; change (false :: false :: encode (10 : ℕ)).length ≤ _
    simp only [List.length_cons]; have := hTag 10 (by decide); omega
  · exact ⟨rfl, hSid 11 (by decide) sid⟩
  · refine ⟨rfl, ?_⟩
    have hs : 9 * sk.length ≤ n := (Nat.mul_le_mul_left 9 (hInl (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep (hStep hSat)))))))))))))).trans hCap.2.2.2.2
    change (false :: false :: (encode (12 : ℕ) ++ encode sk)).length ≤ _
    simp only [List.length_cons, List.length_append]; rw [encode_pbytes_length]; have := hTag 12 (by decide); omega
  · exact ⟨rfl, h2 13 (by decide) u j⟩

private theorem sat_keyIndRAbs_of_encode_le {ℓ w : ℕ} {kr : (keyIndRT (ℓ := ℓ)).denote}
    (hkr : (encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr)).length ≤ 2 ^ 17) :
    AbsVal.Sat (e2eBaseAbs ℓ) w keyIndRT (keyIndRAbs ℓ) kr := by
  have h15k : 2 ^ 17 ≤ 9 * 15000 + 1 := by norm_num
  have hPbList : ∀ (ls : List SignalPqxdh.Bytes), (encode ls).length ≤ 2 ^ 17 →
      ls.length ≤ 2 ^ 17 ∧ ∀ x ∈ ls, x.length ≤ 15000 := fun ls hls => by
    have haux : ∀ (l : List SignalPqxdh.Bytes), l.length ≤ (encode l).length ∧
        ∀ x ∈ l, 9 * x.length + 1 ≤ (encode l).length := fun l => by
      induction l with
      | nil => simp [encode_list_nil]
      | cons a as ih =>
          rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
            encode_pbytes_length]
          simp only [List.length_cons]
          exact ⟨by omega, fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hm <;> [omega; (have := ih.2 x hm; omega)]⟩
    have h := haux ls
    exact ⟨h.1.trans hls, fun x hx => by have := h.2 x hx; generalize (2 : ℕ) ^ 17 = P17 at h15k hls; omega⟩
  have hDrk : ∀ (dk : (drKeyT (ℓ := ℓ)).denote), (encode (drKeyOfV (ℓ := ℓ) (Pt := X25519Pt) dk)).length ≤ 2 ^ 17 →
      dk.1.length ≤ 15000 ∧ dk.2.1.length ≤ 15000 ∧ dk.2.2.length ≤ 15000 := fun dk hdk => by
    have he : (encode (drKeyOfV (ℓ := ℓ) (Pt := X25519Pt) dk)).length =
        (9 * dk.1.length + 1) + (9 * dk.2.1.length + 1) + (9 * dk.2.2.length + 1) := by
      change (encode dk.1 ++ encode dk.2.1 ++ encode dk.2.2).length = _
      simp only [List.length_append]; rw [encode_pbytes_length dk.1, encode_pbytes_length dk.2.1, encode_pbytes_length dk.2.2]
    generalize (2 : ℕ) ^ 17 = P17 at h15k hdk; omega
  have hTwo : ∀ (tag : ℕ) (a b : SignalPqxdh.Bytes), (encode tag ++ encode a ++ encode b).length ≤ 2 ^ 17 →
      a.length ≤ 15000 ∧ b.length ≤ 15000 := fun _ a b h => by
    simp only [List.length_append] at h; rw [encode_pbytes_length a, encode_pbytes_length b] at h
    generalize (2 : ℕ) ^ 17 = P17 at h15k h; exact ⟨by omega, by omega⟩
  have hOne : ∀ (tag : ℕ) (a : SignalPqxdh.Bytes), (encode tag ++ encode a).length ≤ 2 ^ 17 → a.length ≤ 15000 := fun _ a h => by
    simp only [List.length_append] at h; rw [encode_pbytes_length a] at h; generalize (2 : ℕ) ^ 17 = P17 at h15k h; omega
  rcases kr with ⟨⟩ | (⟨ik, s⟩ | (pk | (⟨ik, s⟩ | (bnd | (h | (⟨dk, h⟩ | (⟨⟩ | (dk | (⟨l1, l2, l3, l4⟩ | sk)))))))))
  · trivial
  · exact hTwo 1 ik s hkr
  · exact hOne 2 pk hkr
  · exact hTwo 3 ik s hkr
  · let b0 := bundleOfV (ℓ := ℓ) (Pt := X25519Pt) bnd
    change (encode (4 : ℕ) ++ encode b0).length ≤ _ at hkr; simp only [List.length_append] at hkr
    exact sat_bundleAbs_iff.2 (bundleBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) b0
      (by generalize (2 : ℕ) ^ 17 = P17 at h15k hkr; omega))
  · let h0 := hdrOfV (ℓ := ℓ) (Pt := X25519Pt) h
    change (encode (5 : ℕ) ++ encode h0).length ≤ _ at hkr; simp only [List.length_append] at hkr
    exact sat_hdrAbs_iff.2 (hdrBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) h0
      (by generalize (2 : ℕ) ^ 17 = P17 at h15k hkr; omega))
  · let dk0 := drKeyOfV (ℓ := ℓ) (Pt := X25519Pt) dk; let h0 := hdrOfV (ℓ := ℓ) (Pt := X25519Pt) h
    change (encode (6 : ℕ) ++ encode dk0 ++ encode h0).length ≤ _ at hkr; simp only [List.length_append] at hkr
    exact ⟨hDrk dk (by dsimp only [dk0] at hkr; omega), sat_hdrAbs_iff.2 (hdrBytesBounded_of_encode_le (ℓ := ℓ) (K := 15000) h0
      (by generalize (2 : ℕ) ^ 17 = P17 at h15k hkr; omega))⟩
  · trivial
  · change (encode (8 : ℕ) ++ encode (drKeyOfV (ℓ := ℓ) (Pt := X25519Pt) dk)).length ≤ _ at hkr
    simp only [List.length_append] at hkr; exact hDrk dk (by omega)
  · change (encode (9 : ℕ) ++ encode l1 ++ encode l2 ++ encode l3 ++ encode l4).length ≤ _ at hkr
    simp only [List.length_append] at hkr
    exact ⟨hPbList l1 (by omega), hPbList l2 (by omega), hPbList l3 (by omega), hPbList l4 (by omega)⟩
  · exact hOne 10 sk hkr

private def hop1IfHooks (S : Setup) (ℓ w n : ℕ) (isRo : Bool) :
    IfAbsHooks (E2EI S ℓ) (e2eBaseAbs ℓ) where
  smpVal := fun _ _ => AbsVal.bot (e2eBaseAbs ℓ) _
  smpWork := fun _ _ => 0
  smpCond := fun _ _ => False
  ansVal
    | .ki, _ => keyIndRAbs ℓ
    | .ctl, _ => (.any, ⟨2 ^ w - 1, false⟩)
    | .tr, _ | .ch, _ => (.any, (2 * ℓ + 7456540 : ℕ))
    | .dl, _ | .ij, _ => (.any, rrValAbs ℓ w)
    | .cr, _ => (.any, (18 * ℓ + 2 ^ 26 : ℕ))
  qDomCond
    | .ki, a => match isRo with
        | true => kiAbsIsRo a = true ∧ 9 * kiAbsRoSecCap a + 13 ≤ n
        | false => kiAbsIsNonRo a = true ∧ kiAbsNonRoBitBound n a
    | .ctl, _ => isRo = false
    | .tr, a | .ch, a | .cr, a => isRo = false ∧ a.1.cap < 2 ^ 190
    | .dl, a | .ij, a => isRo = false ∧ a.1.cap < 2 ^ 190 ∧ 9 * a.2.2 ≤ n + 9
  qWork
    | .ki, _ => match isRo with
        | true => 97 * (n + 1) + 60000006
        | false => 130 * (n + 351) + 390 * (18 * ℓ + 2 ^ 26) + 60000006
    | .ctl, _ => 130 * 223 + 390 * (18 * ℓ + 2 ^ 26) + 60000006
    | .tr, _ => 130 * (8 * ℓ + 911) + 390 * (18 * ℓ + 2 ^ 26) + 60000006
    | .ch, _ => 130 * (16 * ℓ + 911) + 390 * (18 * ℓ + 2 ^ 26) + 60000006
    | .dl, a | .ij, a => 130 * (@HMul.hMul ℕ ℕ ℕ _ 9 a.2.2 + 391) + 390 * (18 * ℓ + 2 ^ 26) + 60000006
    | .cr, _ => 130 * 387 + 390 * (18 * ℓ + 2 ^ 26) + 60000006

local macro "hop1_if_rw" S:ident ℓ:ident w:ident hw0:ident t:term:max hCond:ident : tactic =>
  `(tactic| (
    rw [hop1E2EQDom_iff $S $ℓ $w $hw0 _ $t $t (adapterIfaceHom_fTag_eq $S $ℓ $t) rfl,
        hop1E2ESiteD_q_eq $S $ℓ $w $hw0 _ $t $t (adapterIfaceHom_fTag_eq $S $ℓ $t) rfl]
    dsimp only [hop1IfHooks, cast] at $hCond ⊢))

private theorem hop1IfHooks_querySound {S : Setup} {ℓ qep w n : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (AIfW S ℓ w hwWin)}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {wq : ∀ g : (AIfW S ℓ w hwWin).Tag,
      ((AIfW S ℓ w hwWin).dom g).denote → ℕ}
    (hWq : Hop1WqBound S ℓ w (hwPos hwWin) wq) (isRo : Bool) :
    (hop1IfHooks S ℓ w n isRo).QuerySound w (hop1E2EAns S ℓ w (hwPos hwWin) A)
      (hop1E2EQDom S ℓ w (hwPos hwWin)
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (if isRo then 1 else 0)))
      (hop1E2ESiteD S ℓ w (hwPos hwWin) wq).q := by
  let hw0 := hwPos hwWin
  have hnIO_ge : n + 268435456 ≤ sessionIOBound ℓ qep n := by
    have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    rw [← h28]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    generalize (2 : ℕ) ^ 28 = P28; generalize (2 : ℕ) ^ 23 = P23; omega
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have hBijLen : ∀ (g' : _root_.ReductionDsl.E2EAdapterTag)
      (x : ((AIf S ℓ w hw0).dom (.inl (.inr (.inr g')))).denote),
      (encode ((adapterWireBijR S ℓ w hw0).toQ (.inl (.inr (.inr g'))) x)).length =
        1 + (encode (bhAdapterToQ S ℓ X25519Pt g' x)).length := fun g' x => by
    change (true :: encode (bhAdapterToQ S ℓ X25519Pt g' x)).length = _; rw [List.length_cons]; omega
  have hWorkOf : ∀ (g' : _root_.ReductionDsl.E2EAdapterTag)
      (x' : ((AIf S ℓ w hw0).dom (.inl (.inr (.inr g')))).denote) (B : ℕ),
      (encode (bhAdapterToQ S ℓ X25519Pt g' x')).length + 1 ≤ B →
      wq (.inl (.inr (.inr g'))) x' ≤ 130 * B + 390 * (18 * ℓ + 2 ^ 26) + 60000006 := fun g' x' B hB =>
    (hWq.2 (.inl (.inr (.inr g'))) trivial x').trans (by
      rw [hBijLen g' x']
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 130 (by omega)) _) _)
  have hCtAns : ∀ {y : Option Bytes}, (encode y).length ≤ 18 * ℓ + 2 ^ 26 →
      AbsVal.Sat (e2eBaseAbs ℓ) w (.opt (.base (.bytes 32))) (.any, (2 * ℓ + 7456540 : ℕ)) y := by
    rintro (_ | ct) hy
    · trivial
    · have hs : (encode (some ct)).length = 9 * ct.length + 2 := by
        change (true :: encode ct).length = _; rw [List.length_cons, encode_bytes_length]
      rw [hs] at hy; dsimp only [AbsVal.Sat, e2eBaseAbs]; omega
  have hRrAns : ∀ {y : (Ty.opt recvResultT).denote},
      rrFitsW w (Option.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)) y) →
      AbsVal.Sat (e2eBaseAbs ℓ) w (.opt recvResultT) (.any, rrValAbs ℓ w) y := by
    rintro (_ | (⟨⟩ | ⟨_, _, m?⟩)) hrr
    · trivial
    · trivial
    · dsimp only [rrFitsW, Option.map, recvResultDec] at hrr
      exact ⟨Nat.le_sub_one_of_lt hrr.1, Nat.le_sub_one_of_lt hrr.2, by cases m? <;> trivial⟩
  intro g a x _ hxSat hCond
  cases g with
  | ki =>
      hop1_if_rw S ℓ w hw0 (.ki) hCond
      have hKiAns := fun y hy => sat_keyIndRAbs_of_encode_le (w := w)
        (hA.1 x y ((hop1E2EAns_iff S ℓ w hw0 A .ki .ki (adapterIfaceHom_fTag_eq S ℓ .ki) rfl rfl x y).1 hy))
      cases isRo with
      | false =>
          obtain ⟨hk, hlen⟩ := encode_bh_ki_nonRo_of_sat hS hxSat hCond.1 hCond.2
          exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .ki x hk (by linarith),
            hWorkOf .ki x (n + 351) (by omega), hKiAns⟩
      | true =>
          obtain ⟨hk, hlen⟩ := encode_bh_ki_ro_of_sat hxSat hCond.1
          have hlen_n := hlen.trans hCond.2
          exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .ki x hk (by linarith),
            (hWq.1 x).trans (by rw [hBijLen .ki x]; linarith), hKiAns⟩
  | ctl =>
      hop1_if_rw S ℓ w hw0 (.ctl) hCond; subst hCond
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .ctl x)).length ≤ 222 := by
        change (false :: true :: encode (sidOfV (ℓ := ℓ) (Pt := X25519Pt) x)).length ≤ 222
        simp only [List.length_cons]; have := encode_sid_len_le_220 hS (sidOfV (ℓ := ℓ) (Pt := X25519Pt) x); omega
      refine ⟨hop1KindMatchDomPred_of_bhAdapterToQ .ctl x rfl (by linarith),
        hWorkOf .ctl x 223 (by omega), fun y hy => ?_⟩
      have hA_ctl := hA.2.1 x y ((hop1E2EAns_iff S ℓ w hw0 A .ctl .ctl (adapterIfaceHom_fTag_eq S ℓ .ctl) rfl rfl x y).1 hy)
      cases y with
      | none => trivial
      | some i =>
          have hni : (encode (some i)).length = 1 + (2 * (natToBits i).length + 2) := by
            change (true :: encode i).length = _; rw [List.length_cons, encode_nat_len_formula]; omega
          exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (lt_two_pow_natToBits_len i)
            (Nat.pow_le_pow_right (by decide) (by omega)))
  | tr =>
      hop1_if_rw S ℓ w hw0 (.tr) hCond; rcases hCond with ⟨rfl, hCap⟩; rcases x with ⟨i, p, m, r⟩
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .tr (i, p, m, r))).length ≤ 8 * ℓ + 910 := by
        have hi : (encode i).length ≤ 382 := encode_nat_len_le_of_lt_190 (lt_of_le_of_lt hxSat.1 hCap)
        have hm := encode_plain_length ℓ m; have hr := encode_opt_bv512_len_le r
        have hp : (encode (boolToParty p)).length = 1 := by cases p <;> rfl
        change (true :: (encode i ++ (false :: false :: false :: false ::
          (encode (boolToParty p) ++ (encode m ++ encode r))))).length ≤ _
        simp only [List.length_cons, List.length_append]; omega
      exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .tr (i, p, m, r) rfl (by linarith),
        hWorkOf .tr (i, p, m, r) (8 * ℓ + 911) (by omega),
        fun y hy => hCtAns (hA.2.2.1 _ y ((hop1E2EAns_iff S ℓ w hw0 A .tr .tr (adapterIfaceHom_fTag_eq S ℓ .tr) rfl rfl _ y).1 hy))⟩
  | ch =>
      hop1_if_rw S ℓ w hw0 (.ch) hCond; rcases hCond with ⟨rfl, hCap⟩; rcases x with ⟨i, p, m0, m1, r⟩
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .ch (i, p, m0, m1, r))).length ≤ 16 * ℓ + 910 := by
        have hi : (encode i).length ≤ 382 := encode_nat_len_le_of_lt_190 (lt_of_le_of_lt hxSat.1 hCap)
        have hm0 := encode_plain_length ℓ m0; have hm1 := encode_plain_length ℓ m1; have hr := encode_opt_bv512_len_le r
        have hp : (encode (boolToParty p)).length = 1 := by cases p <;> rfl
        change (true :: (encode i ++ (false :: false :: false :: true ::
          (encode (boolToParty p) ++ (encode m0 ++ (encode m1 ++ encode r)))))).length ≤ _
        simp only [List.length_cons, List.length_append]; omega
      exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .ch (i, p, m0, m1, r) rfl (by linarith),
        hWorkOf .ch (i, p, m0, m1, r) (16 * ℓ + 911) (by omega),
        fun y hy => hCtAns (hA.2.2.2.1 _ y ((hop1E2EAns_iff S ℓ w hw0 A .ch .ch (adapterIfaceHom_fTag_eq S ℓ .ch) rfl rfl _ y).1 hy))⟩
  | dl =>
      hop1_if_rw S ℓ w hw0 (.dl) hCond; rcases hCond with ⟨rfl, hCap, hca⟩; rcases x with ⟨i, p, c'⟩
      have hi : (encode i).length ≤ 382 := encode_nat_len_le_of_lt_190 (lt_of_le_of_lt hxSat.1 hCap)
      have hp : (encode (boolToParty p)).length = 1 := by cases p <;> rfl
      have hc : c'.length ≤ a.2.2 := hxSat.2.2
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .dl (i, p, c'))).length ≤ 9 * a.2.2 + 390 := by
        change (true :: (encode i ++ (false :: false :: true :: (encode (boolToParty p) ++ encode c')))).length ≤ _
        simp only [List.length_cons, List.length_append]; rw [encode_bytes_length]; omega
      exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .dl (i, p, c') rfl
          (hlen.trans ((Nat.add_le_add_right hca 390).trans (by omega))),
        hWorkOf .dl (i, p, c') (@HMul.hMul ℕ ℕ ℕ _ 9 a.2.2 + 391) (by exact Nat.add_le_add_right hlen 1),
        fun y hy => hRrAns (hA.2.2.2.2.1 _ y ((hop1E2EAns_iff S ℓ w hw0 A .dl .dl (adapterIfaceHom_fTag_eq S ℓ .dl) rfl rfl _ y).1 hy)).2⟩
  | ij =>
      hop1_if_rw S ℓ w hw0 (.ij) hCond; rcases hCond with ⟨rfl, hCap, hca⟩; rcases x with ⟨i, p, c'⟩
      have hi : (encode i).length ≤ 382 := encode_nat_len_le_of_lt_190 (lt_of_le_of_lt hxSat.1 hCap)
      have hp : (encode (boolToParty p)).length = 1 := by cases p <;> rfl
      have hc : c'.length ≤ a.2.2 := hxSat.2.2
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .ij (i, p, c'))).length ≤ 9 * a.2.2 + 390 := by
        change (true :: (encode i ++ (false :: true :: (encode (boolToParty p) ++ encode c')))).length ≤ _
        simp only [List.length_cons, List.length_append]; rw [encode_bytes_length]; omega
      exact ⟨hop1KindMatchDomPred_of_bhAdapterToQ .ij (i, p, c') rfl
          (hlen.trans ((Nat.add_le_add_right hca 390).trans (by omega))),
        hWorkOf .ij (i, p, c') (@HMul.hMul ℕ ℕ ℕ _ 9 a.2.2 + 391) (by exact Nat.add_le_add_right hlen 1),
        fun y hy => hRrAns (hA.2.2.2.2.2.1 _ y ((hop1E2EAns_iff S ℓ w hw0 A .ij .ij (adapterIfaceHom_fTag_eq S ℓ .ij) rfl rfl _ y).1 hy)).2⟩
  | cr =>
      hop1_if_rw S ℓ w hw0 (.cr) hCond; rcases hCond with ⟨rfl, hCap⟩; rcases x with ⟨i, p⟩
      have hlen : (encode (bhAdapterToQ S ℓ X25519Pt .cr (i, p))).length ≤ 386 := by
        have hi : (encode i).length ≤ 382 := encode_nat_len_le_of_lt_190 (lt_of_le_of_lt hxSat.1 hCap)
        have hp : (encode (boolToParty p)).length = 1 := by cases p <;> rfl
        change (true :: (encode i ++ (true :: encode (boolToParty p)))).length ≤ _
        simp only [List.length_cons, List.length_append]; omega
      refine ⟨hop1KindMatchDomPred_of_bhAdapterToQ .cr (i, p) rfl (by linarith),
        hWorkOf .cr (i, p) 387 (by omega), fun y hy => ?_⟩
      have hA_cr := hA.2.2.2.2.2.2 _ y ((hop1E2EAns_iff S ℓ w hw0 A .cr .cr (adapterIfaceHom_fTag_eq S ℓ .cr) rfl rfl _ y).1 hy)
      cases y with
      | none => trivial
      | some g =>
          have hs : (encode (some g)).length = 1 + (encode g).length := by
            change (true :: encode g).length = _; rw [List.length_cons]; omega
          rw [hs] at hA_cr; exact (Nat.le_add_left _ 1).trans hA_cr

private theorem hop1IfHooks_queryWork_kind1_sound {S : Setup} {ℓ w n : ℕ}
    (hwWin : RAMWordWindow w)
    {wq : ∀ g : (AIfW S ℓ w hwWin).Tag,
      ((AIfW S ℓ w hwWin).dom g).denote → ℕ}
    (hWq : Hop1WqBound S ℓ w (hwPos hwWin) wq) :
    ∀ g a x, AbsVal.Sat (e2eBaseAbs ℓ) w ((E2EI S ℓ).dom g) a x →
      (hop1IfHooks S ℓ w n true).qDomCond g a →
      (hop1E2ESiteD S ℓ w (hwPos hwWin) wq).q g x ≤ (hop1IfHooks S ℓ w n true).qWork g a := by
  let hw0 := hwPos hwWin; intro g a x hxSat hCond
  cases g with
  | ki =>
      rw [hop1E2ESiteD_q_eq S ℓ w hw0 _ .ki .ki (adapterIfaceHom_fTag_eq S ℓ .ki) rfl]
      dsimp only [hop1IfHooks] at hCond ⊢
      obtain ⟨_, hlen⟩ := encode_bh_ki_ro_of_sat hxSat hCond.1
      have hbij : (encode ((adapterWireBijR S ℓ w hw0).toQ (.inl (.inr (.inr .ki))) x)).length =
          1 + (encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length := by
        change (true :: encode (bhAdapterToQ S ℓ X25519Pt .ki x)).length = _; rw [List.length_cons]; omega
      have h2 := hCond.2; exact (hWq.1 x).trans (by rw [hbij]; linarith)
  | ctl => cases hCond
  | tr | ch | dl | ij | cr => cases hCond.1

/-! ### §4d. Modular `absint_expr` Certificates for Sub-Expressions -/

local macro "e2e_base_dsimp" : tactic =>
  `(tactic| dsimp only [e2eBaseAbs, PB, PU32, B, U8, U32, U64, BV128, BV256, BV512, PlainT,
    GhostStT, BinStT, hdrT, bundleT, recvResultT, rrValAbs, hdrAbs, bundleAbs, bundleAbs6, instMetaAbs])

private theorem autoExpr_isRoQueryExpr_ro {S : Setup} {ℓ w : ℕ}
    {opW : ∀ o, ((E2EO ℓ).dom o).denote → ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {e : Expr (E2EO ℓ) Γ (keyIndQT S)} {secCap : ℕ}
    (he : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε e (kiRoAbs S ℓ secCap) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε (isRoQueryExpr e) BoolAbs.tt 0 := by
  unfold isRoQueryExpr; absint_expr (noOpHooks ℓ) (fun _ _ _ _ _ h => False.elim h)

private theorem autoExpr_isRoQueryExpr_nonRo {S : Setup} {ℓ w : ℕ}
    {opW : ∀ o, ((E2EO ℓ).dom o).denote → ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {e : Expr (E2EO ℓ) Γ (keyIndQT S)}
    {b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap : ℕ}
    (he : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε e
      (kiNonRoAbs S ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε (isRoQueryExpr e) BoolAbs.ff 0 := by
  unfold isRoQueryExpr; absint_expr (noOpHooks ℓ) (fun _ _ _ _ _ h => False.elim h)

private theorem autoExpr_sidEqExpr {S : Setup} {ℓ w nIO : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {s₁ s₂ : Expr (E2EO ℓ) Γ (sidT S)}
    (hs₁ : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε s₁ (sidAbs S ℓ) 0)
    (hs₂ : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε s₂ (sidAbs S ℓ) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε
      (sidEqExpr s₁ s₂) BoolAbs.top 30000 := by
  have h16 := fits_small_op_io hwWin (le_refl 16); obtain ⟨hId, hRecv, hOpk, hNoOpk, hSOpk, hSNo⟩ := hS
  unfold sidEqExpr
  absint_expr (hop1OpHooks ℓ w nIO) (hop1OpHooks_sound hwWin hℓ)
    hooks:= (dsimp only [hop1OpHooks, hop1PureOpVal, hop1PureOpIo, hop1PureOpWork, hop1PureOpCond,
      e2eAdapterOps, Ops.sum, e2ePureOps, E2EPureOp.cod, Sum.elim])
    leaf:= (omega)

private theorem autoExpr_initRegIdExpr {S : Setup} {ℓ w nIO : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {s : Expr (E2EO ℓ) Γ (sidT S)}
    (hs : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε s (sidAbs S ℓ) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε (initRegIdExpr s) () 25000 := by
  have h16 := fits_small_op_io hwWin (le_refl 16); have hId := hS.1
  have fId := fits_of_lt_64 hwWin (lt_of_le_of_lt hId (by norm_num))
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  unfold initRegIdExpr
  absint_expr (hop1OpHooks ℓ w nIO) (hop1OpHooks_sound hwWin hℓ)
    hooks:= (dsimp only [hop1OpHooks, hop1PureOpVal, hop1PureOpIo, hop1PureOpWork, hop1PureOpCond,
      e2eAdapterOps, Ops.sum, e2ePureOps, E2EPureOp.cod, Sum.elim])
    leaf:= (omega)

private theorem autoExpr_stepBaseMirrorHop1Expr {S : Setup} {ℓ w : ℕ} {b : QueryBudget}
    {opW : ∀ o, ((E2EO ℓ).dom o).denote → ℕ}
    {b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap : ℕ} (hbFit : b.q_total + 1 < 2 ^ w)
    (hb1 : b1 ≤ 2 ^ (w - 20)) (hb2 : b2 ≤ 2 ^ (w - 20)) (hb3 : b3 ≤ 2 ^ (w - 20))
    (hb4 : b4 ≤ 2 ^ (w - 20)) (hb5 : b5 ≤ 2 ^ (w - 20)) (hb6 : b6 ≤ 2 ^ (w - 20))
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {drv : Expr (E2EO ℓ) Γ (drvMirrorTy S ℓ)}
    {kq : Expr (E2EO ℓ) Γ (keyIndQT S)}
    {kr : Expr (E2EO ℓ) Γ keyIndRT}
    (hdrv : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε drv (drvMirrorAbs S ℓ b w) 0)
    (hkq : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε kq (kiNonRoAbs S ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap) 0)
    (hkr : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε kr (keyIndRAbs ℓ) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) opW ε (stepBaseMirrorHop1Expr S b drv kq kr) (drvMirrorAbs S ℓ b w) 0 := by
  have fM : ∀ x, x ≤ b.q_total → Fits w x := fun _ hx => lt_of_le_of_lt hx (Nat.lt_of_succ_lt hbFit)
  have fM1 : ∀ x, x ≤ b.q_total → Fits w (x + 1) := fun _ hx => lt_of_le_of_lt (Nat.succ_le_succ hx) hbFit
  have ⟨hMid, hMspk, hMopk, hMsend⟩ := m_on_le_qtotal S b
  unfold stepBaseMirrorHop1Expr
  absint_expr (noOpHooks ℓ) (fun _ _ _ _ _ h => False.elim h)
    leaf:= (
      first
      | exact fM _ hMid | exact fM _ hMspk | exact fM _ hMopk
      | exact fM _ hMsend | exact fM1 _ hMid | exact fM1 _ hMspk | exact fM1 _ hMopk | exact fM1 _ hMsend)

private theorem add_max_le {a b c d : ℕ} (h1 : a + b ≤ d) (h2 : a + c ≤ d) : a + max b c ≤ d := by
  cases le_total b c <;> [rwa [max_eq_right ‹_›]; rwa [max_eq_left ‹_›]]

private theorem autoExpr_guardPromoteHop1Expr {S : Setup} {ℓ w nIO : ℕ} {b : QueryBudget}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hbFit : b.q_total + 1 < 2 ^ w)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AbsEnv (e2eBaseAbs ℓ) Γ}
    {drv : Expr (E2EO ℓ) Γ (drvMirrorTy S ℓ)}
    {sid : Expr (E2EO ℓ) Γ (sidT S)}
    (hdrv : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε drv (drvMirrorAbs S ℓ b w) 0)
    (hsid : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε sid (sidAbs S ℓ) 0) :
    AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (e2eOpWeight ℓ w) ε (guardPromoteHop1Expr S b drv sid)
      (.any, instMetaAbs ℓ)
      (M_send_on S b * 30000 + M_spk_on S b * 6000000 + M_id_on S b * 500000 + M_opk_on S b * 600000 + 70000) := by
  have h16 := fits_small_op_io hwWin (le_refl 16)
  have hPbFit : Fits w (opFitsK * w * ((475 + 2 ^ (w - 20) / 32) + 1)) := by
    show opFitsK * w * _ < 2 ^ w
    have hpow20 := two_pow_eq_1048576_mul hwWin.1
    have h44 : 1500000 ≤ 2 ^ (w - 20) :=
      (by norm_num : 1500000 ≤ 2 ^ 44).trans (Nat.pow_le_pow_right (by decide) (by have := hwWin.1; omega))
    have hkw : opFitsK * w ≤ 3072 := by unfold opFitsK; have := hwWin.2; omega
    have hmul := Nat.mul_le_mul_right ((475 + 2 ^ (w - 20) / 32) + 1) hkw
    generalize 2 ^ (w - 20) = P at hpow20 h44 hmul; omega
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f232 : Fits w (2 ^ 32) := fits_of_lt_64 hwWin (by norm_num)
  have hId := hS.1; have hRecv := hS.2.1; have hOpk := hS.2.2.1
  have fId := fits_of_lt_64 hwWin (lt_of_le_of_lt hId (by norm_num))
  have fRecv := fits_of_lt_64 hwWin (lt_of_le_of_lt hRecv (by norm_num))
  have fOpk := fits_of_lt_64 hwWin (lt_of_le_of_lt hOpk (by norm_num))
  have fM : ∀ x, x ≤ b.q_total → Fits w x := fun _ hx => lt_of_le_of_lt hx (Nat.lt_of_succ_lt hbFit)
  have ⟨hMid, hMspk, hMopk, hMsend⟩ := m_on_le_qtotal S b
  have hSidLem := @autoExpr_sidEqExpr S ℓ w nIO hwWin hS hℓ
  have hInitLem := @autoExpr_initRegIdExpr S ℓ w nIO hwWin hS hℓ
  unfold guardPromoteHop1Expr
  absint_expr (hop1OpHooks ℓ w nIO) (hop1OpHooks_sound hwWin hℓ)
    hooks:= (dsimp only [hop1OpHooks, hop1PureOpVal, hop1PureOpIo, hop1PureOpWork, hop1PureOpCond,
      e2eAdapterOps, Ops.sum, e2ePureOps, E2EPureOp.cod, Sum.elim])
    join:= (dsimp only [AbsVal.join, BoolAbs.join, e2eBaseAbs])
    lemmas:=[hSidLem, hInitLem]
    leaf:= (
      first
      | exact fM _ hMid | exact fM _ hMspk
      | exact fM _ hMopk | exact fM _ hMsend | linarith
      | (dsimp only [PNat.val_ofNat]; apply add_max_le (by linarith); rw [← Nat.add_assoc];
         apply add_max_le <;> linarith))

/-! ### §4e. Computable `checkCompRefined` / `checkDynRefined` & `absint_comp` Certificates -/

private def noIfHooks (S : Setup) (ℓ : ℕ) :
    IfAbsHooks (E2EI S ℓ) (e2eBaseAbs ℓ) where
  smpVal := fun _ _ => AbsVal.bot (e2eBaseAbs ℓ) _
  smpWork := fun _ _ => 0
  smpCond := fun _ _ => False
  ansVal := fun _ _ => AbsVal.bot (e2eBaseAbs ℓ) _
  qDomCond := fun _ _ => False
  qWork := fun _ _ => 0

private theorem autoOK_e2e_init (S : Setup) (ℓ w : ℕ) (b : QueryBudget) (qStart : ℕ)
    (hwWin : RAMWordWindow w)
    (A : AnsPred (AIfW S ℓ w hwWin))
    (Q : ∀ g : (AIfW S ℓ w hwWin).Tag,
      ((AIfW S ℓ w hwWin).dom g).denote → Prop)
    (wq : ∀ g : (AIfW S ℓ w hwWin).Tag,
      ((AIfW S ℓ w hwWin).dom g).denote → ℕ) :
    AutoOK w (e2eEnc ℓ) (e2eBaseAbs ℓ)
      (hop1E2EAns S ℓ w (hwPos hwWin) A) (hop1E2EQDom S ℓ w (hwPos hwWin) Q)
      (hop1E2ESiteD S ℓ w (hwPos hwWin) wq) (.cons () .nil)
      (HProg S ℓ b qStart).init
      ((), hop1StateAbs S ℓ b w) 50000 :=
  autoOK_of_checkCompRefined (w := w) (H := noOpHooks ℓ) (G := noIfHooks S ℓ)
    (fun _ _ _ _ _ h => False.elim h) (fun _ _ _ _ _ h => False.elim h)
    (fun _ _ _ _ _ h => False.elim h) (.cons () .nil)
    (HProg S ℓ b qStart).init ((), hop1StateAbs S ℓ b w) 50000 (by
      dsimp only [cliAdapterHop1Prog, cliToModelAdapterProg, checkCompRefined, analyzeExpr,
        hop1StateAbs, drvMirrorAbs, instMetaAbs, hdrAbs, bundleAbs, sidAbs, AbsVal.bot,
        BoolAbs.bot, BoolAbs.ofBool, OptTag.bot, SumTag.bot, AbsVal.Le, NatAbs.Le, BoolAbs.Le,
        OptTag.Le, SumTag.Le, e2eBaseAbs]
      repeat' (apply And.intro)
      all_goals (first | trivial | exact Nat.zero_le _))

private theorem dynX_e2e_finish_le (S : Setup) (ℓ w : ℕ) (b : QueryBudget) (qStart : ℕ)
    (hw0 : 0 < w) (A : AnsPred (AIf S ℓ w hw0))
    (wq : ∀ g : (AIf S ℓ w hw0).Tag, ((AIf S ℓ w hw0).dom g).denote → ℕ)
    (s₀ : (CliSt S ℓ).denote) (bOut : Bool) :
    dynX (hop1E2EAns S ℓ w hw0 A) (hop1E2ESiteD S ℓ w hw0 wq)
      (HProg S ℓ b qStart).finish (.cons s₀ (.cons bOut .nil)) ≤ 5000 :=
  autoDyn_of_checkDynRefined (B := e2eBaseAbs ℓ) w (G := noIfHooks S ℓ) (fun _ _ _ _ h => False.elim h)
    (.cons none (.cons none .nil)) (HProg S ℓ b qStart).finish 5000
    (by dsimp only [cliAdapterHop1Prog, cliToModelAdapterProg, checkDynRefined, analyzeDynExpr,
          OptAbsEnv.get]; exact ⟨trivial, Nat.zero_le _⟩)
    (.cons s₀ (.cons bOut .nil)) ⟨trivial, trivial, trivial⟩

private theorem dynX_e2e_handle_roQuery_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (AIfW S ℓ w hwWin)}
    {qc : QueryCode (AIfW S ℓ w hwWin)}
    (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) (s₀ : (CliSt S ℓ).denote)
    (sec : SignalPqxdh.Bytes)
    (hlen : (encode (.inl (.inl (.roQuery (S := S) sec)) : (BhCliGA S ℓ).Domain)).length ≤ n) :
    let hw0 := hwPos hwWin
    dynX (hop1E2EAns S ℓ w hw0 A) (hop1E2ESiteD S ℓ w hw0 (fun g x => qc.XQ g x + 6))
      (HHand S ℓ b qStart)
      (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w (.inl (.inl (.roQuery sec))))) .nil)) ≤
      97 * (n + 1) + 60000006 := by
  have hsec_len : 9 * sec.length + 13 ≤ n := by
    have h9 := encode_nat9_len
    change (false :: false :: (encode (9 : ℕ) ++ encode sec)).length ≤ n at hlen
    simp only [List.length_cons, List.length_append, h9] at hlen; rw [encode_pbytes_length] at hlen; omega
  have hStepR : ∀ {Γ t u v} {ε : OptAbsEnv (e2eBaseAbs ℓ) Γ}
      {e : Expr (E2EO ℓ) Γ (.sum t u)}
      {l : Expr (E2EO ℓ) (t :: Γ) v}
      {r : Expr (E2EO ℓ) (u :: Γ) v} {al ar out},
      analyzeDynExpr (B := e2eBaseAbs ℓ) ε e = (some (.inr, al, ar), 0, True) →
      analyzeDynExpr (B := e2eBaseAbs ℓ) (.cons (some ar) ε) r = (out, 0, True) →
      analyzeDynExpr (B := e2eBaseAbs ℓ) ε (.caseSum e l r) = (out, 0, True) := fun he hr => by
    dsimp only [analyzeDynExpr]; rw [he]; dsimp only; rw [hr]; dsimp only; rw [true_and]
  have hStepL : ∀ {Γ t u v} {ε : OptAbsEnv (e2eBaseAbs ℓ) Γ}
      {e : Expr (E2EO ℓ) Γ (.sum t u)}
      {l : Expr (E2EO ℓ) (t :: Γ) v}
      {r : Expr (E2EO ℓ) (u :: Γ) v} {al ar out},
      analyzeDynExpr (B := e2eBaseAbs ℓ) ε e = (some (.inl, al, ar), 0, True) →
      analyzeDynExpr (B := e2eBaseAbs ℓ) (.cons (some al) ε) l = (out, 0, True) →
      analyzeDynExpr (B := e2eBaseAbs ℓ) ε (.caseSum e l r) = (out, 0, True) := fun he hl => by
    dsimp only [analyzeDynExpr]; rw [he]; dsimp only; rw [hl]; dsimp only; rw [true_and]
  have hRoEq : analyzeDynExpr (B := e2eBaseAbs ℓ)
      (.cons (some (kiRoAbs S ℓ sec.length))
        (.cons (some (SumTag.inl, kiRoAbs S ℓ sec.length, sidAbs S ℓ))
          (.cons none (.cons (some (hop1QueryAbsKind1 S ℓ sec.length)) .nil))) :
        OptAbsEnv (e2eBaseAbs ℓ) [keyIndQT S, .sum (keyIndQT S) (sidT S),
          CliSt S ℓ, (E2EC S ℓ).Q])
      (isRoQueryExpr (O := E2EO ℓ) .v0) = (some BoolAbs.tt, 0, True) := by
    unfold isRoQueryExpr
    exact hStepR rfl (hStepR rfl (hStepR rfl (hStepR rfl (hStepR rfl
      (hStepR rfl (hStepR rfl (hStepR rfl (hStepR rfl (hStepL rfl rfl)))))))))
  exact autoDyn_of_checkDynRefined (B := e2eBaseAbs ℓ) w (G := hop1IfHooks S ℓ w n true)
    (hop1IfHooks_queryWork_kind1_sound hwWin ⟨fun x => Nat.add_le_add_right (hQ.1 x) 6,
      fun g hg x => Nat.add_le_add_right (hQ.2 g hg x) 6⟩)
    (.cons none (.cons (some (hop1QueryAbsKind1 S ℓ sec.length)) .nil))
    (HHand S ℓ b qStart) (97 * (n + 1) + 60000006)
    (by
      dsimp only [cliAdapterHop1Handle, Expr.v1, Var.zero, Var.succ, checkDynRefined, analyzeDynExpr,
        OptAbsEnv.get]
      refine ⟨trivial, ?_⟩
      dsimp only [cliAdapterKiOrCtlArmHop1, checkDynRefined, analyzeDynExpr, OptAbsEnv.get]
      refine ⟨trivial, ?_⟩; rw [hRoEq]
      dsimp only [cliQuery, Expr.v0, Expr.v3, Var.zero, Var.succ, checkDynRefined, analyzeDynExpr,
        OptAbsEnv.get, hop1IfHooks, kiAbsIsRo, kiAbsRoSecCap]
      exact ⟨trivial, trivial, ⟨rfl, hsec_len⟩, by omega, ⟨trivial, trivial⟩, by omega⟩)
    (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w (.inl (.inl (.roQuery sec))))) .nil))
    ⟨trivial, le_refl _, trivial⟩

local macro "hop1_hooks_dsimp" : tactic =>
  `(tactic| dsimp only [hop1OpHooks, hop1PureOpVal, hop1PureOpIo, hop1PureOpWork, hop1PureOpCond,
    hop1IfHooks, kiAbsIsRo, kiAbsRoSecCap, kiAbsIsNonRo, kiAbsNonRoBitBound, bndAbsSum, hdrAbsSum,
    e2eAdapterOps, Ops.sum, e2ePureOps, E2EPureOp.cod, Sum.elim, e2eAdapterIface,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface])

private abbrev hop1HandleCap (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart n : ℕ) : ℕ :=
  16000 * (HProg S ℓ b qStart).handle.cost + 210 * n + 125000000000
private abbrev trQAbs (ℓ : ℕ) : AV ℓ (.prod .bool (.prod PlainT (.opt BV512))) :=
  (BoolAbs.top, ((), (.any, ())))
private abbrev chQAbs (ℓ : ℕ) :
    AV ℓ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) :=
  (BoolAbs.top, ((), ((), (.any, ()))))
private abbrev dlIjQAbs (ℓ cCap : ℕ) : AV ℓ (.prod .bool (.base (.bytes 32))) :=
  (BoolAbs.top, cCap)

private theorem smIdx_lt_2_190 {w qStart : ℕ} (hwWin : RAMWordWindow w)
    (hqSub2 : qStart ≤ 2 ^ (w - 2)) : min (2 ^ (w - 2)) (qStart - 1) < 2 ^ 190 := by
  have hpow : 2 ^ (w - 2) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) (by have := hwWin.2; omega)
  have hpos : 0 < 2 ^ 190 := Nat.pow_pos (by decide); have h1 := Nat.min_le_right (2 ^ (w - 2)) (qStart - 1)
  generalize (2 : ℕ) ^ 190 = P190 at hpow hpos ⊢; generalize (2 : ℕ) ^ (w - 2) = Q2 at hqSub2 hpow h1 ⊢; omega

private abbrev k0IjCrT (ℓ : ℕ) : Ty (e2eSig ℓ) := .sum (.prod .bool (B 32)) .bool
private abbrev k0DlRestT (ℓ : ℕ) : Ty (e2eSig ℓ) := .sum (.prod .bool (B 32)) (k0IjCrT ℓ)
private abbrev k0ChRestT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .sum (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) (k0DlRestT ℓ)

private abbrev dlArmBranch (S : Setup) (ℓ : ℕ) (isBob : Bool) :=
  match cliAdapterDlArm S ℓ x25519DecT x25519EncT with | .ite _ b a => if isBob then b else a | c => c
private abbrev ijArmBranch (S : Setup) (ℓ : ℕ) (isBob : Bool) :=
  match cliAdapterIjArm S ℓ x25519DecT x25519EncT with | .ite _ b a => if isBob then b else a | c => c
private abbrev ijBobNone (S : Setup) (ℓ : ℕ) :=
  match ijArmBranch S ℓ true with | .caseOpt _ n _ => n | c => c
private abbrev ijBobSome (S : Setup) (ℓ : ℕ) :
    Comp (E2EO ℓ) (E2EI S ℓ)
      [B 32, .prod .bool (B 32), k0IjCrT ℓ, k0DlRestT ℓ, k0ChRestT ℓ, .prod .nat (smQT (ℓ := ℓ)),
        CliSt S ℓ, (E2EC S ℓ).Q]
      (.prod (E2EC S ℓ).R (CliSt S ℓ)) :=
  match ijArmBranch S ℓ true with
  | .caseOpt (t := Ty.base (S := e2eSig ℓ) (.bytes 32)) _ _ s => s
  | _ => .ret (.pair (.inl (.inr .none)) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))

private theorem autoOK_e2e_handle_kind1 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n secCap : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {wq : ∀ g : (AIfW S ℓ w hwWin).Tag, ((AIfW S ℓ w hwWin).dom g).denote → ℕ}
    (hWq : Hop1WqBound S ℓ w (hwPos hwWin) wq) (hSec : 9 * secCap + 13 ≤ n) :
    AutoOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (hop1E2EAns S ℓ w (hwPos hwWin) A)
      (hop1E2EQDom S ℓ w (hwPos hwWin) (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) 1))
      (hop1E2ESiteD S ℓ w (hwPos hwWin) wq)
      (.cons (hop1StateAbs S ℓ b w) (.cons (hop1QueryAbsKind1 S ℓ secCap) .nil))
      (HHand S ℓ b qStart)
      (hop1RespAbs S ℓ w, hop1StateAbs S ℓ b w) (97 * (n + 1) + 60000006) := by
  have hCapsKiR := caps_keyIndRAbs (ℓ := ℓ) hwWin
  have hRoLem := @autoExpr_isRoQueryExpr_ro S ℓ w (e2eOpWeight ℓ w)
  absint_comp (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1IfHooks S ℓ w n true)
    (hop1OpHooks_sound hwWin hℓ) (fun _ _ _ _ _ h => False.elim h)
    (hop1IfHooks_querySound hwWin hS hℓ hA hWq true)
    hooks:= (hop1_hooks_dsimp) lemmas:=[hRoLem] leaf:= (linarith)

section Kind0Arms

variable {S : Setup} {ℓ qep : ℕ} {b : QueryBudget} {qStart qDR w n : ℕ}
  {hwWin : RAMWordWindow w} (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
  (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
  {A : AnsPred (AIfW S ℓ w hwWin)}
  (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
  {wq : ∀ g : (AIfW S ℓ w hwWin).Tag,
    ((AIfW S ℓ w hwWin).dom g).denote → ℕ}

private noncomputable abbrev k0Ans := hop1E2EAns S ℓ w (hwPos hwWin) A
private noncomputable abbrev k0QDom :=
  hop1E2EQDom S ℓ w (hwPos hwWin) (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) 0)
private noncomputable abbrev k0Site := hop1E2ESiteD S ℓ w (hwPos hwWin) wq

private abbrev k0SmTail (q0 : AV ℓ (E2EC S ℓ).Q)
    (smQ0 : AV ℓ (smQT (ℓ := ℓ))) :=
  AbsEnv.cons (t := .prod .nat (smQT (ℓ := ℓ)))
    (NatAbs.mk (min (2 ^ (w - 2)) (qStart - 1)) false, smQ0)
    (.cons (hop1StateAbs S ℓ b w) (.cons q0 .nil))

private abbrev k0DlTail (q0 : AV ℓ (E2EC S ℓ).Q)
    (smQ0 : AV ℓ (smQT (ℓ := ℓ)))
    (aChRest : AV ℓ (k0ChRestT ℓ)) (aDlRest : AV ℓ (k0DlRestT ℓ)) :=
  AbsEnv.cons aDlRest (.cons aChRest (k0SmTail (b := b) (qStart := qStart) (w := w) q0 smQ0))

private abbrev k0IjTail (cCap : ℕ) (q0 : AV ℓ (E2EC S ℓ).Q)
    (smQ0 : AV ℓ (smQT (ℓ := ℓ)))
    (aChRest : AV ℓ (k0ChRestT ℓ)) (aDlRest : AV ℓ (k0DlRestT ℓ))
    (aIjCr : AV ℓ (k0IjCrT ℓ)) :=
  AbsEnv.cons (dlIjQAbs ℓ cCap)
    (.cons aIjCr (k0DlTail (b := b) (qStart := qStart) (w := w) q0 smQ0 aChRest aDlRest))

local notation "K0OK'" ε:arg c:arg =>
  AutoOKAcc w (e2eEnc ℓ) (e2eBaseAbs ℓ) (k0Ans (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (A := A))
    (k0QDom (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n) (hwWin := hwWin))
    (k0Site (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (wq := wq))
    ε c (hop1RespAbs S ℓ w, hop1StateAbs S ℓ b w) 0 (hop1HandleCap S ℓ b qStart n)
local notation "K0OKAcc'" ε:arg c:arg acc:arg =>
  AutoOKAcc w (e2eEnc ℓ) (e2eBaseAbs ℓ) (k0Ans (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (A := A))
    (k0QDom (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n) (hwWin := hwWin))
    (k0Site (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (wq := wq))
    ε c (hop1RespAbs S ℓ w, hop1StateAbs S ℓ b w) acc (hop1HandleCap S ℓ b qStart n)
local notation "k0Sm'" => k0SmTail (b := b) (qStart := qStart) (w := w)
local notation "k0Dl'" => k0DlTail (b := b) (qStart := qStart) (w := w)
local notation "k0Ij'" => k0IjTail (b := b) (qStart := qStart) (w := w)
local notation "HWq'" => Hop1WqBound S ℓ w (hwPos hwWin) wq
local notation "Q0T'" => AbsVal (e2eBaseAbs ℓ) (_root_.ReductionDsl.GameCodec.Q (e2eAdapterCodec S ℓ bhCtlUnStart))
local notation "SmQ'" => AbsVal (e2eBaseAbs ℓ) (smQT (ℓ := ℓ))
local notation "ChR'" => AbsVal (e2eBaseAbs ℓ) (k0ChRestT ℓ)
local notation "DlR'" => AbsVal (e2eBaseAbs ℓ) (k0DlRestT ℓ)
local notation "IjC'" => AbsVal (e2eBaseAbs ℓ) (k0IjCrT ℓ)

include hwWin hS hℓ hWC hA

private theorem autoOK_e2e_ki_kind0 (hWq : HWq') (q0 : Q0T') (b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap : ℕ)
    (aKiCtl : AV ℓ (.sum (keyIndQT S) (sidT S)))
    (hBnd : 9 * (b1 + b2 + b3 + b4 + b5 + b6) ≤ n) (hHdr : 9 * (h1 + h2 + h3) ≤ n) (hReg : 9 * regCap ≤ n) :
    K0OK' (.cons (kiNonRoAbs S ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap) (.cons aKiCtl (.cons (hop1StateAbs S ℓ b w) (.cons q0 .nil))))
      (.ite (isRoQueryExpr .v0) (.bind (cliQuery E2EAdapterTag.ki .v0) (.ret (.pair (.inl (.inl .v0)) .v3)))
        (.bind (cliQuery E2EAdapterTag.ki .v0)
          (.ret (.pair (.inl (.inl .v0)) (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (stepBaseMirrorHop1Expr S b (.snd (.snd .v3)) .v1 .v0))))))) := by
  obtain ⟨_, _, hqTotFit, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hbFit : b.q_total + 1 < 2 ^ w := by omega
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h106 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have hCapsKiR := caps_keyIndRAbs (ℓ := ℓ) hwWin
  have hSub20_n : n ≤ 2 ^ (w - 20) := le_of_lt (lt_of_le_of_lt hn_le_nIO hnIO_sub20)
  have hNonRoLem := @autoExpr_isRoQueryExpr_nonRo S ℓ w (e2eOpWeight ℓ w)
  have hMirrorLem := @autoExpr_stepBaseMirrorHop1Expr S ℓ w b (e2eOpWeight ℓ w)
    b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap hbFit (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  absint_comp (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1IfHooks S ℓ w n false)
    (hop1OpHooks_sound hwWin hℓ) (fun _ _ _ _ _ h => False.elim h)
    (hop1IfHooks_querySound hwWin hS hℓ hA hWq false)
    hooks:= (hop1_hooks_dsimp) lemmas:=[hNonRoLem, hMirrorLem] leaf:= (linarith)

private theorem autoOK_e2e_ctl_kind0 (hWq : HWq') (q0 : Q0T') (aKiCtl : AV ℓ (.sum (keyIndQT S) (sidT S))) :
    K0OK' (.cons (sidAbs S ℓ) (.cons aKiCtl (.cons (hop1StateAbs S ℓ b w) (.cons q0 .nil))))
      (.bind (cliQuery E2EAdapterTag.ctl .v0) (.caseOpt .v0 (.ret (.pair (.inl (.inr .none)) .v3))
        (.caseOpt (guardPromoteHop1Expr S b (.snd (.snd .v4)) .v2)
          (.ret (.pair (.inl (.inr (.some .v0))) .v4))
          (.ret (.pair (.inl (.inr (.some .v1))) (.pair (.tset (.fst .v5) .v1 (.some .v0)) (.snd .v5))))))) := by
  obtain ⟨_, _, hqTotFit, _, _, _, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hbFit : b.q_total + 1 < 2 ^ w := by omega
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h106 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have hCostGe := cliAdapterHop1Handle_cost_ge S ℓ b qStart
  have fPowW1 : Fits w (2 ^ w - 1) := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  have hGuardLem := @autoExpr_guardPromoteHop1Expr S ℓ w (sessionIOBound ℓ qep n) b hwWin hS hℓ hbFit
  absint_comp (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1IfHooks S ℓ w n false)
    (hop1OpHooks_sound hwWin hℓ) (fun _ _ _ _ _ h => False.elim h)
    (hop1IfHooks_querySound hwWin hS hℓ hA hWq false)
    hooks:= (hop1_hooks_dsimp) lemmas:=[hGuardLem] leaf:= (linarith)

local macro "k0_trch" S:ident ℓ:ident qep:ident w:ident n:ident hwWin:ident hS:ident hℓ:ident hWC:ident hA:ident hWq:ident : tactic =>
  `(tactic| (
    obtain ⟨hqSub2, _, _, _, h28_le_nIO, _, hOpHead, hBlob⟩ := hop1WidthCore_bounds $hwWin $hWC
    have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    have h106 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
    have hIdx190 := smIdx_lt_2_190 $hwWin hqSub2
    absint_comp (hop1OpHooks $ℓ $w (sessionIOBound $ℓ $qep $n) true) (hop1IfHooks $S $ℓ $w $n false)
      (hop1OpHooks_sound $hwWin $hℓ) (fun _ _ _ _ _ h => False.elim h)
      (hop1IfHooks_querySound $hwWin $hS $hℓ $hA $hWq false)
      hooks:= (hop1_hooks_dsimp) base:= (e2e_base_dsimp)
      leaf:= (first
                | ((with_reducible apply hOpHead); linarith)
                | ((with_reducible apply hBlob); linarith)
                | ((with_reducible apply fits_of_lt_64 $hwWin); linarith)
                | linarith
                | (apply add_max_le (by linarith); apply add_max_le <;> linarith))))

local macro "k0_dlij" S:ident ℓ:ident qep:ident w:ident n:ident hwWin:ident hS:ident hℓ:ident hWC:ident hA:ident hWq:ident : tactic =>
  `(tactic| (
    obtain ⟨hqSub2, hnIOFit, _, hn_le_nIO, h28_le_nIO, _, hOpHead, hBlob⟩ := hop1WidthCore_bounds $hwWin $hWC
    have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    have h106 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
    have f32 : Fits $w 32 := fits_of_lt_64 $hwWin (by norm_num)
    have f15k : Fits $w (9 * 15000 + 1) := fits_of_lt_64 $hwWin (by norm_num)
    have fPowW1 : Fits $w (2 ^ $w - 1) := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    have fStdin : Fits $w stdinCapBytes := fits_of_lt_64 $hwWin (by unfold stdinCapBytes; norm_num)
    have fLeNio : ∀ {x : ℕ}, x ≤ sessionIOBound $ℓ $qep $n → Fits $w x := fun hx => lt_of_le_of_lt hx hnIOFit
    have hIdx190 := smIdx_lt_2_190 $hwWin hqSub2
    absint_comp (hop1OpHooks $ℓ $w (sessionIOBound $ℓ $qep $n)) (hop1IfHooks $S $ℓ $w $n false)
      (hop1OpHooks_sound $hwWin $hℓ) (fun _ _ _ _ _ h => False.elim h)
      (hop1IfHooks_querySound $hwWin $hS $hℓ $hA $hWq false)
      hooks:= (hop1_hooks_dsimp) base:= (e2e_base_dsimp)
      leaf:= (first
                | ((with_reducible apply hOpHead); linarith)
                | ((with_reducible apply hBlob); linarith)
                | ((with_reducible apply fLeNio); linarith)
                | linarith)))

private theorem autoOK_e2e_tr_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ') :
    K0OK' (.cons (trQAbs ℓ) (k0Sm' q0 smQ0)) (cliAdapterTrArm S ℓ x25519DecT x25519EncT) := by
  k0_trch S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_ch_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ') (aChRest : ChR') :
    K0OK' (.cons (chQAbs ℓ) (.cons aChRest (k0Sm' q0 smQ0))) (cliAdapterChArm S ℓ x25519DecT x25519EncT) := by
  k0_trch S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_dl_bob_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (cCap : ℕ) (hC : 9 * cCap ≤ n) :
    K0OK' (.cons (dlIjQAbs ℓ cCap) (k0Dl' q0 smQ0 aChRest aDlRest)) (dlArmBranch S ℓ true) := by
  k0_dlij S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_dl_alice_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (cCap : ℕ) (hC : 9 * cCap ≤ n) :
    K0OK' (.cons (dlIjQAbs ℓ cCap) (k0Dl' q0 smQ0 aChRest aDlRest)) (dlArmBranch S ℓ false) := by
  k0_dlij S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_ij_bob_none_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (aIjCr : IjC') (cCap : ℕ) (hC : 9 * cCap ≤ n) :
    K0OKAcc' (k0Ij' cCap q0 smQ0 aChRest aDlRest aIjCr) (ijBobNone S ℓ) (100 * cCap + 20000) := by
  k0_dlij S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_ij_bob_some_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (aIjCr : IjC') (cCap : ℕ) (hC : 9 * cCap ≤ n) :
    K0OKAcc' (.cons (t := B 32) cCap (k0Ij' cCap q0 smQ0 aChRest aDlRest aIjCr))
      (ijBobSome S ℓ) (100 * cCap + 20000) := by
  k0_dlij S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_ij_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (aIjCr : IjC') (cCap : ℕ) (hC : 9 * cCap ≤ n) :
    K0OK' (k0Ij' cCap q0 smQ0 aChRest aDlRest aIjCr) (cliAdapterIjArm S ℓ x25519DecT x25519EncT) := by
  obtain ⟨_, _, _, hn_le_nIO, h28_le_nIO, _, hOpHead, hBlob⟩ := hop1WidthCore_bounds hwWin hWC
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have hScr : AutoExprOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (k0Site (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (wq := wq)).f
      (k0Ij' cCap q0 smQ0 aChRest aDlRest aIjCr)
      (Expr.op (O := E2EO ℓ) (Sum.inl E2EPureOp.splitWhisperWire) (.snd .v0))
      (OptTag.any, (cCap : AV ℓ (.base (.bytes 32)))) (100 * cCap + 20000) := by
    absint_expr (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1OpHooks_sound hwWin hℓ)
      hooks:= (hop1_hooks_dsimp)
      leaf:= (first | ((with_reducible apply hOpHead); linarith) | ((with_reducible apply hBlob); linarith) | linarith)
  have hAlice : K0OK' (k0Ij' cCap q0 smQ0 aChRest aDlRest aIjCr) (ijArmBranch S ℓ false) := by
    k0_dlij S ℓ qep w n hwWin hS hℓ hWC hA hWq
  unfold cliAdapterIjArm
  exact autoOKAcc_ite_acc (autoExpr_fst autoExpr_var_zero) (Nat.le_refl _)
    (autoOKAcc_caseOpt_acc hScr (Nat.zero_add _).le
      (autoOK_e2e_ij_bob_none_kind0 hS hℓ hWC hA hWq q0 smQ0 aChRest aDlRest aIjCr cCap hC)
      (autoOK_e2e_ij_bob_some_kind0 hS hℓ hWC hA hWq q0 smQ0 aChRest aDlRest aIjCr cCap hC))
    hAlice

private theorem autoOK_e2e_cr_kind0 (hWq : HWq') (q0 : Q0T') (smQ0 : SmQ')
    (aChRest : ChR') (aDlRest : DlR') (aIjCr : IjC') :
    K0OK' (.cons BoolAbs.top (.cons aIjCr (k0Dl' q0 smQ0 aChRest aDlRest)))
      (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S)) x25519DecT x25519EncT (drvMirrorTy S ℓ)) := by
  k0_trch S ℓ qep w n hwWin hS hℓ hWC hA hWq

private theorem autoOK_e2e_handle_kind0 (hWq : HWq') (b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap : ℕ)
    (hBnd : 9 * (b1 + b2 + b3 + b4 + b5 + b6) ≤ n)
    (hHdr : 9 * (h1 + h2 + h3) ≤ n) (hReg : 9 * regCap ≤ n) (hC : 9 * cCap ≤ n) :
    AutoOK w (e2eEnc ℓ) (e2eBaseAbs ℓ) (k0Ans (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (A := A))
      (k0QDom (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n) (hwWin := hwWin))
      (k0Site (S := S) (ℓ := ℓ) (w := w) (hwWin := hwWin) (wq := wq))
      (.cons (hop1StateAbs S ℓ b w) (.cons (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap) .nil))
      (HHand S ℓ b qStart)
      (hop1RespAbs S ℓ w, hop1StateAbs S ℓ b w) (hop1HandleCap S ℓ b qStart n) := by
  obtain ⟨hqSub2, _, _, _, _, _, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have fqStart : Fits w qStart := lt_of_le_of_lt hqSub2 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega))
  let q0 := hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap
  have hKiCtlLem : K0OK' (.cons (SumTag.any, kiNonRoAbs S ℓ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap, sidAbs S ℓ)
        (.cons (hop1StateAbs S ℓ b w) (.cons q0 .nil)))
      (cliAdapterKiOrCtlArmHop1 S ℓ b x25519DecT x25519EncT) := by
    unfold cliAdapterKiOrCtlArmHop1
    exact autoOKAcc_caseSum_acc autoExpr_var_zero (Nat.le_refl _)
      (autoOK_e2e_ki_kind0 hS hℓ hWC hA hWq q0 b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap _ hBnd hHdr hReg)
      (autoOK_e2e_ctl_kind0 hS hℓ hWC hA hWq q0 _)
  let aIjCr : IjC' := (SumTag.any, dlIjQAbs ℓ cCap, BoolAbs.top)
  let aDlRest : DlR' := (SumTag.any, dlIjQAbs ℓ cCap, aIjCr)
  let aChRest : ChR' := (SumTag.any, chQAbs ℓ, aDlRest)
  have hSmLem : K0OK' (k0Sm' q0 (smQAbs ℓ cCap)) (cliAdapterSmDispatch S ℓ x25519DecT x25519EncT) := by
    have hTr := autoOK_e2e_tr_kind0 (hwWin := hwWin) (wq := wq) hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap)
    have hCh := autoOK_e2e_ch_kind0 (hwWin := hwWin) (wq := wq) hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap) aChRest
    have hDl : K0OK' (.cons (dlIjQAbs ℓ cCap) (k0Dl' q0 (smQAbs ℓ cCap) aChRest aDlRest))
        (cliAdapterDlArm S ℓ x25519DecT x25519EncT) := by
      unfold cliAdapterDlArm
      exact autoOKAcc_ite_acc (autoExpr_fst autoExpr_var_zero) (Nat.le_refl _)
        (autoOK_e2e_dl_bob_kind0 hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap) aChRest aDlRest cCap hC)
        (autoOK_e2e_dl_alice_kind0 hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap) aChRest aDlRest cCap hC)
    have hIj := autoOK_e2e_ij_kind0 (hwWin := hwWin) (wq := wq) hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap) aChRest aDlRest aIjCr cCap hC
    have hCr := autoOK_e2e_cr_kind0 (hwWin := hwWin) (wq := wq) hS hℓ hWC hA hWq q0 (smQAbs ℓ cCap) aChRest aDlRest aIjCr
    absint_comp (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1IfHooks S ℓ w n false)
      (hop1OpHooks_sound hwWin hℓ) (fun _ _ _ _ _ h => False.elim h)
      (hop1IfHooks_querySound hwWin hS hℓ hA hWq false) lemmas:=[hTr, hCh, hDl, hIj, hCr]
  absint_comp (hop1OpHooks ℓ w (sessionIOBound ℓ qep n)) (hop1IfHooks S ℓ w n false)
    (hop1OpHooks_sound hwWin hℓ) (fun _ _ _ _ _ h => False.elim h)
    (hop1IfHooks_querySound hwWin hS hℓ hA hWq false) lemmas:=[hKiCtlLem, hSmLem]

end Kind0Arms

/-! ### §4f. Unified Pointwise Entry Point (`autoOK_e2e_handle_at`) & Response Bit-Length Projection -/

private theorem respBitsLe_of_sat_hop1RespAbs {S : Setup} {ℓ w : ℕ}
    (hwWin : RAMWordWindow w) (_hℓ : ℓ < 10 ^ 6) (gq : (BhCliGA S ℓ).Domain)
    (hNotKi : ∀ q_ki, gq ≠ .inl (.inl q_ki)) (r : (E2EC S ℓ).R.denote)
    (hSat : AbsVal.Sat (e2eBaseAbs ℓ) w (E2EC S ℓ).R (hop1RespAbs S ℓ w) r) :
    RespBitsLe S ℓ gq r := by
  have h15 : (2 : ℕ) ^ 15 = 32768 := by norm_num
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hNone : ∀ {α : Type} [BitCodec α], (encode (none : Option α)).length = 1 := rfl
  have hNat386 : ∀ {k : ℕ}, k ≤ 2 ^ w - 1 → (encode k).length ≤ 386 := fun {k} hk => by
    have hk' := lt_of_lt_of_le (lt_of_le_of_lt hk (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)))
      (Nat.pow_le_pow_right (by decide) hwWin.2)
    have := natToBits_len_le_of_lt_pow 192 k hk'; have := encode_nat_len_formula k; omega
  rcases gq with (q_ki | ⟨_⟩) | ⟨_, sq⟩
  · exact False.elim (hNotKi q_ki rfl)
  · rcases r with (_ | (_ | i)) | _
    · dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec]; rw [hNone]; linarith
    · dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec]; rw [hNone]; linarith
    · have := hNat386 hSat; dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec]
      change (true :: encode i).length ≤ _; rw [List.length_cons]; linarith
    · dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec]; rw [hNone]; linarith
  · rcases r with _ | ⟨wire?, rr?, bs?⟩
    · rcases sq with (((_ | _) | _) | _) | _ <;>
        (dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec, smRdec, Option.map]; rw [hNone]; linarith)
    · have hWire : (encode wire?).length ≤ 18 * ℓ + 2 ^ 15 := by
        cases wire? with
        | none => rw [hNone]; linarith
        | some wire =>
            have hw : wire.length ≤ 2 * ℓ + 2688 := hSat.1
            change (true :: encode wire).length ≤ _; rw [List.length_cons, encode_bytes_length]; linarith
      have hRr : (encode (rr?.map (SpecLemmas.Reductions.E2E.CompositionCostedTables.recvResultDec (ℓ := ℓ)))).length ≤ 8 * ℓ + 1024 := by
        cases rr? with
        | none => dsimp only [Option.map]; rw [hNone]; linarith
        | some r0 =>
            rcases r0 with ⟨⟩ | ⟨t, i, m?⟩
            · change (true :: [false]).length ≤ _; simp only [List.length_cons, List.length_nil]; linarith
            · have htL := hNat386 hSat.2.1.1; have hiL := hNat386 hSat.2.1.2.1
              have hmL : (encode m?).length ≤ 8 * ℓ + 1 := by
                cases m? with
                | none => rw [hNone]; omega
                | some m => change (true :: _).length ≤ _; rw [List.length_cons, encode_plain_length]
              change (true :: true :: (encode t ++ (encode i ++ encode m?))).length ≤ _
              simp only [List.length_cons, List.length_append]; linarith
      rcases sq with (((_ | _) | _) | _) | _
      · exact hWire
      · exact hWire
      · dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec, smRdec]; exact hRr
      · dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec, smRdec]; exact hRr
      · cases bs? with
        | none => dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec, smRdec, Option.map]; rw [hNone]; linarith
        | some bs =>
            have hbs : (encode bs).length ≤ 18 * ℓ + 2 ^ 26 + 6912002 := hSat.2.2
            dsimp only [RespBitsLe, cliHop1TightRespBound, e2eAdapterCodec, smRdec, Option.map]
            change (true :: encode bs).length ≤ _; rw [List.length_cons]; linarith

private theorem gsupp_ki_resp_bits_le {S : Setup} {ℓ w : ℕ} {b : QueryBudget} {qStart : ℕ}
    (hwWin : RAMWordWindow w) {A : AnsPred (AIfW S ℓ w hwWin)}
    (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A) (s₀ : (CliSt S ℓ).denote) (q_ki : KeyIndQuery S)
    {y : ((E2EC S ℓ).R.prod (CliSt S ℓ)).denote}
    (hy : y ∈ gsupp (E2EI S ℓ) (hop1E2EAns S ℓ w (hwPos hwWin) A)
      (wireEval (HHand S ℓ b qStart)
        (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w (.inl (.inl q_ki)))) .nil)))) :
    RespBitsLe S ℓ (.inl (.inl q_ki)) y.1 := by
  let hw0 := hwPos hwWin
  let ρ1 : Env [.sum (keyIndQT S) (sidT S), CliSt S ℓ, (E2EC S ℓ).Q] :=
    .cons (.inl (keyIndQenc (ℓ := ℓ) q_ki))
      (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w (.inl (.inl q_ki)))) .nil))
  let ρ2 : Env [keyIndQT S, .sum (keyIndQT S) (sidT S), CliSt S ℓ, (E2EC S ℓ).Q] :=
    .cons (keyIndQenc (ℓ := ℓ) q_ki) ρ1
  have hArm : y ∈ gsupp (E2EI S ℓ) (hop1E2EAns S ℓ w hw0 A)
      (if (isRoQueryExpr (O := E2EO ℓ) .v0).eval ρ2 then
        wireEval (.bind (cliQuery .ki .v0) (.ret (.pair (.inl (.inl .v0)) .v3))) ρ2
      else
        wireEval (.bind (cliQuery .ki .v0) (.ret (.pair (.inl (.inl .v0))
          (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (stepBaseMirrorHop1Expr S b (.snd (.snd .v3)) .v1 .v0)))))) ρ2) := hy
  split_ifs at hArm <;> (
    obtain ⟨kr, hkr, hy'⟩ := mem_gsupp_bind hArm; cases mem_gsupp_pure hy'
    have hlen := hA.1 _ kr ((hop1E2EAns_iff S ℓ w hw0 A .ki .ki (adapterIfaceHom_fTag_eq S ℓ .ki) rfl rfl _ kr).1
      (gsupp_query_inr_subset (hop1E2EAns S ℓ w hw0 A) .ki _ hkr))
    have hEq : CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr = keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) kr := by
      rcases kr with ⟨⟩ | (⟨_, _⟩ | (_ | (⟨_, _⟩ | (_ | (_ | (⟨_, _⟩ | (⟨⟩ | (_ | (⟨_, _, _, _⟩ | _))))))))) <;> rfl
    show (encode (CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) kr)).length ≤ 2 ^ 17
    rw [hEq]; exact hlen)

private theorem query_sat_kind0_exists {S : Setup} {ℓ w n : ℕ}
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6) (hnFit1 : Fits w (n + 1))
    (gq : (BhCliGA S ℓ).Domain) (hk0 : bhQueryKind gq = 0) (hlen : (encode gq).length ≤ n) :
    ∃ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap : ℕ,
      9 * (b1 + b2 + b3 + b4 + b5 + b6) ≤ n ∧ 9 * (h1 + h2 + h3) ≤ n ∧ 9 * regCap ≤ n ∧ 9 * cCap ≤ n ∧
      AbsVal.Caps (e2eBaseAbs ℓ) w (E2EC S ℓ).Q
        (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap) ∧
      AbsVal.Sat (e2eBaseAbs ℓ) w (E2EC S ℓ).Q
        (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap)
        ((E2EC S ℓ).qenc (clampSatGq w gq)) := by
  have f32 : Fits w 32 := fits_of_lt_64 hwWin (by norm_num)
  have f512 : Fits w 512 := fits_of_lt_64 hwWin (by norm_num)
  have fPlain : Fits w (8 * ℓ) := fits_of_lt_64 hwWin (by have : 8 * 10 ^ 6 < 2 ^ 64 := (by norm_num); omega)
  have fSub2 : Fits w (2 ^ (w - 2)) := Nat.pow_lt_pow_right (by decide) (by have := hwWin.1; omega)
  have fFin : ∀ {m : ℕ}, m ≤ 2 ^ 32 → Fits w (2 * bits m + 2) := fun hm =>
    fits_of_lt_64 hwWin (lt_of_le_of_lt (show 2 * bits _ + 2 ≤ 68 by have := bits_le_33_of_le_pow32 hm; omega) (by norm_num))
  have fSid : AbsVal.Caps (e2eBaseAbs ℓ) w (sidT S) (sidAbs S ℓ) :=
    ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.1⟩, capR ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.2⟩,
      capR ⟨capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.1⟩, capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.2.1⟩⟩⟩⟩
  have mkPack : ∀ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap : ℕ,
      9 * (b1 + b2 + b3 + b4 + b5 + b6) ≤ n → 9 * (h1 + h2 + h3) ≤ n → 9 * regCap ≤ n → 9 * cCap ≤ n →
      AbsVal.Sat (e2eBaseAbs ℓ) w (E2EC S ℓ).Q
        (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap)
        ((E2EC S ℓ).qenc (clampSatGq w gq)) →
      ∃ b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap : ℕ,
        9 * (b1 + b2 + b3 + b4 + b5 + b6) ≤ n ∧ 9 * (h1 + h2 + h3) ≤ n ∧ 9 * regCap ≤ n ∧ 9 * cCap ≤ n ∧
        AbsVal.Caps (e2eBaseAbs ℓ) w (E2EC S ℓ).Q
          (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap) ∧
        AbsVal.Sat (e2eBaseAbs ℓ) w (E2EC S ℓ).Q
          (hop1QueryAbsKind0 S ℓ w b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap)
          ((E2EC S ℓ).qenc (clampSatGq w gq)) := by
    intro b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap hB hH hR hC hSat
    have fp : ∀ k, 9 * k ≤ n → Fits w (9 * k + 1) := fun _ h => lt_of_le_of_lt (Nat.succ_le_succ h) hnFit1
    have fBnd : AbsVal.Caps (e2eBaseAbs ℓ) w bundleT (bundleAbs6 ℓ b1 b2 b3 b4 b5 b6) :=
      ⟨fp b1 (by omega), f32, fp b2 (by omega), fp b3 (by omega), capR ⟨f32, fp b4 (by omega)⟩,
        f32, fp b5 (by omega), fp b6 (by omega)⟩
    have fHdr : AbsVal.Caps (e2eBaseAbs ℓ) w hdrT (h1, (h2, ((), ((.any, ()), ((), h3))))) :=
      ⟨fp h1 (by omega), fp h2 (by omega), f32, capR f32, f32, fp h3 (by omega)⟩
    exact ⟨b1, b2, b3, b4, b5, b6, h1, h2, h3, regCap, cCap, hB, hH, hR, hC,
      ⟨capR ⟨capR ⟨capR (fFin hS.1), capR ⟨capR (fFin hS.1), capR ⟨capR ⟨fFin hS.1, fFin hS.2.1⟩,
        capR ⟨capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.1⟩, capR ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.1, fBnd⟩,
        capR ⟨capR ⟨fFin hS.1, fFin hS.2.2.2.2.2, fBnd⟩, capR ⟨capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.1, fHdr⟩,
        capR ⟨capR ⟨fFin hS.1, fFin hS.2.1, fFin hS.2.2.2.1, fHdr⟩, capR ⟨capR fSid, capR ⟨.inr (.inl rfl),
        capR ⟨capR trivial, capR ⟨capR fSid, capR ⟨capR (fp _ hR), capR ⟨fFin hS.1, fFin hS.2.1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, capR fSid⟩,
        capR ⟨fSub2, capR ⟨trivial, fPlain, capR f512⟩, capR ⟨capR ⟨trivial, fPlain, fPlain, capR f512⟩,
          capR ⟨capR ⟨trivial, fp _ hC⟩, capR ⟨capR ⟨trivial, fp _ hC⟩, capR trivial⟩⟩⟩⟩⟩, hSat⟩
  have mkZero := mkPack 0 0 0 0 0 0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
  rcases gq with (q_ki | ctlQ) | ⟨idx, sq⟩
  · have hq_len : (encode q_ki).length ≤ n := by
      change (false :: false :: encode q_ki).length ≤ n at hlen; simp only [List.length_cons] at hlen; omega
    cases q_ki with
    | initPrin _ | corruptIK _ | revealDhSecrets => exact mkZero trivial
    | genSPK _ _ | revealSpkSk _ _ => exact mkZero ⟨trivial, trivial⟩
    | genOPK _ _ _ => exact mkZero ⟨trivial, trivial, trivial⟩
    | testSession sid | revealSessionKey sid => exact mkZero (sat_sidAbs (sidV (ℓ := ℓ) sid))
    | roQuery _ => cases hk0
    | initiateOPK u i b0 | initiateNoOPK u i b0 =>
        let opkL := match b0.opkB? with | none => 0 | some p => p.2.length
        have hbl : (encode b0).length ≤ n := by
          first
            | change (encode (4 : ℕ) ++ encode u ++ encode i ++ encode b0).length ≤ n at hq_len
            | change (encode (5 : ℕ) ++ encode u ++ encode i ++ encode b0).length ≤ n at hq_len
          simp only [List.length_append] at hq_len; omega
        have hop : 9 * opkL + 1 ≤ (encode b0.opkB?).length := by
          dsimp only [opkL]; cases b0.opkB? with
          | none => exact Nat.le_refl 1
          | some p => change 9 * p.2.length + 1 ≤ (true :: (encode p.1 ++ encode p.2)).length
                      simp only [List.length_cons, List.length_append]; rw [encode_pbytes_length p.2]; omega
        have hb : (9 * b0.ikB.length + 1) + (9 * b0.spkB.length + 1) + (9 * b0.spkSig.length + 1) +
            (9 * opkL + 1) + (9 * b0.pqspkB.length + 1) + (9 * b0.pqspkSig.length + 1) ≤ n := by
          have he : (encode b0).length = (encode b0.ikB ++ encode b0.spkId ++
            encode b0.spkB ++ encode b0.spkSig ++ encode b0.opkB? ++
            encode b0.pqspkId ++ encode b0.pqspkB ++ encode b0.pqspkSig).length := rfl
          simp only [List.length_append] at he
          rw [encode_pbytes_length b0.ikB, encode_pbytes_length b0.spkB, encode_pbytes_length b0.spkSig,
            encode_pbytes_length b0.pqspkB, encode_pbytes_length b0.pqspkSig] at he; omega
        refine mkPack b0.ikB.length b0.spkB.length b0.spkSig.length opkL b0.pqspkB.length b0.pqspkSig.length
          0 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
          ⟨trivial, trivial, le_refl _, trivial, le_refl _, le_refl _, ?_, trivial, le_refl _, le_refl _⟩
        dsimp only [opkL, bundleV, AbsVal.Sat, e2eBaseAbs]; cases b0.opkB? <;> first | trivial | exact ⟨trivial, le_refl _⟩
    | acceptOPK k j o h0 | acceptNoOPK k j o h0 =>
        have hhl : (encode h0).length ≤ n := by
          first
            | change (encode (6 : ℕ) ++ encode k ++ encode j ++ encode o ++ encode h0).length ≤ n at hq_len
            | change (encode (7 : ℕ) ++ encode k ++ encode j ++ encode o ++ encode h0).length ≤ n at hq_len
          simp only [List.length_append] at hq_len; omega
        have hh : (9 * h0.ikAPk.length + 1) + (9 * h0.ekAPk.length + 1) + (9 * h0.kemCt.length + 1) ≤ n := by
          have he : (encode h0).length = (encode h0.ikAPk ++ encode h0.ekAPk ++
            encode h0.spkId ++ encode h0.opkId? ++ encode h0.pqspkId ++ encode h0.kemCt).length := rfl
          simp only [List.length_append] at he
          rw [encode_pbytes_length h0.ikAPk, encode_pbytes_length h0.ekAPk, encode_pbytes_length h0.kemCt] at he; omega
        exact mkPack 0 0 0 0 0 0 h0.ikAPk.length h0.ekAPk.length h0.kemCt.length 0 0
          (by omega) (by omega) (by omega) (by omega)
          ⟨trivial, trivial, trivial, le_refl _, le_refl _, trivial,
            by dsimp only [hdrV, AbsVal.Sat, e2eBaseAbs]; cases h0.opkId? <;> trivial, trivial, le_refl _⟩
    | registerKey sk =>
        have he : (encode (KeyIndQuery.registerKey (S := S) sk)).length =
            (encode (12 : ℕ)).length + (9 * sk.length + 1) := by
          change (encode (12 : ℕ) ++ encode sk).length = _
          simp only [List.length_append]; rw [encode_pbytes_length sk]
        exact mkPack 0 0 0 0 0 0 0 0 0 sk.length 0 (by omega) (by omega) (by omega) (by omega) (le_refl _)
  · rcases ctlQ with ⟨sid⟩; exact mkZero (sat_sidAbs (sidV (ℓ := ℓ) sid))
  · have hidx_len : 2 ≤ (encode idx).length := by rw [encode_nat_len_formula]; omega
    have hsq_top : 1 + (encode idx).length + (encode sq).length ≤ n := by
      change (true :: (encode idx ++ encode sq)).length ≤ n at hlen
      simp only [List.length_cons, List.length_append] at hlen; omega
    rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
    · exact mkZero ⟨Nat.min_le_right _ _, trivial, trivial, by cases r <;> trivial⟩
    · exact mkZero ⟨Nat.min_le_right _ _, trivial, trivial, trivial, by cases r <;> trivial⟩
    · have hc : 9 * c.length + 1 ≤ (encode (Sum.inl (Sum.inl (Sum.inr (p, c))) : (SessG ℓ).Domain)).length := by
        cases p <;> (change _ ≤ (false :: false :: true :: _ :: encode c).length; simp only [List.length_cons]; rw [encode_bytes_length]; omega)
      exact mkPack 0 0 0 0 0 0 0 0 0 0 c.length (by omega) (by omega) (by omega) (by omega) ⟨Nat.min_le_right _ _, trivial, le_refl _⟩
    · have hc : 9 * c.length + 1 ≤ (encode (Sum.inl (Sum.inr (p, c)) : (SessG ℓ).Domain)).length := by
        cases p <;> (change _ ≤ (false :: true :: _ :: encode c).length; simp only [List.length_cons]; rw [encode_bytes_length]; omega)
      exact mkPack 0 0 0 0 0 0 0 0 0 0 c.length (by omega) (by omega) (by omega) (by omega) ⟨Nat.min_le_right _ _, trivial, le_refl _⟩
    · exact mkZero ⟨Nat.min_le_right _ _, trivial⟩

private theorem autoOK_e2e_handle_at (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {wq : ∀ g : (AIfW S ℓ w hwWin).Tag,
      ((AIfW S ℓ w hwWin).dom g).denote → ℕ}
    (hWq : Hop1WqBound S ℓ w (hwPos hwWin) wq)
    (s₀ : (CliSt S ℓ).denote) (gq : (BhCliGA S ℓ).Domain)
    (hState : DrvMirrorBounded (S := S) (ℓ := ℓ) b s₀.2.2 ∧
      DrvBytesBounded w (S := S) (ℓ := ℓ) s₀.2.2 ∧ InstTblBytesBounded w (ℓ := ℓ) s₀.1)
    (hlen : (encode gq).length ≤ n) :
    let hw0 := hwPos hwWin; let nIO := sessionIOBound ℓ qep n
    let ρ : Env [CliSt S ℓ, (E2EC S ℓ).Q] :=
      .cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w gq)) .nil)
    compFitsW w (e2eEnc ℓ) (hop1E2EAns S ℓ w hw0 A)
      (HHand S ℓ b qStart) ρ ∧
    (∀ y ∈ gsupp (E2EI S ℓ) (hop1E2EAns S ℓ w hw0 A)
        (wireEval (HHand S ℓ b qStart) ρ),
      ValFitsW w (e2eEnc ℓ) (CliSt S ℓ) y.2 ∧
      DrvMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
      DrvBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧
      InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧ RespBitsLe S ℓ gq y.1) ∧
    compQFit (hop1E2EAns S ℓ w hw0 A)
      (hop1E2EQDom S ℓ w hw0 (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq)))
      (HHand S ℓ b qStart) ρ ∧
    dynX (hop1E2EAns S ℓ w hw0 A) (hop1E2ESiteD S ℓ w hw0 wq)
      (HHand S ℓ b qStart) ρ ≤ hop1HandleCap S ℓ b qStart n := by
  let hw0 := hwPos hwWin
  obtain ⟨_, hnIOFit, hqTotFit, hn_le_nIO, _, hnIO_sub20, _, _⟩ := hop1WidthCore_bounds hwWin hWC
  have hnFit1 : Fits w (n + 1) := by
    show n + 1 < 2 ^ w; have h20 := two_pow_eq_1048576_mul hwWin.1
    generalize 2 ^ (w - 20) = P at h20 hnIO_sub20; omega
  have hbFit : b.q_total + 1 < 2 ^ w := by omega
  have hStateCap := caps_hop1StateAbs (ℓ := ℓ) (b := b) hwWin hS hbFit
  have hStateSat := sat_hop1StateAbs_iff.2 hState
  have hRespOfSat : ∀ y,
      y ∈ gsupp (E2EI S ℓ) (hop1E2EAns S ℓ w hw0 A)
        (wireEval (HHand S ℓ b qStart)
          (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w gq)) .nil))) →
      AbsVal.Sat (e2eBaseAbs ℓ) w ((E2EC S ℓ).R.prod (CliSt S ℓ))
        (hop1RespAbs S ℓ w, hop1StateAbs S ℓ b w) y →
      ValFitsW w (e2eEnc ℓ) (CliSt S ℓ) y.2 ∧ DrvMirrorBounded (S := S) (ℓ := ℓ) b y.2.2.2 ∧
      DrvBytesBounded w (S := S) (ℓ := ℓ) y.2.2.2 ∧ InstTblBytesBounded w (ℓ := ℓ) y.2.1 ∧ RespBitsLe S ℓ gq y.1 := by
    intro y hy hSat; obtain ⟨hM, hD, hI⟩ := sat_hop1StateAbs_iff.1 hSat.2
    refine ⟨valFitsW_of_sat (e2eBaseAbs ℓ) w _ _ y.2 hStateCap hSat.2, hM, hD, hI, ?_⟩
    by_cases hKi : ∃ q_ki, gq = .inl (.inl q_ki)
    · obtain ⟨q_ki, rfl⟩ := hKi; exact gsupp_ki_resp_bits_le hwWin hA s₀ q_ki hy
    · exact respBitsLe_of_sat_hop1RespAbs hwWin hℓ gq (fun q h => hKi ⟨q, h⟩) y.1 hSat.1
  rcases hKind : bhQueryKind gq with ⟨kVal, hkLt⟩
  cases kVal with
  | zero =>
      have hk0 : bhQueryKind gq = 0 := Fin.ext (by simpa using congrArg Fin.val hKind)
      obtain ⟨b1, b2, b3, b4, b5, b6, h1, h2, h3, regCap, cCap, hBnd, hHdr, hReg, hC, hQCap, hQSat⟩ :=
        query_sat_kind0_exists hwWin hS hℓ hnFit1 gq hk0 hlen
      have hOK := (autoOK_e2e_handle_kind0 (hwWin := hwWin) (wq := wq) hS hℓ hWC hA hWq
        b1 b2 b3 b4 b5 b6 h1 h2 h3 regCap cCap hBnd hHdr hReg hC).of_envCaps ⟨hStateCap, hQCap, trivial⟩
        (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w gq)) .nil)) ⟨hStateSat, hQSat, trivial⟩
      exact ⟨hOK.1, fun y hy => hRespOfSat y hy (hOK.2.1 y hy), hOK.2.2.1, hOK.2.2.2⟩
  | succ k' =>
      cases k' with
      | zero =>
          have hk1 : bhQueryKind gq = 1 := Fin.ext (by simpa using congrArg Fin.val hKind)
          have hRo : ∃ sec, gq = .inl (.inl (.roQuery sec)) := by
            rcases gq with (q_ki | _) | _
            · cases q_ki <;> first | exact ⟨_, rfl⟩ | cases hk1
            · cases hk1
            · cases hk1
          obtain ⟨sec, rfl⟩ := hRo
          have hsec : 9 * sec.length + 13 ≤ n := by
            have h9 := encode_nat9_len
            change (false :: false :: (encode (9 : ℕ) ++ encode sec)).length ≤ n at hlen
            simp only [List.length_cons, List.length_append, h9] at hlen; rw [encode_pbytes_length] at hlen; omega
          have fSec : Fits w (9 * sec.length + 1) := lt_of_le_of_lt (by omega) (lt_of_le_of_lt hn_le_nIO hnIOFit)
          have hQCap : AbsVal.Caps (e2eBaseAbs ℓ) w (E2EC S ℓ).Q (hop1QueryAbsKind1 S ℓ sec.length) :=
            ⟨capR ⟨capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl),
              capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl),
              capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl), capR ⟨.inr (.inl rfl),
              capR ⟨capR fSec, .inr (.inl rfl)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, .inr (.inl rfl)⟩, .inr (.inl rfl)⟩
          have hOK := (autoOK_e2e_handle_kind1 S ℓ qep b qStart w n sec.length hwWin hS hℓ hA hWq hsec).of_envCaps
            ⟨hStateCap, hQCap, trivial⟩
            (.cons s₀ (.cons ((E2EC S ℓ).qenc (clampSatGq w (.inl (.inl (.roQuery sec))))) .nil))
            ⟨hStateSat, le_refl _, trivial⟩
          exact ⟨hOK.1, fun y hy => hRespOfSat y hy (hOK.2.1 y hy), hOK.2.2.1, hOK.2.2.2.trans (by linarith)⟩
      | succ _ => exact False.elim (by omega)

end AbsIntAnalysis

/-! ## §5. Exported Projections (`CompXB`, `exactX`, `Reach`, `compFitsW`, `WireQDom`, `resp`, `step_budget`) -/

section ExportedProjections

private theorem exprCalls_true_local {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ), ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .not e, ρ | _, _, .fst e, ρ | _, _, .snd e, ρ | _, _, .inl e, ρ | _, _, .inr e, ρ
  | _, _, .some e, ρ | _, _, .len e, ρ | _, _, .mulK _ e, ρ | _, _, .divK _ e, ρ
  | _, _, .modK _ e, ρ | _, _, .tconst e, ρ => exprCalls_true_local e ρ
  | _, _, .op _ a, ρ => ⟨exprCalls_true_local a ρ, trivial⟩
  | _, _, .and a b, ρ | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ | _, _, .appendL _ a b, ρ
  | _, _, .tget a b, ρ => ⟨exprCalls_true_local a ρ, exprCalls_true_local b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true_local a ρ, exprCalls_true_local b (.cons (a.eval ρ) ρ)⟩
  | _, _, .tset m i a, ρ | _, _, .ite m i a, ρ =>
      ⟨exprCalls_true_local m ρ, exprCalls_true_local i ρ, exprCalls_true_local a ρ⟩
  | _, _, .caseOpt e n s, ρ =>
      ⟨exprCalls_true_local e ρ, by cases e.eval ρ <;> [exact exprCalls_true_local n ρ; exact exprCalls_true_local s _]⟩
  | _, _, .caseSum e l r, ρ =>
      ⟨exprCalls_true_local e ρ, by cases e.eval ρ <;> [exact exprCalls_true_local l _; exact exprCalls_true_local r _]⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_true_local l ρ, fun x _ => exprCalls_true_local q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_true_local l ρ, exprCalls_true_local z ρ, by
        have hall : ∀ (xs : List _) (acc0 : _),
            foldrAll (fun x acc => f.eval (.cons x (.cons acc ρ)))
              (fun x acc => ExprCalls (fun _ _ => True) f (.cons x (.cons acc ρ))) xs acc0 := fun xs => by
          induction xs with | nil => intro _; trivial | cons _ _ ih => intro _; exact ⟨exprCalls_true_local f _, ih _⟩
        exact hall _ _⟩

private theorem hop1_exactX_le_dynX {S : Setup} {ℓ w : ℕ} (hwWin : RAMWordWindow w)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (AIfW S ℓ w hwWin))
    {Γ : List (Ty (AtS ℓ))} {t : Ty (AtS ℓ)} (cm : Comp (AtO ℓ) (AIfW S ℓ w hwWin) Γ t)
    (hU : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cm) (ρ : Env Γ) :
    exactX A (hop1EMF ℓ w) (ExtC S ℓ w (hwPos hwWin) qc) cm ρ ≤
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) (fun g x => qc.XQ g x + 6)) cm ρ :=
  exactX_le_dynX_size_on A (hop1EMF ℓ w) (ExtC S ℓ w (hwPos hwWin) qc)
    (hop1ActiveAns_finite hwWin hA) (hop1EMF_opTableOKSize ℓ w hwWin) (fun _ _ => 6)
    (fun g x => qc.XQ g x + 6) (fun _ _ => True) (fun e ρ' _ => exprCalls_true_local e ρ')
    (fun s' _ e ρ' _ => by
      have h0 : (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') = 0 := by
        dsimp only [adapterSampCodeR, atomicSampCodeR]; exact unifSampCodeR_XS _ rfl s' (e.eval ρ')
      change (adapterSampCodeR S ℓ w (hwPos hwWin)).XS s' (e.eval ρ') + 6 ≤ 6; omega)
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (sitesOK_true A cm ρ)

private theorem hop1_lifted_core {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w}
    (A : AnsPred (AIf S ℓ w hw0)) (wq : ∀ g, ((AIf S ℓ w hw0).dom g).denote → ℕ)
    (Q : ∀ g, ((AIf S ℓ w hw0).dom g).denote → Prop)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (E2EO ℓ) (E2EI S ℓ) Γ t)
    (hSc : SimpleComp c) (hOc : CompOps (IsPureLeftOp ℓ) c)
    {ΓA : List (Ty (AtS ℓ))} {tA : Ty (AtS ℓ)}
    (hΓ : ΓA = Γ.map (mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort))
    (ht : tA = mapTy (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort t)
    {cA : Comp (AtO ℓ) (AIf S ℓ w hw0) ΓA tA}
    (hEq : cA = hΓ ▸ ht ▸ (cliHop1Pipeline S ℓ w hw0).liftComp c)
    {ρE : Env Γ} {ρA : Env ΓA}
    (hρ : ρA = hΓ ▸ mapEnv (S₁ := e2eSig ℓ) (S₂ := AtS ℓ) ιSort (toDen ℓ X25519Pt) ρE) :
    (compFitsW w (e2eEnc ℓ) (hop1E2EAns S ℓ w hw0 A) c ρE → compFitsW w (sEncA ℓ) A cA ρA) ∧
    (∀ v ∈ gsupp (AIf S ℓ w hw0) A (wireEval cA ρA),
      ∃ y ∈ gsupp (E2EI S ℓ) (hop1E2EAns S ℓ w hw0 A) (wireEval c ρE),
        castDen ht v = toAtomicVal ℓ X25519Pt t y) ∧
    (compQFit (hop1E2EAns S ℓ w hw0 A) (hop1E2EQDom S ℓ w hw0 Q) c ρE →
      WireQDom (AIf S ℓ w hw0) A Q (wireEval cA ρA)) ∧
    dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq) cA ρA =
      dynX (hop1E2EAns S ℓ w hw0 A) (hop1E2ESiteD S ℓ w hw0 wq) c ρE := by
  subst hΓ; subst ht; subst hEq; subst hρ; let P := cliHop1Pipeline S ℓ w hw0
  exact ⟨fun hF => (P.compFitsW_liftComp_iff (w := w) (enc₁ := e2eEnc ℓ) (enc₂ := sEncA ℓ)
      (fun _ _ => rfl) (pipeline_hIoW S ℓ w hw0) A c hSc hOc ρE).2 hF,
    fun v hv => (P.gsupp_liftComp_iff A c hSc hOc ρE v).1 hv,
    fun hQ => P.wireQDom_liftComp_of_compQFit A Q c hSc hOc ρE hQ,
    P.dynX_liftComp_eq A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq)
      (e2eOpWeight ℓ w) (pipeline_hOpW S ℓ w hw0 wq) c hSc hOc ρE⟩

private theorem hop1_init_all_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w _qTot nIO : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (AIfW S ℓ w hwWin))
    {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {cInit : Comp (AtO ℓ) (AIfW S ℓ w hwWin) [.unit] (.prod .unit σ)}
    (hEq : cInit = (congrArg (Ty.prod .unit) hσ) ▸ (cliHop1Pipeline S ℓ w (hwPos hwWin)).liftComp (HProg S ℓ b qStart).init)
    (hQIn : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cInit) :
    (Hop1AnsPredSpec S ℓ w (hwPos hwWin) A → ∀ qc, exactX A (hop1EMF ℓ w) (ExtC S ℓ w (hwPos hwWin) qc) cInit (.cons () .nil) ≤ 50000) ∧
    (∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval cInit (.cons () .nil)), Hop1ReachState S ℓ b w (castDen hσ v.2)) ∧
    compFitsW w (sEncA ℓ) A cInit (.cons () .nil) ∧
    WireQDom (AIfW S ℓ w hwWin) A (hop1DomPred S ℓ w nIO (hwPos hwWin)) (wireEval cInit (.cons () .nil)) := by
  let hw0 := hwPos hwWin
  have hB := fun wq Q => hop1_lifted_core (S := S) (ℓ := ℓ) (w := w) (hw0 := hw0) A wq Q (HProg S ℓ b qStart).init
    (simpleComp_cliAdapterHop1Prog S ℓ b qStart).1 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).1
    rfl (congrArg (Ty.prod .unit) hσ) hEq (ρE := .cons () .nil) rfl
  have hOK := fun wq => autoOK_e2e_init S ℓ w b qStart hwWin A (fun _ _ => True) wq
  refine ⟨fun hA qc => (hop1_exactX_le_dynX hwWin hA qc _ hQIn _).trans
      ((le_of_eq (hB (fun g x => qc.XQ g x + 6) (fun _ _ => True)).2.2.2).trans
        ((hOK (fun g x => qc.XQ g x + 6)).toDynXLe (ρ := .cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)),
    fun v hv => by
      obtain ⟨y, hy, hv_eq⟩ := (hB (fun _ _ => 0) (fun _ _ => True)).2.1 v hv
      have hFit := compFitsW_gsupp_valFitsW_simple (HProg S ℓ b qStart).init
        (simpleComp_cliAdapterHop1Prog S ℓ b qStart).1 (.cons () .nil : Env [Ty.unit (S := e2eSig ℓ)])
        ⟨trivial, trivial⟩ ((hOK (fun _ _ => 0)).toCompFitsW (ρ := .cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩) y hy
      obtain ⟨hM, hD, hI⟩ := sat_hop1StateAbs_iff.1
        ((hOK (fun _ _ => 0)).toGsuppSat (ρ := .cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ y hy).2
      refine (hop1ReachState_iff_e2e S ℓ b w hw0 (castDen hσ v.2)).2 ?_
      have hv2 : ofSt S ℓ (castDen hσ v.2) = y.2 := by
        cases hσ
        exact (congrArg (ofSt S ℓ) (congrArg Prod.snd hv_eq)).trans
          (cast_toVal_ιSort ℓ X25519Pt (CliSt S ℓ) y.2)
      dsimp only; rw [hv2]; exact ⟨hFit.2, hM, hD, hI⟩,
    (hB (fun _ _ => 0) (fun _ _ => True)).1
      ((hOK (fun _ _ => 0)).toCompFitsW (ρ := .cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩),
    (hB (fun _ _ => 0) (hop1DomPred S ℓ w nIO hw0)).2.2.1 trivial⟩

private theorem hop1_finish_all_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (AIf S ℓ w hw0))
    {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {cFin : Comp (AtO ℓ) (AIf S ℓ w hw0) [σ, .bool] .bool}
    (hEq : cFin = (congrArg (fun τ => [τ, .bool]) hσ) ▸ (cliHop1Pipeline S ℓ w hw0).liftComp (HProg S ℓ b qStart).finish)
    (hQIn : QueriesIn (@hop1ActiveTag S ℓ w hw0) cFin) :
    (∀ (hwWin : RAMWordWindow w), Hop1AnsPredSpec S ℓ w (hwPos hwWin) A → ∀ qc s bOut,
       exactX A (hop1EMF ℓ w) (ExtC S ℓ w hw0 qc) cFin (.cons s (.cons bOut .nil)) ≤ 5000) ∧
    (∀ s bOut, compFitsW w (sEncA ℓ) A cFin (.cons s (.cons bOut .nil))) ∧
    (∀ s bOut, WireQDom (AIf S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0) (wireEval cFin (.cons s (.cons bOut .nil)))) := by
  subst hσ
  have hB := fun wq Q s bOut => hop1_lifted_core (S := S) (ℓ := ℓ) (w := w) (hw0 := hw0) A wq Q (HProg S ℓ b qStart).finish
    (simpleComp_cliAdapterHop1Prog S ℓ b qStart).2.2 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).2.2
    rfl rfl hEq (rho_finish_state_eq_mapEnv S ℓ s bOut)
  exact ⟨fun hwWin hA qc s bOut => (hop1_exactX_le_dynX hwWin hA qc _ hQIn _).trans
      ((le_of_eq (hB (fun g x => qc.XQ g x + 6) (fun _ _ => True) s bOut).2.2.2).trans
        (dynX_e2e_finish_le S ℓ w b qStart (hwPos hwWin) A (fun g x => qc.XQ g x + 6)
          (ofSt S ℓ s) bOut)),
    fun s bOut => (hB (fun _ _ => 0) (fun _ _ => True) s bOut).1 trivial,
    fun s bOut => (hB (fun _ _ => 0) (hop1DomPred S ℓ w nIO hw0) s bOut).2.2.1 trivial⟩

private theorem hop1TightResp_le_unif {S : Setup} {ℓ : ℕ} (gq : (BhCliGA S ℓ).Domain) :
    cliHop1TightRespBound S ℓ gq ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23 := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [cliHop1TightRespBound] <;> omega

private theorem hop1TightResp_le_cliBudget {S : Setup} {ℓ qep : ℕ} (gq : (BhCliGA S ℓ).Domain) :
    cliHop1TightRespBound S ℓ gq ≤ cliGameAnsBudget S ℓ qep gq := by
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> dsimp only [cliHop1TightRespBound, cliGameAnsBudget] <;> omega

private theorem hop1_handle_all_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {Rch : ℕ → σ.denote → Prop} (hRch : ∀ m s, Rch m s ↔ Hop1ReachState S ℓ b w (castDen hσ s))
    {cHandle : Comp (AtO ℓ) (AIfW S ℓ w hwWin) [σ, (SatC S ℓ w).Q] (.prod (SatC S ℓ w).R σ)}
    (hEq : cHandle = hσ ▸ (cliHop1Pipeline S ℓ w (hwPos hwWin)).liftComp (HProg S ℓ b qStart).handle) :
    (∀ m s, m < b.q_total + qStart + qDR → Rch (m + 1) s →
       ∀ gq : (BhCliGA S ℓ).Domain, (encode gq).length ≤ n →
         ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval cHandle (HEnv S ℓ w s gq)), Rch m v.2) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR →
       Rch (m + 1) s → (encode gq).length ≤ n → compFitsW w (sEncA ℓ) A cHandle (HEnv S ℓ w s gq)) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
       WireQDom (AIfW S ℓ w hwWin) A (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
         (wireEval cHandle (HEnv S ℓ w s gq))) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
       WireQDom (AIfW S ℓ w hwWin) A (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
         (wireEval cHandle (HEnv S ℓ w s gq))) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
       ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval cHandle (HEnv S ℓ w s gq)), RLen S ℓ w gq v.1 ≤ cliGameAnsBudget S ℓ qep gq) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
       ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval cHandle (HEnv S ℓ w s gq)), RLen S ℓ w gq v.1 ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23) ∧
    (∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
       ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval cHandle (HEnv S ℓ w s gq)), RLen S ℓ w gq v.1 ≤ sessionGameAnsBound ℓ qep n) := by
  subst hσ; let hw0 := hwPos hwWin
  have hB := fun Q s gq => hop1_lifted_core (S := S) (ℓ := ℓ) (w := w) (hw0 := hw0) A (fun _ _ => 0) Q (HProg S ℓ b qStart).handle
    (simpleComp_cliAdapterHop1Prog S ℓ b qStart).2.1 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).2.1
    rfl rfl hEq (rho_handle_state_eq_mapEnv S ℓ w s gq)
  have hAt := fun {m s gq} (hReach : Rch m s) (hlen : (encode gq).length ≤ n) =>
    let ⟨_, hMir, hDrv, hInst⟩ := (hop1ReachState_iff_e2e S ℓ b w hw0 s).1 ((hRch m s).1 hReach)
    autoOK_e2e_handle_at S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA ⟨fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
      (ofSt S ℓ s) gq ⟨hMir, hDrv, hInst⟩ hlen
  have hTight : ∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
      ∀ v ∈ gsupp (AIf S ℓ w hw0) A (wireEval cHandle (HEnv S ℓ w s gq)), RLen S ℓ w gq v.1 ≤ cliHop1TightRespBound S ℓ gq := by
    intro m s gq hReach hlen v hv
    obtain ⟨y, hy, hv_eq⟩ := (hB (fun _ _ => True) s gq).2.1 v hv
    have hrdec : (SatC S ℓ w).rdec gq v.1 = (E2EC S ℓ).rdec gq y.1 :=
      (congrArg ((SatC S ℓ w).rdec gq) (congrArg Prod.fst hv_eq)).trans (rdec_sat_toAtomicVal S ℓ w gq y.1)
    rw [hrdec]; exact ((hAt hReach hlen).2.1 y hy).2.2.2.2
  have hKm : ∀ m s (gq : (BhCliGA S ℓ).Domain), Rch m s → (encode gq).length ≤ n →
      WireQDom (AIf S ℓ w hw0) A (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) hw0 (bhQueryKind gq))
        (wireEval cHandle (HEnv S ℓ w s gq)) :=
    fun _ s gq hReach hlen => (hB (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) hw0 (bhQueryKind gq)) s gq).2.2.1
      (hAt hReach hlen).2.2.1
  exact ⟨fun m s _ hReach gq hlen v hv => by
      obtain ⟨y, hy, hv_eq⟩ := (hB (fun _ _ => True) s gq).2.1 v hv
      obtain ⟨hyFit, hM, hD, hI, _⟩ := (hAt hReach hlen).2.1 y hy
      refine (hRch m v.2).2 ((hop1ReachState_iff_e2e S ℓ b w hw0 v.2).2 ?_)
      have hv2 : ofSt S ℓ v.2 = y.2 :=
        (congrArg (ofSt S ℓ) (congrArg Prod.snd hv_eq)).trans
          (cast_toVal_ιSort ℓ X25519Pt (CliSt S ℓ) y.2)
      dsimp only; rw [hv2]; exact ⟨hyFit, hM, hD, hI⟩,
    fun _ s gq _ hReach hlen => (hB (fun _ _ => True) s gq).1 (hAt hReach hlen).1,
    hKm,
    fun m s gq hR hL => wireQDom_mono (AIf S ℓ w hw0) (fun _ _ ⟨h1, bq, _, h2⟩ => ⟨h1, bq, h2⟩) (hKm m s gq hR hL),
    fun m s gq hR hL v hv => (hTight m s gq hR hL v hv).trans (hop1TightResp_le_cliBudget gq),
    fun m s gq hR hL v hv => (hTight m s gq hR hL v hv).trans (hop1TightResp_le_unif gq),
    fun m s gq hR hL v hv => ((hTight m s gq hR hL v hv).trans (hop1TightResp_le_cliBudget gq)).trans
      (cliGameAnsBudget_le_sessionGameAnsBound S ℓ qep n gq)⟩

private theorem hop1_exactX_handle_le_e2e_of (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    (qc : QueryCode (AIfW S ℓ w hwWin)) {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {cHandle : Comp (AtO ℓ) (AIfW S ℓ w hwWin) [σ, (SatC S ℓ w).Q] (.prod (SatC S ℓ w).R σ)}
    (hEq : cHandle = hσ ▸ (cliHop1Pipeline S ℓ w (hwPos hwWin)).liftComp (HProg S ℓ b qStart).handle)
    (hQIn : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cHandle) (s : σ.denote) (gq : (BhCliGA S ℓ).Domain) :
    let hw0 := hwPos hwWin
    exactX A (hop1EMF ℓ w) (ExtC S ℓ w hw0 qc) cHandle (HEnv S ℓ w s gq) ≤
      dynX (hop1E2EAns S ℓ w hw0 A) (hop1E2ESiteD S ℓ w hw0 (fun g x => qc.XQ g x + 6))
        (HHand S ℓ b qStart) (.cons (ofSt S ℓ (castDen hσ s)) (.cons ((E2EC S ℓ).qenc (clampSatGq w gq)) .nil)) := by
  subst hσ; let hw0 := hwPos hwWin
  exact (hop1_exactX_le_dynX hwWin hA qc _ hQIn _).trans (le_of_eq
    (hop1_lifted_core (S := S) (ℓ := ℓ) (w := w) (hw0 := hw0) A (fun g x => qc.XQ g x + 6)
      (fun _ _ => True) (HProg S ℓ b qStart).handle
      (simpleComp_cliAdapterHop1Prog S ℓ b qStart).2.1 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).2.1
      rfl rfl hEq (rho_handle_state_eq_mapEnv S ℓ w s gq)).2.2.2)

private theorem hop1_step_budget_kind1_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (AIfW S ℓ w hwWin)} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {cHandle : Comp (AtO ℓ) (AIfW S ℓ w hwWin) [σ, (SatC S ℓ w).Q] (.prod (SatC S ℓ w).R σ)}
    (hEq : cHandle = hσ ▸ (cliHop1Pipeline S ℓ w (hwPos hwWin)).liftComp (HProg S ℓ b qStart).handle)
    (hQIn : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cHandle)
    (hCostRo : ∀ (s : σ.denote) (sec : SignalPqxdh.Bytes), costAtS cHandle (HEnv S ℓ w s (.inl (.inl (.roQuery sec)))) ≤ 200) :
    let hw0 := hwPos hwWin; let E := hop1EMF ℓ w; let EC := ExtC S ℓ w hw0 qc
    ∀ (s : σ.denote) (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 → (encode gq).length ≤ n →
      (bhQueryTD w n + 5) + (35 * costAtS cHandle (HEnv S ℓ w s gq) + exactX A E EC cHandle (HEnv S ℓ w s gq)) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel1 (sessionIOBound ℓ qep n) := by
  intro hw0 E EC s gq hKind hlen
  have hRo : ∃ sec, gq = .inl (.inl (.roQuery sec)) := by
    rcases gq with (q_ki | _) | _
    · cases q_ki <;> first | exact ⟨_, rfl⟩ | cases hKind
    · cases hKind
    · cases hKind
  obtain ⟨sec, rfl⟩ := hRo
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hcH := hCostRo s sec; have hw192 := hwWin.2
  have hxs := (hop1_exactX_handle_le_e2e_of S ℓ b qStart w hwWin hA qc hσ hEq hQIn s _).trans
    (dynX_e2e_handle_roQuery_le S ℓ b qStart w n hwWin hQ
      (ofSt S ℓ (castDen hσ s)) sec hlen)
  unfold hop1KFuel1 bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack; linarith

private theorem hop1_step_budget_kind0_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (AIfW S ℓ w hwWin)} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc)
    {σ : Ty (AtS ℓ)} (hσ : σ = hop1SatStateTy S ℓ)
    {Rch : ℕ → σ.denote → Prop} (hRch : ∀ m s, Rch m s ↔ Hop1ReachState S ℓ b w (castDen hσ s))
    {cHandle : Comp (AtO ℓ) (AIfW S ℓ w hwWin) [σ, (SatC S ℓ w).Q] (.prod (SatC S ℓ w).R σ)}
    (hEq : cHandle = hσ ▸ (cliHop1Pipeline S ℓ w (hwPos hwWin)).liftComp (HProg S ℓ b qStart).handle)
    (hQIn : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) cHandle)
    (hCostEq : cHandle.cost = (HProg S ℓ b qStart).handle.cost) :
    let hw0 := hwPos hwWin; let E := hop1EMF ℓ w; let EC := ExtC S ℓ w hw0 qc
    ∀ (m : ℕ) (s : σ.denote) (gq : (BhCliGA S ℓ).Domain),
      Rch m s → bhQueryKind gq = 0 → (encode gq).length ≤ n →
      (bhQueryTD w n + 5) + (35 * costAtS cHandle (HEnv S ℓ w s gq) + exactX A E EC cHandle (HEnv S ℓ w s gq)) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) := by
  intro hw0 E EC m s gq hReach _ hlen
  have hcA : costAtS cHandle (HEnv S ℓ w s gq) ≤ (HProg S ℓ b qStart).handle.cost :=
    (costAtS_le_cost _ _).trans_eq hCostEq
  obtain ⟨_, hMir, hDrv, hInst⟩ := (hop1ReachState_iff_e2e S ℓ b w hw0 (castDen hσ s)).1 ((hRch m s).1 hReach)
  have hxs := (hop1_exactX_handle_le_e2e_of S ℓ b qStart w hwWin hA qc hσ hEq hQIn s gq).trans
    (autoOK_e2e_handle_at S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA
      ⟨fun x => Nat.add_le_add_right (hQ.1 x) 6, fun g hg x => Nat.add_le_add_right (hQ.2 g hg x) 6⟩
      (ofSt S ℓ (castDen hσ s)) gq ⟨hMir, hDrv, hInst⟩ hlen).2.2.2
  have hw192 := hwWin.2
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  unfold hop1KFuel0 bhQueryTD cliNatTSS sessionIOBound sessionGameAnsBound sessionAnsSlack; linarith

section InitFinXB
variable (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hwWin : RAMWordWindow w)
  {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
  (qc : QueryCode (AIfW S ℓ w hwWin))
include hA
local notation "QAct'" => cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)
local notation "EC'" => ExtC S ℓ w (hwPos hwWin) qc
local notation "PS'" => PSatW S ℓ b qStart w hwWin

theorem hop1_compXB_init : CompXB A (hop1EMF ℓ w) (EC') (PS').init (exactX A (hop1EMF ℓ w) (EC') (PS').init) :=
  compXB_exactX_on A _ _ (hop1ActiveAns_finite hwWin hA) _ (QAct').init

theorem hop1_compXB_finish : CompXB A (hop1EMF ℓ w) (EC') (PS').finish (exactX A (hop1EMF ℓ w) (EC') (PS').finish) :=
  compXB_exactX_on A _ _ (hop1ActiveAns_finite hwWin hA) _ (QAct').finish

theorem hop1_compXB_handle : CompXB A (hop1EMF ℓ w) (EC') (PS').handle (exactX A (hop1EMF ℓ w) (EC') (PS').handle) :=
  compXB_exactX_on A _ _ (hop1ActiveAns_finite hwWin hA) _ (QAct').handle

theorem hop1_exactX_init_le : exactX A (hop1EMF ℓ w) (EC') (PS').init (.cons () .nil) ≤ 50000 :=
  (hop1_init_all_of S ℓ b qStart w 0 0 hwWin A rfl rfl (QAct').init).1 hA qc

theorem hop1_exactX_finish_le : ∀ s bOut, exactX A (hop1EMF ℓ w) (EC') (PS').finish (.cons s (.cons bOut .nil)) ≤ 5000 :=
  (hop1_finish_all_of S ℓ b qStart w 0 (hwPos hwWin) A rfl rfl (QAct').finish).1 hwWin hA qc

end InitFinXB

section WireEvalIrred
attribute [local irreducible] wireEval

theorem hop1Reach_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w qTot : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (AIfW S ℓ w hwWin)) :
    ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval (PSatW S ℓ b qStart w hwWin).init (.cons () .nil)),
      Hop1Reach S ℓ b qStart w (hwPos hwWin) qTot v.2 :=
  (hop1_init_all_of S ℓ b qStart w qTot 0 hwWin A rfl rfl (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init).2.1

theorem hop1_compFitsW_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (A : AnsPred (AIfW S ℓ w hwWin)) :
    compFitsW w (sEncA ℓ) A (PSatW S ℓ b qStart w hwWin).init (.cons () .nil) :=
  (hop1_init_all_of S ℓ b qStart w 0 0 hwWin A rfl rfl (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).init).2.2.1

theorem hop1_compFitsW_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) {qTot : ℕ} (A : AnsPred (AIfW S ℓ w hwWin)) :
    ∀ m s bOut, m ≤ qTot → Hop1Reach S ℓ b qStart w (hwPos hwWin) m s →
      compFitsW w (sEncA ℓ) A (PSatW S ℓ b qStart w hwWin).finish (.cons s (.cons bOut .nil)) :=
  fun _ s bOut _ _ => (hop1_finish_all_of S ℓ b qStart w 0 (hwPos hwWin) A rfl rfl
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).finish).2.1 s bOut

theorem hop1_wireQDom_init (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (AIf S ℓ w hw0)) :
    WireQDom (AIf S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0) (wireEval (PSat S ℓ b qStart w hw0).init (.cons () .nil)) :=
  (hop1_lifted_core (S := S) (ℓ := ℓ) (w := w) (hw0 := hw0) A (fun _ _ => 0)
    (hop1DomPred S ℓ w nIO hw0) (HProg S ℓ b qStart).init
    (simpleComp_cliAdapterHop1Prog S ℓ b qStart).1 (redOps_isLeft_cliAdapterHop1Prog S ℓ b qStart).1
    rfl rfl rfl (ρE := .cons () .nil) rfl).2.2.1 trivial

theorem hop1_wireQDom_finish (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w nIO : ℕ)
    (hw0 : 0 < w) (A : AnsPred (AIf S ℓ w hw0)) :
    ∀ s bOut, WireQDom (AIf S ℓ w hw0) A (hop1DomPred S ℓ w nIO hw0)
      (wireEval (PSat S ℓ b qStart w hw0).finish (.cons s (.cons bOut .nil))) :=
  (hop1_finish_all_of S ℓ b qStart w nIO hw0 A rfl rfl (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0).finish).2.2

section HandleProjections
variable (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart qDR w n : ℕ)
  (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
  (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
  {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
include hS hℓ hWC hA
local notation "HAll'" => hop1_handle_all_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA rfl
  (fun _ _ => Iff.rfl) (pSat_handle_eq_lift S ℓ b qStart w (hwPos hwWin))
local notation "PS'" => PSatW S ℓ b qStart w hwWin
local notation "HR'" => Hop1Reach S ℓ b qStart w (hwPos hwWin)

theorem hop1Reach_step :
    ∀ m s, m < b.q_total + qStart + qDR → (HR') (m + 1) s →
      ∀ gq : (BhCliGA S ℓ).Domain, (encode gq).length ≤ n →
        ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval (PS').handle (HEnv S ℓ w s gq)), (HR') m v.2 :=
  (HAll').1

theorem hop1_compFitsW_handle :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), m < b.q_total + qStart + qDR →
      (HR') (m + 1) s → (encode gq).length ≤ n → compFitsW w (sEncA ℓ) A (PS').handle (HEnv S ℓ w s gq) :=
  (HAll').2.1

theorem hop1_wireQDom_handle_kindMatch :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), (HR') m s → (encode gq).length ≤ n →
      WireQDom (AIfW S ℓ w hwWin) A (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval (PS').handle (HEnv S ℓ w s gq)) :=
  (HAll').2.2.1

theorem hop1_wireQDom_handle :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), (HR') m s → (encode gq).length ≤ n →
      WireQDom (AIfW S ℓ w hwWin) A (hop1DomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin))
        (wireEval (PS').handle (HEnv S ℓ w s gq)) :=
  (HAll').2.2.2.1

theorem hop1_resp_bits_le_cliBudget :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), (HR') m s → (encode gq).length ≤ n →
      ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval (PS').handle (HEnv S ℓ w s gq)),
        RLen S ℓ w gq v.1 ≤ cliGameAnsBudget S ℓ qep gq :=
  (HAll').2.2.2.2.1

theorem hop1_resp_bits_le :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), (HR') m s → (encode gq).length ≤ n →
      ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval (PS').handle (HEnv S ℓ w s gq)),
        RLen S ℓ w gq v.1 ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23 :=
  (HAll').2.2.2.2.2.1

theorem hop1_resp_bits_le_ansBound :
    ∀ m s (gq : (BhCliGA S ℓ).Domain), (HR') m s → (encode gq).length ≤ n →
      ∀ v ∈ gsupp (AIfW S ℓ w hwWin) A (wireEval (PS').handle (HEnv S ℓ w s gq)),
        RLen S ℓ w gq v.1 ≤ sessionGameAnsBound ℓ qep n :=
  (HAll').2.2.2.2.2.2

end HandleProjections

end WireEvalIrred

theorem hop1_step_budget_kind1 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (AIfW S ℓ w hwWin)} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) :
    let hw0 := hwPos hwWin; let E := hop1EMF ℓ w; let EC := ExtC S ℓ w hw0 qc; let P_sat := PSat S ℓ b qStart w hw0
    ∀ (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 → (encode gq).length ≤ n →
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle (HEnv S ℓ w s gq) + exactX A E EC P_sat.handle (HEnv S ℓ w s gq)) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel1 (sessionIOBound ℓ qep n) :=
  hop1_step_budget_kind1_of S ℓ qep b qStart w n hwWin hA hQ rfl
    (pSat_handle_eq_lift S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (cliAdapterHop1PureSat_costAtS_roQuery_le S ℓ b qStart w (hwPos hwWin))

theorem hop1_step_budget_kind0 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    {A : AnsPred (AIfW S ℓ w hwWin)} (hA : Hop1AnsPredSpec S ℓ w (hwPos hwWin) A)
    {qc : QueryCode (AIfW S ℓ w hwWin)} (hQ : Hop1QueryXQSpec S ℓ w (hwPos hwWin) qc) :
    let hw0 := hwPos hwWin; let E := hop1EMF ℓ w; let EC := ExtC S ℓ w hw0 qc; let P_sat := PSat S ℓ b qStart w hw0
    ∀ (m : ℕ) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain),
      Hop1Reach S ℓ b qStart w hw0 m s → bhQueryKind gq = 0 → (encode gq).length ≤ n →
      (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle (HEnv S ℓ w s gq) + exactX A E EC P_sat.handle (HEnv S ℓ w s gq)) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) :=
  hop1_step_budget_kind0_of S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQ rfl (fun _ _ => Iff.rfl)
    (pSat_handle_eq_lift S ℓ b qStart w (hwPos hwWin))
    (cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)).handle
    (cliAdapterHop1PureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)).2.1

end ExportedProjections

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
