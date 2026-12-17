/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Closed `memOK` (`touched < ramTime`) Sidecar for Hop-1 CLI Adapter (`CliHop1Touched`, TCH-4)

Untrusted, proofs only (`Computational/Proofs/`). Provides the re-sampled Hop-1 CLI interface,
`hop1EMF` `ExtOKOnT`, `adapterSampCodeR_ok35HT`, unconditional `ShortAnsNonemptyAt`,
`cliSessIdxSer`, `cliHop1ShortAns`/`cliHop1AnsPred`, compiler bridges, `cliRespPairSer`, and
`bhPairHandlePC`/`cliHandlePC` `DesSerOKV`/`touched_where_at` theorems.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt ansBudgetSum natToBits ramRunPhase)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse Setup)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState PublicKey)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (BHDRCtlQuery Bytes e2eBhAdapterCodec e2eBhAdapterIface
  modelPrims realUnreachedPrims)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA cliModelPrimsA mprimAnsBudget sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG SessG bhGame cliBhGame)
open _root_.ReductionDsl (AtomicPureOp B BV512 BinStT Comp E2EAdapterTag E2ESessionTag Env GameCodec
  Iface Ops PlainT Sig Ty atomicPureOps atomicSig boolToParty e2eAdapterCodec
  e2eSessionTargetIface keyIndRdec recvResultDec recvResultEnc recvResultT sidOfV smQenc smRdec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_nat lawfulBitCodec_prod
  lawfulBitCodec_sum)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij WireBij.lift liftToQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface adapterWireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (sessPrimImpl_shortAnsAt
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOKG_of_V upd2_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode
  concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl_covers_bytesLit
  atomicLitTbl_covers_pbytesLit)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW gsupp
  numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre InOK LayoutOK Repr_valFitsW desStore_facts
  loadCfg ramLoad_eq regLen regOut regSt regX stStoreCode stStoreCode_safe writeWords_input_ge
  writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer SafeAll execs)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij (bhAdapterToQ bhAdapterWireBij)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (hop1HonestW)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DepAnd IsInr NSerSP SubNav
  bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryDes_desOK bhQueryTD
  e2eTargetGameCodecSat getInl getInr keyIndRSerFull keyIndRSerFull_bits keyIndRSerFull_time_le
  natDesSerOK_haltVS natSerSufS nsersCaseSub nsersConst nsersRaiseStk nsersSub pairQLoadCode
  pairQLoadCode_exec pairQLoadCode_safe sumDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerS.ofNSerI
  NSerS.ofNSerI_t e2eSessChalPrefix e2eSessChalSer e2eSessChalSer_bits e2eSessDom_tyFlat
  fits_iff_encode_nat_le noTblBitSlope noTblConst noTblConstB noTblConst_le_B noTblLenB noTblSer
  noTblSer_bits noTblSer_time_le noTblStk nsersProd nsersProd_t ptWidth rrFitsW
  sessFlatSer_len_le_B sp_sessFlatSer)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullTbl
  compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse lawful_sessionId)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_publicKey lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec
  shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode nserConst
  regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_nserPrefixed)
open Computational.Proofs.WordRAM.Native.SerI (nserNat nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer regQ_ge13 sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT InlineTbl.OKT
  InlineTbl.orElse_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (NSerST bhQueryDes_desOKT
  keyIndRSerFull_t natSerHaltST_spec noTblSer_t nsersCaseSub_t nsersConst_t nsersRaiseStk_t
  nsersSub_t pairQLoadCode_instrsTouchedBelow pairQLoadCode_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT asmExtOKCAtHT
  concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn
  compileComp_okAt_onOHT compileComp_okOnHT inlineE_extOKOnT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord
  (encodeSessionRecordOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables (compBaseMFTbl_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (nserNat_t nserPrefixed_t)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (desSerOKV_touched_where
  desStore_prefix_spec_touched glue_suf_spec_touched)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (sessFlatSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT ExtOKCAtHT ExtOKCHaltOn
  GenOKCFHT GenOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec t

local instance instBhCliGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhCliG S ℓ).Domain) :
    BitCodec ((BhCliG S ℓ).Range t) := OracleRangeCodec.codec t

/-! ## §1. Re-Sampled Hop-1 CLI Interface, `hop1EMF` `ExtOKOnT`, & Unconditional `ShortAnsNonemptyAt` -/

section PureOpsAndNonempty

/-- Re-sampled `e2eBhAdapterIface` replacing `atomicBaseSamplers` with `atomicBaseRand`. -/
@[expose] def e2eBhAdapterIfaceR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) : Iface (atomicSig ℓ Pt) (unifSpec + BhG S ℓ) :=
  reSampI (e2eBhAdapterIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0)

/-- Exact two-sided `WireBij` of `e2eBhAdapterIfaceR` onto `BhG S ℓ`. -/
@[expose] def bhAdapterWireBijR (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (w : ℕ) (hw0 : 0 < w) : WireBij (BhG S ℓ) (e2eBhAdapterIfaceR S ℓ Pt w hw0) :=
  let B := bhAdapterWireBij S ℓ Pt
  { toQ := B.toQ, enc_eq := B.enc_eq, ofQ := B.ofQ, ofQ_toQ := B.ofQ_toQ,
    toQ_ofQ := B.toQ_ofQ, ansBack := B.ansBack, dec_heq := B.dec_heq,
    ansFwd := B.ansFwd, back_fwd := B.back_fwd, fwd_back := B.fwd_back }

/-- Macro-free lifted compile interface for the Hop-1 CLI adapter. -/
noncomputable abbrev adapterCompileIfaceR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ X25519Pt) (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) :=
  adapterIface ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ) (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)

/-- Two-sided `WireBij` of `adapterCompileIfaceR S ℓ w hw0` onto `MPrimG ℓ X25519Pt + BhG S ℓ`. -/
@[expose] noncomputable def adapterWireBijR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireBij (MPrimG ℓ X25519Pt + BhG S ℓ) (adapterCompileIfaceR S ℓ w hw0) :=
  adapterWireBij ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ)
    (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (bhAdapterWireBijR S ℓ X25519Pt w hw0)

@[reducible] noncomputable instance instAdapterDomCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote) :=
  (adapterWireBijR S ℓ w hw0).domCodec

@[reducible] noncomputable instance instAdapterPairCodecR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    BitCodec (Σ q : (Σ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote),
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q) :=
  (adapterWireBijR S ℓ w hw0).pairCodec

/-- Unconditional `WireIso` from `wireSpec (adapterCompileIfaceR S ℓ w hw0)`. -/
@[expose] noncomputable def adapterWireIsoR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    WireIso (wireSpec (adapterCompileIfaceR S ℓ w hw0)) (MPrimG ℓ X25519Pt + BhG S ℓ) :=
  WireIso.ofBij (adapterWireBijR S ℓ w hw0)

/-- Macro-free sampler code on `adapterCompileIfaceR S ℓ w hw0` (`SampCodeOKHT` at `B = 35`). -/
@[expose] noncomputable def adapterSampCodeR (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    SampCode (adapterCompileIfaceR S ℓ w hw0) :=
  atomicSampCodeR w hw0 rfl

/-- Saturating `BhCliG S ℓ` game codec clamping `.inr ⟨idx, sq⟩` to `min idx (2 ^ (w - 2))`. -/
@[expose] def e2eBhAdapterCodecSat (S : Setup) (ℓ : ℕ) (Pt : Type := Empty) (w : ℕ) :
    GameCodec (atomicSig ℓ Pt) (BhCliG S ℓ) :=
  { e2eBhAdapterCodec S ℓ Pt with
    qenc
      | .inl q => (e2eBhAdapterCodec S ℓ Pt).qenc (.inl q)
      | .inr ⟨i, sq⟩ => (e2eBhAdapterCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) }

open Classical in
/-- Single-op `InlineTbl` covering `.encodeSessionRecord`. -/
@[expose] noncomputable def hop1ExtraTbl (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    InlineTbl (atomicPureOps ℓ Pt) :=
  fun o => if h : o = .encodeSessionRecord then some (h ▸ encodeSessionRecordOp ℓ Pt w) else none

/-- Full macro-free `ExtCode (atomicPureOps ℓ X25519Pt)` for the Hop-1 CLI adapter. -/
@[expose] noncomputable def hop1EMF (ℓ w : ℕ) : ExtCode (atomicPureOps ℓ X25519Pt) :=
  compFullEMF ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)

/-- Op-validity predicate for `cliAdapterHop1PureSat`. -/
@[expose] def hop1PureOpOK (ℓ : ℕ) (o : AtomicPureOp) : Prop :=
  o ≠ .spqrStateSplit ∧ (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap

/-- Polymorphic 7-tag active predicate on `adapterIface`. -/
@[expose] def adapterActiveTag {S : Setup} {ℓ w : ℕ}
    {MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt} {hw0 : 0 < w} :
    (adapterIface ℓ X25519Pt (BhG S ℓ) MP₀ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- Active-tag predicate on `adapterCompileIfaceR`: only the 7 `E2EAdapterTag` constructors. -/
abbrev hop1ActiveTag {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → Prop :=
  @adapterActiveTag S ℓ w (adapterBaseMP ℓ) hw0

theorem hop1ExtraTbl_OKT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w B : ℕ) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (hop1ExtraTbl ℓ Pt w) := by
  intro o io h; dsimp only [hop1ExtraTbl] at h
  split at h
  · next heq => subst heq; cases h; exact encodeSessionRecordOp_OKT ℓ Pt w B hw
  · cases h

theorem hop1FullTbl_covers (ℓ w : ℕ) (hw : 64 ≤ w) (o : AtomicPureOp) (ho : hop1PureOpOK ℓ o) :
    (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)).Covers o := by
  by_cases hMF : compMFOpB o = true
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl
      (compMFOpB_covers ℓ X25519Pt w hw o hMF))))
  · cases o with
    | pbytesLit m v | bytesLit m v =>
      have hv : v.length ≤ compOpSizeCap := ho.2
      have hv32 : v.length < 2 ^ 32 := by
        unfold compOpSizeCap _root_.ReductionDsl.reductionSizeBudget at hv; omega
      exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr (by
        first
        | exact atomicLitTbl_covers_pbytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv
        | exact atomicLitTbl_covers_bytesLit ℓ X25519Pt w compOpSizeCap hw m v hv32 hv))))
    | spqrStateSplit => exact absurd rfl ho.1
    | encodeSessionRecord =>
      exact InlineTbl.orElse_covers (Or.inr (by simp [InlineTbl.Covers, hop1ExtraTbl]))
    | _ => simp [compMFOpB] at hMF

/-- **Unconditional `ExtOKOnT` (`64 ≤ w`, `28 ≤ B`) on `hop1EMF ℓ w` under `sEnc`.** -/
theorem hop1EMF_extOKOnT (ℓ w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (hop1PureOpOK ℓ) w M (@sEnc (atomicSig ℓ X25519Pt) _) B (hop1EMF ℓ w) :=
  let h := inlineE_extOKOnT (M := M) (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w))
    (InlineTbl.orElse_OKT (compBaseMFTbl_OKT ℓ X25519Pt w B hw)
      (hop1ExtraTbl_OKT ℓ X25519Pt w B hw)) hB
  { findB_ok := h.findB_ok, anyB_ok := h.anyB_ok, mapB_ok := h.mapB_ok, foldrB_ok := h.foldrB_ok,
    op_ok := fun o _ _ _ _ _ ho ha => h.op_ok o _ _ _ _ _ (hop1FullTbl_covers ℓ w hw o ho) ha }

/-- **Unconditional `ExtOKOnT` (`64 ≤ w`, `28 ≤ B`) on `hop1EMF ℓ w` under `aEnc`.** -/
theorem hop1EMF_extOKOnT_aEnc (ℓ w B : ℕ) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (hop1PureOpOK ℓ) w M (aEnc ℓ X25519Pt) B (hop1EMF ℓ w) :=
  (sEnc_eq_aEnc ℓ X25519Pt) ▸ hop1EMF_extOKOnT ℓ w B hw hB M

/-- **Unconditional `SampCodeOKHT` (`B = 35`, `64 ≤ w`) for `adapterSampCodeR` under `sEnc`.** -/
theorem adapterSampCodeR_ok35HT (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (M : RAMMacros) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop) :
    SampCodeOKHT (O := atomicPureOps ℓ X25519Pt) P (w := w) (M := M)
      (enc := @sEnc (atomicSig ℓ X25519Pt) _) (A := A) 35 (adapterSampCodeR S ℓ w hw0) :=
  atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ X25519Pt) (M := M) P A hw64 rfl

theorem x25519Pt_encode_len_256 (p : X25519Pt) : (encode p).length = 256 :=
  vector_bv8_length (x25519EncT p).bytes

theorem x25519Pt_ptWidth_eq : ptWidth X25519Pt = 256 := x25519Pt_encode_len_256 default

private theorem shortAnsNonemptyAt_sessPrimSpec_x25519 (ℓ : ℕ) :
    ShortAnsNonemptyAt (SessionPrim.sessPrimSpec ℓ X25519Pt) (sessPrimAnsBudget ℓ) := by
  let sP := (cliModelPrimsA ℓ (modelPrims (realUnreachedPrims (fun _ => ([], []))) realPEParams)).sP
  have hFit := sessPrimImpl_shortAnsAt ℓ X25519Pt
    (fun p => (x25519Pt_encode_len_256 p).trans_le (by decide))
    sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam
  intro sq
  obtain ⟨a, ha⟩ := (SessionPrim.sessPrimImpl ℓ X25519Pt sP.C sP.K sP.Dh sP.encPt sP.encT
    sP.decT sP.lam sq).support_nonempty
  exact ⟨a, hFit sq a ha⟩

private abbrev SmSpec (ℓ : ℕ) :=
  _root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

private theorem encode_bhSm_sigma_none {ℓ : ℕ} (sq : (SmSpec ℓ).Domain) :
    ∃ r : (SmSpec ℓ).Range sq,
      encode (⟨sq, r⟩ : Σ q' : (SmSpec ℓ).Domain, (SmSpec ℓ).Range q') = encode sq ++ [false] := by
  rcases sq with (((q | q) | q) | q) | q <;> exact ⟨none, rfl⟩

/-- **100% Unconditional `ShortAnsNonemptyAt`** on `MPrimGA ℓ X25519Pt + BhGA S ℓ`. -/
theorem shortAnsNonemptyAt_hop1_uncond (S : Setup) (ℓ : ℕ) :
    ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)) := by
  have hMPrim : ShortAnsNonemptyAt (MPrimGA ℓ X25519Pt) (mprimAnsBudget ℓ) := fun mq => by
    obtain ⟨a, ha⟩ := shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec
      (shortAnsNonemptyAt_sessPrimSpec_x25519 ℓ) mq
    exact ⟨a, by rcases mq with _ | _ <;> exact ha⟩
  refine shortAnsNonemptyAt_sum hMPrim ?_
  rintro ((kq | cq) | ⟨idx, sq⟩)
  · refine ⟨KeyIndResponse.noneResp, ?_⟩
    have hNone : encode KeyIndResponse.noneResp = [false, false] := by
      simp [encode, SignalPqxdh.NativeCodecs.enc, natToBits]
    change (false :: false :: (encode kq ++ encode KeyIndResponse.noneResp)).length ≤
      (false :: false :: encode kq).length + 2 ^ 17
    rw [hNone]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · refine ⟨(none : (BhG S ℓ).Range (.inl (.inr cq))), ?_⟩
    change (false :: true :: (encode cq ++ [false])).length ≤
      (false :: true :: encode cq).length + 2 ^ 17
    simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · obtain ⟨dAns, hdAns⟩ := encode_bhSm_sigma_none sq
    refine ⟨dAns, ?_⟩
    have h1Le : 1 ≤ bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩) := by
      rcases sq with (((_ | _) | _) | _) | _ <;> dsimp only [bhAnsBudgetTight] <;> omega
    change (true :: (encode idx ++
        encode (⟨sq, dAns⟩ : Σ q' : (SmSpec ℓ).Domain, (SmSpec ℓ).Range q'))).length ≤
      (true :: (encode idx ++ encode sq)).length + bhAnsBudgetTight S ℓ (.inr ⟨idx, sq⟩)
    rw [hdAns]; simp only [List.length_cons, List.length_append, List.length_nil]; omega

end PureOpsAndNonempty

/-! ## §2. `cliSessIdxSer`, `cliHop1ShortAns`, `cliHop1AnsPred`, & `honest_to_A` -/

section ConcreteQueryCode

/-- Wire-pulled-back `ShortAnsAt` predicate on `adapterCompileIfaceR S ℓ w hw0`. -/
@[expose] noncomputable def hop1WireShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop :=
  ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w hw0))
    (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘ (adapterWireIsoR S ℓ w hw0).toQ)

/-- Answer-encoded suffix bytes on `MPrimG ℓ X25519Pt + BhG S ℓ` for each `E2EAdapterTag`. -/
@[expose] def hop1BhAnsEnc {S : Setup} {ℓ : ℕ} :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → List Bool
  | .inl (.inl _), r | .inl (.inr _), r
  | .inr ⟨_, .inl (.inl (.inl (.inl _)))⟩, r | .inr ⟨_, .inl (.inl (.inl (.inr _)))⟩, r
  | .inr ⟨_, .inl (.inl (.inr _))⟩, r | .inr ⟨_, .inl (.inr _)⟩, r
  | .inr ⟨_, .inr _⟩, r => encode r

theorem adapterWireBijR_sigma_split (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g0 : E2EAdapterTag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom (.inl (.inr (.inr g0)))).denote)
    (y : ((adapterCompileIfaceR S ℓ w hw0).cod (.inl (.inr (.inr g0)))).denote) :
    let g : (adapterCompileIfaceR S ℓ w hw0).Tag := .inl (.inr (.inr g0))
    let Bij := adapterWireBijR S ℓ w hw0
    encode (⟨⟨g, x⟩, y⟩ :
        Σ q : (Σ g' : (adapterCompileIfaceR S ℓ w hw0).Tag,
          ((adapterCompileIfaceR S ℓ w hw0).dom g').denote),
          (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q) =
      encode (Bij.toQ g x) ++
        hop1BhAnsEnc ((bhAdapterWireBijR S ℓ X25519Pt w hw0).toQ g0 x)
          ((bhAdapterWireBijR S ℓ X25519Pt w hw0).ansFwd g0 x y) := by
  intro g Bij
  cases g0 with
  | ki | ctl => rfl
  | tr =>
    rcases x with ⟨i, p, m, r⟩
    change true :: true :: (encode i ++ (false :: false :: false :: false ::
        ((encode (boolToParty p) ++ (encode m ++ encode r)) ++ encode (α := Option Bytes) y))) =
      (true :: true :: (encode i ++ (false :: false :: false :: false ::
        (encode (boolToParty p) ++ (encode m ++ encode r))))) ++ encode (α := Option Bytes) y
    simp only [List.cons_append, List.append_assoc]
  | ch =>
    rcases x with ⟨i, p, m0, m1, r⟩
    change true :: true :: (encode i ++ (false :: false :: false :: true ::
        ((encode (boolToParty p) ++ (encode m0 ++ (encode m1 ++ encode r))) ++
          encode (α := Option Bytes) y))) =
      (true :: true :: (encode i ++ (false :: false :: false :: true ::
        (encode (boolToParty p) ++ (encode m0 ++ (encode m1 ++ encode r)))))) ++
        encode (α := Option Bytes) y
    simp only [List.cons_append, List.append_assoc]
  | dl =>
    rcases x with ⟨i, p, c⟩
    change true :: true :: (encode i ++ (false :: false :: true ::
        ((encode (boolToParty p) ++ encode c) ++ encode (y.map recvResultDec)))) =
      (true :: true :: (encode i ++ (false :: false :: true ::
        (encode (boolToParty p) ++ encode c)))) ++ encode (y.map recvResultDec)
    simp only [List.cons_append, List.append_assoc]
  | ij =>
    rcases x with ⟨i, p, c⟩
    change true :: true :: (encode i ++ (false :: true ::
        ((encode (boolToParty p) ++ encode c) ++ encode (y.map recvResultDec)))) =
      (true :: true :: (encode i ++ (false :: true ::
        (encode (boolToParty p) ++ encode c)))) ++ encode (y.map recvResultDec)
    simp only [List.cons_append, List.append_assoc]
  | cr =>
    rcases x with ⟨i, p⟩
    change true :: true :: (encode i ++ (true ::
        (encode (boolToParty p) ++ encode (α := Option (GhostState Bytes)) y))) =
      (true :: true :: (encode i ++ (true :: encode (boolToParty p)))) ++
        encode (α := Option (GhostState Bytes)) y
    simp only [List.cons_append, List.append_assoc]

theorem lawful_adapterTarget_domain (S : Setup) (ℓ : ℕ) :
    LawfulBitCodec (MPrimG ℓ X25519Pt + BhG S ℓ).Domain := by
  have hPt : LawfulBitCodec X25519Pt := fun p tail => by
    show (do
      let (pk, rest) ← BitCodec.decode (α := PublicKey) (encode (x25519EncT p) ++ tail)
      let pt ← x25519DecT pk
      pure (pt, rest)) = some (p, tail)
    rw [lawful_publicKey (x25519EncT p) tail]
    have hdec : x25519DecT (x25519EncT p) = some p := by
      unfold x25519DecT x25519EncT
      split
      · rfl
      · next hn => exact absurd p.property hn
    simp [hdec]
  have hCtl : LawfulBitCodec (BHDRCtlQuery S) := fun ⟨sid⟩ tail => by
    change Option.map (fun p => (BHDRCtlQuery.startDR p.1, p.2))
      (BitCodec.decode (encode sid ++ tail)) = some (BHDRCtlQuery.startDR sid, tail)
    rw [lawful_sessionId S sid tail]; rfl
  exact lawfulBitCodec_sum (lawful_mPrimG_domain ℓ X25519Pt hPt)
    (lawfulBitCodec_sum (lawfulBitCodec_sum (lawful_keyIndQuery S) hCtl)
      (lawfulBitCodec_prod lawfulBitCodec_nat (lawful_sessG_domain ℓ)))

/-- Indexed SM query serializer (`stk = 0`) on `.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)`. -/
@[expose] def cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    NSerS w (aEnc ℓ Pt) regQ 0 (.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)) [] :=
  nsersProd regQ_ge13
    (NSerS.ofNSerI (nserPrefixed regQ_ge13 [true, true]
      (nserNat (w := w) (enc := aEnc ℓ Pt) regQ_ge13 [false])))
    (NSerS.ofNSerI (nserPrefixed regQ_ge13 (e2eSessChalPrefix gS)
      (flatSer regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true])))

theorem cliSessIdxSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag)
    (ix : (Ty.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)).denote) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).bits ix =
      [true, true] ++ (encode ix.1 ++
        encode (e2eSessionToQ ℓ Pt gS ix.2 : (SessG ℓ).Domain)) := by
  rcases ix with ⟨i, x'⟩
  have hR := e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] gS x'
  simp only [List.nil_append] at hR
  have hPathEq :
      (flatSer (w := w) (S := atomicSig ℓ Pt) regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS)
        (e2eSessDom_tyFlat gS) [true]).bits x' =
      (flatSer (w := w) (S := atomicSig ℓ Pt) regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS)
        (e2eSessDom_tyFlat gS) []).bits x' := by
    cases gS <;> rfl
  change ([true, true] ++ encode i) ++ (e2eSessChalPrefix gS ++ _) = _
  rw [hPathEq]
  change ([true, true] ++ encode i) ++
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] gS).bits x' = _
  rw [hR, List.append_assoc]

theorem cliSessIdxSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerST
      (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS) :=
  nsersProd_t regQ_ge13
    (NSerS.ofNSerI_t (nserPrefixed_t regQ_ge13 [true, true] (nserNat_t regQ_ge13 [false])))
    (NSerS.ofNSerI_t (nserPrefixed_t regQ_ge13 (e2eSessChalPrefix gS)
      (sessFlatSer_t regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true])))

theorem cliSessIdxSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (gS : E2ESessionTag) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).len ≤ 600 := by
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) regQ_ge13
    ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true]
  have hnF := navCode_length_le [false]
  cases gS <;>
    { dsimp only [cliSessIdxSer, nsersProd, NSerS.ofNSerI, nserPrefixed, nserNat,
        e2eSessChalPrefix, e2eSessionTargetIface, PlainT, BV512, B,
        List.length_cons, List.length_nil, noTblLenB] at hf hnF ⊢
      omega }

theorem sp_cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : ℕ} (gS : E2ESessionTag) (o : ℕ)
    (ho : o + (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).len ≤ N) :
    SmallP N ((cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold cliSessIdxSer at ho ⊢
  simp only [nsersProd, NSerS.ofNSerI, smallP_append] at ho ⊢
  exact ⟨sp_nserPrefixed regQ_ge13 [true, true] _ o (by omega) fun o' ho' =>
      sp_sessFlatSer (S := atomicSig ℓ Pt) regQ_ge13 .nat rfl [false] o' ho',
    sp_nserPrefixed regQ_ge13 (e2eSessChalPrefix gS) _ _ (by omega) fun o' ho' =>
      sp_sessFlatSer regQ_ge13 ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS)
        [true] o' ho'⟩

/-- Pure `ShortAnsAt`-level answer bound on `adapterCompileIfaceR` at SM cap `capS`. -/
@[expose] noncomputable def cliHop1ShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (capS : ℕ) :
    AnsPred (adapterCompileIfaceR S ℓ w hw0)
  | .inl (.inr (.inr .ki)), _, y => (encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17
  | .inl (.inr (.inr .ctl)), _, y => (encode (α := Option ℕ) y).length ≤ 2 ^ 17
  | .inl (.inr (.inr .tr)), _, y | .inl (.inr (.inr .ch)), _, y =>
      (encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .dl)), _, y | .inl (.inr (.inr .ij)), _, y =>
      (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS
  | .inl (.inr (.inr .cr)), _, y => (encode (α := Option (GhostState Bytes)) y).length ≤ capS
  | .inl (.inl _), _, _ | .inl (.inr (.inl _)), _, _ | .inr _, _, _ => True

/-- Concrete `AnsPred` on `adapterCompileIfaceR` adding word-width admissibility. -/
@[expose] noncomputable def cliHop1AnsPred (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (capS : ℕ) :
    AnsPred (adapterCompileIfaceR S ℓ w hw0)
  | .inl (.inr (.inr .ki)), _, y => (encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17
  | .inl (.inr (.inr .ctl)), _, y => (encode (α := Option ℕ) y).length ≤ 2 * w + 3
  | .inl (.inr (.inr .tr)), _, y | .inl (.inr (.inr .ch)), _, y =>
      (encode (α := Option Bytes) y).length ≤ capS
  | .inl (.inr (.inr .dl)), _, y | .inl (.inr (.inr .ij)), _, y =>
      (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))
  | .inl (.inr (.inr .cr)), _, y => (encode (α := Option (GhostState Bytes)) y).length ≤ capS
  | .inl (.inl _), _, _ | .inl (.inr (.inl _)), _, _ | .inr _, _, _ => True

theorem optNat_valFitsW_iff_encode_le {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (w : ℕ) (y : Option ℕ) :
    ValFitsW w enc (.opt .nat) y ↔ (encode y).length ≤ 2 * w + 3 := by
  cases y with
  | none => change True ↔ ([false] : List Bool).length ≤ 2 * w + 3; simp
  | some n =>
    change Fits w n ↔ (true :: encode n).length ≤ 2 * w + 3
    rw [fits_iff_encode_nat_le, List.length_cons]; omega

theorem cliHop1ShortAns_of_wireShortAns (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) {capS : ℕ}
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (g : (adapterCompileIfaceR S ℓ w hw0).Tag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom g).denote)
    (y : ((adapterCompileIfaceR S ℓ w hw0).cod g).denote)
    (hP : hop1WireShortAns S ℓ w hw0 ⟨g, x⟩ y) :
    cliHop1ShortAns S ℓ w hw0 capS g x y := by
  let Bij := adapterWireBijR S ℓ w hw0
  let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
    (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
  match g with
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => trivial
  | .inl (.inr (.inr g0)) =>
    have hsp := congrArg List.length (adapterWireBijR_sigma_split S ℓ w hw0 g0 x y)
    rw [List.length_append] at hsp
    have h1 : (encode (⟨⟨.inl (.inr (.inr g0)), x⟩, y⟩ :
        Σ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
          (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q)).length ≤
        (encode (Bij.toQ (.inl (.inr (.inr g0))) x)).length +
        ansW (Bij.toQ (.inl (.inr (.inr g0))) x) := hP
    dsimp only [Bij] at h1 ⊢
    rw [hsp] at h1
    have hAns : (hop1BhAnsEnc ((bhAdapterWireBijR S ℓ X25519Pt w hw0).toQ g0 x)
        ((bhAdapterWireBijR S ℓ X25519Pt w hw0).ansFwd g0 x y)).length ≤
        ansW (Bij.toQ (.inl (.inr (.inr g0))) x) := by dsimp only [Bij]; omega
    cases g0 with
    | ki | ctl => exact hAns
    | tr =>
      rcases x with ⟨_, _, _, _⟩
      exact hAns.trans (by
        dsimp only [ansW, ansBudgetSum, Bij, adapterWireBijR, adapterWireBij, bhAdapterWireBijR,
          bhAdapterWireBij, WireBij.lift, liftToQ, bhAdapterToQ, e2eSessionToQ, bhAnsBudgetTight]
        omega)
    | ch =>
      rcases x with ⟨_, _, _, _, _⟩
      exact hAns.trans (by
        dsimp only [ansW, ansBudgetSum, Bij, adapterWireBijR, adapterWireBij, bhAdapterWireBijR,
          bhAdapterWireBij, WireBij.lift, liftToQ, bhAdapterToQ, e2eSessionToQ, bhAnsBudgetTight]
        omega)
    | dl | ij =>
      rcases x with ⟨_, _, _⟩
      exact hAns.trans (by
        dsimp only [ansW, ansBudgetSum, Bij, adapterWireBijR, adapterWireBij, bhAdapterWireBijR,
          bhAdapterWireBij, WireBij.lift, liftToQ, bhAdapterToQ, e2eSessionToQ, bhAnsBudgetTight]
        omega)
    | cr =>
      rcases x with ⟨_, _⟩
      exact hAns.trans (by
        dsimp only [ansW, ansBudgetSum, Bij, adapterWireBijR, adapterWireBij, bhAdapterWireBijR,
          bhAdapterWireBij, WireBij.lift, liftToQ, bhAdapterToQ, e2eSessionToQ, bhAnsBudgetTight]
        omega)

private theorem rrFitsW_of_wf {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (a : Option (RecvResult (Plain ℓ)))
    (hWF : ∀ t i m, a = some (.accepted t i m) → t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31)) :
    rrFitsW w ((a.map (recvResultEnc (Pt := X25519Pt))).map
      (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) := by
  have hMapEq : ((a.map (recvResultEnc (Pt := X25519Pt))).map
      (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) = a := by
    rcases a with _ | (_ | ⟨_, _, _⟩) <;> rfl
  rw [hMapEq]
  rcases a with _ | (_ | ⟨t, i, m⟩)
  · trivial
  · trivial
  · obtain ⟨ht, hi⟩ := hWF t i m rfl
    exact ⟨ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
      hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- **`honest_to_A`** for `cliHop1AnsPred`. -/
theorem cliHop1AnsPred_of_hop1HonestW (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {capS : ℕ} (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (g : (adapterCompileIfaceR S ℓ w hw0).Tag)
    (x : ((adapterCompileIfaceR S ℓ w hw0).dom g).denote)
    (a : (MPrimGA ℓ X25519Pt + BhGA S ℓ).Range ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩))
    (hHon : hop1HonestW w S ℓ ((adapterWireIsoR S ℓ w hw0).toQ ⟨g, x⟩) a) :
    cliHop1AnsPred S ℓ w hw0 capS g x ((adapterWireIsoR S ℓ w hw0).ansBack ⟨g, x⟩ a) := by
  match g with
  | .inl (.inl _) | .inl (.inr (.inl _)) | .inr _ => trivial
  | .inl (.inr (.inr g0)) =>
    have hWShort : hop1WireShortAns S ℓ w hw0 ⟨.inl (.inr (.inr g0)), x⟩
        ((adapterWireIsoR S ℓ w hw0).ansBack ⟨.inl (.inr (.inr g0)), x⟩ a) :=
      (shortAnsAt_wireIso_iff (adapterWireIsoR S ℓ w hw0)
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
        ⟨.inl (.inr (.inr g0)), x⟩ a).1
        ((shortAnsAt_sum_inr_iff (MPrimGA ℓ X25519Pt) (BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) _ a).2 hHon.1)
    have hSh := cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS (.inl (.inr (.inr g0))) x _ hWShort
    cases g0 with
    | ki | tr | ch | cr => exact hSh
    | ctl =>
      refine (optNat_valFitsW_iff_encode_le (S₀ := atomicSig ℓ X25519Pt)
        (enc := aEnc ℓ X25519Pt) w a).1 ?_
      cases a with
      | none => trivial
      | some idx => exact (hHon.2 idx rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    | dl | ij => exact ⟨hSh, rrFitsW_of_wf hw64 a fun t i m h => hHon.2 t i m h⟩

end ConcreteQueryCode

/-! ## §3. Parametric Compiler Bridges (`ExtOKCHaltOn` / `GenOKCHT` / `GenOKCFHT` / `CompOKGHT`) -/

section CompilerBridges

theorem hop1ExtCodeC_extOKCHaltOn {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    (E : ExtCode (atomicPureOps ℓ X25519Pt)) :
    ExtOKCHaltOn P (@hop1ActiveTag S ℓ w (hwPos hWin)) w M (aEnc ℓ X25519Pt) A 35 E
      (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) := by
  rw [← sEnc_eq_aEnc ℓ X25519Pt]
  exact asmExtOKCHaltOn P (@hop1ActiveTag S ℓ w (hwPos hWin)) (E := E)
    (adapterSampCodeR S ℓ w (hwPos hWin)) qc concreteCompMapCfmCode (by decide)
    (adapterSampCodeR_ok35HT S ℓ w (hwPos hWin) hWin.1 M A P) hqcHT
    (concreteCompMapCfmCode_okHT P le_rfl)

theorem hop1ExtCodeC_extOKCAtHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin))) :
    ExtOKCAtHT (O := atomicPureOps ℓ X25519Pt) P w M (aEnc ℓ X25519Pt) A 35
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hWin)) qc) :=
  asmExtOKCAtHT (O := atomicPureOps ℓ X25519Pt) P (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    concreteCompMapCfmCode (by decide)

theorem compileComp_hop1_okOnHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    GenOKCHT P w M (aEnc ℓ X25519Pt) A 35
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) X cm :=
  compileComp_okOnHT P (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc)
    (hop1EMF_extOKOnT_aEnc ℓ w 35 hWin.1 (by decide) M)
    (hop1ExtCodeC_extOKCHaltOn hWin M P A qc hqcHT (hop1EMF ℓ w))
    (by decide) (by have := hWin.2; omega) hX hO hQ

theorem compileComp_hop1_okAt_onOHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin))).Range q → Prop)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : QueryCodeOKOnHT (O := atomicPureOps ℓ X25519Pt) P w M
      (@sEnc (atomicSig ℓ X25519Pt) _) A 35 (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : CompXB A (hop1EMF ℓ w) (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : QueriesIn (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    GenOKCFHT P w M (aEnc ℓ X25519Pt) A
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) (fun ρ => 35 * costAtS cm ρ + X ρ) cm :=
  compileComp_okAt_onOHT P (hop1EMF ℓ w)
    (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc)
    (hop1EMF_extOKOnT_aEnc ℓ w 35 hWin.1 (by decide) M)
    (hop1ExtCodeC_extOKCHaltOn hWin M P A qc hqcHT (hop1EMF ℓ w))
    (hop1ExtCodeC_extOKCAtHT hWin M P A qc) (by decide) (by have := hWin.2; omega) hX hO hQ

theorem compilePhase_compOKGHT_of_genOKCFHT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {f : Env Γ → ℕ}
    (hg : GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) f cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ f ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time :=
  let ⟨hlen, time, htime, hok⟩ := hg
  ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom
      (blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len]))⟩

theorem compilePhase_compOKGHT_of_genOKCHT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hg : GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time :=
  compilePhase_compOKGHT_of_genOKCFHT pc hg hroom

end CompilerBridges

/-! ## §4. `cliRespPairSer`, `bhPairHandlePC`, `cliHandlePC`, & `touched_where_at` Closers -/

section PhaseAndResidualClosers

/-- Query-dispatched stack-buffered serializer (`stk = 3`) for `e2eBhAdapterCodecSat`. -/
@[expose] def cliRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).Q (e2eBhAdapterCodecSat S ℓ Pt w).R) π :=
  let PairT := Ty.prod (e2eBhAdapterCodecSat S ℓ Pt w).Q (e2eBhAdapterCodecSat S ℓ Pt w).R
  let root := SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π (fun _ => True)
  let qNav := root.fst; let rNav := root.snd
  let noneKi := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT (BitCodec.encode (0 : ℕ)) π)
  let noneOpt := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT [false] π)
  let rAtKi := rNav.weaken (fun _ h => h.fst.fst); let rL_ki := rAtKi.asInl
  let armKi := nsersCaseSub regLen_ge13 rAtKi
    (nsersCaseSub regLen_ge13 rL_ki (nsersSub rL_ki.asInl (keyIndRSerFull w rL_ki.asInl.πs)) noneKi)
    noneKi
  let rAtCtl := rNav.weaken (fun _ h => h.fst.fst); let rL_ctl := rAtCtl.asInl
  let optSer := fun (t : Ty (atomicSig ℓ Pt)) (ht : t.NoTbl) (hle : noTblStk t ≤ 3) (πs : List Bool) =>
    nsersRaiseStk hle (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht πs)
  let armCtl := nsersCaseSub regLen_ge13 rAtCtl
    (nsersCaseSub regLen_ge13 rL_ctl noneOpt
      (nsersSub rL_ctl.asInr (optSer (.opt .nat) trivial (by simp [noTblStk]) rL_ctl.asInr.πs)))
    noneOpt
  let armLeft := nsersCaseSub regLen_ge13 qNav.asInl armKi armCtl
  let rAtSm := rNav.weaken (fun _ h => h.fst); let rR_sm := rAtSm.asInr
  let sqAtSm := (qNav.asInr.weaken (fun _ h => h.fst)).snd
  let optB32Ser := optSer (.opt (B 32)) trivial (by simp [noTblStk])
  let optRrSer := optSer (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩
    (by simp [noTblStk])
  let optBinSer := optSer (.opt BinStT) trivial (by simp [noTblStk])
  let n0 := (rR_sm.weaken (fun _ h => h.fst)).fst
  let n1 := (rR_sm.weaken (fun _ h => h.fst.fst)).fst
  let n2 := ((rR_sm.weaken (fun _ h => h.fst.fst.fst)).snd).fst
  let n3 := ((rR_sm.weaken (fun _ h => h.fst.fst.fst.fst)).snd).fst
  let n4 := ((rR_sm.weaken (fun _ h => h.fst.fst.fst.fst)).snd).snd
  let sq1 := sqAtSm.asInr; let sq2 := sq1.asInr; let sq3 := sq2.asInr
  let armSmOk := nsersCaseSub regLen_ge13 sqAtSm (nsersSub n0 (optB32Ser n0.πs))
    (nsersCaseSub regLen_ge13 sq1 (nsersSub n1 (optB32Ser n1.πs))
      (nsersCaseSub regLen_ge13 sq2 (nsersSub n2 (optRrSer n2.πs))
        (nsersCaseSub regLen_ge13 sq3 (nsersSub n3 (optRrSer n3.πs))
          (nsersSub n4 (optBinSer n4.πs)))))
  (nsersCaseSub regLen_ge13 qNav armLeft (nsersCaseSub regLen_ge13 rAtSm noneOpt armSmOk)).toNSerS

theorem cliRespPairSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (cliRespPairSer S ℓ w Pt π) := by
  unfold cliRespPairSer
  refine NSerSP.toNSerS_t (nsersCaseSub_t regLen_ge13 _
    (nsersCaseSub_t regLen_ge13 _
      (nsersCaseSub_t regLen_ge13 _
        (nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (keyIndRSerFull_t w _))
          (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)))
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)))
      (nsersCaseSub_t regLen_ge13 _
        (nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
          (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt .nat) trivial _))))
        (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))))
    (nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
      (nsersCaseSub_t regLen_ge13 _
        (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _)))
        (nsersCaseSub_t regLen_ge13 _
          (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _)))
          (nsersCaseSub_t regLen_ge13 _
            (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13
              (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _)))
            (nsersCaseSub_t regLen_ge13 _
              (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13
                (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _)))
              (nsersSub_t _ (nsersRaiseStk_t _
                (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt BinStT) trivial _)))))))))

private theorem optRecvResult_bits_cli {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (rr? : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π).bits rr? =
      encode (rr?.map recvResultDec) := by
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π rr?]
  rcases rr? with _ | (⟨⟩ | ⟨_, _, m?⟩)
  · rfl
  · rfl
  · cases m? <;> rfl

local macro "cliResp_dsimp" : tactic =>
  `(tactic| dsimp only [e2eBhAdapterCodecSat, e2eBhAdapterCodec, e2eAdapterCodec, smQenc, smRdec,
      cliRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst,
      nsersRaiseStk, NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken,
      SubNav.asInl, SubNav.asInr, getInl, getInr, List.nil_append, List.cons_append,
      List.length_cons, List.length_nil] at *)

theorem cliRespPairSer_bits (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    (cliRespPairSer S ℓ w Pt π).bits ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) =
      @encode ((BhCliG S ℓ).Range t) (OracleRangeCodec.codec t)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r) := by
  rcases t with (kq | ⟨sid⟩) | ⟨i, (((_ | _) | _) | _) | _⟩
  · rcases r with (kr | _) | _ <;> [ (cliResp_dsimp; exact keyIndRSerFull_bits w _ kr); rfl; rfl ]
  · rcases r with (_ | optIdx) | _ <;> [ rfl;
      (cliResp_dsimp; exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat)
        trivial _ optIdx); rfl ]
  · rcases r with _ | ⟨w?, _, _⟩ <;> [ rfl;
      (cliResp_dsimp; exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32))
        trivial _ w?) ]
  · rcases r with _ | ⟨w?, _, _⟩ <;> [ rfl;
      (cliResp_dsimp; exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32))
        trivial _ w?) ]
  · rcases r with _ | ⟨_, rr?, _⟩ <;> [ rfl; (cliResp_dsimp; exact optRecvResult_bits_cli _ rr?) ]
  · rcases r with _ | ⟨_, rr?, _⟩ <;> [ rfl; (cliResp_dsimp; exact optRecvResult_bits_cli _ rr?) ]
  · rcases r with _ | ⟨_, _, st?⟩ <;> [ rfl;
      (cliResp_dsimp; simpa using noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt BinStT) trivial _ st?) ]

private theorem lawful_bhCliRange (S : Setup) (ℓ : ℕ) (t : (BhCliG S ℓ).Domain) :
    @LawfulBitCodec ((BhCliG S ℓ).Range t) (OracleRangeCodec.codec t) := by
  rcases t with (_ | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact lawful_keyIndResponse
  all_goals lawful_codec

theorem cliBhGame_decR_cliRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (π : List Bool) (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    (cliBhGame S ℓ).decR t ((cliRespPairSer S ℓ w Pt π).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r)) =
      (e2eBhAdapterCodecSat S ℓ Pt w).rdec t r := by
  rw [cliRespPairSer_bits]
  exact @nativeWire_decodeOut_encode ((BhCliG S ℓ).Range t) (OracleRangeCodec.codec t)
    (lawful_bhCliRange S ℓ t) _ ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r)

private theorem noTblSer_time_le_48 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : Ty (atomicSig ℓ Pt)) (ht : t.NoTbl) (πs : List Bool) (v : t.denote)
    (hs : noTblBitSlope t = 48) (hB : noTblConstB t πs.length ≤ 400) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht πs).time v ≤
      48 * ((noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht πs).bits v).length + 400 := by
  have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht πs v
  have hc := (noTblConst_le_B t πs).trans hB
  rw [hs] at ha; omega

private theorem cliRespPairSer_tS_le_left (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (kc : KeyIndQuery S ⊕ BHDRCtlQuery S) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inl kc), r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inl kc), r)).length + 5000 := by
  have hn_f := navCode_length_le [false]; have hn_ft := navCode_length_le [false, true]
  have hn_t := navCode_length_le [true]; have hn_tt := navCode_length_le [true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_ft hn_t hn_tt
  have he0 : (encode (0 : ℕ)).length ≤ 10 := by
    change (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 10
    simp [natToBits]
  rcases kc with kq | ⟨sid⟩
  · rcases r with (kr | _) | _
    · have hk := keyIndRSerFull_time_le (ℓ := ℓ) (Pt := Pt) w (π := [true, true, true]) (by decide) kr
      rw [← keyIndRSerFull_bits w [true, true, true] kr] at hk
      cliResp_dsimp; omega
    all_goals cliResp_dsimp; generalize (encode (0 : ℕ)).length = k0 at he0 ⊢; omega
  · rcases r with (_ | optIdx) | _
    · cliResp_dsimp; omega
    · have ha := noTblSer_time_le_48 (ℓ := ℓ) (w := w) (Pt := Pt) (.opt .nat) trivial
        [true, true, true] optIdx rfl (by dsimp only [noTblConstB, List.length_cons, List.length_nil]; omega)
      cliResp_dsimp; omega
    · cliResp_dsimp; omega

private theorem cliRespPairSer_tS_le_tr_ch (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (i : ℕ) (tc : (CryptoGames.Party × Plain ℓ × Option (BitVec 512)) ⊕
      (CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512)))
    (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inr (i, .inl (.inl (.inl tc)))), r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inr (i, .inl (.inl (.inl tc)))), r)).length + 5000 := by
  have hn_f := navCode_length_le [false]; have hn_t := navCode_length_le [true]
  have hn_ftt := navCode_length_le [false, true, true]
  have hn_fttt := navCode_length_le [false, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t hn_ftt hn_fttt
  rcases tc with _ | _ <;>
    (rcases r with _ | ⟨w?, _, _⟩
     · cliResp_dsimp; omega
     · have ha := noTblSer_time_le_48 (ℓ := ℓ) (w := w) (Pt := Pt) (.opt (B 32)) trivial
         [true, true, false] w? rfl (by dsimp only [B, noTblConstB, List.length_cons, List.length_nil]; omega)
       cliResp_dsimp; omega)

private theorem cliRespPairSer_tS_le_dl_ij_cr (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (i : ℕ) (sq : (SmSpec ℓ).Domain)
    (hnt : ∀ tc, sq ≠ .inl (.inl (.inl tc)))
    (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inr (i, sq)), r) + 5) ≤
      64 * ((cliRespPairSer S ℓ w Pt []).bits
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc (.inr (i, sq)), r)).length + 5000 := by
  have hn_f := navCode_length_le [false]; have hn_t := navCode_length_le [true]
  have hn_ftt := navCode_length_le [false, true, true]
  have hn_fttt := navCode_length_le [false, true, true, true]
  have hn_ftttt := navCode_length_le [false, true, true, true, true]
  have hn_ftttf := navCode_length_le [false, true, true, true, false]
  have hn_fttttf := navCode_length_le [false, true, true, true, true, false]
  have hn_fttttt := navCode_length_le [false, true, true, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t hn_ftt hn_fttt
  dsimp only [List.length_cons, List.length_nil] at hn_ftttt hn_ftttf hn_fttttf hn_fttttt
  rcases sq with ((tc | _) | _) | _
  · exact (hnt tc rfl).elim
  · rcases r with _ | ⟨_, rr?, _⟩
    · cliResp_dsimp; omega
    · have ha := noTblSer_time_le_48 (ℓ := ℓ) (w := w) (Pt := Pt)
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩
        [true, true, true, false] rr? rfl (by
          dsimp only [recvResultT, PlainT, B, noTblConstB, List.length_cons, List.length_nil]; omega)
      cliResp_dsimp; omega
  · rcases r with _ | ⟨_, rr?, _⟩
    · cliResp_dsimp; omega
    · have ha := noTblSer_time_le_48 (ℓ := ℓ) (w := w) (Pt := Pt)
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩
        [true, true, true, false] rr? rfl (by
          dsimp only [recvResultT, PlainT, B, noTblConstB, List.length_cons, List.length_nil]; omega)
      cliResp_dsimp; omega
  · rcases r with _ | ⟨_, _, st?⟩
    · cliResp_dsimp; omega
    · have ha := noTblSer_time_le_48 (ℓ := ℓ) (w := w) (Pt := Pt) (.opt BinStT) trivial
        [true, true, true, true] st? rfl (by
          dsimp only [BinStT, B, noTblConstB, List.length_cons, List.length_nil]; omega)
      cliResp_dsimp; omega

/-- Linear serializer runtime bound for `cliRespPairSer`. -/
theorem cliRespPairSer_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhCliG S ℓ).Domain) (r : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote) :
    2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      64 * (@encode ((BhCliG S ℓ).Range t) (OracleRangeCodec.codec t)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec t r)).length + 5000 := by
  rw [← cliRespPairSer_bits S ℓ w Pt [] t r]
  rcases t with kc | ⟨i, ((tc | dlq) | ijq) | crq⟩
  · exact cliRespPairSer_tS_le_left S ℓ w Pt kc r
  · exact cliRespPairSer_tS_le_tr_ch S ℓ w Pt i tc r
  all_goals exact cliRespPairSer_tS_le_dl_ij_cr S ℓ w Pt i _ (fun _ h => by cases h) r

/-- **Parametric `bhPairHandlePC`** (`dst := 3`, `offs := [0, 1]`). -/
@[expose] def bhPairHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (R_ty : Ty (atomicSig ℓ Pt))
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := pairQLoadCode dst 1 ++ natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14)
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room
  tPre := tD + 5; tSuf := 14 + (3 + 2 * tS); xMax := xMax

/-- Concrete Hop-1 CLI **handle** `PhaseCode` (`cliHandlePC`) using `cliRespPairSer`. -/
@[expose] def cliHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  bhPairHandlePC S ℓ w Pt hw4 (e2eBhAdapterCodecSat S ℓ Pt w).R (cliRespPairSer S ℓ w Pt [])
    FB room xMax lB tD tS dst

private theorem e2eBhAdapterCodecSat_qenc_eq (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (gq : (BhCliG S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ Pt w).qenc gq = (e2eTargetGameCodecSat S ℓ Pt w).qenc gq := by
  rcases gq with (_ | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> rfl

private theorem pairQLoad_pairRepr {S : Setup} {ℓ w FB HB dst Hm tS : ℕ} {Pt : Type} [BitCodec Pt]
    {R_ty : Ty (atomicSig ℓ Pt)} {c : RAMCfg numRegs} {q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote}
    {r : R_ty.denote}
    (hfp : c.data.regs regFp = FB) (hFm : Fits w Hm) (hWH : Fits w (Hm + tS))
    (hdst : 2 ≤ dst) (hFB : FB + dst ≤ Hm) (hhp0 : 0 < c.data.regs regHp)
    (hHBhp : HB ≤ c.data.regs regHp) (hhpHm : c.data.regs regHp ≤ Hm) (htS : 2 ≤ tS)
    (hPtr : c.data.mem (FB + dst) + 2 ≤ c.data.regs regHp)
    (hqR : Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
      (e2eTargetGameCodecSat S ℓ Pt w).Q q (c.data.mem (FB + 1)))
    (xrR : Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
      R_ty r (c.data.mem (c.data.mem (FB + dst)))) :
    let cL := execs (pairQLoadCode dst 1) c
    SafeAll w (pairQLoadCode dst 1) c ∧
    AgreeOn HB (c.data.regs regHp) c.data.mem cL.data.mem ∧
    cL.data.regs regHp = c.data.regs regHp ∧
    cL.data.regs regSt = c.data.mem (c.data.mem (FB + dst) + 1) ∧
    Repr w (aEnc ℓ Pt) HB (cL.data.regs regHp + 2) cL.data.mem
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) (q, r) (cL.data.regs regX) := by
  intro cL
  obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst 1 c
  rw [hfp] at g2 g5
  obtain ⟨u0, u1, u2⟩ := upd2_apply c.data.mem (c.data.mem (FB + 1))
    (c.data.mem (c.data.mem (FB + dst))) (c.data.regs regHp)
  have hagL : AgreeOn HB (c.data.regs regHp) c.data.mem cL.data.mem :=
    fun a _ ha => by rw [g5]; exact u2 a ha
  refine ⟨pairQLoadCode_safe w dst 1 c
      (by rw [hfp]; exact fits_mono hFm (by omega))
      (by rw [hfp]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [hfp]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
    hagL, g3, g2, ?_⟩
  rw [g1, g3]
  refine ⟨hhp0, hHBhp, le_rfl, ?_, ?_⟩
  · rw [show cL.data.mem (c.data.regs regHp) = c.data.mem (FB + 1) by rw [g5]; exact u0]
    exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR
  · rw [show cL.data.mem (c.data.regs regHp + 1) = c.data.mem (c.data.mem (FB + dst)) by
      rw [g5]; exact u1]
    exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR

/-- **Parametric `DesSerOKV` for `bhPairHandlePC` at explicit `(hp_cur, hp_next, Hm)`**. -/
theorem bhPairHandle_desSerOKV_at {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) {R_ty : Ty (atomicSig ℓ Pt)}
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB) (t : (BhG S ℓ).Domain)
    (RelO : List Bool → R_ty.denote → Prop) (Pser : R_ty.denote → Prop)
    (G : (Ty.prod R_ty σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r →
      2 + 3 + (5 + respSer.time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (hOut : ∀ v, G v → RelO (respSer.bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1)) v.1)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKV I w M (aEnc ℓ Pt)
      (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst)
      (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) (.prod R_ty σ)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : R_ty.denote × σ.denote) =>
        RelO p.1 v.1 ∧ NatInvAt w (aEnc ℓ Pt) HB hp_next Hm σ p.2 v.2) G := by
  have hw0 : 0 < w := by omega
  set pc := bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW; obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, -, hinv3⟩ := hinv
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by rw [hhp0]; omega,
      by rw [hhp0]; exact fits_mono hWH (by omega)⟩
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, bhPairHandlePC, List.append_assoc]; exact blockAt_whole _
  have hDes := bhQueryDes_desOK (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t)
    (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  refine natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 2 3 HB Hm tD tS
    (bhQueryDesCode S ℓ w Pt hw4 0) respSer (stStoreCode FB) (pairQLoadCode dst 1) HB
    (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, bhPairHandlePC, stStoreCode])
    (by simp [hpcDef, bhPairHandlePC, pairQLoadCode]) _ hDes
    (fun qr => qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧ Pser qr.2)
    (fun bs' qr => bs' = respSer.bits qr)
    (fun ⟨_, r⟩ ⟨hq, hr⟩ => by dsimp only at hq; subst hq; exact htS r hr)
    (fun _ _ => rfl) snap bs _ hload _ ⟨rfl, rfl⟩ hDpre _ (t := .prod R_ty σ) id _ G ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := desStore_facts w (aEnc ℓ Pt) FB HB tD
    (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
    (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8; rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 =>
    (f8 a (by omega) (by omega) (by omega)).trans (writeWords_input_ge _ bs w a (by have := hin.2; omega))
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) :=
    f6 ▸ Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [f1, f2]
    exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono hFm (by omega), ⟨Repr_valFitsW _ _ _ _ _ _ _ _ hs, Repr_valFitsW _ _ _ _ _ _ _ _ f7, trivial⟩⟩
  · intro v c' ⟨d1, d2, d3, d4, d5⟩ hG
    simp only [f1, f2, hpcDef, bhPairHandlePC] at d1 d2 d3 d4 d5
    obtain ⟨_, _, hPtr, xrR, xsR⟩ := d4
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [d5 (FB + 1) (by omega) (Or.inl (by omega))]
      exact Repr_transfer w (aEnc ℓ Pt) (fun a _ ha2 => d5 a ha2 (Or.inr (by omega))) d2 _ _ _ f7
    have htS_pos := htS v.1 (hPG v hG)
    obtain ⟨hSafe, hagL, g3, g2, hPairR⟩ := pairQLoad_pairRepr d1 hFm hWH hdst (by omega)
      (by omega) (by omega) (by omega) (by omega) hPtr hqR' xrR
    refine ⟨hSafe, (_, v.1), ⟨rfl, hPG v hG⟩,
      ⟨hPairR, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun c'' o1 o3 _ o5 o6 => ⟨o1 ▸ hOut v hG, ?_⟩⟩
    simp only [NatInvAt, haltSnap]; rw [o3, g3, o5, g2]
    exact ⟨by omega, by omega, hHm, Repr_stable w (aEnc ℓ Pt)
      (fun a _ ha => (o6 a (g3 ▸ ha)).trans (hagL a (by omega) ha)) σ v.2 _ xsR⟩

/-- **Strong 1-stage `DesSerOKG` for `cliHandlePC` at explicit `(hp_cur, hp_next, Hm)`**. -/
theorem cliHandle_dsStep_strong_at {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).R σ))
    {snap : RAMSnapshot numRegs} {s : σ.denote} {gq : (BhCliG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil))),
      2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((cliBhGame S ℓ).encQ gq))
    (htD : bhQueryTD w ((cliBhGame S ℓ).encQ gq).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((cliBhGame S ℓ).encQ gq) cm
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil) :
        Env [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eBhAdapterCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = @encode ((BhCliG S ℓ).Range gq) (OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ Pt w).rdec gq v.1) ∧
          (cliBhGame S ℓ).decR gq p.1 = (e2eBhAdapterCodecSat S ℓ Pt w).rdec gq v.1) ∧
        NatInvAt w (aEnc ℓ Pt) HB hp_next Hm σ p.2 v.2) := by
  have hqe := e2eBhAdapterCodecSat_qenc_eq S ℓ Pt w gq
  rw [hqe] at hResp ⊢
  exact desSerOKG_of_V (bhPairHandle_desSerOKV_at (I := I) hw4 M (cliRespPairSer S ℓ w Pt [])
    FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS body hlB gq
    (fun bs r => bs = @encode ((BhCliG S ℓ).Range gq) (OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r) ∧
      (cliBhGame S ℓ).decR gq bs = (e2eBhAdapterCodecSat S ℓ Pt w).rdec gq r)
    (fun r => 2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I A (wireEval cm (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))))
    hResp hW hL hΔ hHm (fun _ hr => hr)
    (fun v _ => ⟨hqe ▸ cliRespPairSer_bits S ℓ w Pt [] gq v.1,
      hqe ▸ cliBhGame_decR_cliRespPairSer S ℓ w Pt [] gq v.1⟩)
    snap s hinv hin htD)

/-- **Parametric `bhPairHandlePC_touched_where_at`** at arbitrary `fuel : ℕ`. -/
theorem bhPairHandlePC_touched_where_at {S : Setup} {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I) {R_ty : Ty (atomicSig ℓ Pt)}
    (respSer : NSerS w (aEnc ℓ Pt) regLen 3 (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty) [])
    (hSerT : NSerST respSer)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] (.prod R_ty σ))
    {s : σ.denote} (t : (BhG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + respSer.time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    {time : Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ}
    (htime : time (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body)
      (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst).pre.length lB cm
      [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst) body)
          fuel snap ((bhGame S ℓ).encQ t)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  have hw0 : 0 < w := by omega
  set pc := bhPairHandlePC S ℓ w Pt hw4 R_ty respSer FB room xMax lB tD tS dst with hpcDef
  set Pprog := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  set qt := (e2eTargetGameCodecSat S ℓ Pt w).qenc t with hqtDef
  have hWH := hW.2; have hdst := hL.1; have hHB0 := hL.2.1; have hFB := hL.2.2
  have hinv1 := hinv.1; have hinv2 := hinv.2.1
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hDS := bhPairHandle_desSerOKV_at (I := I) hw4 M respSer FB HB dst room hp_cur hp_next Hm
    xMax lB tB tD tS body hlB t (fun _ _ => True)
    (fun r => 2 + 3 + (5 + respSer.time (qt, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons qt .nil))))
    hResp hW hL hΔ hHm (fun _ hr => hr) (fun _ _ => trivial) snap s hinv hin htD
  have h0 : BlockAt Pprog 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, bhPairHandlePC, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := bhQueryDesLen) (by simp [bhQueryDesCode_length])
  have h2 := blockAt_cons_right h1 (o' := bhQueryDesLen + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := bhQueryDesLen + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := bhQueryDesLen + 5 + lB + 14) (by simp [pairQLoadCode])
  have hDesT := bhQueryDes_desOKT (spec := wireSpec I) hw4 M Pprog 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = qt) (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hpl : pc.pre.length = bhQueryDesLen + 5 := by
    simp [hpcDef, bhPairHandlePC, bhQueryDesCode_length, stStoreCode]
  have hsl : pc.suf.length = 14 + (natSerSufS 2 respSer (bhQueryDesLen + 5 + lB + 14)).length := by
    simp [hpcDef, bhPairHandlePC, pairQLoadCode]; omega
  let PserP : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q R_ty).denote → Prop := fun qr =>
    qr.1 = qt ∧ 2 + 3 + (5 + respSer.time qr + 5) ≤ tS
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltST_spec (spec := wireSpec I) (HB := 0) hw0 respSer
    hSerT hB PserP (fun _ h => h.2) h4.left
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by rw [← hbsDef]; have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w (aEnc ℓ Pt) HB (c₁.data.regs regHp) c₁.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₁.data.mem (FB + 1)))
    (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
      rw [hload0, Option.some.injEq] at hload; subst hload
      exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT h1.left
        (fits_mono hFm (by omega)) (by omega) ⟨rfl, rfl⟩
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1,
          fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; omega)⟩
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    (by
      rw [hpl]
      refine glue_suf_spec_touched hsl (pairQLoadCode dst 1) rfl (pairQLoadCode_isSimpleAll dst 1)
        h3.left
        (PreL := fun c => 0 < c.data.regs regHp ∧ c.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
            (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c.data.mem (FB + 1)) ∧
          ∃ v : (Ty.prod R_ty σ).denote, PserP (qt, v.1) ∧
            Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem
              (.prod R_ty σ) v (c.data.mem (FB + dst)) ∧ c.data.regs regHp ≤ Hm)
        (fun c ⟨hhp0, hfpC, hqR, v, hvP, ⟨_, _, hPtr, xrR, _⟩, hhpHm⟩ => ?_) hH_sp hH_tch
      have htS_ge := hvP.2
      obtain ⟨hSafe, _, g3, _, hPairR⟩ := pairQLoad_pairRepr (HB := 0) hfpC hFm hWH hdst
        (by omega) hhp0 (Nat.zero_le _) hhpHm (by omega) hPtr hqR xrR
      exact ⟨hSafe, pairQLoadCode_instrsTouchedBelow dst 1 B c
          (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by omega),
        ⟨(qt, v.1), hvP, ⟨hPairR, Nat.zero_le _, g3 ▸ hhpHm, hWH⟩⟩⟩)
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hpcDst : pc.dst = dst := by rw [hpcDef]; rfl
      have hpcRoom : pc.room = room := by rw [hpcDef]; rfl
      have hq2 : Repr w (aEnc ℓ Pt) HB (c₂.data.regs regHp) c₂.data.mem
          (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₂.data.mem (FB + 1)) := by
        rw [d5 (FB + 1) (by omega) (Or.inl (by rw [hfp, hpcDst]; omega))]
        exact Repr_transfer w (aEnc ℓ Pt)
          (fun a _ ha2 => d5 a ha2 (Or.inr (by rw [hfp, hpcDst, hpcRoom]; omega))) d2 _ _ _ hq1
      rw [hfp, hpcDst] at d4; rw [← hqtDef] at d3
      exact ⟨by omega, d1.trans hfp, Repr_lower_all (Nat.zero_le HB) _ _ _ hq2,
        v, ⟨rfl, hResp v hv⟩, Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega⟩)
    fuel

/-- **Concrete `cliHandlePC_touched_where_at`** at arbitrary `fuel : ℕ`. -/
theorem cliHandlePC_touched_where_at {S : Setup} {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : ℕ) (hB : Hm + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q]
      (.prod (e2eBhAdapterCodecSat S ℓ Pt w).R σ))
    {s : σ.denote} (gq : (BhCliG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil))),
      2 + 3 + (5 + (cliRespPairSer S ℓ w Pt []).time
        ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq, v.1) + 5) ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((cliBhGame S ℓ).encQ gq))
    (htD : bhQueryTD w ((cliBhGame S ℓ).encQ gq).length ≤ tD)
    {time : Env [σ, (e2eBhAdapterCodecSat S ℓ Pt w).Q] → ℕ}
    (htime : time (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ Pt w).qenc gq) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
      (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
          fuel snap ((cliBhGame S ℓ).encQ gq)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  have hqe := e2eBhAdapterCodecSat_qenc_eq S ℓ Pt w gq
  rw [hqe] at hResp htime hfits
  exact bhPairHandlePC_touched_where_at P hw4 M Ans (cliRespPairSer S ℓ w Pt [])
    (cliRespPairSer_t S ℓ w Pt []) FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS hB body hlB
    cm gq hResp hW hL hΔ hHm snap hsnap_tch hinv hin htD htime hfits hok fuel

/-- Pull back a wire-level `supportWhere` `< B` touched bound along any `WireIso S₀ W`. -/
theorem touched_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {r w B : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {fuel : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B :=
  Computational.Proofs.WordRAM.Compile.Auto.PostTouched.touched_wireIso e ansW hTch hmem

end PhaseAndResidualClosers

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
