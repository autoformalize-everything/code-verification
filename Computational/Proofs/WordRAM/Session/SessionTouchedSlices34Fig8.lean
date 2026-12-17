/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.MacroWord.Words
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase

/-!
# SessionTouchedSlices34Fig8 — Slice s3 Fig8 phase codecs and 3-phase closers

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8

open SessionTouchedSlices34Clamp (sLayPt_desFOKNT_fpSt65)
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMWordWindow ShortAnsAt packBits ramRunPhase unpackWords wordBits wordsFor writeWords)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (BV256 Comp CostedReduction Env Expr GameCodec Iface Ops PlainT Sig Ty
  atomicFig8Ops atomicSessionOps atomicSig fig8CtT fig8SmCodec fsSendStT lpubT smRrT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Compile.Codec (desPrologue)
open Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Compile.CompMFTable (compMFOpB)
open Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole)
open Compile.CompileRed (compilePhase phaseProg)
open Compile.CompileSim (DesSerOKG compileRedB)
open Compile.ExprCompile (ExtCode)
open Compile.ExtAssembleC (QueryCode)
open Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regFp
  regHp tblWord trieFind triePathBelow wireEval wireSpec)
open Compile.MacroExtDet (det_straight)
open Compile.MacroWord.DesComb (Repr_lower_all)
open Compile.MacroWord.LoopV (loopT)
open Compile.MacroWord.Nav (fits_mono navCode navCode_data
  navCode_safe navFrom navFrom_append navIn_append rC rD rI rN rONE rR rSB rT rWR rX rZ set_regs)
open Compile.MacroWord.Ser (iteC iteC_parts)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.MacroWord.Words (writeWords_in writeWords_out)
open Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  blockSpec_choose loadCfg pairLoadCode pairLoadCode_exec pairLoadCode_safe ramLoad_eq regC regLen
  regOut regSt regT regX serPreCode serPreCode_exec serPreCode_safe stStoreCode writeWords_input_lt)
open Compile.PhaseSim (haltOut)
open Compile.Prims (AgreeOn Repr_stable Repr_transfer Safe SafeAll
  exec execs straight_spec)
open Compile.QueryG (regQ unpackWords_writeWords_packBits
  writeWords_below)
open Compile.ReSamp (reSampI reSampR)
open Compile.Spec (compFitsW)
open Compile.SpecG (WordsAt)
open Compile.Templates.Common (block_mono)
open Compile.Templates.Tables (trieFind_step triePathBelow_le
  triePathBelow_step)
open DslWordCodecProofs (packBits_length)
open Form1.RestrictSupport (supportWhere)
open Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Native.BitsRdBase (wordsFor_mono)
open Native.BitsWr (fits_one lenR_ne loopC_parts packBits_length_mono
  wrConstOK)
open Native.BitsWrAux (writeWords_self)
open Native.Code (loopC loopC_length wrConst wrConst_length)
open Native.DesCost (layK ndesTD wordsFor_le_self)
open Native.Layout (layEnc)
open Native.LeafSpec (Frame.size WrPost WrPre)
open Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Native.PqLay (aEnc)
open Native.SerI (NSerI NSerPre nserPre_after_nav nserPre_after_post
  nwSerPre nwSerPre_facts nwSerPre_length nwSerPre_safe wrPre_after_post wrPre_goto wrPre_mono)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (adm)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc sLayPt_layOK sLayPt_layW)
open Native.SessQuerySer (flatTimeConst regQ_ge13)
open RamLib.Instr (condHolds)
open RamLib.Spec (BlockAt BlockSpec)
open Compile.Touched.Basic (BlockExitsTouched BlockTouched
  InstrTouchedBelow InstrsTouchedBelow blockExitsTouched_of_blockSpec blockExitsTouched_seq_of_left
  repr_prod_bounds simple_blockExitsTouched simple_blockTouched touchedBelow_of_blockSpec)
open Compile.Touched.MacroWord (DesOKT DetBT detBT_ite_false
  detBT_ite_true detBT_loop detBT_loopK detBT_param detBT_point detBT_seq detBT_straight detBT_vac)
open Compile.Touched.Native (DesFOKNT NSerIT ndes_desFOKNT'
  wrConst_blockTouched)
open Compile.Touched.NativePhase (SerNatOKPT desSerOKG_touched_where
  desStore_prefix_spec_touched glue_suf_spec_touched serNatOKPT_of_flatSer)
open Compile.Touched.Phase (pairLoadCode_instrsTouchedBelow
  pairLoadCode_isSimpleAll ramLoad_touched_lt)
open Compile.Touched.Queries (sessFlatSer_t)
open Compile.Touched.RunOrHalt (CompOKGHT ExtOKCHaltOn GenOKCHT)
open DynIdBase (dynInTy)
open DynIdsTransducers (dynFig8SmCodecCode)
open Fig8Compile (SessRedParams compileFig8Adv
  compileRedB_reSampR fig8ToSessOps liftSessBaseRed reSampEC sessBaseIface sessBaseWireBij
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Fig8ExtCode (fig8UnliftedOpB mkSessRedParams
  reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps sessBaseExtCodeC sessFlatTag
  sessPureExtCode sessPureOpB sessWireAnsA sessWire_pair_split)
open Fig8PhaseCodecs (Fig8RMatch NSerPre4 TSer4 TSerI
  TWrPost TWrPost4 assoc5Val assoc5Val_fig8SmQLOfQ assocSumCode_length assocSumVal encodeListBits
  fig8SerShiftPre fig8SerShiftPre_length fig8SmCodecCode fig8SmQDesCode fig8SmQDesLen fig8SmQL
  fig8SmQLOfQ fig8SmQL_adm fig8SmQL_layEnc fig8SmRSerCode fig8SmRSerLen fig8SmRTSer
  fig8SmRTSer_time_le fig8SmR_decR_eq_rdec fig8SmSer fig8SmSerLen fig8StRestT fig8StSer
  fig8StTailSer fig8TailSetup fig8TailSetup_length fig8TblLoadIdx fig8TblStepPost flatNSer
  flatSer_noWrite_rI fsRecvStTSer natLeavesFit_fig8SmQLOfQ nativeWire_decodeOut_eq nwTSer4Code
  ofNSerI ofTSerI optRecvSer phaseDesAssoc5Code phaseDesAssoc5Len phaseDesCode phaseDesLen sumL5
  sumR5 tblLookupCode tblLookupCode_length tblLookupCode_ok tblLookupFin tblLookupPre tblPrefixStep
  tblPrefixStep_length tblTrieStep tser4Opt tser4Prod tser4TblPrefixRest tser4UntaggedSum tserList
  tserOpt tserProd valFitsW_of_natLeavesFit_and_len)
open Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Fig8TightCodecs (fig8SmQL_layConst65_le fig8SmRTSerBound
  fig8SmRTSer_time_le_arm0 fig8SmRTSer_time_le_arm1 ndesTD65 tyNoList)
open LinkSlices (sessQueryMaxF8)
open NatFieldsFit (natFieldsFit)
open PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length)
open SessionTouchedClose (InvSessT
  compileComp_sessPureExtCode_ok35HT compilePhase_compOKGHT_of_genOKCHT_sess
  nativeRC_finish_touched_lt nativeRC_init_touched_lt touched_wireIso_sess)
open SessionTouchedSlices (RAMPhaseRawHaltsAt desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT nativeRC_phases_haltStep_of_raw_halts)
open SpkExtCode (SerNatOKP SerNatPost SerNatPre
  blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des
  blockAt_stepN_ser handlePCN keep_regSt nativeRC regLen_eq_regQ sessLiftOpPred)
open WireTransport (WireIso)

/-! ## §2b. Slice `s3` (`Fig8`) Phase Codecs (`DesOKT` + `SerNatOKPOutT`) & 3-Phase Closers -/

section SliceS3Fig8PhaseCodecs

/-! ### 2b.1 `DesFOKNT` Monotonicity & Tight `regSt` Deserializer -/

private theorem desFOKNT_mono_keep {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len hb : ℕ} {inp off inLen dstR : Fin numRegs}
    {Keep Keep' : Fin numRegs → Prop} {t : Ty S} {tD : ℕ → ℕ}
    {In In' : List Bool → t.denote → Prop}
    (h : DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In)
    (hK : ∀ i, Keep' i → Keep i) (hIn : ∀ bs v, In' bs v → In bs v) :
    DesFOKNT (spec := spec) w M enc p o len hb inp off inLen dstR Keep' t tD In' := by
  refine ⟨fun pre bs v hv => ?_, fun pre bs v hv => h.2 pre bs v (hIn bs v hv)⟩
  obtain ⟨g, hg⟩ := h.1 pre bs v (hIn bs v hv)
  exact ⟨g, block_mono hg (fun _ _ hp => hp)
    (fun _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, fun i hi => h6 i (hK i hi)⟩) le_rfl⟩

theorem sLayPt_desFOKNT_st65 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hnl : tyNoList t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regSt) t (ndesTD65 (sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) :=
  desFOKNT_mono_keep (sLayPt_desFOKNT_fpSt65 hw hPt t ha hnl M p o hb hc)
    (fun _ hi => Or.inr hi) (fun _ _ h => h)

/-! ### 2b.2 `Fig8TSerIT` (`optRecvSer_t`) and `TSer4T` (`fig8SmRTSer_t`) -/

private def Fig8TSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPre w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

private theorem Fig8TSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : TSerI w enc lenR t π} (hT : Fig8TSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPre w enc lenR hb H R t v π acc (A.bits v).length) g
      (TWrPost w lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) :=
  let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

private def toFsTSerI {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSerI w enc lenR t π) :
    FsPhaseCodec.TSerI w enc lenR t π where
  code := A.code; len := A.len; code_length := A.code_length; qfree := A.qfree
  bits := A.bits; time := A.time; bits_le_time := A.bits_le_time; ok := A.ok

private theorem encodeListBits_fig8_eq_fs {α : Type} (f : α → List Bool) :
    ∀ l : List α, encodeListBits f l = FsPhaseCodec.encodeListBits f l
  | [] => rfl
  | a :: l => by
    simp [encodeListBits, FsPhaseCodec.encodeListBits, encodeListBits_fig8_eq_fs f l]

private theorem noWriteReg_fig8_eq_fs {r : Nat} (reg : Fin r) (ins : RAMInstr r) :
    Fig8PhaseCodecs.noWriteReg reg ins = FsPhaseCodec.noWriteReg reg ins := by
  cases ins <;> rfl

private theorem fig8TserProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : Fig8TSerIT B) : Fig8TSerIT (tserProd h13 A B) :=
  SessionTouchedSliceFsPhase.tserProd_t h13 hA (B := toFsTSerI B) hB

private theorem fig8TserOpt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : Fig8TSerIT A) : Fig8TSerIT (tserOpt h13 A) :=
  SessionTouchedSliceFsPhase.tserOpt_t h13 (A := toFsTSerI A) hA

private theorem tserList_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (A : NSerI w enc regQ t [false]) (hA : NSerIT A)
    (hA_noRI : ∀ o, (A.code o).all (Fig8PhaseCodecs.noWriteReg rI) = true)
    (π : List Bool) : Fig8TSerIT (tserList A hA_noRI π) := by
  have hFsNo : ∀ o, (A.code o).all (FsPhaseCodec.noWriteReg rI) = true := fun o => by
    rw [← funext (noWriteReg_fig8_eq_fs rI)]; exact hA_noRI o
  intro ι spec _ _ M p o hb H R l acc hc
  simpa only [tserList, FsPhaseCodec.tserList, encodeListBits_fig8_eq_fs A.bits l] using
    SessionTouchedSliceFsPhase.tserList_t hA hFsNo π (spec := spec) M p o hb H R l acc hc

private theorem optRecvSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    Fig8TSerIT (optRecvSer (ℓ := ℓ) (Pt := Pt) w) :=
  fig8TserOpt_t regQ_ge13 (fig8TserProd_t regQ_ge13 (sessFlatSer_t regQ_ge13 BV256 rfl _)
    (fig8TserProd_t regQ_ge13 (sessFlatSer_t regQ_ge13 .nat rfl _)
      (tserList_t (flatNSer w (.prod .nat BV256) rfl [false])
        (sessFlatSer_t regQ_ge13 (.prod .nat BV256) rfl [false])
        (flatSer_noWrite_rI (.prod .nat BV256) rfl [false]) _)))

/-! ### 2b.3 `TSer4T`, `tblLookupCode_blockTouched`, `tser4TblPrefixRest_t`, & `fig8SmRTSer_t` -/

private def TSer4T {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : TSer4 w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPre4 w enc lenR hb H R t v π acc (A.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length))

private theorem TSer4T.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : TSer4 w enc lenR t π} (hT : TSer4T A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPre4 w enc lenR hb H R t v π acc (A.bits v).length) g
      (TWrPost4 w H lenR acc (A.bits v)) (A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v).length)) :=
  let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

private theorem blockTouched_after_navSer4 {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre4 w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre4 w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre4 w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => navCode_safe w H hc.base.fitsH π _ hc.base.wrPre.one (hc.base.root ▸ hc.base.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre4 w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (Compile.Touched.MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => Compile.Touched.MacroWord.navCode_instrsTouchedBelow
      π hc.base.wrPre.one (hc.base.root ▸ hc.base.navIn)
      (le_trans hc.base.hpLeC (Nat.le_add_right _ _)))
  refine (blockExitsTouched_seq_of_left hSA hTA hrest (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ hc _ ⟨rfl, -⟩
  have hd := navCode_data π c hc.base.wrPre.one
  obtain ⟨hb', hX⟩ := nserPre_after_nav h13 hc.base
  exact ⟨⟨⟨hb', by simpa [hd, rX, regHp] using hc.hpEq, by simpa [hd, rX, rC] using hc.hp4LeC⟩, hX⟩,
    by simp [hd, rX, rC]⟩

private theorem ofNSerI_t4 {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    TSer4T (ofTSerI (ofNSerI A)) :=
  fun M p o hb H R v acc hc => (hA M p o hb H R v acc hc).mono (fun _ _ h => h.base) (fun _ _ _ => le_rfl)

private theorem keep8 {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ →
      r1 i = r2 i) (i : Fin numRegs)
    (h1 : i ≠ rX := by decide) (h2 : i ≠ rT := by decide) (h3 : i ≠ rI := by decide)
    (h4 : i ≠ rD := by decide) (h5 : i ≠ rN := by decide) (h6 : i ≠ rSB := by decide)
    (h7 : i ≠ rR := by decide) (h8 : i ≠ regQ := by decide) : r1 i = r2 i :=
  h i h1 h2 h3 h4 h5 h6 h7 h8

private theorem keep5_tbl {r1 r2 : Fin numRegs → ℕ}
    (h : ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → i ≠ rR → r1 i = r2 i) (i : Fin numRegs)
    (h1 : i ≠ rD := by decide) (h2 : i ≠ rT := by decide) (h3 : i ≠ rN := by decide)
    (h4 : i ≠ rI := by decide) (h5 : i ≠ rR := by decide) : r1 i = r2 i :=
  h i h1 h2 h3 h4 h5

private theorem wrPost_keep_hp_rC {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {acc bs : List Bool} {c c' : RAMCfg numRegs} (hq : WrPost w lenR acc bs c c') :
    c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs rC = c.data.regs rC :=
  ⟨hq.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm,
   hq.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm⟩

private theorem tser4Prod_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : TSer4 w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : TSer4T B) : TSer4T (tser4Prod h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre4 w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, _, hr1, _⟩ := hc'.base.repr
      exact ⟨wrPre_mono hc'.base.wrPre (by simp), hc'.base.root, hc'.base.hpLeC,
        navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
    (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, _, _, hr2⟩ := hc'.base.repr; obtain ⟨hrHp, hrC⟩ := wrPost_keep_hp_rC h13 hq1
      exact ⟨nserPre_after_post h13 (List.length_append ▸ hc'.base.wrPre) hc'.base.root hc'.base.hpLeC
        (navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1, hrHp.trans hc'.hpEq, hrC ▸ hc'.hp4LeC⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [(wrPost_keep_hp_rC h13 hq1).2]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

private theorem tser4Opt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSer4 w enc lenR t (π ++ [false])} (hA : TSer4T A) : TSer4T (tser4Opt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by simp [wrConst_length, A.code_length]
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
      have h0' := DetBT.len_eq (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT)) (wrConst_length _ _ _)
      have hI := detBT_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) none π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by have : navFrom c.data.mem R π = 0 := hc'.base.repr; simp [condHolds, hX, this, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.base.wrPre) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav
        (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _ h13 hE1
      have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1)) (wrConst_length _ _ _)).mono
        (Pre' := NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.base.wrPre (by omega)) (fun _ _ _ hq => hq)
        (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBT_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, _, hr⟩ := hc'.base.repr; obtain ⟨hrHp, hrC⟩ := wrPost_keep_hp_rC h13 hq1
          exact ⟨nserPre_after_post h13 (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.base.wrPre)
            hc'.base.root hc'.base.hpLeC (navIn_append _ _ _ _ false hc'.base.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1, hrHp.trans hc'.hpEq, hrC ▸ hc'.hp4LeC⟩)
        (fun _ _ _ => le_rfl)
        (fun _ _ _ hq1 => by rw [(wrPost_keep_hp_rC h13 hq1).2]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have hI := detBT_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj (DetBT.len_eq h12 hELen.symm)
        (fun c _ ⟨hc', hX⟩ => by have : 0 < navFrom c.data.mem R π := hc'.base.repr.1
                                 simp only [condHolds, decide_eq_false_iff_not, hX, hc'.base.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => ⟨hc'.base.goto_pc _, hc'.hpEq, hc'.hp4LeC⟩) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4Opt, Nat.add_comm 1] using
          (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12) (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

private theorem tser4UntaggedSum_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSer4 w enc lenR t (π ++ [true])} {B : TSer4 w enc lenR u (π ++ [true])}
    (hA : TSer4T A) (hB : TSer4T B) : TSer4T (tser4UntaggedSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  rw [B.code_length, A.code_length] at hj; rw [B.code_length] at hbr hT
  set mBits : Nat := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.base.repr.2.2.1
      have := hc'.hp4LeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c, NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPre4 w enc lenR hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := fun c hc' hX => by
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨⟨hc'.base.wrPre.wpos, by simp [exec, hc'.base.wrPre.one], by simp [exec, hc'.base.wrPre.zero],
      by simp [exec, hc'.base.wrPre.wr], by simpa [exec] using hc'.base.wrPre.words,
      by simp [exec, hneL, hc'.base.wrPre.len], by simpa [exec] using hc'.base.wrPre.fit⟩,
      by simp [exec, hc'.base.root], by simpa [exec] using hc'.base.hpLeC,
      by simpa [exec] using hc'.base.navIn, by simpa [exec] using hc'.base.repr⟩,
      by simpa [exec, rT, regHp] using hc'.hpEq, by simpa [exec, rT, rC] using hc'.hp4LeC⟩, by simp [exec, hX]⟩
  cases v with
  | inl a =>
      obtain ⟨_, hA0⟩ := hA.detBT (spec := spec) M p _ hb H R a acc hT
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length)) hbr hj hA0
        (fun c _ ⟨hc', hT0⟩ => by have : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.base.repr.2.2.2.1; simp [condHolds, hT0, this, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.base.repr
          exact ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
            navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩,
            hc'.hpEq, hc'.hp4LeC⟩) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4UntaggedSum, mBits] using (DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])) (len' := 1 + (B.len + 2 + A.len)) rfl).toBlockExitsTouched)
  | inr b =>
      obtain ⟨_, hB0⟩ := hB.detBT (spec := spec) M p _ hb H R b acc hE
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPre4 w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length)) hbr hj hB0
        (fun c _ ⟨hc', hT0⟩ => by have : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.base.repr.2.2.2.1; simp [condHolds, hT0, this, hc'.base.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => by
          obtain ⟨_, _, _, _, hr⟩ := hc'.base.repr
          exact ⟨⟨wrPre_goto _ hc'.base.wrPre, hc'.base.root, hc'.base.hpLeC,
            navIn_append _ _ _ _ true hc'.base.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩,
            hc'.hpEq, hc'.hp4LeC⟩) (fun _ _ _ => le_rfl)
      exact blockTouched_after_navSer4 h13 hnav (by
        simpa [tser4UntaggedSum, mBits] using (DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])) (len' := 1 + (B.len + 2 + A.len)) rfl).toBlockExitsTouched)

private theorem tblTrieStep_safe_34 (w : Nat) (c : RAMCfg numRegs) (k p idx : Nat)
    (hN : c.data.regs rN = k + 1) (h1 : c.data.regs rONE = 1) (hT : c.data.regs rT = p)
    (hSB : c.data.regs rSB = idx) (hk : k < 2 ^ w) (hp1 : p + 1 < 2 ^ w) (hi : idx < 2 ^ w)
    (hw2 : 2 ≤ 2 ^ w) (hnf : c.data.mem (p + ((idx >>> k) &&& 1)) * (p / p) < 2 ^ w) :
    SafeAll w tblTrieStep c := by
  simp only [rN, rONE, rT, rSB] at hN h1 hT hSB; rw [Nat.and_one_is_mod] at hnf
  have h2 := Nat.mod_lt (idx >>> k) (by decide : 2 > 0); have hpp := Nat.div_le_self p p
  simp [tblTrieStep, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
    rN, rD, rSB, rONE, rT, rI, Fits, hN, h1, hT, hSB]
  exact ⟨hk, lt_of_le_of_lt (Nat.shiftRight_le _ _) hi, by omega, by omega, by omega, hnf⟩

private theorem tblTrieStep_touched_34 (c : RAMCfg numRegs) (k p idx H : Nat)
    (hN : c.data.regs rN = k + 1) (h1 : c.data.regs rONE = 1) (hT : c.data.regs rT = p)
    (hSB : c.data.regs rSB = idx) (hpH : p + 1 < H) : InstrsTouchedBelow H tblTrieStep c := by
  simp only [rN, rONE, rT, rSB] at hN h1 hT hSB
  have h2 := Nat.mod_lt (idx >>> k) (by decide : 2 > 0)
  simpa [tblTrieStep, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    RAMBinOp.eval, rN, rD, rSB, rONE, rT, rI, hN, h1, hT, hSB, Nat.and_one_is_mod] using
    (show p + (idx >>> k) % 2 < H by omega)

private theorem tblLookupCode_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {o hb H : Nat}
    (hc : BlockAt p o (tblLookupCode o)) :
    BlockTouched (spec := spec) w M p o 17
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB))
      (fun _ => H) := by
  obtain ⟨hpre, hrest⟩ := blockAt_app hc (rfl : tblLookupPre.length = 3)
  obtain ⟨hloop, hfin⟩ := blockAt_app hrest
    (rfl : (loopC (.eq rN rZ) (o + 3) (fun _ => tblTrieStep)).length = 9)
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hloop
  have hbLen : tblTrieStep.length = 7 := rfl; rw [hbLen] at hbr hj
  have hw2 : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hP : ∃ g, DetBT (spec := spec) w M p o 17
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
        H + 1 < 2 ^ w ∧ c.data.regs rX + 2 ≤ H ∧ c.data.regs rSB < 2 ^ w ∧
        triePathBelow c.data.mem hb H w (c.data.mem (c.data.regs rX + 1)) (c.data.regs rSB))
      g (fun _ _ => True) (9 * w + 9) (fun _ => H) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨h1_0, hZ_0, hWR_0, hH1_0, hxH_0, hidx_0, htp_0⟩ => ?_)
    let m0 := c0.data.mem; let r0 := c0.data.regs; let x0 := r0 rX; let idx := r0 rSB
    have h1pre := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      tblLookupPre o (Pre := fun c => c = c0) (B := fun _ => H) hpre
      (fun c ec => by
        subst c; have hf : Fits w (c0.data.regs rX + 1) := by unfold Fits; omega
        simp [tblLookupPre, SafeAll, Safe, RAMBinOp.eval, h1_0, hf])
      (fun c ec => by
        subst c
        simpa [tblLookupPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1_0] using (show c0.data.regs rX + 1 < H by omega)))
      (rfl : _ = 3)).mono (Q' := fun c c' => c' = execs tblLookupPre c) (t' := 3)
      (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
    let Inv : Nat → RAMCfg numRegs → Prop := fun k d =>
      k ≤ w ∧ d.data.mem = m0 ∧ d.data.regs rN = k ∧
      trieFind m0 k (d.data.regs rT) idx = trieFind m0 w (m0 (x0 + 1)) idx ∧
      triePathBelow m0 hb H k (d.data.regs rT) idx ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
      (∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → d.data.regs i = r0 i)
    have hBody : ∀ k, DetBT (spec := spec) w M p (o + 3 + 1) 7
        (Inv (k + 1)) (execs tblTrieStep) (fun _ d' => Inv k d') 7 (fun _ => H) := fun k =>
      (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) tblTrieStep (o + 3 + 1)
        (Pre := Inv (k + 1)) (B := fun _ => H) hbody
        (fun d ⟨hkw, hm, hNk, _, htp, h1', _, hfr⟩ => by
          have hk2 : k < 2 ^ w := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := w)).le
          have hle0 := triePathBelow_le htp; have hle1 := triePathBelow_le (triePathBelow_step m0 hb H k (d.data.regs rT) idx htp)
          have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
          rw [← hm] at hle1
          exact tblTrieStep_safe_34 w d k (d.data.regs rT) idx hNk h1' rfl hSB hk2 (by omega) hidx_0 hw2 (by omega))
        (fun d ⟨_, _, hNk, _, htp, h1', _, hfr⟩ => by
          have hpH : d.data.regs rT + 1 < H := by
            rcases Nat.eq_zero_or_pos (d.data.regs rT) with hp0 | hp0
            · omega
            · simp only [triePathBelow] at htp; have := (htp (Nat.pos_iff_ne_zero.mp hp0)).2.1; omega
          exact tblTrieStep_touched_34 d k (d.data.regs rT) idx H hNk h1' rfl
            (hfr rSB (by decide) (by decide) (by decide) (by decide)) hpH)) hbLen).mono
        (fun _ h => h)
        (fun d _ ⟨hkw, hm, hNk, htf, htp, h1', hZ', hfr⟩ _ => by
          have hSB : d.data.regs rSB = idx := hfr rSB (by decide) (by decide) (by decide) (by decide)
          have htp' := triePathBelow_step m0 hb H k (d.data.regs rT) idx htp
          have htf' : trieFind m0 k (m0 (d.data.regs rT + ((idx >>> k) &&& 1)) * (d.data.regs rT / d.data.regs rT)) idx =
              trieFind m0 w (m0 (x0 + 1)) idx := by rw [← trieFind_step m0 k (d.data.regs rT) idx]; exact htf
          have heT : (execs tblTrieStep d).data.regs rT =
              m0 (d.data.regs rT + ((idx >>> k) &&& 1)) * (d.data.regs rT / d.data.regs rT) := by
            simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rSB, rONE, hm, hNk, h1', hSB]
          exact ⟨by omega, by simpa [tblTrieStep, exec] using hm,
            by simp [tblTrieStep, exec, RAMData.set, RAMBinOp.eval, rN, rD, rI, rT, rONE, hNk, h1'],
            heT ▸ htf', heT ▸ htp', by simpa [tblTrieStep, exec, rN, rD, rI, rT, rONE] using h1',
            by simpa [tblTrieStep, exec, rN, rD, rI, rT, rZ] using hZ',
            fun i i1 i2 i3 i4 => (by simp [tblTrieStep, exec, i1, i2, i3, i4] :
              (execs tblTrieStep d).data.regs i = d.data.regs i).trans (hfr i i1 i2 i3 i4)⟩)
        (fun _ _ _ => le_rfl) (by decide)
    obtain ⟨_, hLoop⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (lb := 7)
      (.eq rN rZ) Inv H (gB := execs tblTrieStep) hbr hj (fun _ _ _ h => h)
      (fun _ _ ⟨_, _, hN0, _, _, _, hZ0, _⟩ => by simp [condHolds, hN0, hZ0])
      (fun _ _ _ ⟨_, _, hNS, _, _, _, hZ0, _⟩ => by simp [condHolds, hNS, hZ0]) hBody w
    have hF := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      tblLookupFin (o + 3 + 9) (Pre := Inv 0) (B := fun _ => H) hfin
      (fun e ⟨_, _, _, _, htp, h1', _, hfr⟩ => by
        have hle := triePathBelow_le htp
        have hX : e.data.regs rX = c0.data.regs rX := hfr rX (by decide) (by decide) (by decide) (by decide)
        simp only [rONE, rX] at h1' hX
        rcases Nat.eq_zero_or_pos (e.data.regs rT) with hp0 | hp0
        · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
            rI, rT, rONE, rX, rR, Fits, h1', hX, hp0]
          exact ⟨by rintro rfl; simp at hH1_0, by exact lt_of_le_of_lt (by omega : c0.data.regs rX ≤ H) (by omega)⟩
        · simp [tblLookupFin, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
            rI, rT, rONE, rX, rR, Fits, h1', hX, Nat.div_self hp0]
          exact ⟨by rintro rfl; simp at hH1_0, by dsimp only [rT] at hle; omega⟩)
      (fun e ⟨_, _, _, _, htp, h1', _, hfr⟩ => by
        have hX : e.data.regs rX = c0.data.regs rX := hfr rX (by decide) (by decide) (by decide) (by decide)
        simp only [rONE, rX] at h1' hX
        rcases Nat.eq_zero_or_pos (e.data.regs rT) with hp0 | hp0
        · simpa [tblLookupFin, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
            RAMBinOp.eval, rI, rT, rONE, rX, rR, h1', hX, hp0] using (show c0.data.regs rX < H by omega)
        · simp only [triePathBelow] at htp; have := htp (Nat.pos_iff_ne_zero.mp hp0)
          simpa [tblLookupFin, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
            RAMBinOp.eval, rI, rT, rONE, rX, rR, h1', hX, Nat.div_self hp0] using (show e.data.regs rT < H by omega)))
      (rfl : _ = 5)).mono (Q' := fun _ _ => True) (t' := 5) (fun _ h => h) (fun _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) (by decide)
    have hPL := detBT_seq h1pre hLoop
      (fun c _ ec rfl => by
        subst c
        exact ⟨le_rfl, by simp [tblLookupPre, exec, m0],
          by simp [tblLookupPre, exec, RAMData.set, rD, rT, rN, rWR, hWR_0],
          by simp [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, m0, r0, x0, h1_0],
          by simpa [tblLookupPre, exec, RAMData.set, RAMBinOp.eval, rD, rT, rN, rX, rONE, m0, r0, x0, h1_0] using htp_0,
          by simpa [tblLookupPre, exec, rD, rT, rN, rONE] using h1_0,
          by simpa [tblLookupPre, exec, rD, rT, rN, rZ] using hZ_0,
          fun i i1 i2 i3 _ => by simp [tblLookupPre, exec, r0, i1, i2, i3]⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hPLF := detBT_seq hPL hF (fun _ _ _ ⟨_, hInv0⟩ => hInv0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, DetBT.len_eq (hPLF.mono (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by omega)) (by omega)⟩
  exact hP.choose_spec.toBlockTouched

private theorem tser4TblPrefixRest_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {u tA tB : Ty S} {Sopt : TSerI w enc regQ u []}
    {Srest : NSerI w enc regQ (.prod tA (.prod tB .nat)) []}
    (hSopt : Fig8TSerIT Sopt) (hSrest : NSerIT Srest) (π : List Bool) :
    TSer4T (tser4TblPrefixRest Sopt Srest π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  rcases v with ⟨vrTbl, γv, cur?, (tc : Nat)⟩
  let l := (List.range (tc + 1)).map vrTbl; let lb := 42 + Sopt.len
  set oL := o + (navCode π).length + 15; set oF := oL + (lb + 2)
  obtain ⟨hnav, hr0⟩ := blockAt_app hc rfl
  obtain ⟨hsetup, hr1⟩ := blockAt_app hr0 fig8TailSetup_length
  have hloopLen : (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)).length = lb + 2 := by
    simp [loopC_length, tblPrefixStep_length, lb]
  obtain ⟨hloop, hr2⟩ := blockAt_app hr1 hloopLen
  obtain ⟨hnil, hr3⟩ := blockAt_app (show BlockAt p oF
    (wrConst regQ false oF ++ ([.load rR regHp] ++ Srest.code (oF + 13))) from hr2) (wrConst_length regQ false oF)
  obtain ⟨hloadR, hSrestB⟩ := blockAt_app hr3 (rfl : ([RAMInstr.load rR regHp]).length = 1)
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts (show BlockAt p oL (loopC (.eq rI rZ) oL (tblPrefixStep Sopt)) from hloop)
  have hbodyLen : (tblPrefixStep Sopt (oL + 1)).length = lb := tblPrefixStep_length Sopt (oL + 1)
  rw [hbodyLen] at hbr hj
  obtain ⟨hb1, hbr1⟩ := blockAt_app hbody (wrConst_length regQ true (oL + 1))
  obtain ⟨hb2, hbr2⟩ := blockAt_app hbr1 (rfl : fig8TblLoadIdx.length = 4)
  rw [show oL + 1 + 12 + 4 = (oL + 1) + 16 by omega] at hbr2
  obtain ⟨hb3, hbr3⟩ := blockAt_app hbr2 (tblLookupCode_length ((oL + 1) + 16))
  rw [show (oL + 1) + 16 + 17 = (oL + 1) + 33 by omega] at hbr3
  obtain ⟨hb4, hb5⟩ := blockAt_app hbr3 (Sopt.code_length ((oL + 1) + 33))
  let totalBits := encodeListBits Sopt.bits l ++ Srest.bits (γv, (cur?, tc))
  have hgtL : ∀ xs : List u.denote, xs.length < (encodeListBits Sopt.bits xs).length := fun xs => by
    induction xs with | nil => simp [encodeListBits] | cons _ _ ih => simp only [encodeListBits, List.length_cons, List.length_append]; omega
  have htc1Lt : tc + 1 < totalBits.length := by
    have := hgtL l; have : l.length = tc + 1 := by simp [l]
    have : totalBits.length = (encodeListBits Sopt.bits l).length + (Srest.bits (γv, (cur?, tc))).length := List.length_append
    omega
  have hSetupBT := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    fig8TailSetup (o + (navCode π).length)
    (Pre := fun c => NSerPre4 w enc regQ hb H R (.prod (.tbl u) (.prod tA (.prod tB .nat)))
        (vrTbl, (γv, (cur?, tc))) π acc totalBits.length c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + totalBits.length)) hsetup
    (fun c ⟨hc', hX⟩ => by
      obtain ⟨_, _, hxH, _, _, _, hprH, _, _, _, hpctH, _, htcEq0, _⟩ := hc'.base.repr
      have hH4 := hc'.hp4LeC; have hfAll := hc'.base.wrPre.fit
      have hfH3 : Fits w (H + 3) := fits_mono hfAll (by omega)
      have hfH2 : Fits w (H + 2) := fits_mono hfH3 (by omega); have hfH1 : Fits w (H + 1) := fits_mono hfH2 (by omega)
      have hfx1 : Fits w (c.data.regs rX + 1) := fits_mono hfH1 (by rw [hX]; omega)
      have hfpr1 : Fits w (c.data.mem (c.data.regs rX + 1) + 1) := fits_mono hfH1 (by rw [hX]; omega)
      have hfpct1 : Fits w (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) := fits_mono hfH1 (by rw [hX]; omega)
      have htcEq : c.data.mem (c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 1) = tc := by rw [hX]; exact htcEq0
      have hftc1 : Fits w (tc + 1) := fits_mono hfAll (by omega)
      simp only [rX] at hfx1 hfpr1 hfpct1 htcEq; rw [← hc'.hpEq] at hfH1 hfH2 hfH3; simp only [regHp] at hfH1 hfH2 hfH3
      simp [fig8TailSetup, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
        regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hc'.base.wrPre.one, hc'.base.wrPre.zero,
        hfH1, hfH2, hfH3, hfx1, hfpr1, hfpct1, htcEq, hftc1])
    (fun c ⟨hc', hX⟩ => by
      obtain ⟨_, _, hxH, _, _, _, hprH, _, _, _, hpctH, _, _, _⟩ := hc'.base.repr
      have hH4 := hc'.hp4LeC
      have hprH' : c.data.mem (c.data.regs rX + 1) + 2 ≤ H := by rwa [hX]
      have hpctH' : c.data.mem (c.data.mem (c.data.regs rX + 1) + 1) + 2 ≤ H := by rwa [hX]
      have hxH' : c.data.regs rX + 2 ≤ H := by rwa [hX]
      have hhp' := hc'.hpEq; have h1' := hc'.base.wrPre.one
      simp only [rX] at hxH' hprH' hpctH'; simp only [regHp, rONE] at hhp' h1'
      simp [fig8TailSetup, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
        RAMBinOp.eval, regHp, rX, rT, rD, rI, rN, rSB, rONE, rZ, hhp', h1']; omega)) fig8TailSetup_length).mono
    (Q' := fun c c' => c' = execs fig8TailSetup c) (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
  let PreTail : RAMCfg numRegs → Prop := fun d => ∃ x_tbl p_rest : Nat,
    WrPre w regQ acc totalBits.length d ∧ d.data.regs regHp = H ∧ H + 4 ≤ d.data.regs rC ∧
    d.data.mem H = p_rest ∧ d.data.mem (H + 1) = x_tbl ∧ d.data.mem (H + 2) = 0 ∧
    d.data.mem (H + 3) = tc + 1 ∧ d.data.regs rI = tc + 1 ∧
    Repr w enc hb H d.data.mem (.tbl u) vrTbl x_tbl ∧
    Repr w enc hb H d.data.mem (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest
  let tBk : Nat → Nat := fun k =>
    if hk : k + 1 ≤ l.length then 9 * w + 38 + Sopt.time (l.get ⟨l.length - (k + 1), by omega⟩) else 9 * w + 38
  have hRest : ∃ gRest, DetBT (spec := spec) w M p oL (((lb + 2) + 12) + 1 + Srest.len)
      PreTail gRest (fun _ _ => True) (loopT tBk l.length + 16 + 1 + Srest.time (γv, (cur?, tc)))
      (fun d => d.data.regs rC + wordsFor w (acc.length + totalBits.length)) := by
    refine detBT_point _ _ _ (fun d0 _ ⟨x_tbl0, p_rest0, hW_d0, hHp_d0, hHC_d0, hm0_d0, hm1_d0, hm2_d0, hm3_d0, hI_d0, hRt_d0, hRr_d0⟩ => ?_)
    have hw0 : 0 < w := hW_d0.wpos
    set m0 := d0.data.mem; set r0 := d0.data.regs
    set B₀ := r0 rC + wordsFor w (acc.length + totalBits.length) with hB₀
    let preBits : Nat → List Bool := fun k => (l.take (l.length - k)).flatMap (fun x => true :: Sopt.bits x)
    let remBits : Nat → List Bool := fun k => encodeListBits Sopt.bits (l.drop (l.length - k)) ++ Srest.bits (γv, (cur?, tc))
    have hSplitBits : ∀ k, preBits k ++ remBits k = totalBits := fun k => by
      dsimp only [preBits, remBits, totalBits]; rw [← List.append_assoc]; congr 1
      have htd := List.take_append_drop (l.length - k) l; conv_rhs => rw [← htd]
      clear htd; induction (l.take (l.length - k)) with
      | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, encodeListBits, List.append_assoc]; rw [ih]
    let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
      k ≤ l.length ∧ WrPre w regQ (acc ++ preBits k) (remBits k).length c ∧
      (∀ a, (a < H ∨ r0 rC ≤ a) → c.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a) ∧
      c.data.mem H = p_rest0 ∧ c.data.mem (H + 1) = x_tbl0 ∧
      c.data.mem (H + 2) = l.length - k ∧ c.data.mem (H + 3) = k ∧ c.data.regs rI = k ∧
      (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ regQ → c.data.regs i = r0 i)
    have hBodyAll : ∀ k, ∃ gBk,
        DetBT (spec := spec) w M p (oL + 1) lb (Inv (k + 1)) gBk (fun _ c' => Inv k c') (tBk k) (fun _ => B₀) := by
      intro k; by_cases hkLe : k + 1 ≤ l.length
      · have hk : l.length - (k + 1) < l.length := by omega
        let idx := l.length - (k + 1); let elem := l.get ⟨idx, hk⟩; let accK := acc ++ preBits (k + 1)
        have helemEq : elem = vrTbl idx := by dsimp only [elem, l]; simp
        have hremDrop : l.drop (l.length - (k + 1)) = elem :: l.drop (l.length - k) := by
          rw [show l.length - k = (l.length - (k + 1)) + 1 by omega, ← List.cons_getElem_drop_succ (h := hk)]; rfl
        have hremLen : (remBits (k + 1)).length = 1 + (Sopt.bits elem).length + (remBits k).length := by
          dsimp only [remBits]; rw [hremDrop, encodeListBits, List.cons_append, List.length_cons,
            List.append_assoc, List.length_append, List.length_append]; omega
        have hpreStep : preBits k = preBits (k + 1) ++ (true :: Sopt.bits elem) := by
          dsimp only [preBits]; rw [show l.length - k = idx + 1 by omega, List.take_add_one,
            List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append, List.flatMap_singleton]; rfl
        have hidxFit : ∀ c, Inv (k + 1) c → Fits w (H + 3) ∧ Fits w (idx + 1) ∧ Fits w k := by
          rintro c ⟨_, hW, _, _, _, _, _, _, hfr⟩
          have hrC0 := keep8 hfr rC
          have heqL : (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length =
              acc.length + totalBits.length := by
            rw [← List.length_append, List.append_assoc, hSplitBits (k + 1), List.length_append]
          have hlEq : l.length = tc + 1 := by simp [l]
          exact ⟨fits_mono hW.fit (by omega), fits_mono hW.fit (by dsimp only [idx]; omega),
            fits_mono hW.fit (by omega)⟩
        obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p)
          regQ true accK (oL + 1) regQ_ge13 hb1
        have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
          (wrConst_blockTouched regQ regQ_ge13 true accK (oL + 1) hb1))
          (wrConst_length regQ true (oL + 1))).mono
          (Pre' := Inv (k + 1)) (Q' := fun c c1 => Inv (k + 1) c ∧ WrPost w regQ accK [true] c c1)
          (B' := fun _ => B₀) (fun _ ⟨_, hW, _⟩ => wrPre_mono hW (by omega))
          (fun _ _ hcI hq => ⟨hcI, hq⟩)
          (fun c _ ⟨_, _, _, _, _, _, _, _, hfr⟩ => by
            have heqL : accK.length + 1 ≤ acc.length + totalBits.length := by
              rw [← hSplitBits (k + 1), List.length_append, List.length_append, hremLen]; omega
            rw [keep8 hfr rC, hB₀]
            exact Nat.add_le_add_left (wordsFor_mono heqL) _) le_rfl
        have h2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          fig8TblLoadIdx (oL + 1 + 12) (Pre := fun c1 => c1.data.regs regHp = H ∧ c1.data.regs rONE = 1 ∧ Fits w (H + 2))
          (B := fun _ => B₀) hb2
          (fun c1 ⟨hhp, h1o, hfH2⟩ => by
            have hfH1 : Fits w (H + 1) := fits_mono hfH2 (by omega)
            rw [← hhp] at hfH1 hfH2; simp only [regHp] at hfH1 hfH2
            simp [fig8TblLoadIdx, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regHp, rD, rX, rSB, rONE, h1o, hfH1, hfH2])
          (fun c1 ⟨hhp, h1o, _⟩ => by
            simp only [regHp, rONE] at hhp h1o
            simp [fig8TblLoadIdx, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
              regHp, rD, rX, rSB, rONE, hhp, h1o, hB₀]; omega)) (rfl : _ = 4)).mono
          (Q' := fun c1 c2 => c2 = execs fig8TblLoadIdx c1) (t' := 4)
          (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
        obtain ⟨g3, h30⟩ := tblLookupCode_ok (spec := spec) hw0 (M := M) (p := p) (hb := hb) (H := H) hb3
        have h3 := (DetBT.of_detB_blockTouched h30
          (tblLookupCode_blockTouched (spec := spec) hw0 (M := M) (p := p) (hb := hb) (H := H) hb3)).mono
          (Q' := fun c c' => c'.data.mem = c.data.mem ∧
            c'.data.regs rR = tblWord w c.data.mem (c.data.regs rX) (c.data.regs rSB) ∧
            ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → i ≠ rR → c'.data.regs i = c.data.regs i)
          (B' := fun _ => H) (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl
        obtain ⟨g4, h4⟩ := detBT_param (spec := spec) (w := w) (M := M) (p := p)
          (o := (oL + 1) + 33) (len := Sopt.len) (t := Sopt.time elem)
          (fun c3 => NSerPre w enc regQ hb H (c3.data.regs rR) u elem [] (accK ++ [true]) (Sopt.bits elem).length c3)
          (fun c3 => c3.data.regs rR)
          (fun Rcur c3 => NSerPre w enc regQ hb H Rcur u elem [] (accK ++ [true]) (Sopt.bits elem).length c3 ∧ c3.data.regs rR = Rcur)
          (TWrPost w regQ (accK ++ [true]) (Sopt.bits elem))
          (fun c3 => c3.data.regs rC + wordsFor w ((accK ++ [true]).length + (Sopt.bits elem).length))
          (fun _ h => ⟨h, rfl⟩)
          (fun Rcur => let ⟨gO, hO⟩ := hSopt.detBT (spec := spec) M p ((oL + 1) + 33) hb H Rcur elem (accK ++ [true]) hb4
            ⟨gO, hO.mono (fun _ h => h.1) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
        have ho5 : ((oL + 1) + 33) + Sopt.len = (oL + 1) + (33 + Sopt.len) := Nat.add_assoc (oL + 1) 33 Sopt.len
        have h5' := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          fig8TblStepPost ((oL + 1) + (33 + Sopt.len))
          (Pre := fun c4 => c4.data.regs regHp = H ∧ c4.data.regs rONE = 1 ∧ Fits w (H + 3) ∧
            c4.data.mem (H + 2) = idx ∧ Fits w (idx + 1) ∧ c4.data.mem (H + 3) = k + 1 ∧ Fits w k)
          (B := fun _ => B₀) (ho5 ▸ hb5)
          (fun c4 ⟨hhp, h1o, hfH3, hm2, hfidx, hm3, hfk⟩ => by
            have hfH2 : Fits w (H + 2) := fits_mono hfH3 (by omega); have hfH1 : Fits w (H + 1) := fits_mono hfH2 (by omega)
            rw [← hhp] at hfH1 hfH2 hfH3 hm2 hm3; simp only [regHp] at hfH1 hfH2 hfH3 hm2 hm3
            simp [fig8TblStepPost, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
              regHp, rD, rT, rI, rONE, h1o, hfH1, hfH2, hfH3, hm2, hfidx, hm3, hfk])
          (fun c4 ⟨hhp, h1o, _, _, _, _, _⟩ => by
            simp only [regHp, rONE] at hhp h1o
            simp [fig8TblStepPost, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
              RAMBinOp.eval, regHp, rD, rT, rI, rONE, hhp, h1o, hB₀]; omega)) (rfl : _ = 9)).mono
          (Q' := fun c4 c5 => c5 = execs fig8TblStepPost c4) (t' := 9)
          (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
        -- Shared step-1 summary across `h12`, `h123`, `h1234`, `h12345`, postcondition
        have hStep1 : ∀ c c1, Inv (k + 1) c → WrPost w regQ accK [true] c c1 →
            c.data.regs rC = r0 rC ∧ c1.data.regs regHp = H ∧ c1.data.regs rC = r0 rC ∧
            WrPre w regQ (accK ++ [true]) ((Sopt.bits elem).length + (remBits k).length) c1 ∧
            (execs fig8TblLoadIdx c1).data.regs rX = x_tbl0 ∧
            (execs fig8TblLoadIdx c1).data.regs rSB = idx ∧
            AgreeOn hb H m0 c1.data.mem ∧
            c1.data.mem H = p_rest0 ∧ c1.data.mem (H + 1) = x_tbl0 ∧
            c1.data.mem (H + 2) = idx ∧ c1.data.mem (H + 3) = k + 1 := by
          rintro c c1 ⟨_, hW, hmA, hmH0, hmH1, hmH2, hmH3, _, hfr⟩ hq1
          have hrC0 := keep8 hfr rC
          obtain ⟨hrHp1, hrC1'⟩ := wrPost_keep_hp_rC regQ_ge13 hq1
          have hhp1 : c1.data.regs regHp = H := hrHp1.trans ((keep8 hfr regHp).trans hHp_d0)
          have hW1 := wrPre_after_post regQ_ge13
            (show WrPre w regQ accK (([true]).length + ((Sopt.bits elem).length + (remBits k).length)) c by
              simpa [accK, hremLen, Nat.add_assoc] using hW) hq1
          have hm1_below : ∀ a, a < r0 rC → c1.data.mem a = c.data.mem a := fun a ha => by
            rw [hq1.2.1, hrC0, writeWords_below _ _ _ ha]
          have hhp1' := hhp1; have hr1' := hW1.one; simp only [regHp, rONE] at hhp1' hr1'
          refine ⟨hrC0, hhp1, hrC1'.trans hrC0, hW1,
            by simp [fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval, regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_below (H + 1) (by omega), hmH1],
            by simp [fig8TblLoadIdx, exec, RAMData.set, RAMBinOp.eval, regHp, rD, rX, rSB, rONE, hhp1', hr1', hm1_below (H + 2) (by omega), hmH2, idx],
            fun a _ ha => by rw [hm1_below a (by omega), hmA a (Or.inl ha), writeWords_below _ _ _ (by omega)],
            by rw [hm1_below H (by omega), hmH0], by rw [hm1_below (H + 1) (by omega), hmH1],
            by rw [hm1_below (H + 2) (by omega), hmH2], by rw [hm1_below (H + 3) (by omega), hmH3]⟩
        have h12 := detBT_seq h1' h2
          (fun c _ _ ⟨hI, hq1⟩ => let ⟨_, hhp1, _, hW1, _⟩ := hStep1 c (g1 c) hI hq1
            ⟨hhp1, hW1.one, fits_mono (hidxFit c hI).1 (by omega)⟩) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        have h123 := detBT_seq (DetBT.len_eq h12 (rfl : 12 + 4 = 16)) h3
          (fun c _ _ ⟨⟨hI, hq1⟩, rfl⟩ => by
            obtain ⟨_, _, _, hW1, hc2X, hc2SB, hag1, _⟩ := hStep1 c (g1 c) hI hq1
            have hRtbl2 := Repr_stable w enc hag1 (.tbl u) vrTbl x_tbl0 hRt_d0
            have ⟨hfH3, hfidx1, _⟩ := hidxFit c hI
            exact ⟨by simpa [fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hW1.one,
              by simpa [fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hW1.zero,
              by simpa [fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hW1.wr,
              fits_mono hfH3 (by omega), by rw [hc2X]; exact hRtbl2.2.2.1,
              by rw [hc2SB]; exact fits_mono hfidx1 (by omega),
              by rw [hc2X, hc2SB]; exact (hRtbl2.2.2.2 idx (fits_mono hfidx1 (by omega))).1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => by rw [hB₀]; omega)
        have h1234 := detBT_seq (DetBT.len_eq h123 (rfl : 16 + 17 = 33)) h4
          (fun c _ _ ⟨⟨⟨hI, hq1⟩, rfl⟩, hq3⟩ => by
            obtain ⟨_, _, hrC1, hW1, hc2X, hc2SB, hag1, _⟩ := hStep1 c (g1 c) hI hq1
            set c2 := execs fig8TblLoadIdx (g1 c); set c3 := g3 c2
            have hrC3 : c3.data.regs rC = r0 rC :=
              (keep5_tbl hq3.2.2 rC).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have hm3 : c3.data.mem = (g1 c).data.mem := hq3.1
            have hRtbl3 := Repr_stable w enc (by simpa [hm3] using hag1) (.tbl u) vrTbl x_tbl0 hRt_d0
            have hidxLt : idx < 2 ^ w := fits_mono (hidxFit c hI).2.1 (by omega)
            refine ⟨⟨hw0,
              (keep5_tbl hq3.2.2 rONE).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rONE] using hW1.one),
              (keep5_tbl hq3.2.2 rZ).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rZ] using hW1.zero),
              (keep5_tbl hq3.2.2 rWR).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rWR] using hW1.wr),
              by rw [hm3, hrC3, ← hrC1]; exact hW1.words,
              (keep5_tbl hq3.2.2 regQ).trans
                (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, regQ] using hW1.len),
              by rw [hrC3, ← hrC1]; exact fits_mono hW1.fit (by omega)⟩, rfl, by rw [hrC3]; omega,
              trivial, ?_⟩
            simp only [navFrom, show c3.data.regs rR = tblWord w c3.data.mem x_tbl0 idx by
              rw [hq3.2.1, hc2X, hc2SB]; exact hm3 ▸ rfl, helemEq]
            rw [hm3]; exact (hRtbl3.2.2.2 idx hidxLt).2)
          (fun _ _ _ => le_rfl)
          (fun c _ _ ⟨⟨⟨hI, hq1⟩, rfl⟩, hq3⟩ => by
            have hrC1 := (hStep1 c (g1 c) hI hq1).2.2.1
            have hrC3 : (g3 (execs fig8TblLoadIdx (g1 c))).data.regs rC = r0 rC :=
              (keep5_tbl hq3.2.2 rC).trans
                (by simpa [fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
            have heqL : (accK ++ [true]).length + (Sopt.bits elem).length ≤
                acc.length + totalBits.length := by
              rw [← hSplitBits (k + 1), List.length_append, List.length_append,
                List.length_append, hremLen]
              simp only [List.length_singleton]; omega
            rw [hrC3, hB₀]; exact Nat.add_le_add_left (wordsFor_mono heqL) _)
        have hStep4 : ∀ c c3 c4, Inv (k + 1) c → WrPost w regQ accK [true] c (g1 c) →
            c3.data.mem = (g1 c).data.mem →
            (∀ i, i ≠ rD → i ≠ rT → i ≠ rN → i ≠ rI → i ≠ rR →
              c3.data.regs i = (execs fig8TblLoadIdx (g1 c)).data.regs i) →
            TWrPost w regQ (accK ++ [true]) (Sopt.bits elem) c3 c4 →
            c4.data.regs regHp = H ∧ c4.data.regs rC = r0 rC ∧ c4.data.regs rONE = 1 ∧
            c4.data.regs rZ = 0 ∧ c4.data.regs rWR = w ∧
            c4.data.mem H = p_rest0 ∧ c4.data.mem (H + 1) = x_tbl0 ∧
            c4.data.mem (H + 2) = idx ∧ c4.data.mem (H + 3) = k + 1 := by
          intro c c3 c4 hI hq1 hm3 hr3 hq4
          obtain ⟨_, hhp1, hrC1, hW1, _, _, _, hm1H0, hm1H1, hm1H2, hm1H3⟩ := hStep1 c (g1 c) hI hq1
          have hkeep4 : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR →
              i ≠ regQ → c4.data.regs i = (g1 c).data.regs i :=
            fun i hX hT hI' hD hN hSB hR hQ =>
              (hq4.2.2 i hX hT hI' hD hN hSB hR hQ).trans
                ((hr3 i hD hT hN hI' hR).trans (by simp [fig8TblLoadIdx, exec, hX, hD, hSB]))
          have hrC3 : c3.data.regs rC = r0 rC :=
            (keep5_tbl hr3 rC).trans
              (by simpa [fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
          have hm4b : ∀ a, a < r0 rC → c4.data.mem a = (g1 c).data.mem a := fun a ha => by
            rw [hq4.2.1, hrC3, writeWords_below _ _ _ ha, hm3]
          exact ⟨(keep8 hkeep4 regHp).trans hhp1, (keep8 hkeep4 rC).trans hrC1,
            (keep8 hkeep4 rONE).trans hW1.one, (keep8 hkeep4 rZ).trans hW1.zero,
            (keep8 hkeep4 rWR).trans hW1.wr,
            (hm4b H (by omega)).trans hm1H0, (hm4b (H + 1) (by omega)).trans hm1H1,
            (hm4b (H + 2) (by omega)).trans hm1H2, (hm4b (H + 3) (by omega)).trans hm1H3⟩
        have h12345 := detBT_seq (DetBT.len_eq (len' := 33 + Sopt.len) h1234 rfl) h5'
          (fun c _ _ ⟨⟨⟨⟨hI, hq1⟩, rfl⟩, hq3⟩, hq4⟩ => by
            obtain ⟨hhp4, _, hr1_4, _, _, _, _, hm4H2, hm4H3⟩ := hStep4 c _ _ hI hq1 hq3.1 hq3.2.2 hq4
            obtain ⟨hfH3, hfidx1, hfk⟩ := hidxFit c hI
            exact ⟨hhp4, hr1_4, hfH3, hm4H2, hfidx1, hm4H3, hfk⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        refine ⟨_, (DetBT.len_eq h12345 (by dsimp only [lb]; omega)).mono (fun _ h => h)
          (fun c _ _ ⟨⟨⟨⟨⟨hI, hq1⟩, rfl⟩, hq3⟩, hq4⟩, rfl⟩ => ?_) (fun _ _ _ => le_rfl)
          (by dsimp only [tBk, elem, idx]; simp only [hkLe, ↓reduceDIte]; omega)⟩
        obtain ⟨hrC0, _, hrC1, _, _, _, _, _, _, _, _⟩ := hStep1 c (g1 c) hI hq1
        obtain ⟨hhp4, hrC4, hr1_4, hrZ_4, hrWR_4, hm4H0, hm4H1, hm4H2, hm4H3⟩ := hStep4 c _ _ hI hq1 hq3.1 hq3.2.2 hq4
        obtain ⟨_, hW, hmA, _, _, _, _, _, hfr⟩ := hI
        set c2 := execs fig8TblLoadIdx (g1 c); set c3 := g3 c2; set c4 := g4 c3; set c5 := execs fig8TblStepPost c4
        have hrC3 : c3.data.regs rC = r0 rC :=
          (keep5_tbl hq3.2.2 rC).trans (by simpa [c2, fig8TblLoadIdx, exec, rD, rX, rSB, rC] using hrC1)
        have heqB : (accK ++ [true]) ++ Sopt.bits elem = acc ++ preBits k := by simp [accK, hpreStep, List.append_assoc]
        have hm4_out : ∀ a, (a < H ∨ r0 rC ≤ a) → c4.data.mem a = writeWords m0 (r0 rC) (packBits w (acc ++ preBits k)) a := by
          intro a ha; rw [hq4.2.1, hrC3, hq3.1]; change writeWords (g1 c).data.mem (r0 rC) (packBits w ((accK ++ [true]) ++ Sopt.bits elem)) a = _
          rw [heqB]; rcases ha with haH | haC
          · rw [writeWords_below _ _ _ (by omega), hq1.2.1, hrC0, writeWords_below _ _ _ (by omega),
              hmA a (Or.inl haH), writeWords_below _ _ _ (by omega), writeWords_below _ _ _ (by omega)]
          · have hle0 : (packBits w (acc ++ preBits (k + 1))).length ≤ (packBits w (acc ++ preBits k)).length :=
              heqB ▸ packBits_length_mono hw0 (by simp [accK, List.append_assoc])
            have hle1 : (packBits w (accK ++ [true])).length ≤ (packBits w (acc ++ preBits k)).length :=
              heqB ▸ packBits_length_mono hw0 (by simp)
            by_cases hin : a < r0 rC + (packBits w (acc ++ preBits k)).length
            · have hi : a - r0 rC < (packBits w (acc ++ preBits k)).length := by omega
              rw [show a = r0 rC + (a - r0 rC) by omega, writeWords_in _ _ _ _ hi, writeWords_in _ _ _ _ hi]
            · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), hq1.2.1, hrC0, writeWords_out _ _ _ _ (Or.inr (by omega)),
                hmA a (Or.inr haC), writeWords_out _ _ _ _ (Or.inr (by omega)), writeWords_out _ _ _ _ (Or.inr (by omega))]
        have hhp4' := hhp4; have hr1_4' := hr1_4; simp only [regHp, rONE] at hhp4' hr1_4'
        have hc5_eqs : (∀ a, a ≠ H + 2 → a ≠ H + 3 → c5.data.mem a = c4.data.mem a) ∧
            c5.data.mem (H + 2) = idx + 1 ∧ c5.data.mem (H + 3) = k ∧ c5.data.regs rI = k := by
          refine ⟨fun a ha2 ha3 => ?_, ?_, ?_, ?_⟩ <;>
            simp [c5, fig8TblStepPost, exec, RAMData.set, Function.update, RAMBinOp.eval,
              regHp, rD, rT, rI, rONE, Nat.add_assoc, *]
        obtain ⟨hm5_eq, hm5_2, hm5_3, hc5_rI⟩ := hc5_eqs
        have hc5_rC : c5.data.regs rC = r0 rC :=
          (by simp [c5, fig8TblStepPost, exec, rD, rT, rI, rC] :
            c5.data.regs rC = c4.data.regs rC).trans hrC4
        have heqFit : c5.data.regs rC + (acc ++ preBits k).length + (remBits k).length =
            c.data.regs rC + (acc ++ preBits (k + 1)).length + (remBits (k + 1)).length := by
          simp only [hc5_rC, hrC0, Nat.add_assoc, ← List.length_append, List.append_assoc,
            hSplitBits k, hSplitBits (k + 1)]
        exact ⟨by omega,
          ⟨hw0, by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rONE] using hr1_4,
            by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rZ] using hrZ_4,
            by simpa [c5, fig8TblStepPost, exec, rD, rT, rI, rWR] using hrWR_4,
            by rw [hc5_rC]; intro j hj
               rw [hm5_eq (r0 rC + j) (by omega) (by omega),
                 hm4_out (r0 rC + j) (Or.inr (by omega)), writeWords_in _ _ _ _ hj],
            by rw [show c5.data.regs regQ = c4.data.regs regQ by
                 simp [c5, fig8TblStepPost, exec, rD, rT, rI, regQ], hq4.1, heqB],
            by rw [heqFit]; exact hW.fit⟩,
          fun a ha => by rw [hm5_eq a (by omega) (by omega)]; exact hm4_out a ha,
          by rw [hm5_eq H (by omega) (by omega), hm4H0],
          by rw [hm5_eq (H + 1) (by omega) (by omega), hm4H1],
          by rw [show l.length - k = idx + 1 by omega]; exact hm5_2, hm5_3, hc5_rI,
          fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
            have he5 : c5.data.regs i = c4.data.regs i := by simp [c5, fig8TblStepPost, exec, i2, i3, i4]
            have he2 : c2.data.regs i = (g1 c).data.regs i := by simp [c2, fig8TblLoadIdx, exec, i1, i4, i6]
            rw [he5, hq4.2.2 i i1 i2 i3 i4 i5 i6 i7 i8, hq3.2.2 i i4 i2 i5 i3 i7, he2,
              hq1.2.2 i i1 i2 i3 i4 i5 i6 i8, hfr i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) lb (tBk k) id
          (fun _ c' => Inv k c') (fun _ => B₀)).mono (fun _ h => absurd h.1 hkLe) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl⟩
    obtain ⟨gLoop, hLoop⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (o := oL) (lb := lb)
      tBk (.eq rI rZ) Inv (fun c => c.data.regs rI) B₀ hbr hj
      (fun _ _ pc' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, wrPre_goto pc' h2, h3, h4, h5, h6, h7, h8, h9⟩)
      (fun _ _ ⟨_, hW, _, _, _, _, _, hI0, _⟩ => by simp [condHolds, hI0, hW.zero])
      (fun _ _ _ ⟨_, hW, _, _, _, _, _, hIS, _⟩ => by simp [condHolds, hIS, hW.zero])
      (fun _ _ ⟨_, _, _, _, _, _, _, hIS, _⟩ => hIS) hBodyAll l.length
    let accEnd := acc ++ preBits 0
    obtain ⟨gNil, hNil0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) regQ false accEnd oF regQ_ge13 hnil
    have hNil := (DetBT.len_eq (DetBT.of_detB_blockTouched hNil0
      (wrConst_blockTouched regQ regQ_ge13 false accEnd oF hnil)) (wrConst_length regQ false oF)).mono
      (Pre' := Inv 0) (Q' := fun e e1 => Inv 0 e ∧ WrPost w regQ accEnd [false] e e1) (B' := fun _ => B₀)
      (fun _ ⟨_, hW, _⟩ => wrPre_mono (by simpa [accEnd, remBits, Nat.sub_zero, List.drop_length, encodeListBits] using hW) (by simp))
      (fun _ _ he hq => ⟨he, hq⟩)
      (fun c _ ⟨_, _, _, _, _, _, _, _, hfr⟩ => by
        have hs0 := hSplitBits 0; dsimp only [remBits] at hs0
        simp only [Nat.sub_zero, List.drop_length, encodeListBits, List.cons_append] at hs0
        rw [keep8 hfr rC, hB₀]
        exact Nat.add_le_add_left (wordsFor_mono (by
          dsimp only [accEnd]
          rw [List.length_append, ← hs0, List.length_append, List.length_cons]; omega)) _) le_rfl
    have hLoadR := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.load rR regHp] (oF + 12) (Pre := fun e1 => e1.data.regs regHp = H) (B := fun _ => B₀) hloadR
      (fun _ _ => by simp [SafeAll, Safe]) (fun e1 hhp => by simp [InstrsTouchedBelow, InstrTouchedBelow, hhp, hB₀]; omega))
      (rfl : _ = 1)).mono (Q' := fun e1 e2 => e2 = execs [.load rR regHp] e1) (t' := 1)
      (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) (by decide)
    obtain ⟨_, hSR⟩ := hSrest.detBT (spec := spec) M p (oL + ((lb + 2) + 12 + 1)) hb H p_rest0
      (γv, (cur?, tc)) (accEnd ++ [false]) ((show oF + 13 = oL + ((lb + 2) + 12 + 1) by dsimp only [oF]; omega) ▸ hSrestB)
    have hLN := detBT_seq hLoop hNil (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hLNL := detBT_seq hLN hLoadR
      (fun _ _ _ ⟨_, ⟨_, _, _, _, _, _, _, _, hfrL⟩, hqN⟩ =>
        (wrPost_keep_hp_rC regQ_ge13 hqN).1.trans ((keep8 hfrL regHp).trans hHp_d0))
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hAll := detBT_seq (DetBT.len_eq hLNL (by omega : lb + 2 + 12 + 1 = (lb + 2) + 12 + 1)) hSR
      (fun c _ _ ⟨⟨_, ⟨_, hW0, hm0', hmH0, _, _, _, _, hfrL⟩, hqN⟩, rfl⟩ => by
        set e0 := gLoop c; set e1 := gNil e0; set e2 := execs [.load rR regHp] e1
        have hrC_L := keep8 hfrL rC; have hhp_L := (keep8 hfrL regHp).trans hHp_d0
        obtain ⟨hhp_1', hrC_1'⟩ := wrPost_keep_hp_rC regQ_ge13 hqN
        have hWN := wrPre_after_post regQ_ge13
          (show WrPre w regQ accEnd ([false].length + (Srest.bits (γv, (cur?, tc))).length) e0 by
            simpa [accEnd, remBits, encodeListBits, Nat.add_comm] using hW0) hqN
        have hm1H0 : e1.data.mem H = p_rest0 := by
          rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega), hmH0]
        have hag2 : AgreeOn hb H m0 e2.data.mem := fun a _ ha => by
          change e1.data.mem a = m0 a
          rw [hqN.2.1, hrC_L, writeWords_below _ _ _ (by omega),
            hm0' a (Or.inl ha), writeWords_below _ _ _ (by omega)]
        exact ⟨⟨hw0, by simpa [e2, exec, rR, rONE] using hWN.one,
          by simpa [e2, exec, rR, rZ] using hWN.zero, by simpa [e2, exec, rR, rWR] using hWN.wr,
          by simpa [e2, exec, rR, rC] using hWN.words, by simpa [e2, exec, rR, regQ] using hWN.len,
          by simpa [e2, exec, rR, rC] using hWN.fit⟩,
          by change e1.data.mem (e1.data.regs regHp) = p_rest0; rw [hhp_1'.trans hhp_L, hm1H0],
          by simpa [e2, exec, rR, regHp, rC, hhp_1'.trans hhp_L, hrC_1'.trans hrC_L] using
            (show H ≤ r0 rC by omega), trivial,
          by simp only [navFrom]
             exact Repr_stable w enc hag2 (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) p_rest0 hRr_d0⟩)
      (fun _ _ _ => le_rfl)
      (fun c _ _ ⟨⟨_, ⟨_, _, _, _, _, _, _, _, hfrL⟩, hqN⟩, rfl⟩ => by
        have hrC_2 : (execs [.load rR regHp] (gNil (gLoop c))).data.regs rC = r0 rC := by
          simpa [exec, rR, rC] using (wrPost_keep_hp_rC regQ_ge13 hqN).2.trans (keep8 hfrL rC)
        have hs0 := hSplitBits 0; dsimp only [remBits] at hs0
        simp only [Nat.sub_zero, List.drop_length, encodeListBits, List.cons_append, List.nil_append] at hs0
        have heqL : (accEnd ++ [false]).length + (Srest.bits (γv, (cur?, tc))).length =
            acc.length + totalBits.length := by
          dsimp only [accEnd]
          rw [List.length_append, List.length_append, List.length_singleton, ← hs0,
            List.length_append, List.length_cons]; omega
        rw [hrC_2, heqL, hB₀])
    have hlEq : l.length = tc + 1 := by simp [l]
    exact ⟨_, (DetBT.len_eq hAll (by omega)).mono
      (fun d ed => by subst d; exact ⟨le_rfl, by simpa [preBits, remBits, totalBits, Nat.sub_self] using hW_d0,
        fun a _ => by simp only [preBits, Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil]; exact congrFun (writeWords_self hW_d0.words).symm a,
        hm0_d0, hm1_d0, by rw [Nat.sub_self]; exact hm2_d0, by rw [hlEq]; exact hm3_d0, by rw [hlEq]; exact hI_d0,
        fun _ _ _ _ _ _ _ _ _ => rfl⟩)
      (fun _ _ _ _ _ => trivial) (fun d _ ed => by subst d; exact le_rfl) (by omega)⟩
  obtain ⟨_, hR'⟩ := hRest
  have hSetupRegs (c : RAMCfg numRegs) (i : Fin numRegs)
      (h1 : i ≠ rT := by decide) (h2 : i ≠ rD := by decide) (h3 : i ≠ rI := by decide)
      (h4 : i ≠ rN := by decide) (h5 : i ≠ rSB := by decide) :
      (execs fig8TailSetup c).data.regs i = c.data.regs i := by
    simp [fig8TailSetup, exec, RAMData.set, h1, h2, h3, h4, h5]
  have hSR_seq := detBT_seq hSetupBT hR'
    (fun c _ ⟨hc', hX⟩ rfl => by
      obtain ⟨_, _, _, hRtbl, hRrest⟩ := hc'.base.repr
      have htcEq : c.data.mem (c.data.mem (c.data.mem (navFrom c.data.mem R π + 1) + 1) + 1) = tc :=
        hRrest.2.2.2.2.2.2.2.2.1
      set d := execs fig8TailSetup c; set p_tail := navFrom c.data.mem R π
      have hhp := hc'.hpEq; have h1o := hc'.base.wrPre.one; have hZ0 := hc'.base.wrPre.zero
      have hH4 := hc'.hp4LeC
      have hdMem : d.data.mem = Function.update (Function.update (Function.update
          (Function.update c.data.mem H (c.data.mem (p_tail + 1))) (H + 1) (c.data.mem p_tail))
          (H + 2) 0) (H + 3) (tc + 1) := by
        have hhp' := hhp; have h1o' := h1o; have hZ0' := hZ0; have hX' := hX
        simp only [regHp, rONE, rZ, rX] at hhp' h1o' hZ0' hX'
        simp [d, fig8TailSetup, exec, RAMData.set, RAMBinOp.eval, regHp, rX, rT, rD, rI, rN, rSB,
          rONE, rZ, hhp', h1o', hZ0', hX', Nat.add_assoc, p_tail, htcEq]
      have hdrC := hSetupRegs c rC
      have hdm_out : ∀ a, (a < H ∨ c.data.regs rC ≤ a) → d.data.mem a = c.data.mem a := fun a ha => by
        rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hag : AgreeOn hb H c.data.mem d.data.mem := fun a _ ha => hdm_out a (Or.inl ha)
      obtain ⟨hw0, ho0, hz0, hwr0, hwd0, hl0, hf0⟩ := hc'.base.wrPre
      exact ⟨c.data.mem p_tail, c.data.mem (p_tail + 1),
        ⟨hw0, (hSetupRegs c rONE).trans ho0, (hSetupRegs c rZ).trans hz0,
          (hSetupRegs c rWR).trans hwr0,
          fun j hj => by
            rw [hdrC, hdm_out (c.data.regs rC + j) (Or.inr (Nat.le_add_right _ _))]; exact hwd0 j hj,
          (hSetupRegs c regQ).trans hl0, hdrC ▸ hf0⟩,
        (hSetupRegs c regHp).trans hhp, hdrC ▸ hH4,
        by rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self],
        by rw [hdMem, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
        by rw [hdMem, Function.update_of_ne (by omega), Function.update_self],
        by rw [hdMem, Function.update_self],
        by simp only [rONE, rX] at h1o hX
           simp [d, fig8TailSetup, exec, RAMData.set, Function.update, RAMBinOp.eval, regHp, rX,
             rT, rD, rI, rN, rSB, rONE, rZ, h1o, hX, htcEq],
        Repr_stable w enc hag (.tbl u) vrTbl _ hRtbl,
        Repr_stable w enc hag (.prod tA (.prod tB .nat)) (γv, (cur?, tc)) _ hRrest⟩)
    (fun _ _ _ => le_rfl) (fun c _ _ rfl => by rw [hSetupRegs c rC])
  exact blockTouched_after_navSer4 regQ_ge13 hnav (by
    simpa [tser4TblPrefixRest, totalBits, l, List.length_append] using
      (DetBT.len_eq hSR_seq (show 15 + (lb + 2 + 12 + 1 + Srest.len) = 15 + ((42 + Sopt.len + 2) + (12 + (1 + Srest.len))) by dsimp only [lb]; omega)).toBlockExitsTouched)

private theorem fig8SmRTSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) :
    TSer4T (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w) :=
  tser4UntaggedSum_t regQ_ge13 (ofNSerI_t4 (sessFlatSer_t regQ_ge13 (.opt fig8CtT) rfl [true]))
    (tser4UntaggedSum_t regQ_ge13
      (ofNSerI_t4 (sessFlatSer_t regQ_ge13 (.opt (smRrT (.prod lpubT PlainT))) rfl ([true] ++ [true])))
      (tser4Opt_t regQ_ge13 (tser4Prod_t regQ_ge13 (sessFlatSer_t regQ_ge13 .bool rfl _)
        (tser4Prod_t regQ_ge13 (sessFlatSer_t regQ_ge13 BV256 rfl _)
          (tser4Prod_t regQ_ge13 (sessFlatSer_t regQ_ge13 (.opt fsSendStT) rfl _)
            (tser4TblPrefixRest_t (optRecvSer_t w) (sessFlatSer_t regQ_ge13 (fig8StRestT ℓ Pt) rfl []) _))))))

/-! ### 2b.4 `SerNatOKPOutT`, `serNatOKPT_of_nwTSer4Code`, & `nativeRC_handle_touched_lt_out` -/

/-- Generalization of `NativePhase.SerNatOKPT` allowing `regOut` to shift into `[regHp, regHp + tS)`. -/
@[expose] def SerNatOKPOutT {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    (∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c c' => SerNatPost w hw Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
        tS' (fun c => pure (some (g c)))) ∧
    ∀ v : t.denote, P v →
      BlockTouched (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c => c.data.regs regHp + tS)

theorem SerNatOKPOutT.toSerNatOKP {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop} {Out : List Bool → t.denote → Prop}
    (h : SerNatOKPOutT (spec := spec) w M enc p o len HB Hmax tS t P Extra Out) :
    SerNatOKP (spec := spec) w M enc p o len HB Hmax tS t P Extra Out := by
  obtain ⟨tS', hw, hsum, h1, _⟩ := h
  exact ⟨tS', hw, hsum, fun v hv => let ⟨g, hg⟩ := h1 v hv
    ⟨g, block_mono hg (fun _ _ hp => hp) (fun _ _ _ _ _ hp => hp.1) le_rfl⟩⟩

private theorem serNatOKPT_of_nwTSer4Code {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : TSer4 w enc regQ t []) (hS0 : TSer4T S0)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (11 + S0.time v) ≤ tS) (hc : BlockAt p o (nwTSer4Code S0 regX o)) :
    SerNatOKPOutT (spec := spec) w M enc p o (11 + S0.len) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  obtain ⟨hShift, hrest⟩ := blockAt_app hc fig8SerShiftPre_length
  obtain ⟨hbP, hbS⟩ := blockAt_app hrest (nwSerPre_length w regX regQ)
  rw [show o + 6 + 5 = o + 11 by omega] at hbS
  have h1fit : Fits w 1 := fits_one hw
  have hMain : ∀ v, P v → ∃ g, DetBT (spec := spec) w M p o (11 + S0.len)
      (SerNatPre w enc HB Hmax tS t v Extra) g
      (fun c c' => SerNatPost w (tS / 2) (fun bs _ => bs = S0.bits v) v c c' ∧
        c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
      (tS / 2) (fun c => c.data.regs regHp + tS) := fun v hvP => by
    have hvtS := htS v hvP; have hbt := S0.bits_le_time v; have hwfLe := wordsFor_le_self w (S0.bits v).length
    refine detBT_point _ _ _ (fun c0 _ ⟨hR, _, _, _, hHm, hFit, _⟩ => ?_)
    set B₀ := c0.data.regs regHp + tS with hB₀
    set d0 := execs fig8SerShiftPre c0; set d1 := execs (nwSerPre w regX regQ) d0
    have hd0_mem : d0.data.mem = c0.data.mem := rfl
    have hd0_keep (i : Fin numRegs) (h1 : i ≠ regOut := by decide) (h2 : i ≠ regC := by decide)
        (h3 : i ≠ rT := by decide) : d0.data.regs i = c0.data.regs i := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, h1, h2, h3]
    have hd0_Out : d0.data.regs regOut = c0.data.regs regHp + 4 := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, regOut, regHp, regC, rT]
    have hd0_C : d0.data.regs rC = c0.data.regs regHp + 4 := by
      simp [d0, fig8SerShiftPre, exec, RAMData.set, RAMBinOp.eval, rC, regC, regOut, regHp, rT]
    obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w regX regQ regQ_ge13 d0
    have hro (i : Fin numRegs) (h1 : i ≠ rR := by decide) (h2 : i ≠ rONE := by decide)
        (h3 : i ≠ rZ := by decide) (h4 : i ≠ rWR := by decide) (h5 : i ≠ regQ := by decide) :
        d1.data.regs i = d0.data.regs i := ro1 i h1 h2 h3 h4 h5
    have rHp1 : d1.data.regs regHp = c0.data.regs regHp := (hro regHp).trans (hd0_keep regHp)
    have rFp1 : d1.data.regs regFp = c0.data.regs regFp := (hro regFp).trans (hd0_keep regFp)
    have rSt1 : d1.data.regs regSt = c0.data.regs regSt := (hro regSt).trans (hd0_keep regSt)
    have rOut1 : d1.data.regs regOut = c0.data.regs regHp + 4 := (hro regOut).trans hd0_Out
    have rC1 : d1.data.regs rC = c0.data.regs regHp + 4 := (hro rC).trans hd0_C
    have hS1 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) fig8SerShiftPre o
      (Pre := fun c => c = c0) (B := fun _ => B₀) hShift
      (fun c ec => by
        subst c
        have hf4 : Fits w (c0.data.regs regHp + 4) := fits_mono hFit (by omega)
        have hf3 : Fits w (c0.data.regs regHp + 3) := fits_mono hf4 (by omega)
        have hf2 : Fits w (c0.data.regs regHp + 2) := fits_mono hf4 (by omega)
        have hf1 : Fits w (c0.data.regs regHp + 1) := fits_mono hf4 (by omega)
        simp only [regHp] at hf1 hf2 hf3 hf4
        simp [fig8SerShiftPre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, regHp, regOut, regC, rT, h1fit, hf1, hf2, hf3, hf4])
      (fun _ _ => by simp [fig8SerShiftPre, InstrsTouchedBelow, InstrTouchedBelow])) fig8SerShiftPre_length).mono
      (Q' := fun _ c' => c' = d0) (fun _ e => e) (fun c _ ec _ => by subst c; rfl) (fun _ _ _ => le_rfl) le_rfl
    have hS2 := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w regX regQ) (o + 6)
      (Pre := fun _ => True) (B := fun _ => B₀) hbP (fun d _ => nwSerPre_safe hw regX regQ d)
      (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])) (nwSerPre_length w regX regQ)).mono
      (Q' := fun d d' => d' = execs (nwSerPre w regX regQ) d) (fun _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) le_rfl
    obtain ⟨gMid, hMid⟩ := hS0.detBT (spec := spec) M p (o + 11) HB (c0.data.regs regHp) (c0.data.regs regX) v [] hbS
    have h12 := DetBT.len_eq (detBT_seq hS1 hS2 (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (rfl : 6 + 5 = 11)
    have h123 := detBT_seq h12 hMid
      (fun c _ ec _ => by
        subst c
        have hW0 : WordsAt d1.data.mem (d1.data.regs rC) (packBits w []) := fun _ hk => by
          have h0 : wordsFor w 0 = 0 := by simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
          have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk; simp [h0] at hk'
        exact ⟨⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1, List.length_nil]; exact fits_mono hFit (by omega)⟩,
          rR1.trans (hd0_keep regX), by rw [rC1]; omega, trivial, by dsimp only [navFrom]; rw [m1, hd0_mem]; exact hR⟩,
          rHp1, rC1 ▸ le_rfl⟩)
      (fun _ _ _ => le_rfl) (fun c _ ec _ => by subst c; rw [rC1, List.length_nil, Nat.zero_add, hB₀]; omega)
    refine ⟨_, h123.mono (fun _ e => e) (fun c _ ec ⟨_, hq⟩ => ?_) (fun _ _ _ => le_rfl)
      (by simp [fig8SerShiftPre, nwSerPre]; omega)⟩
    subst c; set c2 := gMid d1
    have rOut2 : c2.data.regs regOut = c0.data.regs regHp + 4 := (keep8 hq.2.2 regOut).trans rOut1
    have rHp2 : c2.data.regs regHp = c0.data.regs regHp := (keep8 hq.2.2 regHp).trans rHp1
    have rFp2 : c2.data.regs regFp = c0.data.regs regFp := (keep8 hq.2.2 regFp).trans rFp1
    have rSt2 : c2.data.regs regSt = c0.data.regs regSt := (keep8 hq.2.2 regSt).trans rSt1
    have rLen2 : c2.data.regs regLen = (S0.bits v).length := by rw [regLen_eq_regQ, hq.1, List.nil_append]
    intro _
    refine ⟨⟨?_, by rw [rOut2, rLen2]; exact fits_mono hFit (by omega), by rw [rLen2]; omega, rHp2, rFp2, rSt2,
      fun a ha => by have hm := hq.2.1 a (Or.inl ha); rw [hm, List.nil_append, m1, hd0_mem, rC1, writeWords_below _ _ _ (by omega)]⟩,
      by rw [rOut2, rLen2]; omega⟩
    simp only [haltOut]; rw [rOut2, rLen2]
    have hcongr : unpackWords w c2.data.mem (c0.data.regs regHp + 4) (S0.bits v).length =
        unpackWords w (writeWords c0.data.mem (c0.data.regs regHp + 4) (packBits w (S0.bits v))) (c0.data.regs regHp + 4) (S0.bits v).length := by
      unfold unpackWords; congr 2; funext i
      have hm := hq.2.1 (c0.data.regs regHp + 4 + i) (Or.inr (by rw [rC1]; omega))
      rw [List.nil_append, m1, hd0_mem, rC1] at hm; exact congrArg (wordBits w) hm
    rw [hcongr]; exact unpackWords_writeWords_packBits hw c0.data.mem (c0.data.regs regHp + 4) (S0.bits v)
  exact ⟨tS / 2, tS / 2, by omega,
    fun v hv => let ⟨g, hg⟩ := hMain v hv; ⟨g, block_mono hg.toDetB (fun _ _ h => h) (fun _ _ _ _ _ ⟨_, hq⟩ => hq) le_rfl⟩,
    fun v hv => (hMain v hv).choose_spec.toBlockTouched⟩

/-- **`192 * n`-slope `SerNatOKPOutT` for `fig8SmRSerCode` under `Fig8ROutBound`.** -/
theorem fig8SmRSerCode_serNatOKPT_outBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w n q : ℕ} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : ℕ}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (hOut : ∀ r, P r → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
    (htS : fig8StepTS ℓ w n q ≤ tS) (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKPOutT (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  serNatOKPT_of_nwTSer4Code (spec := spec) hw (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w) (fig8SmRTSer_t w)
    (fun r hr => by
      have hb := (hOut r hr).tSerBound_le.trans htS
      rcases r with ct? | (rr? | st?)
      · have := fig8SmRTSer_time_le_arm0 (ℓ := ℓ) (Pt := Pt) w ct?; dsimp only [fig8SmRTSerBound] at hb; omega
      · have := fig8SmRTSer_time_le_arm1 (ℓ := ℓ) (Pt := Pt) w rr?; dsimp only [fig8SmRTSerBound] at hb; omega
      · have := fig8SmRTSer_time_le (ℓ := ℓ) (Pt := Pt) w (.inr (.inr st?)); dsimp only [fig8SmRTSerBound] at hb; omega) hc

private theorem serNatHaltOutT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS HB Hm tS B : Nat} (hB : Hm + tS ≤ B)
    {St : Ty S} {Pser : St.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → St.denote → Prop} (hExtra : ∀ c, Extra c → Extra (execs serPreCode c))
    (hpre : BlockAt p o serPreCode)
    (hser : SerNatOKPOutT (spec := spec) w M enc p (o + 2) lS HB Hm tS St Pser Extra Out) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (2 + lS)
        (fun c => ∃ u, Pser u ∧ Repr w enc HB (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
          HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (2 + lS)
        (fun c => ∃ u, Pser u ∧ Repr w enc HB (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
          HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
        (fun _ => B) := by
  obtain ⟨tS', hw', hsum, hser_sp, hser_tch⟩ := hser
  let PreV : { u : St.denote // Pser u } → RAMCfg numRegs → Prop := fun up c =>
    Repr w enc HB (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c
  obtain ⟨gH, hgH⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p)
      (V := { u : St.denote // Pser u }) (o := o) (len := 2 + lS) (t := 2 + tS') (Pre := PreV)
      (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      (fun ⟨u, huP⟩ => by
        obtain ⟨_, hS⟩ := hser_sp u huP
        have h1 : BlockSpec (spec := spec) w M p o 2 (PreV ⟨u, huP⟩)
            (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
          block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
            (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
        have h12 := Compile.Templates.Common.det_seq h1 hS (by
          rintro c - ⟨hr, hb, hH, hF, hEx⟩ - -; obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
          exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3], by rw [e3]; exact hb, by rw [e3]; exact hH, hF, hExtra c hEx⟩)
        exact ⟨_, block_mono h12 (fun _ _ h => h) (fun c _ _ ⟨_, _, hH, _, _⟩ _ ⟨_, _, _, hOutLe⟩ => by
          rw [(serPreCode_exec c).2.2.1] at hOutLe; omega) le_rfl⟩)
  have hS1 : BlockSpec (spec := spec) w M p o 2 (fun c => ∃ up : { u : St.denote // Pser u }, PreV up c)
      (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
    block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
      (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 2 (fun c => ∃ up : { u : St.denote // Pser u }, PreV up c) (fun _ => B) :=
    (simple_blockExitsTouched serPreCode hpre rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) lS
      (fun d => ∃ u, Pser u ∧ SerNatPre w enc HB Hm tS St u Extra d) (fun _ => B) := by
    intro T' d c' hpc ⟨u, huP, hpreU⟩ hm
    obtain ⟨_, hSu⟩ := hser_sp u huP
    obtain ⟨hpc', ht⟩ := blockExitsTouched_of_blockSpec hSu
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hSu (hser_tch u huP) hpc₁ hpreB hc₂) T' d c' hpc hpreU hm
    exact ⟨hpc', ht.mono (show d.data.regs regHp + tS ≤ B by have := hpreU.2.2.2.2.1; omega)⟩
  have hT12 := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨⟨u, huP⟩, hr, hb, hH, hF, hEx⟩ _ h'; rw [h']
    obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
    exact ⟨⟨u, huP, by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3],
      by rw [e3]; exact hb, by rw [e3]; exact hH, hF, hExtra c hEx⟩, le_rfl⟩)).toBlockTouched
  exact ⟨2 + tS', gH,
    block_mono hgH (fun _ _ ⟨u, huP, hp⟩ => ⟨⟨u, huP⟩, hp⟩) (fun _ _ _ ⟨u, huP, hp⟩ _ hpost => hpost ⟨u, huP⟩ hp) le_rfl,
    hT12.mono (fun _ _ ⟨u, huP, hp⟩ => ⟨⟨u, huP⟩, hp⟩) (fun _ _ _ => le_rfl)⟩

private theorem nativeRC_handle_touched_lt_out {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
    {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel : ℕ)
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B) (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.handle)) (hΔ : cc.tD + (B_mul * R.handle.cost + xS) ≤ Δ)
    {n : ℕ} (hn : n < qFuel) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (nativeRC E EC R cc FB HB dst xI xS xF).step
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) (B_mul * R.handle.cost + xS) snap bs R.handle (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0 (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop} {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPOutT (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) 0 (Hmax HB Δ qFuel) cc.tS Cd.R Pser Extra Out)
    {XS : Env [R.σ, Cd.Q] → ℕ} (hXS : XS (.cons s (.cons q .nil)) ≤ xS)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
    (hfits : compFitsW w enc Ans R.handle (.cons s (.cons q .nil))) (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M
          (compileRedB B_mul w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).handleP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro outBits c_end hmem
  change some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
    (ramRunPhase (spec := W_chal) w M (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) fuel snap bs) at hmem
  apply touched_wireIso_sess e ansW ?_ hmem
  intro out' c' hmem'
  obtain ⟨hlB, time, htime, hok⟩ :=
    compilePhase_compOKGHT_of_genOKCHT_sess (nativeRC E EC R cc FB HB dst xI xS xF).step hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  have hk1 : (qFuel - (n + 1) + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  set Hm := Hmax HB Δ qFuel; set lB := compLen E EC R.handle; set tB := B_mul * R.handle.cost + xS
  set pc := handlePCN cc FB dst (compReq E EC R.handle) xS lB Cd.Q Cd.R with hpcDef
  set Pprog := phaseProg pc (compileComp w E EC R.handle [0, 1] dst pc.pre.length) with hPdef
  have hPeq : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle = Pprog := rfl
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono hWH (by omega)
  have h0 : BlockAt Pprog 0 (cc.des Cd.Q 0 ++ (stStoreCode FB ++ (compileComp w E EC R.handle [0, 1] dst pc.pre.length ++
      (pairLoadCode dst ++ (serPreCode ++ (cc.ser Cd.R (cc.desLen Cd.Q + 5 + lB + 7 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, handlePCN, List.append_assoc]; exact blockAt_whole _
  have hpl : pc.pre.length = cc.desLen Cd.Q + 5 := by simp [hpcDef, handlePCN, cc.des_length, stStoreCode]
  have hsl : pc.suf.length = 7 + (2 + cc.serLen Cd.R) := by simp [hpcDef, handlePCN, cc.ser_length, pairLoadCode, serPreCode]; omega
  have h1 := blockAt_cons_right h0 (o' := cc.desLen Cd.Q) (by simp [cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := cc.desLen Cd.Q + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := cc.desLen Cd.Q + 5 + lB)
    (by have := hlB; simp only [nativeRC, handlePCN, cc.des_length, stStoreCode, List.length_append, List.length_cons, List.length_nil] at this; rw [hpl, this])
  have h4 := blockAt_cons_right h3 (o' := cc.desLen Cd.Q + 5 + lB + 7) (by simp [pairLoadCode])
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltOutT_spec (B := B) hB hExtra_pre h4.left
    (by rw [← hPeq]; simpa [Nat.add_assoc] using hser)
  have htB : time (.cons s (.cons q .nil)) ≤ tB := (htime _).trans (Nat.add_le_add_left hXS _)
  have hΔ' : snap.data.regs regHp + cc.tD + tB ≤ Hm := by change snap.data.regs regHp + cc.tD + tB ≤ HB + (qFuel + 2) * Δ; omega
  exact desSerOKG_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (B := B) hlB hDS htB hfits hok
    (fun _ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Cd.Q q (c₁.data.mem (FB + 1))) (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega)); rw [hload0, Option.some.injEq] at hload; subst hload
      have hDpre : DesPre w HB cc.tD bs (loadCfg w snap bs) :=
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hHp1, fits_mono hWH (by show snap.data.regs regHp + cc.tD ≤ Hm + cc.tS; omega)⟩
      exact desStore_prefix_spec_touched (Hm := Hm) (B := B) hpl rfl hDes h1.left (fits_mono hFm (by omega)) (by omega) hq hDpre hΔ' (by omega))
    (by
      change Compile.Touched.NativePhase.SufSpec M Pprog (pc.pre.length + lB) pc.suf.length B pc.ptr _ _
      rw [hpl]
      refine glue_suf_spec_touched hsl (pairLoadCode dst) rfl (pairLoadCode_isSimpleAll dst) h3.left
        (PreL := fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
          Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) ∧ HB ≤ c.data.regs regHp ∧
          ∃ v : (Ty.prod Cd.R R.σ).denote, Pser v.1 ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Cd.R R.σ) v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + cc.tS))
        (fun c ⟨hd1, hd2, hdB, hqR, hHB', v, hvP, hr, hhp, hF⟩ => by
          have hpb := repr_prod_bounds hr; obtain ⟨e1, _, e3, _, e5⟩ := pairLoadCode_exec dst c
          exact ⟨pairLoadCode_safe w dst c hd1 (fits_mono hF (by omega)) (fits_mono hF (by omega)),
            pairLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
            ⟨v.1, hvP, by rw [e1, e3, e5]; exact hpb.2.2.2.1, Nat.zero_le _, by rw [e3]; exact hhp, hF, hExtra_load c hqR hHB'⟩⟩) hH_sp hH_tch)
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem := fun a _ ha2 =>
        d5 a ha2 (Or.inr (by dsimp only [nativeRC, handlePCN] at hfp ⊢; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by dsimp only [nativeRC, handlePCN] at hfp ⊢; omega))
      exact ⟨fits_mono hFm (by omega), by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB,
        by rw [hFB1_eq]; exact Repr_transfer w enc hag d2 Cd.Q q _ hq1, by omega, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel hmem'

/-! ### 2b.5 Closed `DesOKT` & `SerNatOKPT` for `fig8SmCodecCode` and `dynFig8SmCodecCode` -/

theorem phaseDesCode_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧ 4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T) (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb T t In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  change BlockAt p (o + 3) _ at hrest
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 4) _ at hdes
  have hFNT : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) (sLayPtDesLen w hw t (adm_noTbl t ha))
      hb regC regQ regT regX (· = regSt) t (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w) In :=
    ndes_desFOKNT' (sLayPt ℓ Pt t (adm_noTbl t ha)) (sLayPt_layW w t (adm_noTbl t ha)) hw M p
      (o + 4) hb regC regQ regT regX (· = regSt) In nwRegs_regC_regQ regX_ne_regHp keep_regSt
      (fun bs v hv => let ⟨hbs, hvf, _⟩ := hIn bs v hv; ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hdes
  have hF := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hFNT (by decide)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) = 4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using
    desOKT_of_desFOKT (spec := spec) (T := T) hpro hF rfl hT3 (fun bs v hv => by have := (hIn bs v hv).2.2; omega)

theorem phaseDesCode_bool_desOKT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : Nat) (hT : w + 72 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw .bool trivial o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw .bool trivial)
      hb T .bool (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOKT (spec := spec) hw hPt .bool rfl M p o hb T _
    (fun bs v hbs => by
      subst hbs; rw [encode_bool_length v]
      exact ⟨(sLayPt_layEnc .bool trivial v).symm, trivial, by change 4 + ((25 + 1) * (1 + 1) + w + 16) ≤ T; omega⟩)
    (by omega) hc

theorem spk_assocSumVal_eq {α β γ : Type} (x : (α ⊕ β) ⊕ γ) :
    SpkSessCodec.assocSumVal x = assocSumVal x := by
  rcases x with (a | b) | c <;> rfl

private theorem assoc5Val_eq_s34 {α0 α1 α2 α3 α4 : Type} (x : ((((α0 ⊕ α1) ⊕ α2) ⊕ α3) ⊕ α4)) :
    assocSumVal (assocSumVal (assocSumVal x)) = assoc5Val x := by
  rcases x with (((q0 | q1) | q2) | q3) | q4 <;> rfl

theorem fig8SmCodecCode_step_desOKT65 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : Nat} (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb tD tS : Nat) (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQ : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      Fits w (BitCodec.encode t).length ∧ 67 * (BitCodec.encode t).length + w + 2098 ≤ tD)
    (htD3 : 3 ≤ tD)
    (hc : BlockAt p o ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).des (fig8SmCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS).desLen (fig8SmCodec ℓ Pt).Q) hb tD
      (fig8SmCodec ℓ Pt).Q
      (fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t) := by
  let ha := fig8SmQL_adm (ℓ := ℓ) (Pt := Pt); let lD := sLayPtDesLen w hw (fig8SmQL ℓ Pt) (adm_noTbl _ ha)
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3); change BlockAt p (o + 3) _ at hrest1
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1); change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw (fig8SmQL ℓ Pt) (adm_noTbl _ ha) (o + 4))
  obtain ⟨ha1, ha23⟩ := blockAt_app haAll (assocSumCode_length _); obtain ⟨ha2, ha3⟩ := blockAt_app ha23 (assocSumCode_length _)
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0
    (sLayPt_desFOKNT_st65 (spec := spec) hw hPt (fig8SmQL ℓ Pt) ha rfl M p (o + 4) hb hdes) (by decide)
  let In0 : List Bool → (fig8SmQL ℓ Pt).denote → Prop := fun bs v =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fig8SmQL ℓ Pt) (adm_noTbl _ ha)) v ∧ ValFitsW w (aEnc ℓ Pt) (fig8SmQL ℓ Pt) v
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1 (fun _ _ ⟨v0, h0, he⟩ => ⟨v0, h0, (spk_assocSumVal_eq v0).trans he⟩)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2 (fun _ _ ⟨v1, h1, he⟩ => ⟨v1, h1, (spk_assocSumVal_eq v1).trans he⟩)
  have hF3 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 78)
    (In' := fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t)
    (by omega) (by omega) hF2 ha3 (fun bs _ ⟨t, hqt, hbs, hvR⟩ => by
      obtain ⟨hnf, hfit, _⟩ := hQ t hqt; have hlay := (fig8SmQL_layEnc (ℓ := ℓ) (Pt := Pt) t).symm
      refine ⟨assocSumVal (assocSumVal (fig8SmQLOfQ t)), ⟨assocSumVal (fig8SmQLOfQ t), ⟨fig8SmQLOfQ t,
        ⟨hbs.trans hlay, valFitsW_of_natLeavesFit_and_len (fig8SmQL ℓ Pt) (adm_noTbl _ ha) (fig8SmQLOfQ t)
          (natLeavesFit_fig8SmQLOfQ t hnf) (by rwa [← hlay])⟩, rfl⟩, rfl⟩, ?_⟩
      rw [spk_assocSumVal_eq, assoc5Val_eq_s34, hvR, assoc5Val_fig8SmQLOfQ])
  simpa only [fig8SmCodecCode, Fig8PhaseCodecs.fig8SmDesLen, fig8SmQDesLen, phaseDesAssoc5Len,
      show 3 + (1 + lD + 78) = 4 + lD + 78 by omega] using
    desOKT_of_desFOKT (spec := spec) (T := tD) hpro hF3 rfl htD3 (fun bs _ ⟨t, hqt, hbs, _⟩ => by
      have hC := fig8SmQL_layConst65_le (ℓ := ℓ) (Pt := Pt); obtain ⟨_, _, htBound⟩ := hQ t hqt
      dsimp only [ndesTD65]; rw [hbs]; omega)

theorem fig8SmSer_unit_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat} {P : Unit → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 20 ≤ tS) (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .unit)
      HB Hmax tS .unit P Extra (fun bs v => bs = BitCodec.encode v) :=
  serNatOKPT_of_flatSer (spec := spec) (Extra := Extra) hw .unit rfl
    (fun () _ => by change 2 * (5 + (48 * 0 + 0) + 5) ≤ tS; omega) hc

theorem fig8SmSer_bool_serNatOKPT {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat} {P : Bool → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : 142 ≤ tS) (hc : BlockAt p o (fig8SmSer (ℓ := ℓ) (Pt := Pt) w .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .bool)
      HB Hmax tS .bool P Extra (fun bs v => bs = BitCodec.encode v) :=
  serNatOKPT_of_flatSer (spec := spec) (Extra := Extra) hw .bool rfl
    (fun v _ => by
      have hc0 : flatTimeConst (Ty.bool (S := atomicSig ℓ Pt)) [] = 13 := rfl
      have hl1 : (((Ty.bool (S := atomicSig ℓ Pt)).bitCodec trivial).encode v).length = 1 := by cases v <;> rfl
      rw [hc0, hl1]; omega) hc

/-! ### 2b.6 Concrete 0-Open-Hypothesis Slice `s3` (`Fig8`) 3-Phase Closers -/

theorem shortAnsAt_le_sessWireAnsA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    ∀ {ιC : Type} {W_chal : OracleSpec ιC}
      [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
      (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ)
      (g : J_re.Tag) (cap : ℕ), (∀ x, ansW (e.toQ ⟨g, x⟩) ≤ cap) →
      ∀ x y, ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x⟩ y →
        sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hI cap g x y := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro ιC W_chal _ _ e ansW g cap hCap x y hS
  have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hSplitW hI g x y
  unfold ShortAnsAt at hS
  change (BR.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤ (BR.domCodec.encode ⟨g, x⟩).length + ansW (e.toQ ⟨g, x⟩) at hS
  rw [show BR.pairCodec.encode ⟨⟨g, x⟩, y⟩ = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).pairCodec.encode ⟨⟨g, x⟩, y⟩ from rfl,
    show BR.domCodec.encode ⟨g, x⟩ = (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).domCodec.encode ⟨g, x⟩ from rfl,
    hsp, List.length_append] at hS
  exact (Nat.le_of_add_le_add_left hS).trans (hCap x)

theorem inOK_of_len_le_34 {w HB n : ℕ} (hw : 0 < w) {bs : List Bool}
    (hlen : bs.length ≤ n) (hFitN : Fits w n) (hHB : n + 1 ≤ HB) : InOK w HB bs := by
  have hp : (packBits w bs).length ≤ n := (packBits_length hw bs).le.trans ((wordsFor_le_self w bs.length).trans hlen)
  exact ⟨fits_mono hFitN hlen, by omega⟩

alias desSerOK_nativeRC_init_34 := SessionTouchedSlices.desSerOK_nativeRC_init
alias desSerOKG_nativeRC_handle_34 := SessionTouchedSlices.desSerOKG_nativeRC_handle
alias desSerOKG_nativeRC_finish_34 := SessionTouchedSlices.desSerOKG_nativeRC_finish

structure Fig8InitDesSpec (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (cc : CodecCode (atomicSig ℓ Pt))
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote] : Prop where
  desOKT :
    ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ),
      BlockAt p o (cc.des rIn o) →
      DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (cc.desLen rIn) hb cc.tD rIn
        (fun bs v => bs = BitCodec.encode v)
  enc_len_le : ∀ x : rIn.denote, (BitCodec.encode x).length ≤ 512

theorem fig8InitDesSpec_dynInUnit {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (htD : w + 2 ^ 25 ≤ tD) :
    Fig8InitDesSpec ℓ Pt w hw0 (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) (dynInTy .unit) where
  desOKT M p o hb hc :=
    phaseDesCode_desOKT (spec := _) hw0 hPt (dynInTy .unit) rfl M p o hb tD _
      (fun bs ⟨(idA, idB), u⟩ hbs => by
        cases u; subst hbs
        have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
          rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
        have hidFit (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
          have hp := encode_idKeyPair_length (k, k); rw [encode_pair_length] at hp
          unfold dynIdsBitLen at hp
          rw [show (aEnc ℓ Pt .idKey k).length = 256 by change (BitCodec.encode k).length = 256; omega]
          exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
        refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ((idA, idB), ())).symm,
          ⟨⟨hidFit idA, hidFit idB⟩, trivial⟩, ?_⟩
        rw [hlen]
        have hk : layK (sLayPt ℓ Pt (dynInTy .unit) (adm_noTbl _ rfl)) ≤ 400 := by
          simp [dynInTy, sLayPt, Native.SessLayPt.aFramePt, Option.getD, layK, Frame.size]
        dsimp only [ndesTD]; nlinarith) (by omega) hc
  enc_len_le := by
    rintro ⟨⟨_, _⟩, ⟨⟩⟩; rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; decide

theorem transducer_progs_eq_of_eq {T₁ T₂ : OracleRAMTransducer} (h : T₁ = T₂) :
    HEq T₁.initP T₂.initP ∧ HEq T₁.handleP T₂.handleP ∧ HEq T₁.finishP T₂.finishP := by
  subst h; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem mkTransducer_progs_eq_s34 {i₁ h₁ f₁ i₂ h₂ f₂ : RAMProgram numRegs}
    {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h : ({ r := numRegs, initP := i₁, handleP := h₁, finishP := f₁, tInit := ti₁, tStep := ts₁, tFin := tf₁ } : OracleRAMTransducer) =
          { r := numRegs, initP := i₂, handleP := h₂, finishP := f₂, tInit := ti₂, tStep := ts₂, tFin := tf₂ }) :
    i₁ = i₂ ∧ h₁ = h₂ ∧ f₁ = f₂ := by injection h with _ hi hh hf; exact ⟨hi, hh, hf⟩

private theorem exprOps_mono_34 {S : Sig} {O : Ops S} {P Q : O.Op → Prop}
    (hPQ : ∀ o, P o → Q o) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : ExprOps P e) : ExprOps Q e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hPQ o h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

theorem compOps_mono_34 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (h : CompOps P cm) : CompOps Q cm := by
  induction cm with
  | ret e | sample _ e | query _ e => exact exprOps_mono_34 hPQ e h
  | bind _ _ ihc ihk => exact ⟨ihc h.1, ihk h.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd => exact ⟨exprOps_mono_34 hPQ b h.1, ihc h.2.1, ihd h.2.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact ⟨exprOps_mono_34 hPQ e h.1, ih h.2⟩
  | consumeFirstM _ l _ mk ih => exact ⟨exprOps_mono_34 hPQ l h.1, ih h.2.1, exprOps_mono_34 hPQ mk h.2.2⟩
  | foldM _ l z _ ih => exact ⟨exprOps_mono_34 hPQ l h.1, exprOps_mono_34 hPQ z h.2.1, ih h.2.2⟩

abbrev Fig8CCEq {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (cc : CodecCode (atomicSig ℓ Pt)) (qTy : Ty (atomicSig ℓ Pt))
    (qDesCode : ℕ → List (RAMInstr numRegs)) (qDesLen : ℕ) : Prop :=
  cc.tD = tD ∧ cc.tS = tS ∧
    cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
    cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
    cc.des qTy = qDesCode ∧ cc.desLen qTy = qDesLen ∧
    cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧ cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w

abbrev Fig8PhasesHaltStepBody {ℓ w q tD FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    [BitCodec (Σ t : G.Domain, G.Range t)] [OracleRangeCodec G]
    {gc : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) G gc rIn .unit .bool .bool)
    (x : rIn.denote) (Q_in : G.Domain → Prop) (Out : G.Domain → gc.R.denote → Prop)
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] : Prop :=
  let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let J_re := reSampI J f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  letI := BR.domCodec; letI := BR.pairCodec
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC := sessBaseExtCodeC w hw0 qc; let EC_re := reSampEC f EC
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let R_re := reSampR f RL; let rc := nativeRC E EC RL cc FB HB dst xI xS xF
  let p_red : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I := mkSessRedParams w hw0 qc rc
  ∀ (Ans : AnsPred J_re) (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ),
    ShortAnsNonemptyAt W_chal ansW →
    ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) (fun g => sessFlatTag g = true) w
      RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
    LayoutOK FB HB dst (compReq E EC_re R_re.init) →
    LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
    LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
    tD + (35 * R_re.init.cost + xI) ≤ Δ → tD + (35 * R_re.handle.cost + xS) ≤ Δ →
    tD + (35 * R_re.finish.cost + xF) ≤ Δ →
    ∀ (Reach : ℕ → R_re.σ.denote → Prop)
      (XI : Env [rIn] → ℕ) (_hXI : CompXB Ans E EC_re R_re.init XI) (_hXI_le : XI (.cons x .nil) ≤ xI)
      (XS : Env [R_re.σ, gc.Q] → ℕ) (_hXS : CompXB Ans E EC_re R_re.handle XS)
      (_hXS_le : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        XS (.cons s (.cons (gc.qenc t) .nil)) ≤ xS)
      (XF : Env [R_re.σ, .bool] → ℕ) (_hXF : CompXB Ans E EC_re R_re.finish XF)
      (_hXF_le : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (gc.qenc t) .nil))), Out t v.1) →
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (gc.qenc t) .nil))) →
    (∀ k s b, k ≤ q → Reach k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
    ∀ {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
      {PostInit : List Bool → R_re.σ.denote → Prop}
      {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop}
      {PostFin : List Bool → R_re.σ.denote → List Bool → Prop},
    RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none (compileFig8Adv w p_red R₀).initP
      tInit qInit ansW
      (fun out snap => ∃ s, PostInit out s ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
    (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s)
        {bs : List Bool} (_hq : ∃ t : G.Domain, Q_in t ∧ bs = BitCodec.encode t),
      RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none (compileFig8Adv w p_red R₀).handleP
        tHandle qHandle ansW
        (fun out snap' => ∃ s', PostStep bs out s s' ∧
          (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs) →
    (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (_hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s)
        {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
      RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none (compileFig8Adv w p_red R₀).finishP
        tFinish qFinish ansW (fun out _ => PostFin bs s out) snap bs) →
    let InvT := fun k snap s =>
      (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B
    RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).initP
      tInit qInit bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap => ∃ s, PostInit out s ∧ InvT q snap s)
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
    (∀ {k : ℕ} (_hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (_hinvT : InvT (k + 1) snap s)
        {bs : List Bool} (_hq : ∃ t : G.Domain, Q_in t ∧ bs = BitCodec.encode t),
      RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).handleP
        tHandle qHandle bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
        (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT k snap' s') snap bs) ∧
    (∀ {k : ℕ} (_hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
        (_hinvT : InvT k snap s) {bs : List Bool} (_hb : ∃ b : Bool, bs = BitCodec.encode b),
      RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).finishP
        tFinish qFinish bankSize ansW (fun s => ∀ a ∈ s, a < bankSize)
        (fun out _ => PostFin bs s out) snap bs)

/-- **Shared 3-phase `< B` & `RAMPhaseHaltsStepAt` closer for Fig8/OuterDF (`Fig8G` & `Fig8DFG`)**. -/
theorem fig8Sm_phases_haltStep_of_ext_gen {ℓ w n q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    [BitCodec (Σ t : G.Domain, G.Range t)] [OracleRangeCodec G]
    {gc : GameCodec (atomicSig ℓ Pt) G}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt)) (qDesCode : ℕ → List (RAMInstr numRegs)) (qDesLen : ℕ)
    (hccEq : Fig8CCEq (tD := tD) (tS := tS) (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)
      cc gc.Q qDesCode qDesLen)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) G gc rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote) (Q_in : G.Domain → Prop)
    (hQin : ∀ t, Q_in t → (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (hHB512 : 513 ≤ HB) (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ q + tS))
    (Out : G.Domain → gc.R.denote → Prop) (rBits : gc.R.denote → List Bool)
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    (∀ p, BlockAt p 0 (qDesCode 0) →
      DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt) p 0 qDesLen HB cc.tD gc.Q
        (fun bs' vR => ∃ t' : G.Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = gc.qenc t')) →
    (∀ (t : G.Domain) (hb0 : ℕ) (P_pre : RAMCfg numRegs → Prop) p o,
      BlockAt p o (cc.ser gc.R o) →
      SerNatOKPOutT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt) p o (cc.serLen gc.R)
        hb0 (Hmax HB Δ q) cc.tS gc.R (Out t) P_pre (fun bs' r => bs' = rBits r)) →
    (∀ t r, Out t r → (gameOf G).decR t (rBits r) = gc.rdec t r) →
    Fig8PhasesHaltStepBody (q := q) (tD := tD) (FB := FB) (HB := HB) (dst := dst)
      (xI := xI) (xS := xS) (xF := xF) (Δ := Δ) (B := B) (bankSize := bankSize) (W_chal := W_chal)
      hWin hI cc qc R₀ x Q_in Out := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro hStepDes hStepSer hDecR
  unfold Fig8PhasesHaltStepBody
  intro hw0' f' J J_re' BR'; let _ := BR'.domCodec; let _ := BR'.pairCodec
  intro E EC EC_re RL R_re rc p_red Ans e ansW hNE hEC hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM hFitsI hFitsS hFitsF
    tInit tHandle tFinish qInit qHandle qFinish PostInit PostStep PostFin hInitH hStepH hFinH InvT
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hdesQ, hdesLenQ, hserEq, hserLenEq⟩ := hccEq
  have hrcEq : rc = nativeRC E EC_re R_re cc FB HB dst xI xS xF :=
    (OuterDFNativeKitPhase.nativeRC_reSampR f E EC RL cc FB HB dst xI xS xF).symm
  have hTeq : compileFig8Adv w p_red R₀ =
      compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF) :=
    (compileRedB_reSampR f 35 w E EC RL rc).symm.trans (congrArg _ hrcEq)
  have ⟨hInitEq, hStepEq, hFinEq⟩ :
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).initP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).initP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).handleP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).handleP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).finishP
        (compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)).finishP :=
    mkTransducer_progs_eq_s34 hTeq
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)
  have hROps0 := reSamp_liftFig8_redOps f hOps
  have hSubOp : ∀ o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op,
      sessPureOpB o → sessLiftOpPred (fun p => compMFOpB p = true) o := by
    rintro ((((p | _) | _) | _) | _) ho; exact ho; all_goals exact ho.elim
  have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hGenI := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXI
    (compOps_mono_34 hSubOp _ hROps0.1) hQFlat.init
  have hGenS := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXS
    (compOps_mono_34 hSubOp _ hROps0.2.1) hQFlat.handle
  have hGenF := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXF
    (compOps_mono_34 hSubOp _ hROps0.2.2) hQFlat.finish
  have htD_ge : w + 2200 ≤ tD := by dsimp only [fig8StepTD] at htD; omega
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hB' : Hmax HB Δ q + cc.tS ≤ B := htSEq ▸ hB
  have hdstB : FB + dst < B := by have : HB < B := by unfold Hmax at hB; omega
                                  have := hLI.2.2; omega
  refine nativeRC_phases_haltStep_of_raw_halts W_chal hw0 hNE hBank hInitH ?_ hStepH ?_ hFinH ?_
  · rw [hInitEq]
    have hInI := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x)
      (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)) hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none _ 1 HB
      (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlI := hGenI.1 [1] dst (1 + cc.desLen rIn + 5)
    have hblkSI := blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI; rw [hserEq] at hblkSI
    have hSerI : ∀ hb0, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        (1 + cc.desLen rIn + 5 + compLen E EC_re R_re.init + 7 + 2) (cc.serLen .unit) hb0
        (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True) (fun bs u => bs = BitCodec.encode u) :=
      fun _ => by rw [hserLenEq]; exact fig8SmSer_unit_serNatOKPT hw0 (by rw [htSEq]; omega) hblkSI
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI) hDesI.1
      (hSerI HB).toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    exact fun _ _ => nativeRC_init_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB'
      hWH' hLI (htDEq ▸ hΔI) hDSI hInI rfl hDesI (fun _ _ => trivial) (hSerI 0) hXI_le hGenI
      hFitsI tInit hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨t, ht, hbs⟩; subst hbs; rw [hStepEq]
    have hInS := inOK_of_len_le_34 (HB := HB) (n := sessQueryMaxF8 ℓ n) hw0 (hQin t ht) hQMaxFit (by omega)
    have hblkDS := blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF; rw [hdesQ] at hblkDS
    have hDesS : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 (cc.desLen gc.Q) HB cc.tD gc.Q
        (fun bs' vR => ∃ t' : G.Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = gc.qenc t') := by
      rw [hdesLenQ]; exact hStepDes _ hblkDS
    have hlS := hGenS.1 [0, 1] dst (cc.desLen gc.Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    have hDSS := desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS
      (fun bs' vR => ∃ t' : G.Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = gc.qenc t')
      (gc.rdec t) ((gameOf G).decR t) (Out t) (fun bs' r => bs' = rBits r)
      hWH' hLS (htDEq ▸ hΔS) hDesS.1 k hk snap s hinv (BitCodec.encode t) (gc.qenc t) hInS
      ⟨t, ht, rfl, rfl⟩ (fun v hv => hOutM k t s hk ht hR v hv)
      (hStepSer t HB (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
        gc.Q (gc.qenc t) (c.data.mem (FB + 1))) _ _ hblkSS).toSerNatOKP
      (fun _ v hv hbs' => hbs' ▸ hDecR t v.1 (hOutM k t s hk ht hR v hv))
    exact fun _ _ => nativeRC_handle_touched_lt_out e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q
      hB' hWH' hLS (htDEq ▸ hΔS) hk ⟨hinv, htch⟩ hDSS hInS ⟨t, ht, rfl, rfl⟩ hDesS
      (fun _ _ => trivial) (fun _ _ _ => trivial) (fun v hv => hOutM k t s hk ht hR v hv)
      (hStepSer t 0 (fun _ => True) _ _ hblkSS) (hXS_le k t s hk ht hR) hGenS
      (hFitsS k t s hk ht hR) tHandle hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨b, hbs⟩; subst hbs; rw [hFinEq]
    have hInF := inOK_of_len_le_34 (HB := HB) (n := 1) hw0 (encode_bool_length b).le (fits_one hw0) (by omega)
    have hblkDF := blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF; rw [hdesB] at hblkDF
    have hDesF : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 (cc.desLen .bool) HB cc.tD .bool (fun bs' b' => bs' = BitCodec.encode b') := by
      rw [hdesLenB]
      exact phaseDesCode_bool_desOKT (spec := wireSpec J_re) hw0 hPt RAMMacros.none _ 0 HB cc.tD
        (by rw [htDEq]; omega) hblkDF
    have hlF := hGenF.1 [0, 1] dst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF; rw [hserEq] at hblkSF
    have hSerF : ∀ hb0, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2) (cc.serLen .bool) hb0
        (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) :=
      fun _ => by rw [hserLenEq]; exact fig8SmSer_bool_serNatOKPT hw0 (htSEq ▸ htS_min) hblkSF
    have hDSF := desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) (hSerF HB).toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    exact fun _ _ => nativeRC_finish_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB'
      hWH' hLF (htDEq ▸ hΔF) hk ⟨hinv, htch⟩ hDSF hInF rfl hDesF (fun _ _ => trivial) (hSerF 0)
      (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) tFinish hdstB

/-- **Generic core 3-phase `< B` & `RAMPhaseHaltsStepAt` closer for Slice `s3` (`Fig8G`)**. -/
theorem fig8Slice_phases_haltStep_of_ext {ℓ w n qep q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : Fig8CCEq (tD := tD) (tS := tS) (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc
      (fig8SmCodec ℓ Pt).Q
      (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))
      (fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1)))
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : rIn.denote) (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : fig8StepTS ℓ w n qep ≤ tS) (hHB512 : 513 ≤ HB) (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ q + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    Fig8PhasesHaltStepBody (q := q) (tD := tD) (FB := FB) (HB := HB) (dst := dst)
      (xI := xI) (xS := xS) (xF := xF) (Δ := Δ) (B := B) (bankSize := bankSize) (W_chal := W_chal)
      hWin hI cc qc R₀ x Q_in
      (fun t r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r) := by
  let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact fig8Sm_phases_haltStep_of_ext_gen (G := Fig8G Pt ℓ) (gc := fig8SmCodec ℓ Pt)
    hWin hPt hI cc (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0) (fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0)
    hccEq hrIn qc R₀ hOps x Q_in (fun t ht => (hQin t ht).2) hQMaxFit htD htS_min hHB512 hHBq hB hBank hWH
    (fun t r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n qep r)
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
    (fun p hblkDS => fig8SmCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none p 0 HB cc.tD
      cc.tS Q_in (fun t' ht' => by
        obtain ⟨hnf', hl'⟩ := hQin t' ht'
        refine ⟨hnf', fits_mono hQMaxFit hl', ?_⟩
        rw [hccEq.1]; dsimp only [fig8StepTD] at htD; have := Nat.mul_le_mul_left 67 hl'; omega)
      (by rw [hccEq.1]; dsimp only [fig8StepTD] at htD; omega) hblkDS)
    (fun t hb0 P_pre p o hblkSS => by
      have hserR : cc.ser (fig8SmCodec ℓ Pt).R = fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w := by
        rw [hccEq.2.2.2.2.2.2.1]; rfl
      have hserLenR : cc.serLen (fig8SmCodec ℓ Pt).R = fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w := by
        rw [hccEq.2.2.2.2.2.2.2]; rfl
      rw [hserR] at hblkSS; rw [hserLenR]
      exact fig8SmRSerCode_serNatOKPT_outBound hw0 (fun _ h => h.2) (hccEq.2.1 ▸ htS) hblkSS)
    (fun t r hr => fig8SmR_decR_eq_rdec hLaw w t r hr.1)

theorem dynFig8SmCodecCode_ccEq {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) :
    Fig8CCEq (tD := tD) (tS := tS) hw0 (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS)
      (fig8SmCodec ℓ Pt).Q (fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0)
      (fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SliceS3Fig8PhaseCodecs

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
