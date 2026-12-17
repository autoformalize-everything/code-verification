/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Total Clamped Query Codec & `RAMPhaseHaltsAt` Closure for `cliAdapterHop1PureSat` (`CliHop1QueryTotal`)

Untrusted proofs-only module supplying the total 7-tag query compiler codec `cliHop1QueryCodeTotal`
(`keyIndResp_desFOKNT_slope`, `ctlClampDesCode`, `rrClampDesCode`, `cliHop1QueryCodecSpecTotal`,
and `SimpleComp` re-export).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal

open OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMInstr RAMMacros
  RAMProgram RAMWordWindow ShortAnsAt ansBudgetSum natToBits packBits wordsFor)
open _root_.MainSecurity.BitCodec (encode)
open _root_.SignalPqxdh (Setup)
open _root_.CryptoGames.LibsignalSession (GhostState)
open _root_.CryptoGames.RFC7748 (X25519Pt)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA mprimAnsBudget)
open _root_.ReductionDsl (B BV512 Comp E2EAdapterTag E2ESessionTag FinT Iface Ops PB PU32 PlainT
  Sig Ty atomicPureOps atomicSig bundleT dhSecretsT drKeyT e2eSessionTargetIface hdrT keyIndRdec
  keyIndRT recvResultDec recvResultT)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC QueryCodeCanonOn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.Interface (Repr ValFitsW numRegs regFp regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB NoQ QFree noQ_of_block det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode_length_le rC rD rN
  rONE rR rSB rT rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (regC regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs storeSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT detBT_ite_false detBT_ite_true
  detBT_point detBT_seq detBT_straight)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT ndes_desFOKNT
  rdBit_instrsTouchedBelow_rC)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (PrimOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl (detBT_ite_bool_const
  detBT_rdNat_len_check layConstAll laySlopeAll ndesSlopeAllTD ndesSlopeAllTD_mono
  ndes_slopeAll_cost qfree_rdNat self_le_ndesSlopeAllTD sp_rdNat tagConstAll tagSlopeAll)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalPrimOKC queryPrimAll_stk_clamped)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1QueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (adapterCompileIfaceR adapterWireBijR
  adapterWireBijR_sigma_split cliHop1AnsPred cliHop1AnsPred_of_hop1HonestW cliHop1ShortAns
  cliHop1ShortAns_of_wireShortAns cliSessIdxSer cliSessIdxSer_bits cliSessIdxSer_len_le
  cliSessIdxSer_t hop1ActiveTag hop1WireShortAns lawful_adapterTarget_domain
  optNat_valFitsW_iff_encode_le sp_cliSessIdxSer x25519Pt_encode_len_256 x25519Pt_ptWidth_eq)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerS.ofNSerI
  NSerS.ofNSerI_t NSerST codeQueryNS compIdxFlatArm compIdxFlatArm_len_le desFOKNT_drop_fits
  e2eSessChalPrefix e2eSessDom_tyFlat encode_nat_length fits_iff_encode_nat_le flatTimeConst_le_B
  keyIndChalSer keyIndChalSer_bits keyIndChalSer_t keyIndChalSer_time_le keyIndRespChain
  keyIndRespDesCode keyIndRespDesCode_length keyIndRespDesLen keyIndRespDesLen_le keyIndRespLay
  keyIndRespLay_frameMax_le keyIndRespLay_layEnc keyIndRespLay_layOK keyIndRespLay_layW
  keyIndRespLay_valFitsW layKB layK_sLay_le ndesStaticLenB ndesStaticLen_sLayK_le
  ndes_len_eq_static noTblConstB noTblLenB nsersProd nwSerCodeS nwSerCodeS_length
  optBaseTailDesCode optBaseTailDesCode_length optBaseTailDesLen optBaseTailTD optBaseTailTD_mono
  optBaseTail_desFOKNT optRecvResult_layEnc optRecvResult_valFitsW primW_codeQueryNS ptWidth
  rrFitsW sLayKDesCode sLayKDesCode_length sLayKDesLen sLayK_desFOKNT sLayK_desFOKNT_of_fits
  sLayK_frameMax_le sidChalSer sidChalSer_bits sidChalSer_len_le sidChalSer_t sidChalSer_time_le
  sp_keyIndChalSer sp_ndes_all sp_nwCode sp_nwSerCodeS sp_optBaseTailDesCode sp_sidChalSer
  sp_zeroLenGuardBlk zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdBit rdNat rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesFOKN (bitsAt_norm div_le_wordsFor nwCode qfree_nwP)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size RdPre rdNatT)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (keep_regFp nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch nserBranch_len)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_rdBit)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserNat nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer_time_le flatTimeConst
  lawful_wireBij_domCodec regQ_ge13 sEnc_eq_aEnc tyFlat)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)

/-! ## §1. Tight `.ki` Slope Deserializer & Clamping Deserializers -/

section ClampedDeserializers

private theorem self_le_ndesTD_local {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w m : ℕ) :
    m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

private theorem qfree_sLayKDesCode {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw0 : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    QFree (sLayKDesCode ℓ kPt w Pt hw0 t h o) :=
  ((qfree_nwP w regC regQ).append ((ndes _ _ _ _ _).qfree _)).append (qfree_lit rfl)

private theorem sp_sLayKDesCode_total {ℓ kPt w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (h512 : 512 ≤ N) (hwN : w ≤ N) (hkPt : kPt ≤ N) (h8ℓ : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ N) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      SmallP N (sLayKDesCode ℓ kPt w Pt hw t h off) :=
  ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off,
    sp_nwCode _ regC regQ regX off (by omega) hwN hoff
      (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8)
        (le_trans (sLayK_frameMax_le ℓ kPt Pt t h) (max_le h512 (max_le hkPt h8ℓ)))
        (by unfold sLayKDesLen at hoff; omega))⟩

private theorem desFOKNT_of_detBT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs) (o len hb : ℕ)
    (t : Ty (atomicSig ℓ X25519Pt)) (tD : ℕ → ℕ)
    (P : List Bool → t.denote → Prop)
    (hNQ : NoQ p o (o + len))
    (hBT : ∀ pre bs v, P bs v →
      ∃ g, DetBT (spec := spec) w M p o len
        (DesFPreN w hb regC regQ regT (tD bs.length) pre bs) g
        (fun c c' =>
          Repr w (aEnc ℓ X25519Pt) hb (c'.data.regs regHp) c'.data.mem t v (c'.data.regs regX) ∧
          c.data.regs regHp ≤ c'.data.regs regHp ∧
          c'.data.regs regHp ≤ c.data.regs regHp + tD bs.length ∧
          (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
          c'.data.regs regFp = c.data.regs regFp)
        (tD bs.length) (fun c => c.data.regs regHp + tD bs.length)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ X25519Pt) p o len hb regC regQ regT regX
      (· = regFp) t tD P := by
  refine ⟨fun pre bs v hIn => ?_, fun pre bs v hIn => (hBT pre bs v hIn).choose_spec.toBlockTouched⟩
  obtain ⟨g, hg⟩ := hBT pre bs v hIn
  have hgD := hg.toDetB
  refine ⟨g, hgD.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨hpc, hpre⟩ ⟨hpc', rfl, hp1, hp2, hp3, hp4, hp5⟩
  exact ⟨hpc', hp1, hp2, hp3, hp4, DetB.queries hgD hNQ hpc hpre, fun i hi => hi ▸ hp5⟩

private theorem sLayK_desFOKNT_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ℓ w : ℕ} (hw0 : 0 < w) (M : RAMMacros) (p : RAMProgram numRegs) (oE hb : ℕ)
    (t : Ty (atomicSig ℓ X25519Pt)) (ht : adm ℓ X25519Pt t = true)
    (hbE : BlockAt p oE (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 t (adm_noTbl _ ht) oE))
    (pre bs : List Bool) (y : t.denote) (tD0 : ℕ) (c0 : RAMCfg numRegs)
    (hlay : bs = layEnc (aEnc ℓ X25519Pt) (sLay ℓ X25519Pt t (adm_noTbl _ ht)) y)
    (hvf : ValFitsW w (aEnc ℓ X25519Pt) t y)
    (hpre0 : DesFPreN w hb regC regQ regT tD0 pre bs c0)
    (htInLe : ndesTD (sLay ℓ X25519Pt t (adm_noTbl _ ht)) w bs.length ≤ tD0) :
    ∃ gD, DetBT (spec := spec) w M p oE
      (sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 t (adm_noTbl _ ht))
      (fun d => d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp ∧
        d.data.regs regC = c0.data.regs regC ∧ d.data.regs regT = c0.data.regs regT ∧
        d.data.regs regQ = c0.data.regs regQ)
      gD
      (fun _ c' =>
        Repr w (aEnc ℓ X25519Pt) hb (c'.data.regs regHp) c'.data.mem t y (c'.data.regs regX) ∧
        c0.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c0.data.regs regHp + tD0 ∧
        (∀ a, a < c0.data.regs regHp → c'.data.mem a = c0.data.mem a) ∧
        c'.data.regs regFp = c0.data.regs regFp)
      (ndesTD (sLay ℓ X25519Pt t (adm_noTbl _ ht)) w bs.length) (fun _ => c0.data.regs regHp + tD0) := by
  have hPt : ∀ pt : X25519Pt, (encode pt).length = ptWidth X25519Pt :=
    fun pt => (x25519Pt_encode_len_256 pt).trans x25519Pt_ptWidth_eq.symm
  have hDes := sLayK_desFOKNT (spec := spec) hw0 hPt t ht M p oE hb hbE
  obtain ⟨gD, hDB⟩ := hDes.1 pre bs y ⟨hlay, hvf⟩
  have hDBT0 := DetBT.of_detB_blockTouched (det_of hDB) (hDes.2 pre bs y ⟨hlay, hvf⟩)
  obtain ⟨hoff, hinL, hW, hin, hb0', hbhp, hfit⟩ := hpre0
  refine ⟨gD, hDBT0.mono
    (fun d ⟨hM, _, hHp, hC, hT, hQ⟩ =>
      ⟨hQ.trans hoff, hT.trans hinL, by rw [hM, hC]; exact hW, by rw [hC, hHp]; exact hin,
       hb0', by rw [hHp]; exact hbhp, by rw [hHp]; exact fits_mono hfit (by omega)⟩)
    (fun d _ ⟨hM, hFp, hHp, _, _, _⟩ ⟨hR, hle1, hle2, hmem, _, hkeep⟩ =>
      ⟨hR, by rw [← hHp]; exact hle1, by rw [hHp] at hle2; omega,
       fun a ha => (hmem a (by rw [hHp]; exact ha)).trans (congrFun hM a),
       (hkeep regFp rfl).trans hFp⟩)
    (fun d _ ⟨_, _, hHp, _, _, _⟩ => by rw [hHp]; omega) le_rfl⟩

/-- Tight slope `DesFOKNT` for `keyIndRespDesCode` (`ndesSlopeAllTD` instead of `ndesTD`). -/
theorem keyIndResp_desFOKNT_slope {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o
      (keyIndRespDesLen ℓ w Pt hw4) hb regC regQ regT regX (· = regFp) keyIndRT
      (ndesSlopeAllTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = encode (keyIndRdec v)) := by
  have hw0 : 0 < w := by omega
  refine desFOKNT_drop_fits (self_le_ndesSlopeAllTD _ w) ?_
  exact ndes_desFOKNT (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) hw0 M p o hb
    regC regQ regT regX (· = regFp) (ndesSlopeAllTD (keyIndRespLay ℓ Pt) w) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun bs v ⟨hbs, hf⟩ => by
      have hle : bs = layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v :=
        hbs.trans (keyIndRespLay_layEnc ℓ Pt v).symm
      have hsl := ndes_slopeAll_cost (aEnc ℓ Pt) hw0 (keyIndRespLay ℓ Pt)
        (keyIndRespLay_layW ℓ w Pt hw4) v
      rw [← hle] at hsl
      exact ⟨hle, keyIndRespLay_layOK ℓ Pt v,
        keyIndRespLay_valFitsW ℓ w Pt v (by rw [keyIndRespLay_layEnc ℓ Pt v, ← hbs]; exact hf),
        by unfold ndesSlopeAllTD; nlinarith [hsl]⟩)
    hc

/-- Clamping function on `.ctl` `Option ℕ` answers: maps out-of-range `y` (`|encode y| > 2 * w + 3`)
to `none`. -/
@[expose] def clampOptNat (w : ℕ) (y : Option ℕ) : Option ℕ :=
  if (encode y).length ≤ 2 * w + 3 then y else none

theorem clampOptNat_eq_self {w : ℕ} {y : Option ℕ} (h : (encode y).length ≤ 2 * w + 3) :
    clampOptNat w y = y := by
  simp [clampOptNat, h]

theorem clampOptNat_encode_le (w : ℕ) (y : Option ℕ) :
    (encode (clampOptNat w y)).length ≤ 2 * w + 3 := by
  unfold clampOptNat; split_ifs with h
  · exact h
  · change ([false] : List Bool).length ≤ 2 * w + 3; simp

/-- Clamping native deserializer for `.ctl` (`Option ℕ`). -/
@[expose] def ctlClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (2 * w + 3)] ++
    iteC (.lt rD regT) (o + 1)
      (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl))
      (fun _ => [.const regX 0])

@[expose] def ctlClampDesLen (ℓ w : ℕ) (hw0 : 0 < w) : ℕ :=
  1 + (sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl) + 2 + 1)

@[expose] def ctlClampTD (ℓ w m : ℕ) : ℕ :=
  6 + ndesTD (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w (min m (2 * w + 3)) + m + 2 * w + 4

theorem ctlClampDesCode_length (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    (ctlClampDesCode ℓ w hw0 o).length = ctlClampDesLen ℓ w hw0 := by
  simp [ctlClampDesCode, ctlClampDesLen, iteC, sLayKDesCode_length]; omega

theorem ctlClampTD_mono (ℓ w : ℕ) : Monotone (ctlClampTD ℓ w) := fun _ _ hab => by
  unfold ctlClampTD
  have hd := ndesTD_mono (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w (min_le_min hab (le_refl (2 * w + 3)))
  omega

theorem sp_ctlClampDesCode {ℓ w N : ℕ} (hw0 : 0 < w) (h512 : 512 ≤ N)
    (hw2 : 2 * w + 3 ≤ N) (h8ℓ : 8 * ℓ ≤ N) (off : ℕ)
    (hoff : off + ctlClampDesLen ℓ w hw0 ≤ N) :
    (ctlClampDesCode ℓ w hw0 off).length = ctlClampDesLen ℓ w hw0 ∧
      SmallP N (ctlClampDesCode ℓ w hw0 off) := by
  refine ⟨ctlClampDesCode_length ℓ w hw0 off, ?_⟩
  unfold ctlClampDesLen at hoff
  have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
  unfold ctlClampDesCode; rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF, hw2], sp_iteC (lE := sLayKDesLen _ _ _ _ _ _ _) (lT := 1)
    (sLayKDesCode_length _ _ _ _ _ _ _ _) rfl (by omega) ?_ (by simp [SmallP, SmallF])⟩
  exact (sp_sLayKDesCode_total hw0 h512 (by omega) hkPt h8ℓ (.opt .nat) (adm_noTbl _ rfl) _
    (by omega)).2

theorem ctlClamp_qfree (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    QFree (ctlClampDesCode ℓ w hw0 o) :=
  (qfree_lit rfl).append (qfree_iteC _ _ _ _ (qfree_sLayKDesCode hw0 _ _) (fun _ => qfree_lit rfl))

/-- **`ctlClampDesCode` meets `DesFOKNT` unconditionally on all `Option ℕ` bitstrings!** -/
theorem ctlClamp_desFOKNT {ℓ w : ℕ} (hw0 : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (ctlClampDesCode ℓ w hw0 o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ X25519Pt) p o (ctlClampDesLen ℓ w hw0) hb
      regC regQ regT regX (· = regFp) (.opt .nat) (ctlClampTD ℓ w)
      (fun bs v => ∃ y : Option ℕ, bs = encode y ∧ v = clampOptNat w y) := by
  obtain ⟨hb0, hbIte⟩ := blockAt_app (b₁ := [.const rD (2 * w + 3)]) hc rfl
  obtain ⟨hbr, hj, hbE, hbT⟩ := iteC_parts (p := p) hbIte
  have hlE := sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl)
    (o + 1 + 1)
  simp only [List.length_singleton] at hbr hj hbE hbT
  rw [hlE] at hbr hj hbT
  have hNQ := noQ_of_block hc (ctlClamp_qfree ℓ w hw0 o)
  rw [ctlClampDesCode_length] at hNQ
  refine desFOKNT_of_detBT M p o _ hb _ _ _ hNQ ?_
  rintro pre bs v ⟨y, rfl, rfl⟩
  set bsY := encode y
  let tD0 := ctlClampTD ℓ w bsY.length
  let lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt .nat) (adm_noTbl _ rfl)
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  have ⟨_, hinL, _, _, _, _, hfit⟩ := hpre0
  set B₀ := c0.data.regs regHp + tD0
  have h2w3 : Fits w (2 * w + 3) := fits_mono hfit (by dsimp only [B₀, tD0, ctlClampTD]; omega)
  have hCst := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [.const rD (2 * w + 3)] o hb0 (Pre := fun c => c = c0) (B := fun _ => B₀)
    (fun _ ec => by subst ec; simp [SafeAll, Safe, h2w3])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  let c1 := execs [.const rD (2 * w + 3)] c0
  have hc1D : c1.data.regs rD = 2 * w + 3 := by simp +decide [c1, exec, set_regs]
  have hc1T : c1.data.regs regT = bsY.length := by
    change (exec (.const rD (2 * w + 3)) c0).data.regs regT = bsY.length
    simp +decide [exec, set_regs, hinL]
  by_cases hle : bsY.length ≤ 2 * w + 3
  · rw [clampOptNat_eq_self hle]
    have hvf : ValFitsW w (aEnc ℓ X25519Pt) (.opt .nat) y := (optNat_valFitsW_iff_encode_le w y).2 hle
    have hlay : bsY = layEnc (aEnc ℓ X25519Pt) (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) y := by
      have hl := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt .nat) (adm_noTbl _ rfl) y
      cases y <;> exact hl.symm
    have hMinEq : min bsY.length (2 * w + 3) = bsY.length := Nat.min_eq_left hle
    obtain ⟨_, hEB⟩ := sLayK_desFOKNT_exec (spec := spec) hw0 M p (o + 1 + 1) hb (.opt .nat) rfl
      hbE pre bsY y tD0 c0 hlay hvf hpre0 (by dsimp only [tD0, ctlClampTD]; rw [hMinEq]; omega)
    have hIte := DetBT.len_eq (detBT_ite_false (.lt rD regT) (Pre := fun d => d = c1)
      (B := fun _ => B₀) hbr hj hEB
      (fun _ _ hd => by subst hd; simp [condHolds, hc1D, hc1T]; omega)
      (fun _ _ hd => by subst hd; simp +decide [c1, goto_data, exec, set_regs])
      (fun _ _ _ => le_rfl)) (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hCst hIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 1 + (lE + 2 + 1) = ctlClampDesLen ℓ w hw0)
    exact ⟨_, hAll.mono (fun _ e => e) (fun c _ _ ⟨_, hp⟩ ec => by subst c; simpa [goto_data] using hp)
      (fun _ _ _ => le_rfl)
      (by dsimp only [tD0, ctlClampTD]; rw [hMinEq]; simp only [List.length_cons, List.length_nil]; omega)⟩
  · have hClamp : clampOptNat w y = none := by dsimp only [bsY] at hle; simp [clampOptNat, hle]
    rw [hClamp]
    have h0F : Fits w 0 := Nat.two_pow_pos w
    have hTB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const regX 0] (o + 1 + lE + 2) hbT (Pre := fun d => d = goto c1 (o + 1 + lE + 2))
      (B := fun _ => B₀) (fun _ _ => by simp [SafeAll, Safe, h0F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.lt rD regT) (Pre := fun d => d = c1)
      (B := fun _ => B₀) hbr hj hTB
      (fun _ _ hd => by subst hd; simp [condHolds, hc1D, hc1T]; omega)
      (fun _ _ hd => by subst hd; rfl) (fun _ _ _ => le_rfl)) (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hCst hIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 1 + (lE + 2 + 1) = ctlClampDesLen ℓ w hw0)
    refine ⟨_, hAll.mono (fun _ e => e) (fun c _ _ _ ec => ?_) (fun _ _ _ => le_rfl)
      (by dsimp only [tD0, ctlClampTD]; simp only [List.length_cons, List.length_nil]; omega)⟩
    subst c
    exact ⟨by simp +decide [goto_data, exec, set_regs, Compile.Interface.Repr],
      by simp +decide [goto_data, exec, set_regs], by simp +decide [goto_data, exec, set_regs],
      fun _ _ => rfl, by simp +decide [goto_data, exec, set_regs]⟩

open Classical in
/-- Clamping function on `.dl` / `.ij` `Option (recvResultT.denote)` answers. -/
@[expose] noncomputable def clampOptRR {ℓ : ℕ} (w : ℕ)
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote) :
    (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote :=
  if rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) then y else none

theorem clampOptRR_eq_self {ℓ w : ℕ}
    {y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote}
    (h : rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) :
    clampOptRR w y = y := by
  simp [clampOptRR, h]

theorem clampOptRR_fits {ℓ w : ℕ}
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote) :
    rrFitsW w ((clampOptRR w y).map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) := by
  unfold clampOptRR; split_ifs with h
  · exact h
  · trivial

theorem clampOptRR_encode_le {ℓ w capS : ℕ}
    {y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote}
    (h : (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ capS) :
    (encode ((clampOptRR w y).map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤
      max 1 capS := by
  unfold clampOptRR; split_ifs
  · exact h.trans (le_max_right 1 capS)
  · change ([false] : List Bool).length ≤ max 1 capS; simp

@[expose] def rrInit0 (w : ℕ) : List (RAMInstr numRegs) :=
  [.copy regOut regC, .copy regSt regT, .const rWR w, .const rONE 1, .const rZ 0,
   .bin .div rX regQ rWR, .bin .add rC regC rX, .bin .mod rSB regQ rWR]

@[expose] def rrChkNat0 (o : ℕ) : List (RAMInstr numRegs) :=
  [.copy rR rSB] ++ rdNat (o + 1) ++
    [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]

@[expose] def rrInnerIte0 (o : ℕ) : List (RAMInstr numRegs) :=
  iteC (.lt rX rD) o (fun _ => [.const rN 1]) (fun _ => [.const rN 0])

@[expose] def rrAcceptedArm0 (o : ℕ) : List (RAMInstr numRegs) :=
  rrChkNat0 o ++
    iteC (.lt rX rD) (o + 53) (fun o2 => rrChkNat0 o2 ++ rrInnerIte0 (o2 + 53))
      (fun _ => [.const rN 0])

@[expose] def rrSomeArm0 (o : ℕ) : List (RAMInstr numRegs) :=
  rdBit rC rSB ++ iteC (.eq rT rZ) (o + 8) rrAcceptedArm0 (fun _ => [.const rN 1])

@[expose] def rrCheckBody0 (w o : ℕ) : List (RAMInstr numRegs) :=
  rrInit0 w ++ rdBit rC rSB ++
    iteC (.eq rT rZ) (o + 16) rrSomeArm0 (fun _ => [.const rN 1]) ++
    [.copy regC regOut, .copy regT regSt]

/-- Clamping native deserializer for `.dl` / `.ij` (`Option recvResultT`). -/
@[expose] def rrClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) : List (RAMInstr numRegs) :=
  rrCheckBody0 w o ++
    iteC (.eq rN rZ) (o + 145)
      (sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
      (fun _ => [.const regX 0])

@[expose] def rrClampDesLen (ℓ w : ℕ) (hw0 : 0 < w) : ℕ :=
  145 + (sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) +
    2 + 1)

@[expose] def rrClampTD (ℓ w m : ℕ) : ℕ :=
  32 * m + 200 + ndesTD (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w m + 3 * w

theorem rrClampTD_mono (ℓ w : ℕ) : Monotone (rrClampTD ℓ w) := fun _ _ hab => by
  unfold rrClampTD
  have hd := ndesTD_mono (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w hab
  omega

private theorem rrChkNat_len_local (o : ℕ) : (rrChkNat0 o).length = 53 := by
  simp [rrChkNat0, rdNat_length]
private theorem rrInnerIte_len_local (o : ℕ) : (rrInnerIte0 o).length = 4 := by
  simp [rrInnerIte0, iteC]
private theorem rrAcceptedArm_len_local (o : ℕ) : (rrAcceptedArm0 o).length = 113 := by
  simp [rrAcceptedArm0, iteC, rrChkNat_len_local, rrInnerIte_len_local]
private theorem rrSomeArm_len_local (o : ℕ) : (rrSomeArm0 o).length = 124 := by
  simp [rrSomeArm0, iteC, rdBit, rrAcceptedArm_len_local]
private theorem rrCheckBody_len_local (w o : ℕ) : (rrCheckBody0 w o).length = 145 := by
  simp [rrCheckBody0, rrInit0, rdBit, iteC, rrSomeArm_len_local]

theorem rrClampDesCode_length (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    (rrClampDesCode ℓ w hw0 o).length = rrClampDesLen ℓ w hw0 := by
  simp [rrClampDesCode, rrClampDesLen, rrCheckBody_len_local, iteC, sLayKDesCode_length]

theorem sp_rrClampDesCode {ℓ w N : ℕ} (hw0 : 0 < w) (h512 : 512 ≤ N)
    (hwN : w ≤ N) (h8ℓ : 8 * ℓ ≤ N) (off : ℕ)
    (hoff : off + rrClampDesLen ℓ w hw0 ≤ N) :
    (rrClampDesCode ℓ w hw0 off).length = rrClampDesLen ℓ w hw0 ∧
      SmallP N (rrClampDesCode ℓ w hw0 off) := by
  refine ⟨rrClampDesCode_length ℓ w hw0 off, ?_⟩
  unfold rrClampDesLen at hoff
  have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
  have h1 : 1 ≤ N := by omega
  have hChk : ∀ o', o' + 53 ≤ N → SmallP N (rrChkNat0 o') := fun o' ho' => by
    unfold rrChkNat0; simp only [smallP_append]
    exact ⟨⟨by simp [SmallP, SmallF], sp_rdNat (by omega)⟩, by simp [SmallP, SmallF]⟩
  have hIn : ∀ o', o' + 4 ≤ N → SmallP N (rrInnerIte0 o') := fun o' ho' =>
    sp_iteC (lE := 1) (lT := 1) rfl rfl ho'
      (by simp [SmallP, SmallF]; exact h1) (by simp [SmallP, SmallF])
  have hAcc : ∀ o', o' + 113 ≤ N → SmallP N (rrAcceptedArm0 o') := fun o' ho' => by
    unfold rrAcceptedArm0; rw [smallP_append]
    exact ⟨hChk o' (by omega), sp_iteC (lE := 57) (lT := 1)
      (by simp [rrChkNat_len_local, rrInnerIte_len_local]) rfl (by omega)
      (by rw [smallP_append]; exact ⟨hChk _ (by omega), hIn _ (by omega)⟩)
      (by simp [SmallP, SmallF])⟩
  have hSm : ∀ o', o' + 124 ≤ N → SmallP N (rrSomeArm0 o') := fun o' ho' => by
    unfold rrSomeArm0; rw [smallP_append]
    exact ⟨sp_rdBit N rC rSB, sp_iteC (lE := 113) (lT := 1) (rrAcceptedArm_len_local _) rfl
      (by omega) (hAcc _ (by omega)) (by simp [SmallP, SmallF]; exact h1)⟩
  unfold rrClampDesCode; rw [smallP_append]
  refine ⟨?_, sp_iteC (lE := sLayKDesLen _ _ _ _ _ _ _) (lT := 1)
    (sLayKDesCode_length _ _ _ _ _ _ _ _) rfl (by omega)
    (sp_sLayKDesCode_total hw0 h512 hwN hkPt h8ℓ (.opt recvResultT) (adm_noTbl _ rfl) _
      (by omega)).2 (by simp [SmallP, SmallF])⟩
  unfold rrCheckBody0; simp only [smallP_append]
  exact ⟨⟨⟨by simp [rrInit0, SmallP, SmallF]; omega, sp_rdBit N rC rSB⟩,
    sp_iteC (lE := 124) (lT := 1) (rrSomeArm_len_local _) rfl (by omega)
      (hSm _ (by omega)) (by simp [SmallP, SmallF]; exact h1)⟩,
    by simp [SmallP, SmallF]⟩

theorem rrClamp_qfree (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    QFree (rrClampDesCode ℓ w hw0 o) := by
  have hqChk : ∀ o', QFree (rrChkNat0 o') := fun o' =>
    ((qfree_lit rfl).append (qfree_rdNat (o' + 1))).append (qfree_lit rfl)
  have hqIn : ∀ o', QFree (rrInnerIte0 o') := fun _ =>
    qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl)
  have hqAcc : ∀ o', QFree (rrAcceptedArm0 o') := fun o' =>
    (hqChk o').append (qfree_iteC _ _ _ _
      (fun o2 => (hqChk o2).append (hqIn (o2 + 53))) (fun _ => qfree_lit rfl))
  have hqSm : ∀ o', QFree (rrSomeArm0 o') := fun _ =>
    (qfree_lit rfl).append (qfree_iteC _ _ _ _ hqAcc (fun _ => qfree_lit rfl))
  exact ((((qfree_lit rfl).append (qfree_lit rfl)).append
      (qfree_iteC _ _ _ _ hqSm (fun _ => qfree_lit rfl))).append (qfree_lit rfl)).append
    (qfree_iteC _ _ _ _ (qfree_sLayKDesCode hw0 _ _) (fun _ => qfree_lit rfl))

open Classical in
/-- `DetBT` for `rrCheckBody0 w o` directly from `DesFPreN`. -/
private theorem rrCheckBody_detBT_desPre {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w hb tD o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (pre : List Bool) (rr : Option (RecvResult Msg))
    (htD : 32 * (encode rr).length + 185 + 2 * w ≤ tD)
    (hbChk : BlockAt p o (rrCheckBody0 w o)) :
    let bs := encode rr
    ∃ gChk, DetBT (spec := spec) w M p o 145
      (DesFPreN w hb regC regQ regT tD pre bs) gChk
      (fun c c' =>
        c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180)
      (fun c => c.data.regs regHp + tD) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := encode rr
  have htD_bs : 32 * bs.length + 185 + 2 * w ≤ tD := htD
  obtain ⟨hbPre, hbRestor⟩ := blockAt_app hbChk
    (by simp [rrInit0, rdBit, iteC, rrSomeArm_len_local] :
      (rrInit0 w ++ rdBit rC rSB ++
        iteC (.eq rT rZ) (o + 16) rrSomeArm0 (fun _ => [.const rN 1])).length = 143)
  obtain ⟨hbInitRd, hbOuter⟩ := blockAt_app hbPre (by rfl : (rrInit0 w ++ rdBit rC rSB).length = 16)
  obtain ⟨hbInit, hbRd1⟩ := blockAt_app hbInitRd (by rfl : (rrInit0 w).length = 8)
  obtain ⟨hbrOut, hjOut, hbSome, hbNone⟩ := iteC_parts (p := p) hbOuter
  simp only [rrSomeArm_len_local, List.length_singleton] at hbrOut hjOut hbNone
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨hoff, _, hW, hin, _, _, hfit0⟩ := hpre0
  let B₀ := c0.data.regs regHp + tD
  have hplen : (packBits w (pre ++ bs)).length = wordsFor w (pre.length + bs.length) := by
    rw [packBits_length hw0 (pre ++ bs), List.length_append]
  rw [hplen] at hin
  have hdiv1 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
  have hdiv2 := div_le_wordsFor (w := w) (pre.length + bs.length)
  have hmodLt := Nat.mod_lt pre.length hw0
  have hbitsBs : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w) (pre.length % w) bs :=
    bitsAt_norm hw0 (bitsAt_of_packBits_append hw0 hW)
  have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have h0F : Fits w 0 := Nat.two_pow_pos w
  have hStr : ∀ {code : RAMProgram numRegs} {off len : ℕ} {Pre : RAMCfg numRegs → Prop},
      BlockAt p off code → code.length = len →
      (∀ c, Pre c → SafeAll w code c) →
      (∀ c, Pre c → InstrsTouchedBelow B₀ code c) →
      DetBT (spec := spec) w M p off len Pre (execs code) (fun _ _ => True) code.length (fun _ => B₀) :=
    fun hb hl hs ht => DetBT.len_eq
      (detBT_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hb (B := fun _ => B₀) hs ht) hl
  have hConstBT : ∀ {off v : ℕ}, Fits w v → BlockAt p off [.const rN v] →
      DetBT (spec := spec) w M p off 1 (fun _ => True) (execs [.const rN v]) (fun _ _ => True) 1 (fun _ => B₀) :=
    fun hv hb => hStr hb rfl (fun _ _ => by simp [SafeAll, Safe, hv])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hInitSafe : SafeAll w (rrInit0 w) c0 := by
    have hwF : Fits w w := Nat.lt_two_pow_self
    have hdivF : Fits w (c0.data.regs regQ / w) := fits_mono hfit0 (by rw [hoff]; omega)
    have haddF : Fits w (c0.data.regs regC + c0.data.regs regQ / w) := fits_mono hfit0 (by rw [hoff]; omega)
    have hmodF : Fits w (c0.data.regs regQ % w) := lt_trans (Nat.mod_lt _ hw0) Nat.lt_two_pow_self
    dsimp only [rrInit0, SafeAll, Safe, exec]
    exact ⟨trivial, trivial, hwF, h1F, h0F, by simp +decide [set_regs, RAMBinOp.eval, hdivF],
      by simp +decide [set_regs, RAMBinOp.eval, haddF],
      by simp +decide [set_regs, RAMBinOp.eval, hmodF], trivial⟩
  have hInitBT := hStr hbInit rfl (Pre := fun c => c = c0) (fun _ ec => ec ▸ hInitSafe)
    (fun _ _ => by simp [rrInit0, InstrsTouchedBelow, InstrTouchedBelow])
  let cI := execs (rrInit0 w) c0
  have hcI : cI.data.mem = c0.data.mem ∧ cI.data.regs regOut = c0.data.regs regC ∧
      cI.data.regs regSt = c0.data.regs regT ∧ cI.data.regs rWR = w ∧ cI.data.regs rONE = 1 ∧
      cI.data.regs rZ = 0 ∧ cI.data.regs rC = c0.data.regs regC + pre.length / w ∧
      cI.data.regs rSB = pre.length % w ∧ cI.data.regs regFp = c0.data.regs regFp ∧
      cI.data.regs regHp = c0.data.regs regHp ∧ cI.data.regs regQ = c0.data.regs regQ := by
    simp +decide [cI, rrInit0, exec, set_regs, RAMBinOp.eval, hoff]
  obtain ⟨hcIM, hcIOut, hcISt, hcIW, hcI1, hcIZ, hcIC, hcISB, hcIFp, hcIHp, hcIQ⟩ := hcI
  have hRd1BT := hStr hbRd1 rfl (Pre := fun c => c = cI)
    (fun _ ec => by subst ec; exact rdBit_safe cI hw0 hcI1 hcIW (by rw [hcIC, hcISB]; exact fits_mono hfit0 (by omega)))
    (fun _ ec => by subst ec; refine rdBit_instrsTouchedBelow_rC hcIW ?_; rw [hcIC, hcISB, Nat.div_eq_of_lt hmodLt]; omega)
  let cR1 := execs (rdBit rC rSB) cI
  obtain ⟨mR1, hTR1, hSBR1, hRR1⟩ := rdBit_data cI hcI1 hcIW
  have hmR1 : cR1.data.mem = c0.data.mem := mR1.trans hcIM
  have hZR1 : cR1.data.regs rZ = 0 := (hRR1 rZ (by decide) (by decide) (by decide)).trans hcIZ
  have hSeq1 := DetBT.len_eq (detBT_seq hInitBT hRd1BT (fun _ _ ec _ => by subst ec; rfl)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 8 = 16)
  let Post (want : Bool) (c c' : RAMCfg numRegs) : Prop :=
    c'.data.regs rN = (if want then 1 else 0) ∧ c'.data.regs rZ = 0 ∧ c'.data.mem = c.data.mem ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
    c'.data.regs regQ = c.data.regs regQ
  let PresRegs (d : RAMCfg numRegs) : Prop :=
    d.data.regs rZ = 0 ∧ d.data.mem = c0.data.mem ∧ d.data.regs regFp = c0.data.regs regFp ∧
    d.data.regs regHp = c0.data.regs regHp ∧ d.data.regs regOut = c0.data.regs regC ∧
    d.data.regs regSt = c0.data.regs regT ∧ d.data.regs regQ = c0.data.regs regQ
  have hPresOfKeep : ∀ (d d0 : RAMCfg numRegs),
      d.data.mem = d0.data.mem → (∀ r, r ≠ rN → d.data.regs r = d0.data.regs r) →
      PresRegs d0 → PresRegs d := fun _ _ hM hK ⟨hZ, hM0, hFp, hHp, hOut, hSt, hQ⟩ =>
    ⟨(hK rZ (by decide)).trans hZ, hM.trans hM0, (hK regFp (by decide)).trans hFp,
     (hK regHp (by decide)).trans hHp, (hK regOut (by decide)).trans hOut,
     (hK regSt (by decide)).trans hSt, (hK regQ (by decide)).trans hQ⟩
  have hPresOfRd : ∀ (d d0 : RAMCfg numRegs),
      d.data.mem = d0.data.mem →
      (∀ r, r ≠ rX → r ≠ rT → r ≠ rSB → d.data.regs r = d0.data.regs r) →
      PresRegs d0 → PresRegs d := fun _ _ hM hK ⟨hZ, hM0, hFp, hHp, hOut, hSt, hQ⟩ =>
    ⟨(hK rZ (by decide) (by decide) (by decide)).trans hZ, hM.trans hM0,
     (hK regFp (by decide) (by decide) (by decide)).trans hFp,
     (hK regHp (by decide) (by decide) (by decide)).trans hHp,
     (hK regOut (by decide) (by decide) (by decide)).trans hOut,
     (hK regSt (by decide) (by decide) (by decide)).trans hSt,
     (hK regQ (by decide) (by decide) (by decide)).trans hQ⟩
  have hPresI : PresRegs cI := ⟨hcIZ, hcIM, hcIFp, hcIHp, hcIOut, hcISt, hcIQ⟩
  have hPresR1 : PresRegs cR1 := hPresOfRd cR1 cI mR1 hRR1 hPresI
  have hRestorBT : ∀ d0 : RAMCfg numRegs,
      DetBT (spec := spec) w M p (o + 143) 2 (fun c => c = d0)
        (execs [.copy regC regOut, .copy regT regSt]) (fun _ _ => True) 2 (fun _ => B₀) := fun d0 =>
    hStr hbRestor rfl (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hFinish : ∀ {want : Bool} {n : ℕ} {gO : RAMCfg numRegs → RAMCfg numRegs}
      {QO : RAMCfg numRegs → RAMCfg numRegs → Prop} {tO : ℕ},
      bs.length = n →
      DetBT (spec := spec) w M p (o + 16) 127 (fun c => c = cR1) gO QO tO (fun _ => B₀) →
      (rrInit0 w).length + (rdBit rC rSB).length + tO + 2 ≤ 32 * bs.length + 180 →
      (QO cR1 (gO cR1) → (gO cR1).data.regs rN = (if want then 1 else 0) ∧ PresRegs (gO cR1)) →
      ∃ g', DetBT (spec := spec) w M p o 145 (fun c => c = c0) g'
        (fun c c' => c = c0 → Post want c c') (32 * n + 180) (fun _ => B₀) := by
    intro want n gO QO tO hn hOuterIte htO hPost; subst hn
    have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
    have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT (gO cR1)) (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 143 + 2 = 145)
    refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ ec hqAll _ => ?_) (fun _ _ _ => le_rfl) htO⟩
    subst c; obtain ⟨hN, hZ, hM, hFp, hHp, hOut, hSt, hQ⟩ := hPost hqAll.1.2
    exact ⟨by simpa +decide [exec, set_regs] using hN, by simpa +decide [exec, set_regs] using hZ,
      by simpa [exec] using hM, by simpa +decide [exec, set_regs] using hFp,
      by simpa +decide [exec, set_regs] using hHp, by simpa +decide [exec, set_regs] using hOut,
      by simpa +decide [exec, set_regs] using hSt, by simpa +decide [exec, set_regs] using hQ⟩
  have hConstN : ∀ (d : RAMCfg numRegs) (v : ℕ),
      (execs [.const rN v] d).data.regs rN = v ∧ (execs [.const rN v] d).data.mem = d.data.mem ∧
      (∀ r, r ≠ rN → (execs [.const rN v] d).data.regs r = d.data.regs r) :=
    fun _ _ => ⟨by simp [exec, set_regs], rfl, fun _ hr => by simp [exec, set_regs, hr]⟩
  rcases hrr : rr with _ | msg
  · have hbs_eq : bs = [false] := by simp [bs, hrr]; rfl
    have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp); simp only [Nat.add_zero, hbs_eq] at hb0
    have hTR1_0 : cR1.data.regs rT = 0 := by
      change (execs (rdBit rC rSB) cI).data.regs rT = 0; rw [hTR1, hcIM, hcIC, hcISB, hb0]; rfl
    have hIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR1) (B := fun _ => B₀)
      hbrOut hjOut (hConstBT h1F hbNone) (fun _ _ hc => by subst hc; simp [condHolds, hTR1_0, hZR1])
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
    refine hFinish (want := decide (rrFitsW w (none : Option (RecvResult Msg))))
      (congrArg (fun x => (encode x).length) hrr) hIte
      (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega) (fun _ => ?_)
    obtain ⟨hdN, hdM0, hdK⟩ := hConstN (goto cR1 (o + 16 + 124 + 2)) 1
    exact ⟨by rw [decide_eq_true (by trivial : rrFitsW w (none : Option (RecvResult Msg)))]; exact hdN,
      hPresOfKeep _ cR1 hdM0 hdK hPresR1⟩
  · obtain ⟨hbRd2, hbMid⟩ := blockAt_app hbSome (by rfl : (rdBit rC rSB).length = 8)
    obtain ⟨hbrMid, hjMid, hbAcc, hbRej⟩ := iteC_parts (p := p) hbMid
    simp only [rrAcceptedArm_len_local, List.length_singleton] at hbrMid hjMid hbRej
    have h1R1 : cR1.data.regs rONE = 1 := (hRR1 rONE (by decide) (by decide) (by decide)).trans hcI1
    have hWR1 : cR1.data.regs rWR = w := (hRR1 rWR (by decide) (by decide) (by decide)).trans hcIW
    have hCR1 : cR1.data.regs rC = c0.data.regs regC + pre.length / w :=
      (hRR1 rC (by decide) (by decide) (by decide)).trans hcIC
    have hSBR1' : cR1.data.regs rSB = pre.length % w + 1 := hSBR1.trans (by rw [hcISB])
    have hbs0 : bs.length ≥ 1 ∧ bs[0]? = some true := by rcases msg with _ | ⟨t, i, m?⟩ <;> simp [bs, hrr, encode]
    have hb0 := hbitsBs 0 (by omega); simp only [Nat.add_zero] at hb0
    have hTR1_1 : cR1.data.regs rT = 1 := by
      change (execs (rdBit rC rSB) cI).data.regs rT = 1; rw [hTR1, hcIM, hcIC, hcISB, hb0]
      have : bs[0]'(by omega) = true := by
        have := hbs0.2; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
      simp [this]
    let cS0 := goto cR1 (o + 16 + 1)
    have hRd2BT := hStr hbRd2 rfl (Pre := fun c => c = cS0)
      (fun _ ec => by
        subst ec; exact rdBit_safe cS0 hw0 h1R1 hWR1
          (by change Fits w (cR1.data.regs rC + cR1.data.regs rSB + 1); rw [hCR1, hSBR1']; exact fits_mono hfit0 (by omega)))
      (fun _ ec => by
        subst ec; refine rdBit_instrsTouchedBelow_rC hWR1 ?_
        change cR1.data.regs rC + cR1.data.regs rSB / w < B₀
        rw [hCR1, hSBR1']; have := Nat.div_le_self (pre.length % w + 1) w; omega)
    let cR2 := execs (rdBit rC rSB) cS0
    obtain ⟨mR2, hTR2, hSBR2, hRR2⟩ := rdBit_data (w := w) cS0 h1R1 hWR1
    have hPresR2 : PresRegs cR2 := hPresOfRd cR2 cS0 mR2 hRR2 (by simpa [PresRegs, cS0, goto_data] using hPresR1)
    have hZR2 : cR2.data.regs rZ = 0 := hPresR2.1
    have wrapMid : ∀ {want : Bool} {n : ℕ} {gM : RAMCfg numRegs → RAMCfg numRegs}
        {QM : RAMCfg numRegs → RAMCfg numRegs → Prop} {tM : ℕ},
        bs.length = n →
        DetBT (spec := spec) w M p (o + 16 + 1 + 8) 116 (fun c => c = cR2) gM QM tM (fun _ => B₀) →
        (rrInit0 w).length + (rdBit rC rSB).length + (8 + tM + 2) + 2 ≤ 32 * bs.length + 180 →
        (QM cR2 (gM cR2) → (gM cR2).data.regs rN = (if want then 1 else 0) ∧ PresRegs (gM cR2)) →
        ∃ g', DetBT (spec := spec) w M p o 145 (fun c => c = c0) g'
          (fun c c' => c = c0 → Post want c c') (32 * n + 180) (fun _ => B₀) := by
      intro want n gM QM tM hn hMidIte htM hPostM
      have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun _ _ ec _ => by subst ec; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
      have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1) (B := fun _ => B₀)
        hbrOut hjOut hSomeBT (fun _ _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
        (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
      exact hFinish (want := want) hn hOuterIte htM (fun ⟨_, hqm⟩ => by
        have hP := hPostM hqm
        exact ⟨by simpa [goto_data] using hP.1, by simpa [PresRegs, goto_data] using hP.2⟩)
    rcases msg with _ | ⟨t, i, m?⟩
    · have hbs_eq : bs = [true, false] := by simp [bs, hrr, encode]
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp); simp only [hbs_eq] at hb1
      have hTR2_0 : cR2.data.regs rT = 0 := by
        change (execs (rdBit rC rSB) cS0).data.regs rT = 0; rw [hTR2]
        change (if (cR1.data.mem (cR1.data.regs rC + cR1.data.regs rSB / w)).testBit
          (cR1.data.regs rSB % w) then 1 else 0) = 0
        rw [mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have hMidIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR2) (B := fun _ => B₀)
        hbrMid hjMid (hConstBT h1F hbRej) (fun _ _ hc => by subst hc; simp [condHolds, hTR2_0, hZR2])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
      refine wrapMid (want := decide (rrFitsW w (some (RecvResult.rejected : RecvResult Msg))))
        (congrArg (fun x => (encode x).length) hrr) hMidIte
        (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega) (fun _ => ?_)
      obtain ⟨hdN, hdM0, hdK⟩ := hConstN (goto cR2 (o + 16 + 1 + 8 + 113 + 2)) 1
      exact ⟨by rw [decide_eq_true (by trivial : rrFitsW w (some (RecvResult.rejected : RecvResult Msg)))]; exact hdN,
        hPresOfKeep _ cR2 hdM0 hdK hPresR2⟩
    · have hbs_eq : bs = [true, true] ++ (encode t ++ (encode i ++ encode m?)) := by
        simp [bs, hrr, encode]
      have hbs_full : bs.length = 2 + (encode t).length + (encode i).length + (encode m?).length := by
        rw [hbs_eq]; simp [List.length_append]; omega
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp); simp only [hbs_eq] at hb1
      have hTR2_1 : cR2.data.regs rT = 1 := by
        change (execs (rdBit rC rSB) cS0).data.regs rT = 1; rw [hTR2]
        change (if (cR1.data.mem (cR1.data.regs rC + cR1.data.regs rSB / w)).testBit
          (cR1.data.regs rSB % w) then 1 else 0) = 1
        rw [mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have h1R2 : cR2.data.regs rONE = 1 := (hRR2 rONE (by decide) (by decide) (by decide)).trans h1R1
      have hWR2 : cR2.data.regs rWR = w := (hRR2 rWR (by decide) (by decide) (by decide)).trans hWR1
      have hCR2 : cR2.data.regs rC = c0.data.regs regC + pre.length / w :=
        (hRR2 rC (by decide) (by decide) (by decide)).trans hCR1
      have hSBR2' : cR2.data.regs rSB = pre.length % w + 2 := hSBR2.trans (by simp [cS0, goto_data, hSBR1'])
      have hbitsPay : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w) (pre.length % w + 2)
          (encode t ++ (encode i ++ encode m?)) := by
        have hbitsBs' := hbitsBs; rw [hbs_eq] at hbitsBs'; exact (bitsAt_append.1 hbitsBs').2
      obtain ⟨hbChkT, hbIteT⟩ := blockAt_app hbAcc (rrChkNat_len_local _)
      obtain ⟨hbrT, hjT, hbChkI_arm, hbBadT⟩ := iteC_parts (p := p) hbIteT
      have hChkI_len : (rrChkNat0 (o + 16 + 1 + 8 + 1 + 53 + 1) ++
          rrInnerIte0 (o + 16 + 1 + 8 + 1 + 53 + 1 + 53)).length = 57 := by
        simp [rrChkNat_len_local, rrInnerIte_len_local]
      simp only [hChkI_len, List.length_singleton] at hbrT hjT hbBadT
      obtain ⟨hbChkI, hbInI⟩ := blockAt_app hbChkI_arm (rrChkNat_len_local _)
      obtain ⟨gChkT, hChkT0⟩ := detBT_rdNat_len_check (spec := spec) hw4 M p t (encode i ++ encode m?) _ hbChkT
      let cA0 := goto cR2 (o + 16 + 1 + 8 + 1)
      have hPreT : RdPre w (encode t ++ (encode i ++ encode m?)) cA0 :=
        ⟨hw0, h1R2, hZR2, hWR2,
          by change BitsAt w cR2.data.mem (cR2.data.regs rC) (cR2.data.regs rSB) _; rw [hPresR2.2.1, hCR2, hSBR2']; exact hbitsPay,
          by change Fits w (cR2.data.regs rC + cR2.data.regs rSB + _); rw [hCR2, hSBR2']
             exact fits_mono hfit0 (by rw [hbs_eq] at htD_bs; simp only [List.length_append] at htD_bs ⊢; omega)⟩
      let QChk (n : ℕ) (c c' : RAMCfg numRegs) : Prop :=
        c'.data.regs rD = (encode n).length ∧ c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (encode n).length ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧
        c'.data.regs rWR = w ∧ c'.data.regs rC = c.data.regs rC ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regOut = c.data.regs regOut ∧ c'.data.regs regSt = c.data.regs regSt ∧
        c'.data.regs regQ = c.data.regs regQ
      have hPresQChk : ∀ {n c c'}, QChk n c c' → PresRegs c → PresRegs c' :=
        fun ⟨_, _, _, hM, _, hZ, _, _, hFp, hHp, hOut, hSt, hQ⟩ ⟨_, hM0, hFp0, hHp0, hOut0, hSt0, hQ0⟩ =>
          ⟨hZ, hM.trans hM0, hFp.trans hFp0, hHp.trans hHp0, hOut.trans hOut0, hSt.trans hSt0, hQ.trans hQ0⟩
      have hChkTBT := hChkT0.mono (Pre' := fun c => c = cA0) (Q' := QChk t) (B' := fun _ => B₀)
        (fun _ ec => ec ▸ hPreT) (fun _ _ _ h => h)
        (fun _ _ ec => by
          subst ec; change cR2.data.regs rC + (cR2.data.regs rSB + (encode t).length) / w + 1 ≤ B₀
          rw [hCR2, hSBR2']; have := Nat.div_le_self (pre.length % w + 2 + (encode t).length) w; omega) le_rfl
      have htT : rdNatT t ≤ 32 * (encode t).length + 7 := by unfold rdNatT; rw [encode_nat_length]; omega
      have hAccWrap : ∀ {gA : RAMCfg numRegs → RAMCfg numRegs} {QA : RAMCfg numRegs → RAMCfg numRegs → Prop} {tA : ℕ},
          DetBT (spec := spec) w M p (o + 16 + 1 + 8 + 1) 113 (fun c => c = cA0) gA QA tA (fun _ => B₀) →
          (rrInit0 w).length + (rdBit rC rSB).length + (8 + (tA + 2) + 2) + 2 ≤ 32 * bs.length + 180 →
          (QA cA0 (gA cA0) → (gA cA0).data.regs rN = (if decide (rrFitsW w (some (RecvResult.accepted t i m?))) then 1 else 0) ∧
            PresRegs (gA cA0)) →
          ∃ g', DetBT (spec := spec) w M p o 145 (fun c => c = c0) g'
            (fun c c' => c = c0 → Post (decide (rrFitsW w (some (RecvResult.accepted t i m?)))) c c')
            (32 * (encode (some (RecvResult.accepted t i m?))).length + 180) (fun _ => B₀) := fun hAccBT htA hPostA => by
        have hMidIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR2) (B := fun _ => B₀)
          hbrMid hjMid hAccBT (fun _ _ hc => by subst hc; simp [condHolds, hTR2_1, hZR2])
          (fun _ _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
        exact wrapMid (want := decide (rrFitsW w (some (RecvResult.accepted t i m?))))
          (congrArg (fun x => (encode x).length) hrr) hMidIte htA (fun hq => by
            have hP := hPostA hq
            exact ⟨by simpa [cA0, goto_data] using hP.1, by simpa [PresRegs, cA0, goto_data] using hP.2⟩)
      by_cases htFit : Fits w t
      · obtain ⟨gChkI, hChkI0⟩ := detBT_rdNat_len_check (spec := spec) hw4 M p i (encode m?) _ hbChkI
        obtain ⟨_, hInIBT0⟩ := detBT_ite_bool_const (spec := spec) hw0 M p (.lt rX rD) rN (decide (Fits w i)) _ hbInI
        have hInIBT := hInIBT0.mono (Pre' := fun c => decide (c.data.regs rX < c.data.regs rD) = !decide (Fits w i))
          (Q' := fun c c' => c'.data.regs rN = (if decide (Fits w i) then 1 else 0) ∧
            c'.data.mem = c.data.mem ∧ ∀ r, r ≠ rN → c'.data.regs r = c.data.regs r)
          (B' := fun _ => B₀) (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ => Nat.zero_le B₀) le_rfl
        have hChkIBT := hChkI0.mono
          (Pre' := fun d => RdPre w (encode i ++ encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + pre.length / w ∧ d.data.regs rSB = pre.length % w + 2 + (encode t).length)
          (Q' := QChk i) (B' := fun _ => B₀) (fun _ h => h.1) (fun _ _ _ h => h)
          (fun _ _ ⟨_, hdC, hdSB⟩ => by
            rw [hdC, hdSB]
            have := Nat.div_le_self (pre.length % w + 2 + (encode t).length + (encode i).length) w; omega) le_rfl
        have hBothI := DetBT.len_eq (detBT_seq hChkIBT hInIBT
          (fun _ _ _ hq => by
            rw [hq.1, hq.2.1]; by_cases hiFit : Fits w i
            · have := (fits_iff_encode_nat_le w i).1 hiFit; simp [hiFit]; omega
            · have := mt (fits_iff_encode_nat_le w i).2 hiFit; simp [hiFit]; omega)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 4 = 57)
        have hIteT := DetBT.len_eq (detBT_ite_false (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (encode t).length ∧ d.data.regs rX = 2 * w + 2 ∧
            RdPre w (encode i ++ encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + pre.length / w ∧ d.data.regs rSB = pre.length % w + 2 + (encode t).length)
          (B := fun _ => B₀) hbrT hjT hBothI
          (fun _ _ ⟨hD, hX, _⟩ => by have := (fits_iff_encode_nat_le w t).1 htFit; simp [condHolds, hD, hX]; omega)
          (fun _ _ ⟨_, _, hrd, hdC, hdSB⟩ => ⟨⟨hrd.wpos, hrd.one, hrd.zero, hrd.wr, hrd.bits, hrd.fit⟩, hdC, hdSB⟩)
          (fun _ _ _ => le_rfl)) (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT
          (fun _ _ ec hq => by
            subst ec; obtain ⟨hDT, hXT, hSBT, hMT, h1T, hZT, hWT, hCT, _⟩ := hq
            have hCT' : (gChkT cA0).data.regs rC = c0.data.regs regC + pre.length / w := hCT.trans hCR2
            have hSBT' : (gChkT cA0).data.regs rSB = pre.length % w + 2 + (encode t).length :=
              hSBT.trans (by rw [show cA0.data.regs rSB = _ from hSBR2'])
            refine ⟨hDT, hXT, ⟨hw0, h1T, hZT, hWT, ?_, ?_⟩, hCT', hSBT'⟩
            · rw [hMT, hCT', hSBT']; change BitsAt w cR2.data.mem _ _ _; rw [hPresR2.2.1]; exact (bitsAt_append.1 hbitsPay).2
            · rw [hCT', hSBT']; exact fits_mono hfit0 (by rw [hbs_eq] at htD_bs; simp only [List.length_append] at htD_bs ⊢; omega))
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        have hiT : rdNatT i ≤ 32 * (encode i).length + 7 := by unfold rdNatT; rw [encode_nat_length]; omega
        refine hAccWrap hAccBT (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega) ?_
        rintro ⟨hqT, hqI, hNI, hMIn, hRIn⟩
        exact ⟨by simp [rrFitsW, htFit, hNI], hPresOfKeep _ _ hMIn hRIn (hPresQChk hqI (hPresQChk hqT hPresR2))⟩
      · have htGt : 2 * w + 2 < (encode t).length := by have := mt (fits_iff_encode_nat_le w t).2 htFit; omega
        have hIteT := DetBT.len_eq (detBT_ite_true (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (encode t).length ∧ d.data.regs rX = 2 * w + 2)
          (B := fun _ => B₀) hbrT hjT (hConstBT h0F hbBadT)
          (fun _ _ ⟨hD, hX⟩ => by simp [condHolds, hD, hX, htGt]) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
          (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT (fun _ _ ec hq => by subst ec; exact ⟨hq.1, hq.2.1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        refine hAccWrap hAccBT (by simp only [rrInit0, rdBit, List.length_cons, List.length_nil]; omega) ?_
        rintro ⟨hqT, _⟩
        exact ⟨by simp [exec, set_regs, rrFitsW, htFit],
          by simpa +decide [PresRegs, exec, set_regs, goto_data] using hPresQChk hqT hPresR2⟩

open Classical in
/-- **`rrClampDesCode` meets `DesFOKNT` unconditionally on all `Option recvResultT` bitstrings!** -/
theorem rrClamp_desFOKNT {ℓ w : ℕ} (hw0 : 0 < w) (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (rrClampDesCode ℓ w hw0 o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ X25519Pt) p o (rrClampDesLen ℓ w hw0) hb
      regC regQ regT regX (· = regFp) (.opt recvResultT) (rrClampTD ℓ w)
      (fun bs v => ∃ y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))).denote,
        bs = encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))) ∧
        v = clampOptRR w y) := by
  obtain ⟨hbChk, hbIte⟩ := blockAt_app hc (rrCheckBody_len_local w o)
  obtain ⟨hbr, hj, hbE, hbT⟩ := iteC_parts (p := p) hbIte
  have hlE := sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT)
    (adm_noTbl _ rfl) (o + 145 + 1)
  rw [hlE] at hbr hj hbT
  rw [List.length_singleton] at hj
  have hNQ := noQ_of_block hc (rrClamp_qfree ℓ w hw0 o)
  rw [rrClampDesCode_length] at hNQ
  refine desFOKNT_of_detBT M p o _ hb _ _ _ hNQ ?_
  rintro pre bs v ⟨y, rfl, rfl⟩
  let rr := y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt))
  set bsY := encode rr
  let tD0 := rrClampTD ℓ w bsY.length
  let lE := sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)
  obtain ⟨gChk, hChkBT⟩ := rrCheckBody_detBT_desPre (spec := spec) (hb := hb) (tD := tD0) hw4 M p
    pre rr (by dsimp only [tD0, rrClampTD, bsY, rr]; omega) hbChk
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  have ⟨_, _, _, _, _, _, hfit⟩ := hpre0
  set B₀ := c0.data.regs regHp + tD0
  let ChkPost (d : RAMCfg numRegs) : Prop :=
    d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ d.data.regs rZ = 0 ∧
    d.data.mem = c0.data.mem ∧ d.data.regs regFp = c0.data.regs regFp ∧
    d.data.regs regHp = c0.data.regs regHp ∧ d.data.regs regC = c0.data.regs regC ∧
    d.data.regs regT = c0.data.regs regT ∧ d.data.regs regQ = c0.data.regs regQ
  have hChkC0 := hChkBT.mono (Pre' := fun c => c = c0) (Q' := fun _ => ChkPost) (B' := fun _ => B₀)
    (fun _ ec => ec ▸ hpre0) (fun _ _ ec h => ec ▸ h) (fun _ _ ec => by subst ec; rfl) le_rfl
  by_cases hrr : rrFitsW w rr
  · rw [clampOptRR_eq_self hrr]
    have hvf := optRecvResult_valFitsW y hrr (fits_mono hfit (le_trans
      (self_le_ndesTD_local (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) w bsY.length)
      (by dsimp only [B₀, tD0, rrClampTD, bsY]; omega)))
    obtain ⟨_, hEB⟩ := sLayK_desFOKNT_exec (spec := spec) hw0 M p (o + 145 + 1) hb
      (.opt recvResultT) rfl hbE pre bsY y tD0 c0 (optRecvResult_layEnc ℓ X25519Pt y).symm
      hvf hpre0 (by dsimp only [tD0, rrClampTD]; omega)
    have hIte := DetBT.len_eq (detBT_ite_false (.eq rN rZ) (Pre := ChkPost) (B := fun _ => B₀) hbr hj hEB
      (fun _ _ ⟨hN, hZ, _⟩ => by simp [condHolds, hN, hZ, hrr])
      (fun _ _ ⟨_, _, hrest⟩ => by simpa [goto_data] using hrest)
      (fun _ _ _ => le_rfl)) (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hChkC0 hIte (fun _ _ _ hq => hq)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 145 + (lE + 2 + 1) = rrClampDesLen ℓ w hw0)
    exact ⟨_, hAll.mono (fun _ e => e)
      (fun c _ _ ⟨_, hp⟩ ec => by subst c; simpa [goto_data] using hp)
      (fun _ _ _ => le_rfl) (by dsimp only [tD0, rrClampTD, bsY]; omega)⟩
  · have hClamp : clampOptRR w y = none := by simp [clampOptRR, rr, hrr]
    rw [hClamp]
    have h0F : Fits w 0 := Nat.two_pow_pos w
    have hTB := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const regX 0] (o + 145 + lE + 2) hbT
      (Pre := fun d => d.data.mem = c0.data.mem ∧
        d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs regHp = c0.data.regs regHp)
      (B := fun _ => B₀) (fun _ _ => by simp [SafeAll, Safe, h0F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.eq rN rZ) (Pre := ChkPost) (B := fun _ => B₀) hbr hj hTB
      (fun _ _ ⟨hN, hZ, _⟩ => by simp [condHolds, hN, hZ, hrr])
      (fun _ _ ⟨_, _, hM, hFp, hHp, _⟩ => ⟨hM, hFp, hHp⟩) (fun _ _ _ => le_rfl))
      (rfl : lE + 2 + 1 = lE + 2 + 1)
    have hAll := DetBT.len_eq (detBT_seq hChkC0 hIte (fun _ _ _ hq => hq)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (rfl : 145 + (lE + 2 + 1) = rrClampDesLen ℓ w hw0)
    refine ⟨_, hAll.mono (fun _ e => e) (fun c _ _ ⟨⟨_, _, hM, hFp, hHp, _⟩, _⟩ ec => ?_)
      (fun _ _ _ => le_rfl)
      (by dsimp only [tD0, rrClampTD, bsY]; simp only [List.length_cons, List.length_nil]; omega)⟩
    subst c
    exact ⟨by simp +decide [goto_data, exec, set_regs, Compile.Interface.Repr],
      by simp +decide [goto_data, exec, set_regs, hHp],
      by simp +decide [goto_data, exec, set_regs, hHp],
      fun _ _ => by simp [goto_data, exec, hM],
      by simp +decide [goto_data, exec, set_regs, hFp]⟩

end ClampedDeserializers

/-! ## §3. Total Clamped 7-Tag `cliHop1QueryCodeTotal` & `CliHop1QueryCodecSpec` -/

section TotalQueryCodec

local notation "AtS" ℓ:max => atomicSig ℓ X25519Pt
local notation "AtO" ℓ:max => atomicPureOps ℓ X25519Pt
local notation "AIf" S:max ℓ:max w:max h:max => adapterCompileIfaceR S ℓ w h
local notation "AIfI" S:max ℓ:max w:max h:max => CliHop1Inst.adapterCompileIfaceR S ℓ w h
local notation "sEncA" ℓ:max => @sEnc (atomicSig ℓ X25519Pt) _
local notation "SIdx" ℓ:max w:max g:max => cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w g
local notation "SLay" ℓ:max t:max => sLay ℓ X25519Pt t (adm_noTbl _ rfl)
local notation "SDes" ℓ:max w:max h:max t:max =>
  sLayKDesCode ℓ (ptWidth X25519Pt) w X25519Pt h t (adm_noTbl _ rfl)
local notation "SLen" ℓ:max w:max h:max t:max =>
  sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt h t (adm_noTbl _ rfl)

/-- Total clamped 7-tag `QueryCode` on `adapterCompileIfaceR S ℓ w hw0` (`4 ≤ w`) at cap `capS`. -/
@[expose] noncomputable def cliHop1QueryCodeTotal (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (hw4 : 4 ≤ w) (capS : ℕ) : QueryCode (AIf S ℓ w hw0) where
  gQ g :=
    match g with
    | .inl (.inr (.inr .ki)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk (2 ^ 17)) (keyIndRespDesCode ℓ w X25519Pt hw4) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ctl)) =>
        let S0 := NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk (2 ^ 17)) (ctlClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .tr)) =>
        let S0 := SIdx ℓ w .tr
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (SDes ℓ w hw0 (.opt (B 32))) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ch)) =>
        let S0 := SIdx ℓ w .ch
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (SDes ℓ w hw0 (.opt (B 32))) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .dl)) =>
        let S0 := SIdx ℓ w .dl
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (rrClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ij)) =>
        let S0 := SIdx ℓ w .ij
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (rrClampDesCode ℓ w hw0) (5 + S0.len + 5) 6
    | .inl (.inr (.inr .cr)) =>
        let S0 := SIdx ℓ w .cr
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (optBaseTailDesCode w) (5 + S0.len + 5) 6
    | _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inr (.inr .ki)) =>
        (5 + (NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])).len + 5) + 6 +
          keyIndRespDesLen ℓ w X25519Pt hw4 + 14
    | .inl (.inr (.inr .ctl)) =>
        (5 + (NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])).len + 5) + 6 +
          ctlClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .tr)) => (5 + (SIdx ℓ w .tr).len + 5) + 6 + SLen ℓ w hw0 (.opt (B 32)) + 14
    | .inl (.inr (.inr .ch)) => (5 + (SIdx ℓ w .ch).len + 5) + 6 + SLen ℓ w hw0 (.opt (B 32)) + 14
    | .inl (.inr (.inr .dl)) => (5 + (SIdx ℓ w .dl).len + 5) + 6 + rrClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .ij)) => (5 + (SIdx ℓ w .ij).len + 5) + 6 + rrClampDesLen ℓ w hw0 + 14
    | .inl (.inr (.inr .cr)) => (5 + (SIdx ℓ w .cr).len + 5) + 6 + optBaseTailDesLen + 14
    | _ => 3
  rQ _ := 1
  XQ g x :=
    let qlen := (encode ((adapterWireBijR S ℓ w hw0).toQ g x)).length
    match g with
    | .inl (.inr (.inr .ki)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
        0 + 2 * (5 + S0.time x + 5) + (qlen + 2 ^ 17) + 2 ^ 17 + 5 + ndesSlopeAllTD (keyIndRespLay ℓ X25519Pt) w (2 ^ 17) + 14
    | .inl (.inr (.inr .ctl)) =>
        let S0 := NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
        0 + 2 * (5 + S0.time x + 5) + (qlen + 2 ^ 17) + 2 ^ 17 + 5 + ctlClampTD ℓ w (2 ^ 17) + 14
    | .inl (.inr (.inr .tr)) =>
        0 + 2 * (5 + (SIdx ℓ w .tr).time x + 5) + (qlen + capS) + capS + 5 + ndesTD (SLay ℓ (.opt (B 32))) w capS + 14
    | .inl (.inr (.inr .ch)) =>
        0 + 2 * (5 + (SIdx ℓ w .ch).time x + 5) + (qlen + capS) + capS + 5 + ndesTD (SLay ℓ (.opt (B 32))) w capS + 14
    | .inl (.inr (.inr .dl)) =>
        0 + 2 * (5 + (SIdx ℓ w .dl).time x + 5) + (qlen + capS) + capS + 5 + rrClampTD ℓ w capS + 14
    | .inl (.inr (.inr .ij)) =>
        0 + 2 * (5 + (SIdx ℓ w .ij).time x + 5) + (qlen + capS) + capS + 5 + rrClampTD ℓ w capS + 14
    | .inl (.inr (.inr .cr)) =>
        0 + 2 * (5 + (SIdx ℓ w .cr).time x + 5) + (qlen + capS) + capS + 5 + optBaseTailTD w capS + 14
    | _ => 0

/-- Unified 7-tag `TotalPrimOKC ∧ PrimOKCHT ∧ PrimCanonC` bundle on `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_allOn {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcap1 : 1 ≤ capS)
    (P : ∀ q : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain,
      (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Range q → Prop)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hPS : ∀ g x y, (@hop1ActiveTag S ℓ w hw0) g → P ⟨g, x⟩ y →
      cliHop1ShortAns S ℓ w hw0 capS g x y)
    (hBuf : ∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x, Q g x →
      qBufOK (encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain)).length
        (encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain))) :
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS
    let A := cliHop1AnsPred S ℓ w hw0 capS
    (∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) P w (@sEnc (atomicSig ℓ X25519Pt) _) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero))
        (fun x => B_cost * (adapterCompileIfaceR S ℓ w hw0).qCost g + qc.XQ g x)) ∧
    QueryCodeOKOnHT (O := O) P w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) A B_cost
      (@hop1ActiveTag S ℓ w hw0) qc ∧
    QueryCodeCanonOn (O := O) P Q qBufOK w (@sEnc (atomicSig ℓ X25519Pt) _) A B_cost
      (@hop1ActiveTag S ℓ w hw0) qc := by
  intro qc A
  rw [sEnc_eq_aEnc ℓ X25519Pt]
  let I := adapterCompileIfaceR S ℓ w hw0
  let Bij := adapterWireBijR S ℓ w hw0
  have hDomLaw : LawfulBitCodec (Σ g' : I.Tag, (I.dom g').denote) :=
    lawful_wireBij_domCodec Bij (lawful_adapterTarget_domain S ℓ)
  have hPt : ∀ pt : X25519Pt, (encode pt).length = ptWidth X25519Pt :=
    fun pt => (x25519Pt_encode_len_256 pt).trans x25519Pt_ptWidth_eq.symm
  have h2w17 : 2 * w + 3 ≤ 2 ^ 17 := by omega
  have hEach : ∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) P w (aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) ∧
      PrimOKCHT (O := O) P w RAMMacros.none (aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) ∧
      PrimCanonC (O := O) P Q qBufOK w (aEnc ℓ X25519Pt) A
        (qc.gQ g) (qc.lQ g) (qc.rQ g) (fun _ => Comp.query g (.var .zero)) (qc.XQ g) := by
    rintro ((⟨_, _⟩ | (s | g0)) | _) hg
    · exact hg.elim
    · exact nomatch s
    · have hMk : ∀ (g₀ : E2EAdapterTag) {cap : ℕ}
          (cl : (I.cod (.inl (.inr (.inr g₀)))).denote → (I.cod (.inl (.inr (.inr g₀)))).denote)
          (S0 : NSerS (S := atomicSig ℓ X25519Pt) w (aEnc ℓ X25519Pt) regQ 0
            (I.dom (.inl (.inr (.inr g₀)))) []) (hS0 : NSerST S0)
          {dCode : ℕ → RAMProgram numRegs} {dLen : ℕ} (hdLen : ∀ off, (dCode off).length = dLen)
          {tD : ℕ → ℕ} {Rel : List Bool → (I.cod (.inl (.inr (.inr g₀)))).denote → Prop}
          (ansL : (I.dom (.inl (.inr (.inr g₀)))).denote → (I.cod (.inl (.inr (.inr g₀)))).denote → ℕ),
          (∀ x, S0.bits x = encode (⟨.inl (.inr (.inr g₀)), x⟩ : (wireSpec I).Domain)) →
          (∀ x y, cliHop1ShortAns S ℓ w hw0 capS (.inl (.inr (.inr g₀))) x y ↔ ansL x y ≤ cap) →
          (∀ x y, A (.inl (.inr (.inr g₀))) x y → ansL x y ≤ cap) →
          (∀ x y, A (.inl (.inr (.inr g₀))) x y → cl y = y) →
          (∀ x y, cliHop1ShortAns S ℓ w hw0 capS (.inl (.inr (.inr g₀))) x y →
            A (.inl (.inr (.inr g₀))) x (cl y)) →
          (∀ p off hb, BlockAt p off (dCode off) →
            DesFOKNT (spec := wireSpec I) w RAMMacros.none (aEnc ℓ X25519Pt) p off dLen hb
              regC regQ regT regX (· = regFp) (I.cod (.inl (.inr (.inr g₀)))) tD Rel) →
          (∀ x y, (encode (⟨⟨.inl (.inr (.inr g₀)), x⟩, y⟩ :
              Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length =
            (encode (⟨.inl (.inr (.inr g₀)), x⟩ : (wireSpec I).Domain)).length + ansL x y) →
          (∀ x y, ansL x y ≤ cap → ∃ bs, Rel bs (cl y) ∧ bs.length ≤ cap ∧
            encode (⟨⟨.inl (.inr (.inr g₀)), x⟩, y⟩ :
              Σ q : (wireSpec I).Domain, (wireSpec I).Range q) =
              encode (⟨.inl (.inr (.inr g₀)), x⟩ : (wireSpec I).Domain) ++ bs) →
          Monotone tD → (@hop1ActiveTag S ℓ w hw0) (.inl (.inr (.inr g₀))) →
          let g := (.inl (.inr (.inr g₀)) : I.Tag)
          let gQ0 := codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk cap) dCode (5 + S0.len + 5) 6
          let lQ0 := (5 + S0.len + 5) + 6 + dLen + 14
          let XQ0 := fun x => 0 + 2 * (5 + S0.time x + 5) +
            ((encode (Bij.toQ g x)).length + cap) + cap + 5 + tD cap + 14
          TotalPrimOKC (O := O) P w (aEnc ℓ X25519Pt) A gQ0 lQ0 1 (fun _ => Comp.query (I := I) g (.var .zero)) XQ0 ∧
          PrimOKCHT (O := O) P w RAMMacros.none (aEnc ℓ X25519Pt) A gQ0 lQ0 1 (fun _ => Comp.query (I := I) g (.var .zero)) XQ0 ∧
          PrimCanonC (O := O) P Q qBufOK w (aEnc ℓ X25519Pt) A gQ0 lQ0 1 (fun _ => Comp.query (I := I) g (.var .zero)) XQ0 :=
        fun g₀ {cap} cl S0 hS0 {dCode dLen} hdLen {tD Rel} ansL hBits hShort hAcap hClEq hClA hDes hSigLen hRel hMono hg' =>
          queryPrimAll_stk_clamped (O := O) P Q qBufOK (cliHop1ShortAns S ℓ w hw0 capS) A hw0
            (.inl (.inr (.inr g₀))) cl S0 hS0 (desC := dCode) (lD := dLen) hdLen
            (L := fun x => (encode (Bij.toQ (.inl (.inr (.inr g₀))) x)).length + cap)
            (tD := tD) hBits (fun x => by simpa using hDomLaw ⟨.inl (.inr (.inr g₀)), x⟩ [])
            ansL hShort (fun x y hA => (hShort x y).2 (hAcap x y hA)) hClEq hClA
            (fun x y hP => hPS _ x y hg' hP) hDes hSigLen
            (fun x y hS => hRel x y ((hShort x y).1 hS))
            (fun x y hS => by rw [hSigLen x y]; exact Nat.add_le_add_left ((hShort x y).1 hS) _)
            hMono (hBuf _ hg')
      cases g0 with
      | ki =>
          exact hMk .ki id _ (NSerS.ofNSerI_t (keyIndChalSer_t (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]))
            (keyIndRespDesCode_length ℓ w X25519Pt hw4)
            (fun _ y => (encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length)
            (fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false] x)
            (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
            (fun p off hb hblk => keyIndResp_desFOKNT_slope hw4 RAMMacros.none p off hb hblk)
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ki x y, List.length_append]; rfl)
            (fun x y hS => ⟨_, rfl, hS, adapterWireBijR_sigma_split S ℓ w hw0 .ki x y⟩)
            (ndesSlopeAllTD_mono _ w) hg
      | ctl =>
          exact hMk .ctl (clampOptNat w) _
            (NSerS.ofNSerI_t (sidChalSer_t (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []))
            (ctlClampDesCode_length ℓ w hw0) (fun _ y => (encode (α := Option ℕ) y).length)
            (fun x => sidChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [] x)
            (fun _ _ => Iff.rfl) (fun _ _ hA => hA.trans h2w17)
            (fun _ _ hA => clampOptNat_eq_self hA) (fun _ y _ => clampOptNat_encode_le w y)
            (fun p off hb hblk => ctlClamp_desFOKNT hw0 RAMMacros.none p off hb hblk)
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ctl x y, List.length_append]; rfl)
            (fun x y hS => ⟨_, ⟨y, rfl, rfl⟩, hS, adapterWireBijR_sigma_split S ℓ w hw0 .ctl x y⟩)
            (ctlClampTD_mono ℓ w) hg
      | tr =>
          exact hMk .tr id _ (cliSessIdxSer_t w .tr)
            (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
            (fun _ y => (encode (α := Option Bytes) y).length)
            (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .tr x).trans (by rcases x with ⟨_, _, _, _⟩; rfl))
            (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
            (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD_local _ w)
              (sLayK_desFOKNT_of_fits hw0 hPt (.opt (B 32)) rfl rfl RAMMacros.none p off hb hblk))
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .tr x y, List.length_append]; rfl)
            (fun x y hS => ⟨encode (α := Option Bytes) y,
              by have hl := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt (B 32)) (adm_noTbl _ rfl) y
                 rcases y with _ | _ <;> exact hl.symm, hS, adapterWireBijR_sigma_split S ℓ w hw0 .tr x y⟩)
            (ndesTD_mono _ w) hg
      | ch =>
          exact hMk .ch id _ (cliSessIdxSer_t w .ch)
            (sLayKDesCode_length ℓ (ptWidth X25519Pt) w X25519Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
            (fun _ y => (encode (α := Option Bytes) y).length)
            (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ch x).trans (by rcases x with ⟨_, _, _, _, _⟩; rfl))
            (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
            (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD_local _ w)
              (sLayK_desFOKNT_of_fits hw0 hPt (.opt (B 32)) rfl rfl RAMMacros.none p off hb hblk))
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ch x y, List.length_append]; rfl)
            (fun x y hS => ⟨encode (α := Option Bytes) y,
              by have hl := sLay_layEnc (ℓ := ℓ) (Pt := X25519Pt) (.opt (B 32)) (adm_noTbl _ rfl) y
                 rcases y with _ | _ <;> exact hl.symm, hS, adapterWireBijR_sigma_split S ℓ w hw0 .ch x y⟩)
            (ndesTD_mono _ w) hg
      | dl =>
          exact hMk .dl (clampOptRR w) _ (cliSessIdxSer_t w .dl) (rrClampDesCode_length ℓ w hw0)
            (fun _ y => (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length)
            (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .dl x).trans (by rcases x with ⟨_, _, _⟩; rfl))
            (fun _ _ => Iff.rfl) (fun _ _ hA => hA.1) (fun _ _ hA => clampOptRR_eq_self hA.2)
            (fun _ y hS => ⟨(clampOptRR_encode_le hS).trans (max_le hcap1 le_rfl), clampOptRR_fits y⟩)
            (fun p off hb hblk => rrClamp_desFOKNT hw0 hw4 RAMMacros.none p off hb hblk)
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .dl x y, List.length_append]; rfl)
            (fun x y hS => ⟨_, ⟨y, rfl, rfl⟩, hS, adapterWireBijR_sigma_split S ℓ w hw0 .dl x y⟩)
            (rrClampTD_mono ℓ w) hg
      | ij =>
          exact hMk .ij (clampOptRR w) _ (cliSessIdxSer_t w .ij) (rrClampDesCode_length ℓ w hw0)
            (fun _ y => (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length)
            (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ij x).trans (by rcases x with ⟨_, _, _⟩; rfl))
            (fun _ _ => Iff.rfl) (fun _ _ hA => hA.1) (fun _ _ hA => clampOptRR_eq_self hA.2)
            (fun _ y hS => ⟨(clampOptRR_encode_le hS).trans (max_le hcap1 le_rfl), clampOptRR_fits y⟩)
            (fun p off hb hblk => rrClamp_desFOKNT hw0 hw4 RAMMacros.none p off hb hblk)
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .ij x y, List.length_append]; rfl)
            (fun x y hS => ⟨_, ⟨y, rfl, rfl⟩, hS, adapterWireBijR_sigma_split S ℓ w hw0 .ij x y⟩)
            (rrClampTD_mono ℓ w) hg
      | cr =>
          exact hMk .cr id _ (cliSessIdxSer_t w .cr) (optBaseTailDesCode_length w)
            (fun _ y => (encode (α := Option (GhostState Bytes)) y).length)
            (fun x => (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .cr x).trans (by rcases x with ⟨_, _⟩; rfl))
            (fun _ _ => Iff.rfl) (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ h => h)
            (fun p off hb hblk => optBaseTail_desFOKNT hw0 (aEnc ℓ X25519Pt) .ghostSt RAMMacros.none p off hb hblk)
            (fun x y => by rw [adapterWireBijR_sigma_split S ℓ w hw0 .cr x y, List.length_append]; rfl)
            (fun x y hS => ⟨match y with
              | none => [false]
              | some a => true :: encode (α := GhostState Bytes) a,
              by rcases y with _ | _ <;> rfl, by rcases y with _ | _ <;> exact hS,
              by rw [adapterWireBijR_sigma_split S ℓ w hw0 .cr x y]; rcases y with _ | _ <;> rfl⟩)
            (optBaseTailTD_mono w) hg
    · exact hg.elim
  refine ⟨fun g hg => (hEach g hg).1.mono_time (fun _ => Nat.le_add_left _ _),
    fun g hg => (hEach g hg).2.1.mono_time (fun _ => Nat.le_add_left _ _),
    fun g hg => let ⟨hl, hP0⟩ := (hEach g hg).2.2
      ⟨hl, fun Δ => let ⟨t, htb, hok⟩ := hP0 Δ; ⟨t, fun x ρ => (htb x ρ).trans (Nat.le_add_left _ _), hok⟩⟩⟩

/-- **`QueryCodeOKOnHT` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_okOnHT_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    QueryCodeOKOnHT (O := O) (hop1WireShortAns S ℓ w hw0) w RAMMacros.none
      (@sEnc (atomicSig ℓ X25519Pt) _) (cliHop1AnsPred S ℓ w hw0 capS) B_cost
      (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) (fun _ _ => False) (fun _ _ => True)
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP)
    (fun _ _ _ h => False.elim h)).2.1

/-- **`QueryCodeOKOn`** corollary at any `B_cost` (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_okOn {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    QueryCodeOKOn (O := O) w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _)
      (cliHop1AnsPred S ℓ w hw0 capS) B_cost (@hop1ActiveTag S ℓ w hw0)
      (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  fun g hg => (cliHop1QueryCodeTotal_okOnHT_wire (O := O) (B_cost := B_cost) hw4 hw192 hcapS g hg).toPrimOKC

/-- **`QueryCodeCanonOn` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_canonOn_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hBuf : ∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x, Q g x →
      qBufOK (encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain)).length
        (encode (⟨g, x⟩ : (wireSpec (adapterCompileIfaceR S ℓ w hw0)).Domain))) :
    QueryCodeCanonOn (O := O) (hop1WireShortAns S ℓ w hw0) Q qBufOK w
      (@sEnc (atomicSig ℓ X25519Pt) _) (cliHop1AnsPred S ℓ w hw0 capS) B_cost
      (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) Q qBufOK
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP) hBuf).2.2

/-- **`TotalPrimOKC` under `hop1WireShortAns` and `@sEnc`** (`18 * ℓ + 2 ^ 26 ≤ capS`). -/
theorem cliHop1QueryCodeTotal_totalOn_wire {S : Setup} {ℓ w capS B_cost : ℕ}
    {O : Ops (atomicSig ℓ X25519Pt)} {hw0 : 0 < w} (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hcapS : 18 * ℓ + 2 ^ 26 ≤ capS) :
    ∀ g, (@hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := O) (hop1WireShortAns S ℓ w hw0) w (@sEnc (atomicSig ℓ X25519Pt) _)
        (cliHop1AnsPred S ℓ w hw0 capS)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).lQ g)
        ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).rQ g)
        (fun _ => Comp.query g (.var .zero))
        (fun x => B_cost * (adapterCompileIfaceR S ℓ w hw0).qCost g +
          (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).XQ g x) :=
  (cliHop1QueryCodeTotal_allOn (O := O) (B_cost := B_cost) hw4 hw192 (by omega)
    (hop1WireShortAns S ℓ w hw0) (fun _ _ => False) (fun _ _ => True)
    (fun g x y _ hP => cliHop1ShortAns_of_wireShortAns S ℓ w hw0 hcapS g x y hP)
    (fun _ _ _ h => False.elim h)).1

/-- **`QueryR C` (`3 ≤ C`, in particular `QueryR 7`)** for `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_queryR {C : ℕ} (hC : 3 ≤ C) (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryR C (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) where
  req_le _ := by simpa [cliHop1QueryCodeTotal] using hC

private theorem flatMap_pair_len_total :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len_total bs]; omega

private theorem encode_nat_lt16_len_total {n : ℕ} (hn : n < 16) :
    (encode n).length ≤ 10 := by
  have h1 : (encode n).length = 2 * (natToBits n).length + 2 := by
    change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    rw [List.length_append, flatMap_pair_len_total]; rfl
  have h2 : (natToBits n).length ≤ 4 := by interval_cases n <;> simp [natToBits]
  omega

private theorem nserBranch_len_le_total {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S₀}
    {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B' : NSerI w enc lenR u (π ++ [true]))
    {la lb : ℕ} (ha : A.len ≤ la) (hb : B'.len ≤ lb) :
    (nserBranch h13 A B').len ≤ 2 * π.length + 4 + la + lb := by
  have hn := navCode_length_le π; rw [nserBranch_len]; omega

private theorem keyIndChalSer_tff_len_le_total {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (S : Setup) (w : ℕ) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 [true, false, false]).len ≤ 12500 := by
  let pre : List Bool := [true, false, false]
  have hArm : ∀ (tag : ℕ) (ht : tag < 16) (t : Ty (atomicSig ℓ Pt)) (hnt : tyFlat t = true)
      (π : List Bool) (B : ℕ), 156 + noTblLenB t π.length ≤ B →
      (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre tag t hnt (π := π)).len ≤ B := fun tag ht t hnt π B hB => by
    have h := compIdxFlatArm_len_le (ℓ := ℓ) (Pt := Pt) w h13 pre ht t hnt π
    have : pre.length = 3 := rfl; omega
  have hSid : ∀ (tag : ℕ) (ht : tag < 16) (π : List Bool) (hπ : π.length ≤ 14),
      (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 (pre ++ encode tag) π).len ≤ 2250 := by
    intro tag ht π hπ
    have h := sidChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w h13 (pre ++ encode tag) hπ
    have he := encode_nat_lt16_len_total ht; have hpre : pre.length = 3 := rfl
    rw [List.length_append, hpre] at h; omega
  have hBr : ∀ {t u : Ty (atomicSig ℓ Pt)} {π : List Bool}
      (A : NSerI w (aEnc ℓ Pt) lenR t (π ++ [true])) (B' : NSerI w (aEnc ℓ Pt) lenR u (π ++ [true]))
      (la M : ℕ), A.len ≤ la → B'.len ≤ M - (2 * π.length + 4 + la) →
      2 * π.length + 4 + la ≤ M → (nserBranch h13 A B').len ≤ M :=
    fun A B' _ _ ha hb hM => (nserBranch_len_le_total h13 A B' ha hb).trans (by omega)
  unfold keyIndChalSer
  refine hBr _ _ 300 12500 (hArm _ (by decide) _ _ _ 300 (by dsimp [noTblLenB, FinT]; omega)) ?_ (by decide)
  refine hBr _ _ 300 _ (hArm _ (by decide) _ _ _ 300 (by dsimp [noTblLenB, FinT]; omega)) ?_ (by decide)
  refine hBr _ _ 400 _ (hArm _ (by decide) _ _ _ 400 (by dsimp [noTblLenB, FinT]; omega)) ?_ (by decide)
  refine hBr _ _ 500 _ (hArm _ (by decide) _ _ _ 500 (by dsimp [noTblLenB, FinT]; omega)) ?_ (by decide)
  refine hBr _ _ 920 _ (hArm _ (by decide) _ _ _ 920 (by dsimp [noTblLenB, FinT, bundleT, PB, PU32]; omega)) ?_ (by decide)
  refine hBr _ _ 920 _ (hArm _ (by decide) _ _ _ 920 (by dsimp [noTblLenB, FinT, bundleT, PB, PU32]; omega)) ?_ (by decide)
  refine hBr _ _ 920 _ (hArm _ (by decide) _ _ _ 920 (by dsimp [noTblLenB, FinT, hdrT, PB, PU32]; omega)) ?_ (by decide)
  refine hBr _ _ 920 _ (hArm _ (by decide) _ _ _ 920 (by dsimp [noTblLenB, FinT, hdrT, PB, PU32]; omega)) ?_ (by decide)
  refine hBr _ _ 2250 _ (hSid _ (by decide) _ (by decide)) ?_ (by decide)
  refine hBr _ _ 400 _ (hArm _ (by decide) _ _ _ 400 (by dsimp [noTblLenB, PB]; omega)) ?_ (by decide)
  refine hBr _ _ 400 _ (hArm _ (by decide) _ _ _ 400 (by dsimp [noTblLenB]; omega)) ?_ (by decide)
  refine hBr _ _ 2250 _ (hSid _ (by decide) _ (by decide)) ?_ (by decide)
  exact hBr _ _ 400 _ (hArm _ (by decide) _ _ _ 400 (by dsimp [noTblLenB, PB]; omega))
    ((hArm _ (by decide) _ _ _ 500 (by dsimp [noTblLenB, FinT]; omega)).trans (by decide)) (by decide)

/-- **`QueryLOn 16384 hop1ActiveTag`** for `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_queryLOn (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (capS : ℕ) :
    QueryLOn 16384 (@hop1ActiveTag S ℓ w hw0) (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) := by
  have hSLay : ∀ (t : Ty (atomicSig ℓ X25519Pt)) (ht : adm ℓ X25519Pt t = true),
      sLayKDesLen ℓ (ptWidth X25519Pt) w X25519Pt hw0 t (adm_noTbl _ ht) ≤
        8 + ndesStaticLenB t + 1 := fun t ht => by
    unfold sLayKDesLen; rw [ndes_len_eq_static]
    have := ndesStaticLen_sLayK_le ℓ (ptWidth X25519Pt) X25519Pt t (adm_noTbl _ ht); omega
  rintro ((⟨_, _⟩ | (s | g0)) | _) hg
  · exact hg.elim
  · exact nomatch s
  · cases g0 with
    | ki =>
      have hS := keyIndChalSer_tff_len_le_total (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
      have hD := keyIndRespDesLen_le ℓ w X25519Pt hw4
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI] at hS hD ⊢; omega
    | ctl =>
      have hS := sidChalSer_len_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
        [true, false, true] (π := []) (by decide)
      have hD := hSLay (.opt .nat) rfl
      simp only [cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampDesLen, ndesStaticLenB,
        List.length_cons, List.length_nil] at hS hD ⊢; omega
    | tr =>
      have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .tr
      have hD := hSLay (.opt (B 32)) rfl
      simp only [cliHop1QueryCodeTotal, B, ndesStaticLenB] at hS hD ⊢; omega
    | ch =>
      have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .ch
      have hD := hSLay (.opt (B 32)) rfl
      simp only [cliHop1QueryCodeTotal, B, ndesStaticLenB] at hS hD ⊢; omega
    | dl =>
      have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .dl
      have hD := hSLay (.opt recvResultT) rfl
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, recvResultT, PlainT, B,
        ndesStaticLenB] at hS hD ⊢; omega
    | ij =>
      have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .ij
      have hD := hSLay (.opt recvResultT) rfl
      simp only [cliHop1QueryCodeTotal, rrClampDesLen, recvResultT, PlainT, B,
        ndesStaticLenB] at hS hD ⊢; omega
    | cr =>
      have hS := cliSessIdxSer_len_le (ℓ := ℓ) (Pt := X25519Pt) w .cr
      simp only [cliHop1QueryCodeTotal, optBaseTailDesLen] at hS ⊢; omega
  · exact hg.elim

private theorem sp_keyIndRespDesCode_total {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h32 : 32 ≤ N) (hwN : w ≤ N) (off : ℕ)
    (hoff : off + keyIndRespDesLen ℓ w Pt hw4 ≤ N) :
    (keyIndRespDesCode ℓ w Pt hw4 off).length = keyIndRespDesLen ℓ w Pt hw4 ∧
      SmallP N (keyIndRespDesCode ℓ w Pt hw4 off) :=
  ⟨keyIndRespDesCode_length ℓ w Pt hw4 off,
    sp_nwCode _ regC regQ regX off (by omega) hwN hoff
      (sp_ndes_all (aEnc ℓ Pt) (by omega) _ _ (off + 8)
        (le_trans (keyIndRespLay_frameMax_le ℓ Pt) h32)
        (by unfold keyIndRespDesLen at hoff; omega))⟩

/-- **`QueryW N` (`ExtWC`)** for `cliHop1QueryCodeTotal`. -/
theorem cliHop1QueryCodeTotal_queryW {S : Setup} {ℓ w capS N : ℕ} {hw0 : 0 < w} (hw4 : 4 ≤ w)
    (h17 : 2 ^ 17 ≤ N) (hwN : 2 * w + 3 ≤ N) (hcapS : capS ≤ N) (h8ell : 8 * ℓ ≤ N) :
    QueryW N (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS) where
  primW g := by
    have hStub : PrimW N (fun _ dst _ => storeSlot regX regD dst) 3 1 :=
      fun _ _ _ _ hd _ => ⟨rfl, sp_storeSlot_regX (by omega)⟩
    have h512 : 512 ≤ N := by omega
    have hkPt : ptWidth X25519Pt ≤ N := by rw [x25519Pt_ptWidth_eq]; omega
    have hwLe : w ≤ N := by omega
    have hSessSer : ∀ (gS : E2ESessionTag) (off : ℕ),
        off + (5 + (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).len + 5) ≤ N →
        (nwSerCodeS (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS) regX off).length =
          5 + (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS).len + 5 ∧
        SmallP N (nwSerCodeS (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w gS) regX off) :=
      fun gS off hoff => ⟨nwSerCodeS_length _ regX off,
        sp_nwSerCodeS _ regX off (by omega) hwLe (sp_cliSessIdxSer gS (off + 5) (by omega))⟩
    have hSess : ∀ (gS : E2ESessionTag) {dCode : ℕ → RAMProgram numRegs} {dLen : ℕ},
        (∀ off, off + dLen ≤ N → (dCode off).length = dLen ∧ SmallP N (dCode off)) →
        let S0 := SIdx ℓ w gS
        PrimW N (codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) dCode (5 + S0.len + 5) 6)
          ((5 + S0.len + 5) + 6 + dLen + 14) 1 := fun gS _ _ hDes =>
      primW_codeQueryNS (Nat.zero_le N) (hSessSer gS) (fun _ hoff => sp_zeroLenGuardBlk hcapS hoff) hDes
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · exact hStub
    · nomatch s
    · cases g0 with
      | ki =>
          simp +zeta only [cliHop1QueryCodeTotal]
          let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false])
          exact primW_codeQueryNS (Nat.zero_le N)
            (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
              sp_nwSerCodeS S0 regX off (by omega) hwLe
                (sp_keyIndChalSer S regQ_ge13 [true, false, false] (off + 5)
                  (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
            (fun _ hoff => sp_zeroLenGuardBlk h17 hoff)
            (fun off hoff => sp_keyIndRespDesCode_total hw4 (by omega) hwLe off hoff)
      | ctl =>
          simp +zeta only [cliHop1QueryCodeTotal]
          let S0 := NSerS.ofNSerI (sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [])
          exact primW_codeQueryNS (Nat.zero_le N)
            (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
              sp_nwSerCodeS S0 regX off (by omega) hwLe
                (sp_sidChalSer S regQ_ge13 [true, false, true] [] (off + 5)
                  (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
            (fun _ hoff => sp_zeroLenGuardBlk h17 hoff)
            (fun off hoff => sp_ctlClampDesCode hw0 h512 hwN h8ell off hoff)
      | tr | ch =>
          simp +zeta only [cliHop1QueryCodeTotal]
          exact hSess _ (fun off hoff => sp_sLayKDesCode_total hw0 h512 hwLe hkPt h8ell (.opt (B 32)) (adm_noTbl _ rfl) off hoff)
      | dl | ij =>
          simp +zeta only [cliHop1QueryCodeTotal]
          exact hSess _ (fun off hoff => sp_rrClampDesCode hw0 h512 hwLe h8ell off hoff)
      | cr =>
          simp +zeta only [cliHop1QueryCodeTotal]
          exact hSess .cr (fun off hoff => ⟨optBaseTailDesCode_length w off,
            sp_optBaseTailDesCode (by omega) hwLe (by unfold optBaseTailDesLen at hoff; omega)⟩)
    · exact hStub

/-- Concrete `CliHop1QueryCodecSpec S ℓ w hwWin` built on `cliHop1QueryCodeTotal` at
`capS := 18 * ℓ + 2 ^ 26` (`ℓ < 10 ^ 6`). -/
@[expose] noncomputable def cliHop1QueryCodecSpecTotal (S : Setup) (ℓ w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    CliHop1QueryCodecSpec S ℓ w hwWin where
  A := cliHop1AnsPred S ℓ w (hwPos hwWin) (18 * ℓ + 2 ^ 26)
  qc := cliHop1QueryCodeTotal S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  qc_ok := cliHop1QueryCodeTotal_okOn (hwFour hwWin) hwWin.2 le_rfl
  qc_w := cliHop1QueryCodeTotal_queryW (hwFour hwWin) (by norm_num)
    (by have := hwWin.2; omega) (by norm_num; omega) (by norm_num; omega)
  qc_l := cliHop1QueryCodeTotal_queryLOn S ℓ w (hwPos hwWin) (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  qc_r := cliHop1QueryCodeTotal_queryR (by decide) S ℓ w (hwPos hwWin) (hwFour hwWin)
    (18 * ℓ + 2 ^ 26)
  honest_to_A := cliHop1AnsPred_of_hop1HonestW S ℓ w (hwPos hwWin) hwWin.1 le_rfl

/-- `Hop1AnsPredSpec`-shaped 7-tag answer bounds for `cliHop1AnsPred S ℓ w hw0 (18 * ℓ + 2 ^ 26)`. -/
theorem cliHop1AnsPred_bounds (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    let A := cliHop1AnsPred S ℓ w hw0 (18 * ℓ + 2 ^ 26)
    (∀ x y, A (.inl (.inr (.inr .ki))) x y →
      (encode (keyIndRdec (ℓ := ℓ) (Pt := X25519Pt) y)).length ≤ 2 ^ 17) ∧
    (∀ x y, A (.inl (.inr (.inr .ctl))) x y → (encode (α := Option ℕ) y).length ≤ 2 * w + 3) ∧
    (∀ x y, A (.inl (.inr (.inr .tr))) x y → (encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
    (∀ x y, A (.inl (.inr (.inr .ch))) x y → (encode (α := Option Bytes) y).length ≤ 18 * ℓ + 2 ^ 26) ∧
    (∀ x y, A (.inl (.inr (.inr .dl))) x y →
      (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ 18 * ℓ + 2 ^ 26 ∧
      rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
    (∀ x y, A (.inl (.inr (.inr .ij))) x y →
      (encode (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))).length ≤ 18 * ℓ + 2 ^ 26 ∧
      rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := X25519Pt)))) ∧
    (∀ x y, A (.inl (.inr (.inr .cr))) x y →
      (encode (α := Option (GhostState Bytes)) y).length ≤ 18 * ℓ + 2 ^ 26) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem cliSessIdxSer_time_le_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : E2ESessionTag)
    (ix : (Ty.prod .nat ((e2eSessionTargetIface ℓ Pt).dom gS)).denote) :
    (cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).time ix ≤
      48 * ((cliSessIdxSer (ℓ := ℓ) (Pt := Pt) w gS).bits ix).length + 300 := by
  rcases ix with ⟨i, x'⟩
  have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .nat rfl [false] i
  have hc1 := flatTimeConst_le_B (S := atomicSig ℓ Pt) .nat [false]
  change (nserNat (w := w) (enc := aEnc ℓ Pt) regQ_ge13 [false]).time i ≤
    48 * ((nserNat (w := w) (enc := aEnc ℓ Pt) regQ_ge13 [false]).bits i).length +
      flatTimeConst (S := atomicSig ℓ Pt) .nat [false] at h1
  dsimp only [List.length_cons, List.length_nil, noTblConstB] at hc1
  have h2 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    ((e2eSessionTargetIface ℓ Pt).dom gS) (e2eSessDom_tyFlat gS) [true] x'
  have hc2 := flatTimeConst_le_B (S := atomicSig ℓ Pt) ((e2eSessionTargetIface ℓ Pt).dom gS) [true]
  cases gS <;>
    { dsimp only [e2eSessionTargetIface, PlainT, BV512, B, List.length_cons, List.length_nil,
        noTblConstB] at h2 hc2
      dsimp only [cliSessIdxSer, nsersProd, NSerS.ofNSerI, nserPrefixed, e2eSessChalPrefix,
        e2eSessionTargetIface, PlainT, BV512, B]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega }

private theorem keyIndRespLay_slope_const_le (ℓ : ℕ) (Pt : Type) :
    laySlopeAll (keyIndRespLay ℓ Pt) ≤ 250 ∧ layConstAll (keyIndRespLay ℓ Pt) ≤ 10000 := by
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, laySlopeAll, tagSlopeAll, layConstAll, tagConstAll, layK, Frame.size]
  decide

/-- `Hop1QueryXQSpec`-shaped `XQ` bounds for `cliHop1QueryCodeTotal` at `capS := 18 * ℓ + 2 ^ 26`. -/
theorem cliHop1QueryCodeTotal_xq_bounds (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) :
    let hw0 := hwPos hwWin
    let qc := cliHop1QueryCodeTotal S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
    let Bij := adapterWireBijR S ℓ w hw0
    let capS := 18 * ℓ + 2 ^ 26
    (∀ x, qc.XQ (.inl (.inr (.inr .ki))) x ≤
      97 * (encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000000) ∧
    (∀ g, (@hop1ActiveTag S ℓ w hw0) g → ∀ x,
      qc.XQ g x ≤ 130 * (encode (Bij.toQ g x)).length + 390 * capS + 60000000) := by
  intro hw0 qc Bij capS
  have hw192 : w ≤ 192 := hwWin.2
  have hKi : ∀ x, qc.XQ (.inl (.inr (.inr .ki))) x ≤
      97 * (encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length + 60000000 := by
    intro x
    have ht := keyIndChalSer_time_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
      [true, false, false] x
    have hb : ((keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false]).bits
        x).length = (encode (Bij.toQ (.inl (.inr (.inr .ki))) x)).length :=
      (congrArg List.length
        (keyIndChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, false] x)).trans rfl
    obtain ⟨hSlp, hCst⟩ := keyIndRespLay_slope_const_le ℓ X25519Pt
    rw [hb] at ht; dsimp only [Bij] at ht
    dsimp only [qc, Bij, cliHop1QueryCodeTotal, NSerS.ofNSerI, ndesSlopeAllTD]
    have hmul : (laySlopeAll (keyIndRespLay ℓ X25519Pt) + 2) * 2 ^ 17 ≤ 252 * 2 ^ 17 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hB32 : ndesTD (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) w capS ≤
      201 * (capS + 1) + 210 := by
    have hK := layK_sLay_le ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)
    have hKB : layKB (.opt (B (ℓ := ℓ) (Pt := X25519Pt) 32)) ≤ 200 := by dsimp only [B, layKB]; omega
    unfold ndesTD
    have := Nat.mul_le_mul_right (capS + 1)
      (show layK (sLay ℓ X25519Pt (.opt (B 32)) (adm_noTbl _ rfl)) + 1 ≤ 201 by omega); omega
  have hRR : rrClampTD ℓ w capS ≤ 383 * capS + 1400 := by
    have hK := layK_sLay_le ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)
    have hKB : layKB (.opt (recvResultT (ℓ := ℓ) (Pt := X25519Pt))) ≤ 350 := by
      dsimp only [recvResultT, PlainT, B, layKB]; omega
    unfold rrClampTD ndesTD
    have hMul := Nat.mul_le_mul_right (capS + 1)
      (show layK (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) + 1 ≤ 351 by omega)
    generalize (sLay ℓ X25519Pt (.opt recvResultT) (adm_noTbl _ rfl)) = L at hMul ⊢
    generalize capS = C at hMul ⊢; omega
  refine ⟨hKi, fun g hg x => ?_⟩
  rcases g with (⟨_, _⟩ | (s | g0)) | _
  · exact hg.elim
  · exact nomatch s
  · cases g0 with
    | ki => have hk := hKi x; omega
    | ctl =>
      have ht := sidChalSer_time_le (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13
        [true, false, true] (π := []) (by decide) x
      have hb : ((sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] []).bits
          x).length = (encode (Bij.toQ (.inl (.inr (.inr .ctl))) x)).length :=
        (congrArg List.length
          (sidChalSer_bits (ℓ := ℓ) (Pt := X25519Pt) S w regQ_ge13 [true, false, true] [] x)).trans rfl
      have hK := layK_sLay_le ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)
      have hKB : layKB (.opt (Ty.nat (S := atomicSig ℓ X25519Pt))) ≤ 100 := by
        dsimp only [layKB]; omega
      have hnd := ndesTD_mono (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) w
        (Nat.min_le_right (2 ^ 17) (2 * w + 3))
      rw [hb] at ht; dsimp only [Bij] at ht
      dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, NSerS.ofNSerI, ctlClampTD] at hnd ⊢
      have hmul : (layK (sLay ℓ X25519Pt (.opt .nat) (adm_noTbl _ rfl)) + 1) * (2 * w + 3 + 1) ≤
          101 * 390 := Nat.mul_le_mul (by omega) (by omega)
      unfold ndesTD at hnd ⊢; omega
    | tr =>
      have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .tr x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .tr).bits x = encode (Bij.toQ (.inl (.inr (.inr .tr))) x) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .tr x).trans (by rcases x with ⟨_, _, _, _⟩; rfl)
      rw [hb] at ht; dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal] at hB32 ht ⊢; omega
    | ch =>
      have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .ch x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ch).bits x = encode (Bij.toQ (.inl (.inr (.inr .ch))) x) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ch x).trans (by rcases x with ⟨_, _, _, _, _⟩; rfl)
      rw [hb] at ht; dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal] at hB32 ht ⊢; omega
    | dl =>
      have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .dl x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .dl).bits x = encode (Bij.toQ (.inl (.inr (.inr .dl))) x) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .dl x).trans (by rcases x with ⟨_, _, _⟩; rfl)
      rw [hb] at ht; dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal] at hRR ht ⊢; omega
    | ij =>
      have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .ij x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .ij).bits x = encode (Bij.toQ (.inl (.inr (.inr .ij))) x) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .ij x).trans (by rcases x with ⟨_, _, _⟩; rfl)
      rw [hb] at ht; dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal] at hRR ht ⊢; omega
    | cr =>
      have ht := cliSessIdxSer_time_le_local (ℓ := ℓ) (Pt := X25519Pt) w .cr x
      have hb : (cliSessIdxSer (ℓ := ℓ) (Pt := X25519Pt) w .cr).bits x = encode (Bij.toQ (.inl (.inr (.inr .cr))) x) :=
        (cliSessIdxSer_bits (ℓ := ℓ) (Pt := X25519Pt) w .cr x).trans (by rcases x with ⟨_, _⟩; rfl)
      rw [hb] at ht; dsimp only [qc, Bij, capS, cliHop1QueryCodeTotal, optBaseTailTD] at ht ⊢; omega
  · exact hg.elim

/-- `CliHop1Inst`-typed `QueryCodeOKOnHT` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_okOnHT_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ} :
    let hw0 := hwPos hwWin; let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    QueryCodeOKOnHT (O := AtO ℓ) (ShortAnsAt (wireSpec (AIfI S ℓ w hw0)) (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
      w RAMMacros.none (sEncA ℓ) qcSpec.A B_cost (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) qcSpec.qc :=
  cliHop1QueryCodeTotal_okOnHT_wire (hwFour hwWin) hwWin.2 le_rfl

/-- `CliHop1Inst`-typed `QueryCodeCanonOn` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_canonOn_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ}
    (Q : ∀ g : (AIfI S ℓ w (hwPos hwWin)).Tag, ((AIfI S ℓ w (hwPos hwWin)).dom g).denote → Prop)
    (qBufOK : ℕ → List Bool → Prop)
    (hBuf : ∀ g, (@CliHop1Inst.hop1ActiveTag S ℓ w (hwPos hwWin)) g → ∀ x, Q g x →
      qBufOK (encode (⟨g, x⟩ : (wireSpec (AIfI S ℓ w (hwPos hwWin))).Domain)).length
        (encode (⟨g, x⟩ : (wireSpec (AIfI S ℓ w (hwPos hwWin))).Domain))) :
    let hw0 := hwPos hwWin; let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    QueryCodeCanonOn (O := AtO ℓ) (ShortAnsAt (wireSpec (AIfI S ℓ w hw0)) (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
      Q qBufOK w (sEncA ℓ) qcSpec.A B_cost (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) qcSpec.qc :=
  cliHop1QueryCodeTotal_canonOn_wire (hwFour hwWin) hwWin.2 le_rfl Q qBufOK hBuf

/-- `CliHop1Inst`-typed `TotalPrimOKC` corollary for `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1QueryCodeTotal_totalOn_inst (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) {B_cost : ℕ} :
    let hw0 := hwPos hwWin; let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ g, (@CliHop1Inst.hop1ActiveTag S ℓ w hw0) g →
      TotalPrimOKC (O := AtO ℓ) (ShortAnsAt (wireSpec (AIfI S ℓ w hw0)) (ansW ∘ (CliHop1Inst.adapterWireIsoR S ℓ w hw0).toQ))
        w (sEncA ℓ) qcSpec.A (qcSpec.qc.gQ g) (qcSpec.qc.lQ g) (qcSpec.qc.rQ g)
        (fun _ => Comp.query g (.var .zero)) (fun x => B_cost * (AIfI S ℓ w hw0).qCost g + qcSpec.qc.XQ g x) :=
  cliHop1QueryCodeTotal_totalOn_wire (hwFour hwWin) hwWin.2 le_rfl

end TotalQueryCodec

/-! ## §4. Re-exported `SimpleComp` Alias -/

abbrev SimpleComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) : Prop :=
  Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.SimpleComp c

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
