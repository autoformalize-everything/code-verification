/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Form1.KeyIndKindHSize
import Computational.Proofs.WordRAM.Form1.KeyIndShcrHSize

/-!
# Tight Raw-Program Statistics for all 3 `KeyInd` Reductions (`PqMFTightRawKeyInd`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd

open OracleSpec
open CodeSize (compLitW wideBits wideSum)
open CodeSizeCompile (GenW SmallP)
open CodeSizeDepth (ExtWOp compOpW)
open CompCompile (ExtCodeC compLen compReq compileComp)
open CompileRed (PhaseCode RedCode compilePhase)
open CompileRed2 (RedCode2)
open CompileSim (compileRedB)
open CompileSim2 (compileRed2B)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open ExprCompile (ExtCode)
open Form1.KeyIndKindHSize (fgKeyInd1KeyGapDhKindAtomicProgH_size_le
  sigKeyInd1KeyKindAtomicProgH_size_le)
open Form1.KeyIndShcrHSize (shcrKeyInd1KeyKindAtomicProgH_size_le)
open Form1.KindFuel (withKindFuels withKindFuels2)
open Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR2 querySerReSamp tightWidths)
open Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG keyIndPqMFRedsTOf)
open Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncR)
open Form1.Pqxdh.CanonKiTruncStats (canonKiTGdh_phase_boundsG canonKiTSig_phase_boundsG
  canonKiTrunc_bounds)
open Form1.Pqxdh.Desc (compQueries compSamps natFieldBits_two_pow_20_le)
open Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatReSamp)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampIn2 size_clampIn1_le
  size_clampIn2_le)
open Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels bits_stepCostBudget_le_408_of_unboundedSide
  canonKiShcrHNatRC2Of fits_of_le_two_pow_20 keyIndAnsCap)
open Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le pqECNatAuthSigDdhG pqECNatReSampG)
open Form1.Pqxdh.UnboundedAssembly (UnboundedSide)
open Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2 pqSigDdhToAuthC pqSigDdhToAuthR)
open Interface (regFp regHp)
open MacroWord.Ser (sEnc)
open Native.Des (LayW)
open Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Native.Layout (Lay)
open Native.PqAnsBridge (PqIfaceAnsBridge)
open Native.PqPhaseCodec (boolLay_phaseDesLen fin2Pair_pbPair_phaseDesLen layW_bool layW_fin2Pair
  layW_keyIndQ layW_pb layW_pbPair natCdPC natCdPC_size_wide natFin2PC natFin2PC_size_wide
  natFinishPC natFinishPC_size_wide natHandlePC natHandlePC_size_wide natInitPC
  natInitPC_size_wide natPrePC natPrePC_size_wide natResPC natResPC_size_wide
  pbPairLay_phaseDesLen pbPairSer_root_len pbPqLay_phaseDesLen pbSer_len sp_pbPairSer sp_pbSer
  sp_unitSer unitSer_len)
open Native.PqPhaseLaySer (boolLay fin2PairLay keyIndQLay keyIndQLay_layMaxK keyIndQLay_noList
  keyIndQLay_phaseDesLen_le keyIndRSer keyIndRSer_pre_len_le keyIndRSer_root_len_le pbPairLay
  pbPairSer pbPqLay pbSer preSumSer sp_keyIndRSer unitSer)
open Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqAuthSigDdhQuerySer)
open Native.SerI (NSerI)
open Phase (regLen)
open PqAuthMFTable (pqAuthEMF pqAuthEMF_extWOp_1954)
open PqMFDescTight (pqEMF_extWOp_1954)
open PqMFTable (pqEMF)
open PqMFTightAuth (PhaseShiftOK pqAuthTightCompLen)
open PqMFTightAuthCodec (wordsFor_fb_hb2M_le_two_pow_192)
open PqMFTightKeyInd (KStats NatPhaseOK canonKiPrim_bounds canonKiShcrH_phase_bounds compKSB
  compKSB_clampPhase1 compKSB_clampPhase3 compKS_bounds_of_ksb compLitW_le_two_size_nodes
  compLitW_reSampC compOpW_reSampC compQueries_reSampC compSamps_reSampC
  compileComp_pqECNat_genW_shift gdhH_finish_ksb gdhH_handle_ksb gdhH_init_ksb
  genW_pqNatQuery_shift pqOpW1954 shcrKH_chDone_ksb shcrKH_finish_ksb shcrKH_handlePost_ksb
  shcrKH_handlePre_ksb shcrKH_resume_ksb shcrK_init_ksb sigH_finish_ksb sigH_handle_ksb
  sigH_init_ksb wordCap_bounds_of_w64)
open PqMFTightNoQHM (PhaseCodeNoQHM QuerySerNoQHM compilePhase_counts_pqAuthEMF_G
  compilePhase_counts_pqEMF compilePhase_counts_pqEMF_G noQHM_keyIndRSer noQHM_natCdPC
  noQHM_natFin2PC noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC noQHM_natPrePC
  noQHM_natResPC noQHM_pbPairSer noQHM_pbSer noQHM_pqAuthPrimQuerySer noQHM_pqAuthSigDdhQuerySer
  noQHM_unitSer)
open PqMFTightReloc (RawStats1 RawStats2 countHalt countMacro countQuery)
open PqSampR (pqSampR)
open ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open UnifSamp (wordCap)
open _root_.MainSecurity (BitCodec Fits natFieldBits)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction GameCodec Iface
  TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface
  reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)

/-! ## §1. Shared Polymorphic `GenW` & Phase Raw-Statistics Combinators -/

section SharedCombinators

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

local notation "ECG(" w "," f "," hI "," Sr "," cg ")" => pqECNatReSampG w (by omega) f hI Sr cg
local notation "ECN(" w "," f "," hI "," Sr "," cap ")" => pqECNatReSamp w (by omega) f hI Sr cap

theorem compileComp_ext_pqECNatG_genW_shift {N₀ N w : Nat} {capG : I.Tag → Nat}
    (E : ExtCode pqAtomicOps) (wOp : AtomicPureOp → Nat)
    (hw : 64 ≤ w) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hEW : ExtWOp N₀ wOp E) (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w E (ECG(w, f, hI, Sr, capG)) cm)
        (compLen E (ECG(w, f, hI, Sr, capG)) cm) (compReq E (ECG(w, f, hI, Sr, capG)) cm)
        (compLitW cm + compOpW wOp cm + compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) :=
  AutoCompileMiscPqTight.compileComp_asmExtCodeC_atomicSmp_genW E wOp hw (by omega) hN₀ hwN₀ hNN
    hwc hEW f hI (Form1.Pqxdh.PqQuerySerG.nativeQueryCodeG (querySerReSamp Sr f) (by omega) capG)
    (fun g _ _ _ _ hE => genW_pqNatQuery_shift (by omega) (by omega) hwN₀ hNN (hcap g) (querySerReSamp Sr f) g hE)

private theorem compilePhase_raw_pqEMF_core {N₀ N w cP Wpc dstMax : Nat}
    {f : SampFn I} (EC : ExtCodeC pqAtomicOps (reSampI I f)) {pc : PhaseCode}
    (hN₀ : 15 ≤ N₀) (hpc : NatPhaseOK N₀ cP Wpc dstMax pc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) EC cm ≤ N₀) (hl : cP + compLen (pqEMF w) EC cm ≤ N₀)
    (hG : GenW N₀ (compileComp w (pqEMF w) EC cm) (compLen (pqEMF w) EC cm) (compReq (pqEMF w) EC cm)
      (compLitW cm + compOpW pqOpW1954 cm + compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)))
    (hC : let p := compilePhase w (pqEMF w) EC pc cm
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0) :
    let p := compilePhase w (pqEMF w) EC pc cm
    p.length ≤ cP + compLen (pqEMF w) EC cm + 1 ∧
      wideSum N₀ p ≤ Wpc + compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) ∧
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 := by
  obtain ⟨hplen, hwTot⟩ := AutoCompileMiscPqTight.compilePhase_raw_of_genW (pqEMF w) EC pc cm hN₀
    hpc.len_le hpc.wide_le hpc.offs_le (by have := hpc.dst_le; omega) (by have := hpc.len_le; omega) hG
  exact ⟨hplen, by omega, hC.1, hC.2.1, hC.2.2⟩

private theorem compilePhase_raw_pqEMF_G {N₀ N w cP Wpc dstMax : Nat} {capG : I.Tag → Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (hSr : QuerySerNoQHM Sr) {pc : PhaseCode} (hpc : NatPhaseOK N₀ cP Wpc dstMax pc)
    (hno : PhaseCodeNoQHM pc) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) (ECG(w, f, hI, Sr, capG)) cm ≤ N₀)
    (hl : cP + compLen (pqEMF w) (ECG(w, f, hI, Sr, capG)) cm ≤ N₀) :
    let p := compilePhase w (pqEMF w) (ECG(w, f, hI, Sr, capG)) pc cm
    p.length ≤ cP + compLen (pqEMF w) (ECG(w, f, hI, Sr, capG)) cm + 1 ∧
      wideSum N₀ p ≤ Wpc + compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) ∧
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_raw_pqEMF_core (N := N) (ECG(w, f, hI, Sr, capG)) (by omega) hpc cm hd hl
    (compileComp_ext_pqECNatG_genW_shift (pqEMF w) pqOpW1954 hw hN₀ hwN₀ hNN
      (pqEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) hwc hcap f hI Sr cm)
    (compilePhase_counts_pqEMF_G (by omega) f hI Sr hSr capG pc hno cm)

theorem compilePhase_raw_pqEMF {N₀ N w cap cP Wpc dstMax : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (hSr : QuerySerNoQHM Sr) {pc : PhaseCode} (hpc : NatPhaseOK N₀ cP Wpc dstMax pc)
    (hno : PhaseCodeNoQHM pc) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hd : dstMax + compReq (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ N₀)
    (hl : cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm ≤ N₀) :
    let p := compilePhase w (pqEMF w) (ECN(w, f, hI, Sr, cap)) pc cm
    p.length ≤ cP + compLen (pqEMF w) (ECN(w, f, hI, Sr, cap)) cm + 1 ∧
      wideSum N₀ p ≤ Wpc + compLitW cm + compOpW pqOpW1954 cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) ∧
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 :=
  compilePhase_raw_pqEMF_core (N := N) (ECN(w, f, hI, Sr, cap)) (by omega) hpc cm
    hd hl (compileComp_pqECNat_genW_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr cm)
    (compilePhase_counts_pqEMF (by omega) f hI Sr hSr pc hno cm)

theorem compilePhase_raw_pqAuthEMF_G {N₀ N w cP Wpc : Nat} {capG : I.Tag → Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : ∀ g, capG g ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (hSr : QuerySerNoQHM Sr) (pc : PhaseCode) (hno : PhaseCodeNoQHM pc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hpc : PhaseShiftOK N₀ cP Wpc (compLen (pqAuthEMF w) (ECG(w, f, hI, Sr, capG)) cm)
      (compReq (pqAuthEMF w) (ECG(w, f, hI, Sr, capG)) cm) pc) :
    let p := compilePhase w (pqAuthEMF w) (ECG(w, f, hI, Sr, capG)) pc cm
    p.length ≤ cP + compLen (pqAuthEMF w) (ECG(w, f, hI, Sr, capG)) cm + 1 ∧
      wideSum N₀ p ≤ Wpc + 4 * cm.size + 41 * pqAuthTightCompLen cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) ∧
      countQuery p = compQueries cm ∧ countHalt p = compQueries cm + 1 ∧ countMacro p = 0 := by
  obtain ⟨hplen, hwTot⟩ := AutoCompileMiscPqTight.compilePhase_raw_of_genW (pqAuthEMF w)
    (ECG(w, f, hI, Sr, capG)) pc cm (by omega) hpc.len_le hpc.wide_le hpc.offs_le hpc.req_le hpc.pre_body_le
    (compileComp_ext_pqECNatG_genW_shift (pqAuthEMF w) (fun _ => 1954) hw hN₀ hwN₀ hNN
      (pqAuthEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) hwc hcap f hI Sr cm)
  obtain ⟨hcq, hch, hcm⟩ := compilePhase_counts_pqAuthEMF_G (by omega) f hI Sr hSr capG pc hno cm
  have h1 := Nat.add_le_add (Nat.add_le_add_left (AutoCompileMiscPqTight.compLitW_le_4_size cm) Wpc)
    (PqMFTightAuth.compOpW_1954_le_tightLen cm)
  exact ⟨hplen, hwTot.trans (by
    simpa only [Nat.add_assoc] using
      Nat.add_le_add_right (Nat.add_le_add_right h1 (compSamps cm * (47 * natFieldBits N)))
        (compQueries cm * (5 * natFieldBits N))), hcq, hch, hcm⟩

end SharedCombinators

section RawStatsOf

local notation "cPh(" w "," E "," EC "," pc "," cm ")" => compilePhase w E EC pc cm

theorem rawStats1_of_compileRedB {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (Bm w : Nat) (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat) {N₀ L1 L2 L3 W Q H M : Nat}
    (h1 : (cPh(w, E, EC, rc.init, R.init)).length ≤ L1)
    (h2 : (cPh(w, E, EC, rc.step, R.handle)).length ≤ L2)
    (h3 : (cPh(w, E, EC, rc.fin, R.finish)).length ≤ L3)
    (hW : wideSum N₀ (cPh(w, E, EC, rc.init, R.init)) + wideSum N₀ (cPh(w, E, EC, rc.step, R.handle)) +
          wideSum N₀ (cPh(w, E, EC, rc.fin, R.finish)) ≤ W)
    (hQ : countQuery (cPh(w, E, EC, rc.init, R.init)) + countQuery (cPh(w, E, EC, rc.step, R.handle)) +
          countQuery (cPh(w, E, EC, rc.fin, R.finish)) ≤ Q)
    (hH : countHalt (cPh(w, E, EC, rc.init, R.init)) + countHalt (cPh(w, E, EC, rc.step, R.handle)) +
          countHalt (cPh(w, E, EC, rc.fin, R.finish)) ≤ H)
    (hM : countMacro (cPh(w, E, EC, rc.init, R.init)) + countMacro (cPh(w, E, EC, rc.step, R.handle)) +
          countMacro (cPh(w, E, EC, rc.fin, R.finish)) ≤ M) :
    RawStats1 N₀ L1 L2 L3 W Q H M (withKindFuels (compileRedB Bm w E EC R rc) ks) :=
  ⟨rfl, h1, h2, h3, hW, hQ, hH, hM⟩

theorem rawStats2_of_compileRed2B {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (Bm w : Nat) (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I) (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat) {N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M : Nat}
    (h1 : (cPh(w, E, EC, rc.init, R.init)).length ≤ L1) (h2 : (cPh(w, E, EC, rc.pre, R.handlePre)).length ≤ L2)
    (h3 : (cPh(w, E, EC, rc.cd, R.chDone)).length ≤ L3) (h4 : (cPh(w, E, EC, rc.res, R.resume)).length ≤ L4)
    (h5 : (cPh(w, E, EC, rc.post, R.handlePost)).length ≤ L5) (h6 : (cPh(w, E, EC, rc.fin, R.finish)).length ≤ L6)
    (hW : wideSum N₀ (cPh(w, E, EC, rc.init, R.init)) + wideSum N₀ (cPh(w, E, EC, rc.pre, R.handlePre)) +
          wideSum N₀ (cPh(w, E, EC, rc.cd, R.chDone)) + wideSum N₀ (cPh(w, E, EC, rc.res, R.resume)) +
          wideSum N₀ (cPh(w, E, EC, rc.post, R.handlePost)) + wideSum N₀ (cPh(w, E, EC, rc.fin, R.finish)) ≤ W)
    (hQ1 : countQuery (cPh(w, E, EC, rc.init, R.init)) + countQuery (cPh(w, E, EC, rc.pre, R.handlePre)) +
           countQuery (cPh(w, E, EC, rc.cd, R.chDone)) ≤ Q1)
    (hQ2 : countQuery (cPh(w, E, EC, rc.res, R.resume)) + countQuery (cPh(w, E, EC, rc.post, R.handlePost)) +
           countQuery (cPh(w, E, EC, rc.fin, R.finish)) ≤ Q2)
    (hH1 : countHalt (cPh(w, E, EC, rc.init, R.init)) + countHalt (cPh(w, E, EC, rc.pre, R.handlePre)) +
           countHalt (cPh(w, E, EC, rc.cd, R.chDone)) ≤ H1)
    (hH2 : countHalt (cPh(w, E, EC, rc.res, R.resume)) + countHalt (cPh(w, E, EC, rc.post, R.handlePost)) +
           countHalt (cPh(w, E, EC, rc.fin, R.finish)) ≤ H2)
    (hM : countMacro (cPh(w, E, EC, rc.init, R.init)) + countMacro (cPh(w, E, EC, rc.pre, R.handlePre)) +
          countMacro (cPh(w, E, EC, rc.cd, R.chDone)) + countMacro (cPh(w, E, EC, rc.res, R.resume)) +
          countMacro (cPh(w, E, EC, rc.post, R.handlePost)) + countMacro (cPh(w, E, EC, rc.fin, R.finish)) ≤ M) :
    RawStats2 N₀ L1 L2 L3 L4 L5 L6 W Q1 Q2 H1 H2 M
      (withKindFuels2 (compileRed2B Bm w E EC R rc) ksPre ksPost) :=
  ⟨rfl, h1, h2, h3, h4, h5, h6, hW, hQ1, hQ2, hH1, hH2, hM⟩

end RawStatsOf

/-! ## §2. `NatPhaseOK (2 ^ 20)` Helpers & All 3 `KeyInd` Raw Statistics -/

section KeyIndRaw

local notation "NOK" => NatPhaseOK (2 ^ 20) 12000
private abbrev NSer (w : Nat) (t : Ty pqAtomicSig) (π : List Bool) :=
  NSerI (S := pqAtomicSig) w sEnc regLen t π

private theorem natPhaseOK20_of1 {FB dst cL m : Nat} {pc : PhaseCode} (hFB : FB ≤ 2 ^ 192)
    (hSW : pc.pre.length + pc.suf.length = cL ∧
      wideSum (2 ^ 20) pc.pre + wideSum (2 ^ 20) pc.suf = wideBits (2 ^ 20) (.const regFp FB) ∧
      ∀ k ∈ pc.offs, k ≤ m)
    (hcL : cL ≤ 12000) (hdst : pc.dst ≤ dst) (hm : m ≤ 2 ^ 20 := by decide) : NOK 388 dst pc :=
  ⟨hSW.1 ▸ hcL, hSW.2.1 ▸ AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 20) regFp hFB,
   fun k hk => le_trans (hSW.2.2 k hk) hm, hdst⟩

private theorem natInitPC_phaseOK20 {w FB HB room xMax lB tD tS dst : Nat}
    (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hdst : dst ≤ 680000) (hlB : lB ≤ 905000) {Xt At} (LX : Lay Xt) (hLX : LayW w LX)
    (hnX : NoListLay LX = true) (hkX : layMaxK LX ≤ 2 ^ 20) (hdX : layPhaseDesLen LX ≤ 5000)
    (SA : NSer w At []) (hsA : SA.len ≤ 5000)
    (hspA : ∀ o, o + SA.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SA.code o)) :
    NOK 776 dst (natInitPC (by omega) FB HB room xMax lB tD tS LX hLX SA dst) := by
  obtain ⟨_, _, hoffs⟩ := natInitPC_size_wide (N₀ := 2 ^ 20) (dst := dst)
    (by omega) (by decide) (by omega) FB HB room xMax lB tD tS LX hLX hnX hkX SA
    (by omega) hspA (by omega)
  have := AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 20) regHp hHB
  have := AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 20) regFp hFB
  exact ⟨by omega, by omega, fun k hk => le_trans (hoffs k hk) (by decide), le_rfl⟩

private theorem kiPhaseStats_of {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface pqAtomicSig T} {I' : Iface pqAtomicSig T'} (f : SampFn I')
    {Γ t} {c : Comp pqAtomicOps I Γ t} {c' : Comp pqAtomicOps I' Γ t} {K : KStats} {mulQ : Nat}
    (hc : compKSB K c = true)
    (hCan : compSamps c' = compSamps c ∧ compQueries c' = compQueries c ∧
      compLitW c' = compLitW c ∧ compOpW pqOpW1954 c' ≤ compOpW pqOpW1954 c + mulQ * compQueries c) :
    compLitW (reSampC f c') ≤ 2 * c.size + 2 * K.nodes ∧
      compOpW pqOpW1954 (reSampC f c') ≤ K.opW + mulQ * K.qrys ∧
      compSamps (reSampC f c') ≤ K.samps ∧ compQueries (reSampC f c') ≤ K.qrys := by
  obtain ⟨_, _, _, hQ, hO⟩ := compKS_bounds_of_ksb hc; change compOpW pqOpW1954 c ≤ K.opW at hO
  have := compLitW_le_two_size_nodes c; have := Nat.mul_le_mul_left mulQ hQ
  simp only [compSamps_reSampC, compQueries_reSampC, compLitW_reSampC, compOpW_reSampC]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem raw1_descBits_20 {L1 L2 L3 W Q H D : Nat}
    {R : _root_.MainSecurity.OracleRAMTransducer}
    (st : RawStats1 (2 ^ 20) L1 L2 L3 W Q H 0 R)
    (hL1 : L1 ≤ 2 ^ 20) (hL2 : L2 ≤ 2 ^ 20) (hL3 : L3 ≤ 2 ^ 20)
    (hD : (L1 + L2 + L3 + 3) * 69 + W + 39 ≤ D) : R.descBits ≤ D := by
  have hd := st.descBits_le (by decide) hL1 hL2 hL3; have := natFieldBits_two_pow_20_le
  have hmul := Nat.mul_le_mul_left (L1 + L2 + L3 + 3) (show max 44 (25 + natFieldBits (2 ^ 20)) ≤ 69 by omega)
  rw [Nat.add_mul] at hmul; omega

private abbrev kiTrR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (w : Nat) (hw0 : 0 < w)
    (R₀ : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :=
  reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR R₀))

private theorem kiTrunc1_rawStats_generic {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {w L1 L2 L3 W Q H : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (R₀ : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hpc1 : NOK 776 3 rc.init) (hpc2 : NOK 388 3 rc.step) (hpc3 : NOK 388 3 rc.fin)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    {K1 K2 K3 : KStats} (hk1 : compKSB K1 R₀.init = true) (hk2 : compKSB K2 R₀.handle = true)
    (hk3 : compKSB K3 R₀.finish = true) (hSz : R₀.size ≤ 18500000)
    (hl1 : compLen (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).init + 12001 ≤ L1 ∧
      3 + compReq (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).init ≤ 2 ^ 20 ∧
      compLen (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).handle + 12001 ≤ L2 ∧
      3 + compReq (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).handle ≤ 2 ^ 20 ∧
      compLen (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).finish + 12001 ≤ L3 ∧
      3 + compReq (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (kiTrR w (by omega) R₀).finish ≤ 2 ^ 20)
    (hL20 : L1 ≤ 2 ^ 20 ∧ L2 ≤ 2 ^ 20 ∧ L3 ≤ 2 ^ 20 := by decide)
    (hW : 1552 + 2 * 18500000 + 2 * (K1.nodes + K2.nodes + K3.nodes) + (K1.opW + K2.opW + K3.opW) +
      7816 * (K1.qrys + K2.qrys + K3.qrys) + (K1.samps + K2.samps + K3.samps) * (47 * 386) +
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) ≤ W := by decide)
    (hQ : K1.qrys + K2.qrys + K3.qrys ≤ Q := by decide) (hH : Q + 3 ≤ H := by decide) :
    RawStats1 (2 ^ 20) L1 L2 L3 W Q H 0
      (withKindFuels (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
        (kiTrR w (by omega) R₀) rc) ks) := by
  have hw0 : 0 < w := by omega
  let R := kiTrR w hw0 R₀
  obtain ⟨hN₀, hwN₀, hNN, _, hnfbN⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 4 * 2 ^ 15) hw (by decide)).1
  have hcapG : ∀ g, auSigDdhCapG (2 ^ 15) g ≤ wordCap w := fun g =>
    le_trans (auSigDdhCapG_le (by decide) g) (le_trans (by decide) hNN)
  have mkP : ∀ {Γ t Wpc L} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
      (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) Γ t)
      (_ : cm = reSampC (pqBaseSampFn w hw0) (canonKiTruncC tightWidths (pqSigDdhToAuthC c)))
      (pc : PhaseCode) {K : KStats},
      NOK Wpc 3 pc → PhaseCodeNoQHM pc → compKSB K c = true →
      compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) cm + 12001 ≤ L → L ≤ 2 ^ 20 →
      3 + compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) cm ≤ 2 ^ 20 →
      let p := compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) pc cm
      p.length ≤ L ∧ wideSum (2 ^ 20) p ≤ Wpc + 2 * c.size + 2 * K.nodes + K.opW +
        7816 * K.qrys + K.samps * (47 * 386) + K.qrys * (5 * 386) ∧
      countQuery p ≤ K.qrys ∧ countHalt p ≤ K.qrys + 1 ∧ countMacro p = 0 := by
    intro Γ t Wpc L c cm hcm pc K hpc hno hk hll hL hrr; subst hcm
    dsimp only [pqECNatAuthSigDdhG] at hll hrr ⊢
    obtain ⟨_, _, _, _, pm⟩ := compilePhase_raw_pqEMF_G hw hw192 hN₀ hwN₀ hNN le_rfl hcapG
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) hpc hno _ hrr (by omega)
    obtain ⟨_, _, cS, cQ, cW, cO⟩ := canonKiTrunc_bounds tightWidths c
    obtain ⟨_, _, s0, q0⟩ := kiPhaseStats_of (pqBaseSampFn w hw0) hk ⟨cS, cQ, cW, cO⟩
    have := Nat.mul_le_mul s0 (Nat.mul_le_mul_left 47 hnfbN)
    have := Nat.mul_le_mul q0 (Nat.mul_le_mul_left 5 hnfbN)
    exact ⟨by omega, by omega, by omega, by omega, pm⟩
  obtain ⟨pl1, pw1, pq1, ph1, pm1⟩ := mkP R₀.init R.init rfl rc.init hpc1 hno1 hk1 hl1.1 hL20.1 hl1.2.1
  obtain ⟨pl2, pw2, pq2, ph2, pm2⟩ := mkP R₀.handle R.handle rfl rc.step hpc2 hno2 hk2 hl1.2.2.1 hL20.2.1 hl1.2.2.2.1
  obtain ⟨pl3, pw3, pq3, ph3, pm3⟩ := mkP R₀.finish R.finish rfl rc.fin hpc3 hno3 hk3 hl1.2.2.2.2.1 hL20.2.2 hl1.2.2.2.2.2
  have hSzSum : R₀.init.size + R₀.handle.size + R₀.finish.size = R₀.size := rfl
  have hDist : (K1.samps + K2.samps + K3.samps) * (47 * 386) =
      K1.samps * (47 * 386) + K2.samps * (47 * 386) + K3.samps * (47 * 386) ∧
      (K1.qrys + K2.qrys + K3.qrys) * (5 * 386) =
      K1.qrys * (5 * 386) + K2.qrys * (5 * 386) + K3.qrys * (5 * 386) := ⟨by ring, by ring⟩
  exact rawStats1_of_compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) R rc ks
    pl1 pl2 pl3
    (le_trans (Nat.add_le_add (Nat.add_le_add pw1 pw2) pw3) (by clear * - hSz hSzSum hDist hW; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add pq1 pq2) pq3) (by clear * - hQ; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add ph1 ph2) ph3) (by clear * - hQ hH; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add (le_of_eq pm1) (le_of_eq pm2)) (le_of_eq pm3)) le_rfl)

private theorem keyInd_handlePC_ok {S : Setup} {w FB room xMax lB tD tS : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000) :
    NOK 388 3 (natHandlePC (by omega) FB room xMax lB tD tS (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w []) 3) := by
  have := keyIndQLay_phaseDesLen_le S; have := keyIndRSer_root_len_le w
  exact natPhaseOK20_of1 hFB (natHandlePC_size_wide (N₀ := 2 ^ 20) (dst := 3) (by omega) (by decide)
    (by omega) FB room xMax lB tD tS (keyIndQLay S) (layW_keyIndQ S hw) (keyIndQLay_noList S)
    (by rw [keyIndQLay_layMaxK]; decide) (keyIndRSer w []) (by omega) (sp_keyIndRSer []) (by omega))
    (by omega) le_rfl

private theorem keyInd_finBoolPC_ok {w FB room xMax lB tD tS : Nat} {Ot}
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000)
    (SO : NSer w Ot []) (hSO : SO.len ≤ 5000) (hsp : ∀ o, o + SO.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SO.code o)) :
    NOK 388 3 (natFinishPC hw0 FB room xMax lB tD tS boolLay (layW_bool w) SO 3) :=
  natPhaseOK20_of1 hFB (natFinishPC_size_wide (N₀ := 2 ^ 20) (dst := 3) hw0 (by decide) (by omega)
    FB room xMax lB tD tS boolLay (layW_bool w) rfl (by decide) SO (by decide) hsp
    (by rw [boolLay_phaseDesLen]; omega)) (by rw [boolLay_phaseDesLen]; omega) le_rfl

private theorem clampIn1_size_le_18500000 {ι κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (R₀ : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (hSz : R₀.size ≤ reductionSizeBudget + 2 ^ 12 * _root_.ReductionDsl.bits (_root_.SignalPqxdh.Security.stepCostBudget S b))
    (hCl : clampExprSize 1 rIn ≤ 64 := by decide) :
    (clampIn1 R₀).size ≤ 18500000 := by
  have := bits_stepCostBudget_le_408_of_unboundedSide hs
  have h0 := size_clampIn1_le R₀; have hr : reductionSizeBudget = 2 ^ 24 := rfl; omega

theorem keyInd_sig_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    RawStats1 (2 ^ 20) 14801 729001 12501 42060000 268 271 0 (keyIndPqMFRedsTOf S b hs.1.1 n F).sig := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  obtain ⟨hl1, hr1, hl2, hr2, hl3, hr3⟩ := canonKiTSig_phase_boundsG S b (m := 2 ^ 15) hs.1.1
  dsimp only [keyIndPqMFRedsTOf, canonKiTSigR] at hl1 hr1 hl2 hr2 hl3 hr3 ⊢
  exact kiTrunc1_rawStats_generic hs.1.1 hs.1.2 (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))
    (canonKiTSigNatRCG S b hs.1.1 n F) F.sigKs
    (natInitPC_phaseOK20 hs.1.1 hs.1.2 hFB hHB (by decide) (le_trans hl1 (by decide))
      (pbPqLay 32) (layW_pb hw8 32) rfl (by decide) (by rw [pbPqLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (keyInd_handlePC_ok hs.1.1 hs.1.2 hFB (le_trans hl2 (by decide)))
    (keyInd_finBoolPC_ok hw0 hs.1.2 hFB (le_trans hl3 (by decide)) (pbPairSer w 1569 64 [])
      (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 []))
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_keyIndRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbPairSer w 1569 64 []) 3)
    (compKSB_clampPhase1 (sigH_init_ksb S b)) (sigH_handle_ksb S b) (sigH_finish_ksb S b)
    (clampIn1_size_le_18500000 hs _ (sigKeyInd1KeyKindAtomicProgH_size_le S b))
    ⟨Nat.add_le_add_right hl1 12001, le_trans (Nat.add_le_add_left hr1 3) (by decide),
     Nat.add_le_add_right hl2 12001, le_trans (Nat.add_le_add_left hr2 3) (by decide),
     Nat.add_le_add_right hl3 12001, le_trans (Nat.add_le_add_left hr3 3) (by decide)⟩

theorem keyInd_sig_raw_descBits_le {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 94300000 :=
  raw1_descBits_20 (keyInd_sig_rawStats hs F) (by decide) (by decide) (by decide) (by decide)

theorem keyInd_gdh_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    RawStats1 (2 ^ 20) 22501 727941 35221 42600000 280 283 0 (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  obtain ⟨hl1, hr1, hl2, hr2, hl3, hr3⟩ := canonKiTGdh_phase_boundsG S b (m := 2 ^ 15) hs.1.1
  dsimp only [keyIndPqMFRedsTOf, canonKiTGdhR] at hl1 hr1 hl2 hr2 hl3 hr3 ⊢
  exact kiTrunc1_rawStats_generic hs.1.1 hs.1.2 (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))
    (canonKiTGdhNatRCG S b hs.1.1 n F) F.gdhKs
    (natInitPC_phaseOK20 hs.1.1 hs.1.2 hFB hHB (by decide) (le_trans hl1 (by decide))
      (pbPairLay 32 32) (layW_pbPair hw8 32 32) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide)
      (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []))
    (keyInd_handlePC_ok hs.1.1 hs.1.2 hFB (le_trans hl2 (by decide)))
    (keyInd_finBoolPC_ok hw0 hs.1.2 hFB (le_trans hl3 (by decide)) (pbSer w 32 [])
      (by rw [pbSer_len]; decide) (sp_pbSer 32 []))
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_keyIndRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 32 []) 3)
    (compKSB_clampPhase1 (gdhH_init_ksb S b)) (gdhH_handle_ksb S b) (gdhH_finish_ksb S b)
    (clampIn1_size_le_18500000 hs _ (fgKeyInd1KeyGapDhKindAtomicProgH_size_le S b))
    ⟨Nat.add_le_add_right hl1 12001, le_trans (Nat.add_le_add_left hr1 3) (by decide),
     Nat.add_le_add_right hl2 12001, le_trans (Nat.add_le_add_left hr2 3) (by decide),
     Nat.add_le_add_right hl3 12001, le_trans (Nat.add_le_add_left hr3 3) (by decide)⟩

theorem keyInd_gdh_raw_descBits_le {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 96900000 :=
  raw1_descBits_20 (keyInd_gdh_rawStats hs F) (by decide) (by decide) (by decide) (by decide)

private theorem natPrePC_ok20 {w FB room xMax lB tD tS : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000) {Qt Rt Ct} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (hnQ : NoListLay LQ = true) (hkQ : layMaxK LQ ≤ 2 ^ 20) (hdQ : layPhaseDesLen LQ ≤ 7100)
    (SR : NSer w Rt [true]) (SC : NSer w Ct [true]) (hsR : SR.len ≤ 3500) (hsC : SC.len ≤ 200)
    (hspR : ∀ o, o + SR.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SR.code o))
    (hspC : ∀ o, o + SC.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SC.code o)) :
    NOK 388 3 (natPrePC hw0 FB room xMax lB tD tS LQ hLQ SR SC 3) := by
  have hps : (preSumSer SR SC).len = 1 + (1 + ((12 + SC.len) + 2 + (12 + SR.len))) := rfl
  exact natPhaseOK20_of1 hFB (natPrePC_size_wide (N₀ := 2 ^ 20) (dst := 3) hw0 (by decide)
    (by omega) FB room xMax lB tD tS LQ hLQ hnQ hkQ SR SC (by omega) hspR hspC
    (by rw [hps]; omega)) (by rw [hps]; omega) le_rfl

private theorem natCdPC_ok20 {w FB room xMax lB tD tS : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000) {Bt Ct} (LB : Lay Bt) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 20) (hdB : layPhaseDesLen LB ≤ 5000)
    (SC : NSer w Ct []) (hsC : SC.len ≤ 5000) (hsp : ∀ o, o + SC.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SC.code o)) :
    NOK 388 3 (natCdPC hw0 FB room xMax lB tD tS LB hLB SC 3) :=
  natPhaseOK20_of1 hFB (natCdPC_size_wide (N₀ := 2 ^ 20) (dst := 3) hw0 (by decide) (by omega)
    FB room xMax lB tD tS LB hLB hnB hkB SC (by omega) hsp (by omega)) (by omega) le_rfl

private theorem natResPC_ok20 {w FB room xMax lB tD tS : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000) {It At} (LI : Lay It) (hLI : LayW w LI)
    (hnI : NoListLay LI = true) (hkI : layMaxK LI ≤ 2 ^ 20) (hdI : layPhaseDesLen LI ≤ 5000)
    (SA : NSer w At []) (hsA : SA.len ≤ 5000) (hsp : ∀ o, o + SA.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SA.code o)) :
    NOK 388 3 (natResPC hw0 FB room xMax lB tD tS LI hLI SA 3) :=
  natPhaseOK20_of1 hFB (natResPC_size_wide (N₀ := 2 ^ 20) (dst := 3) hw0 (by decide) (by omega)
    FB room xMax lB tD tS LI hLI hnI hkI SA (by omega) hsp (by omega)) (by omega) le_rfl

private theorem natFin2PC_ok20 {w FB room xMax lB tD tS : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 905000) {B1 B2 Ot} (LB : Lay (.prod B1 B2)) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 20) (hdB : layPhaseDesLen LB ≤ 5000)
    (SO : NSer w Ot []) (hsO : SO.len ≤ 5000) (hsp : ∀ o, o + SO.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SO.code o)) :
    NOK 388 3 (natFin2PC hw0 FB room xMax lB tD tS LB hLB SO 3) :=
  natPhaseOK20_of1 hFB (natFin2PC_size_wide (N₀ := 2 ^ 20) (dst := 3) hw0 (by decide) (by omega)
    FB room xMax lB tD tS LB hLB hnB hkB SO (by omega) hsp (by omega)) (by omega) le_rfl

private abbrev kiPrR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (w : Nat) (hw0 : 0 < w)
    (R₀ : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :=
  reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R₀))

local notation "ECPr(" w "," cap ")" => pqECNatAuthPrim w (by omega) cap

private theorem kiPrim2_rawStats_generic {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w cap : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w cap)
    (R₀ : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hpc : NOK 776 3 rc.init ∧ NOK 388 3 rc.pre ∧ NOK 388 3 rc.cd ∧
      NOK 388 3 rc.res ∧ NOK 388 3 rc.post ∧ NOK 388 3 rc.fin)
    (hno : PhaseCodeNoQHM rc.init ∧ PhaseCodeNoQHM rc.pre ∧ PhaseCodeNoQHM rc.cd ∧
      PhaseCodeNoQHM rc.res ∧ PhaseCodeNoQHM rc.post ∧ PhaseCodeNoQHM rc.fin)
    {K1 K2 K3 K4 K5 K6 : KStats}
    (hks : compKSB K1 R₀.init = true ∧ compKSB K2 R₀.handlePre = true ∧ compKSB K3 R₀.chDone = true ∧
      compKSB K4 R₀.resume = true ∧ compKSB K5 R₀.handlePost = true ∧ compKSB K6 R₀.finish = true)
    (hSz : R₀.size ≤ 18500000)
    (hlr : let R := kiPrR w (by omega) R₀; let EC := ECPr(w, cap)
      compLen (pqEMF w) EC R.init ≤ 2500 ∧ compReq (pqEMF w) EC R.init ≤ 1500 ∧
      compLen (pqEMF w) EC R.handlePre ≤ 445000 ∧ compReq (pqEMF w) EC R.handlePre ≤ 150000 ∧
      compLen (pqEMF w) EC R.chDone ≤ 100 ∧ compReq (pqEMF w) EC R.chDone ≤ 200 ∧
      compLen (pqEMF w) EC R.resume ≤ 52000 ∧ compReq (pqEMF w) EC R.resume ≤ 18000 ∧
      compLen (pqEMF w) EC R.handlePost ≤ 396000 ∧ compReq (pqEMF w) EC R.handlePost ≤ 140000 ∧
      compLen (pqEMF w) EC R.finish ≤ 4000 ∧ compReq (pqEMF w) EC R.finish ≤ 1200)
    (hNodes : K1.nodes + K2.nodes + K3.nodes + K4.nodes + K5.nodes + K6.nodes ≤ 40000 := by decide)
    (hOpW : K1.opW + K2.opW + K3.opW + K4.opW + K5.opW + K6.opW ≤ 1450000 := by decide)
    (hSamps : K1.samps + K2.samps + K3.samps + K4.samps + K5.samps + K6.samps ≤ 125 := by decide)
    (hQrys1 : K1.qrys + K2.qrys + K3.qrys ≤ 172 := by decide)
    (hQrys2 : K4.qrys + K5.qrys + K6.qrys ≤ 168 := by decide) :
    RawStats2 (2 ^ 20) 14501 457001 12101 64001 408001 16001 42200000 172 168 175 171 0
      (withKindFuels2 (compileRed2B 35 w (pqEMF w) (ECPr(w, cap)) (kiPrR w (by omega) R₀) rc) ksPre ksPost) := by
  have hw0 : 0 < w := by omega
  let R := kiPrR w hw0 R₀
  obtain ⟨hN₀, hwN₀, hNN, hcapN, hnfbN⟩ := wordCap_bounds_of_w64 hw hw192 hcap
  obtain ⟨hpc1, hpc2, hpc3, hpc4, hpc5, hpc6⟩ := hpc
  obtain ⟨hno1, hno2, hno3, hno4, hno5, hno6⟩ := hno
  obtain ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩ := hks
  obtain ⟨hl1, hr1, hl2, hr2, hl3, hr3, hl4, hr4, hl5, hr5, hl6, hr6⟩ := hlr
  have mkP : ∀ {Γ t Wpc L} (c : Comp pqAtomicOps pqPrimIface Γ t)
      (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t)
      (_ : cm = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c)))
      (pc : PhaseCode) {K : KStats},
      NOK Wpc 3 pc → PhaseCodeNoQHM pc → compKSB K c = true →
      compLen (pqEMF w) (pqECNatAuthPrim w hw0 cap) cm ≤ L → L + 12001 ≤ 2 ^ 20 →
      compReq (pqEMF w) (pqECNatAuthPrim w hw0 cap) cm ≤ 200000 →
      let p := compilePhase w (pqEMF w) (pqECNatAuthPrim w hw0 cap) pc cm
      p.length ≤ L + 12001 ∧ wideSum (2 ^ 20) p ≤ Wpc + 2 * c.size + 2 * K.nodes + K.opW +
        1954 * K.qrys + K.samps * (47 * 386) + K.qrys * (5 * 386) ∧
      countQuery p ≤ K.qrys ∧ countHalt p ≤ K.qrys + 1 ∧ countMacro p = 0 := by
    intro Γ t Wpc L c cm hcm pc K hpc hno hk hll hL hrr; subst hcm
    dsimp only [pqECNatAuthPrim] at hll hrr ⊢
    obtain ⟨_, _, _, _, pm⟩ := compilePhase_raw_pqEMF hw hw192 hN₀ hwN₀ hNN le_rfl hcapN
      (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) hpc hno _
      (le_trans (Nat.add_le_add_left hrr 3) (by decide)) (le_trans (Nat.add_le_add_left hll 12000) (by omega))
    obtain ⟨_, _, cS, cQ, cW, cO⟩ := canonKiPrim_bounds tightWidths c
    obtain ⟨_, _, s0, q0⟩ := kiPhaseStats_of (pqBaseSampFn w hw0) hk ⟨cS, cQ, cW, cO⟩
    have := Nat.mul_le_mul s0 (Nat.mul_le_mul_left 47 hnfbN)
    have := Nat.mul_le_mul q0 (Nat.mul_le_mul_left 5 hnfbN)
    exact ⟨by omega, by omega, by omega, by omega, pm⟩
  obtain ⟨pl1, pw1, pq1, ph1, pm1⟩ := mkP R₀.init R.init rfl rc.init hpc1 hno1 hk1 hl1 (by decide) (le_trans hr1 (by decide))
  obtain ⟨pl2, pw2, pq2, ph2, pm2⟩ := mkP R₀.handlePre R.handlePre rfl rc.pre hpc2 hno2 hk2 hl2 (by decide) (le_trans hr2 (by decide))
  obtain ⟨pl3, pw3, pq3, ph3, pm3⟩ := mkP R₀.chDone R.chDone rfl rc.cd hpc3 hno3 hk3 hl3 (by decide) (le_trans hr3 (by decide))
  obtain ⟨pl4, pw4, pq4, ph4, pm4⟩ := mkP R₀.resume R.resume rfl rc.res hpc4 hno4 hk4 hl4 (by decide) (le_trans hr4 (by decide))
  obtain ⟨pl5, pw5, pq5, ph5, pm5⟩ := mkP R₀.handlePost R.handlePost rfl rc.post hpc5 hno5 hk5 hl5 (by decide) (le_trans hr5 (by decide))
  obtain ⟨pl6, pw6, pq6, ph6, pm6⟩ := mkP R₀.finish R.finish rfl rc.fin hpc6 hno6 hk6 hl6 (by decide) (le_trans hr6 (by decide))
  have hSzSum : R₀.init.size + R₀.handlePre.size + R₀.chDone.size + R₀.resume.size + R₀.handlePost.size + R₀.finish.size = R₀.size := rfl
  exact rawStats2_of_compileRed2B 35 w (pqEMF w) (pqECNatAuthPrim w hw0 cap) R rc ksPre ksPost
    pl1 pl2 pl3 pl4 pl5 pl6
    (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add pw1 pw2) pw3) pw4) pw5) pw6)
      (by clear * - hSz hSzSum hNodes hOpW hSamps hQrys1 hQrys2; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add pq1 pq2) pq3) (by clear * - hQrys1; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add pq4 pq5) pq6) (by clear * - hQrys2; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add ph1 ph2) ph3) (by clear * - hQrys1; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add ph4 ph5) ph6) (by clear * - hQrys2; omega))
    (le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      pm1.le pm2.le) pm3.le) pm4.le) pm5.le) pm6.le) (by decide))

theorem keyInd_shcr_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    RawStats2 (2 ^ 20) 14501 457001 12101 64001 408001 16001 42200000 172 168 175 171 0
      (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  obtain ⟨hw64, hw192⟩ := hs.1
  have hw0 : 0 < w := by omega
  have hw8 : 8 ≤ w := by omega
  have hcap : Fits w keyIndAnsCap := (fits_of_le_two_pow_20 (c := keyIndAnsCap) hw64 (by decide)).1
  have hlr := canonKiShcrH_phase_bounds S b (cap := keyIndAnsCap) hw64
  have hk1 := compKSB_clampPhase1 (shcrK_init_ksb S b)
  have hk4 := compKSB_clampPhase3 (shcrKH_resume_ksb S b)
  have hk6 := compKSB_clampPhase3 (shcrKH_finish_ksb S b)
  let H := shcrKeyInd1KeyKindAtomicProgH S b; let rc := canonKiShcrHNatRC2Of S b hw64 n F
  exact kiPrim2_rawStats_generic hw64 hw192 hcap (clampIn2 H) rc F.shcrKsPre F.shcrKsPost
    ⟨natInitPC_phaseOK20 hw64 hw192 hFB hHB (by decide) (le_trans hlr.1 (by decide))
        (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) rfl (by decide)
        (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
     natPrePC_ok20 hw0 hw192 hFB (le_trans hlr.2.2.1 (by decide))
        (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S) (by rw [keyIndQLay_layMaxK]; decide)
        (keyIndQLay_phaseDesLen_le S) (keyIndRSer w [true]) (pbSer w 1568 [true])
        (le_trans (keyIndRSer_pre_len_le w) (by decide)) (by rw [pbSer_len]; decide)
        (sp_keyIndRSer [true]) (sp_pbSer 1568 [true]),
     natCdPC_ok20 hw0 hw192 hFB (le_trans hlr.2.2.2.2.1 (by decide)) boolLay (layW_bool w) rfl (by decide)
        (by rw [boolLay_phaseDesLen]; decide) (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []),
     natResPC_ok20 hw0 hw192 hFB (le_trans hlr.2.2.2.2.2.2.1 (by decide))
        (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide)
        (keyIndRSer w []) (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer []),
     keyInd_handlePC_ok hw64 hw192 hFB (le_trans hlr.2.2.2.2.2.2.2.2.1 (by decide)),
     natFin2PC_ok20 hw0 hw192 hFB (le_trans hlr.2.2.2.2.2.2.2.2.2.2.1 (by decide))
        (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair hw8 32 1568)) rfl (by decide)
        (by rw [fin2Pair_pbPair_phaseDesLen]; decide) (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 [])⟩
    ⟨noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3,
     noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_keyIndRSer w [true]) (noQHM_pbSer w 1568 [true]) 3,
     noQHM_natCdPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3,
     noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_keyIndRSer w []) 3,
     noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_keyIndRSer w []) 3,
     noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3⟩
    ⟨hk1, shcrKH_handlePre_ksb S b, shcrKH_chDone_ksb S b,
     hk4, shcrKH_handlePost_ksb S b, hk6⟩
    (by have := bits_stepCostBudget_le_408_of_unboundedSide hs
        have h0 := size_clampIn2_le H; have := shcrKeyInd1KeyKindAtomicProgH_size_le S b
        have hr : reductionSizeBudget = 2 ^ 24 := rfl; dsimp only [H, clampExprSize] at h0 ⊢; omega)
    hlr

theorem keyInd_shcr_raw_descBits_le {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr.descBits ≤ 109300000 := by
  have := (keyInd_shcr_rawStats hs F).descBits_le
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have := natFieldBits_two_pow_20_le
  have := Nat.mul_le_mul_left (14501 + 457001 + 12101 + 64001 + 408001 + 16001 + 6)
    (show max 44 (25 + natFieldBits (2 ^ 20)) ≤ 69 by omega)
  omega

end KeyIndRaw

end Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
