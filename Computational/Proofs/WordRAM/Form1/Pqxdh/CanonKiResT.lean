/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.WordRAM.Form1.KeyIndKindHSize

/-!
# Truncating `KeyInd` Static Size Bounds, Resource Assembly, & Abstract Bridges (`CanonKiResT`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (KStats NatPhaseOK
  canonKiSigDdh_bounds compKSB compKSB_clampPhase1 gdhH_finish_ksb gdhH_handle_ksb
  gdhH_init_ksb pqOpW1954 pqTightCompLen sigH_finish_ksb sigH_handle_ksb sigH_init_ksb
  wordCap_bounds_of_w64)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyIndT (KiTNormBounds add_len_le_20T
  add_req_le_20T close_1stage_35T kiT_phase_all lit3_leT sum3_leT)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Form1.KeyIndKindHSize (fgKeyInd1KeyGapDhKindAtomicProgH_size_le
  sigKeyInd1KeyKindAtomicProgH_size_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (KeyIndTransducerLinks
  pqxdhKeyIndAbstractδAt_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths mapQueryComp
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (CanonKeyIndKernelSimHT
  canonKiTGdhR canonKiTSigR keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (KiTruncTag canonKiTruncC
  canonKiTruncR truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps
  natFieldBits_le_of_lt_two_pow natFieldBits_two_pow_20_le pqTightExprLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatAuthSigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1
  size_clampIn1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (CanonArm1PhaseOK CanonArm2PhaseOK
  KeyIndBudgetClamped clampBudget clampBudget_idem dummyOracleRAMTransducer
  dummyTwoStageRAMTransducer gdhPrimQueryBudget_clampBudget gdhQueryBudget_clampBudget
  keyIndAdvOK_clampBudget keyIndBudgetClamped_clampBudget
  pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on res1ForAbstract_of_canonArm1
  res1ForAbstract_unclamp_ki res2ForAbstract_of_canonArm2 res2ForAbstract_unclamp_ki
  two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels
  bits_stepCostBudget_le_408_of_unboundedSide canonKiShcrHNatRC2Of compLen_pqECNatReSampG_eq
  compReq_pqECNatReSampG_eq compilePhase_pqECNatG_bits_shift fits_of_le_two_pow_20
  keyIndAnsCap keyIndPqMFRedsOf_shcr_desc_le_35 natFinishPC_phaseOK20 natHandlePC_phaseOK20
  natInitPC_phaseOK20 red_size_le_18500000)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le
  pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract
  GdhInHonest KeyIndAdvLinkSpqr KeyIndUnboundedRAMHyps ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnboundedSide gdhChalPreds isQueryBoundP_min
  isQueryBoundP_mono_pred keyIndNIO pqChalAnsBudget pqxdhKeyIndForAbstract_of_hyps
  sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen layW_bool
  layW_keyIndQ layW_pb layW_pbPair natRC pbPairLay_phaseDesLen pbPairSer_root_len
  pbPqLay_phaseDesLen pbSer_len sp_pbPairSer sp_pbSer sp_unitSer unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay keyIndQLay
  keyIndQLay_layMaxK keyIndQLay_noList keyIndQLay_phaseDesLen_le keyIndRSer
  keyIndRSer_root_len_le pbPairLay pbPairSer pbPqLay pbSer sp_keyIndRSer unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open MainSecurity (natFieldBits ramProgramBits wordsFor)
open MainSecurity.RAMBound (AllGameQueriesFit)
open Matrix (vecCons vecEmpty)
open ReductionDsl (Comp CostedReduction Expr GameCodec Ty bits pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqSigAndDdhIface reductionSizeBudget)
open SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup isGameQuery
  isKeyIndOnlineQuery isKeyIndRoQuery keyIndSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.Security (KeyIndReductionFamily PqxdhKeyIndReductionBoundδ
  gdhPrimQueryBudget gdhQueryBudget keyIndKindCounts primQueryBudget stepCostBudget)
open SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT

open OracleSpec
open _root_.MainSecurity (AllGameQueriesFit natFieldBits ramProgramBits wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Ty bits pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqSigAndDdhIface reductionSizeBudget)
open _root_.SignalPqxdh (BoundedAdv KeyIndAdversary QueryBudget Setup gdhPrimQueryBudget
  gdhQueryBudget isGameQuery isKeyIndOnlineQuery isKeyIndRoQuery keyIndSpec primQueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (KeyIndReductionFamily PqxdhKeyIndReductionBoundδ keyIndKindCounts
  stepCostBudget)
open _root_.SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame shcrWire sigWire)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (pqxdhKeyInd1KeyKindCostedSims)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)

/-! ## 1. Static Size Bounds & Tight `descBits ≤ 2 ^ 27` (`CanonKiTruncStats`) -/

private theorem exprLitW_truncE_zero :
    ∀ {Γ} (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t), exprLitW e = 0 → exprLitW (truncE t e) = 0
  | _, .base b, _, h => by cases b <;> simp only [truncE, exprLitW, h]
  | _, .prod a b, e, h => by
    dsimp only [truncE, exprLitW]
    have ha := exprLitW_truncE_zero a (.fst e) (by simp [exprLitW, h])
    have hb := exprLitW_truncE_zero b (.snd e) (by simp [exprLitW, h])
    omega
  | Γ, .opt a, _, _ => by
    dsimp only [truncE, exprLitW]
    have ha := exprLitW_truncE_zero a (.var .zero : Expr pqAtomicOps (a :: Γ) a) rfl
    omega
  | _, .unit, _, h | _, .bool, _, h | _, .nat, _, h | _, .sum _ _, _, h
  | _, .list _, _, h | _, .tbl _, _, h => h

private theorem truncQ_bounds_step {Γ} (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g))
    {n0 l0 s0 q0 w0 o0 : ℕ}
    (hN : compNodes c0 ≤ n0 + 12 * 1) (hL : pqTightCompLen c0 ≤ l0 + 203 * 1)
    (hS : compSamps c0 = s0) (hQ : compQueries c0 = q0) (hW : compLitW c0 = w0)
    (hO : compOpW pqOpW1954 c0 ≤ o0 + 1954 * 1) :
    compNodes (truncQ c0) ≤ n0 + 27 * 1 ∧ pqTightCompLen (truncQ c0) ≤ l0 + 602 * 1 ∧
      compSamps (truncQ c0) = s0 ∧ compQueries (truncQ c0) = q0 ∧
      compLitW (truncQ c0) = w0 ∧ compOpW pqOpW1954 (truncQ c0) ≤ o0 + 7816 * 1 := by
  let e' : Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) (pqAuthSigAndDdhIface.cod g) :=
    truncE _ (.var .zero)
  have hLit : exprLitW e' = 0 := exprLitW_truncE_zero _ (.var .zero) rfl
  have hStats : exprNodes e' ≤ 13 ∧ pqTightExprLen e' ≤ 393 ∧ exprOpW pqOpW1954 e' ≤ 5862 := by
    rcases g with (t | _) | (_ | _)
    · cases t <;> exact ⟨by simp [e', truncE, exprNodes],
        by simp [e', truncE, pqTightExprLen, Desc.isPqMFTbl0Op], by simp [e', truncE, exprOpW, pqOpW1954]⟩
    · exact hg.elim
    · exact ⟨by simp [e', truncE, exprNodes, _root_.SignalPqxdh.Costed.sigAndDdhOracle],
        by simp [e', truncE, pqTightExprLen, _root_.SignalPqxdh.Costed.sigAndDdhOracle, Desc.isPqMFTbl0Op],
        by simp [e', truncE, exprOpW, pqOpW1954, _root_.SignalPqxdh.Costed.sigAndDdhOracle]⟩
    · exact hg.elim
  obtain ⟨_, _, _⟩ := hStats
  dsimp only [e', truncQ, compNodes, pqTightCompLen, compSamps, compQueries, compLitW, compOpW] at *
  exact ⟨by omega, by omega, hS, hQ, by omega, by omega⟩

theorem canonKiTrunc_bounds (W : CanonWidths) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      compNodes (canonKiTruncC W (pqSigDdhToAuthC c)) ≤ compNodes c + 27 * compQueries c ∧
      pqTightCompLen (canonKiTruncC W (pqSigDdhToAuthC c)) ≤ pqTightCompLen c + 602 * compQueries c ∧
      compSamps (canonKiTruncC W (pqSigDdhToAuthC c)) = compSamps c ∧
      compQueries (canonKiTruncC W (pqSigDdhToAuthC c)) = compQueries c ∧
      compLitW (canonKiTruncC W (pqSigDdhToAuthC c)) = compLitW c ∧
      compOpW pqOpW1954 (canonKiTruncC W (pqSigDdhToAuthC c)) ≤
        compOpW pqOpW1954 c + 7816 * compQueries c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ =>
    simp [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen, compSamps,
      compQueries, compLitW, compOpW]
  | query g e =>
    obtain ⟨bN, bL, bS, bQ, bW, bO⟩ := canonKiSigDdh_bounds W (.query g e)
    rcases g with t0 | (m | ⟨⟩)
    · exact truncQ_bounds_step (.inl (.inl t0)) trivial _ bN bL bS bQ bW bO
    · exact truncQ_bounds_step (.inr (.inl m)) trivial _ bN bL bS bQ bW bO
    · exact ⟨bN.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _),
        bL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _), bS, bQ, bW,
        bO.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)⟩
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    obtain ⟨_, _, _, _, _, _⟩ := i1; obtain ⟨_, _, _, _, _, _⟩ := i2
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | _ =>
    rename_i ih; obtain ⟨_, _, s1, q1, _, _⟩ := ih
    dsimp only [pqSigDdhToAuthC, canonKiTruncC, mapQueryComp, compNodes, pqTightCompLen,
      compSamps, compQueries, compLitW, compOpW] at *
    exact ⟨by omega, by omega, s1, q1, by omega, by omega⟩

private theorem kiTNormBounds_canonKiTrunc (W : CanonWidths) :
    KiTNormBounds (fun c => canonKiTruncC W (pqSigDdhToAuthC c)) 27 602 0 7816 :=
  ⟨fun c => let ⟨hN, hL, hS, hQ, hW, hO⟩ := canonKiTrunc_bounds W c
    ⟨hN, hL, hS.le, hQ.le, by omega, hO⟩⟩

section EC
variable (w : Nat) (hw : 0 < w) (m cap : Nat) {Γ t}
  (cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t)

theorem compLen_pqECNatAuthSigDdhG_eq :
    compLen (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm = compLen (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compLen_pqECNatAuthSigDdhG_eq w hw m cap cm

theorem compReq_pqECNatAuthSigDdhG_eq :
    compReq (pqEMF w) (pqECNatAuthSigDdhG w hw m) cm = compReq (pqEMF w) (pqECNatAuthSigDdh w hw cap) cm :=
  PqCanonSimHoles.compReq_pqECNatAuthSigDdhG_eq w hw m cap cm
end EC

private theorem kiT_arm_phase_boundsG {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out} {w m : Nat} (hw : 64 ≤ w)
    (P0 : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    {K1 K2 K3 : KStats} (hk1 : compKSB K1 P0.init = true) (hk2 : compKSB K2 P0.handle = true)
    (hk3 : compKSB K3 P0.finish = true) {L1 R1 L2 R2 L3 R3 : Nat}
    (hB : K1.len + 1022 * K1.qrys ≤ L1 ∧ 7 * (K1.nodes + 27 * K1.qrys) ≤ R1 ∧
      K2.len + 1022 * K2.qrys ≤ L2 ∧ 7 * (K2.nodes + 27 * K2.qrys) ≤ R2 ∧
      K3.len + 1022 * K3.qrys ≤ L3 ∧ 7 * (K3.nodes + 27 * K3.qrys) ≤ R3) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR P0))
    compLen E EC R.init ≤ L1 ∧ compReq E EC R.init ≤ R1 ∧
      compLen E EC R.handle ≤ L2 ∧ compReq E EC R.handle ≤ R2 ∧
      compLen E EC R.finish ≤ L3 ∧ compReq E EC R.finish ≤ R3 := by
  have hw0 : 0 < w := by omega
  have hK := fun {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) {K} (hk : compKSB K c = true) =>
    kiT_phase_all (cap := 0) (kiTNormBounds_canonKiTrunc tightWidths) hw
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer (w := w) hw0) c hk
  simp only [compLen_pqECNatAuthSigDdhG_eq w hw0 m 0, compReq_pqECNatAuthSigDdhG_eq w hw0 m 0]
  exact ⟨(hK _ hk1).1.trans hB.1, (hK _ hk1).2.1.trans hB.2.1, (hK _ hk2).1.trans hB.2.2.1,
    (hK _ hk2).2.1.trans hB.2.2.2.1, (hK _ hk3).1.trans hB.2.2.2.2.1,
    (hK _ hk3).2.1.trans hB.2.2.2.2.2⟩

theorem canonKiTSig_phase_boundsG (S : Setup) (b : QueryBudget) {w m : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTSigR S b w hw0
    compLen E EC R.init ≤ 2800 ∧ compReq E EC R.init ≤ 1500 ∧
      compLen E EC R.handle ≤ 717000 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 500 ∧ compReq E EC R.finish ≤ 350 :=
  kiT_arm_phase_boundsG hw (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))
    (compKSB_clampPhase1 (sigH_init_ksb S b)) (sigH_handle_ksb S b) (sigH_finish_ksb S b) (by decide)

theorem canonKiTGdh_phase_boundsG (S : Setup) (b : QueryBudget) {w m : Nat} (hw : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let E := pqEMF w
    let EC := pqECNatAuthSigDdhG w hw0 m
    let R := canonKiTGdhR S b w hw0
    compLen E EC R.init ≤ 10500 ∧ compReq E EC R.init ≤ 14000 ∧
      compLen E EC R.handle ≤ 715940 ∧ compReq E EC R.handle ≤ 208530 ∧
      compLen E EC R.finish ≤ 23220 ∧ compReq E EC R.finish ≤ 5040 :=
  kiT_arm_phase_boundsG hw (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))
    (compKSB_clampPhase1 (gdhH_init_ksb S b)) (gdhH_handle_ksb S b) (gdhH_finish_ksb S b) (by decide)

private theorem kiTG_descBits_keyInd_35 {rIn out} {S : Setup} {b : QueryBudget}
    {w n xI xS xF tDI tSI tDS tSS tDF tSF : Nat} (hs : UnboundedSide S b w n)
    (P0 : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S)
      rIn .unit .bool out)
    (ks : List Nat) (LX : Lay rIn) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (hkX : layMaxK LX ≤ 2 ^ 20) (hdX : layPhaseDesLen LX ≤ 5000)
    (SO : NSerI w (sEnc (S := pqAtomicSig)) regLen out []) (hsO : SO.len ≤ 5000)
    (hspO : ∀ o, o + SO.len ≤ 2 ^ 20 → SmallP (2 ^ 20) (SO.code o))
    {K1 K2 K3 : KStats} (hk1 : compKSB K1 (clampIn1 P0).init = true)
    (hk2 : compKSB K2 P0.handle = true) (hk3 : compKSB K3 P0.finish = true)
    (hP0Sz : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b))
    (hK : clampExprSize 1 rIn + 2 ≤ 52 ∧
      7 * (K1.nodes + 27 * K1.qrys) ≤ 365000 ∧ 7 * (K2.nodes + 27 * K2.qrys) ≤ 365000 ∧
      7 * (K3.nodes + 27 * K3.qrys) ≤ 365000 ∧
      (K1.len + 1022 * K1.qrys) + (K2.len + 1022 * K2.qrys) + (K3.len + 1022 * K3.qrys) ≤ 900000 ∧
      K1.nodes + K2.nodes + K3.nodes ≤ 25000 ∧
      (K1.opW + 7816 * K1.qrys) + (K2.opW + 7816 * K2.qrys) + (K3.opW + 7816 * K3.qrys) ≤ 10000000 ∧
      K1.samps + K2.samps + K3.samps ≤ 85 ∧ K1.qrys + K2.qrys + K3.qrys ≤ 280) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let EC := pqECNatAuthSigDdhG w hw0 (2 ^ 15)
    let R := reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 P0)))
    let FB := wordsFor w (keyIndNIO n) + 2
    let rc := natRC hw0 (pqEMF w) EC R FB (FB + 3 + 2000000) xI xS xF tDI tSI tDS tSS tDF tSF
      LX hLX (unitSer w []) (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndRSer w [])
      boolLay (layW_bool w) SO 3
    (withKindFuels (compileRedB 35 w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 27 ∧
      256 * (withKindFuels (compileRedB 35 w (pqEMF w) EC R rc) ks).descBits ≤ 2 ^ 35 := by
  intro hw0 EC R FB rc
  obtain ⟨hw, hw192⟩ := hs.1
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  obtain ⟨hCl, hReq1, hReq2, hReq3, hLenTot, hNodTot, hOpTot, hSmpTot, hQryTot⟩ := hK
  let f := pqBaseSampFn w hw0
  let Sr := pqAuthSigDdhQuerySer (w := w) hw0
  let capG := auSigDdhCapG (2 ^ 15)
  obtain ⟨hN₀, hwN₀, hNN, _, hnfbN⟩ :=
    wordCap_bounds_of_w64 hw hw192 (fits_of_le_two_pow_20 (c := 0) hw (by decide)).1
  have hcapG : ∀ g, capG g ≤ wordCap w := fun g =>
    (auSigDdhCapG_le (by decide) g).trans ((by decide : 4 * 2 ^ 15 ≤ 2 ^ 20).trans hNN)
  have hP := fun {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) {K} (hk : compKSB K c = true) =>
    kiT_phase_all (cap := 0) (kiTNormBounds_canonKiTrunc tightWidths) hw f rfl Sr c hk
  obtain ⟨l1u, r1u, w1, o1, s1, q1⟩ := hP (clampIn1 P0).init hk1
  obtain ⟨l2u, r2u, w2, o2, s2, q2⟩ := hP (clampIn1 P0).handle hk2
  obtain ⟨l3u, r3u, w3, o3, s3, q3⟩ := hP (clampIn1 P0).finish hk3
  rw [← compLen_pqECNatReSampG_eq (pqEMF w) w hw0 f rfl Sr capG 0] at l1u l2u l3u
  rw [← compReq_pqECNatReSampG_eq (pqEMF w) w hw0 f rfl Sr capG 0] at r1u r2u r3u
  let c1 := reSampC f (canonKiTruncC tightWidths (pqSigDdhToAuthC (clampIn1 P0).init))
  let c2 := reSampC f (canonKiTruncC tightWidths (pqSigDdhToAuthC (clampIn1 P0).handle))
  let c3 := reSampC f (canonKiTruncC tightWidths (pqSigDdhToAuthC (clampIn1 P0).finish))
  have hlSum : compLen (pqEMF w) EC c1 + compLen (pqEMF w) EC c2 + compLen (pqEMF w) EC c3 ≤ 900000 :=
    sum3_leT l1u l2u l3u hLenTot
  have hnfb20 : 44 + natFieldBits (2 ^ 20) ≤ 88 := Nat.add_le_add_left natFieldBits_two_pow_20_le 44
  have hnfb20a : natFieldBits (2 ^ 20 + 12000 + 1) ≤ 44 := natFieldBits_le_of_lt_two_pow (k := 21) (by omega)
  have mkB : ∀ {Γ t} {Wpc M : ℕ} {pc : PhaseCode}, NatPhaseOK (2 ^ 20) 12000 Wpc 3 pc →
      ∀ cm : Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface f) Γ t,
      compReq (pqEMF w) EC cm ≤ M → M ≤ 365000 → compLen (pqEMF w) EC cm ≤ 900000 →
      ramProgramBits (compilePhase w (pqEMF w) EC pc cm) ≤
        (12 + 44 + (12000 + 1) * 88) + Wpc + compLen (pqEMF w) EC cm * 88 +
          compLitW cm + compOpW pqOpW1954 cm + compSamps cm * (47 * 386) + compQueries cm * (5 * 386) :=
    fun {_ _ Wpc _ pc} hpc cm hr hM hl => by
    have hp : ramProgramBits (compilePhase w (pqEMF w) EC pc cm) ≤
        12 + natFieldBits (2 ^ 20 + 12000 + 1) +
          (12000 + compLen (pqEMF w) EC cm + 1) * (44 + natFieldBits (2 ^ 20)) +
          Wpc + compLitW cm + compOpW pqOpW1954 cm +
          compSamps cm * (47 * natFieldBits (wordCap w)) +
          compQueries cm * (5 * natFieldBits (wordCap w)) :=
      compilePhase_pqECNatG_bits_shift hw hw192 hN₀ hwN₀ hNN le_rfl hcapG
        f rfl Sr hpc cm (add_req_le_20T (d := 3) (by decide) hr hM) (add_len_le_20T le_rfl hl (by decide))
    have hm := Nat.mul_le_mul_left (12000 + compLen (pqEMF w) EC cm + 1) hnfb20
    have hsM := Nat.mul_le_mul_left (compSamps cm) (Nat.mul_le_mul_left 47 hnfbN)
    have hqM := Nat.mul_le_mul_left (compQueries cm) (Nat.mul_le_mul_left 5 hnfbN)
    omega
  have hl1 : compLen (pqEMF w) EC c1 ≤ 900000 := by omega
  have hl2 : compLen (pqEMF w) EC c2 ≤ 900000 := by omega
  have hl3 : compLen (pqEMF w) EC c3 ≤ 900000 := by omega
  have p1 := mkB (pc := rc.init)
    (natInitPC_phaseOK20 (dst := 3) hw hw192 hFB hHB (by decide) hl1 LX hLX hnX
      hkX hdX (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer [])) c1 r1u hReq1 hl1
  have p2 := mkB (pc := rc.step)
    (natHandlePC_phaseOK20 (dst := 3) hw hw192 hFB (by decide) hl2 (keyIndQLay S)
      (layW_keyIndQ S hw) (keyIndQLay_noList S) (by rw [keyIndQLay_layMaxK]; decide)
      (keyIndQLay_phaseDesLen_le S) (keyIndRSer w [])
      (le_trans (keyIndRSer_root_len_le w) (by decide)) (sp_keyIndRSer [])) c2 r2u hReq2 hl2
  have p3 := mkB (pc := rc.fin)
    (natFinishPC_phaseOK20 (dst := 3) hw hw192 hFB (by decide) hl3 boolLay
      (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide) SO hsO hspO) c3 r3u hReq3 hl3
  have hSz : (clampIn1 P0).size ≤ 18500000 :=
    red_size_le_18500000 (bits_stepCostBudget_le_408_of_unboundedSide hs)
      (((size_clampIn1_le P0).trans (Nat.add_assoc _ _ _).le).trans (Nat.add_le_add hP0Sz hCl))
  exact close_1stage_35T (W := 776 + 388 + 388) le_rfl (by decide) hlSum
    (lit3_leT w1 w2 w3 rfl hSz hNodTot (by omega))
    (sum3_leT o1 o2 o3 hOpTot) (sum3_leT s1 s2 s3 hSmpTot) (sum3_leT q1 q2 q3 hQryTot)
    (by
      change ramProgramBits (compilePhase w (pqEMF w) EC rc.init c1) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.step c2) +
        ramProgramBits (compilePhase w (pqEMF w) EC rc.fin c3) ≤ _
      dsimp only [c1, c2, c3] at p1 p2 p3 ⊢
      omega)

/-! ## 2. Truncating Native `RedCode`s, `keyIndPqMFRedsT`, & Abstract Bridges -/

section NatRC
variable (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) (F : KeyIndNatFuels)

@[expose] def canonKiTSigNatRCG : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTSigR S b w (by omega))
    FB (FB + 3 + 2000000) F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF
    F.sigTSF (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

@[expose] def canonKiTGdhNatRCG : RedCode :=
  let FB := wordsFor w (keyIndNIO n) + 2
  natRC (by omega) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
    (canonKiTGdhR S b w (by omega))
    FB (FB + 3 + 2000000) F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF
    F.gdhTSF (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    (keyIndQLay S) (layW_keyIndQ S hw) (keyIndRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

@[expose] def keyIndPqMFRedsTOf : KeyIndReds where
  sig := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTSigR S b w (by omega)) (canonKiTSigNatRCG S b hw n F)) F.sigKs
  shcr := withKindFuels2
    (compileRed2B 35 w (pqEMF w) (pqECNatAuthPrim w (by omega) keyIndAnsCap)
      (canonKiShcrHR2 S b w (by omega)) (canonKiShcrHNatRC2Of S b hw n F))
    F.shcrKsPre F.shcrKsPost
  gdh := withKindFuels
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiTGdhR S b w (by omega)) (canonKiTGdhNatRCG S b hw n F)) F.gdhKs

theorem keyIndPqMFRedsTOf_r_le :
    (keyIndPqMFRedsTOf S b hw n F).sig.r ≤ 256 ∧
      (keyIndPqMFRedsTOf S b hw n F).shcr.r ≤ 256 ∧
      (keyIndPqMFRedsTOf S b hw n F).gdh.r ≤ 256 :=
  ⟨show 16 ≤ 256 by decide, show 16 ≤ 256 by decide, show 16 ≤ 256 by decide⟩
end NatRC

@[expose] def keyIndPqMFRedsT (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  if hw : 64 ≤ w then keyIndPqMFRedsTOf S b hw n (F b w n)
  else
    { sig := dummyOracleRAMTransducer
      shcr := dummyTwoStageRAMTransducer
      gdh := dummyOracleRAMTransducer }

theorem keyIndPqMFRedsT_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    keyIndPqMFRedsT S F b w n = keyIndPqMFRedsTOf S b hw n (F b w n) := by
  simp [keyIndPqMFRedsT, hw]

section Desc35
variable {S : Setup} {b : QueryBudget} {w n : Nat} (hs : UnboundedSide S b w n) (F : KeyIndNatFuels)

theorem keyIndPqMFRedsTOf_sig_desc_le_35 :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).sig.descBits ≤ 2 ^ 35 :=
  kiTG_descBits_keyInd_35 hs (sigKeyInd1KeyKindAtomicProgH S b) F.sigKs (pbPqLay 32)
    (layW_pb (le_trans (by decide) hs.1.1) 32) rfl (by decide) (by rw [pbPqLay_phaseDesLen]; decide)
    (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 [])
    (compKSB_clampPhase1 (sigH_init_ksb S b)) (sigH_handle_ksb S b) (sigH_finish_ksb S b)
    (sigKeyInd1KeyKindAtomicProgH_size_le S b) (by decide)

theorem keyIndPqMFRedsTOf_gdh_desc_le_35 :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh.descBits ≤ 2 ^ 35 :=
  kiTG_descBits_keyInd_35 hs (fgKeyInd1KeyGapDhKindAtomicProgH S b) F.gdhKs (pbPairLay 32 32)
    (layW_pbPair (le_trans (by decide) hs.1.1) 32 32) rfl (by decide)
    (by rw [pbPairLay_phaseDesLen]; decide) (pbSer w 32 []) (by rw [pbSer_len]; decide)
    (sp_pbSer 32 []) (compKSB_clampPhase1 (gdhH_init_ksb S b)) (gdhH_handle_ksb S b)
    (gdhH_finish_ksb S b) (fgKeyInd1KeyGapDhKindAtomicProgH_size_le S b) (by decide)

theorem keyIndPqMFRedsTOf_shcr_desc_le_35 :
    (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 27 ∧
      256 * (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr.descBits ≤ 2 ^ 35 :=
  keyIndPqMFRedsOf_shcr_desc_le_35 hs F
end Desc35

structure KeyIndCanonPhaseHypsT (S : Setup) where
  fuels : QueryBudget → ℕ → ℕ → KeyIndNatFuels
  sig_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm2PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)).shcr (fun _ => True)
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimHT S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFRedsTOf S b hs.1.1 n (fuels b w n)) A

@[expose] def clampBoundedAdvKeyIndT {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (KeyIndAdversary S) b) : BoundedAdv (KeyIndAdversary S) (clampBudget b) :=
  ⟨A.1,
    isQueryBoundP_min A.1.run A.2.1
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndRoQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1),
    A.2.2.1, A.2.2.2.1, A.2.2.2.2.1,
    isQueryBoundP_min A.1.run A.2.2.2.2.2
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndOnlineQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1)⟩

@[expose] def clampKeyIndFamilyT {S : Setup} (RD : KeyIndReductionFamily S) :
    KeyIndReductionFamily S where
  sig b A := RD.sig (clampBudget b) (clampBoundedAdvKeyIndT A)
  shcr b A := RD.shcr (clampBudget b) (clampBoundedAdvKeyIndT A)
  gdh b A := RD.gdh (clampBudget b) (clampBoundedAdvKeyIndT A)

theorem clampKeyIndFamilyT_securityδ {S : Setup} {RD : KeyIndReductionFamily S}
    (hB : PqxdhKeyIndReductionBoundδ S RD) :
    PqxdhKeyIndReductionBoundδ S (clampKeyIndFamilyT RD) := fun P hP δ hδ b A =>
  (hB P hP δ hδ (clampBudget b) (clampBoundedAdvKeyIndT A)).trans
    (pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on (Nat.min_le_left b.q_on b.q_total) δ _ _ _)

section Bridges
variable {S : Setup} (H : KeyIndCanonPhaseHypsT S)
include H

def keyIndUnboundedRAMHyps_35_of_canonPhaseHypsT :
    KeyIndUnboundedRAMHyps (2 ^ 35) S
      (clampKeyIndFamilyT (pqxdhKeyInd1KeyKindCostedSims S).eval)
      (UnboundedAssembly.KeyIndAdvOK S) where
  reds b w n := keyIndPqMFRedsT S H.fuels (clampBudget b) w n
  sigRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hArm := H.sig_phase (clampBudget b) w n hs' (keyIndBudgetClamped_clampBudget b)
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    exact res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h)
      (res1ForAbstract_of_canonArm1 (keyIndPqMFRedsTOf_sig_desc_le_35 hs' _).2
        (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n _).1 (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)
  gdhRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hArm := H.gdh_phase (clampBudget b) w n hs' (keyIndBudgetClamped_clampBudget b)
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    exact res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h)
      (res1ForAbstract_of_canonArm1 (keyIndPqMFRedsTOf_gdh_desc_le_35 hs' _).2
        (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n _).2.2 (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)
  shcrRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hArm := H.shcr_phase (clampBudget b) w n hs' (keyIndBudgetClamped_clampBudget b)
    rw [clampBudget_idem b] at hArm
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    exact res2ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h)
      (res2ForAbstract_of_canonArm2 (keyIndPqMFRedsTOf_shcr_desc_le_35 hs' _).2
        (keyIndPqMFRedsTOf_r_le S (clampBudget b) hs'.1.1 n _).2.1 (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)
  link b w n hs A hFit P hP hSpqr := by
    have hs' := unboundedSide_clampBudget hs
    rw [keyIndPqMFRedsT_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    have hL := keyIndAdvLinkSpqr_of_canonKernelSimHT hs'.1
      (H.kernel_sim (clampBudget b) w n hs' (keyIndBudgetClamped_clampBudget b)
        (clampBoundedAdvKeyIndT A) hFit) P hP hSpqr
    dsimp only [KeyIndAdvLinkSpqr, Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly.KeyIndReds.sigAdv, Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly.KeyIndReds.gdhAdv, Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly.KeyIndReds.shcrAdv] at hL ⊢
    rwa [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b] at hL

theorem form1KeyIndForAbstract_35_of_canonPhaseHypsT : Form1KeyIndForAbstract (2 ^ 35) S :=
  pqxdhKeyIndForAbstract_of_hyps (keyIndUnboundedRAMHyps_35_of_canonPhaseHypsT H)
    (clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S))
theorem form1KeyIndForAbstract_of_canonPhaseHypsT : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_canonPhaseHypsT H
end Bridges

section AbsBridges
variable {S : Setup} (HK : KeyIndCanonPhaseHypsT S) (HTL : KeyIndTransducerLinks S (2 ^ 35))
include HK HTL
theorem pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_of_form1 (by decide) (form1KeyIndForAbstract_35_of_canonPhaseHypsT HK) HTL
theorem pqxdhKeyIndAbstractδ_of_canonPhaseHypsT : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHypsT HK HTL
end AbsBridges

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats
export CanonKiResT (
  canonKiTrunc_bounds
  canonKiTSig_phase_boundsG
  canonKiTGdh_phase_boundsG
  compLen_pqECNatAuthSigDdhG_eq
  compReq_pqECNatAuthSigDdhG_eq
)
end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncStats
-- AUTO-BRIDGE END
