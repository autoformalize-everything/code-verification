/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightAuth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize

/-!
# Native Phase-Codec Dischargers & Arbitrary-`QueryCode` Tight `Auth` Closers (`PqMFTightAuthCodec`)

Untrusted, proofs only. Discharges `PhaseCodeSmall22` (`cP = 12000`, `Wpc = 776`) for
native `Auth` phase codecs and provides arbitrary-`QueryCode` tight `descBits` closers
for `a1s2H` and `a1g2H`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec

open OracleSpec
open _root_.MainSecurity (RAMWordWindow RAMWidthOK natFieldBits ramProgramBits wordsFor)
open _root_.ReductionDsl (Ty Comp Iface GameCodec CostedReduction pqAtomicSig pqAtomicOps bits
  reductionSizeBudget)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)
open Computational.Proofs.WordRAM.Compile.Interface (regHp regFp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes wideBits wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR asmExtCodeC
  asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extR
  pqAuthEMF_extWOp_1954)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_R)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR size_reSampR)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_le_of_lt_two_pow
  natFieldBits_le_386_of_lt_w192 natFieldBits_two_pow_22_le compSamps compQueries
  genW_codePrim_shift redSamps1 redQueries1)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (a1s2H_init_nb a1s2H_handle_nb
  a1s2H_finish_nb a1g2H_init_nb a1g2H_handle_nb a1g2H_finish_nb)
open Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize (a1s2KindProgH_size_le
  a1g2KindProgH_size_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthSigDdhC
  canonAuthSigDdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1
  size_clampIn1_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1s2KindProgH a1g2KindProgH)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay pbPqLay pbPairLay authQLay
  authQLay_noList authQLay_layMaxK authQLay_phaseDesLen_le unitSer pbSer pbPairSer pbTripleSer
  authRSer sp_authRSer authRSer_root_len_le authRSer_pre_len_le preSumSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natInitPC natHandlePC natFinishPC natCdPC
  natResPC natFin2PC natPrePC natRC natInitPC_size_wide natHandlePC_size_wide
  natFinishPC_size_wide natCdPC_size_wide natResPC_size_wide natFin2PC_size_wide
  natPrePC_size_wide natInitPC_len_le_12000 natFinishPC_len_le_12000 natCdPC_len_le_12000
  natResPC_len_le_12000 natFin2PC_len_le_12000 auth_handlePC_len_le_12000
  auth_shcr_prePC_len_le_12000 auth_cpa_prePC_len_le_12000 boolLay_phaseDesLen
  pbPqLay_phaseDesLen pbPairLay_phaseDesLen unitSer_len pbSer_len pbPairSer_root_len
  pbTripleSer_pre_len sp_unitSer sp_pbSer sp_pbPairSer sp_pbTripleSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (pqAuthTightExprLen exprLen_pqAuthEMF_le
  pqAuthTightCompLen pqAuthTightRed1Len PhaseShiftOK RedCodeShiftOK PhaseCodeSmall22
  RedCodeSmall22 two_pow_22_le_of_wordCap pqAuthTightCompLen_reSampC compSamps_reSampC
  compQueries_reSampC compNodes_reSampC canonAuthSigDdhC_stats authPhaseB authPhaseB_clampPhase1
  compNB_clampPhase1 of_authPhaseB compOpW_1954_le_tightLen a1s2H_init_pb a1s2H_handle_pb
  a1s2H_finish_pb a1g2H_init_pb a1g2H_handle_pb a1g2H_finish_pb)

/-! ## 1. Generic `PhaseCodeSmall22` Constructors -/

private theorem small22_of1 {FB cL m : Nat} {pc : PhaseCode} (hFB : FB ≤ 2 ^ 192)
    (hlen : pc.pre.length + pc.suf.length ≤ 12000) (hdst : pc.dst ≤ 2 ^ 21)
    (hSW : pc.pre.length + pc.suf.length = cL ∧
      wideSum (2 ^ 22) pc.pre + wideSum (2 ^ 22) pc.suf = wideBits (2 ^ 22) (.const regFp FB) ∧
      ∀ k ∈ pc.offs, k ≤ m)
    (hm : m ≤ 2 ^ 22 := by decide) : PhaseCodeSmall22 12000 776 pc :=
  ⟨hlen, hSW.2.1 ▸ le_trans (AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 22) regFp hFB)
    (by decide), fun k hk => le_trans (hSW.2.2 k hk) hm, hdst⟩

theorem natInitPC_small22 {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB HB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hlB : lB ≤ 4150000) (hdst : dst ≤ 2 ^ 21)
    {Xt At : Ty pqAtomicSig} (LX : Lay Xt) (hLX : LayW w LX)
    (hnX : NoListLay LX = true) (hkX : layMaxK LX ≤ 2 ^ 22) (hdX : layPhaseDesLen LX ≤ 5000)
    (SA : NSerI w sEnc regLen At []) (hsA : SA.len ≤ 5000)
    (hspA : ∀ o, o + SA.len ≤ 2 ^ 22 → SmallP (2 ^ 22) (SA.code o)) :
    PhaseCodeSmall22 12000 776 (natInitPC hw0 FB HB room xMax lB tD tS LX hLX SA dst) := by
  obtain ⟨_, hwEq, hoffs⟩ := natInitPC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide)
    (by omega) FB HB room xMax lB tD tS LX hLX hnX hkX SA (by omega) hspA (by omega)
  have := AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 22) regHp hHB
  have := AutoCompileMiscPqTight.wideBits_const_le_388 (2 ^ 22) regFp hFB
  exact ⟨natInitPC_len_le_12000 hw0 FB HB room xMax lB tD tS dst LX hLX hnX SA hdX hsA,
    by rw [hwEq]; omega, fun k hk => le_trans (hoffs k hk) (by decide), hdst⟩

theorem auth_handlePC_small22 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21) (hLQ : LayW w authQLay) :
    PhaseCodeSmall22 12000 776
      (natHandlePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w []) dst) := by
  have := authQLay_phaseDesLen_le; have := authRSer_root_len_le w
  exact small22_of1 hFB (auth_handlePC_len_le_12000 hw FB room xMax lB tD tS dst) hdst
    (natHandlePC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS authQLay hLQ authQLay_noList (by rw [authQLay_layMaxK]; decide)
      (authRSer w []) (by omega) (sp_authRSer []) (by omega))

theorem natFinishPC_small22 {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21)
    {Bt Ot : Ty pqAtomicSig} (LB : Lay Bt) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 22) (hdB : layPhaseDesLen LB ≤ 5000)
    (SO : NSerI w sEnc regLen Ot []) (hsO : SO.len ≤ 5000)
    (hspO : ∀ o, o + SO.len ≤ 2 ^ 22 → SmallP (2 ^ 22) (SO.code o)) :
    PhaseCodeSmall22 12000 776 (natFinishPC hw0 FB room xMax lB tD tS LB hLB SO dst) :=
  small22_of1 hFB (natFinishPC_len_le_12000 hw0 FB room xMax lB tD tS dst LB hLB hnB SO hdB hsO)
    hdst (natFinishPC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS LB hLB hnB hkB SO (by omega) hspO (by omega))

private theorem auth_prePC_small22_aux {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    {Ct : Ty pqAtomicSig} (chSer : NSerI w sEnc regLen Ct [true]) (hc : chSer.len ≤ 150)
    (hspC : ∀ o, o + chSer.len ≤ 2 ^ 22 → SmallP (2 ^ 22) (chSer.code o))
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21) (hLQ : LayW w authQLay)
    (hlen : (natPrePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w [true]) chSer dst).pre.length +
      (natPrePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w [true]) chSer dst).suf.length ≤
        12000) :
    PhaseCodeSmall22 12000 776
      (natPrePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w [true]) chSer dst) := by
  have := authQLay_phaseDesLen_le; have := authRSer_pre_len_le w
  have : (preSumSer (authRSer w [true]) chSer).len ≤ 5000 := by
    have : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode ([] : List Bool)).length =
      1 := rfl
    simp only [preSumSer, Computational.Proofs.WordRAM.Native.SerI.nserSum, this]; omega
  exact small22_of1 hFB hlen hdst
    (natPrePC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS authQLay hLQ authQLay_noList (by rw [authQLay_layMaxK]; decide)
      (authRSer w [true]) chSer (by omega) (sp_authRSer [true]) hspC (by omega))

theorem auth_shcr_prePC_small22 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (kc : ℕ+) (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21) (hLQ : LayW w authQLay) :
    PhaseCodeSmall22 12000 776
      (natPrePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w [true])
        (pbSer w kc [true]) dst) :=
  auth_prePC_small22_aux hw hw192 hw0 (pbSer w kc [true])
    (by rw [show (pbSer w kc [true]).len = 31 from rfl]; decide) (sp_pbSer kc [true])
    FB room xMax lB tD tS dst hFB hlB hdst hLQ
    (auth_shcr_prePC_len_le_12000 hw kc FB room xMax lB tD tS dst)

theorem auth_cpa_prePC_small22 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (a b c : ℕ+) (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21) (hLQ : LayW w authQLay) :
    PhaseCodeSmall22 12000 776
      (natPrePC hw0 FB room xMax lB tD tS authQLay hLQ (authRSer w [true])
        (pbTripleSer w a b c [true]) dst) :=
  auth_prePC_small22_aux hw hw192 hw0 (pbTripleSer w a b c [true])
    (by rw [pbTripleSer_pre_len]; decide) (sp_pbTripleSer a b c [true])
    FB room xMax lB tD tS dst hFB hlB hdst hLQ
    (auth_cpa_prePC_len_le_12000 hw a b c FB room xMax lB tD tS dst)

theorem natCdPC_small22 {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21)
    {Bt Ct : Ty pqAtomicSig} (LB : Lay Bt) (hLB : LayW w LB)
    (hnB : NoListLay LB = true) (hkB : layMaxK LB ≤ 2 ^ 22) (hdB : layPhaseDesLen LB ≤ 5000)
    (SC : NSerI w sEnc regLen Ct []) (hsC : SC.len ≤ 5000)
    (hspC : ∀ o, o + SC.len ≤ 2 ^ 22 → SmallP (2 ^ 22) (SC.code o)) :
    PhaseCodeSmall22 12000 776 (natCdPC hw0 FB room xMax lB tD tS LB hLB SC dst) :=
  small22_of1 hFB (natCdPC_len_le_12000 hw0 FB room xMax lB tD tS dst LB hLB hnB SC hdB hsC) hdst
    (natCdPC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS LB hLB hnB hkB SC (by omega) hspC (by omega))

theorem natResPC_small22 {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21)
    {Yt : Ty pqAtomicSig} (LY : Lay Yt) (hLY : LayW w LY)
    (hnY : NoListLay LY = true) (hkY : layMaxK LY ≤ 2 ^ 22) (hdY : layPhaseDesLen LY ≤ 5000) :
    PhaseCodeSmall22 12000 776
      (natResPC hw0 FB room xMax lB tD tS LY hLY (authRSer w []) dst) := by
  have := authRSer_root_len_le w
  exact small22_of1 hFB
    (natResPC_len_le_12000 hw0 FB room xMax lB tD tS dst LY hLY hnY (authRSer w []) hdY
      (le_trans this (by decide))) hdst
    (natResPC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS LY hLY hnY hkY (authRSer w []) (by omega) (sp_authRSer []) (by omega))

theorem natFin2PC_small22 {w : Nat} (_hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (FB room xMax lB tD tS dst : Nat) (hFB : FB ≤ 2 ^ 192) (hlB : lB ≤ 4150000)
    (hdst : dst ≤ 2 ^ 21)
    {Bt Yt Ot : Ty pqAtomicSig} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true) (hkBY : layMaxK LBY ≤ 2 ^ 22) (hdBY : layPhaseDesLen LBY ≤ 5000)
    (SO : NSerI w sEnc regLen Ot []) (hsO : SO.len ≤ 5000)
    (hspO : ∀ o, o + SO.len ≤ 2 ^ 22 → SmallP (2 ^ 22) (SO.code o)) :
    PhaseCodeSmall22 12000 776 (natFin2PC hw0 FB room xMax lB tD tS LBY hLBY SO dst) :=
  small22_of1 hFB
    (natFin2PC_len_le_12000 hw0 FB room xMax lB tD tS dst LBY hLBY hnBY SO hdBY hsO) hdst
    (natFin2PC_size_wide (N₀ := 2 ^ 22) (dst := dst) hw0 (by decide) (by omega)
      FB room xMax lB tD tS LBY hLBY hnBY hkBY SO (by omega) hspO (by omega))

/-! ## 2. Arbitrary-`QueryCode` (`qc`) Tight Closers for `a1s2H` & `a1g2H` -/

theorem wordsFor_fb_hb2M_le_two_pow_192 {w T nIO : Nat}
    (hW : RAMWordWindow w) (hOK : RAMWidthOK w T nIO) :
    wordsFor w nIO + 2 ≤ 2 ^ 192 ∧ (wordsFor w nIO + 2) + 3 + 2000000 ≤ 2 ^ 192 := by
  have hw64 : 64 ≤ w := hW.1; have hw192 : w ≤ 192 := hW.2
  have hmul : (nIO + 1) * 65 < 2 ^ 192 := by
    unfold RAMWidthOK at hOK
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((T + nIO + 1) * (w + 1))
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hOK
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) hw192
    have h4 := Nat.mul_le_mul (show nIO + 1 ≤ T + nIO + 1 by omega) (show 65 ≤ w + 1 by omega)
    omega
  have : wordsFor w nIO ≤ nIO + w := by
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    exact le_trans (Nat.div_le_self _ _) (by omega)
  exact ⟨by omega, by omega⟩

section ArbitraryQueryCode

private theorem pqAuthTightCompLen_eq_qc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    pqAuthTightCompLen cm = AutoCompileMiscPqTight.tightCompLenOf pqAuthTightExprLen 47 1145 cm := by
  induction cm <;> simp [pqAuthTightCompLen, AutoCompileMiscPqTight.tightCompLenOf, *]

theorem compLen_asmExtCodeC_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} (hw : 64 ≤ w) (hw0 : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw0)
    (qc : QueryCode (reSampI I f)) (hqL : QueryL 1145 qc) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen (pqAuthEMF w)
        (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) cm ≤
        pqAuthTightCompLen cm := by
  intro Γ t cm
  have hSmp := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  have h := AutoCompileMiscPqTight.compLen_asmExtCodeC_gen (pqAuthEMF w)
    (atomicSampCodeR w hw0 hI) qc pqAuthTightExprLen 47 1145 0
    (fun e => exprLen_pqAuthEMF_le hw e) (fun s => hSmp.1 s)
    (fun g => by have := hqL.len_le g; omega) cm
  rw [← pqAuthTightCompLen_eq_qc] at h; omega

theorem compReq_asmExtCodeC_le_7_nodes {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : Nat} (hw : 64 ≤ w) (hw0 : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw0)
    (qc : QueryCode (reSampI I f)) (hqR : QueryR 3 qc)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t) :
    compReq (pqAuthEMF w)
      (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) cm ≤
      7 * compNodes cm :=
  compReq_le_nodes (pqAuthEMF w) _ (by decide) (pqAuthEMF_extR w hw)
    (asmExtRC (O := pqAtomicOps) (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode
      (by decide) (atomicSampCodeR_R hw0 (by decide) hI)
      ⟨fun g => le_trans (hqR.req_le g) (by decide)⟩ (concreteCompMapCfmCode_R le_rfl)) cm

theorem res1_descBits_le_asmExtCodeC_tight {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {N₀ N w cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (qc : QueryCode (reSampI I f)) (hqW : QueryW N qc) (hqL : QueryL 1145 qc)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hrc : RedCodeShiftOK (pqAuthEMF w)
      (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) R N₀ cP Wpc rc) :
    (withKindFuels
        (compileRedB Bm w (pqAuthEMF w)
          (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) R rc)
        ks).descBits ≤
      3 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed1Len R * (85 + natFieldBits N₀) +
        4 * R.size + redSamps1 R * (47 * 386) + redQueries1 R * (1145 * 386) := by
  let EC := asmExtCodeC (O := pqAtomicOps) (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode
  have hnfbN := natFieldBits_le_386_of_lt_w192 hNw hw192
  have hGW := fun {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t) =>
    AutoCompileMiscPqTight.compileComp_asmExtCodeC_atomicSmp_genW (pqAuthEMF w)
      (fun _ => 1954) (wQ := 1145 * natFieldBits N) hw hw0 hN₀ hwN₀ hNN hwc
      (pqAuthEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) f hI qc (fun g _ _ _ _ hE =>
        genW_mono_L (genW_codePrim_shift (by omega) hNN hE (hqW.1 g))
          (by have hql : qc.lQ g ≤ 1145 := by have := hqL.len_le g; omega
              have hmul := Nat.mul_le_mul_right (natFieldBits N) hql; omega)) cm
  have hP := fun {Γ t} (pc : PhaseCode) (cm : Comp pqAtomicOps (reSampI I f) Γ t)
      (hpc : PhaseShiftOK N₀ cP Wpc (compLen (pqAuthEMF w) EC cm)
        (compReq (pqAuthEMF w) EC cm) pc) => by
    have h := AutoCompileMiscPqTight.compilePhase_bits_of_genW (pqAuthEMF w)
      EC pc cm (by omega)
      hpc.len_le hpc.wide_le hpc.offs_le hpc.req_le hpc.pre_body_le (hGW cm)
    have hlit := AutoCompileMiscPqTight.compLitW_le_4_size cm
    have hop := compOpW_1954_le_tightLen cm
    exact h.trans (by omega : _ ≤ 12 + natFieldBits (N₀ + cP + 1) +
      (cP + compLen (pqAuthEMF w) EC cm + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * cm.size + 41 * pqAuthTightCompLen cm +
      compSamps cm * (47 * natFieldBits N) + compQueries cm * (1145 * natFieldBits N))
  exact AutoCompileMiscPqTight.red1_descBits_of_phases (cOp := 41)
    (hP rc.init R.init hrc.init) (hP rc.step R.handle hrc.step) (hP rc.fin R.finish hrc.fin)
    (compLen_asmExtCodeC_le hw hw0 f hI qc hqL R.init)
    (compLen_asmExtCodeC_le hw hw0 f hI qc hqL R.handle)
    (compLen_asmExtCodeC_le hw hw0 f hI qc hqL R.finish)
    (Nat.mul_le_mul_left 47 hnfbN) (Nat.mul_le_mul_left 1145 hnfbN)

private theorem auth1_nat_desc_qc_aux {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    {S : Setup} {b : QueryBudget} (hB : bits (stepCostBudget S b) ≤ 408)
    {N w : Nat} (Bm : Nat) (W : CanonWidths)
    (hW : RAMWordWindow w) (hw0 : 0 < w) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (qc : QueryCode (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
    (hqW : QueryW N qc) (hqL : QueryL 1145 qc) (hqR : QueryR 3 qc)
    (rc : RedCode) (ks : List Nat)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 : Nat}
    (pb1 : authPhaseB L1 S1 Q1 (clampIn1 P).init = true) (pb2 : authPhaseB L2 S2 Q2 P.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P.finish = true)
    (nb1 : compNB N1 (clampIn1 P).init = true) (nb2 : compNB N2 P.handle = true)
    (nb3 : compNB N3 P.finish = true)
    (hSz : P.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b))
    (hrc : let R := reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
             (canonAuthSigDdhR W (clampIn1 P))
      let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
      compLen (pqAuthEMF w) EC R.init ≤ 4150000 → compLen (pqAuthEMF w) EC R.handle ≤ 4150000 →
      compLen (pqAuthEMF w) EC R.finish ≤ 4150000 → RedCodeSmall22 12000 776 rc)
    (hClSz : clampExprSize 1 rIn ≤ 98 := by decide)
    (hc1 : L1 + 500 * Q1 ≤ 4150000 := by decide) (hr1 : 7 * (N1 + 25 * Q1) ≤ 2000000 := by decide)
    (hc2 : L2 + 500 * Q2 ≤ 4150000 := by decide) (hr2 : 7 * (N2 + 25 * Q2) ≤ 2000000 := by decide)
    (hc3 : L3 + 500 * Q3 ≤ 4150000 := by decide) (hr3 : 7 * (N3 + 25 * Q3) ≤ 2000000 := by decide)
    (hTotL : (L1 + L2 + L3) + 500 * (Q1 + Q2 + Q3) ≤ 3000000 := by decide)
    (hTotS : S1 + S2 + S3 ≤ 500 := by decide) (hTotQ : Q1 + Q2 + Q3 ≤ 800 := by decide) :
    let R := reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
      (canonAuthSigDdhR W (clampIn1 P))
    let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
    let T := withKindFuels (compileRedB Bm w (pqAuthEMF w) EC R rc) ks
    T.descBits ≤ 2 ^ 30 ∧ 256 * T.descBits ≤ 2 ^ 38 := by
  intro R EC T
  have mkP : ∀ {Γ t L0 S0 Q0 N0} (c0 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      authPhaseB L0 S0 Q0 c0 = true → compNB N0 c0 = true →
      L0 + 500 * Q0 ≤ 4150000 → 7 * (N0 + 25 * Q0) ≤ 2000000 →
      let c1 := reSampC (pqBaseSampFn w hw0) (canonAuthSigDdhC W c0)
      compLen (pqAuthEMF w) EC c1 ≤ 4150000 ∧ compReq (pqAuthEMF w) EC c1 ≤ 2000000 := by
    intro Γ t L0 S0 Q0 N0 c0 hPB hNB hL hR
    obtain ⟨_, _, _, hN, hT⟩ := canonAuthSigDdhC_stats W c0
    obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB; have mN := compNodes_le_of_nb hNB
    have cL := compLen_asmExtCodeC_le (I := pqAuthSigAndDdhIface) hW.1 hw0
      (pqBaseSampFn w hw0) rfl qc hqL (reSampC (pqBaseSampFn w hw0) (canonAuthSigDdhC W c0))
    have cR := compReq_asmExtCodeC_le_7_nodes (I := pqAuthSigAndDdhIface) hW.1 hw0
      (pqBaseSampFn w hw0) rfl qc hqR (reSampC (pqBaseSampFn w hw0) (canonAuthSigDdhC W c0))
    simp only [pqAuthTightCompLen_reSampC] at cL; simp only [compNodes_reSampC] at cR
    have m1 := Nat.mul_le_mul_left 500 pQ; have m2 := Nat.mul_le_mul_left 25 pQ
    dsimp only [EC]; exact ⟨by omega, by omega⟩
  obtain ⟨pl1, pr1⟩ := mkP _ pb1 nb1 hc1 hr1
  obtain ⟨pl2, pr2⟩ := mkP _ pb2 nb2 hc2 hr2
  obtain ⟨pl3, pr3⟩ := mkP _ pb3 nb3 hc3 hr3
  have hrc' := hrc pl1 pl2 pl3
  obtain ⟨s1s, s1q, s1sz, _, s1l⟩ := canonAuthSigDdhC_stats W (clampIn1 P).init
  obtain ⟨s2s, s2q, s2sz, _, s2l⟩ := canonAuthSigDdhC_stats W P.handle
  obtain ⟨s3s, s3q, s3sz, _, s3l⟩ := canonAuthSigDdhC_stats W P.finish
  obtain ⟨p1l, p1s, p1q⟩ := of_authPhaseB pb1; obtain ⟨p2l, p2s, p2q⟩ := of_authPhaseB pb2
  obtain ⟨p3l, p3s, p3q⟩ := of_authPhaseB pb3
  have hSz1 := size_clampIn1_le P
  unfold CostedReduction.size at hSz hSz1
  change (clampIn1 P).init.size + P.handle.size + P.finish.size ≤
    P.init.size + P.handle.size + P.finish.size + clampExprSize 1 rIn + 2 at hSz1
  unfold reductionSizeBudget at hSz
  have hLen : pqAuthTightRed1Len R ≤ 3000000 := by
    dsimp only [R, pqAuthTightRed1Len, reSampR, canonAuthSigDdhR]
    simp only [pqAuthTightCompLen_reSampC]
    change pqAuthTightCompLen (canonAuthSigDdhC W (clampIn1 P).init) +
      pqAuthTightCompLen (canonAuthSigDdhC W P.handle) +
      pqAuthTightCompLen (canonAuthSigDdhC W P.finish) ≤ 3000000
    omega
  have hSmp : redSamps1 R ≤ 500 := by
    dsimp only [R, redSamps1, reSampR, canonAuthSigDdhR]
    simp only [compSamps_reSampC]
    change compSamps (canonAuthSigDdhC W (clampIn1 P).init) +
      compSamps (canonAuthSigDdhC W P.handle) +
      compSamps (canonAuthSigDdhC W P.finish) ≤ 500
    omega
  have hQry : redQueries1 R ≤ 800 := by
    dsimp only [R, redQueries1, reSampR, canonAuthSigDdhR]
    simp only [compQueries_reSampC]
    change compQueries (canonAuthSigDdhC W (clampIn1 P).init) +
      compQueries (canonAuthSigDdhC W P.handle) +
      compQueries (canonAuthSigDdhC W P.finish) ≤ 800
    omega
  have hD := res1_descBits_le_asmExtCodeC_tight (I := pqAuthSigAndDdhIface) (N₀ := 2 ^ 22) Bm
    hW.1 hW.2 hw0 (by decide) (by have := hW.2; omega) (two_pow_22_le_of_wordCap hW.1 hwc) hNw hwc
    (pqBaseSampFn w hw0) rfl qc hqW hqL R rc ks
    ⟨hrc'.init.toShiftOK le_rfl pl1 pr1, hrc'.step.toShiftOK le_rfl pl2 pr2,
     hrc'.fin.toShiftOK le_rfl pl3 pr3⟩
  have hF1 := natFieldBits_two_pow_22_le
  have hF2 := natFieldBits_le_of_lt_two_pow (n := 2 ^ 22 + 12000 + 1) (k := 23) (by decide)
  have hF3 := Nat.mul_le_mul_left 12001 (show 44 + natFieldBits (2 ^ 22) ≤ 92 by omega)
  have hF4 := Nat.mul_le_mul hLen (show 85 + natFieldBits (2 ^ 22) ≤ 133 by omega)
  have hSzR : R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 98 + 2 + 30 * 800 := by
    unfold reductionSizeBudget
    change (reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
      (canonAuthSigDdhR W (clampIn1 P))).size ≤ _
    rw [size_reSampR]
    change (canonAuthSigDdhC W (clampIn1 P).init).size + (canonAuthSigDdhC W P.handle).size +
      (canonAuthSigDdhC W P.finish).size ≤ _
    omega
  unfold reductionSizeBudget at hSzR
  dsimp only [T, EC] at hD ⊢; exact ⟨by omega, by omega⟩

theorem a1s2H_nat_descBits_le_tight_qc (S : Setup) (b : QueryBudget)
    (hB : bits (stepCostBudget S b) ≤ 408)
    {N w : Nat} (Bm : Nat) (W : CanonWidths)
    (hW : RAMWordWindow w) (hw0 : 0 < w) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (qc : QueryCode (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
    (hqW : QueryW N qc) (hqL : QueryL 1145 qc) (hqR : QueryR 3 qc)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : Nat)
    (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hLX : LayW w (pbPqLay 32)) (hLQ : LayW w authQLay) (hLB : LayW w boolLay)
    (ks : List Nat) (dst : Nat := 3) (hdst : dst ≤ 2 ^ 21 := by decide) :
    let R := reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
      (canonAuthSigDdhR W (clampIn1 (a1s2KindProgH S b)))
    let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
    let rc := natRC hw0 (pqAuthEMF w) EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
      (pbPqLay 32) hLX (unitSer w []) authQLay hLQ (authRSer w [])
      boolLay hLB (pbPairSer w 1569 64 []) dst
    let T := withKindFuels (compileRedB Bm w (pqAuthEMF w) EC R rc) ks
    T.descBits ≤ 2 ^ 30 ∧ 256 * T.descBits ≤ 2 ^ 38 :=
  auth1_nat_desc_qc_aux (a1s2KindProgH S b) hB Bm W hW hw0 hNw hwc qc hqW hqL hqR _ ks
    (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (a1s2H_handle_pb S b) (a1s2H_finish_pb S b)
    (compNB_clampPhase1 (a1s2H_init_nb S b)) (a1s2H_handle_nb S b) (a1s2H_finish_nb S b)
    (a1s2KindProgH_size_le S b) (fun l1 l2 l3 => ⟨
      natInitPC_small22 hW.1 hW.2 hw0 FB HB _ xI _ tDI tSI dst hFB hHB l1 hdst
        (pbPqLay 32) hLX rfl (by decide) (by rw [pbPqLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hW.1 hW.2 hw0 FB _ xS _ tDS tSS dst hFB l2 hdst hLQ,
      natFinishPC_small22 hW.1 hW.2 hw0 FB _ xF _ tDF tSF dst hFB l3 hdst
        boolLay hLB rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide)
        (sp_pbPairSer 1569 64 [])⟩)

theorem a1g2H_nat_descBits_le_tight_qc (S : Setup) (b : QueryBudget)
    (hB : bits (stepCostBudget S b) ≤ 408)
    {N w : Nat} (Bm : Nat) (W : CanonWidths)
    (hW : RAMWordWindow w) (hw0 : 0 < w) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N)
    (qc : QueryCode (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)))
    (hqW : QueryW N qc) (hqL : QueryL 1145 qc) (hqR : QueryR 3 qc)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : Nat)
    (hFB : FB ≤ 2 ^ 192) (hHB : HB ≤ 2 ^ 192)
    (hLX : LayW w (pbPairLay 32 32)) (hLQ : LayW w authQLay) (hLB : LayW w boolLay)
    (ks : List Nat) (dst : Nat := 3) (hdst : dst ≤ 2 ^ 21 := by decide) :
    let R := reSampR (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0)
      (canonAuthSigDdhR W (clampIn1 (a1g2KindProgH S b)))
    let EC := asmExtCodeC (atomicSampCodeR w hw0 rfl) qc concreteCompMapCfmCode
    let rc := natRC hw0 (pqAuthEMF w) EC R FB HB xI xS xF tDI tSI tDS tSS tDF tSF
      (pbPairLay 32 32) hLX (unitSer w []) authQLay hLQ (authRSer w [])
      boolLay hLB (pbSer w 32 []) dst
    let T := withKindFuels (compileRedB Bm w (pqAuthEMF w) EC R rc) ks
    T.descBits ≤ 2 ^ 30 ∧ 256 * T.descBits ≤ 2 ^ 38 :=
  auth1_nat_desc_qc_aux (a1g2KindProgH S b) hB Bm W hW hw0 hNw hwc qc hqW hqL hqR _ ks
    (authPhaseB_clampPhase1 (a1g2H_init_pb S b)) (a1g2H_handle_pb S b) (a1g2H_finish_pb S b)
    (compNB_clampPhase1 (a1g2H_init_nb S b)) (a1g2H_handle_nb S b) (a1g2H_finish_nb S b)
    (a1g2KindProgH_size_le S b) (fun l1 l2 l3 => ⟨
      natInitPC_small22 hW.1 hW.2 hw0 FB HB _ xI _ tDI tSI dst hFB hHB l1 hdst
        (pbPairLay 32 32) hLX rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hW.1 hW.2 hw0 FB _ xS _ tDS tSS dst hFB l2 hdst hLQ,
      natFinishPC_small22 hW.1 hW.2 hw0 FB _ xF _ tDF tSF dst hFB l3 hdst
        boolLay hLB rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbSer w 32 []) (by rw [pbSer_len]; decide) (sp_pbSer 32 [])⟩)

end ArbitraryQueryCode

end Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
