/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Form1.AuthGapDhKHSize
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH

/-!
# Tight Raw-Program Statistics for `Auth` Reductions (`PqMFTightRawAuth`)

Untrusted, proofs only. Exports generic 1-stage/2-stage `Auth` `RawStats` builders
and concrete `RawStats1` / `RawStats2` at `N₀ = 2 ^ 22` for `Auth.sig` and `Auth.shcr`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth

open OracleSpec
open CodeSize (compNodes wideSum)
open CompCompile (compLen compReq)
open CompileRed (PhaseCode RedCode compilePhase)
open CompileRed2 (RedCode2)
open CompileSim (compileRedB)
open CompileSim2 (compileRed2B)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH (shcrAuth1KeyKindProgH_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1s2KindProgH)
open Form1.AuthGapDhKHSize (a1s2KindProgH_size_le)
open Form1.KindFuel (withKindFuels withKindFuels2)
open Form1.Pqxdh.CanonAuFuelsT (authPqMFRedsTOf canonAuTSigNatRCG canonAuTruncR
  canonKiTruncC_auth_stats)
open Form1.Pqxdh.CanonComp (canonAuthPrimR2 querySerReSamp tightWidths)
open Form1.Pqxdh.Desc (compQueries compSamps natFieldBits_le_386_of_lt_w192)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampIn2 size_clampIn1_le
  size_clampIn2_le)
open Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  bits_stepCostBudget_le_408_of_unboundedAuthSide canonAuShcrNatRC2 fits_of_le_two_pow_24
  wordCap_lt_two_pow_w)
open Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG auAuthSigDdhCapG_le auPTagCapG_le
  pqECNatReSampG queryLG queryRG)
open Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Native.PqAnsBridge (PqIfaceAnsBridge)
open Native.PqPhaseCodec (boolLay_phaseDesLen fin2Pair_pbPair_phaseDesLen layW_authQ layW_bool
  layW_fin2Pair layW_pb layW_pbPair pbPairLay_phaseDesLen pbPairSer_root_len pbPqLay_phaseDesLen
  pbSer_len sp_pbPairSer sp_pbSer sp_unitSer unitSer_len)
open Native.PqPhaseLaySer (boolLay fin2PairLay pbPairLay pbPairSer pbPqLay pbSer unitSer)
open Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqAuthSigDdhQuerySer)
open PqAuthMFTable (pqAuthEMF)
open PqMFNodesAuth1 (a1s2H_finish_nb a1s2H_handle_nb a1s2H_init_nb)
open PqMFNodesAuth2 (shcrAH_chDone_nb shcrAH_finish_nb shcrAH_handlePost_nb shcrAH_handlePre_nb
  shcrAH_init_nb shcrAH_resume_nb)
open PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open PqMFTightAuth (PhaseCodeSmall22 RedCode2Small22 RedCodeSmall22 a1s2H_finish_pb
  a1s2H_handle_pb a1s2H_init_pb authPhaseB authPhaseB_clampPhase1 authPhaseB_clampPhase3
  canonAuthPrimC_stats compNB_clampPhase1 compNB_clampPhase3 compNodes_reSampC compQueries_reSampC
  compSamps_reSampC of_authPhaseB pqAuthTightCompLen pqAuthTightCompLen_reSampC shcrAH_chDone_pb
  shcrAH_finish_pb shcrAH_handlePost_pb shcrAH_handlePre_pb shcrAH_init_pb shcrAH_resume_pb)
open PqMFTightAuthCodec (auth_handlePC_small22 auth_shcr_prePC_small22 compLen_asmExtCodeC_le
  compReq_asmExtCodeC_le_7_nodes natCdPC_small22 natFin2PC_small22 natFinishPC_small22
  natInitPC_small22 natResPC_small22 wordsFor_fb_hb2M_le_two_pow_192)
open PqMFTightNoQHM (PhaseCodeNoQHM QuerySerNoQHM noQHM_authRSer noQHM_natCdPC noQHM_natFin2PC
  noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC noQHM_natPrePC noQHM_natResPC
  noQHM_pbPairSer noQHM_pbSer noQHM_pqAuthPrimQuerySer noQHM_pqAuthSigDdhQuerySer noQHM_unitSer)
open PqMFTightRawKeyInd (compilePhase_raw_pqAuthEMF_G rawStats1_of_compileRedB
  rawStats2_of_compileRed2B)
open PqMFTightReloc (RawStats1 RawStats2 countHalt countMacro countQuery)
open PqSampR (pqSampR)
open ReSamp (SampFn reSampC reSampI reSampR reSampR2 size_reSampR size_reSampR2)
open UnifSamp (wordCap wordCap_ge_two_pow_35)
open _root_.MainSecurity (BitCodec natFieldBits)
open _root_.ReductionDsl (Comp CostedReduction GameCodec Iface TwoStageCostedReduction Ty bits
  pqAtomicOps pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (stepCostBudget)

/-! ## §1. Generic 1-Stage & 2-Stage `Auth` `RawStats` Builders -/

abbrev PhaseCanonStats {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ0 Γ1 : List (Ty pqAtomicSig)} {t0 t1 : Ty pqAtomicSig} (Ksz Kn Klen : Nat)
    (c0 : Comp pqAtomicOps I Γ0 t0) (c1 : Comp pqAtomicOps I Γ1 t1) : Prop :=
  compSamps c1 = compSamps c0 ∧ compQueries c1 = compQueries c0 ∧
    c1.size ≤ c0.size + Ksz * compQueries c0 ∧
    compNodes c1 ≤ compNodes c0 + Kn * compQueries c0 ∧
    pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0

section GenericRaw

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

private theorem phase_len_req_pqAuthG {w L0 S0 Q0 N0 Ksz Kn Klen : Nat} (hw : 64 ≤ w) (hw0 : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (Sr : PqIfaceQuerySer B w) (capG : I.Tag → Nat) {Γ0 Γ1 t0 t1}
    {c0 : Comp pqAtomicOps I Γ0 t0} {c1 : Comp pqAtomicOps I Γ1 t1}
    (hst : PhaseCanonStats Ksz Kn Klen c0 c1)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true) :
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    compLen (pqAuthEMF w) EC (reSampC f c1) ≤ L0 + Klen * Q0 ∧
      compReq (pqAuthEMF w) EC (reSampC f c1) ≤ 7 * (N0 + Kn * Q0) := by
  intro EC; obtain ⟨_, _, pQ⟩ := of_authPhaseB hPB; have := compNodes_le_of_nb hNB
  obtain ⟨_, _, _, _, _⟩ := hst
  have cL := compLen_asmExtCodeC_le hw hw0 f hI _ (queryLG (querySerReSamp Sr f) hw0 capG) (reSampC f c1)
  have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f hI _ (queryRG (querySerReSamp Sr f) hw0 capG) (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL; simp only [compNodes_reSampC] at cR
  have := Nat.mul_le_mul_left Klen pQ; have := Nat.mul_le_mul_left Kn pQ
  dsimp only [EC, pqECNatReSampG]; exact ⟨by omega, by omega⟩

private theorem phase_raw_pqAuthG {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (pc : PhaseCode) (hpc : PhaseCodeSmall22 12000 776 pc) (hno : PhaseCodeNoQHM pc)
    {Γ0 Γ1 t0 t1} {Ksz Kn Klen L0 S0 Q0 N0 : Nat}
    {c0 : Comp pqAtomicOps I Γ0 t0} {c1 : Comp pqAtomicOps I Γ1 t1}
    (hst : PhaseCanonStats Ksz Kn Klen c0 c1)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hlB : L0 + Klen * Q0 ≤ 4150000) (hrB : 7 * (N0 + Kn * Q0) ≤ 2000000) :
    let EC := pqECNatReSampG w (by have := hs.1.1; omega) f hI Sr capG
    let p := compilePhase w (pqAuthEMF w) EC pc (reSampC f c1)
    p.length ≤ 12000 + (L0 + Klen * Q0) + 1 ∧
      wideSum (2 ^ 22) p ≤ 776 + 4 * (reSampC f c1).size +
        41 * (L0 + Klen * Q0) + S0 * (47 * 386) + Q0 * (5 * 386) ∧
      c1.size ≤ c0.size + Ksz * Q0 ∧
      countQuery p ≤ Q0 ∧ countHalt p ≤ Q0 + 1 ∧ countMacro p = 0 := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨cl, cr⟩ := phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG hst hPB hNB
  have hcap : ∀ g, capG g ≤ wordCap w := fun g =>
    le_trans (hcapLe g) (fits_of_le_two_pow_24 hs.1.1 (by decide)).2
  have hNN : 2 ^ 22 ≤ wordCap w :=
    le_trans (by decide : 2 ^ 22 ≤ 2 ^ 35 - 1) (wordCap_ge_two_pow_35 (by have := hs.1.1; omega))
  have hnfb : natFieldBits (wordCap w) ≤ 386 :=
    natFieldBits_le_386_of_lt_w192 (wordCap_lt_two_pow_w hs.1.1) hs.1.2
  have h := compilePhase_raw_pqAuthEMF_G (N₀ := 2 ^ 22) (N := wordCap w) hs.1.1 hs.1.2
    (by decide) (by have := hs.1.2; omega) hNN le_rfl hcap f hI Sr hSr pc hno (reSampC f c1)
    (hpc.toShiftOK le_rfl (le_trans cl hlB) (le_trans cr hrB))
  simp only [pqAuthTightCompLen_reSampC, compSamps_reSampC, compQueries_reSampC] at h
  obtain ⟨_, _, pQ⟩ := of_authPhaseB hPB; obtain ⟨_, _, _, _, _⟩ := hst
  have := Nat.mul_le_mul_left Klen pQ; have := Nat.mul_le_mul_left Ksz pQ
  have := Nat.mul_le_mul (show compSamps c1 ≤ S0 by omega) (Nat.mul_le_mul_left 47 hnfb)
  have := Nat.mul_le_mul (show compQueries c1 ≤ Q0 by omega) (Nat.mul_le_mul_left 5 hnfb)
  exact ⟨by omega, by omega, by omega, by omega, by omega, h.2.2.2.2⟩

theorem generic_auth_raw1 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (P0 P1 : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) {Ksz Kn Klen : Nat}
    (st1 : PhaseCanonStats Ksz Kn Klen P0.init P1.init)
    (st2 : PhaseCanonStats Ksz Kn Klen P0.handle P1.handle)
    (st3 : PhaseCanonStats Ksz Kn Klen P0.finish P1.finish)
    (rc : RedCode) (ks : List Nat)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 L1B L2B L3B WB QB HB : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true) (pb2 : authPhaseB L2 S2 Q2 P0.handle = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.finish = true)
    (nb1 : compNB N1 P0.init = true) (nb2 : compNB N2 P0.handle = true) (nb3 : compNB N3 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hrc : let hw0 : 0 < w := by have := hs.1.1; omega
      let EC := pqECNatReSampG w hw0 f hI Sr capG
      compLen (pqAuthEMF w) EC (reSampC f P1.init) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handle) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.finish) ≤ 4150000 →
      RedCodeSmall22 12000 776 rc)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.step) (hno3 : PhaseCodeNoQHM rc.fin)
    (hl1 : L1 + Klen * Q1 ≤ 4150000 := by decide) (hr1 : 7 * (N1 + Kn * Q1) ≤ 2000000 := by decide)
    (hl2 : L2 + Klen * Q2 ≤ 4150000 := by decide) (hr2 : 7 * (N2 + Kn * Q2) ≤ 2000000 := by decide)
    (hl3 : L3 + Klen * Q3 ≤ 4150000 := by decide) (hr3 : 7 * (N3 + Kn * Q3) ≤ 2000000 := by decide)
    (hL1B : 12000 + (L1 + Klen * Q1) + 1 ≤ L1B := by decide)
    (hL2B : 12000 + (L2 + Klen * Q2) + 1 ≤ L2B := by decide)
    (hL3B : 12000 + (L3 + Klen * Q3) + 1 ≤ L3B := by decide)
    (hWB : 3 * 776 + 4 * (2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3)) +
      41 * (L1 + L2 + L3 + Klen * (Q1 + Q2 + Q3)) +
      (S1 + S2 + S3) * (47 * 386) + (Q1 + Q2 + Q3) * (5 * 386) ≤ WB := by decide)
    (hQB : Q1 + Q2 + Q3 ≤ QB := by decide) (hHB : Q1 + Q2 + Q3 + 3 ≤ HB := by decide) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    RawStats1 (2 ^ 22) L1B L2B L3B WB QB HB 0
      (withKindFuels (compileRedB 35 w (pqAuthEMF w) EC (reSampR f P1) rc) ks) := by
  intro hw0 EC
  have := bits_stepCostBudget_le_408_of_unboundedAuthSide hs
  have hrc' := hrc
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st1 pb1 nb1).1 hl1)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st2 pb2 nb2).1 hl2)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st3 pb3 nb3).1 hl3)
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.init hrc'.init hno1 st1 pb1 nb1 hl1 hr1
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.step hrc'.step hno2 st2 pb2 nb2 hl2 hr2
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.fin hrc'.fin hno3 st3 pb3 nb3 hl3 hr3
  have := size_reSampR f P1
  dsimp only [CostedReduction.size, reSampR] at this
  unfold CostedReduction.size reductionSizeBudget at hSz0
  simp only [Nat.mul_add, Nat.add_mul] at hWB
  refine rawStats1_of_compileRedB 35 w (pqAuthEMF w) EC (reSampR f P1) rc ks ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [EC, reSampR]; omega

theorem generic_auth_raw2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → Nat) (hcapLe : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hSr : QuerySerNoQHM Sr)
    (P0 P1 : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) {Ksz Kn Klen : Nat}
    (st1 : PhaseCanonStats Ksz Kn Klen P0.init P1.init)
    (st2 : PhaseCanonStats Ksz Kn Klen P0.handlePre P1.handlePre)
    (st3 : PhaseCanonStats Ksz Kn Klen P0.chDone P1.chDone)
    (st4 : PhaseCanonStats Ksz Kn Klen P0.resume P1.resume)
    (st5 : PhaseCanonStats Ksz Kn Klen P0.handlePost P1.handlePost)
    (st6 : PhaseCanonStats Ksz Kn Klen P0.finish P1.finish)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    {L1 S1 Q1 N1 L2 S2 Q2 N2 L3 S3 Q3 N3 L4 S4 Q4 N4 L5 S5 Q5 N5 L6 S6 Q6 N6
     L1B L2B L3B L4B L5B L6B WB Q1B Q2B H1B H2B : Nat}
    (pb1 : authPhaseB L1 S1 Q1 P0.init = true) (pb2 : authPhaseB L2 S2 Q2 P0.handlePre = true)
    (pb3 : authPhaseB L3 S3 Q3 P0.chDone = true) (pb4 : authPhaseB L4 S4 Q4 P0.resume = true)
    (pb5 : authPhaseB L5 S5 Q5 P0.handlePost = true) (pb6 : authPhaseB L6 S6 Q6 P0.finish = true)
    (nb1 : compNB N1 P0.init = true) (nb2 : compNB N2 P0.handlePre = true)
    (nb3 : compNB N3 P0.chDone = true) (nb4 : compNB N4 P0.resume = true)
    (nb5 : compNB N5 P0.handlePost = true) (nb6 : compNB N6 P0.finish = true)
    (hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hrc : let hw0 : 0 < w := by have := hs.1.1; omega
      let EC := pqECNatReSampG w hw0 f hI Sr capG
      compLen (pqAuthEMF w) EC (reSampC f P1.init) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handlePre) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.chDone) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.resume) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.handlePost) ≤ 4150000 →
      compLen (pqAuthEMF w) EC (reSampC f P1.finish) ≤ 4150000 →
      RedCode2Small22 12000 776 rc)
    (hno1 : PhaseCodeNoQHM rc.init) (hno2 : PhaseCodeNoQHM rc.pre) (hno3 : PhaseCodeNoQHM rc.cd)
    (hno4 : PhaseCodeNoQHM rc.res) (hno5 : PhaseCodeNoQHM rc.post) (hno6 : PhaseCodeNoQHM rc.fin)
    (hl1 : L1 + Klen * Q1 ≤ 4150000 := by decide) (hr1 : 7 * (N1 + Kn * Q1) ≤ 2000000 := by decide)
    (hl2 : L2 + Klen * Q2 ≤ 4150000 := by decide) (hr2 : 7 * (N2 + Kn * Q2) ≤ 2000000 := by decide)
    (hl3 : L3 + Klen * Q3 ≤ 4150000 := by decide) (hr3 : 7 * (N3 + Kn * Q3) ≤ 2000000 := by decide)
    (hl4 : L4 + Klen * Q4 ≤ 4150000 := by decide) (hr4 : 7 * (N4 + Kn * Q4) ≤ 2000000 := by decide)
    (hl5 : L5 + Klen * Q5 ≤ 4150000 := by decide) (hr5 : 7 * (N5 + Kn * Q5) ≤ 2000000 := by decide)
    (hl6 : L6 + Klen * Q6 ≤ 4150000 := by decide) (hr6 : 7 * (N6 + Kn * Q6) ≤ 2000000 := by decide)
    (hL1B : 12000 + (L1 + Klen * Q1) + 1 ≤ L1B := by decide)
    (hL2B : 12000 + (L2 + Klen * Q2) + 1 ≤ L2B := by decide)
    (hL3B : 12000 + (L3 + Klen * Q3) + 1 ≤ L3B := by decide)
    (hL4B : 12000 + (L4 + Klen * Q4) + 1 ≤ L4B := by decide)
    (hL5B : 12000 + (L5 + Klen * Q5) + 1 ≤ L5B := by decide)
    (hL6B : 12000 + (L6 + Klen * Q6) + 1 ≤ L6B := by decide)
    (hWB : 6 * 776 + 4 * (2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6)) +
      41 * (L1 + L2 + L3 + L4 + L5 + L6 + Klen * (Q1 + Q2 + Q3 + Q4 + Q5 + Q6)) +
      (S1 + S2 + S3 + S4 + S5 + S6) * (47 * 386) +
      (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) * (5 * 386) ≤ WB := by decide)
    (hQ1B : Q1 + Q2 + Q3 ≤ Q1B := by decide) (hQ2B : Q4 + Q5 + Q6 ≤ Q2B := by decide)
    (hH1B : Q1 + Q2 + Q3 + 3 ≤ H1B := by decide) (hH2B : Q4 + Q5 + Q6 + 3 ≤ H2B := by decide) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let EC := pqECNatReSampG w hw0 f hI Sr capG
    RawStats2 (2 ^ 22) L1B L2B L3B L4B L5B L6B WB Q1B Q2B H1B H2B 0
      (withKindFuels2 (compileRed2B 35 w (pqAuthEMF w) EC (reSampR2 f P1) rc) ksPre ksPost) := by
  intro hw0 EC
  have := bits_stepCostBudget_le_408_of_unboundedAuthSide hs
  have hrc' := hrc
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st1 pb1 nb1).1 hl1)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st2 pb2 nb2).1 hl2)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st3 pb3 nb3).1 hl3)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st4 pb4 nb4).1 hl4)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st5 pb5 nb5).1 hl5)
    (le_trans (phase_len_req_pqAuthG hs.1.1 hw0 f hI Sr capG st6 pb6 nb6).1 hl6)
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.init hrc'.init hno1 st1 pb1 nb1 hl1 hr1
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.pre hrc'.pre hno2 st2 pb2 nb2 hl2 hr2
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.cd hrc'.cd hno3 st3 pb3 nb3 hl3 hr3
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.res hrc'.res hno4 st4 pb4 nb4 hl4 hr4
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.post hrc'.post hno5 st5 pb5 nb5 hl5 hr5
  obtain ⟨_, _, _, _, _, _⟩ := phase_raw_pqAuthG hs f hI capG hcapLe Sr hSr rc.fin hrc'.fin hno6 st6 pb6 nb6 hl6 hr6
  have := size_reSampR2 f P1
  dsimp only [TwoStageCostedReduction.size, reSampR2] at this
  unfold TwoStageCostedReduction.size reductionSizeBudget at hSz0
  simp only [Nat.mul_add, Nat.add_mul] at hWB
  refine rawStats2_of_compileRed2B 35 w (pqAuthEMF w) EC (reSampR2 f P1) rc ksPre ksPost
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals dsimp only [EC, reSampR2]; omega

end GenericRaw

/-! ## §2. Concrete `Auth.sig` & `Auth.shcr` Raw-Program Statistics -/

/-- Exact `RawStats1` for `Auth.sig` (`authPqMFRedsTOf.sig`) at `N₀ = 2 ^ 22`. -/
theorem auth_sig_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats1 (2 ^ 22) 69501 2352551 51001 181000000 640 643 0
      (authPqMFRedsTOf S b hs.1.1 n F).sig := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (a1s2KindProgH S b)
  exact generic_auth_raw1 (I := pqAuthSigAndDdhIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthSigDdhCapG authAnsCap) (auAuthSigDdhCapG_le (by decide))
    (pqAuthSigDdhQuerySer hw0) (noQHM_pqAuthSigDdhQuerySer hw0) P0 (canonAuTruncR tightWidths P0)
    (canonKiTruncC_auth_stats tightWidths P0.init) (canonKiTruncC_auth_stats tightWidths P0.handle)
    (canonKiTruncC_auth_stats tightWidths P0.finish) (canonAuTSigNatRCG S b hs.1.1 n F) F.sigKs
    (authPhaseB_clampPhase1 (a1s2H_init_pb S b)) (a1s2H_handle_pb S b) (a1s2H_finish_pb S b)
    (compNB_clampPhase1 (a1s2H_init_nb S b)) (a1s2H_handle_nb S b) (a1s2H_finish_nb S b)
    (by have h0 := size_clampIn1_le (a1s2KindProgH S b); have h1 := a1s2KindProgH_size_le S b
        dsimp only [P0, clampExprSize] at h0 ⊢; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        (pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl (by decide)
        (by rw [pbPqLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbPairSer w 1569 64 []) (by rw [pbPairSer_root_len]; decide) (sp_pbPairSer 1569 64 [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbPairSer w 1569 64 []) 3)

private theorem canonAuthPrimR2_phase_stats {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (P0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    let P1 := canonAuthPrimR2 tightWidths P0
    PhaseCanonStats 30 25 500 P0.init P1.init ∧ PhaseCanonStats 30 25 500 P0.handlePre P1.handlePre ∧
    PhaseCanonStats 30 25 500 P0.chDone P1.chDone ∧ PhaseCanonStats 30 25 500 P0.resume P1.resume ∧
    PhaseCanonStats 30 25 500 P0.handlePost P1.handlePost ∧ PhaseCanonStats 30 25 500 P0.finish P1.finish :=
  ⟨canonAuthPrimC_stats tightWidths P0.init, canonAuthPrimC_stats tightWidths P0.handlePre,
   canonAuthPrimC_stats tightWidths P0.chDone, canonAuthPrimC_stats tightWidths P0.resume,
   canonAuthPrimC_stats tightWidths P0.handlePost, canonAuthPrimC_stats tightWidths P0.finish⟩

/-- Exact `RawStats2` for `Auth.shcr` (`authPqMFRedsTOf.shcr`, 2-stage) at `N₀ = 2 ^ 22`. -/
theorem auth_shcr_rawStats {S : Setup} {b : QueryBudget} {w n : Nat}
    (hs : UnboundedAuthSide S b w n) (F : AuthNatFuels) :
    RawStats2 (2 ^ 22) 55007 2997551 24501 350317 2997551 25001 356000000 960 1030 963 1033 0
      (authPqMFRedsTOf S b hs.1.1 n F).shcr := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hw8 : 8 ≤ w := by have := hs.1.1; omega
  let H := shcrAuth1KeyKindProgH S b; let P0 := clampIn2 H; let P1 := canonAuthPrimR2 tightWidths P0
  obtain ⟨st1, st2, st3, st4, st5, st6⟩ := canonAuthPrimR2_phase_stats P0
  have pb1 := authPhaseB_clampPhase1 (shcrAH_init_pb S b)
  have pb4 := authPhaseB_clampPhase3 (shcrAH_resume_pb S b)
  have pb6 := authPhaseB_clampPhase3 (shcrAH_finish_pb S b)
  have nb1 := compNB_clampPhase1 (shcrAH_init_nb S b)
  have nb4 := compNB_clampPhase3 (shcrAH_resume_nb S b)
  have nb6 := compNB_clampPhase3 (shcrAH_finish_nb S b)
  have hSz0 : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100 := by
    dsimp only [P0, H]; have h0 := size_clampIn2_le H
    have h1 := shcrAuth1KeyKindProgH_size_le S b; dsimp only [H, clampExprSize] at h0; omega
  have hres : RawStats2 (2 ^ 22) 55007 2997551 24501 350317 2997551 25001 356000000 960 1030 963 1033 0
      (withKindFuels2 (compileRed2B 35 w (pqAuthEMF w)
        (pqECNatReSampG w hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) (auAuthPrimCapG authAnsCap))
        (reSampR2 (pqBaseSampFn w hw0) P1) (canonAuShcrNatRC2 S b hs.1.1 n F)) F.shcrKsPre F.shcrKsPost) :=
    generic_auth_raw2 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
      (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
      (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 P1 st1 st2 st3 st4 st5 st6
      (canonAuShcrNatRC2 S b hs.1.1 n F) F.shcrKsPre F.shcrKsPost
      pb1 (shcrAH_handlePre_pb S b) (shcrAH_chDone_pb S b) pb4 (shcrAH_handlePost_pb S b) pb6
      nb1 (shcrAH_handlePre_nb S b) (shcrAH_chDone_nb S b) nb4 (shcrAH_handlePost_nb S b) nb6 hSz0
      (fun l1 l2 l3 l4 l5 l6 => ⟨
        natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
          (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) rfl (by decide)
          (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
        auth_shcr_prePC_small22 hs.1.1 hs.1.2 hw0 1568 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
        natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
          boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
          (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 []),
        natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l4 (by decide)
          (pbPairLay 32 1568) (layW_pbPair hw8 32 1568) rfl (by decide) (by rw [pbPairLay_phaseDesLen]; decide),
        auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l5 (by decide) (layW_authQ hs.1.1),
        natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l6 (by decide)
          (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair hw8 32 1568))
          rfl (by decide) (by rw [fin2Pair_pbPair_phaseDesLen]; decide)
          (pbSer w 1568 []) (by rw [pbSer_len]; decide) (sp_pbSer 1568 [])⟩)
      (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
      (noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w [true]) (noQHM_pbSer w 1568 [true]) 3)
      (noQHM_natCdPC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3)
      (noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
      (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
      (noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_pbSer w 1568 []) 3)
  exact hres

end Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
