/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrDX
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK

/-! # Strong Per-Phase Simulation & Touched-Memory Summaries (`PqCanonKiShcrResFinal`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (shcrKindChDoneC
  shcrKindFinishC shcrKindStTy)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW numRegs regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Touched.NatInvAt (natPrePC_touched_where_at)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShpOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR2
  mapQueryRed2 tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrDX (kiEX kiShcrBodyTB
  kiShcr_exactX_and_tB_both kiShcr_exactX_cd_headline_le kiShcr_exactX_fin_headline_le
  kiShcr_exactX_init_headline_le kiShcr_exactX_res_tight_le kiShcr_queries_core)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits (kiShcr_fitsW_and_reach_cd
  kiShcr_fitsW_and_reach_init kiShcr_phase_fin kiShcr_phase_handle_both kiShcr_phase_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef (KiAns LNLe lnLe_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide (fits_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (PreOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 clampTypeCost
  cost_clampPhase1_le cost_clampPhase3_le pqPrimToAuthR2_clampIn2 redQueriesIn2_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonKeyIndNatFuels
  canonKiAuthPrimC_cost_le keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (KiPause KiQ KiSt KiTy L_ki
  kiHonPull)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (kiPauseShp stShpRaw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (KiShcrStrongPhasesQ kiIn2
  kiQArg kiShcrGs kiShcrPh kiShcrRd kiShcrT kiShcrW kiUpd)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn kiShcrFB kiShcrHB kiShcr_hw0 kiShcr_layoutOK_all
  pqAuthPrim_gsuppFiniteAll queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  RespLeaf kiShcrNBase kiShcrNTop kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_cd_eq
  canonKiShcrHR2_fin_eq canonKiShcrHR2_post_eq canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq
  kiShcr_pbSer_time_le kiShcr_rSer_time_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canon2_hp_le_hm
  canonKiShcrH_redGenOK2HT natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at
  natInit_phaseOKG_and_touched_at natPost_phaseOKG_and_touched_at
  natRes_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon2Hp pqCanon2HpRes pqCanonDelta
  pqCanonFB pqCanonHB pqCanonHm pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK
  pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (keyIndQ_ndesSlopeTD_le layW_bool
  layW_fin2Pair layW_keyIndQ layW_pbPair natHandlePC natPrePC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd boolLay
  bool_layEnc bool_layOK fin2PairLay fin2Pair_layEnc fin2Pair_layOK keyIndGame_decR_encode
  keyIndQLay keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK keyIndQ_valFitsW_of_fits
  keyIndRSer keyIndRSer_bits pbPairLay pbPair_layEnc pbPair_layOK pbSer pbSer_bits unitSer
  unitSer_bits valFitsW_of_noNatList)
open MainSecurity (Fits RAMCfg RAMProgram RAMSnapshot ramRunPhase stepFuel wordsFor)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (Comp Env Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open SignalPqxdh.Costed (AuthPTag PB pqAuthPrimIface)
open SignalPqxdh.Security (keyIndKindCounts)
open SignalPqxdh.Security.RAM (keyIndGame shcrWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros WireCodec nativeWire)

set_option allowUnsafeReducibility true in
attribute [local semireducible] shcrKindStTy clampIn2

attribute [local irreducible] shcr1KeyKindInitC shcr1KeyKindHandlePreCH shcrKindChDoneC
  shcr1KeyKindResumeCH shcr1KeyKindHandlePostCH shcrKindFinishC

section
variable (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
private abbrev KiEC := pqECNatAuthPrim w hw0 keyIndAnsCap
private abbrev KiF (n : ℕ) := canonKeyIndHeadlineFuels S b n
private abbrev KiHm (n : ℕ) : ℕ := pqCanonHm S b b.q_ro (keyIndNIO n) n
private abbrev KiRd := kiShcrRd S b hw0
private abbrev KiC0 (rem : Fin 2 → ℕ) : ℕ := keyIndKindCounts b 0 - rem 0
private abbrev KiC1 (rem : Fin 2 → ℕ) : ℕ := keyIndKindCounts b 1 - rem 1
private abbrev KiRemOK (rem : Fin 2 → ℕ) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1
private abbrev KiInv (w n hp : ℕ) (τ : Ty pqAtomicSig) (snap : RAMSnapshot numRegs) (v : τ.denote) : Prop :=
  NatInvAt w sEnc (kiShcrHB w n) hp (KiHm S b n) τ snap v
abbrev KiTch (p : RAMProgram numRegs) (T : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (P : List Bool → RAMCfg numRegs → Prop) : Prop :=
  ∀ {out : List Bool} {c_end : RAMCfg numRegs},
    some (out, c_end) ∈ supportWhere (wireAnsPred (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
      (@ramRunPhase _ (wireSpec (kiPrJ w hw0)) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
        _ w MainSecurity.RAMMacros.none p T snap bs) → P out c_end
abbrev KiTchLt (B : ℕ) (snap : RAMSnapshot numRegs) : Prop := ∀ a ∈ snap.touched, a < B
abbrev KiTchB (B : ℕ) (out : List Bool) (c : RAMCfg numRegs) : Prop :=
  (∀ a ∈ c.touched, a < B) ∧ ∃ c' tail, MainSecurity.BitCodec.decode (α := Bytes) out = some (c', tail)
abbrev KiTchR (t : KeyIndQuery S) (B : ℕ) (out : List Bool) (c : RAMCfg numRegs) : Prop :=
  (∀ a ∈ c.touched, a < B) ∧ out = MainSecurity.BitCodec.encode ((keyIndGame S).decR t out)
abbrev KiPreOut (t : KeyIndQuery S) (out : List Bool) : Prop :=
  PreOut (rIn := .prod (PB 1568) (PB 3168)) (ch := PB 1568) (rIn2 := .prod (PB 32) (PB 1568))
    (out := PB 1568) (kiShcrW S) t out
private abbrev ShcrRF {S : Setup} (r : ((pqKeyIndCodec S).R).denote) : Prop :=
  NoDhSecretsKeyInd r ∧ LeafAll (RespLeaf 14563) ((pqKeyIndCodec S).R) r
private abbrev KiStR (k : ℕ) (s : shcrKindStTy.denote) : Prop :=
  BShpOK L_ki shcrKindStTy stShpRaw s ∧ LNLe (kiShcrNBase S b + 40000 * k) shcrKindStTy s

private def stepTD (n : ℕ) : ℕ := 70 * (n + 1) + 17600000
private def stepTS : ℕ := 110000000
private def kΔ (n : ℕ) : Fin 2 → ℕ :=
  pqCanonDelta 8120 (keyIndKindCounts b 0) n 280 100 240050000 (canonKeyIndSplitNums S b).shcr
private def finC (n : ℕ) : ℕ := (KiF S b n).shcrTDF + (35 * (KiRd S b hw0).finish.cost + (KiF S b n).shcrXF)
private def hpI (n : ℕ) : ℕ := kiShcrHB w n + ((KiF S b n).shcrTDI + (35 * (KiRd S b hw0).init.cost + (KiF S b n).shcrXI))
private def hp1 (n c0 c1 : ℕ) : ℕ := hpI S b hw0 n + c0 * kΔ S b n 0 + c1 * kΔ S b n 1
private def hpD (n : ℕ) : ℕ :=
  hp1 S b hw0 n (keyIndKindCounts b 0) (keyIndKindCounts b 1) + ((KiF S b n).shcrTDC + (35 * (KiRd S b hw0).chDone.cost + (KiF S b n).shcrXC))
private def hp2 (n c0 c1 : ℕ) : ℕ :=
  hpI S b hw0 n + ((KiF S b n).shcrTDR + (35 * (KiRd S b hw0).resume.cost + (KiF S b n).shcrXR)) + c0 * kΔ S b n 0 + c1 * kΔ S b n 1
end

private theorem hp_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (rem : Fin 2 → ℕ) :
    hpD S b hw0 n + finC S b hw0 n ≤ KiHm S b n ∧ hpD S b hw0 n ≤ KiHm S b n ∧
    hp1 S b hw0 n (KiC0 b rem) (KiC1 b rem) ≤ KiHm S b n ∧
    hp2 S b hw0 n (KiC0 b rem) (KiC1 b rem) + finC S b hw0 n ≤ KiHm S b n ∧
    hp2 S b hw0 n (KiC0 b rem) (KiC1 b rem) ≤ KiHm S b n ∧
    hp1 S b hw0 n (KiC0 b rem) (KiC1 b rem) +
      ((KiF S b n).shcrTDC + (35 * (KiRd S b hw0).chDone.cost + (KiF S b n).shcrXC)) ≤ hpD S b hw0 n := by
  let R0 := shcrKeyInd1KeyKindAtomicProgH S b
  let Rd := KiRd S b hw0
  let KC := keyIndKindCounts b
  let H := pqCanon2Hp w (keyIndNIO n) Rd.init.cost Rd.chDone.cost Rd.resume.cost Rd.finish.cost
    ((KiF S b n).shcrXF + 800000000 * KC 0) 8120 (KC 0) n 280 100 240050000 (canonKeyIndSplitNums S b).shcr
  have hMain : ∀ d0 d1, d0 ≤ KC 0 → d1 ≤ KC 1 → H d0 d1 ≤ KiHm S b n := fun d0 d1 hd0 hd1 => by
    have hT := shcrKH_toAuth_inRange S b
    have hTc := pqPrimToAuthR2_clampIn2 _ ▸ redQueriesIn2_clampIn2 _ _ hT
    have := cost_clampPhase1_le R0.init
    have := cost_clampPhase3_le R0.resume
    have := cost_clampPhase3_le R0.finish
    have : clampTypeCost (.prod (PB 1568) (PB 3168)) ≤ 10000 ∧
        clampTypeCost (.prod (PB 32) (PB 1568)) ≤ 10000 := by decide
    have : 1000000000 * KC 0 ≤ 500000000 * (KC 0 * (KC 0 + 1)) := by cases KC 0 <;> nlinarith
    refine canon2_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 KC rfl rfl hd0 hd1
      (by decide) (by decide) (by decide)
      (by dsimp only [KiF, KC, canonKeyIndHeadlineFuels, canonKeyIndNatFuels] at *; omega)
      (canonKeyIndSplitNums S b).shcr ?_ (canonKeyIndSplitOK S b).shcr.split_le
    dsimp only [Rd, KiRd, kiShcrRd, canonKiShcrHR2, reSampR2]
    rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
    have := canonKiAuthPrimC_cost_le _ hTc.init
    have := canonKiAuthPrimC_cost_le _ hT.chDone
    have := canonKiAuthPrimC_cost_le _ hTc.resume
    have := canonKiAuthPrimC_cost_le _ hTc.finish
    have := (canonKeyIndSplitOK S b).shcr.fix_le
    dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC, pqPrimToAuthR2, clampIn2, R0] at *
    omega
  have hP : hpD S b hw0 n + finC S b hw0 n ≤ H (KC 0) (KC 1) ∧
      hp2 S b hw0 n (KiC0 b rem) (KiC1 b rem) + finC S b hw0 n ≤ H (KiC0 b rem) (KiC1 b rem) := by
    dsimp only [H, KC, hpD, hp1, hp2, hpI, kΔ, finC, pqCanon2Hp, pqCanon2HpRes, KiF, Rd, KiRd,
      canonKeyIndHeadlineFuels, canonKeyIndNatFuels, kiShcrHB, kiShcrFB, pqCanonHB, pqCanonFB]
    exact ⟨by omega, by omega⟩
  have hD := hP.1.trans (hMain _ _ le_rfl le_rfl)
  have h2 := hP.2.trans (hMain (KiC0 b rem) (KiC1 b rem) (Nat.sub_le _ _) (Nat.sub_le _ _))
  have := Nat.mul_le_mul_right (kΔ S b n 0) (Nat.sub_le (keyIndKindCounts b 0) (rem 0))
  have := Nat.mul_le_mul_right (kΔ S b n 1) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  have hCD : hp1 S b hw0 n (KiC0 b rem) (KiC1 b rem) +
      ((KiF S b n).shcrTDC + (35 * (KiRd S b hw0).chDone.cost + (KiF S b n).shcrXC)) ≤ hpD S b hw0 n := by
    dsimp only [hpD, hp1, KiC0, KiC1]
    omega
  exact ⟨hD, (Nat.le_add_right _ _).trans hD,
    (Nat.le_add_right _ _).trans (hCD.trans ((Nat.le_add_right _ _).trans hD)),
    h2, (Nat.le_add_right _ _).trans h2, hCD⟩

private def sentinelDecBytes (bs : List Bool) : Bytes :=
  match MainSecurity.BitCodec.decode (α := Bytes) bs with
  | some (x, _) => x
  | none => List.replicate 118078 0

private theorem sentinel_decode_and_out {bs : List Bool} {c : Bytes}
    (h : sentinelDecBytes bs = c) (hl : c.length ≤ 118077) :
    (∃ c' tail, MainSecurity.BitCodec.decode (α := Bytes) bs = some (c', tail)) ∧
      (nativeWire ([] : Bytes)).decodeOut bs = c := by
  unfold sentinelDecBytes at h; cases hd : MainSecurity.BitCodec.decode (α := Bytes) bs with
  | none => rw [hd] at h; have := congrArg List.length h; rw [List.length_replicate] at this; omega
  | some p => rw [hd] at h; exact ⟨⟨p.1, p.2, rfl⟩, by simp [nativeWire, MainSecurity.WireCodec.decodeOut, hd, h]⟩

private theorem phaseOKG_rel_mono_gsupp {w hw0 p T snap bs Γ t}
    {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t} {ρ β₁ β₂ m₁ m₂ R₁ R₂}
    (h : ∀ v ∈ kiShcrGs hw0 cm ρ, ∀ pr, R₁ pr (m₁ v) → R₂ pr (m₂ v))
    (hOK : kiShcrPh hw0 p T snap bs cm ρ (β := β₁) m₁ R₁) :
    kiShcrPh hw0 p T snap bs cm ρ (β := β₂) m₂ R₂ := by
  rcases hOK with ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, q, r, s, h1, h2, h3, h4, h5, h6, h7, h8, hs⟩
  exact ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o, q, r, s, h1, h2, h3, h4, h5, h6, h7, h8,
    fun v c' hpc hFD hv => let ⟨hp, u1, u2, u3⟩ := hs v c' hpc hFD hv; ⟨hp, u1, u2, h v hv _ u3⟩⟩

private theorem inOK_of_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (bs : List Bool) (hbs : bs.length ≤ keyIndNIO n + 1) :
    InOK w (kiShcrHB w n) bs := by
  have hw0 := kiShcr_hw0 h.hw64; have := h.hw64
  have hmul := Nat.mul_le_mul
    (show keyIndNIO n + 1 ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 by omega)
    (show 2 ≤ w + 1 by omega)
  refine ⟨fits_mono hbs (fits_of_ramWidthOK h.widthOK (by omega)), ?_⟩
  rw [DslWordCodecProofs.packBits_length hw0]
  have hdiv := Nat.div_le_div_right (c := w) (show bs.length + w - 1 ≤ (keyIndNIO n + w - 1) + w by omega)
  rw [Nat.add_div_right _ hw0] at hdiv
  simp only [kiShcrHB, kiShcrFB, wordsFor, Nat.ne_of_gt hw0, ↓reduceIte] at hdiv ⊢; omega

private theorem lay_ndes_le {t : Ty pqAtomicSig} (L : Lay t) {w n len : ℕ}
    (hw192 : w ≤ 192) (hs : laySlope L + 2 ≤ 70) (hc : layConst L ≤ 5000) (hlen : len ≤ keyIndNIO n + 1) :
    ndesSlopeTD L w len ≤ 70 * (keyIndNIO n + 1) + 30000 := by
  have := Nat.mul_le_mul hs hlen; unfold ndesSlopeTD; omega

private theorem kiShcr_halts {w : ℕ} (hw0 : 0 < w) {Γ τ α P_prog fuel snap bs}
    {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ} {ρ f Rel}
    (hqin : Compile.CompCompileOn.QueriesIn (fun g => KiPrimInlTag tightWidths g) cm)
    (hOK : kiShcrPh hw0 P_prog fuel snap bs cm ρ (β := α) f Rel) :
    KiTch hw0 P_prog fuel snap bs (fun out _ => ∃ s' v, v ∈ kiShcrGs hw0 cm ρ ∧ Rel (out, s') (f v)) := fun ho => by
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  obtain ⟨_, _, hsome, -, -, v, -, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries w MainSecurity.RAMMacros.none sEnc (KiAns hw0) (fun g _ => KiPrimInlTag tightWidths g)
      _ _ _ _ _ _ _ _ hOK (compQFit_of_queriesIn _ _ hqin _) _ (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  exact ⟨_, v, hv, hrel⟩

private theorem stepFuel_of (S : Setup) (b : QueryBudget) {w n tB cCost xF tPre tSuf sufC : ℕ}
    (t : KeyIndQuery S) (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val)
    (hSum : (stepTD n + 5) + (sufC + (2 + 2 * stepTS)) ≤ tPre + tSuf) (hSuf15 : sufC ≤ 15)
    (ht1 : tB ≤ 35 * cCost + xF) (ht2 : tB ≤ kiShcrBodyTB S b kk) :
    (stepTD n + 5) + tB + (sufC + (2 + 2 * stepTS)) + 1 ≤
      stepFuel w (tPre + (35 * cCost + xF) + tSuf + 1)
        (pqCanonKindList 8120 (keyIndKindCounts b 0) n 280 100 240050000 (canonKeyIndSplitNums S b).shcr) (keyIndGame S) t := by
  simp only [stepFuel, hkind]
  refine le_min (by omega) ?_
  dsimp only [pqCanonKindList]
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl <;> (
    simp only [kiShcrBodyTB, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at ht2 ⊢
    dsimp only [stepTD, stepTS]
    omega)

private theorem rem_update_props (b : QueryBudget) (rem : Fin 2 → ℕ) (kk : Fin 2)
    (hrem : 0 < rem kk) (hr : KiRemOK b rem) :
    KiRemOK b (kiUpd rem kk) ∧
    (∀ S {w : ℕ} (hw0 : 0 < w) n tB, tB ≤ kiShcrBodyTB S b kk →
      hp1 S b hw0 n (KiC0 b rem) (KiC1 b rem) + (stepTD n + tB + 2) ≤
        hp1 S b hw0 n (KiC0 b (kiUpd rem kk)) (KiC1 b (kiUpd rem kk)) ∧
      hp2 S b hw0 n (KiC0 b rem) (KiC1 b rem) + (stepTD n + tB) ≤
        hp2 S b hw0 n (KiC0 b (kiUpd rem kk)) (KiC1 b (kiUpd rem kk))) := by
  have hne : (1 : Fin 2) ≠ 0 ∧ (0 : Fin 2) ≠ 1 := ⟨by decide, by decide⟩
  have hΔ : ∀ S n tB, tB ≤ kiShcrBodyTB S b kk → stepTD n + tB + 2 ≤ kΔ S b n kk := by
    intro S n tB htB
    rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl <;> (
      simp only [kiShcrBodyTB, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte] at htB
      dsimp only [kΔ, pqCanonDelta, stepTD]
      omega)
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl <;> (
    refine ⟨by simp only [KiRemOK, kiUpd, Function.update_self, Function.update_of_ne hne.1, Function.update_of_ne hne.2]; omega,
      fun S _ hw0 n tB htB => ?_⟩
    have := hΔ S n tB htB
    dsimp only [hp1, hp2, KiC0, KiC1, kiUpd]
    simp only [Function.update_self, Function.update_of_ne hne.1, Function.update_of_ne hne.2]
    first
      | rw [show keyIndKindCounts b 0 - (rem 0 - 1) = (keyIndKindCounts b 0 - rem 0) + 1 by omega, Nat.add_mul, Nat.one_mul]
      | rw [show keyIndKindCounts b 1 - (rem 1 - 1) = (keyIndKindCounts b 1 - rem 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    generalize hpI S b hw0 n = H0
    generalize (KiF S b n).shcrTDR + (35 * (KiRd S b hw0).resume.cost + (KiF S b n).shcrXR) = R0
    omega)

private theorem kiShcr_nSteps (B Q : ℕ) :
    (B + 40000 * (Q + 1) + 40000 ≤ B + 40000 * (2 * Q - Q + 2)) ∧ (Q + 1 ≤ 2 * Q + 2) ∧
    (∀ k, k ≤ Q → Q - k + 1 ≤ 2 * Q + 2 ∧ 2 * Q - k + 2 ≤ 2 * Q + 2 ∧ B + 40000 * (Q - k + 1) ≤ B + 40000 * (Q + 1)) ∧
    (∀ k, k + 1 ≤ Q → k ≤ Q ∧ Q - (k + 1) + 1 ≤ 2 * Q + 2 ∧ 2 * Q - (k + 1) + 2 ≤ 2 * Q + 2 ∧
      B + 40000 * (Q - (k + 1) + 1) + 40000 ≤ B + 40000 * (Q - k + 1) ∧
      B + 40000 * (Q - (k + 1) + 1) + 40000 ≤ B + 40000 * (Q + 1) ∧
      B + 40000 * (2 * Q - (k + 1) + 2) + 40000 ≤ B + 40000 * (2 * Q - k + 2)) :=
  ⟨by omega, by omega, fun _ _ => ⟨by omega, by omega, by omega⟩, fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

private theorem encR_of {S : Setup} {w : ℕ} (hw0 : 0 < w) {Γ σ P_prog fuel snap bs}
    {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ (.prod (pqKeyIndCodec S).R σ)} {ρ t B}
    {Inv : RAMSnapshot numRegs → σ.denote → Prop}
    (hqi : Compile.CompCompileOn.QueriesIn (fun g => KiPrimInlTag tightWidths g) cm)
    (hBoth : kiShcrPh hw0 P_prog fuel snap bs cm ρ (fun p => (MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t p.1), p.2))
      (fun p q => p.1 = q.1 ∧ Inv p.2 q.2) ∧
      KiTch hw0 P_prog fuel snap bs (fun _ c_end => ∀ a ∈ c_end.touched, a < B)) :
    kiShcrPh hw0 P_prog fuel snap bs cm ρ (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧ Inv p.2 q.2) ∧
    KiTch hw0 P_prog fuel snap bs (KiTchR S t B) :=
  ⟨phaseOKG_rel_mono_gsupp (fun _ _ _ ⟨he, hi⟩ => ⟨by rw [he, keyIndGame_decR_encode], hi⟩) hBoth.1,
   fun {out _} ho => let ⟨_, v, _, hrel⟩ := kiShcr_halts hw0 hqi hBoth.1 ho
     ⟨hBoth.2 ho, by rw [show out = MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) from hrel.1, keyIndGame_decR_encode]⟩⟩

abbrev KiTchAll {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (P : KiShcrStrongPhasesQ S b h.hw64 n nQ) : Prop :=
  let hw0 := kiShcr_hw0 h.hw64
  let B := canonSpace S b b.q_ro (keyIndNIO n)
  let T := kiShcrT S b h.hw64 hw0 n
  let G := keyIndGame S
  let W := kiShcrW S
  (∀ x, (W.cIn₁.encode x).length ≤ keyIndNIO n →
    KiTch hw0 T.initP T.tInit (MainSecurity.RAMSnapshot.empty numRegs) (W.cIn₁.encode x) (fun _ c => ∀ a ∈ c.touched, a < B)) ∧
  (∀ k r sn s, P.Inv₁ k r sn s → P.Reach₁ k r s → KiTchLt B sn → ∀ c₀, KiTch hw0 T.chDoneP T.tCD sn (W.cAOut.encode c₀) (KiTchB B)) ∧
  (∀ c₀ sn s, P.InvD c₀ sn s → P.ReachD c₀ s → KiTchLt B sn → ∀ x₂, kiIn2 S n x₂ →
    KiTch hw0 T.finishP T.tFin sn (W.cAOut.encode c₀ ++ W.cIn₂.encode x₂) (KiTchB B)) ∧
  (∀ k r sn s t (kk : Fin 2), G.kind t = kk.val → 0 < r kk → (G.encQ t).length ≤ nQ →
    P.Inv₁ (k + 1) r sn s → P.Reach₁ (k + 1) r s → KiTchLt B sn →
    KiTch hw0 T.handlePreP (stepFuel w T.tPre T.tPreK G t) sn (G.encQ t) (fun out c => (∀ a ∈ c.touched, a < B) ∧ KiPreOut S t out)) ∧
  (∀ r t sn pv s, P.InvP r t sn pv s → P.ReachP r t pv s → KiTchLt B sn → ∀ x₂, kiIn2 S n x₂ →
    KiTch hw0 T.resumeP T.tRes sn (W.cIn₂.encode x₂) (KiTchR S t B)) ∧
  (∀ x₂ k r sn s, P.Inv₂ x₂ k r sn s → P.Reach₂ x₂ k r s → KiTchLt B sn → ∀ c₀,
    KiTch hw0 T.finishP T.tFin sn (W.cAOut.encode c₀ ++ W.cIn₂.encode x₂) (KiTchB B)) ∧
  (∀ x₂ k r sn s t (kk : Fin 2), G.kind t = kk.val → 0 < r kk → (G.encQ t).length ≤ nQ →
    P.Inv₂ x₂ (k + 1) r sn s → P.Reach₂ x₂ (k + 1) r s → KiTchLt B sn →
    KiTch hw0 T.handlePostP (stepFuel w T.tPost T.tPostK G t) sn (G.encQ t) (KiTchR S t B))

private theorem phaseProg_natPrePC_t_irrel {w hw0} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {Γ t} {Q R C : Ty pqAtomicSig}
    {E EC fb req xF len tD₁ tS₁ tD₂ tS₂} {qL : Lay Q} {qW : Native.Des.LayW w qL}
    {rS : Native.SerI.NSerI w sEnc regLen R [true]} {pS : Native.SerI.NSerI w sEnc regLen C [true]}
    {dst} {c : Comp pqAtomicOps I Γ t} :
    let pc := natPrePC hw0 fb req xF len tD₁ tS₁ qL qW rS pS dst
    phaseProg pc (compileComp w E EC c pc.offs pc.dst pc.pre.length) =
      compilePhase w E EC (natPrePC hw0 fb req xF len tD₂ tS₂ qL qW rS pS dst) c := rfl

private theorem compilePhase_natHandlePC_t_irrel {w hw0} {ι : Type} {T : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {Γ t} {Q R : Ty pqAtomicSig}
    {E EC fb req xF len tD₁ tS₁ tD₂ tS₂} {qL : Lay Q} {qW : Native.Des.LayW w qL}
    {rS : Native.SerI.NSerI w sEnc regLen R []} {dst} {c : Comp pqAtomicOps I Γ t} :
    compilePhase w E EC (natHandlePC hw0 fb req xF len tD₁ tS₁ qL qW rS dst) c =
      compilePhase w E EC (natHandlePC hw0 fb req xF len tD₂ tS₂ qL qW rS dst) c := rfl

section KiShcrPack

attribute [local irreducible] compilePhase

private abbrev KiHp1 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  hp1 S b hw0 n (KiC0 b rem) (KiC1 b rem)
private abbrev KiHp2 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) (rem : Fin 2 → ℕ) : ℕ :=
  hp2 S b hw0 n (KiC0 b rem) (KiC1 b rem)
private def KiI1 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (_ : ℕ) (rem : Fin 2 → ℕ) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  KiRemOK b rem ∧ KiInv S b w n (KiHp1 S b hw0 n rem) KiSt sn s
private def KiR1 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧ KiRemOK b rem ∧ KiStR S b (b.q_total - k + 1) s
private def KiID (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (_ : Bool) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  KiInv S b w n (hpD S b hw0 n) KiSt sn s
private def KiRD (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (_ : Bool) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  KiStR S b (b.q_total + 1) s
private def KiIP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (rem : Fin 2 → ℕ) (_ : (SignalPqxdh.keyIndSpec S).Domain) (sn : RAMSnapshot numRegs)
    (pv : (kiShcrRd S b hw0).π.denote) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  KiRemOK b rem ∧ KiInv S b w n (KiHp1 S b hw0 n rem) (.prod (embedTy KiPause) KiSt) sn (pv, s)
private def KiRP (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (rem : Fin 2 → ℕ) (_ : (SignalPqxdh.keyIndSpec S).Domain)
    (pv : (kiShcrRd S b hw0).π.denote) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  KiRemOK b rem ∧ KiStR S b (b.q_total + 1) s ∧
  BShpOK L_ki (embedTy KiPause) (kiPauseShp 14563) pv ∧
  LNLe (kiShcrNBase S b + 40000 * (b.q_total + 1)) (embedTy KiPause) pv
private def KiI2 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ)
    (x₂ : Bytes × Bytes) (_ : ℕ) (rem : Fin 2 → ℕ) (sn : RAMSnapshot numRegs)
    (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  kiIn2 S n x₂ ∧ KiRemOK b rem ∧ KiInv S b w n (KiHp2 S b hw0 n rem) KiSt sn s
private def KiR2 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (_ : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ) (s : (kiShcrRd S b hw0).σ.denote) : Prop :=
  k ≤ b.q_total ∧ KiRemOK b rem ∧ KiStR S b (2 * b.q_total - k + 2) s

private theorem kiShcr_hRG {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    @RedGenOK2HT _ _ _ _ (kiPrJ w (kiShcr_hw0 h.hw64))
      (kiPrWS w (kiShcr_hw0 h.hw64)).domCodec (kiPrWS w (kiShcr_hw0 h.hw64)).pairCodec
      _ _ _ _ _ _ _ _ _ 35 w MainSecurity.RAMMacros.none sEnc (KiAns (kiShcr_hw0 h.hw64))
      (pqEMF w) (KiEC (kiShcr_hw0 h.hw64)) (KiRd S b (kiShcr_hw0 h.hw64)) := by
  have := h.hw64
  cases Subsingleton.elim (by omega : 0 < w) (kiShcr_hw0 h.hw64)
  exact canonKiShcrH_redGenOK2HT S b h.hw64 h.hw192

private theorem kiShcr_tsBounds (S : Setup) (b : QueryBudget) (n : ℕ) :
    (KiF S b n).shcrTSI ≤ pqCanonTSMax (keyIndNIO n) ∧
    (KiF S b n).shcrTSC ≤ pqCanonTSMax (keyIndNIO n) ∧
    (KiF S b n).shcrTSF ≤ pqCanonTSMax (keyIndNIO n) ∧
    (KiF S b n).shcrTSR ≤ pqCanonTSMax (keyIndNIO n) ∧
    stepTS ≤ pqCanonTSMax (keyIndNIO n) ∧
    26000000 ≤ (KiF S b n).shcrTSC ∧ 26000000 ≤ (KiF S b n).shcrTSF ∧
    110000000 ≤ (KiF S b n).shcrTSR ∧
    (stepTD n + 5) + (15 + (2 + 2 * stepTS)) ≤ ((KiF S b n).shcrTDP + 5) + (15 + (2 + 2 * (KiF S b n).shcrTSP)) ∧
    (stepTD n + 5) + (7 + (2 + 2 * stepTS)) ≤ ((KiF S b n).shcrTDO + 5) + (7 + (2 + 2 * (KiF S b n).shcrTSO)) := by
  dsimp only [KiF, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, stepTD, stepTS, pqCanonTSMax]
  omega

private theorem kiShcr_hPB5 (w : ℕ) {T0 : ℕ} (hT : 26000000 ≤ T0) (c : Bytes) (hc : c.length ≤ 118077) :
    5 + (pbSer w 1568 []).time c + 5 ≤ T0 := by
  have := kiShcr_pbSer_time_le w (π := []) (by decide) hc
  omega

private theorem kiShcr_hPBb (w : ℕ) (π : List Bool) (c : Bytes) (_ : c.length ≤ 118077) :
    sentinelDecBytes ((pbSer w 1568 π).bits c) = c := by
  rw [pbSer_bits]
  simp only [sentinelDecBytes,
    show MainSecurity.BitCodec.decode (α := Bytes) (MainSecurity.BitCodec.encode c) = some (c, []) by simpa using lawful_bytes c []]

private theorem kiShcr_hRS5 {S : Setup} (w : ℕ) {T0 : ℕ} (hT : 110000000 ≤ T0) (t : KeyIndQuery S)
    (r : (pqKeyIndCodec S).R.denote) (hr : ShcrRF r) :
    5 + (keyIndRSer w []).time r + 5 ≤ T0 := by
  have := kiShcr_rSer_time_le w (π := []) (by decide) t hr.1 hr.2
  omega

private theorem kiShcr_hQInOK {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ_io : nQ ≤ keyIndNIO n)
    (t : KeyIndQuery S) (hq : ((keyIndGame S).encQ t).length ≤ nQ) :
    InOK w (kiShcrHB w n) ((keyIndGame S).encQ t) ∧
    ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ stepTD n ∧
    ValFitsW w sEnc (KiQ S) (kiQArg S t) := by
  have hq_io := hq.trans hnQ_io
  have hin := inOK_of_le h ((keyIndGame S).encQ t) (hq_io.trans (Nat.le_succ _))
  have hd := keyIndQ_ndesSlopeTD_le S (w := w) (n := keyIndNIO n) t hq_io
  have := h.hw192
  change ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ _ at hd
  dsimp only [stepTD, keyIndNIO] at hd ⊢
  exact ⟨hin, by omega, keyIndQ_valFitsW_of_fits t hin.1⟩

private theorem kiShcr_hOutB {w : ℕ} (hw0 : 0 < w) {B Γ P_prog fuel snap bs}
    {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ (PB 1568)} {ρ} {Q : RAMSnapshot numRegs → Prop}
    (hqi : Compile.CompCompileOn.QueriesIn (fun g => KiPrimInlTag tightWidths g) cm)
    (hlen : ∀ v ∈ kiShcrGs hw0 cm ρ, v.length ≤ 118077)
    (hboth : kiShcrPh hw0 P_prog fuel snap bs cm ρ id (fun p c' => sentinelDecBytes p.1 = c' ∧ Q p.2) ∧
      KiTch hw0 P_prog fuel snap bs (fun _ c => ∀ a ∈ c.touched, a < B)) :
    kiShcrPh hw0 P_prog fuel snap bs cm ρ id (fun p c' => (nativeWire ([] : Bytes)).decodeOut p.1 = c' ∧ Q p.2) ∧
    KiTch hw0 P_prog fuel snap bs (KiTchB B) :=
  And.intro (phaseOKG_rel_mono_gsupp (m₂ := id)
      (R₂ := fun p c' => (nativeWire ([] : Bytes)).decodeOut p.1 = c' ∧ Q p.2)
      (fun v hv _ ⟨hd, hq⟩ => ⟨(sentinel_decode_and_out hd (hlen v hv)).2, hq⟩) hboth.1)
    (fun {out c_end} ho => show KiTchB B out c_end from
      let ⟨_, v, hv, hrel⟩ := kiShcr_halts hw0 hqi hboth.1 ho
      ⟨hboth.2 (out := out) (c_end := c_end) ho, (sentinel_decode_and_out hrel.1 (hlen v hv)).1⟩)

private theorem kiShcr_hQE {w : ℕ} (hw0 : 0 < w) {Γ u} {c : Comp pqAtomicOps (kiPrJ w hw0) Γ u} {c0}
    (he : c = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c0))) :
    Compile.CompCompileOn.QueriesIn (fun g => KiPrimInlTag tightWidths g) c :=
  he.symm ▸ queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) c0

private theorem kiShcr_hNTop {S : Setup} {b : QueryBudget} {k : ℕ} (hk : k ≤ 2 * b.q_total + 2) :
    kiShcrNBase S b + 40000 * k + 40000 ≤ kiShcrNTop S b := by
  unfold kiShcrNTop
  omega

private theorem kiShcr_hTBLe {S : Setup} {w : ℕ} (hw0 : 0 < w) {R : KiTy}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) [KiSt, KiQ S] R) s t {xF bTB : ℕ}
    (hxU : kiEX hw0 cm (.cons s (.cons (kiQArg S t) .nil)) ≤ xF)
    (htBK : 35 * costAtS cm (.cons s (.cons (kiQArg S t) .nil)) + kiEX hw0 cm (.cons s (.cons (kiQArg S t) .nil)) ≤ bTB) :
    35 * costAtS cm (.cons s (.cons (kiQArg S t) .nil)) + kiEX hw0 cm (.cons s (.cons (kiQArg S t) .nil)) ≤
      min (35 * cm.cost + xF) bTB :=
  le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hxU) htBK

private theorem kiShcr_hInit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n)
    (x : Bytes × Bytes) (hx : ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).initP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tInit
      (MainSecurity.RAMSnapshot.empty numRegs) ((kiShcrW S).cIn₁.encode x)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).init (.cons x .nil) id
      (fun p q => (kiShcrW S).cAIn.decodeOut p.1 = q.1 ∧
        KiI1 S b (kiShcr_hw0 h.hw64) n b.q_total (keyIndKindCounts b) p.2 q.2) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).initP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tInit
      (MainSecurity.RAMSnapshot.empty numRegs) ((kiShcrW S).cIn₁.encode x)
      (fun _ c => ∀ a ∈ c.touched, a < canonSpace S b b.q_ro (keyIndNIO n)) := by
  let hw0 := kiShcr_hw0 h.hw64
  have hw8 : 8 ≤ w := le_trans (by decide) h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let nIO := keyIndNIO n
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let W := kiShcrW S
  let B0 := canonSpace S b b.q_ro nIO
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let l1 := pbPairLay 1568 3168
  let KC := keyIndKindCounts b
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hpB := hp_bounds S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK)
  have hLI := (kiShcr_layoutOK_all S b h.hw64 n).1
  have hTSI := (kiShcr_tsBounds S b n).1
  have hNW := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSI h.widthOK
  have hSp : pqCanonHm S b b.q_ro nIO n + F.shcrTSI ≤ B0 :=
    pqCanonHm_add_ts_le (q_off := b.q_ro) (n := n) S b hTSI
  have hin := inOK_of_le h (W.cIn₁.encode x) (hx.trans (Nat.le_succ _))
  have hHp0 : KiHp1 S b hw0 n KC = hpI S b hw0 n := by dsimp only [KiHp1, hp1, KiC0, KiC1, KC]; simp
  have hboth := natInit_phaseOKG_and_touched_at (I := J) (B := B0) hw0 MainSecurity.RAMMacros.none sEnc A E EC
    fb hb 3 (compReq E EC Rd.init) (hpI S b hw0 n) hm F.shcrXI (35 * Rd.init.cost + F.shcrXI) F.shcrTDI F.shcrTSI
    _ hSp l1 (layW_pbPair hw8 1568 3168) rfl (unitSer w []) (unitSer_t w []) Rd.init
    (hRG.init (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) Rd.init))
    le_rfl W.cAIn.decodeOut hNW hLI le_rfl (hHp0 ▸ (hpB KC).2.2.1)
    (W.cIn₁.encode x) hin (pbPair_layEnc 1568 3168 x).symm (pbPair_layOK 1568 3168 x)
    (valFitsW_of_noNatList sEnc l1 rfl x ((pbPair_layEnc 1568 3168 x).symm ▸ hin.1))
    (lay_ndes_le l1 h.hw192 (by decide) (by decide) (hx.trans (Nat.le_succ _)))
    (unitSer_tS_le w) (fun _ => by rw [unitSer_bits])
    (Nat.add_le_add_left (kiShcr_exactX_init_headline_le h.hw64 hx) _) le_rfl (kiShcr_fitsW_and_reach_init h hw0 hx).1
  exact And.imp_left (phaseOKG_rel_mono
    (Rel₂ := fun p (q : Unit × KiSt.denote) => W.cAIn.decodeOut p.1 = q.1 ∧ KiI1 S b hw0 n b.q_total KC p.2 q.2)
    (fun _ _ ⟨hd, hN⟩ => ⟨hd, ⟨le_rfl, le_rfl⟩, by rwa [hHp0]⟩)) hboth

private theorem kiShcr_hCD {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (k : ℕ) (rem : Fin 2 → ℕ) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (hInv : KiI1 S b (kiShcr_hw0 h.hw64) n k rem sn s) (hRch : KiR1 S b (kiShcr_hw0 h.hw64) k rem s)
    (htch0 : KiTchLt B sn) (c : Bool) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).chDoneP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tCD sn ((kiShcrW S).cAOut.encode c)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).chDone (.cons s (.cons c .nil)) id
      (fun p (c' : Bytes) => (kiShcrW S).cCh.decodeOut p.1 = c' ∧ KiID S b (kiShcr_hw0 h.hw64) n c p.2 s) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).chDoneP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tCD sn ((kiShcrW S).cAOut.encode c) (KiTchB B) := by
  let hw0 := kiShcr_hw0 h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let nIO := keyIndNIO n
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let W := kiShcrW S
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let pS0 := pbSer w 1568 []
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hpB := hp_bounds S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK)
  have hLC := (kiShcr_layoutOK_all S b h.hw64 n).2.2.1
  have hTS := kiShcr_tsBounds S b n
  have hTSC := hTS.2.1
  have hC26 := hTS.2.2.2.2.2.1
  have hSL := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.1
  obtain ⟨hfits, hlen⟩ := kiShcr_fitsW_and_reach_cd h hw0 (Nat.le_add_right _ _)
    (kiShcr_hNTop (hSL k hRch.1).1) hRch.2.2.1 hRch.2.2.2 c
  have hcLen : (W.cAOut.encode c).length = 1 := by cases c <;> rfl
  have hin := inOK_of_le h (W.cAOut.encode c) (hcLen.symm ▸ Nat.le_add_left 1 _)
  have hboth := natCD_phaseOKG_and_touched_at (I := J) (B := B) hw0 MainSecurity.RAMMacros.none sEnc A E EC
    fb hb 3 (compReq E EC Rd.chDone) (KiHp1 S b hw0 n rem) (hpD S b hw0 n) hm F.shcrXC (35 * Rd.chDone.cost + F.shcrXC)
    F.shcrTDC F.shcrTSC _ ((pqCanonHm_add_ts_le (n := n) S b hTSC).trans hB) boolLay (layW_bool w) rfl pS0 (pbSer_t w 1568 [])
    Rd.chDone (hRG.chDone (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) Rd.chDone))
    le_rfl sentinelDecBytes (·.length ≤ 118077) hlen
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSC h.widthOK) hLC (hpB rem).2.2.2.2.2
    (hpB rem).2.1 (kiShcr_hPB5 w hC26) (kiShcr_hPBb w []) sn htch0 hInv.2 (W.cAOut.encode c) hin
    (bool_layEnc c).symm (bool_layOK c) (valFitsW_of_noNatList sEnc boolLay rfl c ((bool_layEnc c).symm ▸ hin.1))
    (by rw [hcLen]; have := h.hw192; have : laySlope boolLay + 2 ≤ 20 ∧ layConst boolLay ≤ 500 := by decide
        dsimp only [F, KiF, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, ndesSlopeTD]; omega)
    (Nat.add_le_add_left (kiShcr_exactX_cd_headline_le h.hw64 s c) _) le_rfl hfits
  exact kiShcr_hOutB hw0 (Q := fun sn' => KiID S b hw0 n c sn' s) (kiShcr_hQE hw0 (canonKiShcrHR2_cd_eq S b hw0)) hlen hboth

private theorem kiShcr_hFin {S : Setup} {b : QueryBudget} {w n N hp_cur B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    (hΔ : hp_cur + finC S b (kiShcr_hw0 h.hw64) n ≤ KiHm S b n)
    (c : Bool) (sn : RAMSnapshot numRegs) (s : KiSt.denote)
    (hNInv : KiInv S b w n hp_cur KiSt sn s)
    (hsR : BShpOK L_ki KiSt stShpRaw s) (hsLN : LNLe N KiSt s)
    (htch0 : KiTchLt B sn) (x₂ : Bytes × Bytes) (hx₂ : kiIn2 S n x₂) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) id
      (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂) (KiTchB B) := by
  let hw0 := kiShcr_hw0 h.hw64
  have hw8 : 8 ≤ w := le_trans (by decide) h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let nIO := keyIndNIO n
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let W := kiShcrW S
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let l2 := pbPairLay 32 1568
  let w32 := layW_pbPair hw8 32 1568
  let f32 := fin2PairLay l2
  let pS0 := pbSer w 1568 []
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hLF := (kiShcr_layoutOK_all S b h.hw64 n).2.2.2.2.2
  have hTS := kiShcr_tsBounds S b n
  have hTSF := hTS.2.2.1
  have hF26 := hTS.2.2.2.2.2.2.1
  obtain ⟨hfits, hlen⟩ := (kiShcr_phase_fin h hw0 hN0 hNT hsR c x₂).2 hsLN hx₂
  let bs := W.cAOut.encode c ++ W.cIn₂.encode x₂
  have hbsLen : bs.length ≤ nIO + 1 := by
    rw [List.length_append, show (W.cAOut.encode c).length = 1 by cases c <;> rfl, Nat.add_comm]
    exact Nat.add_le_add_right hx₂ 1
  have hin := inOK_of_le h bs hbsLen
  have hbyEnc : bs = layEnc sEnc f32 (c, x₂) := by rw [fin2Pair_layEnc, pbPair_layEnc]; rfl
  have hboth := natFin2_phaseOKG_and_touched_at (I := J) (B := B) hw0 MainSecurity.RAMMacros.none sEnc A E EC
    fb hb 3 (compReq E EC Rd.finish) hp_cur hm F.shcrXF (35 * Rd.finish.cost + F.shcrXF) F.shcrTDF F.shcrTSF
    _ ((pqCanonHm_add_ts_le (n := n) S b hTSF).trans hB) f32 (layW_fin2Pair w32) rfl pS0 (pbSer_t w 1568 []) Rd.finish
    (hRG.finish (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) Rd.finish))
    le_rfl sentinelDecBytes (·.length ≤ 118077) hlen
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSF h.widthOK) hLF (by decide) hΔ (kiShcr_hPB5 w hF26) (kiShcr_hPBb w [])
    sn htch0 hNInv bs hin hbyEnc (fin2Pair_layOK _ (pbPair_layOK 32 1568 x₂))
    (valFitsW_of_noNatList sEnc f32 rfl (c, x₂) (hbyEnc ▸ hin.1))
    (lay_ndes_le f32 h.hw192 (by decide) (by decide) hbsLen)
    (Nat.add_le_add_left (kiShcr_exactX_fin_headline_le h hsR c hx₂) _) le_rfl hfits
  have ho := kiShcr_hOutB hw0 (Q := fun _ => True) (kiShcr_hQE hw0 (canonKiShcrHR2_fin_eq S b hw0)) hlen
    ⟨phaseOKG_rel_mono (fun _ _ hd => ⟨hd, trivial⟩) hboth.1, hboth.2⟩
  exact ho.imp (fun h1 =>
    show kiShcrPh hw0 _ _ sn bs Rd.finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun p c' => (nativeWire []).decodeOut p.1 = c') from phaseOKG_rel_mono (fun _ _ h => h.1) h1) id

private theorem kiShcr_hRes {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (rem : Fin 2 → ℕ) (t : (SignalPqxdh.keyIndSpec S).Domain) (sn : RAMSnapshot numRegs)
    (pv : (kiShcrRd S b (kiShcr_hw0 h.hw64)).π.denote) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (hInv : KiIP S b (kiShcr_hw0 h.hw64) n rem t sn pv s) (hRch : KiRP S b (kiShcr_hw0 h.hw64) rem t pv s)
    (htch0 : KiTchLt B sn) (x₂ : Bytes × Bytes) (hx₂ : kiIn2 S n x₂) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).resumeP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tRes sn ((kiShcrW S).cIn₂.encode x₂)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).resume (.cons s (.cons pv (.cons x₂ .nil)))
      (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧ KiI2 S b (kiShcr_hw0 h.hw64) n x₂ b.q_total rem p.2 q.2) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).resumeP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tRes sn ((kiShcrW S).cIn₂.encode x₂) (KiTchR S t B) := by
  let hw0 := kiShcr_hw0 h.hw64
  have hw8 : 8 ≤ w := le_trans (by decide) h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let W := kiShcrW S
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let l2 := pbPairLay 32 1568
  let w32 := layW_pbPair hw8 32 1568
  let rS0 := keyIndRSer w []
  let encR := fun t r => MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hpB := hp_bounds S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK)
  have hLR := (kiShcr_layoutOK_all S b h.hw64 n).2.2.2.1
  have hTS := kiShcr_tsBounds S b n
  have hTSR := hTS.2.2.2.1
  have hR110 := hTS.2.2.2.2.2.2.2.1
  have hSQ := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.1
  have hFR := ((kiShcr_phase_res h hw0 (Nat.le_add_right _ _) (kiShcr_hNTop hSQ) s pv x₂).1 hRch.2.1.1 hRch.2.2.1).2 hRch.2.1.2 hRch.2.2.2 hx₂
  have hin := inOK_of_le h (W.cIn₂.encode x₂) (hx₂.trans (Nat.le_succ _))
  have hboth := natRes_phaseOKG_and_touched_at (I := J) (B := B) hw0 MainSecurity.RAMMacros.none sEnc A E EC
    fb hb 3 (compReq E EC Rd.resume) (KiHp1 S b hw0 n rem) (KiHp2 S b hw0 n rem) hm F.shcrXR (35 * Rd.resume.cost + F.shcrXR) F.shcrTDR F.shcrTSR
    _ ((pqCanonHm_add_ts_le (n := n) S b hTSR).trans hB) l2 w32 rfl rS0 (keyIndRSer_t w []) Rd.resume
    (hRG.resume (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) Rd.resume))
    le_rfl (encR t) id ShcrRF
    (fun v hv => ⟨kiShcr_noDh_res S b hw0 x₂ v hv, (hFR.2 v hv).1.1⟩)
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSR h.widthOK) hLR (by decide)
    (by dsimp only [KiHp1, KiHp2, hp1, hp2, F, Rd]; omega) (hpB rem).2.2.2.2.1 (kiShcr_hRS5 w hR110 t)
    (fun _ hr => keyIndRSer_bits w [] t hr.1) sn htch0 hInv.2 (W.cIn₂.encode x₂) hin
    (pbPair_layEnc 32 1568 x₂).symm (pbPair_layOK 32 1568 x₂)
    (valFitsW_of_noNatList sEnc l2 rfl x₂ ((pbPair_layEnc 32 1568 x₂).symm ▸ hin.1))
    (lay_ndes_le l2 h.hw192 (by decide) (by decide) (hx₂.trans (Nat.le_succ _)))
    (Nat.add_le_add_left (kiShcr_exactX_res_tight_le h hRch.2.1.1 hRch.2.2.1 hx₂) _) le_rfl hFR.1
  exact encR_of (Inv := KiI2 S b hw0 n x₂ b.q_total rem) hw0 (kiShcr_hQE hw0 (canonKiShcrHR2_res_eq S b hw0))
    ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, hx₂, hInv.1, hN⟩) hboth.1, hboth.2⟩

private theorem kiShcr_hPre {S : Setup} {b : QueryBudget} {w n nQ B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n)
    (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (k : ℕ) (rem : Fin 2 → ℕ) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (t : (SignalPqxdh.keyIndSpec S).Domain) (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val)
    (hrem : 0 < rem kk) (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hInv : KiI1 S b (kiShcr_hw0 h.hw64) n (k + 1) rem sn s) (hRch : KiR1 S b (kiShcr_hw0 h.hw64) (k + 1) rem s)
    (htch0 : KiTchLt B sn) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).handlePreP
      (stepFuel w (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPre
        (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPreK (keyIndGame S) t)
      sn ((keyIndGame S).encQ t)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePre (.cons s (.cons (kiQArg S t) .nil)) id
      (PreRel (kiShcrRd S b (kiShcr_hw0 h.hw64)) t (keyIndGame S) (kiShcrW S).cCh
        (KiI1 S b (kiShcr_hw0 h.hw64) n k (kiUpd rem kk))
        (KiIP S b (kiShcr_hw0 h.hw64) n (kiUpd rem kk) t)) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).handlePreP
      (stepFuel w (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPre
        (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPreK (keyIndGame S) t)
      sn ((keyIndGame S).encQ t)
      (fun out c => (∀ a ∈ c.touched, a < B) ∧ KiPreOut S t out) := by
  let hw0 := kiShcr_hw0 h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let T := kiShcrT S b h.hw64 hw0 n
  let W := kiShcrW S
  let G := keyIndGame S
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let qL := keyIndQLay S
  let qW := layW_keyIndQ S h.hw64
  let rS1 := keyIndRSer w [true]
  let pS1 := pbSer w 1568 [true]
  let encR := fun t r => MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hpB := hp_bounds S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK)
  have hLP := (kiShcr_layoutOK_all S b h.hw64 n).2.1
  have hTS := kiShcr_tsBounds S b n
  have hTSk := hTS.2.2.2.2.1
  have hPreS := hTS.2.2.2.2.2.2.2.2.1
  have hSK := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.2
  let cP := Rd.handlePre
  let ρq : Env [KiSt, KiQ S] := .cons s (.cons (kiQArg S t) .nil)
  obtain ⟨hk1, _, hsR, hsLN⟩ := hRch
  have hPreAt := hRG.handlePreAt (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) cP)
  have hFP := ((kiShcr_phase_handle_both h hw0 hnQ (Nat.le_add_right _ _) (kiShcr_hNTop (hSK k hk1).2.1) s hq).2.1 hsR).2 hsLN
  obtain ⟨hin, hTD, hQvf⟩ := kiShcr_hQInOK h hnQ_io t hq
  obtain ⟨hxU, htBK⟩ := (kiShcr_exactX_and_tB_both h hnQ hsR kk hkind hq).1
  obtain ⟨hremOK', hUpd⟩ := rem_update_props b rem kk hrem hInv.1
  set rem' := kiUpd rem kk
  set tB := min (35 * cP.cost + F.shcrXP) (kiShcrBodyTB S b kk)
  have htB := kiShcr_hTBLe hw0 cP s t hxU htBK
  have hΔ := (hUpd S hw0 n tB (Nat.min_le_right _ _)).1
  have hHm' := (hpB rem').2.2.1
  have hstep := stepFuel_of S b (w := w) (cCost := cP.cost) (xF := F.shcrXP)
    t kk hkind hPreS le_rfl (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hInl : ∀ r s', Sum.inl (r, s') ∈ kiShcrGs hw0 cP ρq → ShcrRF r :=
    fun r s' hv => ⟨kiShcr_noDh_pre S b hw0 s (kiQArg S t) hv, (hFP.2 (.inl (r, s')) hv).1.1⟩
  have hInr : ∀ c pv s', Sum.inr (c, pv, s') ∈ kiShcrGs hw0 cP ρq → c.length ≤ 118077 :=
    fun c pv s' hv => (hFP.2 (.inr (c, pv, s')) hv).1.1
  have hRT' : ∀ r, ShcrRF r → 30 + rS1.time r ≤ stepTS := fun _ hr => kiShcr_rSer_time_le w (by decide) t hr.1 hr.2
  have hPT' : ∀ c : Bytes, c.length ≤ 118077 → 30 + pS1.time c ≤ stepTS :=
    fun _ hc => (kiShcr_pbSer_time_le w (by decide) hc).trans (by decide)
  let Ps := Sum.elim (ShcrRF (S := S)) (fun c : Bytes => c.length ≤ 118077)
  set pc := natPrePC hw0 fb (compReq E EC cP) F.shcrXP (compLen E EC cP) (stepTD n) stepTS qL qW rS1 pS1 3
  have hDS := natDesSerOK_preV_at (I := J) hw0 MainSecurity.RAMMacros.none sEnc fb hb 3 (compReq E EC cP)
    (KiHp1 S b hw0 n rem) (KiHp1 S b hw0 n rem') (KiHp1 S b hw0 n rem') hm F.shcrXP (compLen E EC cP) tB (stepTD n) stepTS qL qW (keyIndQLay_noList S) rS1 pS1
    _ (hPreAt.1 pc.offs pc.dst pc.pre.length) (encR t) id sentinelDecBytes Ps
    (fun v => v ∈ kiShcrGs hw0 cP ρq) hInl hInr
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSk h.widthOK) hLP hΔ hHm' hΔ hHm' hRT' hPT'
    (fun _ hr => keyIndRSer_bits w [true] t hr.1) (kiShcr_hPBb w [true]) sn s hInv.2 (G.encQ t) hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t) hQvf hTD
  have hPP : phaseProg pc (compileComp w E EC cP pc.offs pc.dst pc.pre.length) = T.handlePreP := phaseProg_natPrePC_t_irrel
  have hOKV : kiShcrPh hw0 T.handlePreP (stepFuel w T.tPre T.tPreK G t) sn (G.encQ t) cP ρq id _ :=
    hPP ▸ phaseOKG_of_genOKCF hPreAt.toGenOKCF pc le_rfl sn (G.encQ t) ρq htB hstep id _
      (Compile.CompileCodec2.desSerOKG_of_V (I := J) (O := pqAtomicOps) (A := A) (cm := cP) hDS) hFP.1
  have hTchV : KiTch hw0 T.handlePreP (stepFuel w T.tPre T.tPreK G t) sn (G.encQ t) (fun _ c => ∀ a ∈ c.touched, a < B) :=
    fun ho => let ⟨_, htb, okHT⟩ := hPreAt.2
      natPrePC_touched_where_at (I := J) (wireAnsPred A) hw0 MainSecurity.RAMMacros.none sEnc A fb hb 3
        (compReq E EC cP) (KiHp1 S b hw0 n rem) (KiHp1 S b hw0 n rem') (KiHp1 S b hw0 n rem') hm F.shcrXP (compLen E EC cP) tB (stepTD n) stepTS
        ((pqCanonHm_add_ts_le (n := n) S b hTSk).trans hB) qL qW (keyIndQLay_noList S) rS1 (keyIndRSer_t w [true]) pS1 (pbSer_t w 1568 [true])
        _ (hPreAt.1 pc.offs pc.dst pc.pre.length) cP sentinelDecBytes Ps hInl hInr (kiShcr_hPBb w [true])
        (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSk h.widthOK) hLP hΔ hHm' hΔ hHm' hRT' hPT' sn htch0 hInv.2 (G.encQ t) hin
        (keyIndQ_layEnc S t) (keyIndQ_layOK S t) hQvf hTD
        ((htb _).trans htB) hFP.1 (okHT _ pc.offs pc.dst pc.room pc.pre.length le_rfl (RamLib.Spec.blockAt_append _ _ _)) _ (hPP.symm ▸ ho)
  refine ⟨?_, ?_⟩
  · exact phaseOKG_rel_mono_gsupp (m₂ := id)
      (R₂ := PreRel Rd t G W.cCh (KiI1 S b hw0 n k rem') (KiIP S b hw0 n rem' t))
      (fun v hv _ hrel => by
        dsimp only [PreRel]
        rcases v with ⟨r, _⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, h1, h2, hN⟩ := hrel
          exact ⟨resp, h1, by rw [show resp = encR t r from h2, keyIndGame_decR_encode], hremOK', hN⟩
        · obtain ⟨ch, h1, h2, hN⟩ := hrel
          exact ⟨ch, h1, (sentinel_decode_and_out h2 (hInr c pv s' hv)).2, hremOK', hN⟩) hOKV
  · intro out c_end ho
    exact And.intro (hTchV (out := out) (c_end := c_end) ho) (show KiPreOut S t out by
      obtain ⟨_, v, hv, hrel⟩ := kiShcr_halts hw0 (kiShcr_hQE hw0 (canonKiShcrHR2_pre_eq S b hw0)) hOKV ho
      rcases v with ⟨r, _⟩ | ⟨c, pv, s'⟩
      · obtain ⟨resp, rfl, h2, -⟩ := hrel
        dsimp only [KiPreOut, PreOut, kiShcrW, shcrWire]
        rw [show resp = encR t r from h2, keyIndGame_decR_encode]
      · obtain ⟨_, rfl, hch, -⟩ := hrel
        exact (sentinel_decode_and_out hch (hInr c pv s' hv)).1)

private theorem kiShcr_hPost {S : Setup} {b : QueryBudget} {w n nQ B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n)
    (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (y : Bytes × Bytes) (k : ℕ) (rem : Fin 2 → ℕ) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (t : (SignalPqxdh.keyIndSpec S).Domain) (kk : Fin 2) (hkind : (keyIndGame S).kind t = kk.val)
    (hrem : 0 < rem kk) (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hInv : KiI2 S b (kiShcr_hw0 h.hw64) n y (k + 1) rem sn s) (hRch : KiR2 S b (kiShcr_hw0 h.hw64) y (k + 1) rem s)
    (htch0 : KiTchLt B sn) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).handlePostP
      (stepFuel w (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPost
        (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPostK (keyIndGame S) t)
      sn ((keyIndGame S).encQ t)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePost (.cons s (.cons (kiQArg S t) .nil))
      (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧ KiI2 S b (kiShcr_hw0 h.hw64) n y k (kiUpd rem kk) p.2 q.2) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).handlePostP
      (stepFuel w (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPost
        (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tPostK (keyIndGame S) t)
      sn ((keyIndGame S).encQ t) (KiTchR S t B) := by
  let hw0 := kiShcr_hw0 h.hw64
  let J := kiPrJ w hw0
  let A := KiAns hw0
  let E := pqEMF w
  let EC := KiEC hw0
  let F := KiF S b n
  let Rd := KiRd S b hw0
  let G := keyIndGame S
  let fb := kiShcrFB w n
  let hb := kiShcrHB w n
  let hm := KiHm S b n
  let qL := keyIndQLay S
  let qW := layW_keyIndQ S h.hw64
  let rS0 := keyIndRSer w []
  let encR := fun t r => MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec t r)
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hRG := kiShcr_hRG h
  have hpB := hp_bounds S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK)
  have hLO := (kiShcr_layoutOK_all S b h.hw64 n).2.2.2.2.1
  have hTS := kiShcr_tsBounds S b n
  have hTSk := hTS.2.2.2.2.1
  have hPostS := hTS.2.2.2.2.2.2.2.2.2
  have hSK := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.2
  let cO := Rd.handlePost
  obtain ⟨hy, hremOK, hNInv⟩ := hInv
  obtain ⟨hk1, _, hsR, hsLN⟩ := hRch
  have hFO := ((kiShcr_phase_handle_both h hw0 hnQ (Nat.le_add_right _ _) (kiShcr_hNTop (hSK k hk1).2.2.1) s hq).1.1 hsR).2 hsLN
  obtain ⟨hin, hTD, hQvf⟩ := kiShcr_hQInOK h hnQ_io t hq
  obtain ⟨hxU, htBK⟩ := (kiShcr_exactX_and_tB_both h hnQ hsR kk hkind hq).2
  obtain ⟨hremOK', hUpd⟩ := rem_update_props b rem kk hrem hremOK
  set rem' := kiUpd rem kk
  set tB := min (35 * cO.cost + F.shcrXO) (kiShcrBodyTB S b kk)
  have hstep := stepFuel_of S b (w := w) (cCost := cO.cost) (xF := F.shcrXO)
    t kk hkind hPostS (by decide) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hboth := natPost_phaseOKG_and_touched_at (I := J) (B := B) hw0 MainSecurity.RAMMacros.none sEnc A E EC
    fb hb 3 (compReq E EC cO) (KiHp2 S b hw0 n rem) (KiHp2 S b hw0 n rem') hm F.shcrXO tB (stepTD n) stepTS _
    ((pqCanonHm_add_ts_le (n := n) S b hTSk).trans hB)
    qL qW (keyIndQLay_noList S) rS0 (keyIndRSer_t w []) cO
    (hRG.handlePostAt (compXB_exactX (I := J) A E EC (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) keyIndAnsCap) cO))
    le_rfl (encR t) id ShcrRF
    (fun v hv => ⟨kiShcr_noDh_post S b hw0 s (kiQArg S t) hv, (hFO.2 v hv).1.1⟩)
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 hTSk h.widthOK) hLO
    (hUpd S hw0 n tB (Nat.min_le_right _ _)).2 (hpB rem').2.2.2.2.1 (kiShcr_hRS5 w le_rfl t)
    (fun _ hr => keyIndRSer_bits w [] t hr.1) sn htch0 hNInv
    (G.encQ t) hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t) hQvf hTD (kiShcr_hTBLe hw0 cO s t hxU htBK) hstep hFO.1
  dsimp only at hboth
  rw [compilePhase_natHandlePC_t_irrel (tD₂ := F.shcrTDO) (tS₂ := F.shcrTSO)] at hboth
  exact encR_of (Inv := KiI2 S b hw0 n y k rem') hw0 (kiShcr_hQE hw0 (canonKiShcrHR2_post_eq S b hw0))
    ⟨phaseOKG_rel_mono (fun _ _ ⟨hd, hN⟩ => ⟨hd, hy, hremOK', hN⟩) hboth.1, hboth.2⟩

private theorem kiShcr_mT (B0 : ℕ) (sn : RAMSnapshot numRegs) :
    KiTchLt (max B0 (sn.touched.sup id + 1)) sn :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

private theorem kiShcr_hFD {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (c : Bool) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (hI : KiID S b (kiShcr_hw0 h.hw64) n c sn s) (hR : KiRD S b (kiShcr_hw0 h.hw64) c s) (hT : KiTchLt B sn)
    (y : Bytes × Bytes) (hy : kiIn2 S n y) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode y)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons y .nil))) id
      (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode y) (KiTchB B) :=
  kiShcr_hFin h hB (Nat.le_add_right _ _)
    (kiShcr_hNTop (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.1)
    (hp_bounds S b (n := n) (kiShcr_hw0 h.hw64)
      (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK) (keyIndKindCounts b)).1
    c sn s hI hR.1 hR.2 hT y hy

private theorem kiShcr_hFP {S : Setup} {b : QueryBudget} {w n B : ℕ}
    (h : KiShcrWidthHyps S b w n) (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B)
    (y : Bytes × Bytes) (k : ℕ) (r : Fin 2 → ℕ) (sn : RAMSnapshot numRegs) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (hI : KiI2 S b (kiShcr_hw0 h.hw64) n y k r sn s) (hR : KiR2 S b (kiShcr_hw0 h.hw64) y k r s) (hT : KiTchLt B sn)
    (c : Bool) :
    kiShcrPh (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode y)
      (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons y .nil))) id
      (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o) ∧
    KiTch (kiShcr_hw0 h.hw64) (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).finishP
      (kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n).tFin sn
      ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode y) (KiTchB B) :=
  kiShcr_hFin h hB (Nat.le_add_right _ _)
    (kiShcr_hNTop ((kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.1 k hR.1).2.1)
    (hp_bounds S b (n := n) (kiShcr_hw0 h.hw64)
      (q_total_le_two_pow_192_of_ramWidthOK h.win h.widthOK) r).2.2.2.1
    c sn s hI.2.2 hR.2.2.1 hR.2.2.2 hT y hI.1

private theorem kiShcr_reachInit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n)
    (x : Bytes × Bytes) (hx : ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n)
    (v : (Ty.prod .unit (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ).denote)
    (hv : v ∈ kiShcrGs (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).init (.cons x .nil)) :
    KiR1 S b (kiShcr_hw0 h.hw64) b.q_total (keyIndKindCounts b) v.2 :=
  let hr := (kiShcr_fitsW_and_reach_init h (kiShcr_hw0 h.hw64) hx).2 _ hv
  ⟨le_rfl, ⟨le_rfl, le_rfl⟩, hr.1, by simpa only [Nat.sub_self, Nat.zero_add, Nat.mul_one] using hr.2.2⟩

private theorem kiShcr_reachCD {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n)
    (k : ℕ) (rem : Fin 2 → ℕ) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote) (c : Bool)
    (hR : KiR1 S b (kiShcr_hw0 h.hw64) k rem s) :
    ∀ v ∈ kiShcrGs (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).chDone (.cons s (.cons c .nil)),
      KiRD S b (kiShcr_hw0 h.hw64) c s :=
  fun _ _ => ⟨hR.2.2.1, lnLe_mono ((kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.1 k hR.1).2.2 KiSt hR.2.2.2⟩

private theorem kiShcr_reachPre {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20)
    (k : ℕ) (r : Fin 2 → ℕ) (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (t : (SignalPqxdh.keyIndSpec S).Domain) (kk : Fin 2) (_ : (keyIndGame S).kind t = kk.val)
    (hr : 0 < r kk) (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hR : KiR1 S b (kiShcr_hw0 h.hw64) (k + 1) r s) :
    ∀ v ∈ kiShcrGs (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePre
      (.cons s (.cons (kiQArg S t) .nil)),
    match v with
    | .inl (_, s') => KiR1 S b (kiShcr_hw0 h.hw64) k (kiUpd r kk) s'
    | .inr (_, pv, s') => KiRP S b (kiShcr_hw0 h.hw64) (kiUpd r kk) t pv s' := by
  intro v hv
  obtain ⟨hk1, hremOK, hsR, hsLN⟩ := hR
  obtain ⟨hkL, h1, _, h3, h4, _⟩ := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.2 k hk1
  have hpr := (((kiShcr_phase_handle_both h (kiShcr_hw0 h.hw64) hnQ (Nat.le_add_right _ _)
    (kiShcr_hNTop h1) s hq).2.1 hsR).2 hsLN).2 v hv
  have hrem' := (rem_update_props b r kk hr hremOK).1
  rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
  · exact ⟨hkL, hrem', hpr.1.2, lnLe_mono h3 KiSt hpr.2.2⟩
  · exact ⟨hrem', ⟨hpr.1.2.2, lnLe_mono h4 KiSt hpr.2.2.2⟩, hpr.1.2.1, lnLe_mono h4 _ hpr.2.2.1⟩

private theorem kiShcr_reachRes {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n)
    (r : Fin 2 → ℕ) (t : (SignalPqxdh.keyIndSpec S).Domain)
    (pv : (kiShcrRd S b (kiShcr_hw0 h.hw64)).π.denote)
    (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (hR : KiRP S b (kiShcr_hw0 h.hw64) r t pv s) (y : Bytes × Bytes) (hy : kiIn2 S n y)
    (v : ((pqKeyIndCodec S).R.prod (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ).denote)
    (hv : v ∈ kiShcrGs (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).resume
      (.cons s (.cons pv (.cons y .nil)))) :
    KiR2 S b (kiShcr_hw0 h.hw64) y b.q_total r v.2 :=
  let ⟨hremOK, ⟨hsR, hsLN⟩, hpR, hpLN⟩ := hR
  let hrr := (((kiShcr_phase_res h (kiShcr_hw0 h.hw64) (Nat.le_add_right _ _)
    (kiShcr_hNTop (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.1) s pv y).1 hsR hpR).2 hsLN hpLN hy).2 v hv
  ⟨le_rfl, hremOK, hrr.1.2, lnLe_mono (kiShcr_nSteps (kiShcrNBase S b) b.q_total).1 KiSt hrr.2⟩

private theorem kiShcr_reachPost {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20)
    (y : Bytes × Bytes) (k : ℕ) (r : Fin 2 → ℕ)
    (s : (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ.denote)
    (t : (SignalPqxdh.keyIndSpec S).Domain) (kk : Fin 2) (_ : (keyIndGame S).kind t = kk.val)
    (hr : 0 < r kk) (hq : ((keyIndGame S).encQ t).length ≤ nQ)
    (hR : KiR2 S b (kiShcr_hw0 h.hw64) y (k + 1) r s)
    (v : ((pqKeyIndCodec S).R.prod (kiShcrRd S b (kiShcr_hw0 h.hw64)).σ).denote)
    (hv : v ∈ kiShcrGs (kiShcr_hw0 h.hw64) (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePost
      (.cons s (.cons (kiQArg S t) .nil))) :
    KiR2 S b (kiShcr_hw0 h.hw64) y k (kiUpd r kk) v.2 :=
  let ⟨hk1, hremOK, hsR, hsLN⟩ := hR
  let ⟨hkL, _, h2, _, _, h5⟩ := (kiShcr_nSteps (kiShcrNBase S b) b.q_total).2.2.2 k hk1
  let hpo := (((kiShcr_phase_handle_both h (kiShcr_hw0 h.hw64) hnQ (Nat.le_add_right _ _)
    (kiShcr_hNTop h2) s hq).1.1 hsR).2 hsLN).2 v hv
  ⟨hkL, (rem_update_props b r kk hr hremOK).1, hpo.1.2, lnLe_mono h5 KiSt hpo.2.2⟩

section KiShcrPackTop

attribute [local irreducible] canonKiShcrHR2 shcrKeyInd1KeyKindAtomicProgH
  reSampR2 canonAuthPrimR2 mapQueryRed2 pqPrimToAuthR2 clampIn2 shcrKindStTy
  canonKeyIndHeadlineFuels
  Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.canonKiShcrHNatRC2Of
  wireEval KiI1 KiR1 KiID KiRD KiIP KiRP KiI2 KiR2

private theorem kiShcr_pInit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    ∀ x, ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n →
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.initP T.tInit (MainSecurity.RAMSnapshot.empty numRegs)
        ((kiShcrW S).cIn₁.encode x) (kiShcrRd S b (kiShcr_hw0 h.hw64)).init (.cons x .nil) id
        (fun p q => (kiShcrW S).cAIn.decodeOut p.1 = q.1 ∧
          KiI1 S b (kiShcr_hw0 h.hw64) n b.q_total (keyIndKindCounts b) p.2 q.2) :=
  fun x hx => (kiShcr_hInit h x hx).1

private theorem kiShcr_pCD {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    ∀ k rem snap s, KiI1 S b (kiShcr_hw0 h.hw64) n k rem snap s → KiR1 S b (kiShcr_hw0 h.hw64) k rem s → ∀ c : Bool,
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.chDoneP T.tCD snap ((kiShcrW S).cAOut.encode c)
        (kiShcrRd S b (kiShcr_hw0 h.hw64)).chDone (.cons s (.cons c .nil)) id
        (fun p (c' : Bytes) => (kiShcrW S).cCh.decodeOut p.1 = c' ∧ KiID S b (kiShcr_hw0 h.hw64) n c p.2 s) :=
  fun k r sn s hI hR c =>
    (kiShcr_hCD h (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      k r sn s hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn) c).1

private theorem kiShcr_pDone {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    ∀ c snap s, KiID S b (kiShcr_hw0 h.hw64) n c snap s → KiRD S b (kiShcr_hw0 h.hw64) c s →
      ∀ x₂, kiIn2 S n x₂ →
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.finishP T.tFin snap ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂)
        (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o) :=
  fun c sn s hI hR y hy =>
    (kiShcr_hFD h (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      c sn s hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn) y hy).1

private theorem kiShcr_pPre {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    ∀ k rem snap s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
      ((keyIndGame S).encQ t).length ≤ nQ →
      KiI1 S b (kiShcr_hw0 h.hw64) n (k + 1) rem snap s → KiR1 S b (kiShcr_hw0 h.hw64) (k + 1) rem s →
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t)
        snap ((keyIndGame S).encQ t) (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePre
        (.cons s (.cons (kiQArg S t) .nil)) id
        (PreRel (kiShcrRd S b (kiShcr_hw0 h.hw64)) t (keyIndGame S) (kiShcrW S).cCh
          (KiI1 S b (kiShcr_hw0 h.hw64) n k (kiUpd rem kk))
          (KiIP S b (kiShcr_hw0 h.hw64) n (kiUpd rem kk) t)) :=
  fun k r sn s t kk hk hr hq hI hR =>
    (kiShcr_hPre h hnQ hnQ_io (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      k r sn s t kk hk hr hq hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn)).1

private theorem kiShcr_pRes {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    ∀ rem t snap pv s, KiIP S b (kiShcr_hw0 h.hw64) n rem t snap pv s →
      KiRP S b (kiShcr_hw0 h.hw64) rem t pv s → ∀ x₂, kiIn2 S n x₂ →
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.resumeP T.tRes snap ((kiShcrW S).cIn₂.encode x₂)
        (kiShcrRd S b (kiShcr_hw0 h.hw64)).resume (.cons s (.cons pv (.cons x₂ .nil)))
        (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
        (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧
          KiI2 S b (kiShcr_hw0 h.hw64) n x₂ b.q_total rem p.2 q.2) :=
  fun r t sn pv s hI hR y hy =>
    (kiShcr_hRes h (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      r t sn pv s hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn) y hy).1

private theorem kiShcr_pPostFin {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    ∀ x₂ k rem snap s, KiI2 S b (kiShcr_hw0 h.hw64) n x₂ k rem snap s →
      KiR2 S b (kiShcr_hw0 h.hw64) x₂ k rem s → ∀ c : Bool,
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.finishP T.tFin snap ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂)
        (kiShcrRd S b (kiShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o) :=
  fun y k r sn s hI hR c =>
    (kiShcr_hFP h (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      y k r sn s hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn) c).1

private theorem kiShcr_pPost {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    ∀ x₂ k rem snap s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
      ((keyIndGame S).encQ t).length ≤ nQ →
      KiI2 S b (kiShcr_hw0 h.hw64) n x₂ (k + 1) rem snap s →
      KiR2 S b (kiShcr_hw0 h.hw64) x₂ (k + 1) rem s →
      let T := kiShcrT S b h.hw64 (kiShcr_hw0 h.hw64) n
      kiShcrPh (kiShcr_hw0 h.hw64) T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t)
        snap ((keyIndGame S).encQ t) (kiShcrRd S b (kiShcr_hw0 h.hw64)).handlePost
        (.cons s (.cons (kiQArg S t) .nil)) (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
        (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧
          KiI2 S b (kiShcr_hw0 h.hw64) n x₂ k (kiUpd rem kk) p.2 q.2) :=
  fun y k r sn s t kk hk hr hq hI hR =>
    (kiShcr_hPost h hnQ hnQ_io (Nat.le_max_left (canonSpace S b b.q_ro (keyIndNIO n)) (sn.touched.sup id + 1))
      y k r sn s t kk hk hr hq hI hR (kiShcr_mT (canonSpace S b b.q_ro (keyIndNIO n)) sn)).1

noncomputable def kiShcr_strongPhasesQ_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    KiShcrStrongPhasesQ S b h.hw64 n nQ :=
  { Inv₁ := KiI1 S b (kiShcr_hw0 h.hw64) n
    Reach₁ := KiR1 S b (kiShcr_hw0 h.hw64)
    InvD := KiID S b (kiShcr_hw0 h.hw64) n
    ReachD := KiRD S b (kiShcr_hw0 h.hw64)
    InvP := KiIP S b (kiShcr_hw0 h.hw64) n
    ReachP := KiRP S b (kiShcr_hw0 h.hw64)
    Inv₂ := KiI2 S b (kiShcr_hw0 h.hw64) n
    Reach₂ := KiR2 S b (kiShcr_hw0 h.hw64)
    init := kiShcr_pInit h
    reachInit := kiShcr_reachInit h
    cd := kiShcr_pCD h
    reachCD := kiShcr_reachCD h
    done := kiShcr_pDone h
    pre := kiShcr_pPre h hnQ hnQ_io
    reachPre := fun k r s t kk hk hr hq hR v hv => by
      have hp := kiShcr_reachPre h hnQ k r s t kk hk hr hq hR v hv
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hp
    res := kiShcr_pRes h
    reachRes := kiShcr_reachRes h
    postFin := kiShcr_pPostFin h
    post := kiShcr_pPost h hnQ hnQ_io
    reachPost := kiShcr_reachPost h hnQ }

theorem kiShcr_touched_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hnQ_io : nQ ≤ keyIndNIO n) :
    KiTchAll h (kiShcr_strongPhasesQ_at h hnQ hnQ_io) :=
  ⟨fun x hx => (kiShcr_hInit h x hx).2,
   fun k r sn s hI hR hT c => (kiShcr_hCD h le_rfl k r sn s hI hR hT c).2,
   fun c sn s hI hR hT y hy => (kiShcr_hFD h le_rfl c sn s hI hR hT y hy).2,
   fun k r sn s t kk hk hr hq hI hR hT => (kiShcr_hPre h hnQ hnQ_io le_rfl k r sn s t kk hk hr hq hI hR hT).2,
   fun r t sn pv s hI hR hT y hy => (kiShcr_hRes h le_rfl r t sn pv s hI hR hT y hy).2,
   fun y k r sn s hI hR hT c => (kiShcr_hFP h le_rfl y k r sn s hI hR hT c).2,
   fun y k r sn s t kk hk hr hq hI hR hT => (kiShcr_hPost h hnQ hnQ_io le_rfl y k r sn s t kk hk hr hq hI hR hT).2⟩

end KiShcrPackTop

end KiShcrPack

@[expose] def KiHonPull {w : ℕ} (hw0 : 0 < w) := kiHonPull hw0

theorem kiShcr_queries_at (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (Q_dom : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop) :
    let Rd := kiShcrRd S b hw0
    let q := fun {Γ u} (c : Comp pqAtomicOps (kiPrJ w hw0) Γ u) => c.queries (fun _ => 1) (fun _ => 0)
    let Gq := fun {α : Type} => GuardedQueriesWithin (kiPrJ w hw0) A Q_dom (fun _ => 1) (pqCanonQKind S b b.q_ro 1) (α := α)
    q Rd.init ≤ pqCanonQFix S b b.q_ro ∧ q Rd.chDone ≤ pqCanonQFix S b b.q_ro ∧
    q Rd.finish ≤ pqCanonQFix S b b.q_ro ∧ q Rd.resume ≤ pqCanonQFix S b b.q_ro ∧
    q Rd.handlePre ≤ pqCanonQKind S b b.q_ro 0 ∧ q Rd.handlePost ≤ pqCanonQKind S b b.q_ro 0 ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), (keyIndGame S).kind t = 1 →
      Gq (wireEval Rd.handlePre (.cons s (.cons (kiQArg S t) .nil))) ∧
      Gq (wireEval Rd.handlePost (.cons s (.cons (kiQArg S t) .nil)))) :=
  kiShcr_queries_core S b hw0 A Q_dom

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal
