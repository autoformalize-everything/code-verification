/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhFits -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
import Computational.Proofs.WordRAM.Form1.PqTagCapSig
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf
import Computational.Proofs.WordRAM.Session.SpkSessCodec

/-!
# Closed V2 `KeyInd` `sig` & `gdh` Simulation, Chain-Honest, & Witness (`KiV2SigGdhClose`)
-/

set_option autoImplicit false

open scoped ReductionDsl SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp
  mapKeyIndPrimTag tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdhKindRoArm liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  gdh1KeyKindHandleCH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH
  gdhKindInitiateSessLegH shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH
  sigKeyInd1KeyKindAtomicProgH sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH
  sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH (compRename_queries'
  dispatchKeyIndQ_queries_le')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  runAt2 runAt3 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgSessCtrTy fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget liftGdhAtomic
  roParsedPostPosShadowAtomicC roParsedPrePos160C roParsedPrePos192C roParsedShadowAtomicC
  roRawFallbackShadowAtomicC runAt1)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_bytes_len
  encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG
  compileRedB wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t pbPairSer_t
  pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 mapQueryComp
  pqAuthPrimWireSecW pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndSimHoleHypsT
  KiTGdhPhaseFacts KiTSigPhaseFacts canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64 canonKeyIndHeadlineRedsT_shcr_eq keyIndTGdhHonestLeaves
  keyIndTGdhPhaseLeaves keyIndTSigHonestLeaves keyIndTSigPhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC
  canonKiTruncC_queries canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (KeyIndRespShort
  canonKiTGdh_hp_le_hm canonKiTGdh_redGenOK1HT canonKiTSig_hp_le_hm canonKiTSig_redGenOK1HT
  keyIndResp_encode_len_le_18000 kiAns kiTComp_compXB kiTGdh_layoutOK kiTSig_layoutOK
  kiTruncX kiTruncX_compRename shortAnsAt_pqChal_to_keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDX (canonKiTGdh_finish_dx_short
  canonKiTGdh_finish_qfit canonKiTGdh_handle_all canonKiTSig_finish_dx_short
  canonKiTSig_handle_all kiEx kiGs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase (gdhStShp_baseFits kiF0
  sigStShp_baseFits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore (GdhStepStateShort
  SigStateShort canonKiTGdh_init_exactX_le canonKiTGdh_init_short_any
  canonKiTSig_init_exactX_le canonKiTSig_init_short_any dispatchKeyIndQ_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase (erase_roPost erase_roRaw
  erase_sigAccNoOpk erase_sigAccOpk erase_sigIni)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh (erase_gdhAccNoOpk
  erase_gdhAccOpk erase_gdhIni)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhFits (QFitA
  gdhH_clampInit_fits_and_sat gdhH_fin_fits gdhH_step_fits_and_pull kiCloseBk kiGdhNk
  kiSigNk sigH_clampInit_fits_and_sat sigH_fin_fits sigH_step_fits_and_pull uShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_where_halts_queries
  touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1HonestFacts
  Arm1PhaseFacts Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B
  isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampIn2 clampPhase1
  reSampC_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonKeyIndNatFuels
  keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest
  armSplitNumsOf1 canonKeyIndHeadlineReds canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (arm1ChainHonest_of_leaves
  canonSpace gdhIn_fit sigDdhAnsHonest_shortAnsAt sigIn_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (eraseLoopsC kiS0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (evalRAMPhase_honest_of_phaseOKG_iso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped pqCanonQFix
  pqCanonQKind pqCanonQKind_one_le_zero two_pow_18_le_keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT
  natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF
  pqCanonDelta pqCanonHB pqCanonHm pqCanonHm_add_ts_le pqCanonHm_keyInd_natWidthAt
  pqCanonTSMax pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32
  q_total_le_two_pow_192_of_ramWidthOK supportAnsAt_wireIso_sub_ans_of_phaseOKG wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  SigDdhAnsHonest SigInHonest UnboundedSide isGameKind isQueryBoundP_mono_pred
  keyIndBoundedAdv_advGameBounded keyIndNIO pqChalAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (keyIndQ_ndesSlopeTD_le layW_bool
  layW_keyIndQ layW_pb layW_pbPair natFinishPC natHandlePC natInitPC pbPairSer_tS_100_40M_le
  unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd NoNatListLay
  boolLay bool_layEnc bool_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList
  keyIndQ_layEnc keyIndQ_layOK keyIndQ_valFitsW_of_fits keyIndRSer keyIndRSer_bits
  nativeWire_bytesPair_decodeOut nativeWire_bytes_decodeOut nativeWire_unit_decodeOut
  pbPairLay pbPairSer pbPairSer_bits pbPair_layEnc pbPair_layOK pbPqLay pbPq_layEnc
  pbPq_layOK pbSer pbSer_bits pbSer_time_le unitSer unitSer_bits valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.RamLib.Spec (blockAt_append)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (allGameQueries_of_fit)
open MainSecurity (BitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot TransducerWireSpec
  WireCodec ramRunPhase stepFuel supportAnsAt wordsFor)
open MainSecurity.RAMBound (AllGameQueriesFit RAMWidthOK nativeWire ramWireMax
  unifAssocBridge)
open ReductionDsl (Comp CostedReduction Env Expr Iface Ops PB Sig Ty pqAtomicOps pqAtomicSig
  pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  PrimBaseSpec Primitives QueryBudget Setup keyIndSpec primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open SignalPqxdh.Security.ReductionDsl.KeyInd (PT keyIndRespTy)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhClose

attribute [local irreducible] Compile.Interface.gsupp

open OracleComp OracleSpec

local notation "Jki" => kiSdJ
local notation "kWS" => kiSdWS
local notation "kFB" => kiGdhFB
local notation "kHB" => kiGdhHB
local notation "kNio" => keyIndNIO
local notation "kC" => pqKeyIndCodec
local notation "kG" => keyIndGame
local notation "kBk" => kiCloseBk
local notation "LegP" => _root_.SignalPqxdh.LegacyCosted.pqPrimIface
local notation "LegS" => _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface

local instance instKiDomC {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((g : (Jki w hw0).Tag) × ((Jki w hw0).dom g).denote) := (kWS w hw0).domCodec

local instance instKiPairC {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((q : (g : (Jki w hw0).Tag) × ((Jki w hw0).dom g).denote) ×
      (wireSpec (Jki w hw0)).Range q) := (kWS w hw0).pairCodec

public theorem sigDdhAnsHonest_to_keyIndNativeSigDdhAns
    {w : ℕ} (hw0 : 0 < w) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    ∀ g x (a' : (primSpec + sigAndDdhSpec).Range ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩)),
      SigDdhAnsHonest ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      keyIndNativeSigDdhAns keyIndAnsCap g x ((kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩ a') :=
  fun g x a' hH =>
    shortAnsAt_pqChal_to_keyIndNativeSigDdhAns hw0 g x a' (sigDdhAnsHonest_shortAnsAt _ _ hH)

private abbrev kiEC (w : ℕ) (hw : 0 < w) := pqECNatAuthSigDdhG w hw (2 ^ 15)
private abbrev CR0 (S : Setup) (i o : Ty pqAtomicSig) :=
  CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (kC S) i .unit .bool o
private abbrev mkRd {S : Setup} {w : ℕ} (hw0 : 0 < w) {i o : Ty pqAtomicSig} (R0 : CR0 S i o) :=
  reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R0)))
private abbrev kiHm (S : Setup) (b : QueryBudget) (n : ℕ) := pqCanonHm S b b.q_ro (kNio n) n
private abbrev kiSp (S : Setup) (b : QueryBudget) (n : ℕ) := canonSpace S b b.q_ro (kNio n)
private abbrev kiK (b : QueryBudget) := keyIndKindCounts b
private abbrev cRB {S : Setup} {w : ℕ} {hw0 : 0 < w} {i o : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps (Jki w hw0) (keyIndSpec S) (kC S) i .unit .bool o) (rc : RedCode) :=
  compileRedB 35 w (pqEMF w) (kiEC w hw0) Rd rc
private abbrev kiCLen (w : ℕ) (hw : 0 < w) {Γ t} := compLen (pqEMF w) (kiEC w hw) (Γ := Γ) (t := t)
private abbrev kiCReq (w : ℕ) (hw : 0 < w) {Γ t} := compReq (pqEMF w) (kiEC w hw) (Γ := Γ) (t := t)
private abbrev kiQ1 {w : ℕ} {hw : 0 < w} {Γ t} (c : Comp pqAtomicOps (Jki w hw) Γ t) :=
  c.queries (I := Jki w hw) (fun _ => 1) (fun _ => 0)
private abbrev kiFits (w : ℕ) (hw : 0 < w) {Γ t} :=
  compFitsW (O := pqAtomicOps) (I := Jki w hw) w sEnc kiAns (Γ := Γ) (t := t)
private abbrev kiTD (n : ℕ) := 70 * (kNio n + 1) + 30000
private abbrev kiTStepD (n : ℕ) := 70 * (n + 1) + 30000
private abbrev kiStepCap (b : QueryBudget) (n : ℕ) := 4000000000 * (b.q_total + 1) + 150 * (n + 1)
private abbrev kiKS (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) :=
  pqCanonKindList 8120 (kiK b 0) n 280 100 240050000 sp
private abbrev kiΔ (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) :=
  pqCanonDelta 8120 (kiK b 0) n 280 100 240050000 sp
private theorem hsPos {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedSide S b w n) :
    0 < w := Nat.lt_of_lt_of_le (by decide) hs.1.1

/-! ## §1. `PhaseOKG` Guarded Query Bridge, `kiLower`, & Reflective `q1LinC` Bounds -/

public theorem phaseOKG_guarded_where_halts_queries {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (Q_cap : ℕ) (p : RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ t} (cm : Comp O I Γ t) (ρ : Env Γ)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hGQ : GuardedQueriesWithin I Ans Q_dom (fun _ => 1) Q_cap (wireEval cm ρ))
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ Q_cap := fun o ho => by
  obtain ⟨-, out, c, rfl, ht, hq, -⟩ :=
    AuthMkIntRes.phaseOKG_where_halts_and_sub_guarded w M enc Ans Q_dom p fuel Q_cap snap bs
      cm ρ m Rel h P hPA
      (AuthMkIntRes.guardedQueriesWithin_anti_ans (fun _ _ _ h1 => h1.2) Q_dom (fun _ => 1) _ hGQ)
      o ho
  exact ⟨out, c, rfl, ht, hq⟩

private def kiLower {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) : Comp pqAtomicOps (Jki w hw0) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonKiTruncC tightWidths (pqSigDdhToAuthC c))

private theorem queries_kiLower_eq {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    kiQ1 (kiLower hw0 c) = c.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw0) (fun _ => 1) (fun _ => 0) _).trans
    ((canonKiTruncC_queries tightWidths (fun _ => rfl) (fun _ => rfl) _).trans (by
      induction c with | query g _ => rcases g with _ | _ | ⟨⟩ <;> rfl | _ => simp [pqSigDdhToAuthC, ReductionDsl.Comp.queries, *]))

private theorem mapComp_q1_le {Γ : List PT} {t : PT} (c : Comp pqxdhOps LegS Γ t) :
    (mapComp tlSigDdhKeyInd c).queries (I := pqSigAndDdhIface) (fun _ => 1) (fun _ => 0) ≤
      c.queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret _ => rfl | sample s _ => cases s <;> rfl
  | query g _ =>
    rcases g with pt | _ | ⟨⟩ <;>
      first | (cases pt <;> simp [mapComp, tlSigDdhKeyInd, mapKeyIndPrimTag, ReductionDsl.Comp.queries]) | rfl
  | bind _ _ i1 i2 => exact Nat.add_le_add i1 i2
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 => exact max_le_max i1 i2
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih => exact Nat.mul_le_mul_left n ih

private theorem queries_le_cost_sigDdh {Γ t} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    c.queries (fun _ => 1) (fun _ => 0) ≤ c.cost := by
  induction c with
  | ret _ | sample _ _ => exact Nat.zero_le _
  | query g _ =>
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    rcases g with pt | s | d
    · cases pt <;> dsimp only [ReductionDsl.Comp.queries, pqSigAndDdhIface, ReductionDsl.PTag.qCost] <;> omega
    · dsimp only [ReductionDsl.Comp.queries, pqSigAndDdhIface]; omega
    · cases d; dsimp only [ReductionDsl.Comp.queries, pqSigAndDdhIface]; omega
  | bind _ _ i1 i2 => exact (Nat.add_le_add i1 i2).trans (Nat.le_succ _)
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    exact (max_le_max i1 i2).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih | foldM n _ _ _ ih =>
    exact (Nat.mul_le_mul_left n (ih.trans (Nat.le_succ _))).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  | consumeFirstM n _ _ _ ih =>
    exact (Nat.mul_le_mul_left n (ih.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)))).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _))

section FastQBounds
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface (ι := ι) S₀ T}

private inductive QTag where | z | a | b

private def qCapsOK (mA mB : ℕ) : List ℕ → List QTag → Prop
  | [], [] => True
  | _ :: ks, .z :: ts => qCapsOK mA mB ks ts
  | k :: ks, .a :: ts => k ≤ mA ∧ qCapsOK mA mB ks ts
  | k :: ks, .b :: ts => k ≤ mB ∧ qCapsOK mA mB ks ts
  | _, _ => False

private def compOnlyCaps : ∀ {Γ t}, Comp O I Γ t → List ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => []
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compOnlyCaps c ++ compOnlyCaps k
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b | _, _, .mapM K _ b
  | _, _, .consumeFirstM K _ b _ | _, _, .foldM K _ _ b => K :: compOnlyCaps b

private abbrev QR := ℕ × ℕ × ℕ × List QTag

private def qStepLoop (tg : QTag) : QR → Option QR
  | (0, 0, 0, ts) => some (0, 0, 0, ts)
  | (c0, 0, 0, ts) => match tg with | .a => some (0, c0, 0, ts) | .b => some (0, 0, c0, ts) | .z => none
  | _ => none

private def qEvalC : ∀ {Γ t}, Comp O I Γ t → List QTag → Option QR
  | _, _, .ret _, ts | _, _, .sample _ _, ts => some (0, 0, 0, ts)
  | _, _, .query _ _, ts => some (1, 0, 0, ts)
  | _, _, .bind c k, ts =>
      (qEvalC c ts).bind fun a => (qEvalC k a.2.2.2).map fun b =>
        (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, b.2.2.2)
  | _, _, .ite _ c d, ts | _, _, .caseOpt _ c d, ts | _, _, .caseSum _ c d, ts =>
      (qEvalC c ts).bind fun a => (qEvalC d a.2.2.2).map fun b =>
        (max a.1 b.1, max a.2.1 b.2.1, max a.2.2.1 b.2.2.1, b.2.2.2)
  | _, _, .iter _ _ b, ts | _, _, .findM _ _ b, ts | _, _, .anyM _ _ b, ts | _, _, .mapM _ _ b, ts
  | _, _, .consumeFirstM _ _ b _, ts | _, _, .foldM _ _ _ b, ts =>
      match ts with | [] => none | tg :: ts0 => (qEvalC b ts0).bind (qStepLoop tg)

private theorem qEvalC_eraseLoopsC {Γ t} (c : Comp O I Γ t) :
    ∀ ts, qEvalC (eraseLoopsC c) ts = qEvalC c ts := by
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    intro _; simp only [eraseLoopsC, qEvalC, i1, i2]
  | _ => rename_i ih; intro ts; cases ts <;> simp only [eraseLoopsC, qEvalC, ih]

private theorem qLin_mono {mA mB a0 a1 a2 b0 b1 b2 : ℕ} (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    a0 + a1 * mA + a2 * mB ≤ b0 + b1 * mA + b2 * mB := by
  have := Nat.mul_le_mul_right mA h1; have := Nat.mul_le_mul_right mB h2; omega

private theorem qStepLoop_sound {mA mB K r0 r1 r2 qb : ℕ} {tg : QTag} {ts' : List QTag} {r : QR} {ksRest : List ℕ}
    (hK : match tg with | .z => True | .a => K ≤ mA | .b => K ≤ mB)
    (hb : qb ≤ r0 + r1 * mA + r2 * mB) (hok1 : qCapsOK mA mB ksRest ts')
    (hs : qStepLoop tg (r0, r1, r2, ts') = some r) :
    K * qb ≤ r.1 + r.2.1 * mA + r.2.2.1 * mB ∧ qCapsOK mA mB ksRest r.2.2.2 := by
  match r1, r2, hs with
  | _ + 1, _, hs | _, _ + 1, hs => simp [qStepLoop] at hs
  | 0, 0, hs =>
    rcases r0 with _ | c0
    · cases hs; rw [show qb = 0 by omega, Nat.mul_zero]; exact ⟨Nat.zero_le _, hok1⟩
    · cases tg with
      | z => cases hs
      | a | b =>
        cases hs
        have := (Nat.mul_le_mul_left K (by omega : qb ≤ c0 + 1)).trans
          ((Nat.mul_le_mul_right (c0 + 1) hK).trans (le_of_eq (Nat.mul_comm _ _)))
        exact ⟨by dsimp only; omega, hok1⟩

private theorem qEvalC_sound {mA mB : ℕ} {Γ t} (c : Comp O I Γ t)
    {ksRest : List ℕ} {ts : List QTag} {r : QR}
    (hok : qCapsOK mA mB (compOnlyCaps c ++ ksRest) ts) (heq : qEvalC c ts = some r) :
    c.queries (fun _ => 1) (fun _ => 0) ≤ r.1 + r.2.1 * mA + r.2.2.1 * mB ∧ qCapsOK mA mB ksRest r.2.2.2 := by
  induction c generalizing ksRest ts r with
  | ret _ | sample _ _ => cases heq; exact ⟨Nat.zero_le _, hok⟩
  | query _ _ => cases heq; exact ⟨by simp [ReductionDsl.Comp.queries], hok⟩
  | bind _ _ ihc ihk =>
    simp only [qEvalC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at heq
    obtain ⟨_, ha, _, hb, rfl⟩ := heq; rw [compOnlyCaps, List.append_assoc] at hok
    obtain ⟨hc, hok1⟩ := ihc hok ha; obtain ⟨hk, hok2⟩ := ihk hok1 hb
    exact ⟨by simp only [ReductionDsl.Comp.queries, Nat.add_mul]; omega, hok2⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
    simp only [qEvalC, Option.bind_eq_some_iff, Option.map_eq_some_iff] at heq
    obtain ⟨_, ha, _, hb, rfl⟩ := heq; rw [compOnlyCaps, List.append_assoc] at hok
    obtain ⟨hc, hok1⟩ := ihc hok ha; obtain ⟨hd', hok2⟩ := ihd hok1 hb
    exact ⟨max_le (hc.trans (qLin_mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)))
      (hd'.trans (qLin_mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))), hok2⟩
  | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
  | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
    rcases ts with _ | ⟨tg, ts0⟩
    · simp [compOnlyCaps, qCapsOK] at hok
    · simp only [qEvalC, Option.bind_eq_some_iff] at heq
      obtain ⟨⟨r0, r1, r2, ts'⟩, ha, hs⟩ := heq; rw [compOnlyCaps, List.cons_append] at hok
      obtain ⟨hb, hok1⟩ := ih (by cases tg <;> first | exact hok | exact hok.2) ha
      exact qStepLoop_sound (by cases tg <;> first | exact trivial | exact hok.1) hb hok1 hs

private def qCheck {Γ t} (c0 : Comp O I Γ t) (ts : List QTag) (m0 m1 m2 : ℕ) : Bool :=
  match qEvalC c0 ts with
  | some (r0, r1, r2, []) => r0.ble m0 && r1.ble m1 && r2.ble m2
  | _ => false

private theorem qCheck_sound {mA mB m0 m1 m2 : ℕ} {Γ t} {c c0 : Comp O I Γ t} {ts : List QTag}
    (hEr : eraseLoopsC c = eraseLoopsC c0) (hOk : qCapsOK mA mB (compOnlyCaps c) ts)
    (hChk : qCheck c0 ts m0 m1 m2 = true) :
    c.queries (fun _ => 1) (fun _ => 0) ≤ m0 + m1 * mA + m2 * mB := by
  unfold qCheck at hChk
  cases hE : qEvalC c0 ts with
  | none => simp [hE] at hChk
  | some r =>
    rcases r with ⟨r0, r1, r2, _ | _⟩
    · rw [hE] at hChk; simp only [Bool.and_eq_true, Nat.ble_eq] at hChk
      rw [← qEvalC_eraseLoopsC c0, ← hEr, qEvalC_eraseLoopsC c] at hE
      exact (qEvalC_sound c (ksRest := []) (by rwa [List.append_nil]) hE).1.trans
        (qLin_mono hChk.1.1 hChk.1.2 hChk.2)
    · simp [hE] at hChk

private abbrev tagsSigIni : List QTag := [.b, .b, .b, .b, .b, .b, .a, .b, .b, .b, .b, .b, .b]
private abbrev tagsGdhIni : List QTag := [.b, .b, .b, .b, .b, .a, .b, .b, .b, .b, .b, .b]
private abbrev tagsAccOpk : List QTag := [.b, .a, .b, .b, .a, .b, .b]
private abbrev tagsAccNoOpk : List QTag := [.b, .a, .b, .b]
private abbrev B192 := _root_.SignalPqxdh.LegacyCosted.B 192

private theorem qCert_all :
    qCheck (roRawFallbackShadowAtomicC gdhLift1Key kiF0) [.z, .z] 1000 0 0 = true ∧
    qCheck (roParsedPostPosShadowAtomicC gdhLift1Key kiF0) [.z, .a, .z] 1000 16 0 = true ∧
    (roParsedPrePos160C (Γ := [B192]) (Δ := [B192]) .zero).queries (fun _ => 1) (fun _ => 0) ≤ 1000 ∧
    (roParsedPrePos192C (Γ := [B192]) (Δ := [B192]) .zero).queries (fun _ => 1) (fun _ => 0) ≤ 1000 ∧
    qCheck (sigKindInitiateSessLegH kiS0 kiF0 true) tagsSigIni 2500 8 128 = true ∧
    qCheck (sigKindInitiateSessLegH kiS0 kiF0 false) tagsSigIni 2500 8 128 = true ∧
    qCheck (sigKindAcceptOpkSessLegH kiS0 kiF0) tagsAccOpk 2500 8 128 = true ∧
    qCheck (sigKindAcceptNoOpkSessLegH kiS0 kiF0) tagsAccNoOpk 2500 8 128 = true ∧
    qCheck (gdhKindInitiateSessLegH kiS0 kiF0 true) tagsGdhIni 2500 8 128 = true ∧
    qCheck (gdhKindInitiateSessLegH kiS0 kiF0 false) tagsGdhIni 2500 8 128 = true ∧
    qCheck (gdhKindAcceptOpkSessLegH kiS0 kiF0) tagsAccOpk 2500 8 128 = true ∧
    qCheck (gdhKindAcceptNoOpkSessLegH kiS0 kiF0) tagsAccNoOpk 2500 8 128 = true := by
  decide +kernel

private theorem liftGdhAtomic_q1_le {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t) :
    (liftGdhAtomic gdhLift1Key c).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0) := by
  have hL : ∀ {Γ t} (c : Comp pqxdhOps pqGapDhIface Γ t),
      (liftGdhComp c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
    intro Γ t c; induction c with
    | sample _ _ => rfl | query g _ => rcases g with _ | ⟨⟩ <;> rfl | _ => simp only [liftGdhComp, ReductionDsl.Comp.queries, *]
  exact (mapComp_q1_le (liftGdhComp c)).trans (le_of_eq (hL c))

private theorem roShadow_q1_le (S : Setup) (b : QueryBudget) :
    (roParsedShadowAtomicC gdhLift1Key (keyIndKFuelsOfBudget S b)).queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 1 := by
  set f := keyIndKFuelsOfBudget S b
  let hA := SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap f.kAvl
  have hRaw := qCheck_sound (mA := f.kOn) (mB := 0) (ts := [.z, .z]) (erase_roRaw f)
    (show qCapsOK f.kOn 0 [hA, hA] [.z, .z] from trivial) qCert_all.1
  have hPost := qCheck_sound (mA := f.kOn) (mB := 0) (ts := [.z, .a, .z]) (erase_roPost f)
    (show qCapsOK f.kOn 0 [hA, f.kOn, hA] [.z, .a, .z] from ⟨le_rfl, trivial⟩) qCert_all.2.1
  have h160 := (liftGdhAtomic_q1_le (roParsedPrePos160C (Γ := [B192]) (Δ := [B192]) .zero)).trans qCert_all.2.2.1
  have h192 := (liftGdhAtomic_q1_le (roParsedPrePos192C (Γ := [B192]) (Δ := [B192]) .zero)).trans qCert_all.2.2.2.1
  change _ ≤ 16 * f.kOn + 2500
  unfold roParsedShadowAtomicC runAt1 runAt3
  simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add]
  exact max_le (hRaw.trans (by omega))
    (max_le ((Nat.add_le_add h160 hPost).trans (by omega))
      (max_le ((Nat.add_le_add h192 hPost).trans (by omega)) (hRaw.trans (by omega))))

private theorem q1_nf {S : Setup} {b : QueryBudget} {stTy qTy : PT} {PayA : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps (PayA :: [.prod (embedTy stTy) fgShadowAtomicTy, (kC S).Q]) (embedTy qTy)}
    {c : Comp pqxdhOps LegS [stTy, qTy] (.prod keyIndRespTy stTy)}
    (hQ : (c.queries (fun _ => 1) (fun _ => 0)).ble 2500 = true := by rfl) :
    (liftSigDdhNoFgArm S payE c).queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero]
  have h := (mapComp_q1_le c).trans (Nat.le_of_ble_eq_true hQ)
  simp only [pqCanonQKind, Matrix.cons_val_zero] at h ⊢; omega

private theorem onlyCaps_sigIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (sigKindInitiateSessLegH S f opk) =
      [d, d, d, d, d, d, f.kFg, d, d, d, d, min f.kOn S.N_sess_tot, d] := by cases opk <;> rfl
private theorem onlyCaps_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (gdhKindInitiateSessLegH S f opk) =
      [d, d, d, d, d, f.kFg, d, d, d, d, min f.kOn S.N_sess_tot, d] := by cases opk <;> rfl
private theorem onlyCaps_sigAccOpk (S : Setup) (f : KeyIndKFuels) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (sigKindAcceptOpkSessLegH S f) = [d, f.kFg, d, d, f.kFg, d, d] := rfl
private theorem onlyCaps_sigAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (sigKindAcceptNoOpkSessLegH S f) = [d, f.kFg, d, d] := rfl
private theorem onlyCaps_gdhAccOpk (S : Setup) (f : KeyIndKFuels) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (gdhKindAcceptOpkSessLegH S f) = [d, f.kFg, d, d, f.kFg, d, d] := rfl
private theorem onlyCaps_gdhAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    let d := min f.kOn S.N_dh
    compOnlyCaps (gdhKindAcceptNoOpkSessLegH S f) = [d, f.kFg, d, d] := rfl

local macro "capsOkQ" : tactic =>
  `(tactic| (
    dsimp only [qCapsOK, tagsSigIni, tagsGdhIni, tagsAccOpk, tagsAccNoOpk, keyIndKFuelsOfBudget]
    repeat' (first
      | exact trivial
      | refine ⟨by (first | exact le_rfl | exact Nat.min_le_right _ _ | exact Nat.le_add_right _ _ | exact Nat.le_add_left _ _), ?_⟩)))

private theorem q1_sess {S : Setup} {b : QueryBudget} {stTy qTy : PT} {PayA : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps (PayA :: [.prod (embedTy stTy) fgShadowAtomicTy, (kC S).Q]) (embedTy qTy)}
    {c c0 : Comp pqxdhOps LegS [.prod stTy fgSessCtrTy, qTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))}
    {ts : List QTag} {ks : List ℕ} (hEr : eraseLoopsC c = eraseLoopsC c0) (hChk : qCheck c0 ts 2500 8 128 = true)
    (hCaps : compOnlyCaps c = ks)
    (hOk : qCapsOK ((keyIndKFuelsOfBudget S b).kOn + (keyIndKFuelsOfBudget S b).kOff)
      (min (keyIndKFuelsOfBudget S b).kOn S.N_dh + min (keyIndKFuelsOfBudget S b).kOn S.N_sess_tot)
      ks ts := by capsOkQ) :
    (liftSigDdhSessArm S payE c).queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0 := by
  unfold liftSigDdhSessArm runAt2
  simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero]
  refine ((mapComp_q1_le c).trans (qCheck_sound hEr (hCaps.symm ▸ hOk) hChk)).trans ?_
  simp only [pqCanonQKind, Matrix.cons_val_zero, keyIndKFuelsOfBudget]; omega

private theorem sigKindRoArm_q1_le (S : Setup) (b : QueryBudget) :
    (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 1 := by
  unfold sigKindRoArm runAt2; simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero]
  exact max_le (Nat.zero_le _) (roShadow_q1_le S b)

private theorem gdhKindRoArm_q1_le (S : Setup) (b : QueryBudget) :
    (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 1 := by
  unfold gdhKindRoArm runAt2; simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero]
  exact roShadow_q1_le S b

private theorem sigHandle_q1_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    kiQ1 (canonKiTSigR S b w hw0).handle ≤ pqCanonQKind S b b.q_ro 0 :=
  (le_of_eq (queries_kiLower_eq hw0 _)).trans
    (dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      q1_nf q1_nf q1_nf q1_nf
      (q1_sess (erase_sigIni S _ true) qCert_all.2.2.2.2.1 (onlyCaps_sigIni S _ true))
      (q1_sess (erase_sigIni S _ false) qCert_all.2.2.2.2.2.1 (onlyCaps_sigIni S _ false))
      (q1_sess (erase_sigAccOpk S _) qCert_all.2.2.2.2.2.2.1 (onlyCaps_sigAccOpk S _))
      (q1_sess (erase_sigAccNoOpk S _) qCert_all.2.2.2.2.2.2.2.1 (onlyCaps_sigAccNoOpk S _))
      q1_nf ((sigKindRoArm_q1_le S b).trans (pqCanonQKind_one_le_zero S b b.q_ro))
      (Nat.zero_le _) q1_nf q1_nf q1_nf)

private theorem gdhHandle_q1_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    kiQ1 (canonKiTGdhR S b w hw0).handle ≤ pqCanonQKind S b b.q_ro 0 :=
  (le_of_eq (queries_kiLower_eq hw0 _)).trans
    (dispatchKeyIndQ_queries_le' S .v1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      q1_nf q1_nf q1_nf q1_nf
      (q1_sess (erase_gdhIni S _ true) qCert_all.2.2.2.2.2.2.2.2.1 (onlyCaps_gdhIni S _ true))
      (q1_sess (erase_gdhIni S _ false) qCert_all.2.2.2.2.2.2.2.2.2.1 (onlyCaps_gdhIni S _ false))
      (q1_sess (erase_gdhAccOpk S _) qCert_all.2.2.2.2.2.2.2.2.2.2.1 (onlyCaps_gdhAccOpk S _))
      (q1_sess (erase_gdhAccNoOpk S _) qCert_all.2.2.2.2.2.2.2.2.2.2.2 (onlyCaps_gdhAccNoOpk S _))
      q1_nf ((gdhKindRoArm_q1_le S b).trans (pqCanonQKind_one_le_zero S b b.q_ro))
      (Nat.zero_le _) q1_nf q1_nf q1_nf)
end FastQBounds

section DispatchRo
attribute [local irreducible] kiLower

private theorem ki_handle_kind1_guarded (S : Setup) {w : ℕ} (hw0 : 0 < w) {σ R : Ty pqAtomicSig}
    (Q : ℕ) {c1 c2 c3 c4 c5 c6 c7 c8 c9 onRo c11 c12 c13 c14}
    (s : σ.denote) (t : KeyIndQuery S) (hk : (keyIndQueryKind t).val = 1)
    (hRo : onRo.queries (fun _ => 1) (fun _ => 0) ≤ Q) :
    GuardedQueriesWithin (Jki w hw0) kiAns (fun _ _ => True) (fun _ => 1) Q
      (wireEval (I := Jki w hw0) (kiLower hw0 (dispatchKeyIndQ (R := R) S .v1 c1 c2 c3 c4 c5 c6
        c7 c8 c9 onRo c11 c12 c13 c14)) (.cons s (.cons ((kC S).qenc t) .nil))) := by
  have ⟨sec, hEq⟩ : ∃ sec, t = .roQuery sec := by cases t <;> first | exact ⟨_, rfl⟩ | simp [keyIndQueryKind] at hk
  subst hEq
  rw [dispatchKeyIndQ_eval (fun c ρ => wireEval (I := Jki w hw0) (kiLower hw0 c) ρ)
    (fun c _ _ _ => by
      unfold kiLower
      change wireEval (reSampC (pqBaseSampFn w hw0) (kiTruncX (compRename (fun {a} => wkRen1) c))) _ =
        wireEval (reSampC (pqBaseSampFn w hw0) (kiTruncX c)) _
      rw [kiTruncX_compRename, reSampC_compRename]
      exact Compile.NatRangeCut.wireEval_rename _ _ _ _ fun v => by cases v <;> rfl)
    (fun _ _ _ _ _ hx => by unfold kiLower; simp only [reSampC, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval, ReductionDsl.Expr.eval, hx])
    (fun _ _ _ _ _ hy => by unfold kiLower; simp only [reSampC, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval, ReductionDsl.Expr.eval, hy])
    s (.roQuery sec)]
  refine Computational.Proofs.WordRAM.Compile.CompileSim.GuardedQueriesWithin.mono (wireEval_queriesWithin (I := Jki w hw0) kiAns (fun _ _ => True)
    (fun _ => 1) (fun _ => 0) _ _ (PhaseQueriesLe.compQFit_true (I := Jki w hw0) kiAns _ _)) ?_
  change kiQ1 (kiLower hw0 onRo) ≤ Q; rw [queries_kiLower_eq]; exact hRo
end DispatchRo

/-! ## §2. Unified `KiArmH`, `Arm1PhaseFacts`, `KernelSim1`, & `Arm1ChainHonest` -/

private def kiRunHp (w n cInit : ℕ) (b : QueryBudget) (sp : ArmSplitNums) (a0 a1 : ℕ) : ℕ :=
  pqCanonHB w (kNio n) + ((kiTD n) + (35 * cInit + 1000000000)) +
    a0 * kiΔ b n sp 0 + a1 * kiΔ b n sp 1

private def kiArmInv (S : Setup) (b : QueryBudget) (w n cInit : ℕ) (sp : ArmSplitNums)
    (σ : Ty pqAtomicSig) (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) :
    Prop :=
  rem 0 ≤ kiK b 0 ∧ rem 1 ≤ kiK b 1 ∧
  NatInvAt w sEnc (kHB w n)
    (kiRunHp w n cInit b sp (kiK b 0 - rem 0) (kiK b 1 - rem 1)) (kiHm S b n) σ snap s

private abbrev KiTPhaseAndTouched {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ t} (cm : Comp pqAtomicOps (Jki w hw0) Γ t)
    (ρ : Env Γ) (Rel : List Bool × RAMSnapshot numRegs → t.denote → Prop) (B : ℕ) : Prop :=
  PhaseOKG (I := Jki w hw0) w MainSecurity.RAMMacros.none sEnc kiAns p fuel snap bs cm ρ id Rel ∧
  ∀ {out : List Bool} {c_end : RAMCfg numRegs},
    some (out, c_end) ∈ supportWhere (wireAnsPred kiAns)
      (ramRunPhase (spec := wireSpec (Jki w hw0)) w MainSecurity.RAMMacros.none p fuel snap bs) →
    ∀ a ∈ c_end.touched, a < B

private theorem inOK_of_le_nIO {w n : ℕ} (hw : 64 ≤ w) (hn : n ≤ ramWireMax)
    (bs : List Bool) (hbs : bs.length ≤ kNio n) : InOK w (kHB w n) bs := by
  change n ≤ 2 ^ 20 at hn
  have h1 : bs.length ≤ 2 ^ 63 := by unfold keyIndNIO at hbs; omega
  refine ⟨lt_of_le_of_lt h1 (lt_of_lt_of_le (by decide : 2 ^ 63 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)), ?_⟩
  have hp := DslWordCodecProofs.packBits_length (W := w) (by omega) bs
  have hwf : wordsFor w bs.length ≤ wordsFor w (kNio n) := by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
  dsimp only [InOK, kiGdhHB, kiGdhFB]; omega

private theorem ndesSlopeTD_le_kiTD {α : Ty pqAtomicSig} (L : Lay α) {w m n : ℕ}
    (hw : w ≤ 192) (hm : m ≤ kNio n) (hS : laySlope L ≤ 65) (hC : layConst L ≤ 10000) :
    ndesSlopeTD L w m ≤ kiTD n := by
  unfold ndesSlopeTD kiTD; have := Nat.mul_le_mul_right m (Nat.add_le_add_right hS 2); omega

private theorem decode_of_lawful {α : Type} [BitCodec α]
    (hl : ∀ (v : α) rest, MainSecurity.BitCodec.decode (MainSecurity.BitCodec.encode v ++ rest) = some (v, rest))
    {bs : List Bool} {v : α} (h : bs = MainSecurity.BitCodec.encode v) : MainSecurity.BitCodec.decode bs = some (v, []) := by
  rw [h, ← List.append_nil (MainSecurity.BitCodec.encode v)]; exact hl v []

private abbrev mkWire (S : Setup) {inTy outTy : Ty pqAtomicSig}
    (cIn : WireCodec inTy.denote) (cOut : WireCodec outTy.denote) :
    TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + sigAndDdhSpec) inTy.denote Unit Bool outTy.denote :=
  { game := kG S, cIn := cIn, cAIn := nativeWire (), cAOut := nativeWire false, cOut := cOut
    bridge := unifAssocBridge primSpec sigAndDdhSpec }

private abbrev mkRc {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedSide S b w n)
    (hw0 : 0 < w) {inTy outTy : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps (Jki w hw0) (keyIndSpec S) (kC S) inTy .unit .bool outTy)
    (xF : ℕ) (lay : Lay inTy) (hlayW : Native.Des.LayW w lay)
    (ser : Native.SerI.NSerI w sEnc regLen outTy []) : RedCode :=
  { init := natInitPC hw0 (kFB w n) (kHB w n) (kiCReq w hw0 Rd.init) 1000000000
      (kiCLen w hw0 Rd.init) (kiTD n) 10000 lay hlayW (unitSer w []) 3
    step := natHandlePC hw0 (kFB w n) (kiCReq w hw0 Rd.handle) (kiStepCap b n)
      (kiCLen w hw0 Rd.handle) (kiTStepD n) (26 * (n + 1) + 120000000) (keyIndQLay S)
      (layW_keyIndQ S hs.1.1) (keyIndRSer w []) 3
    fin := natFinishPC hw0 (kFB w n) (kiCReq w hw0 Rd.finish) xF (kiCLen w hw0 Rd.finish)
      (kiTD n) (100 * (kNio n + 1) + 40000000) boolLay (layW_bool w) ser 3 }

private theorem kiQ1_mkRd_if_le {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {inTy outTy : Ty pqAtomicSig} (R0 : CR0 S inTy outTy) (sp : ArmSplitNums)
    (hFixLe : R0.init.cost + R0.finish.cost ≤ sp.cFix)
    (hSpLe : sp.cFix + kiK b 0 * sp.cOn + kiK b 1 * sp.cOff ≤ stepCostBudgetSplitRAM S b b.q_ro)
    (hFixR : sp.cFix ≤ stepCostBudgetRAM S b) :
    kiQ1 (mkRd hw0 R0).init ≤ pqCanonQFix S b b.q_ro ∧
      kiQ1 (mkRd hw0 R0).finish ≤ pqCanonQFix S b b.q_ro := by
  have hMin : R0.init.cost + R0.finish.cost ≤ pqCanonQFix S b b.q_ro :=
    le_min (hFixLe.trans hFixR)
      (hFixLe.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hSpLe)))
  have hcl : (clampPhase1 R0.init).queries (fun _ => 1) (fun _ => 0) = R0.init.queries (fun _ => 1) (fun _ => 0) := by
    unfold clampPhase1; split_ifs
    · dsimp only [ReductionDsl.Comp.queries]; rw [Nat.zero_add, compRename_queries']
    · rfl
  have hci := queries_le_cost_sigDdh R0.init; have hcf := queries_le_cost_sigDdh R0.finish
  refine ⟨?_, ?_⟩
  · change kiQ1 (kiLower hw0 (clampPhase1 R0.init)) ≤ _; rw [(queries_kiLower_eq hw0 _).trans hcl]; omega
  · change kiQ1 (kiLower hw0 R0.finish) ≤ _; rw [queries_kiLower_eq hw0 R0.finish]; omega

private theorem kiRunHp_step (w n cInit : ℕ) (b : QueryBudget) (sp : ArmSplitNums) (a0 a1 Δ : ℕ)
    (isOne : Bool) (hΔ : Δ ≤ kiΔ b n sp (if isOne then 1 else 0)) :
    kiRunHp w n cInit b sp a0 a1 + Δ ≤
      kiRunHp w n cInit b sp (if isOne then a0 else a0 + 1) (if isOne then a1 + 1 else a1) := by
  unfold kiRunHp
  generalize pqCanonHB w (kNio n) + (kiTD n + (35 * cInit + 1000000000)) = base
  cases isOne <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hΔ ⊢; rw [Nat.add_mul, Nat.one_mul]; omega)

private theorem snap_touched_lt_max (B : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max B (snap.touched.sup id + 1) :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

private theorem compilePhase_natHandlePC_t_irrel {w hw0} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ t} {Q R : Ty pqAtomicSig}
    {E EC fb req xF len tD₁ tS₁ tD₂ tS₂} {qL : Lay Q} {qW : Native.Des.LayW w qL}
    {rS : Native.SerI.NSerI w sEnc regLen R []} {dst} {c : Comp pqAtomicOps I Γ t} :
    compilePhase w E EC (natHandlePC hw0 fb req xF len tD₁ tS₁ qL qW rS dst) c =
      compilePhase w E EC (natHandlePC hw0 fb req xF len tD₂ tS₂ qL qW rS dst) c := rfl

private theorem stepFuel_and_delta {cH n tB d : ℕ} (b : QueryBudget) (sp : ArmSplitNums) (isOne : Bool)
    (h1 : tB ≤ 35 * cH + kiStepCap b n)
    (h2 : tB ≤ if isOne then 8120 * sp.cOff + (400000000 + 20 * (n + 1))
      else 8120 * sp.cOn + (4000000000 * (kiK b 0 + 1) + 150 * (n + 1))) :
    let tS := if isOne then 100000 else 26 * (n + 1) + 120000000
    (kiTStepD n + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      (kiTStepD n + 5) + (35 * cH + kiStepCap b n) + (7 + (2 + 2 * (26 * (n + 1) + 120000000))) + 1 ∧
    (kiTStepD n + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤ (kiKS b n sp).getD (if isOne then 1 else 0) d ∧
    kiTStepD n + tB ≤ kiΔ b n sp (if isOne then 1 else 0) := by
  cases isOne <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, kiKS, kiΔ, kiTStepD, kiStepCap, pqCanonKindList,
      pqCanonDelta, List.getD_cons_zero, List.getD_cons_succ] at h1 h2 ⊢
    exact ⟨by omega, by omega, by omega⟩)

section KiArmSec
variable {S : Setup} {b : QueryBudget} {w n : ℕ} {inTy outTy : Ty pqAtomicSig}

private structure KiArmH (hs : UnboundedSide S b w n) (hw0 : 0 < w) (R0 : CR0 S inTy outTy)
    (sp : ArmSplitNums) (cIn : WireCodec inTy.denote) (cOut : WireCodec outTy.denote)
    (InHon : inTy.denote → Prop) (StShort : R0.σ.denote → Prop) (Nk : ℕ → ℕ) (xF : ℕ)
    (lay : Lay inTy) (hlayW : Native.Des.LayW w lay)
    (ser : Native.SerI.NSerI w sEnc regLen outTy []) (OutP : outTy.denote → Prop) : Prop where
  hG : RedGenOK1HT (I := Jki w hw0) 35 w MainSecurity.RAMMacros.none sEnc kiAns (pqEMF w) (kiEC w hw0) (mkRd hw0 R0)
  hLay : LayoutOK (kFB w n) (kHB w n) 3 (kiCReq w hw0 (mkRd hw0 R0).init) ∧
    LayoutOK (kFB w n) (kHB w n) 3 (kiCReq w hw0 (mkRd hw0 R0).handle) ∧
    LayoutOK (kFB w n) (kHB w n) 3 (kiCReq w hw0 (mkRd hw0 R0).finish)
  hHm : ∀ m0 m1, m0 ≤ kiK b 0 → m1 ≤ kiK b 1 →
    kiRunHp w n (mkRd hw0 R0).init.cost b sp m0 m1 +
      (kiTD n + (35 * (mkRd hw0 R0).finish.cost + xF)) ≤ kiHm S b n
  hQ : kiQ1 (mkRd hw0 R0).init ≤ pqCanonQFix S b b.q_ro ∧
    kiQ1 (mkRd hw0 R0).finish ≤ pqCanonQFix S b b.q_ro
  hInFit : ∀ x, InHon x → (cIn.encode x).length ≤ kNio n
  hlayNo : NoListLay lay = true := by rfl
  hlayNoNat : NoNatListLay lay = true := by rfl
  hLayS : laySlope lay ≤ 65 := by decide
  hLayC : layConst lay ≤ 10000 := by decide
  hEncEq : ∀ x, cIn.encode x = layEnc sEnc lay x
  hLayOKx : ∀ x, LayOK sEnc lay x
  hInitDx : ∀ x, (cIn.encode x).length ≤ kNio n → kiEx w hw0 (mkRd hw0 R0).init (.cons x .nil) ≤ 1000000000
  hInitFits : ∀ x, (cIn.encode x).length ≤ kNio n →
    kiFits w hw0 (mkRd hw0 R0).init (.cons x .nil) ∧
    ∀ v ∈ kiGs w hw0 (wireEval (mkRd hw0 R0).init (.cons x .nil)),
      StShort v.2 ∧ Sat sEnc R0.σ (uShp (kBk n) (Nk 0) R0.σ) v.2
  hStepAll : ∀ s t, StShort s → ((kG S).encQ t).length ≤ n →
    let Rd := mkRd hw0 R0
    let ρ := ReductionDsl.Env.cons s (.cons ((kC S).qenc t) .nil)
    QFitA R0.handle ρ ∧
    (kiEx w hw0 Rd.handle ρ ≤ kiStepCap b n ∧
      ((keyIndQueryKind t).val = 0 →
        35 * costAtS Rd.handle ρ + kiEx w hw0 Rd.handle ρ ≤
          8120 * sp.cOn + (4000000000 * (kiK b 0 + 1) + 150 * (n + 1))) ∧
      ((keyIndQueryKind t).val = 1 →
        35 * costAtS Rd.handle ρ + kiEx w hw0 Rd.handle ρ ≤ 8120 * sp.cOff + (400000000 + 20 * (n + 1)))) ∧
    (∀ v ∈ kiGs w hw0 (wireEval Rd.handle ρ),
      KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧
      StShort v.2 ∧ ((keyIndQueryKind t).val = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000))
  hStepFits : ∀ k s t, k + 1 ≤ b.q_total → ((kG S).encQ t).length ≤ n → StShort s →
    Sat sEnc R0.σ (uShp (kBk n) (Nk (b.q_total - (k + 1))) R0.σ) s →
    let Rd := mkRd hw0 R0
    let ρ := ReductionDsl.Env.cons s (.cons ((kC S).qenc t) .nil)
    QFitA R0.handle ρ → (∀ v ∈ kiGs w hw0 (wireEval Rd.handle ρ), StShort v.2) →
    kiFits w hw0 Rd.handle ρ ∧
    ∀ v ∈ kiGs w hw0 (wireEval Rd.handle ρ),
      Sat sEnc R0.σ (uShp (kBk n) (Nk ((b.q_total - (k + 1)) + 1)) R0.σ) v.2
  hq0 : kiQ1 (mkRd hw0 R0).handle ≤ pqCanonQKind S b b.q_ro 0
  hq1 : ∀ s t, (keyIndQueryKind t).val = 1 →
    GuardedQueriesWithin (Jki w hw0) kiAns (fun _ _ => True) (fun _ => 1)
      (pqCanonQKind S b b.q_ro 1)
      (wireEval (I := Jki w hw0) (mkRd hw0 R0).handle (.cons s (.cons ((kC S).qenc t) .nil)))
  hSerT : Compile.Touched.Native.NSerIT ser
  hFinDx : ∀ s c₀, StShort s →
    kiEx w hw0 (mkRd hw0 R0).finish (.cons s (.cons c₀ .nil)) ≤ xF ∧
    ∀ v ∈ kiGs w hw0 (wireEval (mkRd hw0 R0).finish (.cons s (.cons c₀ .nil))), OutP v
  hFinSerTime : ∀ o, OutP o → 5 + ser.time o + 5 ≤ 100 * (kNio n + 1) + 40000000
  hFinFits : ∀ k s c₀, k ≤ b.q_total → StShort s →
    Sat sEnc R0.σ (uShp (kBk n) (Nk (b.q_total - k)) R0.σ) s →
    kiFits w hw0 (mkRd hw0 R0).finish (.cons s (.cons c₀ .nil))
  hDecOut : ∀ out v, out = ser.bits v → cOut.decode out = some (v, [])
  hDecOutOut : ∀ o, cOut.decodeOut (ser.bits o) = o

section KiArmBody
attribute [local irreducible] compilePhase keyIndQLay keyIndRSer

variable {hs : UnboundedSide S b w n} {hw0 : 0 < w}
  {R0 : CR0 S inTy outTy} {sp : ArmSplitNums}
  {cIn : WireCodec inTy.denote} {cOut : WireCodec outTy.denote}
  {InHon : inTy.denote → Prop} {StShort : R0.σ.denote → Prop} {Nk : ℕ → ℕ} {xF : ℕ}
  {lay : Lay inTy} {hlayW : Native.Des.LayW w lay}
  {ser : Native.SerI.NSerI w sEnc regLen outTy []} {OutP : outTy.denote → Prop}
  (A : KiArmH hs hw0 R0 sp cIn cOut InHon StShort Nk xF lay hlayW ser OutP)
include A

private theorem kiArm_initB
    (x : inTy.denote) (hx : (cIn.encode x).length ≤ kNio n) :
    let Rd := mkRd hw0 R0
    let pc := (mkRc hs hw0 Rd xF lay hlayW ser).init
    KiTPhaseAndTouched hw0 (compilePhase w (pqEMF w) (kiEC w hw0) pc Rd.init)
      (phaseFuel 35 pc Rd.init) (MainSecurity.RAMSnapshot.empty numRegs) (cIn.encode x) Rd.init (.cons x .nil)
      (fun p q => (nativeWire ()).decodeOut p.1 = q.1 ∧
        kiArmInv S b w n Rd.init.cost sp R0.σ b.q_total (kiK b) p.2 q.2) (kiSp S b n) := by
  intro Rd pc
  have hin := inOK_of_le_nIO hs.1.1 hs.2.2.1 (cIn.encode x) hx
  have h10k : 10000 ≤ pqCanonTSMax (kNio n) := by dsimp only [pqCanonTSMax]; omega
  have hboth := natInit_phaseOKG_and_touched_at (I := Jki w hw0) (B := kiSp S b n) hw0 MainSecurity.RAMMacros.none sEnc kiAns
    (pqEMF w) (kiEC w hw0) (kFB w n) (kHB w n) 3 _ (kiRunHp w n Rd.init.cost b sp (kiK b 0 - kiK b 0) (kiK b 1 - kiK b 1))
    (kiHm S b n) 1000000000 (35 * Rd.init.cost + 1000000000) (kiTD n) 10000 (phaseFuel 35 pc Rd.init)
    (pqCanonHm_add_ts_le S b h10k) lay hlayW A.hlayNo (unitSer w []) (unitSer_t w []) Rd.init
    (A.hG.init (kiTComp_compXB hw0 (clampPhase1 R0.init))) le_rfl (nativeWire ()).decodeOut
    (pqCanonHm_keyInd_natWidthAt hs h10k) A.hLay.1 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (by rw [Nat.sub_self, Nat.sub_self]; exact (Nat.le_add_right _ _).trans (A.hHm 0 0 (Nat.zero_le _) (Nat.zero_le _)))
    (cIn.encode x) hin (A.hEncEq x) (A.hLayOKx x)
    (valFitsW_of_noNatList sEnc lay A.hlayNoNat x (A.hEncEq x ▸ hin.1))
    (ndesSlopeTD_le_kiTD lay hs.1.2 hx A.hLayS A.hLayC) (unitSer_tS_le w)
    (fun _ => by simp only [unitSer_bits, nativeWire_unit_decodeOut])
    (Nat.add_le_add_left (A.hInitDx x hx) _) le_rfl (A.hInitFits x hx).1
  exact ⟨phaseOKG_rel_mono (fun _ _ hv => ⟨hv.1, le_rfl, le_rfl, hv.2⟩) hboth.1, hboth.2⟩

private theorem kiArm_stepB
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : R0.σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2) (B : ℕ)
    (hkind : (kG S).kind t = kk.val) (hrem : 0 < rem kk) (hq : ((kG S).encQ t).length ≤ n)
    (hInv : kiArmInv S b w n (mkRd hw0 R0).init.cost sp R0.σ (k + 1) rem snap s)
    (hSt : k + 1 ≤ b.q_total ∧ StShort s ∧ Sat sEnc R0.σ (uShp (kBk n) (Nk (b.q_total - (k + 1))) R0.σ) s)
    (hB : kiSp S b n ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let Rd := mkRd hw0 R0
    let pc := (mkRc hs hw0 Rd xF lay hlayW ser).step
    KiTPhaseAndTouched hw0 (compilePhase w (pqEMF w) (kiEC w hw0) pc Rd.handle)
      (stepFuel w (phaseFuel 35 pc Rd.handle) (kiKS b n sp) (kG S) t) snap ((kG S).encQ t) Rd.handle
      (.cons s (.cons ((kC S).qenc t) .nil))
      (fun p v => p.1 = MainSecurity.BitCodec.encode ((kC S).rdec t v.1) ∧
        kiArmInv S b w n Rd.init.cost sp R0.σ k (Function.update rem kk (rem kk - 1)) p.2 v.2) B := by
  intro Rd pc
  let hp := kiRunHp w n Rd.init.cost b sp
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hA := A.hStepAll s t hSt.2.1 hq
  have hFits := (A.hStepFits k s t hSt.1 hq hSt.2.1 hSt.2.2 hA.1 fun v hv => (hA.2.2 v hv).2.2.2.1).1
  have hin := inOK_of_le_nIO hs.1.1 hs.2.2.1 _ (hq.trans (keyIndNIO_ge_n n))
  have htD : ndesSlopeTD (keyIndQLay S) w ((kG S).encQ t).length ≤ kiTStepD n :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by dsimp only [kiTStepD]; have := hs.1.2; omega)
  obtain ⟨isOne, rfl⟩ : ∃ b0 : Bool, kk = if b0 then 1 else 0 :=
    match kk with | ⟨0, _⟩ => ⟨false, rfl⟩ | ⟨1, _⟩ => ⟨true, rfl⟩
  set rem' := Function.update rem (if isOne then 1 else 0) (rem (if isOne then 1 else 0) - 1)
  let ρ : Env [R0.σ, (kC S).Q] := .cons s (.cons ((kC S).qenc t) .nil)
  let tB := min (35 * Rd.handle.cost + kiStepCap b n)
    (if isOne then 8120 * sp.cOff + (400000000 + 20 * (n + 1))
      else 8120 * sp.cOn + (4000000000 * (kiK b 0 + 1) + 150 * (n + 1)))
  let tS := if isOne then 100000 else 26 * (n + 1) + 120000000
  have hrem' : rem' 0 ≤ kiK b 0 ∧ rem' 1 ≤ kiK b 1 ∧
      kiK b 0 - rem' 0 = (if isOne then kiK b 0 - rem 0 else (kiK b 0 - rem 0) + 1) ∧
      kiK b 1 - rem' 1 = (if isOne then (kiK b 1 - rem 1) + 1 else kiK b 1 - rem 1) := by
    cases isOne <;> (simp only [Bool.false_eq_true, ↓reduceIte, rem'] at hrem ⊢; simp; omega)
  have hSD := stepFuel_and_delta (cH := Rd.handle.cost) (n := n) (tB := tB)
    (d := phaseFuel 35 pc Rd.handle) b sp isOne (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have hTS : tS ≤ pqCanonTSMax (kNio n) := by
    cases isOne <;> (have := keyIndNIO_ge_n n; simp only [tS, pqCanonTSMax, Bool.false_eq_true, ↓reduceIte]; omega)
  have htB : 35 * costAtS Rd.handle ρ + kiEx w hw0 Rd.handle ρ ≤ tB :=
    le_min (Nat.add_le_add (Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)) hA.2.1.1)
      (by cases isOne <;> [exact hA.2.1.2.1 hkind; exact hA.2.1.2.2 hkind])
  have hfuel : (kiTStepD n + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
      stepFuel w (phaseFuel 35 pc Rd.handle) (kiKS b n sp) (kG S) t := by
    unfold stepFuel; rw [hkind]; have h1 := hSD.1; have h2 := hSD.2.1
    cases isOne <;> (
      simp only [tS, phaseFuel, pc, natHandlePC, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact le_min h1 (h2.trans (Nat.le_add_right _ _)))
  have hR : ∀ v ∈ kiGs w hw0 (wireEval Rd.handle ρ),
      NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ tS := fun v hv => by
    have hr := hA.2.2 v hv
    cases isOne
    · exact ⟨hr.2.1, by have := hr.2.2.1; simp only [tS, Bool.false_eq_true, ↓reduceIte]; omega⟩
    · exact ⟨hr.2.1, hr.2.2.2.2 hkind⟩
  have hHpStep : hp (kiK b 0 - rem 0) (kiK b 1 - rem 1) + (kiTStepD n + tB) ≤
      hp (kiK b 0 - rem' 0) (kiK b 1 - rem' 1) := by
    rw [hrem'.2.2.1, hrem'.2.2.2]; exact kiRunHp_step w n Rd.init.cost b sp _ _ _ isOne hSD.2.2
  have hboth := natStep_phaseOKG_and_touched_at (I := Jki w hw0) (B := B) hw0 MainSecurity.RAMMacros.none sEnc kiAns
    (pqEMF w) (kiEC w hw0) (kFB w n) (kHB w n) 3 _ (hp (kiK b 0 - rem 0) (kiK b 1 - rem 1))
    (hp (kiK b 0 - rem' 0) (kiK b 1 - rem' 1)) (kiHm S b n) (kiStepCap b n) tB (kiTStepD n) tS
    (stepFuel w (phaseFuel 35 pc Rd.handle) (kiKS b n sp) (kG S) t) ((pqCanonHm_add_ts_le S b hTS).trans hB)
    (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S) (keyIndRSer w []) (keyIndRSer_t w []) Rd.handle
    (A.hG.handleAt (kiTComp_compXB hw0 R0.handle)) le_rfl (fun r => MainSecurity.BitCodec.encode ((kC S).rdec t r)) id
    (fun r => NoDhSecretsKeyInd r ∧ 5 + (keyIndRSer w []).time r + 5 ≤ tS) hR
    (pqCanonHm_keyInd_natWidthAt hs hTS) A.hLay.2.1 hHpStep
    ((Nat.le_add_right _ _).trans (A.hHm _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)))
    (fun _ hr => hr.2) (fun r hr => keyIndRSer_bits w [] t hr.1) snap htch0 hNInv ((kG S).encQ t) hin
    (keyIndQ_layEnc S t) (keyIndQ_layOK S t) (keyIndQ_valFitsW_of_fits t hin.1) htD htB hfuel hFits
  dsimp only at hboth; rw [compilePhase_natHandlePC_t_irrel (tS₂ := 26 * (n + 1) + 120000000)] at hboth
  exact ⟨phaseOKG_rel_mono (fun _ _ hv => ⟨hv.1, hrem'.1, hrem'.2.1, hv.2⟩) hboth.1, hboth.2⟩

private theorem kiArm_finB
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : R0.σ.denote) (c₀ : Bool) (B : ℕ)
    (hInv : kiArmInv S b w n (mkRd hw0 R0).init.cost sp R0.σ k rem snap s)
    (hSt : k ≤ b.q_total ∧ StShort s ∧ Sat sEnc R0.σ (uShp (kBk n) (Nk (b.q_total - k)) R0.σ) s)
    (hB : kiSp S b n ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let Rd := mkRd hw0 R0
    let pc := (mkRc hs hw0 Rd xF lay hlayW ser).fin
    KiTPhaseAndTouched hw0 (compilePhase w (pqEMF w) (kiEC w hw0) pc Rd.finish)
      (phaseFuel 35 pc Rd.finish) snap (MainSecurity.BitCodec.encode c₀) Rd.finish
      (.cons s (.cons c₀ .nil)) (fun p o => p.1 = ser.bits o) B := by
  intro Rd pc; unfold KiTPhaseAndTouched compilePhase
  have hF := A.hFinDx s c₀ hSt.2.1
  let fT := 35 * Rd.finish.cost + xF; let bE := MainSecurity.BitCodec.encode c₀
  have hTS : 100 * (kNio n + 1) + 40000000 ≤ pqCanonTSMax (kNio n) := by dsimp only [pqCanonTSMax]; omega
  have hBL : bE.length ≤ kNio n := by rw [encode_bool_len]; have := two_pow_18_le_keyIndNIO n; omega
  have hin := inOK_of_le_nIO hs.1.1 hs.2.2.1 _ hBL
  have hTD := ndesSlopeTD_le_kiTD boolLay hs.1.2 hBL (by decide) (by decide)
  have hg := A.hG.finish (kiTComp_compXB hw0 R0.finish)
  have hlB := hg.toGenOKCF.1 pc.offs pc.dst pc.pre.length
  have hW := pqCanonHm_keyInd_natWidthAt hs hTS
  have hΔ := A.hHm (kiK b 0 - rem 0) (kiK b 1 - rem 1) (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hFit := valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1)
  have hFits := A.hFinFits k s c₀ hSt.1 hSt.2.1 hSt.2.2
  have htB : 35 * Rd.finish.cost + kiEx w hw0 Rd.finish (.cons s (.cons c₀ .nil)) ≤ fT := Nat.add_le_add_left hF.1 _
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap bE (.cons s (.cons c₀ .nil))
    htB le_rfl id _ (desSerOKG_of_V (natDesSerOK_finishVR_at (I := Jki w hw0) hw0 MainSecurity.RAMMacros.none sEnc
      (kFB w n) (kHB w n) 3 _ _ (kiHm S b n) xF (kiCLen w hw0 Rd.finish) fT (kiTD n) _
      boolLay (layW_bool w) rfl ser _ hlB (fun bs' o => bs' = ser.bits o) OutP _ hF.2
      hW A.hLay.2.2 hΔ A.hFinSerTime (fun _ _ => rfl) snap s hInv.2.2 bE hin
      (bool_layEnc c₀).symm (bool_layOK c₀) hFit hTD)) hFits, fun {out c_end} => ?_⟩
  obtain ⟨-, _, htb, okHT⟩ := hg
  exact Compile.Touched.NatInvAt.natFinishPC_touched_where_at (I := Jki w hw0) (wireAnsPred kiAns)
    hw0 MainSecurity.RAMMacros.none sEnc kiAns (kFB w n) (kHB w n) 3 _ _ (kiHm S b n) xF (kiCLen w hw0 Rd.finish) fT
    (kiTD n) _ ((pqCanonHm_add_ts_le S b hTS).trans hB) boolLay (layW_bool w) rfl ser A.hSerT _ hlB
    Rd.finish OutP hF.2 hW A.hLay.2.2 hΔ A.hFinSerTime snap htch0 hInv.2.2 bE
    hin (bool_layEnc c₀).symm (bool_layOK c₀) hFit hTD ((htb _).trans htB) hFits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length le_rfl (blockAt_append _ _ _)) (phaseFuel 35 pc Rd.finish)

private noncomputable def kiArm_close :
    { P : Arm1PhaseFacts (J := Jki w hw0) b w n (kNio n) (kiK b) (mkWire S cIn cOut)
        (wireBridgeT (Jki w hw0)) 35 sEnc kiAns (pqEMF w) (kiEC w hw0)
        (mkRd hw0 R0) (mkRc hs hw0 (mkRd hw0 R0) xF lay hlayW ser) (kiKS b n sp) //
      Arm1RunFacts S P b.q_ro (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro)
        (pqCanonQFix S b b.q_ro) pqChalAnsBudget (kWS w hw0).wireIso ∧
      Arm1HonestFacts P InHon SigDdhAnsHonest (kWS w hw0).wireIso } := by
  let Rd := mkRd hw0 R0; let rc := mkRc hs hw0 Rd xF lay hlayW ser
  let P : Arm1PhaseFacts (J := Jki w hw0) b w n (kNio n) (kiK b) (mkWire S cIn cOut)
      (wireBridgeT (Jki w hw0)) 35 sEnc kiAns (pqEMF w) (kiEC w hw0) Rd rc (kiKS b n sp) :=
    { Inv := kiArmInv S b w n Rd.init.cost sp R0.σ
      Reach := fun k _ s => k ≤ b.q_total ∧ StShort s ∧ Sat sEnc R0.σ (uShp (kBk n) (Nk (b.q_total - k)) R0.σ) s
      init := fun x hx => (kiArm_initB A x hx).1
      reachInit := fun x hx v hv =>
        let hi := (A.hInitFits x hx).2 v hv
        ⟨le_rfl, hi.1, (Nat.sub_self b.q_total).symm ▸ hi.2⟩
      step := fun k rem snap s t kk hkind hrem hq hInv hSt =>
        phaseOKG_rel_mono (fun _ _ ⟨he, hi⟩ => ⟨by rw [he]; exact keyIndGame_decR_encode S t _, hi⟩)
          (kiArm_stepB A k rem snap s t kk _ hkind hrem hq hInv hSt
            (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)).1
      reachStep := fun k rem s t kk _ _ hq hSt v hv => by
        have hA := A.hStepAll s t hSt.2.1 hq; have hSub : b.q_total - k = (b.q_total - (k + 1)) + 1 := by omega
        exact ⟨by omega, (hA.2.2 v hv).2.2.2.1, by
          rw [hSub]; exact (A.hStepFits k s t hSt.1 hq hSt.2.1 hSt.2.2 hA.1 fun u hu => (hA.2.2 u hu).2.2.2.1).2 v hv⟩
      fin := fun k rem snap s c₀ _ hInv hSt =>
        phaseOKG_rel_mono (fun _ o he => by rw [he]; exact A.hDecOutOut o)
          (kiArm_finB A k rem snap s c₀ _ hInv hSt (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)).1 }
  set e := (kWS w hw0).wireIso
  have hSA := shortAnsAt_pqChal_to_keyIndNativeSigDdhAns hw0
  have hHA := sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0
  have hExtract : ∀ {Γ t} {p fuel snap bs} {cm : Comp pqAtomicOps (Jki w hw0) Γ t} {ρ Rel},
      KiTPhaseAndTouched hw0 p fuel snap bs cm ρ Rel (kiSp S b n) → ∀ {out c},
      some (out, c) ∈ supportAnsAt pqChalAnsBudget
        (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none p fuel snap bs) →
      c.queries ≤ kiQ1 cm ∧ c.touched.card ≤ kiSp S b n ∧ (∀ a ∈ c.touched, a < kiSp S b n) ∧
        (∃ v, Rel (out, ⟨c.data, c.touched⟩) v) ∧
        some (out, c) ∈ supportWhere (wireAnsPred kiAns)
          (ramRunPhase (spec := wireSpec (Jki w hw0)) w MainSecurity.RAMMacros.none p fuel snap bs) := by
    intro _ _ _ _ _ _ _ _ _ hboth _ _ ho
    have hoW := supportAnsAt_wireIso_sub_ans_of_phaseOKG (O := pqAtomicOps) (I := Jki w hw0) e w MainSecurity.RAMMacros.none
      sEnc kiAns _ _ pqChalAnsBudget _ _ _ _ id _ hboth.1 hSA ho
    obtain ⟨_, _, hsome, -, hqC, v, -, -, hrel⟩ := phaseOKG_where_halts_queries (I := Jki w hw0) w MainSecurity.RAMMacros.none
      sEnc kiAns _ _ _ _ _ _ _ _ hboth.1 (wireAnsPred kiAns) (fun _ _ _ h => h) _ hoW
    cases hsome; have ht := hboth.2 hoW; exact ⟨hqC, touched_card_le_of_lt ht le_rfl, ht, ⟨v, hrel⟩, hoW⟩
  refine ⟨P, ⟨hSA, ?_, ?_, ?_⟩, ⟨A.hInFit, hHA, ?_⟩⟩
  · rintro x hx _ ho out c rfl; obtain ⟨hqC, hcd, ht, -, -⟩ := hExtract (kiArm_initB A x hx) ho
    exact ⟨hqC.trans A.hQ.1, hcd, ht, (), out, rfl⟩
  · rintro k rem snap s t kk hkind hrem hq hInv hReach hT _ ho out c rfl
    have hboth := kiArm_stepB A k rem snap s t kk _ hkind hrem hq hInv hReach le_rfl hT
    obtain ⟨hqC, hcd, ht, ⟨_, hrel⟩, hoW⟩ := hExtract hboth ho
    have hqLe : c.queries ≤ pqCanonQKind S b b.q_ro kk := by
      fin_cases kk
      · exact hqC.trans A.hq0
      · obtain ⟨_, _, hs1, -, hq1C⟩ := phaseOKG_guarded_where_halts_queries (I := Jki w hw0) w MainSecurity.RAMMacros.none
          sEnc kiAns (fun _ _ => True) (pqCanonQKind S b b.q_ro 1) _ _ _ _ _ _ _ _ hboth.1
          (A.hq1 s t hkind) _ (fun _ _ _ _ h => h) _ hoW
        cases hs1; exact hq1C
    exact ⟨hqLe, hcd, ht, by have h1 : out = _ := hrel.1; rw [h1, keyIndGame_decR_encode]⟩
  · rintro k rem snap s c₀ _ hInv hReach hT _ ho out c rfl
    obtain ⟨hqC, hcd, ht, ⟨v, hrel⟩, -⟩ := hExtract (kiArm_finB A k rem snap s c₀ _ hInv hReach le_rfl hT) ho
    exact ⟨hqC.trans A.hQ.2, hcd, ht, v, [], A.hDecOut out v hrel⟩
  · intro k rem snap s t kk hkind hrem hq hInv hReach p hp
    have hboth := kiArm_stepB A k rem snap s t kk _ hkind hrem hq hInv hReach
      (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)
    exact evalRAMPhase_honest_of_phaseOKG_iso (I := Jki w hw0) e w MainSecurity.RAMMacros.none sEnc kiAns _ _ _ _ _ _ id _
      hboth.1 SigDdhAnsHonest hHA (fun out _ => out = MainSecurity.BitCodec.encode ((kG S).decR t out) ∧ out.length ≤ n)
      (fun out _ v hv hR => by
        have h1 : out = _ := hR.1
        refine ⟨by rw [h1, keyIndGame_decR_encode], ?_⟩
        rw [h1]; exact (keyIndResp_encode_len_le_18000 t ((A.hStepAll s t hReach.2.1 hq).2.2 v hv).1).trans
          ((by decide : 18000 ≤ ramWireMin).trans hs.2.1)) p hp
end KiArmBody
end KiArmSec

private theorem kiT_kernelSim1_of_phaseFacts {S : Setup} {b : QueryBudget} {w n : ℕ}
    {rIn out : Ty pqAtomicSig} (hs : UnboundedSide S b w n) (hw0 : 0 < w)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (keyIndSpec S) (kC S) rIn .unit .bool out)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (_root_.SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote)
    (hgame : wire.game = kG S) (hcAOut : wire.cAOut = nativeWire false) {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts (J := Jki w hw0) b w n (kNio n) (kiK b) wire (wireBridgeT (Jki w hw0)) 35
      sEnc kiAns (pqEMF w) (kiEC w hw0) (reSampR (pqBaseSampFn w hw0) Rd) rc ks)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : _root_.MainSecurity.RAMBound.AllGameQueriesFit n A.1.run)
    (x : rIn.denote) (hx : (wire.cIn.encode x).length ≤ kNio n) :
    KernelSim1 (CanonComp.pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw0) kiAns Rd wire
      (withKindFuels (cRB (reSampR (pqBaseSampFn w hw0) Rd) rc) ks) w b.q_total A.1.run x := by
  obtain ⟨hTot, hKind, -⟩ := keyIndBoundedAdv_advGameBounded A hFit
  have hn1 : 1 ≤ n := by have := hs.2.1; unfold ramWireMin at this; omega
  let J := Jki w hw0; let R' := reSampR (pqBaseSampFn w hw0) Rd; let wB := wire.withBridge (wireBridgeT J)
  let remOf : ℕ → ℕ → Fin 2 → ℕ := fun c0 c1 i => if i = 0 then kiK b 0 - c0 else kiK b 1 - c1
  have hRem0 : remOf 0 0 = kiK b := funext fun i => by fin_cases i <;> simp [remOf]
  have hIdx : ∀ c0 c1 (t : KeyIndQuery S), c0 + c1 < b.q_total →
      (wB.game.kind t = 0 → c0 < kiK b 0) → (wB.game.kind t ≠ 0 → c1 < kiK b 1) →
      ∃ kk : Fin 2, wB.game.kind t = kk.val ∧ 0 < remOf c0 c1 kk ∧
        b.q_total - (c0 + c1) = (b.q_total - (c0 + c1 + 1)) + 1 ∧
        b.q_total - ((c0 + if wB.game.kind t = 0 then 1 else 0) +
          (c1 + if wB.game.kind t = 0 then 0 else 1)) = b.q_total - (c0 + c1 + 1) ∧
        Function.update (remOf c0 c1) kk (remOf c0 c1 kk - 1) =
          remOf (c0 + if wB.game.kind t = 0 then 1 else 0) (c1 + if wB.game.kind t = 0 then 0 else 1) :=
    fun c0 c1 t _ hc0 hc1 => by
      have hKlt : wB.game.kind t < 2 := hgame ▸ (keyIndQueryKind t).isLt
      by_cases h0 : wB.game.kind t = 0 <;>
        refine ⟨if wB.game.kind t = 0 then 0 else 1, by simp [h0]; try omega,
          by simp [h0, remOf]; first | (have := hc0 h0; omega) | (have := hc1 h0; omega),
          by omega, by simp [h0]; omega, funext fun j => by fin_cases j <;> simp [h0, remOf]; omega⟩
  let T := cRB R' rc
  exact AuthM5WBase.kernel_eq_phasesR_reach2 R' w MainSecurity.RAMMacros.none sEnc kiAns (fun t => (wB.game.encQ t).length ≤ n)
    T.initP T.handleP T.finishP T.tInit T.tStep T.tFin ks wB
    (fun c0 c1 snap s => P.Inv (b.q_total - (c0 + c1)) (remOf c0 c1) snap s)
    (fun c0 c1 s => P.Reach (b.q_total - (c0 + c1)) (remOf c0 c1) s)
    x b.q_total (kiK b 0) (kiK b 1)
    (by rw [Nat.add_zero, Nat.sub_zero, hRem0]; exact P.reachInit x hx)
    (fun c0 c1 s t hsum _ _ hc0 hc1 hlen hR v hv => by
      obtain ⟨kk, hkk, hPos, hS1, hS2, hUpd⟩ := hIdx c0 c1 t hsum hc0 hc1
      rw [hS1] at hR; rw [hS2, ← hUpd]; exact P.reachStep _ _ s t kk hkk hPos hlen hR v hv)
    (by rw [Nat.add_zero, Nat.sub_zero, hRem0]; exact P.init x hx)
    (fun c0 c1 t snap s hsum _ _ hc0 hc1 hlen hInv hR => by
      obtain ⟨kk, hkk, hPos, hS1, hS2, hUpd⟩ := hIdx c0 c1 t hsum hc0 hc1
      rw [hS1] at hInv hR; rw [hS2, ← hUpd]; exact P.step _ _ snap s t kk hkk hPos hlen hInv hR)
    (fun c0 c1 snap s c₀ _ _ _ hInv hR =>
      P.fin _ _ snap s c₀ (by show (wire.cAOut.encode c₀).length ≤ n; rw [hcAOut]; exact (encode_bool_len c₀).le.trans hn1) hInv hR)
    (fun _ => A.1.run) (fun _ => hTot)
    (fun _ => isQueryBoundP_mono_pred _ (fun q hq => by
      cases q with
      | inl _ => nomatch hq
      | inr _ =>
        dsimp only [wB, MainSecurity.TransducerWireSpec.withBridge] at hq
        rw [hgame] at hq; simpa [isGameKind0B, isGameKind] using hq) (hKind 0))
    (fun _ => isQueryBoundP_mono_pred _ (fun q hq => by
      cases q with
      | inl _ => nomatch hq
      | inr t =>
        dsimp only [wB, MainSecurity.TransducerWireSpec.withBridge] at hq
        rw [hgame] at hq; have := (keyIndQueryKind t).isLt
        simp only [isGameKindNonzeroB, isGameKind, decide_eq_true_eq] at hq ⊢
        change (keyIndQueryKind t).val ≠ 0 at hq
        change (keyIndQueryKind t).val = 1
        omega) (hKind 1))
    (fun _ => hgame.symm ▸ allGameQueries_of_fit n A.1.run hFit)
    (implA J kiAns) (answersIn_implA kiAns)

/-! ## §3. Exported Seams: `kiT{Sig,Gdh}CloseInv`, Phase Facts, `KernelSim1`, `CHT`, & Witness -/

public section

@[expose] def kiTSigCloseInv (S : Setup) (b : QueryBudget) (n : ℕ) (k : ℕ) (_rem : Fin 2 → ℕ)
    (s : sig1KeyActiveKindStTy.denote) : Prop :=
  k ≤ b.q_total ∧ SigStateShort s ∧
    Sat sEnc sig1KeyActiveKindStTy (uShp (kBk n) (kiSigNk S b n (b.q_total - k)) sig1KeyActiveKindStTy) s

@[expose] def kiTGdhCloseInv (S : Setup) (b : QueryBudget) (n : ℕ) (k : ℕ) (_rem : Fin 2 → ℕ)
    (s : gdh1KeyActiveKindStateTy.denote) : Prop :=
  k ≤ b.q_total ∧ GdhStepStateShort s ∧
    Sat sEnc gdh1KeyActiveKindStateTy (uShp (kBk n) (kiGdhNk S b n (b.q_total - k)) gdh1KeyActiveKindStateTy) s

private theorem kiCloseBk_ge (n : ℕ) : 116508 ≤ kiCloseBk n := by unfold kiCloseBk keyIndNIO; omega

private theorem kiCFix_le_RAM (S : Setup) (b : QueryBudget) :
    (canonKeyIndSplitNums S b).sig.cFix ≤ stepCostBudgetRAM S b ∧
      (canonKeyIndSplitNums S b).gdh.cFix ≤ stepCostBudgetRAM S b := by
  dsimp only [canonKeyIndSplitNums, armSplitNumsOf1,
    PqCanonSplitCosts.sigKeyInd1KeyKindAtomicProgH_splitCert,
    PqCanonSplitCosts.fgKeyInd1KeyGapDhKindAtomicProgH_splitCert, stepCostBudgetRAM]
  set q := b.q_total; set mOn := min b.q_on q; set mOff := min b.q_ro q
  set dOn := min mOn S.N_dh; set sOn := min mOn S.N_sess_tot
  set dQ := min q S.N_dh; set sQ := min q S.N_sess_tot
  have h1 : mOn ≤ q := Nat.min_le_right _ _
  have h2 : mOff ≤ q := Nat.min_le_right _ _
  have h3 : dOn ≤ dQ := le_min ((Nat.min_le_left _ _).trans h1) (Nat.min_le_right _ _)
  have h4 : sOn ≤ sQ := le_min ((Nat.min_le_left _ _).trans h1) (Nat.min_le_right _ _)
  have hL : 2 ^ 16 ≤ 2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32) := Nat.le_add_right _ _
  have hQ : 2 ^ 16 * (q + 1) * (q + 1) ≤
      (2 ^ 16 + 64 * ((SignalPqxdh.authMaxWireLen : ℕ) - 32)) * (q + 1) * (q + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL)
  constructor <;> nlinarith [Nat.zero_le (Nat.log 2 S.N_dh), Nat.zero_le (Nat.log 2 S.N_sess_tot),
    Nat.zero_le q, Nat.zero_le mOn, Nat.zero_le mOff, Nat.zero_le dOn, Nat.zero_le sOn,
    Nat.zero_le dQ, Nat.zero_le sQ]

section CloseArms
attribute [local irreducible] compReq

private noncomputable def kiTSig_arm_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) :=
  let hw0 := hsPos hs
  kiArm_close (hs := hs) (hw0 := hw0) (R0 := sigKeyInd1KeyKindAtomicProgH S b)
    (sp := (canonKeyIndSplitNums S b).sig)
    (cIn := nativeWire ([] : Bytes)) (cOut := nativeWire (([] : Bytes), ([] : Bytes)))
    (InHon := SigInHonest) (StShort := SigStateShort) (Nk := kiSigNk S b n)
    (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF)
    (lay := pbPqLay 32) (hlayW := layW_pb (by have := hs.1.1; omega) 32)
    (ser := pbPairSer w 1569 64 []) (OutP := fun o => o.1.length ≤ 1569 ∧ o.2.length ≤ 64)
    { hG := canonKiTSig_redGenOK1HT S b hs.1.1 hs.1.2
      hLay := kiTSig_layoutOK S b hs.1.1 n
      hHm := fun _ _ h0 h1 => canonKiTSig_hp_le_hm S b (n := n) hw0
        (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) h0 h1
      hQ := kiQ1_mkRd_if_le hw0 (sigKeyInd1KeyKindAtomicProgH S b) (canonKeyIndSplitNums S b).sig
        (canonKeyIndSplitOK S b).sig.fix_le (canonKeyIndSplitOK S b).sig.split_le (kiCFix_le_RAM S b).1
      hInFit := sigIn_fit (kG S) n
      hEncEq := fun pk => (pbPq_layEnc 32 pk).symm
      hLayOKx := pbPq_layOK 32
      hInitDx := fun pk hpk => canonKiTSig_init_exactX_le S b hs.1.1 pk (by
        have h9 : 9 * pk.length + 1 ≤ kNio n := by rwa [← encode_bytes_len]
        have : n ≤ 2 ^ 20 := hs.2.2.1; unfold keyIndNIO at h9; omega)
      hInitFits := fun pk hpk =>
        let h := sigH_clampInit_fits_and_sat hs pk hpk
        ⟨h.1, fun v hv => ⟨canonKiTSig_init_short_any S b hw0 pk hv, h.2 v hv⟩⟩
      hStepAll := fun s t hSt hq => canonKiTSig_handle_all S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hSt hq
      hStepFits := fun _ s t hk hq _ hSat hQf hS =>
        sigH_step_fits_and_pull hs (by omega) s t hq hSat hQf fun _ hv => sigStShp_baseFits (kiCloseBk_ge n) (hS _ hv)
      hq0 := sigHandle_q1_le_kind0 S b hw0
      hq1 := fun s t hk => by
        change GuardedQueriesWithin (Jki w hw0) _ _ _ _ (wireEval (I := Jki w hw0) (kiLower hw0 (sig1KeyKindHandleCH S b)) _)
        unfold sig1KeyKindHandleCH; exact ki_handle_kind1_guarded S hw0 _ s t hk (sigKindRoArm_q1_le S b)
      hSerT := pbPairSer_t w 1569 64 []
      hFinDx := fun s c₀ hSt =>
        let h := canonKiTSig_finish_dx_short S b hs.1.1 hs.1.2 s hSt c₀
        ⟨h.1.trans (by dsimp only [canonKeyIndNatFuels]; omega), h.2⟩
      hFinSerTime := fun o ho => by
        have hlen : (MainSecurity.BitCodec.encode o).length ≤ kNio n := by
          rw [encode_prod_len, encode_bytes_len, encode_bytes_len]
          have := ho.1; have := ho.2; have := two_pow_18_le_keyIndNIO n; omega
        have hT := pbPairSer_tS_100_40M_le w (kNio n) 1569 64 o (hlen.trans (Nat.le_add_right _ _))
        exact hT.1.trans hT.2
      hFinFits := fun _ s c₀ _ _ hSat => sigH_fin_fits hs (Nat.sub_le _ _) s c₀ hSat
      hDecOut := fun _ _ h => decode_of_lawful (MainSecurity.BitCodecProofs.lawfulBitCodec_prod
        Form1.NativeCodecsLawful.lawful_bytes Form1.NativeCodecsLawful.lawful_bytes) (by rw [h, pbPairSer_bits])
      hDecOutOut := fun o => by rw [pbPairSer_bits]; exact nativeWire_bytesPair_decodeOut _ _ }

private noncomputable def kiTGdh_arm_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :=
  let hw0 := hsPos hs
  kiArm_close (hs := hs) (hw0 := hw0) (R0 := fgKeyInd1KeyGapDhKindAtomicProgH S b)
    (sp := (canonKeyIndSplitNums S b).gdh)
    (cIn := nativeWire (([] : Bytes), ([] : Bytes))) (cOut := nativeWire ([] : Bytes))
    (InHon := GdhInHonest) (StShort := GdhStepStateShort) (Nk := kiGdhNk S b n)
    (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF)
    (lay := pbPairLay 32 32) (hlayW := layW_pbPair (by have := hs.1.1; omega) 32 32)
    (ser := pbSer w 32 []) (OutP := fun o => o.length ≤ 32)
    { hG := canonKiTGdh_redGenOK1HT S b hs.1.1 hs.1.2
      hLay := kiTGdh_layoutOK S b hs.1.1 n
      hHm := fun _ _ h0 h1 => canonKiTGdh_hp_le_hm S b (n := n) hw0
        (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) h0 h1
      hQ := kiQ1_mkRd_if_le hw0 (fgKeyInd1KeyGapDhKindAtomicProgH S b) (canonKeyIndSplitNums S b).gdh
        (canonKeyIndSplitOK S b).gdh.fix_le (canonKeyIndSplitOK S b).gdh.split_le (kiCFix_le_RAM S b).2
      hInFit := gdhIn_fit (kG S) n
      hEncEq := fun uv => (pbPair_layEnc 32 32 uv).symm
      hLayOKx := pbPair_layOK 32 32
      hInitDx := fun uv huv => canonKiTGdh_init_exactX_le S b hs.1.1 uv (by
        have h9 : (9 * uv.1.length + 1) + (9 * uv.2.length + 1) ≤ kNio n := by
          change (MainSecurity.BitCodec.encode uv).length ≤ _ at huv
          rwa [encode_prod_len, encode_bytes_len, encode_bytes_len] at huv
        have : n ≤ 2 ^ 20 := hs.2.2.1; unfold keyIndNIO at h9; omega)
      hInitFits := fun uv huv =>
        let h := gdhH_clampInit_fits_and_sat hs hb uv huv
        ⟨h.1, fun v hv => ⟨canonKiTGdh_init_short_any S b hw0 uv hv, h.2 v hv⟩⟩
      hStepAll := fun s t hSt hq => canonKiTGdh_handle_all S b hs.1.1 hs.1.2 hs.2.2.1 hs.2.2.2.1 s t hSt hq
      hStepFits := fun _ s t hk hq _ hSat hQf hS =>
        gdhH_step_fits_and_pull hs hb (by omega) s t hq hSat hQf fun _ hv => gdhStShp_baseFits (kiCloseBk_ge n) (hS _ hv)
      hq0 := gdhHandle_q1_le_kind0 S b hw0
      hq1 := fun s t hk => by
        change GuardedQueriesWithin (Jki w hw0) _ _ _ _ (wireEval (I := Jki w hw0) (kiLower hw0 (gdh1KeyKindHandleCH S b)) _)
        unfold gdh1KeyKindHandleCH; exact ki_handle_kind1_guarded S hw0 _ s t hk (gdhKindRoArm_q1_le S b)
      hSerT := pbSer_t w 32 []
      hFinDx := fun s c₀ hSt => canonKiTGdh_finish_dx_short S b (n := n) hs.1.1 hs.1.2 s hSt c₀
      hFinSerTime := fun o ho => by
        have := pbSer_time_le w 32 o; have := encode_bytes_len o; have : o.length ≤ 32 := ho; omega
      hFinFits := fun _ s c₀ _ hSt hSat =>
        gdhH_fin_fits hs hb (Nat.sub_le _ _) s c₀ hSat (canonKiTGdh_finish_qfit S b s hSt c₀)
      hDecOut := fun _ _ h => decode_of_lawful Form1.NativeCodecsLawful.lawful_bytes (by rw [h, pbSer_bits])
      hDecOutOut := fun o => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ _ }

end CloseArms

noncomputable def kiTSig_phaseFacts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) : KiTSigPhaseFacts S b hs.1.1 n sEnc kiAns :=
  (kiTSig_arm_closed S b hs).1

noncomputable def kiTGdh_phaseFacts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    KiTGdhPhaseFacts S b hs.1.1 n sEnc kiAns :=
  (kiTGdh_arm_closed S b hs hb).1

theorem kiTSig_kernelSim1_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (A : BoundedAdv (KeyIndAdversary S) b)
    (hFit : AllGameQueriesFit n A.1.run) (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega)) kiAns
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (kG S)) (canonKeyIndHeadlineRedsT S b w n).sig w b.q_total A.1.run pk := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact kiT_kernelSim1_of_phaseFacts (rIn := PB 32) (out := .prod (PB 1569) (PB 64))
    hs (hsPos hs) _ (sigWire (kG S)) rfl rfl (kiTSig_phaseFacts_closed S b hs) A hFit pk
    (sigIn_fit (kG S) n pk hpk)

theorem kiTGdh_kernelSim1_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega)) kiAns
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (kG S)) (canonKeyIndHeadlineRedsT S b w n).gdh w b.q_total A.1.run (U, V) := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact kiT_kernelSim1_of_phaseFacts (rIn := .prod (PB 32) (PB 32)) (out := PB 32)
    hs (hsPos hs) _ (gdhWire (kG S)) rfl rfl (kiTGdh_phaseFacts_closed S b hs hb) A hFit (U, V)
    (gdhIn_fit (kG S) n (U, V) hUV)

theorem keyIndSimHoleHypsT_of_shcr_closed {S : Setup}
    (hshcr : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
      ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (shcrYOK P) (shcrWire (kG S)) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total A.1.run (pk, sk)) :
    KeyIndSimHoleHypsT S where
  kernel_sim b w n hs hb A hFit :=
    { sig_kernel := fun pk hpk => kiTSig_kernelSim1_closed hs A hFit pk hpk
      gdh_kernel := fun U V hUV => kiTGdh_kernelSim1_closed hs hb A hFit U V hUV
      shcr_kernel := fun pk sk hps P hP => by
        rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
        exact hshcr b w n hs hb A hFit pk sk hps P hP }

theorem keyIndSigCHT_closed (S : Setup) :
    ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
      Arm1ChainHonest S b w n (kNio n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
        SigInHonest SigDdhAnsHonest (sigWire (kG S)) (canonKeyIndHeadlineRedsT S b w n).sig :=
  fun b _ n hs _ => let a := kiTSig_arm_closed S b hs
    arm1ChainHonest_of_leaves (keyIndTSigPhaseLeaves S b hs.1.1 n a.1 a.2.1)
      (keyIndTSigHonestLeaves S b hs.1.1 n a.1 a.2.2)

theorem keyIndGdhCHT_closed (S : Setup) :
    ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
      Arm1ChainHonest S b w n (kNio n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
        GdhInHonest SigDdhAnsHonest (gdhWire (kG S)) (canonKeyIndHeadlineRedsT S b w n).gdh :=
  fun b _ n hs hb => let a := kiTGdh_arm_closed S b hs hb
    arm1ChainHonest_of_leaves (keyIndTGdhPhaseLeaves S b hs.1.1 n a.1 a.2.1)
      (keyIndTGdhHonestLeaves S b hs.1.1 n a.1 a.2.2)

theorem canonKiSimCloseT_witness_regimeB_w192_n20_q30 :
    let S := pqCanonWitnessSetup; let b := pqCanonWitnessBudgetB; let w := 192; let n := 2 ^ 20
    ∃ (hs : UnboundedSide S b w n) (_ : KeyIndBudgetClamped b),
      Nonempty (KiTSigPhaseFacts S b hs.1.1 n sEnc kiAns) ∧
      Nonempty (KiTGdhPhaseFacts S b hs.1.1 n sEnc kiAns) := by
  dsimp only
  have hs : UnboundedSide pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 20) :=
    ⟨⟨by decide, by decide⟩, by decide, by decide, pqCanonWitnessSetup_fits32, by unfold RAMWidthOK; decide⟩
  exact ⟨hs, ⟨by decide, by decide⟩, ⟨kiTSig_phaseFacts_closed _ _ hs⟩,
    ⟨kiTGdh_phaseFacts_closed _ _ hs ⟨by decide, by decide⟩⟩⟩

end

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhClose
