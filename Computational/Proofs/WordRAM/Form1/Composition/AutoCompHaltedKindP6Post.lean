/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`haltedDrRecvTailC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
-- proof-setup: allow-public-import (`gsupp`, `wireEval`, `AnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (`LayoutOK` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Phase
-- proof-setup: allow-public-import (`kindQTot`, `kindReach` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
-- proof-setup: allow-public-import (`BhAnsWordWFSat`, `bhAnsBudgetTight` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
-- proof-setup: allow-public-import (consolidated P6Base definitions/theorems used in P6Post signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
-- proof-setup: allow-public-import (`haltedPureKindRedSat` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (consolidated V2Base signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
-- proof-setup: allow-public-import (`p6SmStep`, `KindStepDesSerOKG`, `KindStepFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
-- proof-setup: allow-public-import (`DrReceiveSemNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
-- proof-setup: allow-public-import (`KindGsInv` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
-- proof-setup: allow-public-import (`kindReachShp` in exported statements)
-- proof-setup: allow-public-import (`KindReach`, `compKindQueryCodecSpec17` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KSuppNF`, `p6SmStep` in exported statements)
-- proof-setup: allow-public-import (`stepCtx`, `haltedStepLocalSmGenC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Consolidated P6 Postcondition, GsInv, & HandlePostOK Closers (`AutoCompHaltedKindP6Post`)

Untrusted, proofs only (`std3`). Unified `kindHandle_ksuppNF` / `finishStart_ksuppNF` handle
walkers discharging `kindHandleShpNF`, `p6Handle_gsInvNF`, `kindHandleAnsShp_redsHalted`,
`kindHandlePostOK_of_ansShp`, `kindAnsOK`, and `kindStepDS_closed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post

open scoped BigOperators
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC
  haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedDlCore runLiftedIjCore smRecvTailTy
  wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedE liftE2EExpr mirrorClampedE sessHTy spkBodyArgTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
  (haltedPureKindRedSat_handle_gsupp_of_KSuppNF kindNatWidthOK_step)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KSuppNF.caseOpt_gen
  KSuppNF.ite_gen KSuppNF.sample_pure fsCtx kindHandleSemNF
  liftVal_unliftVal mirrorClampedE_pure mirrorClampedE_rest stCtx unliftVal)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  concreteCompileComp_okAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
  (active_finite_of_le_compKindAnsPred kindF0 kindF1 kindNatRC kindXS xb_step_kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrReceiveSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (get_wk5Ren get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drChSendStage_wire)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drTrSendStage_wire)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (FinishSpkBodyPostShp
  finishSpkBodyShp_sem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (finishStart_sem
  snocTrack_sem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (chArmGsTransWF
  crArmGsTransWF dlArmGsTransWF ijArmGsTransWF trArmGsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KSuppNF KSuppNF.bind
  KSuppNF.caseSum_pure KSuppNF.ret_pure)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.pair
  KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.appLiftC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.renComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepDesSerOKG
  KindStepFuel kindQh p6SmStep)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (appLiftPrep_inl_ans
  appLiftPrep_inr_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindReach_base kindΔ)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (KindAnsSemSm
  kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  KindReach.step_noop compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (finRetE_eval_fst
  p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsSem kindStepSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx
  finRetE inlRetE nInstOf prepE prepOutAT stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms
  stepOutT topE topT trackE_KESuppNF_true trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compHandle_dsStep_canon
  compNatFB compNatHB compNatTDI compNatTDS compNatTSS compNat_inOK compNat_layoutOK_kind
  compNat_sR_fits_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap)
open Computational.Proofs.WordRAM.Form1.KindFuel (stepFuel_le')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (GhostStT e2eSig smRT)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG kindWire modelRAMTime modelRAMTimeByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.SM (RecvResult)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow ShortAnsAt
  natToBits)
open _root_.ReductionDsl (B BV512 Comp Env Expr Ops PlainT Sig Ty Var atomicE2EOps atomicPureOps
  atomicSig e2eKeyIndTargetIface keyIndQT keyIndQdec keyIndRT keyIndRdec)
open _root_.SignalPqxdh (KeyIndResponse QueryBudget Setup)

/-! ## §1. Answer-Post Definitions & Codec Bridge (`kindAnsOK`) -/

section S_AnsOK

abbrev KindAnsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.sum (keyIndRT (ℓ := ℓ) (Pt := Pt)) (.opt .nat)) (atomicSmRT ℓ Pt)

/-- Arm-wise answer post of `Rk.handle` at output reach index `m`. -/
@[expose] def KindHandleAnsPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (qTot m : ℕ) :
    (KindAnsTy ℓ Pt).denote → Prop
  | .inl (.inl kr) => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr)).length ≤ 2 ^ 17
  | .inl (.inr idx?) => ∀ idx : ℕ, idx? = some idx → idx ≤ qTot
  | .inr a => (∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) ∧ KindAnsSemSm ℓ qTot m a

/-- Answer-shape half of `KindHandleAnsPost` (non-semantic conjuncts), arm-wise. -/
@[expose] def KindHandleAnsShpW (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (qTot : ℕ) :
    (KindAnsTy ℓ Pt).denote → Prop
  | .inl (.inl kr) => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr)).length ≤ 2 ^ 17
  | .inl (.inr idx?) => ∀ idx : ℕ, idx? = some idx → idx ≤ qTot
  | .inr a => ∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21

private theorem kindHandleAnsPost_of_shpW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {qTot m : ℕ}
    {a : (KindAnsTy ℓ Pt).denote} (hS : KindHandleAnsShpW ℓ qTot a)
    (hSm : ∀ a', a = .inr a' → KindAnsSemSm ℓ qTot m a') : KindHandleAnsPost ℓ qTot m a := by
  rcases a with (kr | idx?) | a'
  · exact hS
  · exact hS
  · exact ⟨hS, hSm a' rfl⟩

section Bridge

variable {Pt : Type} [BitCodec Pt]

private abbrev ShortAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  ShortAnsAt spec (fun _ => nAns) q a

private theorem shortAnsLe_add_inl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q} (h : ShortAnsLe S₁ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inl q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', S₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]; omega

private theorem shortAnsLe_add_inr {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q} (h : ShortAnsLe S₂ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inr q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]; omega

private theorem shortAnsLe_single {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsLe (Q →ₒ R) nAns q a := by
  unfold ShortAnsLe ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]; omega

private theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
      rw [natToBits]; simp only [List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      have ih := natToBits_length_le k ((m + 1) / 2) hdiv; omega

private theorem encode_nat_length_le_324 {m : ℕ} (hm : m < 2 ^ 161) :
    (BitCodec.encode m).length ≤ 324 := by
  rw [encode_nat_length]
  have h := natToBits_length_le 161 m hm; omega

private theorem encode_some_len {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a : Option α)).length = (BitCodec.encode a).length + 1 := by
  change (true :: BitCodec.encode a).length = _; simp

private theorem encode_plain_length {ℓ : ℕ} (m : Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  have h : ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have hb : (BitCodec.encode b).length = 8 := by change (List.ofFn _).length = 8; simp
        omega
  rw [h, m.toList_length]

private theorem width_facts {w : ℕ} (hWin : RAMWordWindow w) :
    2 ^ 32 ≤ 2 ^ (w - 32) ∧ 2 ^ (w - 32) ≤ 2 ^ 160 ∧ 2 ^ 33 ≤ 2 ^ (w - 31) := by
  obtain ⟨hw64, hw192⟩ := hWin
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem sm_lift {S : Setup} {ℓ cap : ℕ} (sid : ℕ)
    (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq)
    (hCap : cap ≤ bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩))
    (h : ShortAnsLe (SessG ℓ) cap smq r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩) r := by
  have hS' : (BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode smq).length + cap := h
  unfold ShortAnsAt
  change (true :: (BitCodec.encode sid ++
      BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
    (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length +
      bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩)
  simp only [List.length_cons, List.length_append]; omega

omit [BitCodec Pt] in
private theorem sm_none {S : Setup} {ℓ : ℕ} (w sid : ℕ) (smq : (SessG ℓ).Domain) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩)
        (ReductionDsl.smRdec (ℓ := ℓ) (Pt := Pt) (stT := ReductionDsl.GhostStT) id smq
          (none, (none, none))) ∧
      BhAnsWordWFSat w S ℓ (.inr ⟨sid, smq⟩)
        (ReductionDsl.smRdec (ℓ := ℓ) (Pt := Pt) (stT := ReductionDsl.GhostStT) id smq
          (none, (none, none))) := by
  have hfalse : ∀ n, 1 ≤ n → ([false] : List Bool).length ≤ n := fun _ hn => hn
  rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inl (shortAnsLe_single qTr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))), trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inr (shortAnsLe_single qCh (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))), trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qDl (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))))), fun _ _ _ h => by cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qIj (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))), fun _ _ _ h => by cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr
      (shortAnsLe_single qCr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))), fun _ h => by cases h⟩

private theorem bhAns_of_kindHandleAnsPost (S : Setup) (ℓ w qTot m : ℕ) (hWin : RAMWordWindow w)
    (hq : qTot + 2 < 2 ^ (w - 32)) (t : (BhG S ℓ).Domain) (r : (KindAnsTy ℓ Pt).denote)
    (hr : KindHandleAnsPost ℓ qTot m r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) := by
  obtain ⟨h1, h2, h3⟩ := width_facts hWin
  have hNoneResp : (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17 := by
    change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
    exact (encode_nat_length_le_324 (by norm_num)).trans (by norm_num)
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single kq ?_)), trivial⟩
    rcases r with (kr | idx?) | a
    · exact hr
    · exact hNoneResp
    · exact hNoneResp
  · rcases r with (kr | idx?) | a
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
    · have hidx : ∀ idx : ℕ, idx? = some idx → idx ≤ qTot := hr
      refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl ?_)), ?_⟩
      · change (BitCodec.encode idx?).length ≤ 2 ^ 17
        rcases idx? with _ | idx
        · change ([false] : List Bool).length ≤ _; simp
        · obtain ⟨idx', rfl⟩ : ∃ idx' : ℕ, idx' = idx := ⟨idx, rfl⟩
          have hi := hidx idx' rfl
          rw [encode_some_len]
          have := encode_nat_length_le_324 (m := idx') (by omega); omega
      · intro idx hidx'; change idx? = some idx at hidx'; have hi := hidx idx hidx'
        have hw2 : 2 ^ (w - 32) ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
  · rcases r with (kr | idx?) | a
    · exact sm_none (Pt := Pt) w sid smq
    · exact sm_none (Pt := Pt) w sid smq
    · obtain ⟨hsat, hsem⟩ := hr
      have hwL : (BitCodec.encode a.1).length ≤ 18 * ℓ + 2 ^ 26 := by
        rcases a with ⟨_ | c, _⟩
        · change ([false] : List Bool).length ≤ _; simp
        · have hc := hsat c rfl
          rw [encode_some_len]
          change (aEnc ℓ Pt (.bytes 32) c).length + 1 ≤ _
          rw [aEnc_bytes_length ℓ Pt 32 c]; omega
      have hrr : (BitCodec.encode (a.2.1.map ReductionDsl.recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
          ∀ t i mm, a.2.1.map ReductionDsl.recvResultDec = some (RecvResult.accepted t i mm) →
            t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31) := by
        rcases a with ⟨_, _ | (u | ⟨t, i, mm⟩), _⟩
        · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
        · exact ⟨by change ([true, false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
        · have ht0 := (hsem.1 t i mm rfl).1
          have hi0 := (hsem.1 t i mm rfl).2
          obtain ⟨t', rfl⟩ : ∃ t' : ℕ, t' = t := ⟨t, rfl⟩
          obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i' = i := ⟨i, rfl⟩
          have ht : t' ≤ qTot + 1 := ht0
          have hi : i' ≤ 2 ^ 32 := hi0
          refine ⟨?_, fun t2 i2 m2 hEq => by
            injection hEq with hEq'; cases hEq'; exact ⟨by omega, by omega⟩⟩
          change (BitCodec.encode (some (RecvResult.accepted t' i' mm))).length ≤ _
          rw [encode_some_len]
          have hrV : (BitCodec.encode (RecvResult.accepted t' i' mm)).length =
              (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode mm))).length := rfl
          rw [hrV]; simp only [List.length_cons, List.length_append]
          have htB := encode_nat_length_le_324 (m := t') (by omega)
          have hiB := encode_nat_length_le_324 (m := i') (by omega)
          have hmB : (BitCodec.encode mm).length ≤ 8 * ℓ + 1 := by
            cases mm with
            | none => change ([false] : List Bool).length ≤ _; simp
            | some mv => rw [encode_some_len, encode_plain_length]
          omega
      have hst : (BitCodec.encode (a.2.2.map id)).length ≤ 18 * ℓ + 2 ^ 26 ∧
          ∀ g, a.2.2.map id = some g →
            g.epoch < 2 ^ (w - 32) ∧ g.chainEpochs.length < 2 ^ (w - 32) ∧
              ∀ e ∈ g.chainEpochs, e < 2 ^ (w - 32) := by
        rcases a with ⟨_, _, _ | g⟩
        · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ h => by cases h⟩
        · have hg := hsem.2 g rfl
          have hep : g.epoch ≤ qTot - m := hg.2.1
          have hce : ∀ e ∈ g.chainEpochs, e ≤ qTot - m := hg.2.2.1
          have hlen : g.chainEpochs.length ≤ 5 := hg.2.2.2.1
          have henc : (BitCodec.encode g).length ≤ 2 ^ 25 := hg.2.2.2.2
          refine ⟨?_, fun g' hEq => by
            obtain rfl : g = g' := Option.some.inj hEq
            exact ⟨by omega, by omega, fun e he => by have := hce e he; omega⟩⟩
          change (BitCodec.encode (some g)).length ≤ _
          rw [encode_some_len]
          have : (2 : ℕ) ^ 25 + 1 ≤ 2 ^ 26 := by norm_num
          omega
      rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inl (shortAnsLe_single qTr hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inr (shortAnsLe_single qCh hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qDl hrr.1)))), hrr.2⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qIj hrr.1))), hrr.2⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr (shortAnsLe_single qCr hst.1)), hst.2⟩

end Bridge

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- **`hAns` of the kind step** (canonical form). -/
@[expose] def KindAnsOK : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  ∀ m s t, m < kindQTot b qStart qs → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)

/-- **`hHandle` form** consumed by `kindAnsOK`. -/
@[expose] def KindHandlePostOK : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  ∀ m s t, m < kindQTot b qStart qs → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
      KindHandleAnsPost ℓ (kindQTot b qStart qs) m v.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`KindAnsOK` from `KindHandlePostOK` and `RAMWidthOK`.** -/
theorem kindAnsOK
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hH : KindHandlePostOK S ℓ MP qep w n hWin b qStart qs qcs) :
    KindAnsOK S ℓ MP qep w n hWin b qStart qs qcs := by
  have hq := qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  intro m s t hm hs ht v hv
  exact bhAns_of_kindHandleAnsPost S ℓ w (kindQTot b qStart qs) m hWin hq t v.1
    (hH m s t hm hs ht v hv)

end Wide

end S_AnsOK

/-! ## §2. Unified `kindHandle_ksuppNF` & `finishStart_ksuppNF` Combinators -/

section UnifiedWalkers

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

omit [Inhabited Pt] [Zero Pt] in
/-- Unified `KSuppNF` walker over the 3-arm `kindHandleHalted` AST (`ki` / `fs` / `sm`). -/
private theorem kindHandle_ksuppNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack
      MP.sp.C.F _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT TrackInv)
    (bOn bH : QueryBudget) (qStart qDR qep : ℕ)
    (P : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (R : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R).denote ×
      ((drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) → Prop)
    (hKiMir : ∀ {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
      (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
        .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)),
      P (ρ.get (.succ (.succ (.succ .zero)))) →
      Qh (.inl (.inl (ρ.get (.succ .zero)))) →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ cap →
      R (.inl (.inl (ρ.get .zero)),
        ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn (.fst .v3) .v1 .v0).eval ρ,
         (ρ.get (.succ (.succ (.succ .zero)))).2)))
    (hKiNoop : ∀ s, P s → R (.inl (.inl (.inl ())), s))
    (hFsNoop : ∀ s, P s → R (.inl (.inr none), s))
    (hFs : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => P (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => R (.inl (.inr y.1), y.2)))
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => P (ρ.get (.succ .zero)) ∧ Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => R (.inr y.1, y.2))) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => P (ρ.get .zero) ∧ Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => R y) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, ρ⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨hP, hQ⟩, hq⟩, hqL⟩, hkr⟩ := hp
          have hq' : q = Sum.inl qL := hq; have hqL' : qL = Sum.inl kq := hqL
          have hQ' : Qh q := hQ; rw [hq', hqL'] at hQ'
          exact hKiMir (.cons kr (.cons kq (.cons qL (.cons σH (.cons q ρ))))) hP hQ' hkr
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ hp
        rcases ρ with _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        exact hKiNoop σH hp.1.1.1
    · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat)
          (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) => R (.inl (.inr y.1), y.2)) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, _⟩; exact hp.2)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) => P y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨σH, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1.1.1) ?_
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · exact KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨pr, _⟩; exact hFsNoop pr.1 hp.2
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd
            (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ hy => hy) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (hFs _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, _⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2, hp.1.2, hp.1.1.2⟩
        · exact KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨pr, _⟩⟩⟩; exact hFsNoop pr.1 hp.1.2
  · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt)
        (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) => R (.inr y.1, y.2))
      ((hStep _).conseq ?_ fun _ _ _ h => h)
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨y, _⟩; exact hp.2)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    obtain ⟨⟨hP, hQ⟩, hq⟩ := hp
    have hq' : q = Sum.inr qR := hq; have hQ' : Qh q := hQ; rw [hq'] at hQ'
    exact ⟨hP, hQ'⟩

omit [Inhabited Pt] [Zero Pt] in
/-- **`kindHandleShpNF`**: fits-free NF shape triple of the whole halted handle. -/
theorem kindHandleShpNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack
      MP.sp.C.F _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT TrackInv)
    (nIO : ℕ) (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hcap : cap ≤ 2 ^ 17)
    (hQki : ∀ kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote, Qh (Sum.inl (Sum.inl kq)) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ nIO)
    (hMir : ∀ {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
      (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
        .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)),
      m < qTot →
      KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ nIO →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ 2 ^ 17 →
      KindReach S ℓ nIO b qStart qTot m
        ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn (.fst .v3) .v1 .v0).eval ρ,
         (ρ.get (.succ (.succ (.succ .zero)))).2))
    (hFinShp : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2))
    (hStepShp : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) := by
  have hnoop : ∀ s, m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) s →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s := fun s ⟨_, hR⟩ =>
    ((kindReach_iff S ℓ nIO b qStart qTot m s).1 (KindReach.step_noop hR (Nat.le_succ m))).1
  refine (kindHandle_ksuppNF (cap := cap) smStep bOn bH qStart qDR qep
    (fun s => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) s) Qh
    (fun y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)
    (fun ρ ⟨hm, hR⟩ hQ hkr => ((kindReach_iff S ℓ nIO b qStart qTot m _).1
      (hMir ρ hm hR (hQki _ hQ) (le_trans hkr hcap))).1)
    hnoop hnoop
    (fun Γ' => (hFinShp Γ').conseq (fun _ ⟨⟨hm, hR⟩, h1, h2⟩ => ⟨hm, hR, h1, h2⟩) (fun _ _ _ h => h))
    (fun Γ' => (hStepShp Γ').conseq (fun _ ⟨⟨hm, hR⟩, hQ⟩ => ⟨hm, hR, hQ⟩) (fun _ _ _ h => h))).conseq
    (fun _ ⟨hm, hR, hQ⟩ => ⟨⟨hm, hR⟩, hQ⟩) (fun _ _ _ h => h)

end UnifiedWalkers

/-! ## §3. `finishStart` Index & `KindGsInv` Preservation (`p6Handle_gsInvNF`) -/

section S_GsAndFinIdx

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

private theorem foldr_set_mem {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if p acc.1 then val else x) :: acc.2)) (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons, List.mem_cons] at h
      rcases h with h | h
      · split at h
        · exact Or.inl h
        · subst h; exact Or.inr List.mem_cons_self
      · rcases foldr_set_mem p val xs h with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hm)

private theorem localListSetE_eval_mem {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ (listSetE K lE iE valE).eval ρ) : y = valE.eval ρ ∨ y ∈ lE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get] at hy
  rcases foldr_set_mem (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (valE.eval ρ)
      ((lE.eval ρ).take K) hy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take h)

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr h
  · exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
private theorem appLiftPrep_inl_insts (ops : HaltedDrStepOps ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))) (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.1 = (argE.eval ρ).1.2.2.2.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]; generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr _ => rw [hr] at h; cases h
  | inl p =>
      rw [hr] at h; have hp : liftVal (Pt := Pt) p = pa := Sum.inl.inj h; subst hp
      have hinsts : p.2.2.2.2.1 = x.1.2.2.2.1 := by
        unfold prepLocalSmE2EE at hr
        rcases ite_inv hr with hr | hr; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        rcases caseOpt_inv hr with hr | ⟨_, -, hr⟩; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        rcases caseOpt_inv hr with hr | ⟨_, -, hr⟩; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        rcases ite_inv hr with hr | hr; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        rcases caseOpt_inv hr with hr | ⟨_, -, hr⟩; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        rcases caseOpt_inv hr with hr | ⟨_, -, hr⟩; · exact congrArg (fun q => q.2.2.2.2.1) (Sum.inl.inj hr).symm
        exact (Sum.inr_ne_inl hr).elim
      obtain ⟨_, _, _, _, _, _, _⟩ := p
      obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := x
      exact congrArg (List.map (liftVal (Pt := Pt))) hinsts

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
private theorem appLiftFinish_insts (ops : HaltedDrStepOps ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ))) (ρ : Env Γ) :
    ∀ da ∈ ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.1,
      da.2.2.2.2.2 = some (argE.eval ρ).2.2.2.2.2 ∨ da ∈ (argE.eval ρ).1.2.2.2.1 := by
  have hx := (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hmem : ∀ d' ∈ ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) qStart).eval (.cons x .nil)).2.2.2.1,
      d'.2.2.2.2.2 = some x.2.2.2.2.2 ∨ d' ∈ x.1.2.2.2.1 := fun d' hd' => by
    unfold finishLocalSmE2EE at hd'
    dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hd'
    rcases localListSetE_eval_mem qStart _ _ _ _ hd' with rfl | hmem
    · left; rfl
    · right; exact hmem
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) qStart).eval (.cons x .nil) = s' at hmem ⊢
  obtain ⟨_, _, _, insts, _, _⟩ := s'
  obtain ⟨⟨_, _, _, _, _, _⟩, _, _, _, _, _⟩ := x
  intro da hda
  rcases List.mem_map.1 hda with ⟨d', hd', rfl⟩
  rcases hmem d' hd' with hgs | hin
  · left; obtain ⟨_, _, _, _, _, _⟩ := d'; dsimp only at hgs; subst hgs; rfl
  · right; exact List.mem_map_of_mem hin

omit [Inhabited Pt] [Zero Pt] in
private theorem finishStart_ksuppNF (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (P : Env (fsCtx S ℓ Pt Γ') → Prop)
    (BPost : (drvTy S ℓ Pt).denote → (Ty.prod (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.opt (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)))).denote → Prop)
    (hBody : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
      (liftE2EExpr (Pt := Pt) (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P)
        (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
      (fun ρ y => BPost (envHd ρ).2.1 y))
    (Out : (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote → Prop)
    (hNone : ∀ ρ r, P ρ → BPost (ρ.get (.succ (.succ (.succ (.succ .zero))))).1.1 r →
      Out (none, (r.1.2, (ρ.get (.succ (.succ (.succ (.succ .zero))))).1.2)))
    (hSome : ∀ ρ r i ss', P ρ → BPost (ρ.get (.succ (.succ (.succ (.succ .zero))))).1.1 r →
      r.1.1 = some i → Out (some i, (r.1.2, ss'))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ') P
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Out y) := by
  unfold finishStartSpkHaltedClampedE
  refine CompRegimeKindSupp.KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  refine CompRegimeKindSupp.KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) r => BPost (envHd ρ').1 r) ?_ ?_
  · refine CompRegimeKindV2Core.KESuppNF.liftLet1E
      (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1) (Q := fun _ => True)
      (KESuppNF.of_qFree rfl fun ρ' _ => by cases ρ'; rfl) hBody (fun _ _ _ _ => trivial)
      fun ρ' x y _ hx hy => by have hy' : BPost x.2.1 y := hy; rwa [hx] at hy'
  refine CompRegimeKindSupp.KESuppNF.caseOpt
    (Re := fun (ρ'' : Env (Ty.prod (Ty.prod _ _) _ :: _)) o => o = (envHd ρ'').1.1)
    (KESuppNF.of_qFree rfl fun ρ'' _ => by cases ρ''; rfl) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ'' h => ?_
    rcases ρ'' with _ | ⟨r, _ | ⟨s, ρ⟩⟩
    obtain ⟨⟨⟨hP, hs⟩, hr⟩, -⟩ := h
    have hs' : s = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 := hs; subst hs'
    exact hNone ρ r hP hr
  refine CompRegimeKindSupp.KESuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ3 h => ?_
    rcases ρ3 with _ | ⟨i, _ | ⟨r, _ | ⟨s, ρ⟩⟩⟩
    obtain ⟨⟨⟨⟨hP, hs⟩, hr⟩, hi⟩, -⟩ := h
    have hs' : s = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 := hs; subst hs'
    exact hSome ρ r i _ hP hr (show r.1.1 = some i from hi.symm)
  · refine KESuppNF.pair (Ra := fun (ρ4 : Env (_ :: _ :: _ :: _ :: _)) o => o = some (ρ4.get (.succ .zero)))
      (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: _ :: _)) (y : (Ty.prod _ _).denote) =>
        y.1 = (ρ4.get (.succ (.succ .zero))).1.2)
      (KESuppNF.of_qFree rfl fun _ _ => rfl)
      (KESuppNF.pair (Rb := fun _ _ => True)
        (KESuppNF.of_qFree (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: _ :: _)) d =>
          d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
        (fun _ _ _ _ => trivial) fun _ _ _ _ h1 _ => h1) ?_
    intro ρ4
    rcases ρ4 with _ | ⟨_, _ | ⟨i, _ | ⟨r, _ | ⟨s, ρ⟩⟩⟩⟩
    rintro x ⟨y₁, y₂⟩ ⟨⟨⟨⟨hP, hs⟩, hr⟩, hi⟩, -⟩ hx hy₁
    have hs' : s = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 := hs; subst hs'
    change x = some i at hx; change y₁ = r.1.2 at hy₁; subst hx hy₁
    exact hSome ρ r i y₂ hP hr (show r.1.1 = some i from hi.symm)

omit [Inhabited Pt] [Zero Pt] in
private theorem finishStartSpkGenIdx_sem (hWin : RAMWordWindow w) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (.opt .bool))
    (σE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.keyIndRT
            (CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ))))))
    (hq : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (_root_.SignalPqxdh.keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)) = true) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE qS nP nB nO nS
          bModeE σE argsE))
      (fun ρ y => ∀ i : ℕ, y.1 = some i →
        i = ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length) := by
  refine CompRegimeKindSupp.KESuppNF.letE
    (Ra := fun ρ p => p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ)
    (KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine CompRegimeKindSupp.KESuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h) ?_
  refine CompRegimeKindSupp.KESuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h) ?_
  refine KESuppNF.of_qFree rfl fun ρ hP => by
    match ρ, hP with
    | .cons _ (.cons _ (.cons p ρ')), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
      change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa; intro i h; cases h; rfl

omit [Inhabited Pt] [Zero Pt] in
private theorem kindFin_idxNF (hWin : RAMWordWindow w) (nIO : ℕ) (b bOn : QueryBudget)
    (qStart qTot m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => ∀ idx : ℕ, y.1 = some idx → idx ≤ qTot) := by
  have hBody : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
      (liftE2EExpr (Pt := Pt) (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P)
        (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
      (fun ρ y => ∀ i : ℕ, y.1.1 = some i → i = (envHd ρ).2.1.2.2.2.1.length) := by
    unfold finishSpkWithPqrClampedBodyE
    refine CompRegimeKindSupp.KESuppNF.pair (Rb := fun _ _ => True)
      (finishStartSpkGenIdx_sem (S := S) (MP := MP) (cap := cap) (Γ := [_]) hWin _ _ _ _ _
        _ _ _ rfl) (fun _ _ _ _ => trivial) fun ρ _ _ _ hx _ => by
      match ρ with | .cons _ .nil => exact hx
  exact finishStart_ksuppNF hWin bOn qStart _
    (fun d r => ∀ i : ℕ, r.1.1 = some i → i = d.2.2.2.1.length) hBody
    (fun y => ∀ idx : ℕ, y.1 = some idx → idx ≤ qTot)
    (fun _ _ _ _ _ h => nomatch h)
    (fun ρ r i _ hP hr hi idx hidx => by
      obtain rfl := Option.some.inj hidx
      have hm := hP.1
      obtain ⟨-, ⟨-, -, -, ⟨hIl, -⟩, -⟩, -⟩ := hP.2.1
      have hlen : i = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1.1.2.2.2.1.length := hr i hi
      have hle := hIl.trans (Nat.min_le_right _ _)
      rw [hlen]; exact hle.trans (by omega))

private theorem finishStart_gsInv (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ)
    (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => KindGsInv S ℓ (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindGsInv S ℓ y.2) := by
  have hPres : ∀ (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) (d' : (drvTy S ℓ Pt).denote)
      (ss' : List (sessHTy ℓ Pt).denote),
      KindGsInv S ℓ s → FinishSpkBodyPostShp S ℓ Pt 0 (min qStart (min bOn.q_total S.N_send_tot))
        s.1 d' → KindGsInv S ℓ (d', ss') := fun s d' ss' hI hd => by
    rcases hd with rfl | ⟨_, _, rfl, -, -, hx⟩
    · exact hI
    · intro d hd gs hgs
      rcases mem_take_snoc hd with hd | rfl
      · exact hI d hd gs hgs
      · have h0 := (hx gs hgs).2.2
        intro r hr; rw [h0] at hr; exact absurd hr List.not_mem_nil
  exact finishStart_ksuppNF hWin bOn qStart _
    (fun d r => FinishSpkBodyPostShp S ℓ Pt 0 (min qStart (min bOn.q_total S.N_send_tot)) d r.1.2)
    (finishSpkBodyShp_sem (S := S) (MP := MP) (cap := cap) hWin (epMax := 0) (Nat.zero_le _) bOn qStart)
    (fun y => KindGsInv S ℓ y.2)
    (fun ρ r hP hr => hPres _ r.1.2 _ hP hr)
    (fun ρ r _ ss' hP hr _ => hPres _ r.1.2 ss' hP hr)

omit [Inhabited Pt] [Zero Pt] in
private theorem recvTailGsTransWF (hWin : RAMWordWindow w) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)}
    (hGs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ y => GsTransWF ℓ y)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  have h0 : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (.ret (.pair (.pair gsE shE) tailE))
      (fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote) =>
        GsTransWF ℓ x.1.1) :=
    KSuppNF.ret (KESuppNF.pair
      (KESuppNF.pair hGs (fun _ _ _ _ => trivial)
        (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) => GsTransWF ℓ x.1)
        fun _ _ _ _ h _ => h)
      (fun _ _ _ _ => trivial)
      (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote) =>
        GsTransWF ℓ x.1.1)
      fun _ _ _ _ h _ => h)
  unfold haltedDrRecvTailC
  refine KSuppNF.bind h0 ?_
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_ ?_
  · refine dlArmGsTransWF (hWin := hWin) q _ (KESuppNF.of_qFree rfl fun ρ h => by
      match ρ, h with | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx)
  · refine KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine ijArmGsTransWF (hWin := hWin) q qep _ (KESuppNF.of_qFree rfl fun ρ h => by
        match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx)
    · refine crArmGsTransWF (hWin := hWin) q _ (KESuppNF.of_qFree rfl fun ρ h => by
        match ρ, h with | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx)

omit [Inhabited Pt] [Zero Pt] in
private theorem stepGenC_gsInv (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qStart qInst qep : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qStart qInst qep
        (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindGsInv S ℓ y.2) := by
  have hArm : ∀ (ρ4 : Env (armCtx S ℓ Pt Γ')),
      StepArmPre (MP := MP) P (fun _ _ => True) b qStart ρ4 →
      GsTransWF ℓ (envHd (envTl ρ4)).1 := fun ρ4 h4 => by
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hPρ, htop, hpo, hinr, -⟩ := (stepArmPre_cons P _ b qStart sh act po top ρ).1 h4
    rw [hinr] at hpo
    have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
        (ρ.get (.succ .zero)).1 := by change top.1.1 = _; rw [htop]; rfl
    obtain ⟨hmem, hg⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ (.cons top ρ) act hpo.symm
    rw [hs] at hmem; exact hP ρ hPρ _ hmem act.1 hg
  refine stepGenC_KSuppNF_of_arms (MP := MP) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
    b qStart qInst qep P (fun _ y => KindGsInv S ℓ y.2) (fun _ _ => True)
    (fun _ y => GsTransWF ℓ y.2.1) ?_ (trackE_KESuppNF_true b qStart _) ?_ ?_ ?_ ?_
  · intro ans po top ρ hPρ htop hpo hinl
    rw [hinl] at hpo
    have hdr := appLiftPrep_inl_insts (stOps ℓ MP) (nInstOf S b qStart) _ _ _
      (.cons top ρ) ans hpo.symm
    have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
    have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
        (ρ.get (.succ .zero)).1 := by change top.1.1 = _; rw [htop1]
    rw [harg] at hdr
    intro d hd gs hgs; change d ∈ ans.2.2.2.2.1 at hd; rw [hdr] at hd
    exact hP ρ hPρ d hd gs hgs
  · refine trArmGsTransWF (hWin := hWin) qInst (min qep (qInst + 4)) .v0
      (KESuppNF.of_qFree rfl fun ρ5 h => by
        match ρ5, h with | .cons _ (.cons sh (.cons act ρ2)), h => exact hArm (.cons sh (.cons act ρ2)) h.1)
  · refine chArmGsTransWF (hWin := hWin) qInst (min qep (qInst + 4)) .v0
      (KESuppNF.of_qFree rfl fun ρ6 h => by
        match ρ6, h with | .cons _ (.cons _ (.cons sh (.cons act ρ2))), h => exact hArm (.cons sh (.cons act ρ2)) h.1.1)
  · exact recvTailGsTransWF (hWin := hWin) qInst (min qep (qInst + 4))
      (KESuppNF.of_qFree rfl fun ρ6 h => by
        match ρ6, h with | .cons _ (.cons _ (.cons sh (.cons act ρ2))), h => exact hArm (.cons sh (.cons act ρ2)) h.1.1)
  · intro y ρ4 h4 hgs'
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hPρ, htop, -, -, -⟩ := (stepArmPre_cons P _ b qStart sh act po top ρ).1 h4
    have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
    have hdr := appLiftFinish_insts (stOps ℓ MP) (nInstOf S b qStart)
      (.pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2)) (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0)))))))
      (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
    intro da hda gs hgs_mem
    rcases hdr da hda with hnew | hold
    · change da.2.2.2.2.2 = some y.2.1 at hnew; rw [hnew] at hgs_mem; cases hgs_mem; exact hgs'
    · change da ∈ top.1.1.2.2.2.1 at hold; rw [htop1] at hold; exact hP ρ hPρ da hold gs hgs_mem

/-- **Source handle NF triple**: `(redsHalted …).kindRed.handle` preserves `KindGsInv`. -/
theorem p6Handle_gsInvNF {Pt : Type} [Zero Pt] [BitCodec Pt]
    [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {w : ℕ} (hWin : RAMWordWindow w)
    (cap qep : ℕ) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) cap)
      (fun ρ => True ∧ KindGsInv S ℓ (ρ.get .zero) ∧ True)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart qDR qInst).kindRed.handle
      (fun _ y => KindGsInv S ℓ y.2) := by
  refine (kindHandle_ksuppNF (cap := cap) (p6SmStep S ℓ MP) (onlineClampedBudget b)
    (onlineClampedBudget b) qStart qInst qep (KindGsInv S ℓ) (fun _ => True)
    (fun y => KindGsInv S ℓ y.2)
    (fun ρ hG _ _ => by
      have hrest := mirrorClampedE_rest (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)
        (onlineClampedBudget b) (.fst .v3) .v1 .v0 ρ
      intro d hd gs hgs
      change d ∈ ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
        (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
        (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
        (onlineClampedBudget b) (.fst .v3) .v1 .v0).eval ρ).2.2.2.1 at hd
      rw [hrest] at hd; exact hG d hd gs hgs)
    (fun _ h => h) (fun _ h => h)
    (fun Γ' => (finishStart_gsInv (cap := cap) hWin (onlineClampedBudget b) qStart Γ').conseq
      (fun _ ⟨hG, _, _⟩ => hG) (fun _ _ _ h => h))
    (fun Γ' => by
      rw [p6SmStep_stepC_eq]
      exact stepGenC_gsInv (cap := cap) hWin (onlineClampedBudget b) qStart qInst qep _
        (fun _ h => h.1))).conseq (fun _ ⟨_, hG, _⟩ => ⟨hG, trivial⟩) (fun _ _ _ h => h)

end S_GsAndFinIdx

/-! ## §4. Step Wire Bounds & `kindHandleAnsShp_redsHalted` / `kindHandlePostOK_of_ansShp` / `kindStepDS_closed` -/

section S_StepWireAndClose

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

omit [Inhabited Pt] [Zero Pt] in
private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

omit [Inhabited Pt] [Zero Pt] in
private theorem finishHaltedSendBody_wire {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → ∀ v, (envHd ρ).1 = some v → v.2.1.length ≤ 2 * ℓ + 130000) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δctx))
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  have hNoneRet : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ → Prop}
      {e2 : Expr (KO ℓ MP) Γ (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))},
      KSuppNF S ℓ MP w hw A P'
        (.ret (.pair (.pair .none (.pair .none .none) : Expr (KO ℓ MP) Γ (atomicSmRT ℓ Pt)) e2))
        (fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) =>
          ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := fun {_ _ _} =>
    KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True)
      (KESuppNF.of_qFree rfl (R := fun _ (v : (atomicSmRT ℓ Pt).denote) =>
        ∀ c, v.1 = some c → c.length ≤ 2 * ℓ + 130000) fun _ _ _ hc => by cases hc)
      (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) hNoneRet ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) hNoneRet ?_
  refine KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True)
    (KESuppNF.of_qFree rfl (R := fun _ (v : (atomicSmRT ℓ Pt).denote) =>
      ∀ c, v.1 = some c → c.length ≤ 2 * ℓ + 130000) fun ρ hp c hc => by
        rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩; cases hc
        exact hPre (.cons x ρ) hp.1.1.1 v hp.1.1.2.symm)
    (fun _ _ _ _ => trivial) fun _ _ _ _ hx _ => hx)

private theorem trArmC_wire (hWin : RAMWordWindow w) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  change KSuppNF S ℓ MP w (hwPos hWin) _ Pre (haltedDrTrArmC _ rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrTrArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drTrSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2))
    (finishHaltedSendBody_wire q fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)

private theorem chArmC_wire (hWin : RAMWordWindow w) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  change KSuppNF S ℓ MP w (hwPos hWin) _ Pre (haltedDrChArmC _ rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrChArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drChSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2))
    (finishHaltedSendBody_wire q fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)

omit [Inhabited Pt] [Zero Pt] in
private theorem recvTailC_wire_none {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => y.1.1 = none) := by
  have hB : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P' : Env Γ' → Prop}
      {R' : Env Γ' → b.denote → Prop} {c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ' a}
      {k : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ') b},
      KSuppNF S ℓ MP w hw A (fun ρ => P' (envTl ρ) ∧ True) k (fun ρ y => R' (envTl ρ) y) →
      KSuppNF S ℓ MP w hw A P' (.bind c k) R' := fun hk =>
    KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) hk
  have hDl : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop}
      (gsE' : Expr (KO ℓ MP) Γ' (gsAtomicTy ℓ Pt)) (shE' : Expr (KO ℓ MP) Γ' (sessHTy ℓ Pt))
      (argE' : Expr (KO ℓ MP) Γ' (.prod .bool (B 32))),
      KSuppNF S ℓ MP w hw A P' (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE' shE' argE')
        (fun _ y => y.1.1 = none) := fun gsE' shE' argE' => by
    unfold haltedDrDlArmC; apply hB; apply hB
    refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none) ?_ (KSuppNF.ret (KESuppNF.pair
      (Ra := fun _ (a : (atomicSmRT ℓ Pt).denote) => a.1 = none) (Rb := fun _ _ => True)
      (KESuppNF.of_qFree rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
      (fun _ _ _ _ => trivial) fun _ _ _ _ h1 _ => h1))
    unfold runLiftedDlCore; apply hB; apply hB; apply hB; apply hB; apply hB; apply hB
    have hDlCore : KSuppNF S ℓ MP w hw A
        (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
        (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
          (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
        (fun _ y => y.1.1 = none) := by
      simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]; apply hB
      refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
      refine KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
      apply hB; apply hB
      exact KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) (KESuppNF.of_qFree rfl fun _ _ => rfl)
    refine KSuppNF.renComp wk5Ren hDlCore fun ρ' _ => by
      rcases ρ' with _ | ⟨d, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩
      exact ⟨_, trivial, get_wk5Ren d r2 r1 a2 a1 _, fun _ hy => hy⟩
  have hIj : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop}
      (gsE' : Expr (KO ℓ MP) Γ' (gsAtomicTy ℓ Pt)) (shE' : Expr (KO ℓ MP) Γ' (sessHTy ℓ Pt))
      (argE' : Expr (KO ℓ MP) Γ' (.prod .bool (B 32))),
      KSuppNF S ℓ MP w hw A P' (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE' shE' argE')
        (fun _ y => y.1.1 = none) := fun gsE' shE' argE' => by
    unfold haltedDrIjArmC; apply hB
    refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none) ?_
      (KESuppNF.of_qFree rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    unfold runLiftedIjCore; apply hB; apply hB; apply hB; apply hB; apply hB; apply hB; apply hB
    have hIjCore : KSuppNF S ℓ MP w hw A
        (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
        (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
          (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
        (fun _ y => y.1.1 = none) := by
      simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]; apply hB
      refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
      apply hB; apply hB
      refine KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
      refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
      exact KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) (KESuppNF.of_qFree rfl fun _ _ => rfl)
    refine KSuppNF.renComp wk6Ren hIjCore fun ρ' _ => by
      rcases ρ' with _ | ⟨b, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩⟩
      exact ⟨_, trivial, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩
  have hCr : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop}
      (gsE' : Expr (KO ℓ MP) Γ' (gsAtomicTy ℓ Pt)) (shE' : Expr (KO ℓ MP) Γ' (sessHTy ℓ Pt))
      (argE' : Expr (KO ℓ MP) Γ' .bool),
      KSuppNF S ℓ MP w hw A P' (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE' shE' argE')
        (fun _ y => y.1.1 = none) := fun gsE' shE' argE' => by
    unfold haltedDrCrArmC; apply hB
    refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) => y.1.1 = none) ?_
      (KESuppNF.of_qFree rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    unfold runLiftedCrCore; apply hB; apply hB; apply hB; apply hB; apply hB; apply hB; apply hB
    have hCrCore : KSuppNF S ℓ MP w hw A
        (fun _ : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
        (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
          (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
        (fun _ y => y.1.1 = none) := by
      simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]; apply hB
      exact KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
        (KESuppNF.of_qFree rfl fun _ _ => rfl) (KESuppNF.of_qFree rfl fun _ _ => rfl)
    refine KSuppNF.renComp wk6Ren hCrCore fun ρ' _ => by
      rcases ρ' with _ | ⟨b, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩⟩
      exact ⟨_, trivial, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩
  change KSuppNF S ℓ MP w hw A P (haltedDrRecvTailC _ rfl q qep gsE shE tailE) _
  unfold haltedDrRecvTailC; apply hB
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) (hDl _ _ _)
    (KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) (hIj _ _ _) (hCr _ _ _))

section CloseP6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **Shape half on the source handle**, moved onto `(redsHalted …).kindRed.handle` at `qcs.A`. -/
theorem kindHandleAnsShp_redsHalted
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)) :
    ∀ m, KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get .zero) ∧
        kindQh S ℓ qep w n (ρ.get (.succ .zero)))
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle
      (fun _ y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1) := by
  rw [hA17]; intro m
  have hNoneResp : (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (.inl ()))).length ≤ 2 ^ 17 := by
    change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17; rw [encode_nat_length]; simp [natToBits]
  have hStepWire : ∀ Γ', KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)) (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => (m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get (.succ .zero))) ∧ kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart
        (Finset.sup (Finset.range qStart) qs) qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) := fun Γ' => by
    rw [p6SmStep_stepC_eq]
    have h130 : 2 * ℓ + 130000 ≤ 2 * ℓ + 2 ^ 21 := Nat.add_le_add_left (by decide) (2 * ℓ)
    refine stepGenC_KSuppNF_of_arms (MP := mpArgsOfBundle MP) (hw := hwPos hWin)
      (A := compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
      (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep _
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) (fun _ _ => True)
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) ?_
      (trackE_KESuppNF_true (onlineClampedBudget b) qStart _) ?_ ?_ ?_ ?_
    · intro ans po top ρ _ _ hpo hinl c hc
      rw [hinl] at hpo
      have h1 := appLiftPrep_inl_ans (stOps ℓ (mpArgsOfBundle MP)) _ _ _ _ _ ans hpo.symm
      change ans.1.1 = some c at hc; rw [h1] at hc; cases hc
    · exact (trArmC_wire hWin _ _ (.fst .v2) .v1 .v0).conseq (fun _ h => h)
        fun _ _ _ hy c hc => (hy c hc).trans h130
    · exact (chArmC_wire hWin _ _ (.fst .v3) .v2 .v0).conseq (fun _ h => h)
        fun _ _ _ hy c hc => (hy c hc).trans h130
    · exact (recvTailC_wire_none _ _ (.fst .v3) .v2 .v0).conseq (fun _ h => h)
        fun _ _ _ hy _ hc => by rw [hy] at hc; cases hc
    · intro y ρ4 _ hQA c hc; rw [finRetE_eval_fst] at hc; exact hQA c hc
  refine (kindHandle_ksuppNF (cap := 2 ^ 17) (p6SmStep S ℓ MP) (onlineClampedBudget b)
    (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
    (fun s => m < kindQTot b qStart qs ∧
      KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1) s)
    (kindQh S ℓ qep w n) (fun y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1)
    (fun _ _ _ hkr => hkr) (fun _ _ => hNoneResp) (fun _ _ _ h => nomatch h)
    (fun Γ' => (kindFin_idxNF (cap := 2 ^ 17) hWin (sessionIOBound ℓ qep n) b
      (onlineClampedBudget b) qStart (kindQTot b qStart qs) m Γ').conseq
      (fun _ ⟨⟨hm, hR⟩, h1, h2⟩ => ⟨hm, hR, h1, h2⟩) (fun _ _ _ h => h))
    hStepWire).conseq (fun _ ⟨hm, hR, hQ⟩ => ⟨⟨hm, hR⟩, hQ⟩) (fun _ _ _ h => h)

section
attribute [local irreducible] wireEval gsupp

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **M4 core**: `KindHandlePostOK` from the handle-level answer-shape walk `hAns`. -/
theorem kindHandlePostOK_of_ansShp
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)))
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hAns : ∀ m, KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get .zero) ∧
        kindQh S ℓ qep w n (ρ.get (.succ .zero)))
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle
      (fun _ y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1)) :
    KindHandlePostOK S ℓ MP qep w n hWin b qStart qs qcs := by
  have hq144 := (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hStep := kindStepSem S ℓ MP qep w n hWin b qStart qs hW hRecv
  have hStepAns := kindStepAnsSem S ℓ MP qep w n hWin b qStart qs hW hRecv
  have hSem : HaltedKindP6Obligations.KindReachStepSem S ℓ MP qep w n hWin b qStart qs qcs := by
    dsimp only [HaltedKindP6Obligations.KindReachStepSem]; rw [hA17]; intro m
    exact kindHandleSemNF (cap := 2 ^ 17) (p6SmStep S ℓ MP) b (onlineClampedBudget b)
      (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs) m (kindQh S ℓ qep w n) le_rfl
      (finishStart_sem (cap := 2 ^ 17) (MP := mpArgsOfBundle MP) hWin hq144)
      (hStep m) (hStepAns m)
  intro m s t hm hs ht v hv
  have hR' := kindReach_base S ℓ MP qep w n hWin b qStart qs hs
  have hRsem := ((kindReach_iff S ℓ (sessionIOBound ℓ qep n) b qStart
    (kindQTot b qStart qs) (m + 1) s).1 hR').2
  have h1 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart _ _ (hAns m) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨hm, hR', t, ht, rfl⟩ v hv
  have h2 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart _ _ (hSem m) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨hm, hRsem, t, ht, rfl⟩ v hv
  exact kindHandleAnsPost_of_shpW h1 fun a' ha => by have h3 := h2.1; rw [ha] at h3; exact h3

end

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **M4: P6 `stepDS` field** at `compKindQueryCodecSpec17`, from `RAMWidthOK`, `DrReceiveSemNF`,
and `KindStepFuel`. -/
theorem kindStepDS_closed (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)))
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hAns : KindAnsOK S ℓ MP qep w n hWin b qStart qs qcs :=
    kindAnsOK S ℓ MP qep w n hWin b qStart qs qcs hW
      (kindHandlePostOK_of_ansShp S ℓ MP qep w n hWin b qStart qs qcs hW hRecv rfl
        (kindHandleAnsShp_redsHalted S ℓ MP qep w n hWin b qStart qs qcs rfl))
  have hA := active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ (fun _ _ _ h => h)
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hlB := (concreteCompileComp_okAtL_on (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc e2eActiveTag
    hExtOn hSampOK qcs.qc_ok le_rfl hwB
    (xb_step_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs hA)
    (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n)
      hWin b qStart qs hW).2.1
    (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle).1
  unfold KindStepDesSerOKG; dsimp only
  intro m t snap s ht hm hinv hR
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hF3 := (hFuel m t snap s ht hm hinv hR).trans
    (stepFuel_le' w (phaseFuel 35 rc.step _)
      [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t)
  have hΔ_pt : compNatTDS w (sessionIOBound ℓ qep n) +
      (35 * compCostAtL (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
          (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) +
        exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
          (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
          (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
            (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
    unfold kindΔ
    have h' : rc.step.tPre + _ + rc.step.tSuf + 1 ≤
        rc.step.tPre + (35 * _ + rc.step.xMax) + rc.step.tSuf + 1 := hF3
    linarith
  exact compHandle_dsStep_canon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin) qcs.A
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n))
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    _ (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    _ (hlB _ _ _) hm (hAns m s t hm hR ht) le_rfl
    (kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs).2.1
    hΔ_pt hinv
    (compNat_inOK (hwPos hWin) (compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW).1 ht)
    (bhQueryTD_mono ht)

end CloseP6

end S_StepWireAndClose

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
