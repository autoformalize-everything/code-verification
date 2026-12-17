/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Halted-Kind Core Certs & Leaf `KEOK`/`KCOK` (`CompRegimeKindCore`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates shared below-V2
`HaltedKind*` infrastructure: `GsTransWF` / `KindGsInv`, `AExprDep`, `SimExprNqAnd`, `KEOKProj`,
`KiQueryOkKEOKRo`, `XQSharp`, `PrepTagFilter`, shared `KCOK`/`KEOK` cert interfaces, and pure
lifted leaf `KEOK` certs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore

open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.ClampsLossless (e2eDecodePreKeyMsg_inner_take)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eDeleteE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch
  e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eLeakE
  e2eRecPos e2eRecTy e2eSafeChE e2eTrivialE recvResultAccE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (kqAcceptHdr? kqAsAcceptNoOPK? kqAsAcceptOPK?
  kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7
  optSumLeft? optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr liftE2EExpr_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT chArgAtomicTy
  prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (e2eDlArgT e2eR1T e2eR2T e2eR3T
  e2eTTop haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC smRecvTailTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendInOracleCtx
  drSendStageCallC drTrSendStageC e2eCoinsBadT e2eOracleSendCtx e2eSendCallInTy wkSend6Ren)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy
  finishStartSpkHaltedClampedE kiQueryOkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (bhFilterLocalSmQuery
  e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE eval_filterLocalSmQueryVal)
open Computational.Proofs.E2E.Dsl.M2Interfaces (smQdec)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet optMapE stepAIface v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp renExpr wk1Comp wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed issue1275FixEsC
  kemTrackT nextKemCandC stepKemFailSendC stepKemFailSendPairC stepPostKemSendE)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv AEnv.get AEnv.get_succ AEnv.get_zero
  EnvSat OpHooks OpHooks.Sound Sat Shp Shp.Le Shp.addMul Shp.max Shp.sub Shp.zero aExpr
  aExpr_sound le_refl loopOk sat_max_left sat_max_right)
open Computational.Proofs.WordRAM.Form1.ByteRange (aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindQueryCode e2eOpCod_adm
  e2eOpCod_dyn_layK_le e2eOpCod_layK_le e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits
  e2eOpSer_stk_le flatTimeConst_le_B isDynAnsE2EOp isNonHmacSessOp isPow8E2EOp noTblConstB)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn ArmShpIn3 SessArmOK gsShpK trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw compPureGateHooks
  compPureGateHooks_sound)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (bLen drHooks drIe drOO
  liftDrC noOpE noOpE_exprOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.conseq KCOK.renComp KCOK.ret KEOK.ite KEOK.renExpr isPure_liftE2E liftPureAtomicExpr
  pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (env_eta_cons
  liftE2ECoinComp_renComp liftE2ECoinComp_wk1Comp liftE2EExpr_renExpr lowerKindE_fst_nq
  lowerKindE_snd_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (isIOOp ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.bind
  KindOK.conseq compOps_isPure_liftE_kind inlR_renameM lowerKindE lowerKindE_pure
  pureifyComp pureifyComp_eq_of_eq pureifyComp_wk1 pureifyExpr pureifyExpr_eval
  rkPureOpW rkPureOpW_le_of_gate)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.letE KEOK.pair KEOK.pure KindReach compKindQueryCode17
  isPureE2EOp_of_qFree kindUniformShp opCharge_le_mul_cost pureifyExpr_cost xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO activeT nInstOf prepE
  stOps stepCtx topE topT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer
  regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat sessOpFlat tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length sessPureHooks
  sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open CryptoVerification.E2E (Bytes bhDecodePreKeyMsgE)
open CryptoVerification.E2E.Costed (boolToParty e2eOps e2eSig smQT smQenc)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (boolEq healedByE leN maxAccGet maxAccSet maxN maxOptE orE otherE pGet
  pSet posEpoch posEq posIdx posSender)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256
  BV512 Comp Env Expr Iface Ops PB PK PU32 PlainT PtT Sig SigCodec Ty U32 U64 U8 Var atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface foldML iterM keyIndQT keyIndQdec liftRen
  signalHdrT spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT spqrVnT)
open _root_.SignalPqxdh (Primitives QueryBudget SessionId Setup keyIndSpec)

export Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (EpMgmtShp)
export Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drIe drOO liftDrC bLen)

abbrev KindQDom (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) : Type :=
  ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop

private theorem exprOps_liftPure_of_noOp {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {P : AtomicPureOp → Prop} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (hno : noOpE e = true)
    (hp : ExprOps IsInlE2EOp e) :
    ExprOps P (liftPureAtomicExpr (Pt := Pt) e hp) := by
  induction e with
  | op _ _ _ => cases hno
  | _ => dsimp only [noOpE, ExprOps, liftPureAtomicExpr] at hno hp ⊢; try simp_all

@[expose] def GsTransWF (ℓ : ℕ) {Pt : Type} (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ r ∈ gs.2.2.2.2.2.2.1, r.2.2.1.length ≤ 2 * ℓ + 130000

@[expose] def KindGsInv (S : Setup) (ℓ : ℕ) {Pt : Type}
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2, GsTransWF ℓ gs

section ShpOf

variable {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool)

@[expose] def noTbl : Ty S₀ → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => noTbl t
  | .prod t u | .sum t u => noTbl t && noTbl u
  | .tbl _ => false

@[expose] def shpOf : (t : Ty S₀) → t.denote → Shp t
  | .base b, v => (S₀.sz b v, (enc b v).length)
  | .unit, _ | .bool, _ => ()
  | .nat, n => (n : ℕ)
  | .opt t, none => Shp.zero t
  | .opt t, some a => shpOf t a
  | .prod t u, v => (shpOf t v.1, shpOf u v.2)
  | .sum t u, .inl a => (shpOf t a, Shp.zero u)
  | .sum t u, .inr c => (Shp.zero t, shpOf u c)
  | .list t, l => (l.length, l.foldr (fun x acc => Shp.max t (shpOf t x) acc) (Shp.zero t))
  | .tbl t, _ => Shp.zero t

theorem sat_shpOf : ∀ (t : Ty S₀) (v : t.denote), noTbl t = true → Sat enc t (shpOf enc t v) v
  | .base _, _, _ => ⟨le_rfl, le_rfl⟩
  | .unit, _, _ | .bool, _, _ | .opt _, none, _ => trivial
  | .nat, n, _ => le_refl (n : ℕ)
  | .opt t, some a, h => sat_shpOf t a h
  | .prod t u, v, h => by
      simp only [noTbl, Bool.and_eq_true] at h
      exact ⟨sat_shpOf t v.1 h.1, sat_shpOf u v.2 h.2⟩
  | .sum t _, .inl a, h => by simp only [noTbl, Bool.and_eq_true] at h; exact sat_shpOf t a h.1
  | .sum _ u, .inr c, h => by simp only [noTbl, Bool.and_eq_true] at h; exact sat_shpOf u c h.2
  | .list t, l, h => by
      refine ⟨le_rfl, ?_⟩
      show ∀ x ∈ l, Sat enc t (l.foldr (fun x acc => Shp.max t (shpOf enc t x) acc) (Shp.zero t)) x
      induction l with
      | nil => intro _ hx; exact absurd hx List.not_mem_nil
      | cons y ys ih =>
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact sat_max_left enc t _ _ _ (sat_shpOf t x h)
          · exact sat_max_right enc t _ _ _ (ih x hx)
  | .tbl _, _, h => absurd h (by simp [noTbl])

end ShpOf

theorem KEOK.pure_aExpr_cost_dep {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ε : Env Γ → AEnv Γ)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).2)
    (hcw : ExprOps
      (fun o => compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (pureifyExpr e hpure))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) t
        (aExpr w (compPureGateHooks w L G Nb K H) (ε ρ) (pureifyExpr e hpure)).1
        (e.eval ρ) →
      Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  refine KEOK.pure e hpure
    (fun ρ hp hρ => (aExpr_sound w (aEnc ℓ Pt) _ hHg _ (ε ρ) ρ (henv ρ hp hρ) (hok ρ hp hρ)).1)
    (fun ρ hp hρ => hpost ρ hp hρ (by
      simpa only [pureifyExpr_eval] using
        (aExpr_sound w (aEnc ℓ Pt) _ hHg _ (ε ρ) ρ (henv ρ hp hρ) (hok ρ hp hρ)).2))
    (fun ρ hp hρ => by
      have hcalls := aExpr_calls w (aEnc ℓ Pt) _ hHg
        (fun o x => rkPureOpW ℓ Pt w o x ≤ compPureCw ℓ Pt L G Nb K o)
        (fun o s x hx hfit => rkPureOpW_le_of_gate hWin L G Nb K H hH o s x hx hfit)
        (pureifyExpr e hpure) (ε ρ) ρ (henv ρ hp hρ) (hok ρ hp hρ)
      calc exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hpure) ρ
          ≤ opCharge (compPureCw ℓ Pt L G Nb K) (pureifyExpr e hpure) :=
            exprWork_le_opCharge (pureifyExpr e hpure) ρ hcalls
        _ ≤ C * (pureifyExpr e hpure).cost := opCharge_le_mul_cost _ C _ hcw
        _ = C * e.cost := by rw [pureifyExpr_cost]
        _ ≤ B := hcost)

theorem KindOK.post_and {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B) (Rsem : Env Γ → t.denote → Prop)
    (hsem : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval cm ρ), Rsem ρ y) :
    KindOK w enc A Q_dom W P cm (fun ρ y => Q ρ y ∧ Rsem ρ y) B where
  sok :=
    { fits := h.sok.fits
      post := fun ρ hp hρ y hy => ⟨h.sok.post ρ hp hρ y hy, hsem ρ hp hρ y hy⟩
      dyn := h.sok.dyn }
  qfit := h.qfit

section S_SimExprNqAnd

private theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork W.f e ρ ≤ B :=
  ⟨h.sok.fits ρ hp hρ, h.sok.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp]), h.sok.dyn ρ hp hρ⟩

section Rules

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin} {Γ : List (Ty (atomicSig ℓ Pt))}

private theorem keok_unary_pure {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (KO ℓ MP) Γ a} {eb : Expr (KO ℓ MP) Γ b}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hpa : ExprOps IsPureE2EOp ea) (hpb : ExprOps IsPureE2EOp eb)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr ea hpa) ρ →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) ρ)
    (hpost : ∀ ρ, P ρ → Qa ρ (ea.eval ρ) → Q ρ (eb.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) ρ ≤
        exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P eb Q Ba := by
  unfold KEOK at ha ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb]
  refine KindOK.ret _ _ _
    (fun ρ hp hρ => hfits ρ hp hρ (kindOK_ret_unpack ha ρ hp hρ).1)
    (fun ρ hp hρ => by
      have hqa := (kindOK_ret_unpack ha ρ hp hρ).2.1
      rw [pureifyExpr_eval] at hqa; rw [pureifyExpr_eval eb hpb ρ]; exact hpost ρ hp hqa)
    (fun ρ hp hρ => (hdyn ρ hp hρ).trans (kindOK_ret_unpack ha ρ hp hρ).2.2)

theorem KEOK.not {P : Env Γ → Prop} {ea : Expr (KO ℓ MP) Γ .bool}
    {Qa : Env Γ → Bool → Prop} {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (!x)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.not ea) Q Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.not ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.not ea) hq
    exact keok_unary_pure ha hp hp (fun _ _ _ h => h) (fun ρ hp hqa => hQ ρ _ hp hqa)
      (fun _ _ _ => le_rfl)
  · have hqf := Bool.eq_false_iff.2 hq
    have heq : Comp.inlR
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
        (liftE _ _ _ _ (.not ea)) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.not (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl
    have hL : lowerKindE S ℓ MP w (hwPos hWin) (.not ea) =
        .bind (lowerKindE S ℓ MP w (hwPos hWin) ea) (.ret (.not (.var .zero))) :=
      pureifyComp_eq_of_eq heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea, trivial⟩
    unfold KEOK; rw [hL]
    exact (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW])
      (fun | .cons x ρ, ⟨hP, hqa⟩, _ => hQ ρ x hP hqa)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.and {P : Env Γ → Prop} {ea eb : Expr (KO ℓ MP) Γ .bool}
    {Qa Qb : Env Γ → Bool → Prop} {Q : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bb)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Q ρ (x && y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.and ea eb) Q (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.and ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.and ea eb) hq
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hp.1] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hp.2] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.and ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hp0 hρ => ⟨(kindOK_ret_unpack ha ρ hp0 hρ).1, (kindOK_ret_unpack hb ρ hp0 hρ).1⟩)
      (fun ρ hp0 hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hp0 hρ).2.1
        have hqb := (kindOK_ret_unpack hb ρ hp0 hρ).2.1
        rw [pureifyExpr_eval] at hqa hqb; rw [pureifyExpr_eval (.and ea eb) hp ρ]
        exact hQ ρ _ _ hp0 hqa hqb)
      (fun ρ hp0 hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hp0 hρ).2.2 (kindOK_ret_unpack hb ρ hp0 hρ).2.2)
  · have hqf := Bool.eq_false_iff.2 hq
    have hL : lowerKindE S ℓ MP w (hwPos hWin) (.and ea eb) =
        .bind (lowerKindE S ℓ MP w (hwPos hWin) ea)
          (.bind (lowerKindE S ℓ MP w (hwPos hWin) eb).wk1
            (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
      have heq : Comp.inlR
          (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
            (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
          (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) (.and ea eb)) =
          .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
            (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
              (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
        dsimp only [liftE, guardQ]; simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]
      refine (pureifyComp_eq_of_eq heq _
        ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea,
         (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb),
         ⟨trivial, trivial⟩⟩).trans ?_
      dsimp only [pureifyComp, compUnInl]
      exact congrArg (Comp.bind _) (congrArg (Comp.bind · _)
        (pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb)
          ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb))))
    unfold KEOK; rw [hL]
    exact (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun | .cons _ ρ, ⟨hP, _⟩, hρ' => ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun | .cons y (.cons x ρ), ⟨⟨hP, hqa⟩, hqb⟩, _ => hQ ρ x y hP hqa hqb)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.vacuous {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (KO ℓ MP) Γ t) (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

theorem KEOK.fst {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (KO ℓ MP) Γ (.prod a b)} {Qa : Env Γ → (Ty.prod a b).denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.fst ea) (fun ρ x => ∃ y, Qa ρ (x, y)) Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.fst ea) hq
    exact keok_unary_pure ha hp hp (fun _ _ _ h => h) (fun _ _ hqa => ⟨_, hqa⟩)
      (fun _ _ _ => le_rfl)
  · unfold KEOK; rw [lowerKindE_fst_nq S ℓ MP w (hwPos hWin) ea (Bool.eq_false_iff.2 hq)]
    exact (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by trivial)
      (fun | .cons p _, ⟨_, hqa⟩, _ => ⟨p.2, hqa⟩) (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.snd {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (KO ℓ MP) Γ (.prod a b)} {Qa : Env Γ → (Ty.prod a b).denote → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.snd ea) (fun ρ y => ∃ x, Qa ρ (x, y)) Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.snd ea) hq
    exact keok_unary_pure ha hp hp (fun _ _ _ h => h) (fun _ _ hqa => ⟨_, hqa⟩)
      (fun _ _ _ => le_rfl)
  · unfold KEOK; rw [lowerKindE_snd_nq S ℓ MP w (hwPos hWin) ea (Bool.eq_false_iff.2 hq)]
    exact (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by trivial)
      (fun | .cons p _, ⟨_, hqa⟩, _ => ⟨p.1, hqa⟩) (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

end Rules
end S_SimExprNqAnd

section S_KiQueryOkKEOKRo
section Struct

variable {S₀ : Sig} {O : Ops S₀}

@[expose] def isStruct : {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a => isStruct a
  | _, _, .and a b | _, _, .pair a b | _, _, .letE a b => isStruct a && isStruct b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isStruct a && isStruct b && isStruct c
  | _, _, _ => false

theorem isStruct_noOps : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
    isStruct e = true → ExprOps (fun _ => False) e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | none => intro _; trivial
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha => exact iha
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb =>
      intro h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
      intro h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩
  | _ => intro h; simp [isStruct] at h

theorem isStruct_fits (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
    isStruct e = true → exprFitsW w enc e ρ := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | none => intro _ _; trivial
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha => exact iha
  | and _ _ iha ihb | pair _ _ iha ihb | letE _ _ iha ihb =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb _ h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩; split <;> [exact ihb _ h.1.2; exact ihc _ h.2]
  | _ => intro _ h; simp [isStruct] at h

end Struct

section Rules

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem KEOK.struct {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isStruct e = true) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have h0 := isStruct_noOps e h
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  exact KEOK.pure e hpure
    (fun ρ _ _ => by rw [exprFitsW_pureifyExpr]; exact isStruct_fits w _ e ρ h)
    (fun ρ hp _ => hq ρ hp)
    (fun ρ _ _ => by
      rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]
      exact Nat.zero_le B)

theorem KEOK.mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : AE Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B' :=
  KindOK.conseq h (fun _ h => h) (fun _ _ _ h => h) hB

theorem KEOK.letEq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Qb : Env Γ → b.denote → Prop}
    {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => Qb (envTl ρ') y) Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.letE ea eb) Qb (Ba + Bb) :=
  KEOK.letE ha hb

theorem KEOK.caseOptEq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ none = ee.eval ρ) en Q Bbody)
    (hs : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee en es) Q (Be + Bbody) :=
  KEOK.caseOpt he hn hs

theorem KEOK.iteEq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t}
    (hq : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
        (_root_.SignalPqxdh.keyIndSpec S) MP) (.ite ec ea eb) = false)
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ true = ec.eval ρ) ea Q Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ false = ec.eval ρ) eb Q Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) :=
  KEOK.ite_nq hq hc ha hb

end Rules

private theorem val_of_roQuery {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) {m}
    (h : keyIndQdec (ℓ := ℓ) (Pt := Pt) x = .roQuery m) :
    x = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m))))))))) := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | (simp only [keyIndQdec, SignalPqxdh.KeyIndQuery.roQuery.injEq] at h; subst h; rfl)
    | (simp [keyIndQdec] at h)

local macro "kstruct" : tactic => `(tactic| (refine KEOK.struct _ ?_ ?_ <;>
  first | rfl | (intros; rfl) | (intros; trivial) | simp only [isStruct, Bool.and_self, *]))

local macro "kro_simp" hx:ident hs:ident : tactic =>
  `(tactic| (simp [kqAcceptHdr?, eLet, eCaseOpt, optMapE, v, Ext.wk, kqAsInitiateOPK?,
    kqAsInitiateNoOPK?, kqAsCorruptIK?, kqAsAcceptOPK?, kqAsAcceptNoOPK?, kqR7, kqR6, kqR5, kqR4,
    kqR3, kqR2, kqR1, optSumLeft?, optSumRight?, sumRight?, liftE2EExpr, Expr.renameM, Expr.eval,
    $hx:ident] at $hs:ident <;>
    exact absurd (Eq.trans $hs (show _ = none from rfl)) (Option.some_ne_none _)))

theorem kiQueryOk_kindOK_ro {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (B : ℕ)
    (hro : ∀ ρ, P ρ → ∃ m, keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ) = .roQuery m) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True) B := by
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 0) ?arg ?body) (Nat.zero_le _)
  case arg => kstruct
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0) ?arg2 ?body2
  case arg2 => kstruct
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0)
    (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?L ?R (fun _ _ _ _ _ _ => trivial)
  case L =>
    refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0) ?arg3 ?body3
    case arg3 => kstruct
    refine KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0) (Bbody := 0) rfl ?g ?t ?f
    case g => kstruct
    case t => kstruct
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e1 ?n1 ?s1
    case e1 => kstruct
    case s1 =>
      refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP; subst h3 h2 h1
      have hx := val_of_roQuery _ hm; kro_simp hx hs
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e2 ?n2 ?s2
    case e2 => kstruct
    case s2 =>
      refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP; subst h3 h2 h1
      have hx := val_of_roQuery _ hm; kro_simp hx hs
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e3 ?n3 ?s3
    case e3 => kstruct
    case n3 => kstruct
    case s3 =>
      refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP; subst h3 h2 h1
      have hx := val_of_roQuery _ hm; kro_simp hx hs
  case R =>
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e4 ?n4 ?s4
    case e4 => kstruct
    case n4 =>
      refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e5 ?n5 ?s5
      case e5 => kstruct
      case n5 => kstruct
      case s5 =>
        refine KEOK.vacuous _ _ _ fun ρ' h => ?_
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨hP, h1⟩, h2⟩, -⟩, hs⟩ := h
        obtain ⟨m, hm⟩ := hro _ hP; subst h2 h1
        have hx := val_of_roQuery _ hm; kro_simp hx hs
    case s4 =>
      refine KEOK.vacuous _ _ _ fun ρ' h => ?_
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at h
      obtain ⟨⟨⟨hP, h1⟩, h2⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP; subst h2 h1
      have hx := val_of_roQuery _ hm; kro_simp hx hs
end S_KiQueryOkKEOKRo

@[expose] def DrReceiveKCOK (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : KindQDom S ℓ w Pt MP hWin)
    (Bdr : ℕ → ℕ) : Prop :=
  ∀ (epMax W_c : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
    Fits w (16 * w * (W_c + 64)) →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v →
        GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Be + Bdr W_c)

section S_DrSendKCOK
@[expose] def drSendWct (ℓ : ℕ) : ℕ := 9 * (2 * ℓ + 130000) + 1

section Stmts

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
  (hWin : RAMWordWindow w) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

@[expose] def DrSendKCOK (Bds : ℕ → ℕ) (Wct : ℕ → ℕ) : Prop :=
  ∀ (epMax : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Be + Bds ℓ)

end Stmts

section Wrappers

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

theorem KCOK.lift_wk1Comp {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {c : Comp (drOO ℓ MP) (drIe ℓ) [a] b}
    {P₀ : Env [liftTy (Pt := Pt) a] → Prop}
    {Q₀ : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {P : Env (liftCtx (Pt := Pt) (a :: Γ)) → Prop}
    {Q : Env (liftCtx (Pt := Pt) (a :: Γ)) → (liftTy (Pt := Pt) b).denote → Prop} {B : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P₀ (liftDrC S ℓ MP c) Q₀ B)
    (hpull : ∀ ρ', P ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      P₀ (.cons (envHd ρ') .nil) ∧ ∀ y, Q₀ (.cons (envHd ρ') .nil) y → Q ρ' y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (wk1Comp (Γ := Γ) c)) Q B := by
  rw [liftDrC, liftE2ECoinComp_wk1Comp, wk1Comp]
  refine KCOK.renComp wk1Ren hc fun ρ' hp' hρ' => ?_
  match ρ', hp', hρ' with
  | .cons x ρ, hp', hρ' =>
    obtain ⟨hp0, hq0⟩ := hpull (.cons x ρ) hp' hρ'
    refine ⟨.cons x .nil, hp0, ⟨hρ'.1, trivial⟩, ?_, hq0⟩
    intro _ v; cases v with | zero => rfl | succ v' => exact nomatch v'

private theorem bind_ret_struct {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (ha : isStruct ea = true)
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Qb : Env Γ → b.denote → Prop} {Bk : ℕ}
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind (.ret ea) k) Qb Bk := by
  simpa only [Nat.zero_add] using
    KCOK.bind (Qa := fun ρ x => x = ea.eval ρ) (Bc := 0)
      (KCOK.ret (KEOK.struct ea ha fun _ _ => rfl)) hk

omit [BitCodec Pt] in
private theorem liftDrC_bind {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ a) (k : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) b) :
    liftDrC S ℓ MP (.bind c k) = .bind (liftDrC S ℓ MP c) (liftDrC S ℓ MP k) := rfl

omit [BitCodec Pt] in
private theorem liftDrC_ret {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ a) :
    liftDrC S ℓ MP (.ret e) = .ret (liftE2EExpr (Pt := Pt) e) := rfl

private theorem drSendInOracleCtx_ren_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Δ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ ++ Δ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd (envTl (envTl ρ))).2.1 then (envHd ρ).1.2 else (envHd ρ).1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (renComp (wkSend6Ren (Δ := Δ))
        (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
  rw [liftDrC, liftE2ECoinComp_renComp _ rfl _ (wkSend6Ren (Δ := Δ))
    (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ))
    (fun {_} v => by
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
      all_goals first | rfl | exact nomatch v6)]
  have hBase : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ0 : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ)) =>
        GhostSnapWFW epMax (if (envHd (envTl (envTl ρ0))).2.1 then (envHd ρ0).1.2 else (envHd ρ0).1.1))
      (liftDrC S ℓ MP (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
    unfold drSendInOracleCtx
    simpa only [Nat.zero_add] using hSend epMax hFep hEp (e2eOracleSendCtx ℓ) _ _ 0
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), hp => hp)
  refine KCOK.renComp (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ)) hBase fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 ρ))))) =>
    refine ⟨.cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 .nil))))),
      hP _ hp' hρ',
      ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, hρ'.2.2.2.2.2.1, trivial⟩,
      ?_, fun _ h => h⟩
    intro _ v
    rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
    all_goals first | rfl | exact nomatch v6

private theorem drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {P : Env [liftTy (Pt := Pt) (e2eSendCallInTy ℓ)] → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
  unfold drSendStageCallC
  rw [liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret,
    liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret]
  iterate 6 (apply bind_ret_struct; · rfl)
  refine drSendInOracleCtx_ren_kcok_of hSend hFep hEp (Δ := [e2eSendCallInTy ℓ]) fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons x .nil)))))) =>
    rcases hp' with ⟨⟨⟨⟨⟨⟨hPx, _⟩, _⟩, h3⟩, h2⟩, _⟩, h0⟩
    change P (.cons x .nil) at hPx
    change v3 = (x.2.1, (x.2.2.1, none)) at h3; change v2 = (x.1, v3) at h2; change v0 = x.1 at h0
    change GhostSnapWFW epMax (if v2.2.1 = true then v0.1.2 else v0.1.1)
    rw [h0, h2, h3]; exact hP (.cons x .nil) hPx hρ'.2.2.2.2.2.2

theorem wk1_drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eSendCallInTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP
        (wk1Comp (Γ := Γ) (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) :=
  KCOK.lift_wk1Comp
    (drSendStageCallC_kcok_of hSend hFep hEp
      (P := fun ρ0 => GhostSnapWFW epMax (if (envHd ρ0).2.1 then (envHd ρ0).1.1.2 else (envHd ρ0).1.1.1))
      (fun _ h _ => h))
    fun ρ' hp' hρ' => ⟨hP ρ' hp' hρ', fun _ h => h⟩

end Wrappers
end S_DrSendKCOK

@[expose] def FinishPre (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k W : ℕ)
    (x : (sendJoinedTy ℓ Pt).denote) : Prop :=
  SessArmOK ℓ k x.2.2.1 ∧
    ∀ v, x.1 = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ W

@[expose] def FinishSendKCOK (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : KindQDom S ℓ w Pt MP hWin)
    (Wct : ℕ → ℕ) (BFin : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Δ : List (Ty (atomicSig ℓ Pt))) (P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop),
    (∀ ρ, P ρ → FinishPre ℓ k (Wct ℓ) (envHd ρ)) →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δ))
      (fun _ _ => True) (BFin ℓ q (Wct ℓ))

abbrev trInT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.prod .bool BV512)

abbrev candT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .opt (.prod BV512 BV256)

@[expose] def trShpLoose (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemTrackT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 18) (18 * ℓ + 2 ^ 22) (k + 1) (k + 1 + 2 ^ 32) _

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

@[expose] def Fix1275KCOK (BFix : ℕ) : Prop :=
  ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → Fits w (2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (esE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (B 2080)) (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P esE
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (issue1275FixEsC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) esE)
      (fun _ y => (aEnc ℓ Pt (.bytes 2080) y).length ≤ 2 ^ 16) (Be + BFix)

@[expose] def NextCandKCOK [Inhabited Pt] [Zero Pt] (BCand : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env (trInT ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (fun _ _ => True) (BCand ℓ q)

@[expose] def PostKemKEOK [Inhabited Pt] [Zero Pt] (BPost : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), ℓ < 10 ^ 6 → cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env (candT ℓ Pt :: trInT ℓ Pt :: Γ) → Prop),
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) →
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
        Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) (BPost ℓ q)

end Stmts

section S_FinishSendKCOKProof
section Skeleton

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

private theorem KEOK.noOp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ t) (h0 : ExprOps (fun _ => False) e)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hp : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  exact KEOK.pure e hp (fun ρ hP hρ => by rw [exprFitsW_pureifyExpr]; exact hfits ρ hP hρ) hq
    fun ρ _ _ => by rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hp h0)]; exact Nat.zero_le _

@[expose] def finB (BCand BPost : ℕ → ℕ → ℕ) (ℓ q _W : ℕ) : ℕ := BCand ℓ q + BPost ℓ q

private theorem sendC_kcok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q k : ℕ)
    (trE : Expr (KO ℓ MP) Γ (kemTrackT ℓ Pt)) (qBE : Expr (KO ℓ MP) Γ .bool) (rqE : Expr (KO ℓ MP) Γ BV512)
    {BC BP : ℕ}
    (hTrE : KEOK S ℓ w cap MP hWin qc Q_dom P trE
      (fun _ v => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) v) 0)
    (hQB : KEOK S ℓ w cap MP hWin qc Q_dom P qBE (fun _ _ => True) 0)
    (hRQ : KEOK S ℓ w cap MP hWin qc Q_dom P rqE (fun _ _ => True) 0)
    (hC : ∀ P' : Env (trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd ρ).1) →
      KCOK S ℓ w cap MP hWin qc Q_dom P'
        (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
        (fun _ _ => True) BC)
    (hPo : ∀ P' : Env (candT ℓ Pt :: trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) (envHd (envTl ρ)).1) →
      KEOK S ℓ w cap MP hWin qc Q_dom P'
        (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
          (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)
        (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
          Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) BP) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (stepKemFailSendC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        (I := e2eKeyIndTargetIface S ℓ Pt) trE qBE rqE)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) (((0 + (0 + 0)) + (BC + BP)) + 0) := by
  unfold stepKemFailSendC stepKemFailSendPairC
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :
      Ty (atomicSig ℓ Pt)).denote) => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.1 ∧
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) ?_ ?_
  · refine KCOK.bind (Qa := fun _ (x : (trInT ℓ Pt).denote) =>
        Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1 ∧ (True ∧ True))
      (KCOK.ret (KEOK.pair hTrE (KEOK.pair hQB hRQ))) ?_
    exact KCOK.bind (Qa := fun _ _ => True) (hC _ fun _ h => h.2.1)
      (KCOK.ret (hPo _ fun _ h => h.1.2.1))
  · refine KCOK.ret (KEOK.struct _ rfl fun | .cons _ _, ⟨_, h1, h2⟩ => ?_)
    dsimp only [Expr.eval]; split <;> [exact h2; exact h1]

theorem finishSend_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost) (Wct : ℕ → ℕ) :
    FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct (finB BCand BPost) := by
  intro k q hcap hk hq Δ P hP
  refine KCOK.conseq (B := 0 + (((0 + (BCand ℓ q + BPost ℓ q)) + 0) + (0 + 0))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by simp [finB])
  unfold finishHaltedSendBodyC
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (KEOK.struct _ rfl fun _ _ => trivial)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt) : Ty (atomicSig ℓ Pt)).denote) =>
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k) y.2) ?_ ?_
  · exact sendC_kcok S ℓ Pt MP w hWin cap qc Q_dom q k _ _ _
      (KEOK.struct _ rfl fun | .cons _ (.cons _ _), hρ => (hP _ hρ.1).1.1.1)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (hCand k q hℓ hcap hk hq _) (hPost k q hℓ hcap hk hq _)
  · refine KCOK.ite (Qb := fun _ _ => True) (Bb := 0) (Bbody := 0)
      (KEOK.struct _ rfl fun _ _ => trivial)
      (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
      (KCOK.ret (KEOK.noOp S ℓ Pt MP w hWin cap qc Q_dom _
        (by simp [ExprOps, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE,
          Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.prependHonestWireAtomicE,
          Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE,
          Expr.v0, Expr.v1, Expr.v2]) 0 ?_ fun _ _ _ => trivial))
    intro ρ hρ _
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩
    have hl : x.2.2.1.2.length ≤ k := (hP _ hρ.1.1.1).1.1.2.1
    simp only [exprFitsW, Expr.eval, Env.get, true_and, and_true,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE,
      Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.prependHonestWireAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE,
      Expr.v0, Expr.v1, Expr.v2]
    exact lt_of_le_of_lt ((Nat.succ_le_succ hl).trans (by omega : k + 1 ≤ q + k + 2 ^ 33)) hq

end Skeleton
end S_FinishSendKCOKProof

abbrev finishStartCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  _root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) ::
    .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

@[expose] def FinishStartCert (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : KindQDom S ℓ w Pt MP hWin)
    (b : QueryBudget) (nIO qStart qTot B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1)
          (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
        (BitCodec.encode (_root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B

abbrev haltedStepCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    List (Ty (atomicSig ℓ Pt)) :=
  .prod .nat (atomicSmQT ℓ Pt) :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

section S_StepKCOK
theorem gsTransWF_cost_regimeA (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    35 + 13 * ((9 * (2 * ℓ + 130000) + 1) / 64) ≤ 51000 * 82 := by omega

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

abbrev ArmKCOKCore (argT outT : Ty (atomicSig ℓ Pt))
    (InP : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) argT)).denote → Prop)
    (mkC : ∀ {Γ}, Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt) → Expr (KO ℓ MP) Γ (sessHTy ℓ Pt) →
      Expr (KO ℓ MP) Γ argT → Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ outT)
    (B : ℕ) : Prop :=
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ argT) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE)) (fun _ x => InP x) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P (mkC gsE shE argE) (fun _ _ => True) (Bin + B)

@[expose] def TrArmKCOK3 (BTr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q qep : ℕ), cap ≤ 2 ^ 17 → u ≤ K → k_sh ≤ K →
  u + 1 ≤ 2 ^ 144 → k_sh + 1 ≤ 2 ^ 144 → Fits w (q + qep + K + 2 ^ 34) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (trArgAtomicTy ℓ Pt) _
    (fun x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1)
    (fun gsE shE argE => haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
    (BTr ℓ q qep)

@[expose] def TrArmKCOK (BTr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (trArgAtomicTy ℓ Pt) _
    (fun x => ArmShpIn ℓ k x.1 x.2.1)
    (fun gsE shE argE => haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
    (BTr ℓ q qep)

@[expose] def ChArmKCOK3 (BCh : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q qep : ℕ), cap ≤ 2 ^ 17 → u ≤ K → k_sh ≤ K →
  u + 1 ≤ 2 ^ 144 → k_sh + 1 ≤ 2 ^ 144 → Fits w (q + qep + K + 2 ^ 34) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (chArgAtomicTy ℓ Pt) _
    (fun x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1)
    (fun gsE shE argE => haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
    (BCh ℓ q qep)

@[expose] def ChArmKCOK (BCh : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 34) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (chArgAtomicTy ℓ Pt) _
    (fun x => ArmShpIn ℓ k x.1 x.2.1)
    (fun gsE shE argE => haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
    (BCh ℓ q qep)

@[expose] def DlArmKCOK3 (BDl : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q Wc : ℕ), cap ≤ 2 ^ 17 → u ≤ K → k_sh ≤ K → u + 1 ≤ 2 ^ 144 →
  Fits w (q + K + 2 ^ 33) → Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (.prod .bool (B 32)) _
    (fun x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
      GsTransWF ℓ x.1)
    (fun gsE shE argE => haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
    (BDl ℓ q Wc)

@[expose] def DlArmKCOK (BDl : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (.prod .bool (B 32)) _
    (fun x => ArmShpIn ℓ k x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
      GsTransWF ℓ x.1)
    (fun gsE shE argE => haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
    (BDl ℓ q Wc)

@[expose] def IjArmKCOK3 (BIj : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q qep Wc : ℕ), cap ≤ 2 ^ 17 → u ≤ K → k_sh ≤ K → u + 1 ≤ 2 ^ 144 →
  Fits w (q + qep + K + 2 ^ 33) → Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom (.prod .bool (B 32)) _
    (fun x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧
      GsTransWF ℓ x.1)
    (fun gsE shE argE => haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
    (BIj ℓ q qep Wc)

@[expose] def CrArmKCOK3 (BCr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q : ℕ), cap ≤ 2 ^ 17 → Fits w (q + K + 2 ^ 33) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom .bool _
    (fun x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1)
    (fun gsE shE argE => haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
    (BCr ℓ q)

@[expose] def CrArmKCOK (BCr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + k + 2 ^ 33) →
  ArmKCOKCore S ℓ Pt MP w hWin cap qc Q_dom .bool _
    (fun x => ArmShpIn ℓ k x.1 x.2.1)
    (fun gsE shE argE => haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
    (BCr ℓ q)

end Stmts
end S_StepKCOK

@[expose] def stepQepC (qInst qep : ℕ) : ℕ := min qep (qInst + 4)

@[expose] def RecvTailCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (smRecvTailTy ℓ Pt).denote → Prop
  | .inl x | .inr (.inl x) => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inr _) => True

section RecvTailStmts
variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

abbrev RecvTailCore (q qep B : ℕ)
    (InP : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote → Prop) :
    Prop :=
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE) (fun _ x => InP x) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (Bin + B)

@[expose] def RecvTailKCOK3 (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K u k_sh q qep Wc : ℕ), cap ≤ 2 ^ 17 → u ≤ K → k_sh ≤ K → u + 1 ≤ 2 ^ 144 →
  Fits w (q + qep + K + 2 ^ 33) → Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  RecvTailCore S ℓ Pt MP w hWin cap qc Q_dom q qep (BRt ℓ q qep Wc)
    (fun x => ArmShpIn3 ℓ K u k_sh x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2)

@[expose] def RecvTailKCOK (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  RecvTailCore S ℓ Pt MP w hWin cap qc Q_dom q qep (BRt ℓ q qep Wc)
    (fun x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2)
end RecvTailStmts

section S_SendArmKCOK
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

theorem sendArmKCOK_of_stage
    {Γ : List (Ty (atomicSig ℓ Pt))} {t0 : Ty (atomicSig ℓ Pt)} {a b : Ty (e2eSig ℓ)}
    {stage : Comp (drOO ℓ MP) (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {e0 : Expr (KO ℓ MP) Γ t0} {argE : Expr (KO ℓ MP) (t0 :: Γ) (liftTy (Pt := Pt) a)}
    {e2 : Expr (KO ℓ MP) (liftTy (Pt := Pt) b :: t0 :: Γ) (sendJoinedTy ℓ Pt)} {q : ℕ}
    {P : Env Γ → Prop} {R0 : Env (t0 :: Γ) → Prop} {Rs : Env [liftTy (Pt := Pt) a] → Prop}
    {R2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → Prop}
    {Q0 : Env Γ → t0.denote → Prop} {Qa : Env (t0 :: Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qs : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → (sendJoinedTy ℓ Pt).denote → Prop}
    {FP : (sendJoinedTy ℓ Pt).denote → Prop} {B0 Ba Bs B2 BF : ℕ}
    (h0 : KEOK S ℓ w cap MP hWin qc Q_dom P e0 Q0 B0)
    (hR0 : ∀ ρ x, P ρ → Q0 ρ x → R0 (.cons x ρ))
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom R0 argE Qa Ba)
    (hRs : ∀ ρ x, R0 ρ → Qa ρ x → Rs (.cons x .nil))
    (hStage : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl stage) Qs Bs)
    (hR2 : ∀ ρ x y, R0 ρ → Qa ρ x → Qs (.cons x .nil) y → R2 (.cons y ρ))
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom R2 e2 Q2 B2)
    (hFP : ∀ ρ y, R2 ρ → Q2 ρ y → FP y)
    (hFin : ∀ (R : Env (sendJoinedTy ℓ Pt :: liftTy (Pt := Pt) b :: t0 :: Γ) → Prop),
      (∀ ρ, R ρ → FP (envHd ρ)) →
      KCOK S ℓ w cap MP hWin qc Q_dom R
        (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q
          (Δctx := liftTy (Pt := Pt) b :: t0 :: Γ))
        (fun _ _ => True) BF) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret e0)
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
          (.bind (.ret e2)
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) (B0 + ((Ba + Bs) + (B2 + BF))) := by
  refine KCOK.bind (KCOK.ret h0) ?_
  have hApp : KCOK S ℓ w cap MP hWin qc Q_dom R0
      (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
      (fun ρ y => R0 ρ ∧ ∃ x, Qa ρ x ∧ Qs (.cons x .nil) y) (Ba + Bs) :=
    HaltedKindDrSimSOKD.KCOK.appLiftC harg
      (KCOK.conseq hStage (fun | .cons x .nil, ⟨ρ, hR, hQa⟩, _ => hRs ρ x hR hQa)
        (fun _ _ _ _ h => h) le_rfl)
      (fun _ x _ hR hQa hQs => ⟨hR, x, hQa, hQs⟩)
  refine KCOK.bind
    (KCOK.conseq hApp (fun | .cons x ρ, ⟨hP, hQ0⟩, _ => hR0 ρ x hP hQ0) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq (P := R2)
      (KCOK.bind (Qa := Q2) (KCOK.ret h2) (hFin _ fun _ hρ => hFP _ _ hρ.1 hρ.2))
      (fun | .cons y ρ, ⟨_, hR, x, hQa, hQs⟩, _ => hR2 ρ x y hR hQa hQs)
      (fun _ _ _ _ h => h) le_rfl)

theorem sendArmKCOK_of_finishSend
    {Γ : List (Ty (atomicSig ℓ Pt))} {t0 : Ty (atomicSig ℓ Pt)} {a b : Ty (e2eSig ℓ)}
    {stage : Comp (drOO ℓ MP) (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {e0 : Expr (KO ℓ MP) Γ t0} {argE : Expr (KO ℓ MP) (t0 :: Γ) (liftTy (Pt := Pt) a)}
    {e2 : Expr (KO ℓ MP) (liftTy (Pt := Pt) b :: t0 :: Γ) (sendJoinedTy ℓ Pt)}
    {k q : ℕ} {Wct : ℕ → ℕ} {BFin : ℕ → ℕ → ℕ → ℕ}
    {P : Env Γ → Prop} {R0 : Env (t0 :: Γ) → Prop} {Rs : Env [liftTy (Pt := Pt) a] → Prop}
    {R2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → Prop}
    {Q0 : Env Γ → t0.denote → Prop} {Qa : Env (t0 :: Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qs : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q2 : Env (liftTy (Pt := Pt) b :: t0 :: Γ) → (sendJoinedTy ℓ Pt).denote → Prop}
    {B0 Ba Bs B2 : ℕ}
    (h0 : KEOK S ℓ w cap MP hWin qc Q_dom P e0 Q0 B0)
    (hR0 : ∀ ρ x, P ρ → Q0 ρ x → R0 (.cons x ρ))
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom R0 argE Qa Ba)
    (hRs : ∀ ρ x, R0 ρ → Qa ρ x → Rs (.cons x .nil))
    (hStage : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl stage) Qs Bs)
    (hR2 : ∀ ρ x y, R0 ρ → Qa ρ x → Qs (.cons x .nil) y → R2 (.cons y ρ))
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom R2 e2 Q2 B2)
    (hFP : ∀ ρ y, R2 ρ → Q2 ρ y → FinishPre ℓ k (Wct ℓ) y)
    (hFin : FinishSendKCOK S ℓ Pt MP w hWin cap qc Q_dom Wct BFin)
    (hcap : cap ≤ 2 ^ 17) (hk : k + 1 ≤ 2 ^ 144) (hq : Fits w (q + k + 2 ^ 33)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret e0)
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stage argE)
          (.bind (.ret e2)
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) (B0 + ((Ba + Bs) + (B2 + BFin ℓ q (Wct ℓ)))) :=
  sendArmKCOK_of_stage h0 hR0 harg hRs hStage hR2 h2 hFP (hFin k q hcap hk hq _)

theorem trArmKCOK_of_stage (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {trArg : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.opt BV512)))} {P : Env Γ → Prop} {BArm : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret (.pair gsE (.pair shE trArg)))
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl
            (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)
            (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1)
              (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) BArm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q Δ qep gsE shE trArg)
      (fun _ _ => True) BArm := h

theorem chArmKCOK_of_stage (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {chArg : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))}
    {P : Env Γ → Prop} {BArm : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P
      (.bind (.ret (.pair gsE (.pair shE chArg)))
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl
            (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep)
            (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1)
              (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ _ => True) BArm) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q Δ qep gsE shE chArg)
      (fun _ _ => True) BArm := h
end S_SendArmKCOK

section S_PrepTagFilter
private theorem ite_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {ρ : Env Γ} {v : t.denote} (h : (Expr.ite c a b).eval ρ = v) :
    a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  split_ifs at h <;> [exact Or.inl h; exact Or.inr h]

private theorem caseOpt_inv {ℓ : ℕ} {O : _root_.ReductionDsl.Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)} {o : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => exact Or.inl (by simpa only [Expr.eval, ho] using h)
  | some y => exact Or.inr ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem aEnc_inner_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {Wc : ℕ} {c : Bytes} {m}
    (h : bhDecodePreKeyMsgE c = some m) (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc) :
    (aEnc ℓ Pt (.bytes 32) m.inner).length ≤ Wc := by
  rw [← e2eDecodePreKeyMsg_eq_bhDecodePreKeyMsgE] at h
  have hle : m.inner.length ≤ c.length := by rw [← e2eDecodePreKeyMsg_inner_take h]; exact List.length_take_le _ _
  rw [aEnc_bytes_length ℓ Pt 32 c] at hc; rw [aEnc_bytes_length ℓ Pt 32 m.inner]; omega

private def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote := cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem prepLocalSmE2EE_eval_inr_filter {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem} {Pt : Type}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    ∃ (bob : Bool) (sid : SessionId S) (hdr : SignalPqxdh.HandshakeHdr),
      (bhFilterLocalSmQuery (S := S) bob sid hdr
        (smQdec (St := GhostState Bytes) x.2.2)).map (smQenc (ℓ := ℓ)) = some p.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hfq, h⟩; · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h; rw [eval_filterLocalSmQueryVal] at hfq; exact ⟨_, _, _, hfq⟩

private theorem bhFilterLocalSmQuery_recvTail_ctLe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (bob : Bool) (sid : SessionId S) (hdr) (q0 qf : (smQT (ℓ := ℓ)).denote)
    (hfq : (bhFilterLocalSmQuery bob sid hdr
      (smQdec (St := GhostState Bytes) q0)).map (smQenc (ℓ := ℓ)) = some qf) (Wc : ℕ)
    (h0 : ∀ tail0, liftVal (Pt := Pt) q0 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0)
    (tail : (smRecvTailTy ℓ Pt).denote) (ht : liftVal (Pt := Pt) qf = .inr (.inr tail)) :
    RecvTailCtLe ℓ Pt Wc tail := by
  obtain ⟨sq', hfil, rfl⟩ := Option.map_eq_some_iff.1 hfq
  rcases q0 with ⟨b0, m, r⟩ | ⟨b0, m0, m1, r⟩ | ⟨b0, c⟩ | ⟨b0, c⟩ | b0
  · cases hfil; cases ht
  · cases hfil; cases ht
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inl (b0, c)) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 <;> rw [hp] at hfil
    · dsimp only [bhFilterLocalSmQuery] at hfil
      split at hfil <;> [cases hfil; (cases hfil; cases ht; exact hc)]
    · cases bob <;>
        simp only [bhFilterLocalSmQuery, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
      all_goals (cases hdec : bhDecodePreKeyMsgE c with
        | none => rw [hdec] at hfil; try cases hfil; try (cases ht; exact hc)
        | some m => rw [hdec] at hfil; dsimp only at hfil; split at hfil <;>
            [ (cases hfil; cases ht; exact aEnc_inner_le hdec hc); cases hfil ])
  · have hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Wc := h0 (.inr (.inl (b0, c))) rfl
    dsimp only [smQdec] at hfil
    cases hp : boolToParty b0 <;> rw [hp] at hfil
    · dsimp only [bhFilterLocalSmQuery] at hfil
      split at hfil <;> [cases hfil; (cases hfil; cases ht; exact hc)]
    · cases bob <;>
        simp only [bhFilterLocalSmQuery, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfil
      all_goals try cases hfil
      cases hdec : bhDecodePreKeyMsgE c with
      | none => rw [hdec] at hfil; cases hfil; cases ht; exact hc
      | some m => rw [hdec] at hfil; dsimp only at hfil; split at hfil <;>
          [ (cases hfil; cases ht; exact aEnc_inner_le hdec hc); cases hfil ]
  · cases hfil; cases ht; exact trivial

theorem tag_recvTailCtLe_of_prep_inr {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (ρ : Env (stepCtx S ℓ Pt Γ')) (act : (activeT S ℓ Pt).denote)
    (h : (prepE (MP := MP) Γ' b qSt).eval (.cons ((topE (MP := MP) Γ').eval ρ) ρ) = .inr act)
    (Wc : ℕ)
    (h0 : ∀ tail0, (ρ.get .zero).2 = .inr (.inr tail0) → RecvTailCtLe ℓ Pt Wc tail0) :
    ∀ tail, act.2.1 = .inr (.inr tail) → RecvTailCtLe ℓ Pt Wc tail := by
  let ρ1 : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') := .cons ((topE (MP := MP) Γ').eval ρ) ρ
  let argE : Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) := .pair (.fst (.fst .v0)) (.snd .v0)
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ1)
  change ((stOps ℓ MP).appLiftE
      (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total) argE).eval ρ1 = .inr act at h
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ1 (unliftVal (argE.eval ρ1)) hx.symm] at h
  have hq0 : (liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ1))).2.2 = (ρ.get .zero).2 :=
    congrArg (fun z => z.2.2) hx
  generalize unliftVal (Pt := Pt) (argE.eval ρ1) = x at h hq0
  obtain ⟨xs, xi, q0⟩ := x
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S b qSt) b.q_total b.q_total).eval
      (.cons (xs, (xi, q0)) .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h; obtain rfl := Sum.inr.inj h; obtain ⟨pg, qf, pctx⟩ := p
    obtain ⟨bob, sid, hdr, hfq⟩ := prepLocalSmE2EE_eval_inr_filter _ _ _ (xs, (xi, q0)) (pg, (qf, pctx)) hr
    exact fun tail ht => bhFilterLocalSmQuery_recvTail_ctLe bob sid hdr q0 qf hfq Wc
      (fun tail0 ht0 => h0 tail0 (hq0.symm.trans ht0)) tail ht
end S_PrepTagFilter

section S_SendStageLeaves
section EpMgmt

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

abbrev epCtx (ℓ : ℕ) (Pt : Type) (R : Ty (e2eSig ℓ)) : List (Ty (atomicSig ℓ Pt)) :=
  liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]

private def epEps (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : AEnv (epCtx ℓ Pt R) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, ((), shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2.2)) .nil)

@[expose] def EpPre (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R)) : Prop :=
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl ρ)).1

abbrev epMgmtLE (R : Ty (e2eSig ℓ)) (Δ qep : ℕ) :
    Expr (KO ℓ MP) (epCtx ℓ Pt R) (liftTy (Pt := Pt) (.opt (e2eGsTy ℓ))) :=
  liftE2EExpr (Pt := Pt)
    (e2eEpMgmtE (O' := drOO ℓ MP) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) Δ qep
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0))

@[expose] def EpMgmtPost (R : Ty (e2eSig ℓ)) (k : ℕ) (ρ : Env (epCtx ℓ Pt R))
    (y : Option (gsAtomicTy ℓ Pt).denote) : Prop :=
  ∀ s1, y = some s1 → EpMgmtShp ℓ k s1 ∧ s1.1 = (envHd (envTl ρ)).1.1

private theorem aExpr_lift_letE_ok {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) (a :: Γ) b)
    (hp : ExprOps IsInlE2EOp (.letE ea eb)) {sa : Shp (liftTy (Pt := Pt) a)}
    (hsa : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 = sa)
    (ha : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2)
    (hb : (aExpr w H (.cons sa ε) (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (.letE ea eb) hp)).2 := by
  change (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).2 ∧
    (aExpr w H (.cons (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) ea hp.1)).1 ε)
      (liftPureAtomicExpr (Pt := Pt) eb hp.2)).2
  rw [hsa]; exact ⟨ha, hb⟩

private theorem aExpr_epMgmt_body2_ok {ℓ w k : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} (s1Shp s0Shp : Shp (gsAtomicTy ℓ Pt))
    (hp : ExprOps IsInlE2EOp
      (e2eGsMk (O' := drOO ℓ MP) (Γ := [e2eGsTy ℓ, .prod (e2eGsTy ℓ) (.prod .bool .bool)] ++ Γ)
        (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0)
        (pSet (e2eGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (e2eGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
        (pSet (e2eGsIdx .v0) (.fst (.snd .v1)) (.nat 0)) (e2eGsTL .v0) (e2eGsTrans .v0)
        (e2eGsChall .v0) (e2eGsComp .v0) (e2eGsMaxAcc .v0) (e2eGsLeaks .v0) (e2eGsCorrs .v0)))
    (hs1Ep : s1Shp.2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32)) (hF : Fits w (k + 2 ^ 32 + 1)) :
    (aExpr w H (.cons s1Shp (.cons (s0Shp, ((), ())) ε)) (liftPureAtomicExpr (Pt := Pt) _ hp)).2 := by
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, pGet, pSet, Expr.v0, Expr.v1,
    liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
  rw [hs1Ep]; simp only [Shp.max, Nat.max_self, true_and, and_true]
  repeat' apply And.intro
  all_goals (unfold Fits at hF ⊢; omega)

private theorem aExpr_leak_ep_ok {ℓ w k : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)} (s0 : Shp (gsAtomicTy ℓ Pt))
    (epE : Expr (drOO ℓ MP) (.prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ) .nat)
    (hp : ExprOps IsInlE2EOp (e2eLeakE (.fst .v0) epE))
    (hs0Ep : s0.2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32)) (hs0Lk : s0.2.2.2.2.2.2.2.2.2.2.1.1 = k)
    (hepOk : (aExpr w H (.cons (s0, ((), ())) ε) (liftPureAtomicExpr (Pt := Pt) epE hp.1.2)).2)
    (hFk1 : Fits w (k + 1)) :
    (aExpr w H (.cons (s0, ((), ())) ε)
        (liftPureAtomicExpr (Pt := Pt) (e2eLeakE (.fst .v0) epE) hp)).1.2.2.2.1 =
      (k + 2 ^ 32, k + 2 ^ 32) ∧
    (aExpr w H (.cons (s0, ((), ())) ε)
        (liftPureAtomicExpr (Pt := Pt) (e2eLeakE (.fst .v0) epE) hp)).2 := by
  unfold e2eLeakE; refine ⟨?_, ?_⟩
  · dsimp only [e2eGsMk, e2eGsEpoch, Expr.v0, Expr.v1, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
    exact hs0Ep
  · refine ⟨⟨trivial, hepOk⟩, ?_, ?_⟩
    · dsimp only [maxOptE, maxN, leN, e2eGsTL, Expr.v0, Expr.v1, liftPureAtomicExpr, aExpr,
        AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      simp only [and_true]
    · dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
        e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      rw [hs0Lk]
      simp only [true_and, and_true]
      exact hFk1

private theorem aExpr_epMgmt_ok {ℓ w k Δ qep : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {H : OpHooks (atomicPureOps ℓ Pt)} {Γ : List (Ty (e2eSig ℓ))}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (hp : ExprOps IsInlE2EOp (e2eEpMgmtE Δ qep sE pE badE))
    (hs1 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) sE hp.1.1)).1 = gsShpK ℓ Pt k)
    (hs2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) sE hp.1.1)).2)
    (hp2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) pE hp.1.2.1)).2)
    (hbad2 : (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) badE hp.1.2.2)).2)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) :
    (aExpr w H ε (liftPureAtomicExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE) hp)).2 := by
  have hFle : ∀ m, m ≤ qep + Δ + k + 2 ^ 33 → Fits w m := fun m hm => by
    unfold Fits at hF ⊢; omega
  unfold e2eEpMgmtE
  refine aExpr_lift_letE_ok (sa := (gsShpK ℓ Pt k, ((), ()))) _ _ hp
    (by show ((aExpr w H ε _).1, ((), ())) = _; rw [hs1]) ⟨hs2, hp2, hbad2⟩ ?_
  have hep : (gsShpK ℓ Pt k).2.2.2.1 = (k + 2 ^ 32, k + 2 ^ 32) := rfl
  have htl : (gsShpK ℓ Pt k).2.2.2.2.2.1 = k + 2 ^ 32 := rfl
  have hlk : (gsShpK ℓ Pt k).2.2.2.2.2.2.2.2.2.2.1.1 = k := rfl
  have hEpNext : ∀ hpN : ExprOps IsInlE2EOp
      (.add (pGet (O' := drOO ℓ MP) (Γ := .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)
        (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)),
      (aExpr w H (.cons (gsShpK ℓ Pt k, ((), ())) ε) (liftPureAtomicExpr (Pt := Pt) _ hpN)).2 := by
    intro hpN
    dsimp only [pGet, e2eGsEpoch, Expr.v0, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    rw [hep]; simp only [Shp.max, Nat.max_self, true_and, and_true]
    exact ⟨hFle 1 (by omega), hFle (k + 2 ^ 32 + 1) (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨trivial, hEpNext _⟩, ?_⟩
    dsimp only [Expr.v0, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    simp only [true_and, and_true]
    exact ⟨⟨hFle 2 (by omega), hFle 0 (by omega)⟩, hFle 2 (by omega), hFle 1 (by omega)⟩
  · refine ⟨⟨hFle qep (by omega), hEpNext _⟩, trivial, ?_⟩
    have hLeak := aExpr_leak_ep_ok (H := H) (ε := ε) (gsShpK ℓ Pt k) _
      hp.2.2.1.2.2.1.2.1 hep hlk (hEpNext _) (hFle (k + 1) (by omega))
    refine ⟨?_, aExpr_epMgmt_body2_ok (k := k) _ (gsShpK ℓ Pt k) _ ?_
      (hFle (k + 2 ^ 32 + 1) (by omega))⟩
    · refine ⟨⟨trivial, ?_⟩, hLeak.2, trivial⟩
      dsimp only [e2eSafeChE, healedByE, pGet, e2eGsEpoch, e2eGsTL, leN, Expr.v0, Expr.v1,
        liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, liftCtx, liftVar, liftTy]
      rw [htl]; simp only [true_and, and_true]
      exact ⟨hFle Δ (by omega), hFle (k + 2 ^ 32 + Δ) (by omega)⟩
    · have hmax : ∀ a b : Shp (gsAtomicTy ℓ Pt),
          (Shp.max (gsAtomicTy ℓ Pt) a b).2.2.2.1 =
            (max a.2.2.2.1.1 b.2.2.2.1.1, max a.2.2.2.1.2 b.2.2.2.1.2) := fun _ _ => rfl
      change (Shp.max (gsAtomicTy ℓ Pt) _ (gsShpK ℓ Pt k)).2.2.2.1 = _
      rw [hmax, hLeak.1, hep]; simp only [Nat.max_self]
  · refine ⟨?_, trivial, trivial⟩
    dsimp only [pGet, e2eGsEpoch, Expr.v0, liftPureAtomicExpr, aExpr,
      AEnv.get, AEnv.get_zero, liftCtx, liftVar, liftTy]
    simp only [and_true]; exact hFle qep (by omega)

theorem epMgmt_keok (R : Ty (e2eSig ℓ)) (hR : noTbl (liftTy (Pt := Pt) R) = true)
    (k Δ qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hF : Fits w (qep + Δ + k + 2 ^ 33)) {P : Env (epCtx ℓ Pt R) → Prop}
    (hP : ∀ ρ, P ρ → EpPre R k ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (epMgmtLE (MP := MP) R Δ qep)
      (fun ρ y => EpMgmtPost (Pt := Pt) R k ρ y) 0 := by
  let Γ0 := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]
  have hno : noOpE (e2eEpMgmtE (O' := drOO ℓ MP) (Γ := Γ0) Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) =
      true := rfl
  have hp : ExprOps IsInlE2EOp
      (e2eEpMgmtE (O' := drOO ℓ MP) (Γ := Γ0) Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)) :=
    noOpE_exprOps _ hno
  have hp' := isPure_liftE2E (Pt := Pt) _ hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) _ hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 (sessPureHooks ℓ Pt)
    (sessPureHooks_sound ℓ Pt hPt) (epEps R k) _ hp'
    (fun ρ h _ => by
      have hg := hP ρ h
      match ρ, hg with
      | .cons _ (.cons _ .nil), hg =>
        exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨hg, trivial, sat_shpOf (aEnc ℓ Pt) _ _ hR⟩, trivial⟩)
    (fun _ _ _ => by
      rw [heq]
      exact aExpr_epMgmt_ok (k := k) (.fst .v1) (.fst (.snd .v1)) (.snd .v0) hp rfl trivial
        trivial trivial hF)
    (by rw [heq]; exact exprOps_liftPure_of_noOp _ hno hp)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le)
    (fun ρ h _ _ s1 hs => by
      have hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
          ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) (.fst (.v1 : Expr (drOO ℓ MP) Γ0 _))).eval ρ) := by
        rw [env_eta_cons ρ, env_eta_cons (envTl ρ)]; exact hP ρ h
      refine ⟨CompRegimeKindShp.sat_e2eEpMgmtE (MP := MP) Δ qep (Γ := Γ0)
          (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 hs, ?_⟩
      have hst := CompRegimeKindDrSem.epMgmt_st (MP := MP) Δ qep
        (Γ := Γ0) (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ s1 hs
      rw [env_eta_cons ρ, env_eta_cons (envTl ρ)] at hst ⊢
      exact hst)

end EpMgmt
end S_SendStageLeaves

section S_IjLeavesKEOK
section IjLeavesScoped
open CryptoVerification.E2E.Costed (BV256 GhostStT PlainT)
section LoopFilter

private theorem shp_max_zero_right {S₀ : Sig} (t : Ty S₀) (s : Shp t) :
    Shp.max t s (Shp.zero t) = s := by induction t <;> simp [Shp.max, Shp.zero, *]

private theorem shp_max_zero_left {S₀ : Sig} (t : Ty S₀) (s : Shp t) :
    Shp.max t (Shp.zero t) s = s := by induction t <;> simp [Shp.max, Shp.zero, *]

private theorem shp_max_idem {S₀ : Sig} (t : Ty S₀) (s : Shp t) :
    Shp.max t s s = s := by induction t <;> simp [Shp.max, *]

private theorem shp_sub_self {S₀ : Sig} (t : Ty S₀) (s : Shp t) :
    Shp.sub t s s = Shp.zero t := by induction t <;> simp [Shp.sub, Shp.zero, *]

private theorem shp_addMul_zero {S₀ : Sig} (t : Ty S₀) (s : Shp t) (j : ℕ) :
    Shp.addMul t s j (Shp.zero t) = s := by induction t <;> simp [Shp.addMul, Shp.zero, *]

private theorem loopOk_filter_list {S₀ : Sig} {w : ℕ} (t : Ty S₀) (elemShp : Shp t)
    (m : ℕ) (hm : Fits w (m + 1)) (Pcond : Shp (.list t) → Prop) (hcond : ∀ s, Pcond s) :
    loopOk (.list t)
      (fun s : Shp (.list t) =>
        (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
         Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True))
      ((0 : ℕ), Shp.zero t) m (fun _ => True) := by
  let B : Shp (.list t) → Shp (.list t) × Prop := fun s =>
    (Shp.max (.list t) (s.1 + 1, Shp.max t elemShp s.2) s,
     Pcond s ∧ (True ∧ True ∧ Fits w (s.1 + 1)) ∧ True)
  have hInv : Shp.max (.list t) ((0 : ℕ), Shp.zero t) (B ((0 : ℕ), Shp.zero t)).1 = (1, elemShp) := by
    show (Max.max 0 (Max.max 1 0),
      Shp.max t (Shp.zero t) (Shp.max t (Shp.max t elemShp (Shp.zero t)) (Shp.zero t))) = _
    simp [shp_max_zero_right, shp_max_zero_left]
  have hSub : Shp.sub (.list t) (B ((1 : ℕ), elemShp)).1 ((1 : ℕ), elemShp) = (1, Shp.zero t) := by
    show (Max.max 2 1 - 1, Shp.sub t (Shp.max t (Shp.max t elemShp elemShp) elemShp) elemShp) = _
    simp [shp_max_idem, shp_sub_self]
  have hAdd : ∀ r : ℕ, Shp.addMul (.list t) ((1 : ℕ), elemShp) r ((1 : ℕ), Shp.zero t) =
      (1 + r, elemShp) := fun r => by
    show (1 + r * 1, Shp.addMul t elemShp r (Shp.zero t)) = _; simp [shp_addMul_zero]
  refine Or.inr ⟨trivial, fun j hj => ?_⟩
  change (B (Shp.addMul (.list t) _ j (Shp.sub (.list t) (B _).1 _))).2 ∧
    Shp.Le (.list t) (B (Shp.addMul (.list t) _ j (Shp.sub (.list t) (B _).1 _))).1
      (Shp.addMul (.list t) _ (j + 1) (Shp.sub (.list t) (B _).1 _))
  rw [hInv, hSub, hAdd j, hAdd (j + 1)]
  refine ⟨⟨hcond _, ⟨trivial, trivial, by simp only [Fits] at hm ⊢; omega⟩, trivial⟩, ?_⟩
  show Max.max ((1 + j) + 1) (1 + j) ≤ 1 + (j + 1) ∧
    Shp.Le t (Shp.max t (Shp.max t elemShp elemShp) elemShp) elemShp
  rw [shp_max_idem, shp_max_idem]
  exact ⟨by omega, Computational.Proofs.WordRAM.Compile.NatRange.le_refl t elemShp⟩

end LoopFilter

abbrev e2eRecvOutT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod GhostStT (.prod .nat (.prod .nat PlainT))

abbrev ijLeafCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), BV256,
   .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

abbrev dlAccCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .opt (e2eRecvOutT ℓ), BV256,
   e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ,
   e2eTTop ℓ, e2eTTop ℓ]

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem envFitsW_get {S₀ : Sig} {w₀ : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (ρ : Env Γ),
      EnvFitsW w₀ enc ρ → ∀ v : Var Γ t, ValFitsW w₀ enc t (ρ.get v)
  | _ :: _, _, .cons _ _, h, .zero => h.1
  | _ :: _, _, .cons _ ρ, h, .succ v => envFitsW_get ρ h.2 v

private theorem keok_liftNoOp_zero (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ε : Env (liftCtx (Pt := Pt) Γ) → AEnv (liftCtx (Pt := Pt) Γ)) (e : Expr (drOO ℓ MP) Γ t)
    (hno : noOpE e = true)
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) (ε ρ) ρ)
    (hok : ∀ (hp : ExprOps IsInlE2EOp e) ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      (aExpr w (compPureGateHooks w 0 0 3839 0 H) (ε ρ) (liftPureAtomicExpr (Pt := Pt) e hp)).2) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) (fun _ _ => True) 0 := by
  have hp : ExprOps IsInlE2EOp e := noOpE_exprOps e hno
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  refine KEOK.pure_aExpr_cost_dep hWin 0 0 3839 0 0 H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (fun ρ h0 hρ => by rw [heq]; exact hok hp ρ h0 hρ)
    (by rw [heq]; exact exprOps_liftPure_of_noOp e hno hp)
    (by rw [liftE2EExpr_cost]; exact (Nat.zero_mul _).le) (fun _ _ _ _ => trivial)

private abbrev ijMinCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private abbrev dlMinCtx (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [e2eRecvOutT ℓ, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ)]

private def ren2G {S₀ : Sig} {a b : Ty S₀} {Γ : List (Ty S₀)}
    (v0 : Var Γ a) (v1 : Var Γ b) : ∀ {u}, Var [a, b] u → Var Γ u
  | _, .zero => v0
  | _, .succ .zero => v1

private def ren3G {S₀ : Sig} {a b c : Ty S₀} {Γ : List (Ty S₀)}
    (v0 : Var Γ a) (v1 : Var Γ b) (v2 : Var Γ c) : ∀ {u}, Var [a, b, c] u → Var Γ u
  | _, .zero => v0
  | _, .succ .zero => v1
  | _, .succ (.succ .zero) => v2

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_ren2 {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {k : ℕ}
    (vOut : Var Γ (e2eRecvOutT ℓ)) (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1)
    {eMin : Expr (drOO ℓ MP) (ijMinCtx ℓ) t}
    (hMin : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) eMin) (fun _ _ => True) 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (renExpr (ren2G vOut vGsArg) eMin)) (fun _ _ => True) 0 := by
  rw [liftE2EExpr_renExpr _ (ren2G vOut vGsArg) (ren2G (liftVar vOut) (liftVar vGsArg))
    (fun {_} v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)]
  refine KEOK.renExpr (ren2G (liftVar vOut) (liftVar vGsArg)) hMin fun ρ' hp' hρ' =>
    ⟨.cons (ρ'.get (liftVar vOut)) (.cons (ρ'.get (liftVar vGsArg)) .nil), hP ρ' hp',
      ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
      (fun {_} v => by rcases v with _ | _ | v <;> first | rfl | nomatch v),
      fun _ _ => trivial⟩

private def ijMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (ijMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)).2) .nil)

omit [DecidableEq Pt] [Zero Pt] in
private theorem ijMinEps_sat {k : ℕ} (ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)))
    (hgs : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1) :
    EnvSat (aEnc ℓ Pt) (ijMinEps k ρ) ρ := by
  match ρ, hgs with
  | .cons _ (.cons _ .nil), hgs =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

private def dlMinEps (k : ℕ) (ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ))) :
    AEnv (liftCtx (Pt := Pt) (dlMinCtx ℓ)) :=
  .cons (shpOf (aEnc ℓ Pt) _ (envHd ρ))
    (.cons (shpOf (aEnc ℓ Pt) _ (envHd (envTl ρ)))
      (.cons (gsShpK ℓ Pt k, shpOf (aEnc ℓ Pt) _ (envHd (envTl (envTl ρ))).2) .nil))

private abbrev ijTrivMinE (q : ℕ) : Expr (drOO ℓ MP) (ijMinCtx ℓ) .bool :=
  e2eTrivialE (O' := drOO ℓ MP) (Γ := ijMinCtx ℓ) q (2 + 1) (.fst .v1)
    (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))

private abbrev ijAccMinE (q : ℕ) :=
  Expr.pair (O := drOO ℓ MP) (Γ := ijMinCtx ℓ)
    (smRRecvE (stT := GhostStT)
      (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.some (.snd (.snd (.snd .v0)))))))
    (e2eAcceptE q (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
      (.pair (otherE (.fst (.snd .v1))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))

private abbrev dlAccMinE (q : ℕ) :=
  Expr.pair (O := drOO ℓ MP) (Γ := dlMinCtx ℓ)
    (smRRecvE (stT := GhostStT)
      (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.ite (e2eChallContainsE q (.fst .v2) (e2eRecPos .v1))
          .none (.some (.snd (.snd (.snd .v0))))))))
    (e2eAcceptE q (.fst .v2) (.fst (.snd .v2)) (.fst .v0) (e2eRecPos .v1))

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_lift_eq {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    {e₁ e₂ : Expr (drOO ℓ MP) Γ t} (h : e₁ = e₂)
    (h2 : KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e₂) Q B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e₁) Q B :=
  h ▸ h2

local macro "acc_aexpr_tac" hFq:ident hm:ident : tactic => `(tactic| (
  dsimp only [ijAccMinE, dlAccMinE, otherE, boolEq, posSender, pGet, pSet, maxN, leN, posEq,
    posEpoch, posIdx, maxAccSet, maxAccGet, smRRecvE, recvResultAccE, e2eChallContainsE,
    e2eAcceptE, e2eDeleteE, e2eRecPos, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
    e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0,
    Expr.v1, Expr.v2, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    ijMinEps, dlMinEps, gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
  and_intros
  all_goals first | trivial | (simp only [Fits] at $hFq:ident ⊢; omega) |
    exact loopOk_filter_list _ _ _ $hm _ (fun _ => by trivial)))

private theorem ijTriv_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (ijTrivMinE (MP := MP) q)) (fun _ _ => True) 0 :=
  keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (ijMinEps k) _ rfl
    (fun ρ hgs _ => ijMinEps_sat ρ hgs)
    (fun _ _ _ _ => by
      dsimp only [ijTrivMinE, orE, otherE, boolEq, posSender, posEpoch, posIdx, posEq, healedByE,
        leN, e2eTrivialE, e2eCompContainsE, e2eGsComp, e2eGsTrans, e2eGsTL, e2eRecPos, Expr.v0,
        Expr.v1, liftPureAtomicExpr, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ, ijMinEps,
        gsShpK, kindUniformShp, liftCtx, liftVar, liftTy]
      and_intros
      all_goals first | trivial | (simp only [Fits] at hFq ⊢; omega))

private theorem ijAcc_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (ijMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (ijAccMinE (MP := MP) q)) (fun _ _ => True) 0 := by
  have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
  exact keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (ijMinEps k) _ rfl
    (fun ρ hgs _ => ijMinEps_sat ρ hgs) (fun _ _ _ _ => by acc_aexpr_tac hFq hm)

private theorem dlAcc_min_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33)) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ : Env (liftCtx (Pt := Pt) (dlMinCtx ℓ)) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl ρ))).1)
      (liftE2EExpr (Pt := Pt) (dlAccMinE (MP := MP) q)) (fun _ _ => True) 0 := by
  have hm : Fits w (min q k + 1) := by simp only [Fits] at hFq ⊢; omega
  exact keok_liftNoOp_zero (sessPureHooks ℓ Pt) (sessPureHooks_sound ℓ Pt hPt) (dlMinEps k) _ rfl
    (fun ρ hgs _ => match ρ, hgs with
      | .cons _ (.cons _ (.cons _ .nil)), hgs =>
        ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
          ⟨hgs, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩)
    (fun _ _ _ _ => by acc_aexpr_tac hFq hm)

theorem ijAcc_keok_gen (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {Γ : List (Ty (e2eSig ℓ))}
    (vOut : Var Γ (e2eRecvOutT ℓ)) (vGsArg : Var Γ (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)))
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hP : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (ρ.get (liftVar vGsArg)).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := drOO ℓ MP)
          (smRRecvE (stT := GhostStT)
            (.some (recvResultAccE (.fst (.snd (.var vOut)))
              (.fst (.snd (.snd (.var vOut)))) (.some (.snd (.snd (.snd (.var vOut))))))))
          (e2eAcceptE q (.fst (.var vGsArg)) (.fst (.snd (.var vGsArg))) (.fst (.var vOut))
            (.pair (otherE (.fst (.snd (.var vGsArg))))
              (.pair (.fst (.snd (.var vOut))) (.fst (.snd (.snd (.var vOut)))))))))
      (fun _ _ => True) 0 :=
  keok_lift_eq (e₂ := renExpr (ren2G vOut vGsArg) (ijAccMinE (MP := MP) q)) rfl
    (keok_ren2 vOut vGsArg hP (ijAcc_min_keok k q hPt hFq))

theorem ijTriv_keok (k q qep : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (ijLeafCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ)))).1 ∧
        (envHd ρ).2.1 ≤ k + 1 ∧ (envHd ρ).2.2.1 ≤ 2 ^ 32) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (e2eTrivialE (O' := drOO ℓ MP) (Γ := ijLeafCtx ℓ) q (2 + 1) (.fst .v3)
          (.pair (otherE (.fst (.snd .v3)))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))))
      (fun _ _ => True) 0 :=
  keok_lift_eq (e₂ := renExpr (ren2G (Γ := ijLeafCtx ℓ) .zero (.succ (.succ (.succ .zero))))
      (ijTrivMinE (MP := MP) q)) rfl
    (keok_ren2 (Γ := ijLeafCtx ℓ) .zero (.succ (.succ (.succ .zero)))
      (fun ρ hp => by
        have hg := (hP ρ hp).1
        match ρ, hg with | .cons _ (.cons _ (.cons _ (.cons _ _))), hg => exact hg)
      (ijTriv_min_keok k q hPt (by simp only [Fits] at hFq ⊢; omega)))

theorem dlAcc_keok (k q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + k + 2 ^ 33))
    {P : Env (liftCtx (Pt := Pt) (dlAccCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
        (envHd (envTl (envTl (envTl (envTl ρ))))).1) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (O := drOO ℓ MP) (Γ := dlAccCtx ℓ)
          (smRRecvE (stT := GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3))
                .none (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3))))
      (fun _ _ => True) 0 := by
  let v0 : Var (dlAccCtx ℓ) (e2eRecvOutT ℓ) := .zero
  let v3 : Var (dlAccCtx ℓ) (e2eRecTy ℓ) := .succ (.succ (.succ .zero))
  let v4 : Var (dlAccCtx ℓ) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ)) := .succ (.succ (.succ (.succ .zero)))
  refine keok_lift_eq (e₂ := renExpr (ren3G v0 v3 v4) (dlAccMinE (MP := MP) q)) rfl ?_
  rw [liftE2EExpr_renExpr _ (ren3G v0 v3 v4) (ren3G (liftVar v0) (liftVar v3) (liftVar v4))
    (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)]
  refine KEOK.renExpr (ren3G (liftVar v0) (liftVar v3) (liftVar v4)) (dlAcc_min_keok k q hPt hFq)
    fun ρ' hp' hρ' =>
    ⟨.cons (ρ'.get (liftVar v0)) (.cons (ρ'.get (liftVar v3)) (.cons (ρ'.get (liftVar v4)) .nil)),
      by have hg := hP ρ' hp'; match ρ', hg with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), hg => exact hg,
      ⟨envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, envFitsW_get ρ' hρ' _, trivial⟩,
      (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
      fun _ _ => trivial⟩

end Leaves
end IjLeavesScoped
end S_IjLeavesKEOK

abbrev spqrAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) (op : AtomicSpqrKemOp) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  .inr (.inr (.inr (.inl op)))

theorem spqrAOp_tabled (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (op : AtomicSpqrKemOp) :
    (modelRawTbl ℓ Pt (keyIndSpec S) MP (spqrAOp ℓ MP op)).isSome = true := rfl

abbrev spqrKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨spqrAOp ℓ MP op, spqrAOp_tabled S ℓ Pt MP op⟩)

section Certs

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : KindQDom S ℓ w Pt MP hWin)

@[expose] def SpqrQryOK (op : AtomicSpqrKemOp) (N Bq : ℕ) : Prop :=
  ∀ x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (spqrKTag S ℓ Pt MP w hWin op)).denote,
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N →
    qc.XQ (spqrKTag S ℓ Pt MP w hWin op) x + 6 ≤ Bq ∧ Q_dom (spqrKTag S ℓ Pt MP w hWin op) x

@[expose] def SpqrRecvQry (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) : Prop :=
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainFromVn 6100000 BqFromVn ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainAddEpoch 6100000 BqAdd ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 1024 BqNk ∧
  SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrChainNextKey 6100000 BqNkF ∧
  ∀ W : ℕ, SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (W + 2 ^ 21) (BqBraid W)

@[expose] def spqrRecvSlope : ℕ := 16
@[expose] def spqrRecvJoinK : ℕ := 10200000000
@[expose] def spqrRecvGlueK : ℕ := 2 ^ 30
@[expose] def spqrRecvResA : ℕ := 10000000000
@[expose] def spqrRecvAddA : ℕ := 10000000000
@[expose] def spqrRecvCrkA : ℕ := 10000000000
@[expose] def spqrRecvPrepA : ℕ := 2 ^ 16

@[expose] def spqrRecvConstK : ℕ :=
  spqrRecvJoinK + spqrRecvGlueK + 2 * spqrRecvResA + spqrRecvAddA + spqrRecvCrkA + spqrRecvPrepA

@[expose] def spqrRecvBudget (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ) (W : ℕ) :
    ℕ :=
  BqNeg + BqBraid W + 2 * BqFromVn + BqAdd + 25100 * BqNk + BqNkF + spqrRecvSlope * W +
    spqrRecvConstK

@[expose] def SpqrRecvKCOKStmt : Prop :=
  ∀ [Inhabited Pt] [Zero Pt], ℓ < 10 ^ 6 → cap ≤ 2 ^ 30 →
  (∀ p : Pt, (BitCodec.encode p).length ≤ 768) →
  ∀ (BqNeg BqFromVn BqAdd BqNk BqNkF : ℕ) (BqBraid : ℕ → ℕ),
    SpqrRecvQry S ℓ w Pt MP hWin qc Q_dom BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid →
  ∀ (W_msg : ℕ), Fits w (16 * w * (W_msg + 64)) →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25 ∧ bLen ℓ Pt x.2 ≤ W_msg) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e))
      (fun _ y => Sat (aEnc ℓ Pt)
        (.opt (.prod (_root_.ReductionDsl.B 32) (.opt _root_.ReductionDsl.BV256)))
        ((11000, 9 * 352000 + 1), (1, 256)) y)
      (Be + spqrRecvBudget BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid W_msg)

end Certs

section QueryCode17Sharp

private def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

private theorem flatSer_noNat_time_le {S₀ : Sig} [SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, _, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, _, _ => by
      simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ => Bool.noConfusion hnn
  | .opt _, _, _, _, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, hnn, π, .inl a => by
      obtain ⟨ht, _⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, _⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [true]) a
      have hm := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, hnn, π, .inr b => by
      obtain ⟨_, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨_, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) b
      have hm := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega

private theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, signalHdrT, noTblConstB]; omega)
    · cases og <;> (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64,
        BV128, BV256, BV512, PlainT, noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8, U32, U64, BV128,
          BV256, BV512, PlainT, spqrParamsT, spqrVnT, spqrDirT, spqrPrevEntryT, spqrEpochLinkT,
          spqrChainT, noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT, noTblConstB]; omega
    · dsimp only [sessDomTy, PK, noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblConstB] <;> omega
    · dsimp only [sessDomTy, noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_nil] at hc1 ⊢
  omega

private theorem e2eOpSer_io_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type}
    {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hio : isIOOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 900 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | _))
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion hio
  · exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.curve .checkRatchetKeyOnCurve) rfl rfl rfl x
  · exact Bool.noConfusion hio
  · exact Bool.noConfusion hio
  · have hnh_os : isNonHmacSessOp (.sym os) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    have hnn_os : tyFlatNoNat (sessDomTy ℓ Pt (.sym os)) = true := by
      cases os <;> first | exact Bool.noConfusion hio | rfl
    exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
      (.sym os) rfl hnh_os hnn_os x
  · cases osp <;> first | exact Bool.noConfusion hio |
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrBraidRecv) rfl rfl rfl x
  · exact Bool.noConfusion hio

@[expose] def xqOpK (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) : ℕ :=
  if isDynAnsE2EOp o = true then 186 * 8193 + 2 ^ 19 + 4096
  else 10001 * (e2eOpGuardCap ℓ o + 1) + 2 ^ 21 + 4096

theorem xq17_io_op_cap_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hio : isIOOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
        + 3400 * ℓ + xqOpK ℓ o := by
  let Bij := compKindBij S ℓ Pt MP w (hwPos hWin)
  let g0 : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag := .inl (.inl ⟨o, ho⟩)
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  have hnh : isNonHmacE2EOp o = true := by
    rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;> try exact Bool.noConfusion hio
    · cases oc <;> rfl
    · cases os <;> first | exact Bool.noConfusion hio | rfl
    · cases osp <;> first | exact Bool.noConfusion hio | rfl
  have hpowF : isPow8E2EOp o = false := by
    rcases o with (_ | _) | ((_ | _) | _ | (_ | _)) <;> first | exact Bool.noConfusion hio | rfl
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  have ht24 := e2eOpSer_io_time_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh hio x
  rw [hb] at ht24
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  by_cases hdyn : isDynAnsE2EOp o = true
  · have hk := e2eOpCod_dyn_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho hdyn
    have hcap_le : e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192 := by
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpGuardCap]; omega)
    have hraw_eq : ∀ n, e2eOpRawExt ℓ o n = n + 18 * ℓ + 2 ^ 18 := fun n => by
      rcases o with (_ | _) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
      cases os <;> first | exact Bool.noConfusion hdyn | rfl
    have hmul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
          (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
          (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
        186 * (18 * ℓ + 8193) :=
      Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
    simp +zeta only [xqOpK, hdyn, ↓reduceIte, compKindQueryCode, hnh, ↓reduceDIte, hpowF,
      Bool.false_eq_true, hraw_eq, ndesTD]
    dsimp only [Bij, compKindBij, g0] at ht24 hmul ⊢; omega
  · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
    have hk := e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho
    have hraw : ∀ n, e2eOpRawExt ℓ o n ≤ 2 ^ 20 := fun n => by
      rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;> try exact Bool.noConfusion hio
      · cases oc <;> first | exact Bool.noConfusion hio | (dsimp only [e2eOpRawExt]; omega)
      · cases os <;> first | exact Bool.noConfusion hio | exact Bool.noConfusion hdynF |
          (dsimp only [e2eOpRawExt]; omega)
      · cases osp <;> first | exact Bool.noConfusion hio | (dsimp only [e2eOpRawExt]; omega)
    have hhr := hraw (BitCodec.encode (Bij.toQ g0 x)).length
    have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
    simp +zeta only [xqOpK, hdynF, Bool.false_eq_true, ↓reduceIte, compKindQueryCode, hnh,
      ↓reduceDIte, hpowF, ndesTD]
    dsimp only [Bij, compKindBij, g0] at ht24 hhr hmul ⊢; omega

section XqOpConsts
variable (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

theorem xqOpK_spqrBraidRecv :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inr (.inl .spqrBraidRecv)))) = 10488919825 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num

theorem xqOpK_aes256CbcDec :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .aes256CbcDec))) = 2052282 := by
  simp only [xqOpK, isDynAnsE2EOp, ↓reduceIte]; norm_num

theorem xqOpK_signalMsgVerifyMac :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl .signalMsgVerifyMac))) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num

theorem xqOpK_checkRatchetKeyOnCurve :
    xqOpK ℓ (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl (.inr .checkRatchetKeyOnCurve)) = 12352273 := by
  simp only [xqOpK, isDynAnsE2EOp, e2eOpGuardCap, Bool.false_eq_true, ↓reduceIte]; norm_num
end XqOpConsts
end QueryCode17Sharp

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
