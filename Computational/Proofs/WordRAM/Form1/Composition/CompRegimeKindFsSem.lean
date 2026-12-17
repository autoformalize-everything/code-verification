/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.RouterMacroCerts
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Halted-Kind `GsTransWF` & `FinishStart` Semantics/Shape/Cert Regime (`CompRegimeKindFsSem`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates all 7 `Ext=0`
`HaltedKindGsTransWF` + `HaltedKindFinishStart*` modules (`Sem`, `BodyStmt`, `Body`, `SemNF`,
`Shp`, `Cert`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem

open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eDeleteE e2eEpMgmtE e2eGsB e2eGsEpoch e2eGsIdx e2eGsMk e2eGsSetWin e2eGsTrans e2eGsTy
  e2eLeakE e2eRecCt e2eRecMk e2eRecPos e2eRecTy e2eRecordE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  dummyR1E dummyR2E dummyR3E dummySmQE e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy
  haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC ijCoreUnlifted wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  drTrSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy
  finishSpkWithPqrClampedBodyE finishStartSpkHaltedClampedE honestWireEntryT
  initKemFailSessionTrackE2EE initKemTrackE2EE initV1BraidStE2EE kemTrackT liftE2EExpr_eval
  liftLet1E sessHTy snocAtomicE spkBodyArgTy wk1E)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eAny eCaseOpt eFind eLet v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhE2EGuardE drvBase drvInstMeta drvInsts
  drvSetInstsAndMetaE finishStartSlotE initFixedSpkAliceE initFixedSpkBobE initFixedSpkGsE
  listSnocE mbSends)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp wk1Comp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (GsTransWF
  KindOK.post_and KindQDom finishStartCtx)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (KESuppNF.pair_reassoc)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drIe drOO env_get_succ
  env_get_zero eval_lift_letE_pair ite_some kePairL kePairR ksBindT ksCaseOptT ksIteT ksRetNone
  qFree_lift_noOp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (runCore5_ksupp
  runCore6_ksupp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.conseq KEOK.conseq
  ghostSnapWFW_sat_ghostSt lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrSendWireHyp
  drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (CSuppNF.bind CSuppNF.ret
  CSuppNF.wk1 KESuppNF KESuppNF.and KESuppNF.conseq KSupp KSuppNF KSuppNF.bind KSuppNF.conseq
  kESuppNF_iff_cSuppNF kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.caseOpt
  KESuppNF.ite KESuppNF.pair KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.fst
  KESuppNF.letE KESuppNF.mem KESuppNF.of_qFree KESuppNF.snd KESuppNF.some eval_mem_supp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (codecShp sat_fin
  sat_keyIndR_of_encode_le sat_pu32 sat_sid)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (KindReachSem
  kindDrvShpK kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compOps_isPure_liftE_kind
  inlR_renameM lowerKindC_ret lowerKindE pureifyComp pureifyComp_eq_of_eq pureifyComp_wk1
  pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KindReach
  ghostSnapWFW_mono kindSessHShp kindSessHShp_le kindUniformShp kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KESuppNF.wkTop1 fsCtx
  sat_tightShp tightShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR
  hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (sat_bv256 sat_idKey sat_u64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoGames.SM (otherE pGet posTy)
open _root_.CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (B BV256 Comp Env Expr Ops Sig Ty Var atomicE2EOps atomicSig bits
  e2eKeyIndTargetIface ghostJoinEval keyIndRdec liftRen)
open _root_.SignalPqxdh (Primitives QueryBudget Setup SetupFits32 keyIndSpec)

section S_GsTransWF
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
section Helpers

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "EB" => CryptoVerification.E2E.Costed.B
set_option hygiene false in
local notation "EG" => CryptoVerification.E2E.Costed.GhostStT
set_option hygiene false in
local notation "EP" => CryptoVerification.E2E.Costed.PlainT
set_option hygiene false in
local notation "SMR" => _root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt)
  (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt))

private theorem foldr_filter_mem {α : Type} (p : α → List α → Bool) :
    ∀ ys : List α, ∀ z ∈ ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) [], z ∈ ys
  | [] => fun _ h => nomatch h
  | x :: ys => by
    have ih := foldr_filter_mem p ys
    dsimp only [List.foldr]; split_ifs
    · exact fun z hz => (List.mem_cons.1 hz).elim (fun h => h ▸ List.mem_cons_self)
        (fun hz => List.mem_cons_of_mem x (ih z hz))
    · exact fun z hz => List.mem_cons_of_mem x (ih z hz)

omit [BitCodec Pt] in
private theorem gsTransWF_epMgmt {Γ : List (Ty (e2eSig ℓ))} (Δ qep : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p bad : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    GsTransWF ℓ s1 := by
  unfold e2eEpMgmtE at h; rw [eval_lift_letE_pair] at h
  generalize (liftE2EExpr (Pt := Pt) s).eval ρ = s0 at hs h
  generalize (liftE2EExpr (Pt := Pt) (.pair p bad)).eval ρ = pb0 at h
  dsimp only [liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero] at h
  rcases ite_some h with h | h <;> rcases ite_some h with h | h
  · cases h
  · obtain rfl := Option.some.inj h.symm
    dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
    have hif : ∀ (c : Bool) (a b : (gsAtomicTy ℓ Pt).denote),
        GsTransWF ℓ a → GsTransWF ℓ b → GsTransWF ℓ (if c = true then a else b) := by
      intro c a b ha hb; cases c <;> assumption
    refine hif _ _ _ ?_ hs
    dsimp only [e2eLeakE, e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
      env_get_zero, env_get_succ]
    exact hs
  · cases h
  · obtain rfl := Option.some.inj h.symm; exact hs

omit [BitCodec Pt] in
private theorem gsTransWF_record {Γ : List (Ty (e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ EG) (pos : Expr (drOO ℓ MP) Γ posTy)
    (msg : Expr (drOO ℓ MP) Γ EP) (ct : Expr (drOO ℓ MP) Γ (EB 32))
    (isChall : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (hct : ((liftE2EExpr (Pt := Pt) ct).eval ρ).length ≤ 2 * ℓ + 130000) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct isChall)).eval ρ) := by
  unfold e2eRecordE
  dsimp only [e2eRecMk, e2eRecCt, e2eGsMk, e2eGsTrans, Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
    liftVar, Expr.eval, Env.get]
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hct
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr; exact hs r0 (List.mem_of_mem_take hr0)

omit [BitCodec Pt] in
private theorem gsTransWF_accept (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ EG) (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  unfold e2eAcceptE e2eDeleteE
  dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get]
  exact fun r hr => hgs0 r (List.mem_of_mem_take (foldr_filter_mem _ _ r hr))

omit [BitCodec Pt] in
private theorem gsTransWF_setWin {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (wE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (h : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eGsSetWin sE wE)).eval ρ) := h

omit [BitCodec Pt] in
private theorem gsTransWF_afterCorr {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (h : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (e2eAfterCorrAllowedE sE pE)).eval ρ) := by
  unfold e2eAfterCorrAllowedE e2eLeakE
  dsimp only [e2eGsMk, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  exact h

private theorem finishHaltedSendBody_gsTransWF {hw : 0 < w}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (q : ℕ) {Δctx : List AT}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      (∀ v, (envHd ρ).1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ (envHd ρ).2.1) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
    (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact (hPre _ hp.1).2)
    (ksBindT (ksIteT
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).2)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨_, _⟩⟩⟩; exact (hPre _ hp.1).1 v hp.2.symm)))

private theorem sendArm_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (q : ℕ)
    {inRest : Ty (e2eSig ℓ)} {argRest : AT} {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool argRest))
    (inE : Expr KO (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool argRest)) :: Γ)
      (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)))
    (hqIn : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) inE = true)
    (hinFst : ∀ ρ, (inE.eval ρ).1 = (envHd ρ).1)
    (stageC : Comp (drOO ℓ MP) (drIe ℓ) [.prod (e2eGsTy ℓ) inRest]
      (.opt (.prod CryptoVerification.E2E.Costed.BV512 (.prod (EB 32) (e2eGsTy ℓ)))))
    (hStage : KSuppNF S ℓ MP w hw A
      (fun (ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)]) => GsTransWF ℓ (envHd ρ).1)
      (liftE2ECoinComp KI rfl stageC) (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2))
    (hin : KESuppNF S ℓ MP w hw A P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w hw A P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (appLiftC KI rfl stageC inE)
          (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
              (encT := MP.sp.encT) KI q))))
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine KSuppNF.bind (KESuppNF.pair_reassoc argE hin) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2)
    (KSuppNF.appLiftC (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)).denote) =>
        GsTransWF ℓ x.1)
      (KESuppNF.of_qFree hqIn fun ρ hp => by
        cases ρ
        rw [hinFst]
        exact hp.2)
      (hStage.conseq (fun _ ⟨_, _, hx⟩ => hx) fun _ _ _ h => h) fun _ _ _ _ _ h => h) ?_
  refine KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, j.1 = some v → GsTransWF ℓ v.2.2) ∧ GsTransWF ℓ j.2.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.2, hp.1.2⟩)
    (finishHaltedSendBody_gsTransWF q fun _ hp => hp.2)

private theorem sendStageTail_gsTransWF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eGsTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → GsTransWF ℓ (envHd ρ))
    (argE : Expr (drOO ℓ MP) (e2eGsTy ℓ :: Γ) (e2eSendCallInTy ℓ))
    (pE : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) .bool)
    (posE : Expr (drOO ℓ MP) _ posTy) (msgE : Expr (drOO ℓ MP) _ EP)
    (chE : Expr (drOO ℓ MP) _ .bool)
    (coinsE : Expr (drOO ℓ MP) _ CryptoVerification.E2E.Costed.BV512)
    (hqOut : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.some (.pair coinsE (.pair (.snd .v0)
        (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))) = true) :
    KSuppNF S ℓ MP w hw A P
      (liftE2ECoinComp KI rfl (.bind (.ret argE) (.bind
        (wk1Comp (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
        (.ret (.some (.pair coinsE (.pair (.snd .v0)
          (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))))))
      (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2) := by
  refine ksBindT (KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000) ?_ ?_)
  · rw [liftE2ECoinComp_wk1Comp _ rfl]
    exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
      (fun _ _ => trivial) fun _ _ _ h => h
  · refine KESuppNF.of_qFree hqOut fun ρ hp v hv => ?_
    have hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.v2 : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ)
          (e2eGsTy ℓ))).eval ρ) := by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hP _ hp.1
    have hct : ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.snd (.v0 : Expr (drOO ℓ MP) (.prod EG (EB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) _))).eval
        ρ).length ≤ 2 * ℓ + 130000 := by
      cases ρ; exact hp.2
    obtain rfl := (Option.some.inj hv).symm
    exact gsTransWF_record q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE ρ hgs0 hct

section Arms
variable {hWin : RAMWordWindow w} {cap : ℕ}
set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

private theorem epMgmt_of_qFree {R : Ty (e2eSig ℓ)} (qep : ℕ) :
    KESuppNF S ℓ MP w (hwPos hWin) KA
      (fun ρ : Env (liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) =>
        GsTransWF ℓ (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (e2eEpMgmtE (O' := drOO ℓ MP)
        (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
        (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)))
      (fun _ o => ∀ s1, o = some s1 → GsTransWF ℓ s1) :=
  KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 h => by
    have hgs0 : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.fst (.v1 : Expr (drOO ℓ MP) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)] _))).eval
        ρ) := by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp
    exact gsTransWF_epMgmt (MP := MP) (2 + 1) qep
      (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
      (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ hgs0 s1 h

private theorem sendStage_tail {R : Ty (e2eSig ℓ)} (q : ℕ)
    (argE : Expr (drOO ℓ MP) [e2eGsTy ℓ, e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]
      (e2eSendCallInTy ℓ))
    (msgE : Expr (drOO ℓ MP) [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ,
      .prod (e2eGsTy ℓ) (.prod .bool R)] EP) (isCh : Bool)
    (hno : CompRegimeKindDrSem.noOpE
      (.some (.pair (.fst .v3) (.pair (.snd .v0)
        (e2eRecordE q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0)
          (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
            (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
          msgE (.snd .v0) (.bool isCh))))) = true)
    {P : Env (liftCtx (Pt := Pt) [e2eGsTy ℓ, e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) → Prop}
    (hP : ∀ ρ, P ρ → GsTransWF ℓ (envHd ρ)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (liftE2ECoinComp KI rfl (.bind (.ret argE) (.bind
        (wk1Comp (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
        (.ret (.some (.pair (.fst .v3) (.pair (.snd .v0)
          (e2eRecordE q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0)
            (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
              (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
            msgE (.snd .v0) (.bool isCh)))))))))
      (fun _ o => ∀ v, o = some v → GsTransWF ℓ v.2.2) :=
  sendStageTail_gsTransWF (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := KA) (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)])
    (fun P e => @drSend_wire S ℓ w Pt _ MP cap ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin _ P e)
    q (2 + 1) hP argE (.fst (.snd .v4)) _ msgE (.bool isCh) (.fst .v3) (qFree_lift_noOp _ hno)

theorem trArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrTrArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrTrArmC
  refine sendArm_gsTransWF q argE _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hin
  unfold drTrSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_of_qFree (hWin := hWin) qep) ksRetNone ?_))
  exact sendStage_tail (hWin := hWin) (cap := cap) q _ _ false rfl fun ρ hp => by cases ρ; exact hp.2 _ rfl

theorem chArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrChArmC KI rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrChArmC
  refine sendArm_gsTransWF q argE _ rfl (fun ρ => by cases ρ; rfl) _ ?_ hin
  unfold drChSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_of_qFree (hWin := hWin) qep) ksRetNone
    (ksIteT ksRetNone ?_)))
  exact sendStage_tail (hWin := hWin) (cap := cap) q _ _ true rfl fun ρ hp => by cases ρ; exact hp.2 _ rfl

theorem dlArmGsTransWF (q : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrDlArmC KI rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  unfold haltedDrDlArmC
  refine KSuppNF.bind (KESuppNF.pair_reassoc argE hin) (ksBindT ?_)
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote) => GsTransWF ℓ y.2)
    ?_ (kePairR (kePairL (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2)))
  refine runCore5_ksupp _ _ _
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2) ?_
  dsimp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  refine ksCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) (ksBindT (ksBindT ?_))
  let Γd : List (Ty (e2eSig ℓ)) :=
    [.prod EG (.prod .nat (.prod .nat EP)), drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256,
      e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ,
      e2eTTop ℓ, e2eTTop ℓ]
  exact ksCaseOptT
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
      have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v4)).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp.2
      exact gsTransWF_accept (MP := MP) q (Γ := Γd) (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
        (e2eRecPos .v3) ρ hhx)

private theorem arm6_gsTransWF {argT : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : Comp KO KI
      (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1))
    (hCore : KSuppNF S ℓ MP w (hwPos hWin) KA
      (fun ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsTransWF ℓ (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      core (fun _ y => GsTransWF ℓ y.2)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (.bind (.ret (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
            (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
              (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
                (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
                  (.bind (.ret (.snd .v5)) (renComp wk6Ren core))))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.fst (.snd .v1)))))))
      (fun _ y => GsTransWF ℓ y.2.1) :=
  KSuppNF.bind (KESuppNF.pair_reassoc argE hin)
    (KSuppNF.bind (runCore6_ksupp (argT := argT) _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2) hCore)
      (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2))

theorem ijArmGsTransWF (q qep : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ (.prod .bool (_root_.ReductionDsl.B 32)))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrIjArmC KI rfl q qep gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine arm6_gsTransWF (hWin := hWin) (argT := e2eDlArgT ℓ) argE _ hin ?_
  dsimp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2) (ksBindT (ksBindT ?_))
  let Γi : List (Ty (e2eSig ℓ)) :=
    [.prod EG (.prod .nat (.prod .nat EP)), drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256,
      .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ,
      e2eTTop ℓ, e2eTTop ℓ]
  refine ksCaseOptT
    (KESuppNF.of_qFree rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.2)
    (ksIteT
      (KESuppNF.of_qFree rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.2)
      (ksIteT
        (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
          have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2
          exact gsTransWF_accept (MP := MP) q (Γ := Γi) (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3)))
              (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ρ hhx)
        (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
          have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2
          exact gsTransWF_setWin (MP := MP) (Γ := Γi) (.fst .v3) (.bool true) ρ hhx)))

theorem crArmGsTransWF (q : ℕ) {Γ : List AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    (argE : Expr KO Γ .bool)
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P (haltedDrCrArmC KI rfl q gsE shE argE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  refine arm6_gsTransWF (hWin := hWin) (argT := .bool) argE _ hin ?_
  dsimp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsTransWF ℓ x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h) ?_
  let Γc : List (Ty (e2eSig ℓ)) :=
    [.prod (e2eGsTy ℓ) .bool, .bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  exact ksIteT (KESuppNF.of_qFree rfl fun ρ h => by cases ρ; exact h.2)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp => by
      have hhx : GsTransWF ℓ ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γc) (.fst .v0)).eval ρ) := by
        cases ρ; exact hp.2
      exact gsTransWF_afterCorr (MP := MP) (Γ := Γc) (.fst .v0) (.snd .v0) ρ hhx)

end Arms
end Helpers
end S_GsTransWF

section S_FinishStartSem
theorem mem_take_snoc {α : Type} {K : ℕ} {xs : List α} {x y : α}
    (hy : y ∈ List.take K (xs ++ [x])) : y ∈ xs ∨ y = x := by
  simpa only [List.mem_append, List.mem_singleton] using List.mem_of_mem_take hy

private theorem length_flatMap_le_mul_fs {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have hl := length_flatMap_le_mul_fs c f l fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem ghostJoinEval_wfW_sem {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hep144 : epMax ≤ 2 ^ 144) (isB : Bool) (ver : BitVec 32)
    (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool) (ep : ℕ) (cEps : List ℕ)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (ReductionDsl.drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hep : ep ≤ epMax) (hcEpsLen : cEps.length ≤ 5) (hcEps : ∀ e ∈ cEps, e ≤ epMax)
    (hmks : ∀ rc ∈ rcs, rc.2.2.length ≤ 2000) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt)
    (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hSnap : _root_.Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.SnapWFProd g := by
    refine ⟨by dsimp only [g, ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs,
      fun rc hrc => ?_⟩
    rcases List.mem_map.1 hrc with ⟨⟨_, _, mks⟩, htake, rfl⟩
    refine ⟨by rw [List.length_map]; exact hmks _ (List.mem_of_mem_take htake), fun mk hmk => ?_⟩
    rcases List.mem_map.1 hmk with ⟨⟨_, _⟩, _, rfl⟩; simp [CryptoGames.HMAC.keyToBytes32]
  have hpqEnc : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := by
    have h9 : (BitCodec.encode (α := List (BitVec 8)) pqSt).length = 9 * pqSt.length + 1 :=
      aEnc_bytes_length ℓ Pt 32 pqSt
    change (BitCodec.encode (α := List (BitVec 8)) pqSt).length ≤ _; omega
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hver := encode_bv_length g.session.sessionVersion
    have hloc := encode_identityKey_len g.session.localIdentity
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk := encode_bv_length g.session.rootKey
    have hpc := encode_bv_length g.session.previousCounter
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      rcases g.session.senderChain with _ | ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      · decide
      · change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
          (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
        have hpriv : (BitCodec.encode priv).length = 256 := by
          rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
        simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]; omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc).length = 0 := by
      rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : ((g.session.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc).length ≤
        5 * 644548 := by
      have ht5 := List.length_take_le 5 g.session.receiverChains
      have hfl := length_flatMap_le_mul_fs 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩; dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            rcases ck? with _ | ⟨k, i⟩
            · decide
            · change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
              simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks' : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]; simp only [List.length_append, List.length_singleton]
            have := length_flatMap_le_mul_fs 322 (fun mk => true :: BitCodec.encode mk) mks fun mk hmk => by
              have hs := hmkS mk hmk; rcases mk with ⟨sd, ctr⟩; dsimp only at hs
              change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
              have hsd : (BitCodec.encode sd).length = 9 * sd.length + 1 := aEnc_bytes_length ℓ Pt 32 sd
              simp only [List.length_cons, List.length_append, hsd, hs, encode_bv_length]; omega
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega
      omega
    have hepB : (BitCodec.encode g.epoch).length ≤ 294 := by
      have := encode_nat_length_le ep; have := bits_mono (hep.trans hep144); change (BitCodec.encode ep).length ≤ _; omega
    have hcEpsB : (g.chainEpochs.flatMap fun e => true :: BitCodec.encode e).length ≤ 5 * 295 := by
      have := length_flatMap_le_mul_fs 295 (fun e : ℕ => true :: BitCodec.encode e) g.chainEpochs fun e he => by
        have := encode_nat_length_le e; have := bits_mono ((hcEps e he).trans hep144)
        simp only [List.length_cons]; omega
      have hceL : g.chainEpochs.length = cEps.length := rfl; omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
  exact ⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩

theorem initFixedSpkAlice_wfW {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (srk : (ReductionDsl.PK (ℓ := ℓ) (Pt := Pt)).denote) (ck? : Option (BitVec 256 × BitVec 32))
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, ([0], (sc?,
        ([(srk, (ck?, []))], pqSt)))))))))))) :=
  ghostJoinEval_wfW_sem hep144 _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by simp)
    (fun _ he => by rw [List.mem_singleton] at he; omega)
    (fun _ hrc => by rw [List.mem_singleton] at hrc; subst hrc; simp) hpq

theorem initFixedSpkBob_wfW {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt] (hep144 : epMax ≤ 2 ^ 144)
    (isB : Bool) (ver : BitVec 32) (locId : (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : BitVec 256) (prevCtr : BitVec 32) (pend : Bool)
    (sc? : Option (ReductionDsl.drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pqSt : (ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pqSt.length ≤ 352000) :
    GhostSnapWFW epMax (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (0, ([], (sc?, ([], pqSt)))))))))))) :=
  ghostJoinEval_wfW_sem hep144 _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (by simp)
    (fun _ he => nomatch he) (fun _ hrc => nomatch hrc) hpq

section Sem

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def DrvSem (k n : ℕ) (d : (drvTy S ℓ Pt).denote) : Prop :=
  d.2.2.2.1.length ≤ n + 1 ∧ d.2.2.2.2.1.length ≤ n + 1 ∧
    ∀ x ∈ d.2.2.2.1, ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2

@[expose] def SessSem (n : ℕ) (ss : List (sessHTy ℓ Pt).denote) : Prop :=
  ss.length ≤ n + 1 ∧
    ∀ sh ∈ ss, (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧
      ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

@[expose] def KindReachSemM (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧ DrvSem (S := S) (ℓ := ℓ) (Pt := Pt) (qTot - m) nInst s.1 ∧
    SessSem (ℓ := ℓ) (Pt := Pt) nInst s.2

omit [BitCodec Pt] in
theorem drvSem_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {d : (drvTy S ℓ Pt).denote}
    (h : DrvSem k₁ n d) : DrvSem k₂ n d :=
  ⟨h.1, h.2.1, fun x hx gs hgs =>
    ⟨ghostSnapWFW_mono hk (h.2.2 x hx gs hgs).1, ghostSnapWFW_mono hk (h.2.2 x hx gs hgs).2⟩⟩

theorem kindReachSem_iff_M {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote} :
    KindReachSem S ℓ b qStart qTot m s ↔ KindReachSemM S ℓ b qStart qTot m s :=
  ⟨fun ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩ => ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩,
   fun ⟨hm, ⟨hI, hM, hgs⟩, ⟨hS, htr⟩⟩ => ⟨hm, hgs, ⟨hI, hM, hS⟩, htr⟩⟩

end Sem
end S_FinishStartSem

@[expose] def FinishSpkBodyPost (S : Setup) (ℓ : ℕ) (Pt : Type) (epMax nI : ℕ)
    (d d' : (drvTy S ℓ Pt).denote) : Prop :=
  d' = d ∨
    ∃ (x : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
      (mt : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote),
      d' = (d.1, (d.2.1, (d.2.2.1, (List.take (nI + 1) (d.2.2.2.1 ++ [x]),
        (List.take (nI + 1) (d.2.2.2.2.1 ++ [mt]), d.2.2.2.2.2))))) ∧
      ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2

@[expose] def FinishSpkBodySemNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap epMax : ℕ)
    (bOn : QueryBudget) (qStart : ℕ) : Prop :=
  KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
    (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
    (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
      (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
    (fun ρ y => FinishSpkBodyPost S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot))
      (envHd ρ).2.1 y.1.2)

section S_FinishStartBody
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
open CryptoVerification.E2E.Costed (BV256 E2ECryptoOp FinT IdKey bundleT hdrT keyIndRT sidT)
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

local notation "KS" hWin => KESuppNF S ℓ MP w (hwPos hWin)
  (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)

private theorem kET (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    (KS hWin) P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kPairR (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {R : Env Γ → b.denote → Prop}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    (hb : (KS hWin) P eb R) : (KS hWin) P (.pair ea eb) (fun ρ y => R ρ y.2) :=
  KESuppNF.pair (Ra := fun _ _ => True) (kET hWin ea) hb fun _ _ _ _ _ h => h

private theorem kPairL (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    (eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (ha : (KS hWin) P ea R) : (KS hWin) P (.pair ea eb) (fun ρ y => R ρ y.1) :=
  KESuppNF.pair (Rb := fun _ _ => True) ha (kET hWin eb) fun _ _ _ _ h _ => h

private theorem spqrV1Init_len [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a : Expr EO Γ (E2ECryptoOp.dom ℓ .spqrV1InitOp)) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (e2eCryptoOp .spqrV1InitOp a))
      (fun _ y => y.length ≤ 352000) :=
  KESuppNF.tabledOp_ans hWin (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrV1InitOp)))) rfl _
    (by trivial) (kET hWin _) fun _ _ _ _ y hy => by
      have h : 9 * y.length + 1 ≤ 2 ^ 16 := bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2
      exact (show y.length ≤ 352000 by omega)

private theorem initFixedSpkBob_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) BV256))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkBobE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := fun _ (pq : List (BitVec 8)) => pq.length ≤ 352000)
    (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin _) ?_
  exact KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ (.cons _ _)), ⟨_, hpq⟩ => initFixedSpkBob_wfW hep144 _ _ _ _ _ _ _ _ _ hpq

private theorem initFixedSpkAlice_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (keysE : Expr EO Γ (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkAliceE idsE keysE))
      (fun _ g => GhostSnapWFW epMax g) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.letE (Ra := by exact fun _ mid => List.length mid.2.2 ≤ 352000)
    (kPairR hWin _ (kPairR hWin _ (spqrV1Init_len (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin _))) ?_
  exact KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ _), ⟨⟨_, hpq⟩, _⟩ => initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hpq⟩, _⟩ =>
        initFixedSpkAlice_wfW hep144 _ _ _ _ _ _ _ _ _ _ _ hpq)

private theorem initFixedSpkGs_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (idsE : Expr EO Γ (.prod IdKey IdKey))
    (argE : Expr EO Γ (.prod BV256 (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (initFixedSpkGsE idsE argE))
      (fun _ gs => GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧
        gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], [])))))))))) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  exact KESuppNF.pair
    (Ra := by exact fun _ y => GhostSnapWFW epMax y.1 ∧ GhostSnapWFW epMax y.2)
    (Rb := by exact fun _ y => y.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], []))))))))))
    (KESuppNF.pair
      (initFixedSpkAlice_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      (initFixedSpkBob_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: Γ) hWin hep144 _ _)
      fun _ _ _ _ ha hb => by exact ⟨ha, hb⟩)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => by exact ⟨ha.1, ha.2, hb⟩

private def GsShp (epMax : ℕ)
    (gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2 ∧ GhostSnapWFW 0 gs.1.1 ∧
    GhostSnapWFW 0 gs.1.2 ∧
    gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], [])))))))))

private theorem finishStartSlot_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (guardHitE : Expr EO Γ (.prod (sidT S)
      (.prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv))))))
    (argsE : Expr EO Γ (.prod keyIndRT (.prod keyIndRT (.prod BV256 (.opt .bool)))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) guardHitE) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt) (finishStartSlotE guardHitE argsE))
      (fun ρ y => ∀ s, y = some s →
        (∀ gs ∈ s.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        s.1.2.1 = ((liftE2EExpr (Pt := Pt) guardHitE).eval ρ).2.1) := by
  refine KESuppNF.letE (Ra := by exact fun ρ p => p.1 = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ)
    (kPairL hWin _ (KESuppNF.of_qFree (R := fun ρ y => y = (liftE2EExpr (Pt := Pt) guardHitE).eval ρ)
      hq fun _ _ => rfl)) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun _ _ _ hs => nomatch hs) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
    (KESuppNF.of_qFree rfl fun _ _ _ hs => nomatch hs) ?_
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET hWin _) ?_
  refine KESuppNF.some ?_
  refine KESuppNF.conseq (R := by exact fun ρ x =>
      (∀ gs ∈ x.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        x.1.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (fun _ h => h) ?_
  · refine KESuppNF.pair (Rb := fun _ _ => True)
      (Ra := by exact fun ρ a => (∀ gs ∈ a.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        a.2.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) ?_ (kET hWin _) (fun _ _ _ _ h _ => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun ρ z => (∀ gs ∈ z.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧
        z.1 = (envHd (envTl (envTl (envTl ρ)))).1.2.1) (kET hWin _) ?_ (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair
      (Ra := by exact fun ρ h => h = (envHd (envTl (envTl (envTl ρ)))).1.2.1)
      (Rb := by exact fun ρ z => ∀ gs ∈ z.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ?_ ?_
      (fun _ _ _ _ h1 h2 => by exact ⟨h2, h1⟩)
    · exact KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ _))), _ => rfl
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ z => ∀ gs ∈ z.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ z => ∀ gs ∈ z.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := by exact fun _ o => ∀ gs ∈ o, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) (kET hWin _) ?_
      (fun _ _ _ _ _ h => by exact h)
    refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _)
      (KESuppNF.of_qFree rfl fun _ _ _ hgs => nomatch hgs)
      (KESuppNF.some (KESuppNF.conseq (KESuppNF.and
        (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
          hWin hep144 _ _)
        (initFixedSpkGs_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: _ :: _ :: _ :: Γ)
          hWin (Nat.zero_le _) _ _)) (fun _ h => h) ?_))
    rintro _ _ _ ⟨⟨h1, h2, ht⟩, ⟨h3, h4, _⟩⟩ _ hgs; cases hgs; exact ⟨h1, h2, h3, h4, ht⟩
  · intro ρ _ hP hx _ hs; cases hs
    match ρ, hP with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, hRa⟩, _⟩, _⟩, _⟩ =>
      exact ⟨hx.1, hx.2.trans (congrArg (fun g => g.2.1) hRa)⟩

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

omit [BitCodec Pt] in
private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private def unliftEnv : {Γ : List (Ty (e2eSig ℓ))} → Env (liftCtx (Pt := Pt) Γ) → Env Γ
  | [], _ => .nil
  | _ :: _, ρ => .cons (unliftVal (envHd ρ)) (unliftEnv (envTl ρ))

omit [BitCodec Pt] in
private theorem liftEnv_unliftEnv : {Γ : List (Ty (e2eSig ℓ))} →
    (ρ : Env (liftCtx (Pt := Pt) Γ)) → liftEnv (unliftEnv ρ) = ρ
  | [], .nil => rfl
  | _ :: _, .cons x ρ => by
    show Env.cons (liftVal (unliftVal x)) (liftEnv (unliftEnv ρ)) = .cons x ρ
    rw [liftVal_unliftVal, liftEnv_unliftEnv ρ]

omit [BitCodec Pt] in
private theorem bhE2EGuardE_hit_mem_lift (qStart nPrins nBundles nOpks nSends : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (sidT S))
    (ρ0 : Env Γ) {hit}
    (h : (liftE2EExpr (Pt := Pt) (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE)).eval
      (liftEnv ρ0) = some hit) :
    ∃ e ∈ ((liftE2EExpr (Pt := Pt) σE).eval (liftEnv ρ0)).1.2.2.2, hit.1 = e.2.2 := by
  rw [liftE2EExpr_eval] at h ⊢
  generalize hg : (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ0 = g at h
  cases g with
  | none => cases h
  | some hit0 =>
    have ⟨e, he, hek⟩ : ∃ e ∈ (σE.eval ρ0).1.2.2.2, hit0.1 = e.2.2 := by
      simp only [bhE2EGuardE, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase, mbSends, v, Ext.wk,
        Expr.eval, Env.get] at hg
      split at hg; · cases hg
      split at hg; · cases hg
      rename_i sbh hfind
      refine ⟨sbh, List.mem_of_mem_take (List.mem_of_find?_eq_some hfind), ?_⟩
      split at hg; · cases hg
      split at hg; · cases hg
      split at hg; · cases hg; rfl
      · cases hg
    generalize σE.eval ρ0 = σ at he ⊢; cases h
    obtain ⟨⟨_, _, _, _⟩, _⟩ := σ; obtain ⟨_, _⟩ := hit0; obtain ⟨_, _, _⟩ := e
    exact ⟨liftVal (Pt := Pt) (_, _, _), List.mem_map_of_mem he, congrArg (liftVal (Pt := Pt)) hek⟩

@[expose] def FinishSpkBodyPostShp (S : Setup) (ℓ : ℕ) (Pt : Type) (epMax nI : ℕ)
    (d d' : (drvTy S ℓ Pt).denote) : Prop :=
  d' = d ∨
    ∃ (x : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
      (mt : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote),
      d' = (d.1, (d.2.1, (d.2.2.1, (List.take (nI + 1) (d.2.2.2.1 ++ [x]),
        (List.take (nI + 1) (d.2.2.2.2.1 ++ [mt]), d.2.2.2.2.2))))) ∧
      (∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW epMax gs.1.1 ∧ GhostSnapWFW epMax gs.1.2) ∧
      (∃ e ∈ d.1.2.2.2, x.2.1 = e.2.2) ∧
      (∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW 0 gs.1.1 ∧ GhostSnapWFW 0 gs.1.2 ∧
        gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], []))))))))))

@[expose] def FinishSpkBodySemShpNF (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap epMax : ℕ)
    (bOn : QueryBudget) (qStart : ℕ) : Prop :=
  KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
    (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
    (liftE2EExpr (Pt := Pt)
      (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
    (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax (min qStart (min bOn.q_total S.N_send_tot))
      (envHd ρ).2.1 y.1.2)

private abbrev slotPairT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)
    (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)

private abbrev guardHitT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod hdrT (.prod bundleT (.prod (FinT S.N_id) (FinT S.N_recv)))

private abbrev spkGenArgT (S : Setup) (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (.prod (.opt .bool) (e2eDrvStateTy S ℓ))
    (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256)))

private theorem finishStartSpkGen_some [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (qS : ℕ) {Γ : List (Ty (e2eSig ℓ))} (σE : Expr EO Γ (e2eDrvStateTy S ℓ))
    {P3 : Env (liftCtx (Pt := Pt) (slotPairT S ℓ :: guardHitT S ℓ :: spkGenArgT S ℓ :: Γ)) → Prop}
    (h3 : ∀ s g p ρ', P3 (.cons s (.cons g (.cons p ρ'))) →
      p.1.2 = (liftE2EExpr (Pt := Pt) σE).eval ρ' ∧
      (∃ e ∈ p.1.2.1.2.2.2, g.1 = e.2.2) ∧
      ((∀ gs ∈ s.1.2.2.2.2.2, GsShp (ℓ := ℓ) (Pt := Pt) epMax gs) ∧ s.1.2.1 = g.1)) :
    (KS hWin) P3
      (liftE2EExpr (Pt := Pt)
        (Expr.pair (.some (.len (drvInsts (.snd (.fst .v2)))))
          (drvSetInstsAndMetaE (.snd (.fst .v2))
            (listSnocE qS (drvInsts (.snd (.fst .v2))) (.fst .v0))
            (listSnocE qS (drvInstMeta (.snd (.fst .v2))) (.snd .v0)))))
      (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax qS
        ((liftE2EExpr (Pt := Pt) σE).eval (envTl (envTl (envTl ρ)))) y.2) :=
  KESuppNF.of_qFree rfl fun
    | .cons s (.cons g (.cons p ρ')), hP => by
      obtain ⟨hd, ⟨e, he, hek⟩, ⟨hgs, hhdr⟩⟩ := h3 s g p ρ' hP
      change FinishSpkBodyPostShp S ℓ Pt epMax qS ((liftE2EExpr (Pt := Pt) σE).eval ρ') _
      rw [← hd]
      exact Or.inr ⟨s.1, s.2, rfl, fun gs hg => ⟨(hgs gs hg).1, (hgs gs hg).2.1⟩,
        ⟨e, he, hhdr.trans hek⟩,
        fun gs hg => ⟨(hgs gs hg).2.2.1, (hgs gs hg).2.2.2.1, (hgs gs hg).2.2.2.2⟩⟩

theorem finishStartSpkGen_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr EO Γ (.opt .bool)) (σE : Expr EO Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr EO Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE qS nP nB nO nS
          bModeE σE argsE))
      (fun ρ y => FinishSpkBodyPostShp S ℓ Pt epMax qS ((liftE2EExpr (Pt := Pt) σE).eval ρ)
        y.2) := by
  refine KESuppNF.letE (Ra := by exact (fun ρ p =>
      p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ))
    (KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine KESuppNF.caseOpt
    (KESuppNF.of_qFree (e := liftE2EExpr (Pt := Pt) (bhE2EGuardE qS nP nB nO nS (.snd (.fst .v0)) (.fst (.snd .v0))))
      (R := fun ρ o => ∀ hit, o = some hit →
        ∃ e ∈ ((liftE2EExpr (Pt := Pt) (.snd (.fst .v0))).eval ρ).1.2.2.2, hit.1 = e.2.2)
      rfl fun ρ _ _ h => by
        rw [← liftEnv_unliftEnv ρ] at h ⊢; exact bhE2EGuardE_hit_mem_lift _ _ _ _ _ _ _ _ h)
    (KESuppNF.of_qFree rfl fun ρ hP => by
      match ρ, hP with
      | .cons p ρ', ⟨⟨_, hRa⟩, _⟩ =>
        change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa; exact Or.inl rfl) ?_
  refine KESuppNF.caseOpt
    (finishStartSlot_sem (S := S) (MP := MP) (cap := cap) (Γ := _ :: _ :: Γ) hWin hep144 _ _ rfl)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons p ρ'), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ => by
        change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
        subst hRa; exact Or.inl rfl)
    (finishStartSpkGen_some (S := S) (MP := MP) (cap := cap) hWin qS σE
      fun s g p ρ' ⟨⟨⟨_, hRa⟩, hRe⟩, hsl⟩ => ⟨congrArg (fun x => x.1.2) hRa, hRe g rfl, hsl s rfl⟩)

theorem finishSpkBodyShp_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    FinishSpkBodySemShpNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart := by
  unfold FinishSpkBodySemShpNF finishSpkWithPqrClampedBodyE
  exact KESuppNF.pair (Rb := fun _ _ => True)
    (finishStartSpkGen_sem (S := S) (MP := MP) (cap := cap) (Γ := [_]) hWin hep144 _ _ _ _ _ _ _ _ rfl)
    (kET hWin _) fun | .cons _ .nil, _, _, _, hx, _ => hx

theorem finishSpkBody_sem [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {epMax : ℕ}
    (hep144 : epMax ≤ 2 ^ 144) (bOn : QueryBudget) (qStart : ℕ) :
    FinishSpkBodySemNF S ℓ Pt MP w (hwPos hWin) cap epMax bOn qStart :=
  KESuppNF.conseq (finishSpkBodyShp_sem hWin hep144 bOn qStart) (fun _ h => h)
    fun _ _ _ h => h.imp id fun ⟨x, mt, hd, hg, _, _⟩ => ⟨x, mt, hd, hg⟩
end S_FinishStartBody

section S_FinishStartSemNF
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
section Clamp
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem finishStart_kindReachSem_le {b : QueryBudget} {qStart qTot m n' : ℕ}
    (hn : n' ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hm : m < qTot)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPost S ℓ Pt (qTot - m) n' s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (n' + 1) (s.2 ++ [sh]) ∧
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) :
    KindReachSem S ℓ b qStart qTot m (d', ss') := by
  rw [kindReachSem_iff_M] at h ⊢
  obtain ⟨-, hD, hS⟩ := h
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine ⟨hm.le, ?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, hx⟩
    · exact drvSem_mono hk hD
    · refine ⟨(List.length_take_le _ _).trans (by omega), (List.length_take_le _ _).trans (by omega),
        fun y hy gs hgs => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact ⟨ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).1, ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).2⟩
      · exact hx gs hgs
  · rcases hs with rfl | ⟨sh, rfl, hv1, hw⟩
    · exact hS
    · refine ⟨(List.length_take_le _ _).trans (by omega), fun y hy => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact hS.2 y hy
      · exact ⟨hv1, fun e he => by rw [hw] at he; cases he⟩

end Clamp

section Walk
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
private theorem kETn {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

omit [Inhabited Pt] [Zero Pt] in
private theorem kESuppNF_bin_nq {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b} {ec : Expr KO Γ c}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    {mk : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: a :: Γ) c}
    (hp : ExprOps PureifyOps.IsPureE2EOp mk)
    (hmk : lowerKindE S ℓ MP w hw ec =
      .bind (lowerKindE S ℓ MP w hw ea) (.bind (lowerKindE S ℓ MP w hw eb).wk1
        (.ret (pureifyExpr mk hp))))
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb)
    {R : Env Γ → c.denote → Prop}
    (hR : ∀ (ρ : Env Γ) x y, P ρ → Ra ρ x → Rb ρ y → R ρ (mk.eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w hw A P ec R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [hmk]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
    (CSuppNF.bind ((CSuppNF.wk1 (kESuppNF_iff_cSuppNF.1 hb)).conseq (fun _ h => h.1) fun _ _ _ h => h)
      (CSuppNF.ret _ fun | .cons y (.cons x ρ), hp => ?_))
  rw [HaltedKindSimBase.pureifyExpr_eval]
  exact hR ρ x y hp.1.1 hp.1.2 hp.2

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_bin_of_inlR {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b c : Ty (atomicSig ℓ Pt)} {ea : Expr KO Γ a} {eb : Expr KO Γ b} {ec : Expr KO Γ c}
    {mk : Expr KO (b :: a :: Γ) c} (hp : ExprOps PureifyOps.IsPureE2EOp mk)
    (heq : Comp.inlR
        (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
        (e2eRest ℓ Pt (keyIndSpec S))
        (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) ec) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
        (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb))) (.ret mk))) :
    lowerKindE S ℓ MP w hw ec =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (pureifyExpr mk hp))) := by
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb), hp⟩).trans ?_
  dsimp only [pureifyComp, compUnInl]
  exact congrArg (Comp.bind _) (congrArg (Comp.bind · (.ret (pureifyExpr mk hp)))
    (pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))))

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_cons_nq {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : Ty (atomicSig ℓ Pt)} (ea : Expr KO Γ a) (eb : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ea eb) = false) :
    lowerKindE S ℓ MP w hw (.cons ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
  refine lowerKindE_bin_of_inlR (Pt := Pt) (mk := .cons (.var (.succ .zero)) (.var .zero)) (by simp [ExprOps]) ?_
  dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_appendL_nq {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : Ty (atomicSig ℓ Pt)} (K : ℕ) (ea eb : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false) :
    lowerKindE S ℓ MP w hw (.appendL K ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
  refine lowerKindE_bin_of_inlR (Pt := Pt) (mk := .appendL K (.var (.succ .zero)) (.var .zero)) (by simp [ExprOps]) ?_
  dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]

omit [Inhabited Pt] [Zero Pt] in
theorem snocAtomicE_kESuppNF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (n : ℕ) {xsE : Expr KO Γ (.list a)} {xE : Expr KO Γ a}
    (hxs : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) xsE = true)
    {Rx : Env Γ → a.denote → Prop} (hx : KESuppNF S ℓ MP w hw A P xE Rx) :
    KESuppNF S ℓ MP w hw A P (snocAtomicE n xsE xE)
      (fun ρ l => ∃ x, l = List.take (n + 1) (xsE.eval ρ ++ [x]) ∧ Rx ρ x) := by
  unfold snocAtomicE
  have hNil : KESuppNF S ℓ MP w hw A P (.nil : Expr KO Γ (.list a)) (fun _ y => y = []) :=
    KESuppNF.of_qFree rfl fun _ _ => rfl
  have hSing : KESuppNF S ℓ MP w hw A P (.cons xE .nil) (fun ρ l => ∃ x, l = [x] ∧ Rx ρ x) := by
    by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons xE .nil) = true
    · obtain ⟨hqx, -⟩ := Bool.and_eq_true_iff.1 hq
      exact KESuppNF.of_qFree hq fun ρ hp => ⟨_, rfl, hx ρ hp _ (eval_mem_supp_of_qFree hqx ρ)⟩
    · refine kESuppNF_bin_nq (mk := .cons (.var (.succ .zero)) (.var .zero)) (by trivial)
        (lowerKindE_cons_nq xE .nil (Bool.eq_false_iff.2 hq)) hx hNil fun _ x l _ hrx hl => ?_
      change ∃ x', x :: l = [x'] ∧ Rx _ x'; subst hl; exact ⟨x, rfl, hrx⟩
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL (n + 1) xsE (.cons xE .nil)) = true
  · obtain ⟨-, hqc⟩ := Bool.and_eq_true_iff.1 hq
    exact KESuppNF.of_qFree hq fun ρ hp => by
      obtain ⟨x, hx1, hx2⟩ := hSing ρ hp _ (eval_mem_supp_of_qFree hqc ρ)
      exact ⟨x, by change List.take (n + 1) (xsE.eval ρ ++ (Expr.cons xE .nil).eval ρ) = _; rw [hx1], hx2⟩
  · refine kESuppNF_bin_nq (mk := .appendL (n + 1) (.var (.succ .zero)) (.var .zero)) (by trivial)
      (lowerKindE_appendL_nq (n + 1) xsE (.cons xE .nil) (Bool.eq_false_iff.2 hq))
      (KESuppNF.of_qFree hxs fun _ _ => rfl) hSing fun _ l₁ l₂ _ hl₁ ⟨x, hl₂, hrx⟩ => ?_
    change ∃ x', List.take (n + 1) (l₁ ++ l₂) = List.take (n + 1) (xsE.eval _ ++ [x']) ∧ Rx _ x'
    subst hl₁; subst hl₂; exact ⟨x, rfl, hrx⟩

theorem initV1_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (isAlice : Bool) (pqrKeyE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) isAlice pqrKeyE) (fun _ y => y.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE2EE
  refine KESuppNF.caseOpt
    (Re := fun _ (o : (Ty.opt (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_
    (KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (KESuppNF.of_qFree rfl fun | .cons none _, _ => Nat.zero_le _ | .cons (some bs) _, h => h.2 bs rfl)
  refine KESuppNF.snd (R := fun _ (o : (Ty.opt (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17)
    (KESuppNF.tabledOp_ans hWin (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrNegotiateInit))))
      rfl _ (by trivial) (kETn _) fun _ _ _ _ ⟨_, y₂⟩ hy bs hbs => by
        change y₂ = some (some bs) at hbs; subst hbs
        exact v1_len_le_of_cap20 (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) bs (hy rfl).2.2))

theorem initKemTrack_v1 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (pqrKeyE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) pqrKeyE)
      (fun _ t => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17) := by
  unfold initKemTrackE2EE
  refine KESuppNF.letE (Ra := fun _ _ => True) (kETn _)
    (KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := fun _ (t : (Ty.prod _ (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)) _)).denote) =>
        t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17) (kETn _)
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ (t : (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)) _).denote) =>
          t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17) (kETn _)
        (KESuppNF.pair (Ra := fun _ (t : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)).denote) =>
            t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17) (Rb := fun _ _ => True)
          (KESuppNF.pair (initV1_len hWin true _) (initV1_len hWin false _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
          (kETn _) fun _ _ _ _ h _ => h)
        fun _ _ _ _ _ h => h)
      fun _ _ _ _ _ h => h)

theorem snocTrack_sem (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (n : ℕ) (xsE : Expr KO Γ (.list (sessHTy ℓ Pt)))
    (hxs : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) xsE = true)
    (kE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (snocAtomicE n xsE (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) kE))
      (fun ρ l => ∃ sh : (sessHTy ℓ Pt).denote, l = List.take (n + 1) (xsE.eval ρ ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) := by
  unfold initKemFailSessionTrackE2EE
  exact snocAtomicE_kESuppNF n hxs (KESuppNF.pair
    (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17)
    (Rb := fun _ (l : (Ty.list (honestWireEntryT ℓ Pt)).denote) => l = [])
    (R := fun _ (sh : (sessHTy ℓ Pt).denote) =>
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
    (initKemTrack_v1 (S := S) (cap := cap) (P := P) hWin kE) (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => ⟨ha, hb⟩)

omit [Inhabited Pt] [Zero Pt] in
theorem finishStart_walk (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    {StatePre : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop}
    {BodyPost : (drvTy S ℓ Pt).denote → (drvTy S ℓ Pt).denote → Prop}
    {ShPost : (sessHTy ℓ Pt).denote → Prop}
    {OutPost : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop}
    {m qTot : ℕ}
    (hBody : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
      (liftE2EExpr (Pt := Pt)
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
      (fun ρ y => BodyPost (envHd ρ).2.1 y.1.2))
    (hTrack : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (kE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))),
      KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
        (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) kE) (fun _ sh => ShPost sh))
    (hKey : ∀ s d', m < qTot → StatePre s → BodyPost s.1 d' →
      ∀ ss', (ss' = s.2 ∨ ∃ sh, ss' = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1) (s.2 ++ [sh]) ∧
        ShPost sh) → OutPost (d', ss')) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        StatePre (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => OutPost y.2) := by
  unfold finishStartSpkHaltedClampedE
  refine KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  have hBodyLift : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := liftTy (Pt := Pt) (spkBodyArgTy S ℓ) :: Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: fsCtx S ℓ Pt Γ')
      (fun ρ => (envHd ρ).2.1 = (ρ.get (.succ .zero)).1)
      (Expr.wkTop1 (liftE2EExpr (Pt := Pt)
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart)))
      (fun ρ y => BodyPost (ρ.get (.succ .zero)).1 y.1.2) :=
    (KESuppNF.wkTop1 (Γ := Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: fsCtx S ℓ Pt Γ')
      hBody).conseq (fun _ _ => trivial) fun _ _ hp hy => hp ▸ hy
  refine KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (r : (Ty.prod (Ty.prod _ _) _).denote) => BodyPost (envHd ρ').1 r.1.2)
    (KESuppNF.letE (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
      (hBodyLift.conseq (fun | .cons _ (.cons _ _), hp => hp.2) fun | .cons _ (.cons _ _), _, _, hy => hy)) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kETn _)
    (KESuppNF.of_qFree rfl fun ρ'' h => by
      cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
        obtain ⟨⟨⟨h0, hs⟩, hr⟩, -⟩ := h
        exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl))
    (KESuppNF.caseOpt (Re := fun _ _ => True) (kETn _)
      (KESuppNF.of_qFree rfl fun ρ3 h => by
        cases ρ3 with | cons _ ρ'' => cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ := h
          exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl))
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _))
          (y : (Ty.prod _ _).denote) => y.1 = (ρ4.get (.succ (.succ .zero))).1.2 ∧
          ∃ sh : (sessHTy ℓ Pt).denote,
            y.2 = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1)
              ((ρ4.get (.succ (.succ (.succ .zero)))).2 ++ [sh]) ∧ ShPost sh)
        (kETn _)
        (KESuppNF.pair (KESuppNF.of_qFree
            (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _)) d =>
              d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
          (snocAtomicE_kESuppNF _ rfl (hTrack _)) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
        (fun ρ4 => by
          cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ'' => cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
            rintro _ ⟨y₁, y₂⟩ ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ - ⟨hy₁, sh, hy₂, hsh⟩
            change y₁ = r.1.2 at hy₁; change y₂ = List.take _ (s.2 ++ [sh]) at hy₂; subst hy₁ hy₂
            exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inr ⟨sh, rfl, hsh⟩))))

theorem finishStart_sem (hWin : RAMWordWindow w) {b bOn : QueryBudget} {qStart qTot m : ℕ}
    (hq144 : qTot ≤ 2 ^ 144) :
    bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) := fun hbOn _ =>
  finishStart_walk hWin bOn qStart (m := m) (qTot := qTot)
    (finishSpkBody_sem hWin (epMax := qTot - m) ((Nat.sub_le qTot m).trans hq144) bOn qStart)
    (fun kE => KESuppNF.pair
      (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17)
      (Rb := fun _ (l : (Ty.list (honestWireEntryT ℓ Pt)).denote) => l = [])
      (R := fun _ (sh : (sessHTy ℓ Pt).denote) =>
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
      (initKemTrack_v1 (S := S) (cap := cap) hWin kE) (KESuppNF.of_qFree rfl fun _ _ => rfl)
      fun _ _ _ _ ha hb => ⟨ha, hb⟩)
    (fun _ _ hm hK hd ss' hs => finishStart_kindReachSem_le (by omega) hm hK hd ss' hs)

end Walk
end S_FinishStartSemNF

section S_FinishStartShp
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
section State

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
theorem kindDrvShpK_le (nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k₁) (kindDrvShpK S ℓ nIO k₂) :=
  let hs (t : Ty (atomicSig ℓ Pt)) := kindUniformShp_le (S₀ := atomicSig ℓ Pt) le_rfl le_rfl hk le_rfl t
  let hw (t : Ty (atomicSig ℓ Pt)) :=
    kindUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl (nIO + 500)) (le_refl (nIO + 2 ^ 17)) hk le_rfl t
  let hg (t : Ty (atomicSig ℓ Pt)) := kindUniformShp_le (S₀ := atomicSig ℓ Pt)
    (le_refl (2 * ℓ + 2 ^ 21)) (le_refl (18 * ℓ + 2 ^ 25)) hk (Nat.add_le_add_right hk (2 ^ 32)) t
  let h0 (t : Ty (atomicSig ℓ Pt)) :=
    kindUniformShp_le (S₀ := atomicSig ℓ Pt) (le_refl 500) (le_refl (2 ^ 17)) (le_refl 0) (le_refl 0) t
  ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩, ⟨hk, hs _⟩,
    ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩, ⟨hk, hs _, hs _, hs _, hs _, hs _, hg _⟩, ⟨hk, hs _⟩, h0 _, trivial, trivial⟩

theorem sat_idKey_small {k : ℕ} (v : (_root_.ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v :=
  sat_mono (aEnc ℓ Pt) _ _ _ v (by change 256 + 2 ≤ 500 ∧ 256 ≤ 2 ^ 17; norm_num)
    (sat_idKey (ℓ := ℓ) (Pt := Pt) (K := 256) le_rfl v)

theorem sat_bv256_small {k : ℕ} (v : (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v :=
  sat_mono (aEnc ℓ Pt) _ _ _ v (by change 256 + 2 ≤ 500 ∧ 256 ≤ 2 ^ 17; norm_num)
    (sat_bv256 (ℓ := ℓ) (Pt := Pt) (K := 256) le_rfl v)

theorem sat_pu32_small {k : ℕ} (v : UInt32) :
    Sat (aEnc ℓ Pt) (.base _root_.ReductionDsl.AtomicSort.pu32)
      (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v := by
  obtain ⟨h1, h2⟩ := sat_pu32 (ℓ := ℓ) (Pt := Pt) (N := 2 ^ 12) le_rfl v
  exact ⟨h1.trans (by change 2 ^ 12 / 288 + 1 ≤ 500; norm_num),
    h2.trans (by change 2 ^ 12 ≤ 2 ^ 17; norm_num)⟩

theorem sat_sid_small (hS : SetupFits32 S) {k : ℕ}
    (v : (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) v :=
  sat_sid hS 0 v

theorem sat_meta_small (hS : SetupFits32 S) {k : ℕ}
    (mt : (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)).denote) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _) mt := by
  obtain ⟨hId, hRecv, -⟩ := hS
  obtain ⟨_, _, o₁, o₂, o₃⟩ := mt
  exact ⟨trivial, trivial,
    by cases o₁ with | none => trivial | some i => exact sat_fin 0 hId i,
    by cases o₂ with | none => trivial | some i => exact sat_fin 0 hRecv i,
    by cases o₃ with | none => trivial | some p => exact sat_pu32_small (k := k) p⟩

theorem sat_gs0 {k : ℕ}
    (gs : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)).denote)
    (h₁ : GhostSnapWFW 0 gs.1.1) (h₂ : GhostSnapWFW 0 gs.1.2) (ht : gs.2.2 =
        (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
          ((fun _ => 0, fun _ => 0), ([], [])))))))))) :
    Sat (aEnc ℓ Pt) _ (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _) gs := by
  obtain ⟨⟨g₁, g₂⟩, b, t⟩ := gs
  change t = _ at ht; subst ht
  have hg : ∀ g, GhostSnapWFW 0 g →
      Sat (aEnc ℓ Pt) (_root_.ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt))
        (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g := fun g hg => by
    obtain ⟨h1, h2⟩ := ghostSnapWFW_sat_ghostSt (ℓ := ℓ) (Pt := Pt) (Nat.zero_le _) hg
    exact ⟨h1.trans (le_trans (by norm_num) (Nat.le_add_left _ _)), h2.trans (Nat.le_add_left _ _)⟩
  exact ⟨⟨hg g₁ h₁, hg g₂ h₂⟩, trivial, trivial, ⟨Nat.zero_le _, Nat.zero_le _⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, trivial, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

omit [BitCodec Pt] in
theorem len_take_snoc_le {α : Type} (n : ℕ) (l : List α) (a : α) {K : ℕ} (h : l.length ≤ K) :
    (List.take n (l ++ [a])).length ≤ K + 1 := by
  rw [List.length_take, List.length_append, List.length_singleton]; omega

theorem finishStart_shp_step (hS : SetupFits32 S) {nIO k epMax nI : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPostShp S ℓ Pt epMax nI s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (nI + 1) (s.2 ++ [sh]) ∧ Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1)) (d', ss') := by
  obtain ⟨hD, hSl, hSs⟩ := h
  have hD' := sat_mono (aEnc ℓ Pt) _ _ _ _ (kindDrvShpK_le (S := S) (ℓ := ℓ) (Pt := Pt) nIO (Nat.le_succ k)) hD
  have hsh : Shp.Le (sessHTy ℓ Pt) (kindSessHShp ℓ k) (kindSessHShp ℓ (k + 1)) :=
    kindSessHShp_le ℓ (Nat.le_succ k)
  refine ⟨?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, -, ⟨e, he, hx⟩, hgs⟩
    · exact hD'
    · obtain ⟨⟨_, _, _, hSn⟩, _, _, ⟨hIl, -⟩, ⟨hMl, -⟩, _⟩ := hD
      obtain ⟨-, -, ⟨-, hI'⟩, ⟨-, hM'⟩, -⟩ := hD'.2
      refine ⟨hD'.1, hD'.2.1, hD'.2.2.1, ⟨len_take_snoc_le _ _ _ hIl, fun y hy => ?_⟩,
        ⟨len_take_snoc_le _ _ _ hMl, fun y hy => (mem_take_snoc hy).elim (hM' y) fun heq => heq ▸ sat_meta_small (k := 0) hS y⟩,
        hD'.2.2.2.2.2⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact hI' y hy
      · refine ⟨sat_sid_small (k := 0) hS _,
          hx ▸ sat_mono (aEnc ℓ Pt) _ _ _ _ (kindUniformShp_le le_rfl le_rfl (Nat.le_succ k) le_rfl _) (hSn.2 e he).2.2,
          sat_idKey_small (k := 0) _, sat_idKey_small (k := 0) _, sat_bv256_small (k := 0) _, ?_⟩
        rcases hxg : y.2.2.2.2.2 with _ | gs
        · trivial
        · obtain ⟨h₁, h₂, ht⟩ := hgs gs hxg; exact sat_gs0 gs h₁ h₂ ht
  · rcases hs with rfl | ⟨sh, rfl, hsh0⟩
    · exact ⟨hSl.trans (Nat.le_succ k), fun y hy => sat_mono (aEnc ℓ Pt) _ _ _ _ hsh (hSs y hy)⟩
    · exact ⟨len_take_snoc_le _ _ _ hSl, fun y hy =>
        (mem_take_snoc hy).elim (fun hy => sat_mono (aEnc ℓ Pt) _ _ _ _ hsh (hSs y hy))
          fun heq => heq ▸ sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (Nat.zero_le _)) hsh0⟩

theorem finishStart_shp_state (hS : SetupFits32 S) {nIO : ℕ} {b : QueryBudget}
    {qStart qTot m epMax nI : ℕ} (hm : m < qTot)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot (m + 1) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPostShp S ℓ Pt epMax nI s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (nI + 1) (s.2 ++ [sh]) ∧ Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) (d', ss') := by
  have h1 := finishStart_shp_step hS ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) s).1 h).1 hd ss' hs
  rwa [show qTot - (m + 1) + 1 = qTot - m by omega] at h1

@[expose] def sh0 (t : Ty (atomicSig ℓ Pt)) (v : t.denote) : Prop :=
  Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) 0 (0 + 2 ^ 32) t) v

theorem sh0_v1 (bs : (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : bs.length ≤ 2 ^ 17) : sh0 (_root_.ReductionDsl.B (ℓ := ℓ) (Pt := Pt) 32) bs :=
  ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 18 * ℓ + 2 ^ 21; rw [aEnc_bytes_length]; omega⟩

theorem sh0_u64 (v : BitVec 64) : sh0 (_root_.ReductionDsl.U64 (ℓ := ℓ) (Pt := Pt)) v :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega,
   by change (BitCodec.encode v).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

end State

section Walk

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

theorem initKemTrack_shp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (pqrKeyE : Expr KO Γ (_root_.ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) pqrKeyE) (fun _ t => sh0 _ t) := by
  unfold initKemTrackE2EE
  exact KESuppNF.letE (Ra := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _) (KESuppNF.of_qFree rfl fun _ _ => sh0_u64 _)
      (KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _) (KESuppNF.of_qFree rfl fun _ _ => trivial)
        (KESuppNF.pair (Ra := fun _ => sh0 _) (Rb := fun _ => sh0 _)
          (KESuppNF.pair (initV1_len hWin true _) (initV1_len hWin false _) fun _ _ _ _ h₁ h₂ => ⟨sh0_v1 _ h₁, sh0_v1 _ h₂⟩)
          (KESuppNF.of_qFree rfl fun _ _ => ⟨⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, trivial⟩)
          fun _ _ _ _ ha hb => ⟨ha, hb⟩)
        fun _ _ _ _ ha hb => ⟨ha, hb⟩)
      fun _ _ _ _ ha hb => ⟨ha, hb⟩)

theorem finishStart_shp_le_closed (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (nIO : ℕ) (b bOn : QueryBudget) (qStart qTot m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) :=
  finishStart_walk hWin bOn qStart (m := m) (qTot := qTot)
    (finishSpkBodyShp_sem hWin (Nat.zero_le _) bOn qStart)
    (fun kE => KESuppNF.pair
      (R := fun _ (sh : (sessHTy ℓ Pt).denote) => Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh)
      (initKemTrack_shp (S := S) (cap := cap) hWin kE)
      (KESuppNF.of_qFree rfl fun _ _ => rfl)
      fun _ _ _ _ ha hb => hb ▸ ⟨ha, Nat.zero_le _, fun _ h => nomatch h⟩)
    (fun _ _ hm hK hd ss' hs => finishStart_shp_state hS hm hK hd ss' hs)

end Walk
end S_FinishStartShp

@[expose] def e_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (finishStartCtx S ℓ Pt [])
      (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) :=
  finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
    (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0

@[expose] def c_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (finishStartCtx S ℓ Pt [])
      (.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))) :=
  .ret (e_fs S ℓ Pt MP b qStart)

@[expose] def ε_fs (S : Setup) (ℓ : ℕ) {Pt : Type} (nIO qTot : ℕ) :
    AEnv (finishStartCtx S ℓ Pt []) :=
  .cons (1, 256)
    (.cons (tightShp _ (codecShp (2 ^ 17) _))
      (.cons (tightShp _ (codecShp (2 ^ 17) _))
        (.cons (codecShp 0 _)
          (.cons (tightShp _ (kindReachShp S ℓ nIO qTot), codecShp 0 _) .nil))))

section EnvSatFS

@[expose] def fsPre (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : QueryBudget) (nIO qStart qTot m : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (finishStartCtx S ℓ Pt Γ')) : Prop :=
  m < qTot ∧
    KindReach S ℓ nIO b qStart qTot (m + 1)
      (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17

theorem envSat_ε_fs {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) {b : QueryBudget} {nIO qStart qTot m : ℕ}
    (ρ : Env (finishStartCtx S ℓ Pt []))
    (hP : fsPre S ℓ Pt b nIO qStart qTot m ρ) :
    EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot) ρ := by
  rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨⟨idx, rcv⟩, _ | ⟨⟨σH, sid⟩, ρ_nil⟩⟩⟩⟩⟩
  cases ρ_nil
  obtain ⟨_, hReach, hkr2, hkr1⟩ := hP
  have h12 : (2 ^ 12 : ℕ) ≤ 2 ^ 17 := by norm_num
  have hShpQ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO qTot) σH :=
    sat_mono (aEnc ℓ Pt) _ _ _ σH
      ⟨kindDrvShpK_le (S := S) (ℓ := ℓ) (Pt := Pt) nIO (Nat.sub_le qTot (m + 1)),
        Nat.sub_le qTot (m + 1), kindSessHShp_le ℓ (Nat.sub_le qTot (m + 1))⟩
      ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) σH).1 hReach).1
  exact ⟨⟨le_rfl, by change (BitCodec.encode ac).length ≤ 256; rw [encode_bv_length]⟩,
    sat_tightShp _ _ kr2 (sat_keyIndR_of_encode_le h12 kr2 hkr2),
    sat_tightShp _ _ kr1 (sat_keyIndR_of_encode_le h12 kr1 hkr1),
    ⟨sat_fin 0 hS.1 idx, sat_fin 0 hS.2.1 rcv⟩,
    ⟨sat_tightShp _ _ σH hShpQ, sat_sid hS 0 sid⟩, trivial⟩

end EnvSatFS

section PrefixRename
private theorem liftRen_comp_local {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (g : ∀ ⦃_⦄, Var Δ _ → Var Ξ _) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by funext u v; cases v <;> rfl

private theorem expr_renameM_renameM_local {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (g : ∀ ⦃_⦄, Var Δ _ → Var Ξ _),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ <;> intro f g <;> simp only [Expr.renameM, liftRen_comp_local, *]

private theorem renameM_wkTop1 {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {a t : Ty S₀}
    (g : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (e : Expr O [a] t) :
    (Expr.wkTop1 e).renameM (liftRen g) = Expr.wkTop1 e := by
  dsimp only [Expr.wkTop1]; rw [expr_renameM_renameM_local]
  congr 1; funext _ v; cases v with | zero => rfl | succ v => nomatch v

private theorem renameM_wk1E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (g : ∀ ⦃_⦄, Var Γ _ → Var Δ _) (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) :
    (wk1E (P := P) (C := C) (K := K) (decT := decT) (encT := encT) e).renameM
      (liftRen g : ∀ ⦃_⦄, Var (a :: Γ) _ → Var (a :: Δ) _) =
    wk1E (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (e.renameM g) := by
  dsimp only [wk1E]; rw [expr_renameM_renameM_local, expr_renameM_renameM_local]; rfl

@[expose] def prefixRen {S₀ : Sig} :
    {Γ₁ : List (Ty S₀)} → (Γ₂ : List (Ty S₀)) → ∀ ⦃u⦄, Var Γ₁ u → Var (Γ₁ ++ Γ₂) u
  | _ :: _, _, _, .zero => .zero
  | _ :: _, Γ₂, _, .succ v => .succ (prefixRen Γ₂ v)

theorem renameM_e_fs (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    (e_fs S ℓ Pt MP b qStart).renameM (prefixRen (Γ₁ := finishStartCtx S ℓ Pt []) Γ') =
    finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
      (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 := by
  dsimp only [e_fs, finishStartSpkHaltedClampedE, liftLet1E, Expr.renameM]
  rw [renameM_wkTop1]
  iterate 5 rw [renameM_wk1E]
  rfl
end PrefixRename

theorem hsem_c_fs {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {b : QueryBudget} {nIO qStart qTot m : ℕ} (hq144 : qTot ≤ 2 ^ 144) (hcap : 2 ^ 17 ≤ cap) :
    KSupp S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := [])) (c_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) := by
  have hShp : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := [])) (c_fs S ℓ Pt MP b qStart)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) :=
    KSuppNF.conseq
      (finishStart_shp_le_closed (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt) (MP := MP)
        hWin hS nIO b (onlineClampedBudget b) qStart qTot m [])
      (fun _ ⟨hm, hR, h1, h2⟩ => ⟨hm, hR, h1.trans hcap, h2.trans hcap⟩) (fun _ _ _ h => h)
  have hSem : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := [])) (c_fs S ℓ Pt MP b qStart)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) :=
    KSuppNF.conseq
      (finishStart_sem (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt) (MP := MP)
        hWin hq144 (le_rfl : (onlineClampedBudget b).q_total ≤ min b.q_on b.q_total) [])
      (fun _ ⟨hm, hR, h1, h2⟩ =>
        ⟨hm, ((kindReach_iff S ℓ nIO b qStart qTot (m + 1) _).1 hR).2, h1.trans hcap, h2.trans hcap⟩)
      (fun _ _ _ h => h)
  exact kSupp_of_nf (KSuppNF.conseq (KSuppNF.and hShp hSem) (fun _ h => h)
    (fun _ y _ h => (kindReach_iff S ℓ nIO b qStart qTot m y.2).2 h))

private theorem lift_fs_keok {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {b : QueryBudget} {nIO qStart qTot m B : ℕ} (Γ' : List (Ty (atomicSig ℓ Pt)))
    (hKeok0 : KEOK S ℓ w cap MP hWin qc Q_dom (fsPre S ℓ Pt b nIO qStart qTot m (Γ' := []))
      (e_fs S ℓ Pt MP b qStart) (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B) :
    KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B := by
  unfold KEOK
  rw [← renameM_e_fs S ℓ Pt MP b qStart Γ', lowerKindE_renameM]
  exact hKeok0.renameM (prefixRen (Γ₁ := finishStartCtx S ℓ Pt []) Γ') fun ρ' hP' hρ' => by
    rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _⟩⟩⟩⟩⟩
    exact ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))), hP',
      ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, trivial⟩,
      (fun _ v => by rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩ <;> first | rfl | exact nomatch v),
      fun _ hy => hy⟩

theorem KEOK.post_and_ksupp {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q Rsem : Env Γ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hsem : KSupp S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) Rsem) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => Q ρ y ∧ Rsem ρ y) B :=
  KindOK.post_and he Rsem hsem

theorem finishStart_keok_of_hwalk {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {b : QueryBudget} {nIO qStart qTot B : ℕ}
    {Qwalk : Env (finishStartCtx S ℓ Pt []) →
      (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote → Prop}
    (hS : SetupFits32 S) (hq144 : qTot ≤ 2 ^ 144) (hcap : 2 ^ 17 ≤ cap)
    (hwalk : KEOK S ℓ w cap MP hWin qc Q_dom
      (EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot)) (e_fs S ℓ Pt MP b qStart) Qwalk B) :
    ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
      KEOK S ℓ w cap MP hWin qc Q_dom (Γ := finishStartCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ 2 ^ 17 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B := fun _ Γ' =>
  lift_fs_keok Γ' (KEOK.conseq
    (KEOK.post_and_ksupp (KEOK.conseq hwalk (fun ρ hP _ => envSat_ε_fs hS ρ hP)
      (fun _ _ _ _ hQ => hQ) le_rfl) (hsem_c_fs hWin hS hq144 hcap))
    (fun _ hP _ => hP) (fun _ _ _ _ hQ => hQ.2) le_rfl)

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
