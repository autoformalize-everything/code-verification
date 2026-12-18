/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# Shadow-Indexed Session-Arm Simulation for `KeyInd` Gap-DH

Forgetful step-simulation (`KeyIndStepSim`) and `GdhSimInv` preservation for the four online
session query arms (`.initiateOPK`, `.initiateNoOPK`, `.acceptOPK`, `.acceptNoOPK`) across the
shadow-indexed `KeyInd` Gap-DH and 1-key active reductions.
-/

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimSess

set_option autoImplicit false

public section

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Iface pqAtomicSig pqAtomicOps pqKeyIndCodec drKeyT findML)
open _root_.SignalPqxdh (Bytes Setup QueryBudget KeyIndQuery F_X25519)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.LegacyCosted (
  pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface B U32
  ChallengerOracle pqChalIface keyIndCodec keyIndQenc bundleV hdrV
)
open Computational.Proofs.ReductionDsl.StepSim (bumpPred)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedVal projVal projVal_embedVal embedVal_projVal embedEnv
  mapComp mapComp_eval tlGapDhKeyInd tlSigDdhKeyInd liftKeyInd1Stage
  tlPrimKeyInd keyIndUnsupportedPrimW liftKeyIndHandle liftKeyIndHandle_eval
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  sigKeyInd1KeyActiveAtomicProg fgKeyInd1KeyGapDhActiveAtomicProg
  sig1KeyActiveStTy S1ARS saTP saInner optNatMatchesE extract1KeyActiveC
  sig1KeyActiveInitPrinB sig1KeyActiveInitiateCheckC sig1KeyActivePreDispatchC
  sig1KeyActiveHandleC sigKeyInd1KeyActiveDslProg
  gdh1KeyActiveStateTy callGdhActiveHandle
  initPrin1KeyActiveGdhB genSpk1KeyActiveGdhB genSpkGdhActiveB genOpkActiveGdhB
  initiateActiveGdhB initiateGdhActiveInnerB gdh1KeyActiveHandle
  fgKeyInd1KeyGapDhActiveDslProg
)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyKindHandleC gdh1KeyKindHandleC
  sig1KeyActiveKindStTy gdh1KeyActiveKindStateTy
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg
  liftSigDdhSessArm
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoCacheRefine (
  TaggedEntry roEntriesOf roEntriesOf_cons_sess ShadowRelB192
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  dispatchKeyIndQ runAt2 initPayToNatE accPayToNatE
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  keyIndSimPred keyIndSimBounds keyIndSimPred_zero_iff_kind keyIndSimPred_one_iff_kind
  bumpPred_keyIndSimPred_sum dispatchKeyIndQ_eval runAt2_eval
  fixSent beq_fixSent_of_le_mOn
  stPrinList stSpksList stOpksList stSessList stRespsList stUsedOList stUsedNList stKybList stAdvList
  BaseOnlineLenInv take_min_eq_of_length_le
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget
  seqFgEntryTy fgSessCtrTy fgListAndShadowTy fgPatchShadowC
  fgShadowAtomicTy simShadowAtomicTy
  initiateGdh2ShadowB initiateGdhActiveShadowInnerB
  acceptOpkGdhCoreShadowB acceptOpkGdh2ShadowB acceptNoOpkGdhShadowB
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV caseSumV findMV anyMV eFind eAny eMap eLet eLet2 eCaseOpt eCaseSum
  letV_eval Ext.refl_wk' Ext.step_wk' Env.get_zero' Env.get_succ'
  drKeyTy fgPosTy fgPatchEntryTy keyIndStateTy simTy paramsTy params2Ty
  principalEntryTy spkBundleEntryTy opkEntryTy preKeyBundleTy
  keyIndSessionEntryTy keyIndRespEntryTy keyIndRespTy initQTy accQTy
  keyIndQueryTy gdhState2Ty
  fePos1 fePos2 fePos3 fePos4 feSs feDk feMk
  stMk stSecb stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stUpd
  smMk smBase smFgL smRaw smLog smPows smUpd
  peSecIKA0 peIkAPk sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeOpkSk oeOpkPk oeConsumed oeUpd
  buSpkB buOpkB buPqspkB
  hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seSid sePeerOpk sePeerPqspk seHdr seUpd
  reOpk rePqspk reHdr reMk reUpd
  qHdr qK qJ qO qKJO rNone rDrKey rAccFresh rInitUnfresh rHdr
  optFst optSnd initSidE sidEq_eval encEC_eval encKEM_eval litB_eval natEq_eval kyberEq
  ddhEqC ddhEqOptC entryMatchesC fgPatchC eqB orE isSomeE natEq nat2Eq nat3Eq
  eqU32 optU32Eq optBytesEq getDBytes u32OfNat lenB litB nonZero32 encEC encKEM widenEC
  qPow8 qSigVerify qKemEncaps qKemDecaps qX25519Base qX25519 qIsCanonical
  sBytes32 sRandom64 sDrKey96 qSigPkGen qSigSign qKemKeyGen
  findHonestC isGameSpkC isGameOpkC resolveSigPkC honestPeerC checkProvC partnerC kyberCheckE
  isAdvPowsE koskSenderOkPowsC koskBundleOkPowsC lookupSpkSkC chooseRespRandC chooseInitRandC
  mkSecretPosC mkPairPosC computePosC computeOptPosInitC finishAcceptGdhC
  liftBase gPrim s1Prim qSigDdhSign
  s1Base s1Fg s1Forgery s1Pk s1Upd
  paU paV paUp paDhFlag paEphIdx paOpkMode
  pa2Mk pa2U pa2DhFlag pa2EphTarget pa2OpkMode ephSidMatchesE
  gdhHandle2 wrapBase2 wrapSim2 initPrinGdh2B genSpkGdh2B genOpkGdh2B
  initiateGdh2B acceptOpkGdh2B acceptNoOpkGdhB corruptB testB roParsedC roRawFallbackC
  revealB registerGdhB revealSpkB sig1KeyTargetGenSpkB
  liftGdhToSigDdh liftGdhToSigDdh_eval embedGdhSigDdh_bind embedGdhSigDdh_pure renamePair
)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (
  liftGdhComp liftGdhComp_eval
  liftGdhToSign_bind liftGdhToSign_map liftGdhToSign_pure mem_support_liftGdhToSign
  pullEnv_twoVarRen renameComp renameComp_eval
)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  FgEntryA fgEntryDk RoFgEntryWf
  gdhLift1Key_valid fixParamsSent forgetSig1KeyActiveK forgetGdh1KeyActiveK
  GdhSimInv Sig1KeyActiveSimInv Gdh1KeyActiveSimInv KeyIndStepSim
  entryMatchesC_unsupported_zero
)

private abbrev E := Expr pqxdhOps
private abbrev C {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) := Comp pqxdhOps I

@[local simp] private theorem v_eval_cons {Γ Δ : List PT} {σ τ : PT} [Ext Γ Δ]
    (x : Var Γ τ) (a : σ.denote) (env : Env Δ) :
    (@v Γ (σ :: Δ) τ Ext.step x).eval (.cons a env) = (v x).eval env := rfl

@[local simp] private theorem v_zero_eval {Γ : List PT} {τ : PT} (a : τ.denote) (env : Env Γ) :
    (@v (τ :: Γ) (τ :: Γ) τ Ext.refl .zero).eval (.cons a env) = a := rfl

@[local simp] private theorem env_get_zero {Γ : List PT} {τ : PT}
    (x : τ.denote) (env : Env Γ) : (Env.cons x env).get Var.zero = x := rfl

@[local simp] private theorem env_get_succ {Γ : List PT} {τ σ : PT}
    (i : Var Γ τ) (x : σ.denote) (env : Env Γ) : (Env.cons x env).get (Var.succ i) = env.get i := rfl

private theorem bind_congr' {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {m₁ m₂ : OracleComp spec α} {k₁ k₂ : α → OracleComp spec β}
    (hm : m₁ = m₂) (hk : ∀ a, k₁ a = k₂ a) : (m₁ >>= k₁) = (m₂ >>= k₂) := by
  rw [hm]; exact congrArg (_ >>= ·) (funext hk)

private theorem op_eval_congr {Γ₁ Γ₂ : List PT} (op : pqxdhOps.Op)
    {e₁ : E Γ₁ (pqxdhOps.dom op)} {e₂ : E Γ₂ (pqxdhOps.dom op)} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (h : e₁.eval env₁ = e₂.eval env₂) :
    (Expr.op op e₁).eval env₁ = (Expr.op op e₂).eval env₂ := congrArg (pqxdhOps.eval op) h

private theorem query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {tag : I.Tag} {e₁ : E Γ₁ (I.dom tag)} {e₂ : E Γ₂ (I.dom tag)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (Comp.query tag e₁ : C I Γ₁ (I.cod tag)).eval env₁ =
      (Comp.query tag e₂ : C I Γ₂ (I.cod tag)).eval env₂ := by
  simp only [Comp.eval]; rw [h]

private theorem qPow8_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (B 32)} {e₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qPow8 e₁).eval env₁ = (qPow8 e₂).eval env₂ := query_eval_congr h

private theorem qX25519_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod (B 32) (B 32))} {e₂ : E Γ₂ (.prod (B 32) (B 32))}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qX25519 e₁).eval env₁ = (qX25519 e₂).eval env₂ := query_eval_congr h

private theorem qX25519Base_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (B 32)} {e₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qX25519Base e₁).eval env₁ = (qX25519Base e₂).eval env₂ := query_eval_congr h

private theorem qIsCanonical_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (B 32)} {e₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qIsCanonical e₁).eval env₁ = (qIsCanonical e₂).eval env₂ := query_eval_congr h

private theorem qSigVerify_congr {m : ℕ+} {Γ₁ Γ₂ : List PT}
    {e₁ : E Γ₁ (.prod (B 32) (.prod (B m) (B 64)))} {e₂ : E Γ₂ (.prod (B 32) (.prod (B m) (B 64)))}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qSigVerify m e₁).eval env₁ = (qSigVerify m e₂).eval env₂ := query_eval_congr h

private theorem qKemEncaps_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod (B 1568) (B 32))} {e₂ : E Γ₂ (.prod (B 1568) (B 32))}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qKemEncaps e₁).eval env₁ = (qKemEncaps e₂).eval env₂ := query_eval_congr h

private theorem qKemDecaps_congr {Γ₁ Γ₂ : List PT} {e₁ : E Γ₁ (.prod (B 3168) (B 1568))} {e₂ : E Γ₂ (.prod (B 3168) (B 1568))}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (h : e₁.eval env₁ = e₂.eval env₂) :
    (qKemDecaps e₁).eval env₁ = (qKemDecaps e₂).eval env₂ := query_eval_congr h

private theorem liftBase_eq_liftChal {Ch : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : C pqPrimIface Γ t) : liftBase (C := Ch) c = _root_.ReductionDsl.Comp.liftChal (C := Ch) c := by
  induction c <;> simp [liftBase, _root_.ReductionDsl.Comp.liftChal, *] <;> rfl

private theorem liftBase_eval_congr {Ch : ChallengerOracle} {Γ₁ Γ₂ : List PT} {t : PT}
    {c₁ : C pqPrimIface Γ₁ t} {c₂ : C pqPrimIface Γ₂ t} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (h : c₁.eval env₁ = c₂.eval env₂) :
    (liftBase (C := Ch) c₁).eval env₁ = (liftBase (C := Ch) c₂).eval env₂ := by
  rw [liftBase_eq_liftChal, liftBase_eq_liftChal,
    _root_.ReductionDsl.Comp.eval_liftChal, _root_.ReductionDsl.Comp.eval_liftChal, h]

private theorem ddhEqC_eval_congr {Γ₁ Γ₂ : List PT}
    {p1₁ p2₁ : E Γ₁ fgPosTy} {p1₂ p2₂ : E Γ₂ fgPosTy} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hp1 : p1₁.eval env₁ = p1₂.eval env₂) (hp2 : p2₁.eval env₁ = p2₂.eval env₂) :
    (ddhEqC p1₁ p2₁).eval env₁ = (ddhEqC p1₂ p2₂).eval env₂ := by
  unfold ddhEqC
  simp only [letV_eval, caseSumV, Comp.eval, Expr.eval, v,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hp1, hp2]
  rcases p1₂.eval env₂ with _ | _ <;> rcases p2₂.eval env₂ with _ | _ <;> rfl

private theorem ddhEqOptC_eval_congr {Γ₁ Γ₂ : List PT}
    {p1₁ p2₁ : E Γ₁ (.opt fgPosTy)} {p1₂ p2₂ : E Γ₂ (.opt fgPosTy)} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hp1 : p1₁.eval env₁ = p1₂.eval env₂) (hp2 : p2₁.eval env₁ = p2₂.eval env₂) :
    (ddhEqOptC p1₁ p2₁).eval env₁ = (ddhEqOptC p1₂ p2₂).eval env₂ := by
  unfold ddhEqOptC
  simp only [letV_eval, caseOptV, Comp.eval, Expr.eval, v,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hp1, hp2]
  rcases p1₂.eval env₂ with _ | _ <;> rcases p2₂.eval env₂ with _ | _ <;> rfl

private theorem entryMatchesC_eval_congr
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁]
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] [Ext Γ₄' Δ₂] [Ext Γ₅' Δ₂]
    {pos1₁ : Var Γ₁ fgPosTy} {pos2₁ : Var Γ₂ fgPosTy} {pos3₁ : Var Γ₃ fgPosTy}
    {pos4₁ : Var Γ₄ (.opt fgPosTy)} {ss₁ : Var Γ₅ (B 32)} {e₁ : Var Δ₁ fgPatchEntryTy}
    {pos1₂ : Var Γ₁' fgPosTy} {pos2₂ : Var Γ₂' fgPosTy} {pos3₂ : Var Γ₃' fgPosTy}
    {pos4₂ : Var Γ₄' (.opt fgPosTy)} {ss₂ : Var Γ₅' (B 32)} {e₂ : Var Δ₂ fgPatchEntryTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hp1 : env₁.get (Ext.wk pos1₁) = env₂.get (Ext.wk pos1₂))
    (hp2 : env₁.get (Ext.wk pos2₁) = env₂.get (Ext.wk pos2₂))
    (hp3 : env₁.get (Ext.wk pos3₁) = env₂.get (Ext.wk pos3₂))
    (hp4 : env₁.get (Ext.wk pos4₁) = env₂.get (Ext.wk pos4₂))
    (hss : env₁.get (Ext.wk ss₁) = env₂.get (Ext.wk ss₂))
    (he  : env₁.get e₁ = env₂.get e₂) :
    (entryMatchesC pos1₁ pos2₁ pos3₁ pos4₁ ss₁ e₁).eval env₁ =
      (entryMatchesC pos1₂ pos2₂ pos3₂ pos4₂ ss₂ e₂).eval env₂ := by
  unfold entryMatchesC
  have hCond : (Expr.not (eqB (v ss₁) (feSs (v e₁)))).eval env₁ =
      (Expr.not (eqB (v ss₂) (feSs (v e₂)))).eval env₂ := by
    simp only [Expr.eval, v, feSs, eqB, Ext.refl_wk', hss, he]
  simp only [Comp.eval, hCond]
  split_ifs
  · rfl
  · simp only [bindV, Comp.eval]
    refine bind_congr' (ddhEqC_eval_congr (by simp [v, Expr.eval, hp1])
      (by simp [fePos1, v, Expr.eval, Ext.refl_wk', he])) fun _ => ?_
    refine bind_congr' (ddhEqC_eval_congr (by simp [v, Expr.eval, Env.get_succ', Ext.step_wk', hp2])
      (by simp [fePos2, v, Expr.eval, Env.get_succ', Ext.step_wk', Ext.refl_wk', he])) fun _ => ?_
    refine bind_congr' (ddhEqC_eval_congr (by simp [v, Expr.eval, Env.get_succ', Ext.step_wk', hp3])
      (by simp [fePos3, v, Expr.eval, Env.get_succ', Ext.step_wk', Ext.refl_wk', he])) fun _ => ?_
    refine bind_congr' (ddhEqOptC_eval_congr (by simp [v, Expr.eval, Env.get_succ', Ext.step_wk', hp4])
      (by simp [fePos4, v, Expr.eval, Env.get_succ', Ext.step_wk', Ext.refl_wk', he])) fun _ => rfl

/-- Online `fgPatchShadowC` vs `fgPatchC` simulation and `ShadowRelB192` preservation. -/
theorem fgPatchShadowC_sim {S : Setup} {b : QueryBudget}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁]
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] [Ext Γ₄' Δ₂] [Ext Γ₅' Δ₂]
    (pos1₁ : Var Γ₁ fgPosTy) (pos2₁ : Var Γ₂ fgPosTy) (pos3₁ : Var Γ₃ fgPosTy)
    (pos4₁ : Var Γ₄ (.opt fgPosTy)) (ss₁ : Var Γ₅ (B 32))
    (fgL₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy))
    (fgSess₁ : Expr pqxdhOps Δ₁ (.list seqFgEntryTy))
    (ctr₁ : Expr pqxdhOps Δ₁ .nat)
    (pos1₂ : Var Γ₁' fgPosTy) (pos2₂ : Var Γ₂' fgPosTy) (pos3₂ : Var Γ₃' fgPosTy)
    (pos4₂ : Var Γ₄' (.opt fgPosTy)) (ss₂ : Var Γ₅' (B 32))
    (fgL₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy))
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (fgRoAvl : _)
    (hp1 : env₁.get (Ext.wk pos1₁) = env₂.get (Ext.wk pos1₂))
    (hp2 : env₁.get (Ext.wk pos2₁) = env₂.get (Ext.wk pos2₂))
    (hp3 : env₁.get (Ext.wk pos3₁) = env₂.get (Ext.wk pos3₂))
    (hp4 : env₁.get (Ext.wk pos4₁) = env₂.get (Ext.wk pos4₂))
    (hss : env₁.get (Ext.wk ss₁) = env₂.get (Ext.wk ss₂))
    (hL  : fgL₁.eval env₁ = fgL₂.eval env₂)
    (hLenK : (fgL₁.eval env₁).length ≤ (keyIndKFuelsOfBudget S b).kFg)
    (hLenQ : (fgL₁.eval env₁).length ≤ b.q_total)
    (hCtrRoom : ctr₁.eval env₁ + 1 ≤ b.q_total)
    {c1 : ℕ}
    (hShadow : ∃ tagged : List (TaggedEntry Bytes FgEntryA),
      ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
        fgEntryDk (embedVal (.list fgPatchEntryTy) (fgL₁.eval env₁))
        tagged fgRoAvl (embedVal (.list seqFgEntryTy) (fgSess₁.eval env₁)) (ctr₁.eval env₁) ∧
      (∀ te ∈ tagged, ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
      (roEntriesOf fgEntryDk tagged).length ≤ c1) :
    (fun r => (r.1, r.2.1)) <$>
      (fgPatchShadowC (keyIndKFuelsOfBudget S b).kFg
        pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁).eval env₁ =
      (fgPatchC b.q_total pos1₂ pos2₂ pos3₂ pos4₂ ss₂ fgL₂).eval env₂ ∧
    ∀ r ∈ support
      ((fgPatchShadowC (keyIndKFuelsOfBudget S b).kFg
        pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁).eval env₁),
      (embedVal (.list seqFgEntryTy) r.2.2.1).length ≤
        (embedVal (.list seqFgEntryTy) (fgSess₁.eval env₁)).length + 1 ∧
      ∃ tagged' : List (TaggedEntry Bytes FgEntryA),
        ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
          fgEntryDk (embedVal (.list fgPatchEntryTy) r.2.1)
          tagged' fgRoAvl (embedVal (.list seqFgEntryTy) r.2.2.1) r.2.2.2 ∧
        (∀ te ∈ tagged', ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
        (roEntriesOf fgEntryDk tagged').length ≤ c1 := by
  obtain ⟨tagged, hRel, hValidRo, hRoLe⟩ := hShadow
  have hTake1 : List.take (keyIndKFuelsOfBudget S b).kFg (fgL₁.eval env₁) = fgL₁.eval env₁ :=
    List.take_of_length_le hLenK
  have hTake2 : List.take b.q_total (fgL₂.eval env₂) = fgL₁.eval env₁ := by
    rw [← hL]; exact List.take_of_length_le hLenQ
  unfold fgPatchShadowC fgPatchC
  simp only [letV_eval, bindV, caseOptV, findMV, Comp.eval, v, Expr.eval,
    Env.get_zero', Env.get_succ', Ext.step_wk', Ext.refl_wk', hTake1, hTake2, map_bind]
  have hFind :
      findML (fun x => (entryMatchesC pos1₁ pos2₁ pos3₁ pos4₁ ss₁ .zero).eval
        (Env.cons (t := fgPatchEntryTy) x
          (Env.cons (t := fgListAndShadowTy) (fgL₁.eval env₁, (fgSess₁.eval env₁, ctr₁.eval env₁)) env₁)))
        (fgL₁.eval env₁) =
      findML (fun x => (entryMatchesC pos1₂ pos2₂ pos3₂ pos4₂ ss₂ .zero).eval
        (Env.cons (t := fgPatchEntryTy) x
          (Env.cons (t := .list fgPatchEntryTy) (fgL₂.eval env₂) env₂)))
        (fgL₁.eval env₁) := by
    congr 1; funext x
    exact entryMatchesC_eval_congr
      (by simpa [Env.get_succ', Ext.step_wk', Ext.refl_wk'] using hp1)
      (by simpa [Env.get_succ', Ext.step_wk', Ext.refl_wk'] using hp2)
      (by simpa [Env.get_succ', Ext.step_wk', Ext.refl_wk'] using hp3)
      (by simpa [Env.get_succ', Ext.step_wk', Ext.refl_wk'] using hp4)
      (by simpa [Env.get_succ', Ext.step_wk', Ext.refl_wk'] using hss) rfl
  constructor
  · rw [hFind]; congr 1; funext o; rcases o with _ | _
    · dsimp only [Comp.eval]; simp only [map_bind, map_pure]
      exact bind_congr' rfl fun _ => by simp only [feMk, Expr.eval, Env.get_zero', Env.get_succ', hp1, hp2, hp3, hp4, hss, hL]
    · simp only [feDk, Expr.eval, Env.get_zero', hL, map_pure]
  · intro r hr
    rw [mem_support_bind_iff] at hr; rcases hr with ⟨_ | _, _, hr⟩
    · simp only [mem_support_bind_iff, mem_support_pure_iff] at hr
      rcases hr with ⟨dk, _, rfl⟩
      let newE : fgPatchEntryTy.denote :=
        (env₁.get (Ext.wk pos1₁), (env₁.get (Ext.wk pos2₁),
          (env₁.get (Ext.wk pos3₁), (env₁.get (Ext.wk pos4₁), (env₁.get (Ext.wk ss₁), dk)))))
      refine ⟨by simp only [embedVal, List.map_cons, List.length_cons]; exact Nat.le_refl _,
        ⟨⟨ctr₁.eval env₁, .sess, embedVal fgPatchEntryTy newE⟩ :: tagged,
          hRel.cons_sess (embedVal fgPatchEntryTy newE) hCtrRoom, ?_, by rw [roEntriesOf_cons_sess]; exact hRoLe⟩⟩
      intro te hMem sec hTag
      rcases List.mem_cons.mp hMem with rfl | hMem'
      · cases hTag
      · exact hValidRo te hMem' sec hTag
    · simp only [mem_support_pure_iff] at hr; subst hr
      exact ⟨Nat.le_succ _, ⟨tagged, hRel, hValidRo, hRoLe⟩⟩

private theorem eFind_congr_le {Γ₁ Γ₂ : List PT} {τ : PT} {K₁ K₂ : ℕ}
    {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → E (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → E (τ :: Γ₂) .bool}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (eFind K₁ xs₁ p₁).eval env₁ = (eFind K₂ xs₂ p₂).eval env₂ := by
  simp only [eFind, Expr.eval, List.take_of_length_le hLen, ← hxs, List.take_of_length_le (Nat.le_trans hLen hLe)]
  congr 1; exact funext hp

private theorem eAny_congr_le {Γ₁ Γ₂ : List PT} {τ : PT} {K₁ K₂ : ℕ}
    {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → E (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → E (τ :: Γ₂) .bool}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (eAny K₁ xs₁ p₁).eval env₁ = (eAny K₂ xs₂ p₂).eval env₂ := by
  simp only [eAny, Expr.eval, List.take_of_length_le hLen, ← hxs, List.take_of_length_le (Nat.le_trans hLen hLe)]
  congr 1; exact funext hp

private theorem eMap_congr_le {Γ₁ Γ₂ : List PT} {τ₁ τ₂ : PT} {K₁ K₂ : ℕ}
    {xs₁ : E Γ₁ (.list τ₁)} {xs₂ : E Γ₂ (.list τ₁)}
    {f₁ : Var (τ₁ :: Γ₁) τ₁ → E (τ₁ :: Γ₁) τ₂} {f₂ : Var (τ₁ :: Γ₂) τ₁ → E (τ₁ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hf : ∀ x, (f₁ .zero).eval (.cons x env₁) = (f₂ .zero).eval (.cons x env₂)) :
    (eMap K₁ xs₁ f₁).eval env₁ = (eMap K₂ xs₂ f₂).eval env₂ := by
  simp only [eMap, Expr.eval, List.take_of_length_le hLen, ← hxs, List.take_of_length_le (Nat.le_trans hLen hLe)]
  congr 1; exact funext hf

private theorem eMap_length_le {Γ : List PT} {τ₁ τ₂ : PT} {K : ℕ}
    (xs : E Γ (.list τ₁)) (f : Var (τ₁ :: Γ) τ₁ → E (τ₁ :: Γ) τ₂) (env : Env Γ) :
    ((eMap K xs f).eval env).length ≤ (xs.eval env).length := by
  simp only [eMap, Expr.eval, List.length_map, List.length_take]; exact Nat.min_le_right _ _

private theorem findMV_min_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {τ : PT} {K₁ K₂ N : ℕ}
    {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → C I (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → C I (τ :: Γ₂) .bool}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (findMV (min K₁ N) xs₁ p₁).eval env₁ = (findMV (min K₂ N) xs₂ p₂).eval env₂ := by
  simp only [findMV, Comp.eval, ← hxs, take_min_eq_of_length_le (xs₁.eval env₁) hLen hLe]
  congr 1; exact funext hp

private theorem anyMV_min_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {τ : PT} {K₁ K₂ N : ℕ}
    {xs₁ : E Γ₁ (.list τ)} {xs₂ : E Γ₂ (.list τ)}
    {p₁ : Var (τ :: Γ₁) τ → C I (τ :: Γ₁) .bool} {p₂ : Var (τ :: Γ₂) τ → C I (τ :: Γ₂) .bool}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hxs : xs₁.eval env₁ = xs₂.eval env₂)
    (hLen : (xs₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂)
    (hp : ∀ x, (p₁ .zero).eval (.cons x env₁) = (p₂ .zero).eval (.cons x env₂)) :
    (anyMV (min K₁ N) xs₁ p₁).eval env₁ = (anyMV (min K₂ N) xs₂ p₂).eval env₂ := by
  simp only [anyMV, Comp.eval, ← hxs, take_min_eq_of_length_le (xs₁.eval env₁) hLen hLe]
  congr 1; exact funext hp

private theorem findHonestC_sim (S : Setup) {K₁ K₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {ik₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {ik₂ : E Δ₂ (B 32)} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hik : ik₁.eval env₁ = ik₂.eval env₂)
    (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (findHonestC S K₁ st₁ ik₁).eval env₁ = (findHonestC S K₂ st₂ ik₂).eval env₂ := by
  simp only [findHonestC, letV_eval]
  refine findMV_min_congr (by simp [Expr.eval, hst]) (by simpa [stPrin, stPrinList, Expr.eval] using hLen) hLe fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [hik])) fun _ => ?_
  exact bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => by simp [Comp.eval, eqB, Expr.eval]

private theorem isGameSpkC_sim (S : Setup) {K₁ K₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {pk₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {pk₂ : E Δ₂ (B 32)} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hpk : pk₁.eval env₁ = pk₂.eval env₂)
    (hLen : (stSpksList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (isGameSpkC S K₁ st₁ pk₁).eval env₁ = (isGameSpkC S K₂ st₂ pk₂).eval env₂ := by
  simp only [isGameSpkC, letV_eval]
  refine anyMV_min_congr (by simp [Expr.eval, hst]) (by simpa [stSpks, stSpksList, Expr.eval] using hLen) hLe fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => ?_
  exact bind_congr' (qPow8_congr (by simp [hpk])) fun _ => by simp [Comp.eval, eqB, Expr.eval]

private theorem isGameOpkC_sim (S : Setup) {K₁ K₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {pk₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {pk₂ : E Δ₂ (B 32)} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hpk : pk₁.eval env₁ = pk₂.eval env₂)
    (hLen : (stOpksList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (isGameOpkC S K₁ st₁ pk₁).eval env₁ = (isGameOpkC S K₂ st₂ pk₂).eval env₂ := by
  simp only [isGameOpkC, letV_eval]
  refine anyMV_min_congr (by simp [Expr.eval, hst]) (by simpa [stOpks, stOpksList, Expr.eval] using hLen) hLe fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => ?_
  exact bind_congr' (qPow8_congr (by simp [hpk])) fun _ => by simp [Comp.eval, eqB, Expr.eval]

private theorem isAdvPowsE_sim {K₁ K₂ : ℕ} {Γ₁ Γ₂ : List PT}
    {pows₁ : E Γ₁ (.list (.prod (B 32) (B 32)))} {wPk₁ : E Γ₁ (B 32)}
    {pows₂ : E Γ₂ (.list (.prod (B 32) (B 32)))} {wPk₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hpows : pows₁.eval env₁ = pows₂.eval env₂) (hw : wPk₁.eval env₁ = wPk₂.eval env₂)
    (hLen : (pows₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (isAdvPowsE K₁ pows₁ wPk₁).eval env₁ = (isAdvPowsE K₂ pows₂ wPk₂).eval env₂ := by
  simp only [isAdvPowsE, eLet, Expr.eval]
  exact eAny_congr_le (by simp [Expr.eval, hpows]) (by simpa [Expr.eval] using hLen) hLe fun _ => by simp [Expr.eval, hw]

private theorem koskSenderOkPowsC_sim (S : Setup) {K₁ K₂ : ℕ} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy}
    {pows₁ : E Δ₁ (.list (.prod (B 32) (B 32)))} {ik₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {pows₂ : E Δ₂ (.list (.prod (B 32) (B 32)))} {ik₂ : E Δ₂ (B 32)}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hik : ik₁.eval env₁ = ik₂.eval env₂) (hPrin : (stPrinList ((v st₁).eval env₁)).length ≤ K₁)
    (hPows : (pows₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (koskSenderOkPowsC S K₁ st₁ pows₁ ik₁).eval env₁ = (koskSenderOkPowsC S K₂ st₂ pows₂ ik₂).eval env₂ := by
  simp only [koskSenderOkPowsC, letV_eval]
  refine bind_congr' (findHonestC_sim S (by simp [hst]) (by simp [Expr.eval, hik])
      (by simpa using hPrin) hLe) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hik])) fun _ => ?_
  simp only [Comp.eval, orE, isSomeE, Expr.eval, v_eval_cons, v_zero_eval]
  congr 1; congr 1
  exact isAdvPowsE_sim (by simp [Expr.eval, hpows]) (by simp) (by simpa [Expr.eval] using hPows) hLe

private theorem koskBundleOkPowsC_sim (S : Setup) {K₁ K₂ : ℕ} {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    {st₁ : Var Γ₁ keyIndStateTy} {pows₁ : E Δ₁ (.list (.prod (B 32) (B 32)))} {bu₁ : Var Γ₂ preKeyBundleTy}
    {st₂ : Var Γ₁' keyIndStateTy} {pows₂ : E Δ₂ (.list (.prod (B 32) (B 32)))} {bu₂ : Var Γ₂' preKeyBundleTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂) (hInv : BaseOnlineLenInv c ((v st₁).eval env₁))
    (hc : c 0 ≤ K₁) (hPows : (pows₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (koskBundleOkPowsC S K₁ st₁ pows₁ bu₁).eval env₁ = (koskBundleOkPowsC S K₂ st₂ pows₂ bu₂).eval env₂ := by
  have hPrin := Nat.le_trans hInv.prin_le hc
  have hSpks := Nat.le_trans hInv.spks_le hc
  have hOpks := Nat.le_trans hInv.opks_le hc
  simp only [koskBundleOkPowsC, letV_eval]
  refine bind_congr' (findHonestC_sim S (by simp [hst]) (by simp [Expr.eval, hbu])
      (by simpa using hPrin) hLe) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hbu])) fun _ => ?_
  refine bind_congr' (isGameSpkC_sim S (by simp [hst]) (by simp [Expr.eval, hbu])
      (by simpa using hSpks) hLe) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hbu])) fun _ => ?_
  refine bind_congr' ?_ fun _ => ?_
  · simp only [caseOptV, Comp.eval, buOpkB, Expr.eval, v_eval_cons, hbu]
    cases ((v bu₂).eval env₂).2.2.2.2.1 with
    | none => rfl
    | some _ =>
      refine bind_congr' (isGameOpkC_sim S (by simp [hst]) (by simp [Expr.eval]) (by simpa using hOpks) hLe) fun _ => ?_
      refine bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => ?_
      simp only [Comp.eval, orE, Expr.eval, v_eval_cons, v_zero_eval]
      congr 1; congr 1
      exact isAdvPowsE_sim (by simp [hpows]) (by simp) (by simpa using hPows) hLe
  · simp only [Comp.eval, Expr.eval]
    congr 1; congr 1; congr 1
    · simp only [orE, isSomeE, Expr.eval, v_eval_cons, v_zero_eval]; congr 1
      exact isAdvPowsE_sim (by simp [hpows]) (by simp) (by simpa using hPows) hLe
    · simp only [orE, Expr.eval, v_eval_cons, v_zero_eval]; congr 1
      exact isAdvPowsE_sim (by simp [hpows]) (by simp) (by simpa using hPows) hLe

private theorem mkSecretPosC_congr {Γ₁ Γ₂ : List PT} {z₁ : E Γ₁ (B 32)} {z₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hz : z₁.eval env₁ = z₂.eval env₂) :
    (mkSecretPosC z₁).eval env₁ = (mkSecretPosC z₂).eval env₂ := by
  simp only [mkSecretPosC, letV_eval]
  exact bind_congr' (liftBase_eval_congr (qIsCanonical_congr
      (by simp [hz]))) fun _ => by simp [Comp.eval, Expr.eval, hz]

private theorem mkPairPosC_congr {Γ₁ Γ₂ : List PT}
    {pk1₁ pk2₁ : E Γ₁ (B 32)} {pk1₂ pk2₂ : E Γ₂ (B 32)} {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (h1 : pk1₁.eval env₁ = pk1₂.eval env₂) (h2 : pk2₁.eval env₁ = pk2₂.eval env₂) :
    (mkPairPosC pk1₁ pk2₁).eval env₁ = (mkPairPosC pk1₂ pk2₂).eval env₂ := by
  simp only [mkPairPosC, letV_eval]
  refine bind_congr' (liftBase_eval_congr (qPow8_congr (by simp [Expr.eval, h1]))) fun _ => ?_
  exact bind_congr' (liftBase_eval_congr (qPow8_congr
      (by simp [Expr.eval, h2]))) fun _ => by simp [Comp.eval, Expr.eval, h1, h2]

private theorem computePosC_congr {Γ₁ Γ₂ : List PT}
    {sk1₁ sk2₁ pk1₁ pk2₁ : E Γ₁ (B 32)} {sk1₂ sk2₂ pk1₂ pk2₂ : E Γ₂ (B 32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hsk1 : sk1₁.eval env₁ = sk1₂.eval env₂) (hsk2 : sk2₁.eval env₁ = sk2₂.eval env₂)
    (hpk1 : pk1₁.eval env₁ = pk1₂.eval env₂) (hpk2 : pk2₁.eval env₁ = pk2₂.eval env₂) :
    (computePosC sk1₁ sk2₁ pk1₁ pk2₁).eval env₁ = (computePosC sk1₂ sk2₂ pk1₂ pk2₂).eval env₂ := by
  have hb1 : (Expr.not (natEq (lenB sk1₁) (.nat 0))).eval env₁ =
      (Expr.not (natEq (lenB sk1₂) (.nat 0))).eval env₂ := by
    simp only [Expr.eval, natEq_eval]
    exact congrArg (fun x => !(x == 0)) (congrArg (pqxdhOps.eval _) hsk1)
  have hb2 : (Expr.not (natEq (lenB sk2₁) (.nat 0))).eval env₁ =
      (Expr.not (natEq (lenB sk2₂) (.nat 0))).eval env₂ := by
    simp only [Expr.eval, natEq_eval]
    exact congrArg (fun x => !(x == 0)) (congrArg (pqxdhOps.eval _) hsk2)
  unfold computePosC; simp only [Comp.eval, hb1, hb2]
  split_ifs
  · exact bind_congr' (liftBase_eval_congr (qX25519_congr
        (by simp [Expr.eval, hsk1, hpk2]))) fun _ => mkSecretPosC_congr rfl
  · exact bind_congr' (liftBase_eval_congr (qX25519_congr
        (by simp [Expr.eval, hsk2, hpk1]))) fun _ => mkSecretPosC_congr rfl
  · exact mkPairPosC_congr hpk1 hpk2

private theorem computeOptPosInitC_congr {Γ₁ Γ₂ : List PT}
    {sk1₁ pk1₁ : E Γ₁ (B 32)} {opk₁ : E Γ₁ (.opt (.prod U32 (B 32)))}
    {sk1₂ pk1₂ : E Γ₂ (B 32)} {opk₂ : E Γ₂ (.opt (.prod U32 (B 32)))}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂}
    (hsk1 : sk1₁.eval env₁ = sk1₂.eval env₂) (hpk1 : pk1₁.eval env₁ = pk1₂.eval env₂)
    (hopk : opk₁.eval env₁ = opk₂.eval env₂) :
    (computeOptPosInitC sk1₁ pk1₁ opk₁).eval env₁ = (computeOptPosInitC sk1₂ pk1₂ opk₂).eval env₂ := by
  simp only [computeOptPosInitC, letV_eval, caseOptV, Comp.eval, Expr.eval, v_zero_eval, hopk]
  cases opk₂.eval env₂ with
  | none => rfl
  | some _ =>
    exact bind_congr' (computePosC_congr (by simp [Expr.eval, hsk1]) rfl (by simp [Expr.eval, hpk1])
        (by simp [Expr.eval])) fun _ => rfl

private theorem lookupSpkSkC_sim (S : Setup) {K₁ K₂ : Nat} {Γs₁ Δ₁ Γs₂ Δ₂ : List PT}
    [Ext Γs₁ Δ₁] [Ext Γs₂ Δ₂] {st₁ : Var Γs₁ keyIndStateTy}
    {pows₁ : E Δ₁ (.list (.prod (B 32) (B 32)))} {spk₁ : E Δ₁ (B 32)}
    {st₂ : Var Γs₂ keyIndStateTy} {pows₂ : E Δ₂ (.list (.prod (B 32) (B 32)))} {spk₂ : E Δ₂ (B 32)}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hpows : pows₁.eval env₁ = pows₂.eval env₂)
    (hspk : spk₁.eval env₁ = spk₂.eval env₂) (hSpks : (stSpksList ((v st₁).eval env₁)).length ≤ K₁)
    (hPows : (pows₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (lookupSpkSkC S K₁ st₁ pows₁ spk₁).eval env₁ = (lookupSpkSkC S K₂ st₂ pows₂ spk₂).eval env₂ := by
  simp only [lookupSpkSkC, letV_eval]
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hspk])) fun _ => ?_
  refine bind_congr' (findMV_min_congr (by simp [Expr.eval, hst])
    (by simpa [stSpks, stSpksList, Expr.eval] using hSpks) hLe fun _ =>
      bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => by simp [Comp.eval, eqB, Expr.eval]) fun found => ?_
  simp only [Comp.eval, eCaseOpt, eFind, eqB, litB, Expr.eval, v_eval_cons, v_zero_eval]
  cases found with
  | some _ => rfl
  | none => rw [List.take_of_length_le hPows, hpows, List.take_of_length_le (Nat.le_trans (hpows ▸ hPows) hLe)]

private theorem resolveSigPkC_sim (S : Setup) {K₁ K₂ : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {ik₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {ik₂ : E Δ₂ (B 32)} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hik : ik₁.eval env₁ = ik₂.eval env₂)
    (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (resolveSigPkC S K₁ st₁ ik₁).eval env₁ = (resolveSigPkC S K₂ st₂ ik₂).eval env₂ := by
  simp only [resolveSigPkC, letV_eval]
  refine bind_congr' (findHonestC_sim S (by simp [hst]) (by simp [hik]) (by simpa using hLen) hLe) fun f => ?_
  simp only [Comp.eval, eCaseOpt, Expr.eval, v_zero_eval]; cases f <;> simp [hik]

private theorem honestPeerC_sim (S : Setup) {K₁ K₂ : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {ik₁ : E Δ₁ (B 32)}
    {st₂ : Var Γ₂ keyIndStateTy} {ik₂ : E Δ₂ (B 32)} {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hik : ik₁.eval env₁ = ik₂.eval env₂)
    (hLen : (stPrinList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (honestPeerC S K₁ st₁ ik₁).eval env₁ = (honestPeerC S K₂ st₂ ik₂).eval env₂ := by
  simp only [honestPeerC]
  refine bind_congr' (findHonestC_sim S hst hik hLen hLe) fun f => ?_
  simp only [Comp.eval, eCaseOpt, Expr.eval, v_zero_eval]; cases f <;> simp

private theorem letV_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ : PT} {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {f₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ} {f₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (he : e₁.eval env₁ = e₂.eval env₂)
    (hf : ∀ x, (f₁ .zero).eval (.cons x env₁) = (f₂ .zero).eval (.cons x env₂)) :
    (letV e₁ f₁).eval env₁ = (letV e₂ f₂).eval env₂ := by
  simp only [letV_eval, he]; exact hf _

private theorem checkProvC_sim (S : Setup) {K₁ K₂ : Nat} {Γs₁ Γb₁ Δ₁ Γs₂ Γb₂ Δ₂ : List PT}
    [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂]
    {st₁ : Var Γs₁ keyIndStateTy} {bu₁ : Var Γb₁ preKeyBundleTy}
    {st₂ : Var Γs₂ keyIndStateTy} {bu₂ : Var Γb₂ preKeyBundleTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v st₁).eval env₁)) (hc : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (checkProvC S K₁ st₁ bu₁).eval env₁ = (checkProvC S K₂ st₂ bu₂).eval env₂ := by
  have hPrin := Nat.le_trans hInv.prin_le hc
  have hSpks := Nat.le_trans hInv.spks_le hc
  have hOpks := Nat.le_trans hInv.opks_le hc
  simp only [checkProvC]
  refine bind_congr' (findHonestC_sim S hst (by simp [Expr.eval, hbu]) hPrin hLe) fun f => ?_
  simp only [caseOptV, Comp.eval, v_zero_eval]
  cases f with
  | none => rfl
  | some _ =>
    refine bind_congr' (anyMV_min_congr (by simp [Expr.eval, hst])
      (by simpa [stSpks, stSpksList, Expr.eval] using hSpks) hLe fun _ =>
        bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ =>
        bind_congr' (qPow8_congr (by simp [Expr.eval, hbu])) fun _ => by
          simp only [Comp.eval, natEq, eqB, Expr.eval, v_eval_cons, v_zero_eval]; rfl) fun _ => ?_
    refine letV_congr (eAny_congr_le (by simp [Expr.eval, hst])
      (by simpa [stSpks, stSpksList, Expr.eval] using hSpks) hLe fun _ => by
        simp only [natEq, eqB, sbPqspkPk, buPqspkB, Expr.eval, v_eval_cons, v_zero_eval, hbu]; rfl) fun _ => ?_
    refine bind_congr' ?_ fun _ => by simp only [Comp.eval, Expr.eval, v_eval_cons, v_zero_eval]
    simp only [Comp.eval, Expr.eval, v_eval_cons, hbu]
    cases ((v bu₂).eval env₂).2.2.2.2.1 with
    | none => rfl
    | some _ =>
      exact anyMV_min_congr (by simp [Expr.eval, hst])
        (by simpa [stOpks, stOpksList, Expr.eval] using hOpks) hLe fun _ =>
          bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ =>
          bind_congr' (qPow8_congr (by simp [Expr.eval])) fun _ => by
            simp only [Comp.eval, natEq, eqB, Expr.eval, v_eval_cons, v_zero_eval]; rfl

private theorem partnerC_congr {Γs₁ Γr₁ Δ₁ Γs₂ Γr₂ Δ₂ : List PT}
    [Ext Γs₁ Δ₁] [Ext Γr₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γr₂ Δ₂]
    {s₁ : Var Γs₁ keyIndSessionEntryTy} {r₁ : Var Γr₁ keyIndRespEntryTy}
    {s₂ : Var Γs₂ keyIndSessionEntryTy} {r₂ : Var Γr₂ keyIndRespEntryTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hs : (v s₁).eval env₁ = (v s₂).eval env₂) (hr : (v r₁).eval env₁ = (v r₂).eval env₂) :
    (partnerC s₁ r₁).eval env₁ = (partnerC s₂ r₂).eval env₂ := by
  simp only [partnerC]
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hs])) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hr])) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hs])) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hr])) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hs])) fun _ => ?_
  refine bind_congr' (qPow8_congr (by simp [Expr.eval, hr])) fun _ => ?_
  refine bind_congr' (qPow8_congr
      (by simp only [getDBytes, eCaseOpt, sePeerOpk, litB, Expr.eval, v_eval_cons, v_zero_eval, hs])) fun _ => ?_
  refine bind_congr' (qPow8_congr
      (by simp only [getDBytes, eCaseOpt, reOpk, litB, Expr.eval, v_eval_cons, v_zero_eval, hr])) fun _ => ?_
  simp only [Comp.eval, optBytesEq, eLet2, eLet, eCaseOpt, eqB, sePeerOpk, reOpk, hdEkAPk, seHdr, reHdr,
    sePeerPqspk, rePqspk, hdKemCt, Expr.eval, v_eval_cons, v_zero_eval, hs, hr]

private theorem chooseInitRandC_sim (S : Setup) {K₁ K₂ : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {s₁ : Var Δ₁ keyIndSessionEntryTy}
    {st₂ : Var Γ₂ keyIndStateTy} {s₂ : Var Δ₂ keyIndSessionEntryTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hs : (v s₁).eval env₁ = (v s₂).eval env₂)
    (hLen : (stRespsList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (chooseInitRandC S K₁ st₁ s₁).eval env₁ = (chooseInitRandC S K₂ st₂ s₂).eval env₂ := by
  simp only [chooseInitRandC]
  refine bind_congr' (liftBase_eval_congr (findMV_min_congr (by simp [Expr.eval, hst])
    (by simpa [stResps, stRespsList, Expr.eval] using hLen) hLe fun _ => partnerC_congr (by simp [hs]) rfl)) fun f => ?_
  simp only [caseOptV, Comp.eval, v_zero_eval]
  cases f with
  | none => exact liftBase_eval_congr rfl
  | some _ => simp [Expr.eval]

private theorem chooseRespRandC_sim (S : Setup) {K₁ K₂ : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] {st₁ : Var Γ₁ keyIndStateTy} {r₁ : Var Δ₁ keyIndRespEntryTy}
    {st₂ : Var Γ₂ keyIndStateTy} {r₂ : Var Δ₂ keyIndRespEntryTy}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hst : (v st₁).eval env₁ = (v st₂).eval env₂) (hr : (v r₁).eval env₁ = (v r₂).eval env₂)
    (hLen : (stSessList ((v st₁).eval env₁)).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (chooseRespRandC S K₁ st₁ r₁).eval env₁ = (chooseRespRandC S K₂ st₂ r₂).eval env₂ := by
  simp only [chooseRespRandC]
  refine bind_congr' (liftBase_eval_congr (findMV_min_congr (by simp [Expr.eval, hst])
    (by simpa [stSess, stSessList, Expr.eval] using hLen) hLe fun _ => partnerC_congr rfl (by simp [hr]))) fun f => ?_
  simp only [caseOptV, Comp.eval, v_zero_eval]
  cases f with
  | none => exact liftBase_eval_congr rfl
  | some _ => simp [Expr.eval]

private theorem kyberCheckE_sim {K₁ K₂ : Nat} {Δ₁ Δ₂ : List PT}
    {used₁ : E Δ₁ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {entry₁ : E Δ₁ (.prod .nat (.prod U32 (.prod U32 (B 32))))}
    {used₂ : E Δ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {entry₂ : E Δ₂ (.prod .nat (.prod U32 (.prod U32 (B 32))))}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂}
    (hu : used₁.eval env₁ = used₂.eval env₂) (he : entry₁.eval env₁ = entry₂.eval env₂)
    (hLen : (used₁.eval env₁).length ≤ K₁) (hLe : K₁ ≤ K₂) :
    (kyberCheckE K₁ used₁ entry₁).eval env₁ = (kyberCheckE K₂ used₂ entry₂).eval env₂ := by
  simp only [kyberCheckE, eLet2, eLet, Expr.eval, v_eval_cons, v_zero_eval]
  exact if_congr
    (Eq.to_iff (congrArg (· = true) (eAny_congr_le (by simp [hu]) (by simpa using hLen) hLe fun _ => by
      simp only [kyberEq, natEq, eqU32, eqB, Expr.eval, v_eval_cons, v_zero_eval, he]; rfl)))
    (by simp [hu]) (by simp [hu, he])

private theorem finishAcceptGdhC_sim (S : Setup) {K₁ K₂ : Nat}
    {Γ₂a Γ₃a Γ₄a Γ₅a Γ₆a Γ₇a Δ₁ Γ₂b Γ₃b Γ₄b Γ₅b Γ₆b Γ₇b Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₆a Δ₁] [Ext Γ₇a Δ₁]
    [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂] [Ext Γ₅b Δ₂] [Ext Γ₆b Δ₂] [Ext Γ₇b Δ₂]
    {sm₁ : Var Γ₂a simTy} {bSt₁ : Var Γ₃a keyIndStateTy} (hasOpk : Bool) {x₁ : Var Γ₄a accQTy}
    {ke₁ : Var Γ₅a (.prod .nat principalEntryTy)} {be₁ : Var Γ₆a (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {opkPkOpt₁ : E Δ₁ (.opt (B 32))} {opks₁ : E Δ₁ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₁ usedN₁ : E Δ₁ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₁ : E Δ₁ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {patchR₁ : Var Γ₇a (.prod drKeyTy (.list fgPatchEntryTy))}
    {sm₂ : Var Γ₂b simTy} {bSt₂ : Var Γ₃b keyIndStateTy} {x₂ : Var Γ₄b accQTy}
    {ke₂ : Var Γ₅b (.prod .nat principalEntryTy)} {be₂ : Var Γ₆b (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {opkPkOpt₂ : E Δ₂ (.opt (B 32))} {opks₂ : E Δ₂ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₂ usedN₂ : E Δ₂ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₂ : E Δ₂ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {patchR₂ : Var Γ₇b (.prod drKeyTy (.list fgPatchEntryTy))}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ}
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂) (hbSt : (v bSt₁).eval env₁ = (v bSt₂).eval env₂)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂) (hke : (v ke₁).eval env₁ = (v ke₂).eval env₂)
    (hbe : (v be₁).eval env₁ = (v be₂).eval env₂) (hopkPk : opkPkOpt₁.eval env₁ = opkPkOpt₂.eval env₂)
    (hopks : opks₁.eval env₁ = opks₂.eval env₂) (husedO : usedO₁.eval env₁ = usedO₂.eval env₂)
    (husedN : usedN₁.eval env₁ = usedN₂.eval env₂) (hkyb : kyb₁.eval env₁ = kyb₂.eval env₂)
    (hpatch : (v patchR₁).eval env₁ = (v patchR₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v bSt₁).eval env₁)) (hc : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (finishAcceptGdhC S K₁ sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁ opks₁ usedO₁ usedN₁ kyb₁ patchR₁).eval env₁ =
      (finishAcceptGdhC S K₂ sm₂ bSt₂ hasOpk x₂ ke₂ be₂ opkPkOpt₂ opks₂ usedO₂ usedN₂ kyb₂ patchR₂).eval env₂ := by
  simp only [finishAcceptGdhC, letV_eval]
  refine bind_congr' (liftBase_eval_congr (findHonestC_sim S (by simp [hbSt])
    (by simp [qHdr, Expr.eval, hx]) (by simpa using Nat.le_trans hInv.prin_le hc) hLe)) fun shOpt => ?_
  simp only [letV_eval]
  refine bind_congr' (chooseRespRandC_sim S (by simp [hbSt])
    (by cases hasOpk <;> simp [qKJO, qK, qJ, qO, qHdr, isSomeE, Expr.eval, hx, hke, hbe, hopkPk, hpatch])
    (by simpa using Nat.le_trans hInv.sess_le hc) hLe) fun _ => ?_
  simp only [letV_eval, Comp.eval, eCaseOpt, Expr.eval, v_zero_eval]
  cases hasOpk <;> cases shOpt <;>
    simp [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stSess, stResps, stRo, stAdv,
      smRaw, smLog, smPows, reUpd, reMk, qKJO, qK, qJ, qO, qHdr, isSomeE, rDrKey, rAccFresh,
      Expr.eval, hsm, hbSt, hx, hke, hbe, hopkPk, hopks, husedO, husedN, hkyb, hpatch]

/-- Congruence for `extract1KeyActiveC` under fuel clamping `K₁ ≤ K₂` when `BaseOnlineLenInv` holds. -/
theorem extract1KeyActiveC_sim (S : Setup) {K₁ K₂ : Nat}
    {Γs₁ Γb₁ Δ₁ Γs₂ Γb₂ Δ₂ : List PT} [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂]
    (st₁ : Var Γs₁ Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy)
    (bu₁ : Var Γb₁ preKeyBundleTy)
    (st₂ : Var Γs₂ Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy)
    (bu₂ : Var Γb₂ preKeyBundleTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂) {c : Fin 3 → ℕ}
    (htp : ((v st₁).eval env₁).1 = ((v st₂).eval env₂).1)
    (hsm : ((v st₁).eval env₁).2.1 = ((v st₂).eval env₂).2.1)
    (hpk : ((v st₁).eval env₁).2.2.2.1 = ((v st₂).eval env₂).2.2.2.1)
    (hfg : ((v st₁).eval env₁).2.2.2.2.2 = ((v st₂).eval env₂).2.2.2.2.2)
    (hbu : (v bu₁).eval env₁ = (v bu₂).eval env₂)
    (hInv : BaseOnlineLenInv c ((v st₁).eval env₁).2.1.1) (hc : c 0 ≤ K₁) (hLe : K₁ ≤ K₂) :
    (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.extract1KeyActiveC
      S K₁ st₁ bu₁).eval env₁ =
    (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.extract1KeyActiveC
      S K₂ st₂ bu₂).eval env₂ := by
  have hPrin := Nat.le_trans hInv.prin_le hc
  have hSpks := Nat.le_trans hInv.spks_le hc
  simp only [extract1KeyActiveC, letV_eval, Comp.eval]
  refine if_congr (Eq.to_iff (congrArg (· = true) ?_)) ?_ ?_
  · have hLen : ∀ {w : ℕ+} {Γ₀ : List PT} (e : E Γ₀
        (B w)) (ρ₀ : Env Γ₀), (lenB e).eval ρ₀ = (e.eval ρ₀).length := fun _ _ => rfl
    simp [hLen, Expr.eval, hbu]
  · refine bind_congr' (liftBase_eval_congr (by
      simp only [letV_eval]
      exact honestPeerC_sim S (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm]) (by simp [Expr.eval, hbu])
        (by simpa [s1Base, s1Fg, smBase, Expr.eval] using hPrin) hLe)) fun peer => ?_
    refine bind_congr' (liftBase_eval_congr (qSigVerify_congr (by
      simp only [encEC_eval, buSpkB, Expr.eval, v_eval_cons, v_zero_eval, hpk, hbu]))) fun _ => ?_
    refine bind_congr' (liftBase_eval_congr (qSigVerify_congr (by
      simp only [encKEM_eval, buPqspkB, Expr.eval, v_eval_cons, v_zero_eval, hpk, hbu]))) fun _ => ?_
    simp only [Comp.eval, eCaseOpt, s1Forgery, Expr.eval, v_eval_cons, v_zero_eval, hfg]
    cases ((v st₂).eval env₂).2.2.2.2.2 with
    | some _ => rfl
    | none =>
      cases peer with
      | none => rfl
      | some _ =>
        congr 1
        refine if_congr (Eq.to_iff (congrArg (· = true) (by
            simp only [optNatMatchesE, saTP, eLet2, eLet, eCaseOpt, natEq, Expr.eval, v_eval_cons, v_zero_eval, htp]
            rfl)))
          (if_congr (Eq.to_iff (congrArg (· = true) (congrArg₂ Bool.and rfl (congrArg Bool.not
              (eAny_congr_le (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm])
                (by simpa [s1Base, s1Fg, stSpks, stSpksList, smBase, Expr.eval] using hSpks) hLe fun _ => by
                  simp only [natEq, eqB, sbSpkPk, buSpkB, Expr.eval, v_eval_cons, v_zero_eval, hbu]; rfl)))))
            (congrArg some (Prod.ext
              (op_eval_congr _ (op_eval_congr _ (congrArg (·.2.2.1) hbu)))
              (congrArg (·.2.2.2.1) hbu)))
            (if_congr (Eq.to_iff (congrArg (· = true) (congrArg₂ Bool.and rfl (congrArg Bool.not
                (eAny_congr_le (by simp [s1Base, s1Fg, smBase, Expr.eval, hsm])
                  (by simpa [s1Base, s1Fg, stSpks, stSpksList, smBase, Expr.eval] using hSpks) hLe fun _ => by
                    simp only [natEq, eqB, sbPqspkPk, buPqspkB, Expr.eval, v_eval_cons, v_zero_eval, hbu]; rfl)))))
              (by simp only [encKEM_eval, buPqspkB, Expr.eval, v_eval_cons, hbu]) rfl)) rfl
  · simp only [eCaseOpt, s1Forgery, Expr.eval, v_zero_eval, hfg]

private theorem BaseOnlineLenInv_bump_online {S : Setup} {c : Fin 3 → ℕ} {t : KeyIndQuery S}
    {bSt : keyIndStateTy.denote} (ht0 : keyIndSimPred S 0 t) (hInv : BaseOnlineLenInv c bSt) :
    BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt := by
  have hc0 : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]
  exact ⟨by rw [hc0]; exact Nat.le_succ_of_le hInv.prin_le, by rw [hc0]; exact Nat.le_succ_of_le hInv.spks_le,
    by rw [hc0]; exact Nat.le_succ_of_le hInv.opks_le, by rw [hc0]; exact Nat.le_succ_of_le hInv.sess_le,
    by rw [hc0]; exact Nat.le_succ_of_le hInv.resps_le, by rw [hc0]; exact Nat.le_succ_of_le hInv.usedO_le,
    by rw [hc0]; exact Nat.le_succ_of_le hInv.usedN_le, by rw [hc0]; exact Nat.le_succ_of_le hInv.kyb_le,
    by rw [hc0]; exact Nat.le_succ_of_le hInv.adv_le, bumpPred_keyIndSimPred_sum t hInv.counts_eq⟩

private theorem GdhSimInv_bump_online {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {t : KeyIndQuery S} {sK : simShadowAtomicTy.denote}
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false) (hInv : GdhSimInv S b c sK) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t) sK := by
  have hc0 : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]
  have hc1 : bumpPred (keyIndSimPred S) c t 1 = c 1 := by simp [bumpPred, ht1]
  obtain ⟨tagged, hRel, hWf, hRoLe⟩ := hInv.fg_shadow
  exact ⟨BaseOnlineLenInv_bump_online (ht0.symm ▸ rfl) hInv.online_len,
    by rw [hc0]; exact Nat.le_succ_of_le hInv.fg_sess_le, ⟨tagged, hRel, hWf, hc1 ▸ hRoLe⟩,
    hc1 ▸ hInv.raw_len, hInv.raw_shadow, hc1 ▸ hInv.log_len, by rw [hc0]; exact Nat.le_succ_of_le hInv.pows_len⟩

private def fgPatchPost (S : Setup) (b : QueryBudget) (c1 : ℕ)
    (fgShVal : fgSessCtrTy.denote) (fgShFull : fgShadowAtomicTy.denote)
    (r : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote) : Prop :=
  (embedVal (.list seqFgEntryTy) r.2.2.1).length ≤ (embedVal (.list seqFgEntryTy) fgShVal.1).length + 1 ∧
  ∃ tagged' : List (TaggedEntry Bytes FgEntryA),
    ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
      fgEntryDk (embedVal (.list fgPatchEntryTy) r.2.1)
      tagged' fgShFull.2.2.1 (embedVal (.list seqFgEntryTy) r.2.2.1) r.2.2.2 ∧
    (∀ te ∈ tagged', ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
    (roEntriesOf fgEntryDk tagged').length ≤ c1

private theorem GdhSimInv_after_fgPatch {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {t : KeyIndQuery S} (sm : simTy.denote) (fgSh : fgSessCtrTy.denote) (fgShFull : fgShadowAtomicTy.denote)
    (bSt' : keyIndStateTy.denote) (fgL' : (Ty.list fgPatchEntryTy).denote) (fgSh' : fgSessCtrTy.denote)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c
      (embedVal simTy sm, ((embedVal fgSessCtrTy fgSh).1, ((embedVal fgSessCtrTy fgSh).2, fgShFull.2.2))))
    (hbSt' : BaseOnlineLenInv (bumpPred (keyIndSimPred S) c t) bSt')
    (hSessLen : (embedVal (.list seqFgEntryTy) fgSh'.1).length ≤ (embedVal (.list seqFgEntryTy) fgSh.1).length + 1)
    (hShadow' : ∃ tagged' : List (TaggedEntry Bytes FgEntryA),
      ShadowRelB192 (drKeyT (ℓ := 0) (Pt := Empty)) b.q_total (keyIndKFuelsOfBudget S b).kAvl
        fgEntryDk (embedVal (.list fgPatchEntryTy) fgL')
        tagged' fgShFull.2.2.1 (embedVal (.list seqFgEntryTy) fgSh'.1) fgSh'.2 ∧
      (∀ te ∈ tagged', ∀ sec, te.tag = .ro sec → RoFgEntryWf sec te.entry) ∧
      (roEntriesOf fgEntryDk tagged').length ≤ c 1) :
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
      (embedVal simTy (bSt', (fgL', sm.2.2)),
        ((embedVal fgSessCtrTy fgSh').1, ((embedVal fgSessCtrTy fgSh').2, fgShFull.2.2))) := by
  have hc0 : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]
  have hc1 : bumpPred (keyIndSimPred S) c t 1 = c 1 := by simp [bumpPred, ht1]
  obtain ⟨tagged', hRel', hWf', hRoLe'⟩ := hShadow'
  exact
    ⟨by have hP : projVal keyIndStateTy (embedVal simTy (bSt', (fgL', sm.2.2))).1 = bSt' :=
          projVal_embedVal keyIndStateTy bSt'
        rwa [hP],
     by rw [hc0]; exact Nat.le_trans hSessLen (Nat.succ_le_succ hInv.fg_sess_le),
     ⟨tagged', hRel', hWf', hc1 ▸ hRoLe'⟩,
     hc1 ▸ hInv.raw_len, hInv.raw_shadow, hc1 ▸ hInv.log_len,
     by rw [hc0]; exact Nat.le_succ_of_le hInv.pows_len⟩

private theorem sim_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ a, f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons a env₂) ∧
      ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r) :
    f <$> (letV e₁ k₁).eval env₁ = (letV e₂ k₂).eval env₂ ∧ ∀ r ∈ support ((letV e₁ k₁).eval env₁), P r := by
  simp only [letV_eval, he]; exact hk _

private theorem sim_letV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ a, a = e₁.eval env₁ →
      f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons a env₂) ∧
      ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r) :
    f <$> (letV e₁ k₁).eval env₁ = (letV e₂ k₂).eval env₂ ∧ ∀ r ∈ support ((letV e₁ k₁).eval env₁), P r := by
  simp only [letV_eval, he]; exact hk _ he.symm

private theorem sim_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {τ₁ τ₂ : PT} {b₁ : E Γ₁ .bool} {b₂ : E Γ₂ .bool}
    {t₁ e₁ : C I Γ₁ τ₁} {t₂ e₂ : C I Γ₂ τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (hb : b₁.eval env₁ = b₂.eval env₂)
    (ht : f <$> t₁.eval env₁ = t₂.eval env₂ ∧ ∀ r ∈ support (t₁.eval env₁), P r)
    (he : f <$> e₁.eval env₁ = e₂.eval env₂ ∧ ∀ r ∈ support (e₁.eval env₁), P r) :
    f <$> (Comp.ite b₁ t₁ e₁).eval env₁ = (Comp.ite b₂ t₂ e₂).eval env₂ ∧
    ∀ r ∈ support ((Comp.ite b₁ t₁ e₁).eval env₁), P r := by
  simp only [Comp.eval, hb]; cases b₂.eval env₂ <;> assumption

private theorem sim_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {o₁ : E Γ₁ (.opt σ)} {o₂ : E Γ₂ (.opt σ)}
    {n₁ : C I Γ₁ τ₁} {n₂ : C I Γ₂ τ₂}
    {s₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {s₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (ho : o₁.eval env₁ = o₂.eval env₂)
    (hn : f <$> n₁.eval env₁ = n₂.eval env₂ ∧ ∀ r ∈ support (n₁.eval env₁), P r)
    (hs : ∀ a, f <$> (s₁ .zero).eval (.cons a env₁) = (s₂ .zero).eval (.cons a env₂) ∧
      ∀ r ∈ support ((s₁ .zero).eval (.cons a env₁)), P r) :
    f <$> (caseOptV o₁ n₁ s₁).eval env₁ = (caseOptV o₂ n₂ s₂).eval env₂ ∧
    ∀ r ∈ support ((caseOptV o₁ n₁ s₁).eval env₁), P r := by
  simp only [caseOptV, Comp.eval, ho]; cases o₂.eval env₂ with | none => exact hn | some a => exact hs a

private theorem sim_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {c₁ : C I Γ₁ σ} {c₂ : C I Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (hc : c₁.eval env₁ = c₂.eval env₂)
    (hk : ∀ a, f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons a env₂) ∧
      ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r) :
    f <$> (bindV c₁ k₁).eval env₁ = (bindV c₂ k₂).eval env₂ ∧ ∀ r ∈ support ((bindV c₁ k₁).eval env₁), P r := by
  simp only [bindV, Comp.eval]
  refine ⟨by rw [hc, map_bind]; exact bind_congr' rfl fun a => (hk a).1, fun r hr => ?_⟩
  rw [mem_support_bind_iff] at hr; rcases hr with ⟨a, _, hr'⟩; exact (hk a).2 r hr'

private theorem sim_bindV_proj {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ₁ σ₂ τ₁ τ₂ : PT} {c₁ : C I Γ₁ σ₁} {c₂ : C I Γ₂ σ₂}
    {k₁ : Var (σ₁ :: Γ₁) σ₁ → C I (σ₁ :: Γ₁) τ₁} {k₂ : Var (σ₂ :: Γ₂) σ₂ → C I (σ₂ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {g : σ₁.denote → σ₂.denote} {Q : σ₁.denote → Prop}
    {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (hc : g <$> c₁.eval env₁ = c₂.eval env₂ ∧ ∀ a ∈ support (c₁.eval env₁), Q a)
    (hk : ∀ a, f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons (g a) env₂) ∧
      (Q a → ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r)) :
    f <$> (bindV c₁ k₁).eval env₁ = (bindV c₂ k₂).eval env₂ ∧ ∀ r ∈ support ((bindV c₁ k₁).eval env₁), P r := by
  simp only [bindV, Comp.eval]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [map_bind, ← hc.1, map_eq_bind_pure_comp, bind_assoc]
    exact bind_congr' rfl fun a => by rw [Function.comp_apply, pure_bind]; exact (hk a).1
  · rw [mem_support_bind_iff] at hr; rcases hr with ⟨a, ha, hr'⟩; exact (hk a).2 (hc.2 a ha) r hr'

private theorem sim_bindV_cond {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {Q : Prop} {c₁ : C I Γ₁ σ} {c₂ : C I Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (hc : c₁.eval env₁ = c₂.eval env₂)
    (hk : ∀ a, f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons a env₂) ∧
      (Q → ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r)) :
    f <$> (bindV c₁ k₁).eval env₁ = (bindV c₂ k₂).eval env₂ ∧
    (Q → ∀ r ∈ support ((bindV c₁ k₁).eval env₁), P r) := by
  simp only [bindV, Comp.eval]
  refine ⟨by rw [hc, map_bind]; exact bind_congr' rfl fun a => (hk a).1, fun hQ r hr => ?_⟩
  rw [mem_support_bind_iff] at hr; rcases hr with ⟨a, _, hr'⟩; exact (hk a).2 hQ r hr'

private theorem sim_letV_cond {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {Q : Prop} {e₁ : E Γ₁ σ} {e₂ : E Γ₂ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {k₂ : Var (σ :: Γ₂) σ → C I (σ :: Γ₂) τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (he : e₁.eval env₁ = e₂.eval env₂)
    (hk : ∀ a, a = e₁.eval env₁ →
      f <$> (k₁ .zero).eval (.cons a env₁) = (k₂ .zero).eval (.cons a env₂) ∧
      (Q → ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r)) :
    f <$> (letV e₁ k₁).eval env₁ = (letV e₂ k₂).eval env₂ ∧
    (Q → ∀ r ∈ support ((letV e₁ k₁).eval env₁), P r) := by
  simp only [letV_eval, ← he]; exact hk _ rfl

private theorem sim_letV_lhs_cond {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List PT} {σ τ₁ τ₂ : PT} {Q : Prop} {e₁ : E Γ₁ σ}
    {k₁ : Var (σ :: Γ₁) σ → C I (σ :: Γ₁) τ₁} {c₂ : C I Γ₂ τ₂}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (hk : ∀ a, a = e₁.eval env₁ →
      f <$> (k₁ .zero).eval (.cons a env₁) = c₂.eval env₂ ∧
      (Q → ∀ r ∈ support ((k₁ .zero).eval (.cons a env₁)), P r)) :
    f <$> (letV e₁ k₁).eval env₁ = c₂.eval env₂ ∧ (Q → ∀ r ∈ support ((letV e₁ k₁).eval env₁), P r) := by
  simp only [letV_eval]; exact hk _ rfl

private theorem sim_fgPatch {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ₁ Γ₁' Γ₂' Γ₃' Γ₄' Γ₅' Δ₂ : List PT}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₄ Δ₁] [Ext Γ₅ Δ₁]
    [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂] [Ext Γ₄' Δ₂] [Ext Γ₅' Δ₂] {τ₁ τ₂ : PT}
    {pos1₁ : Var Γ₁ fgPosTy} {pos2₁ : Var Γ₂ fgPosTy} {pos3₁ : Var Γ₃ fgPosTy}
    {pos4₁ : Var Γ₄ (.opt fgPosTy)} {ss₁ : Var Γ₅ (B 32)}
    {fgL₁ : E Δ₁ (.list fgPatchEntryTy)} {fgSess₁ : E Δ₁ (.list seqFgEntryTy)} {ctr₁ : E Δ₁ .nat}
    {pos1₂ : Var Γ₁' fgPosTy} {pos2₂ : Var Γ₂' fgPosTy} {pos3₂ : Var Γ₃' fgPosTy}
    {pos4₂ : Var Γ₄' (.opt fgPosTy)} {ss₂ : Var Γ₅' (B 32)} {fgL₂ : E Δ₂ (.list fgPatchEntryTy)}
    {k₁ : Var (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: Δ₁) _ → C pqGapDhIface _ τ₁}
    {k₂ : Var (Ty.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) _ → C pqGapDhIface _ τ₂}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {f : τ₁.denote → τ₂.denote} {P : τ₁.denote → Prop}
    (smVal : simTy.denote) (fgShVal : fgSessCtrTy.denote) (fgShFull : fgShadowAtomicTy.denote)
    (hp1 : env₁.get (Ext.wk pos1₁) = env₂.get (Ext.wk pos1₂))
    (hp2 : env₁.get (Ext.wk pos2₁) = env₂.get (Ext.wk pos2₂))
    (hp3 : env₁.get (Ext.wk pos3₁) = env₂.get (Ext.wk pos3₂))
    (hp4 : env₁.get (Ext.wk pos4₁) = env₂.get (Ext.wk pos4₂))
    (hss : env₁.get (Ext.wk ss₁) = env₂.get (Ext.wk ss₂))
    (hL1 : fgL₁.eval env₁ = smVal.2.1) (hL2 : fgL₂.eval env₂ = smVal.2.1)
    (hSess : fgSess₁.eval env₁ = fgShVal.1) (hCtr : ctr₁.eval env₁ = fgShVal.2)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j) (hCtrRoom : fgShVal.2 + 1 ≤ b.q_total)
    (hInv : GdhSimInv S b c
      (embedVal simTy smVal, ((embedVal fgSessCtrTy fgShVal).1, ((embedVal fgSessCtrTy fgShVal).2, fgShFull.2.2))))
    (hk : ∀ (patchR : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote),
      f <$> (k₁ .zero).eval (.cons patchR env₁) =
        (k₂ .zero).eval (.cons ((patchR.1, patchR.2.1) : (Ty.prod drKeyTy (.list fgPatchEntryTy)).denote) env₂) ∧
      (fgPatchPost S b (c 1) fgShVal fgShFull patchR → ∀ r ∈ support ((k₁ .zero).eval (.cons patchR env₁)), P r)) :
    f <$> (bindV (fgPatchShadowC
        (keyIndKFuelsOfBudget S b).kFg pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁) k₁).eval env₁ =
      (bindV (fgPatchC b.q_total pos1₂ pos2₂ pos3₂ pos4₂ ss₂ fgL₂) k₂).eval env₂ ∧
    ∀ r ∈ support ((bindV (fgPatchShadowC
        (keyIndKFuelsOfBudget S b).kFg pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁) k₁).eval env₁), P r := by
  have hfg := fgPatchShadowC_sim (S := S) (b := b)
    pos1₁ pos2₁ pos3₁ pos4₁ ss₁ fgL₁ fgSess₁ ctr₁ pos1₂ pos2₂ pos3₂ pos4₂ ss₂ fgL₂ env₁ env₂ fgShFull.2.2.1
    hp1 hp2 hp3 hp4 hss (by rw [hL1, hL2])
    (by rw [hL1]; simpa [embedVal] using hInv.fgL_length_le_kFg hB)
    (by rw [hL1]; simpa [embedVal] using hInv.fgL_length_le_q_total hB)
    (by rw [hCtr]; exact hCtrRoom) (by rw [hL1, hSess, hCtr]; exact hInv.fg_shadow)
  exact sim_bindV_proj ⟨hfg.1, fun r hr => by simpa [fgPatchPost, hSess] using hfg.2 r hr⟩ hk

private theorem gdhSimInv_online_cons_sess {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ}
    {t : KeyIndQuery S} (smVal : simTy.denote) (fgShVal : fgSessCtrTy.denote)
    (patchR : (Ty.prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)).denote)
    (fgShFull : fgShadowAtomicTy.denote) (sVal : keyIndSessionEntryTy.denote)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c
      (embedVal simTy smVal, ((embedVal fgSessCtrTy fgShVal).1, ((embedVal fgSessCtrTy fgShVal).2, fgShFull.2.2))))
    (hPatch : fgPatchPost S b (c 1) fgShVal fgShFull patchR) :
    let bSt := smVal.1
    let bSt' : keyIndStateTy.denote := (bSt.1, (bSt.2.1, (bSt.2.2.1, (bSt.2.2.2.1, (sVal :: bSt.2.2.2.2.1,
        bSt.2.2.2.2.2)))))
    GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
      (embedVal simTy (bSt', (patchR.2.1, (smVal.2.2.1, (smVal.2.2.2.1, smVal.2.2.2.2)))),
        ((embedVal fgSessCtrTy patchR.2.2).1, ((embedVal fgSessCtrTy patchR.2.2).2, fgShFull.2.2))) := by
  intro bSt bSt'
  have hOn : BaseOnlineLenInv c bSt := by
    have h := hInv.online_len; change BaseOnlineLenInv c (projVal keyIndStateTy (embedVal keyIndStateTy bSt)) at h
    rwa [projVal_embedVal] at h
  have hc0 : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]
  exact GdhSimInv_after_fgPatch smVal fgShVal fgShFull bSt' patchR.2.1 patchR.2.2 ht0 ht1 hInv
    ⟨by rw [hc0]; exact Nat.le_succ_of_le hOn.prin_le, by rw [hc0]; exact Nat.le_succ_of_le hOn.spks_le,
     by rw [hc0]; exact Nat.le_succ_of_le hOn.opks_le, by rw [hc0]; simpa [bSt', stSessList] using Nat.succ_le_succ hOn.sess_le,
     by rw [hc0]; exact Nat.le_succ_of_le hOn.resps_le, by rw [hc0]; exact Nat.le_succ_of_le hOn.usedO_le,
     by rw [hc0]; exact Nat.le_succ_of_le hOn.usedN_le, by rw [hc0]; exact Nat.le_succ_of_le hOn.kyb_le,
     by rw [hc0]; exact Nat.le_succ_of_le hOn.adv_le, bumpPred_keyIndSimPred_sum t hOn.counts_eq⟩
    hPatch.1 hPatch.2

local macro "init_prefix_steps" S:ident hasOpk:ident "(" hA:term ")" hX:ident hBSt:ident hOn:ident hC0:ident hLe:ident hSm:ident hPows:ident : tactic => `(tactic| (
  refine sim_letV (congrArg (fun p => p.2.2) $hX) fun _ => ?_
  refine sim_ite (by by_cases hOpk : ($hasOpk) = true <;> simp [hOpk, isSomeE, buOpkB, Expr.eval]) ($hA) ?_
  refine sim_letV (by by_cases hOpk : ($hasOpk) = true <;> simp [hOpk, initSidE, Expr.eval, ($hX)]) fun _ => ?_
  refine sim_ite (eAny_congr_le (by simp [Expr.eval, ($hBSt)])
      (by simpa [stSess, stSessList, Expr.eval] using Nat.le_trans ($hOn).sess_le $hC0) $hLe
      fun _ => by simp [sidEq_eval, seSid, Expr.eval]) ($hA) ?_
  refine sim_caseOptV (eFind_congr_le (by simp [Expr.eval, ($hBSt)])
      (by simpa [stPrin, stPrinList, Expr.eval] using Nat.le_trans ($hOn).prin_le $hC0) $hLe
      fun _ => by simp [natEq, Expr.eval, ($hX)]; try rfl) ($hA) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (koskBundleOkPowsC_sim $S (by simp [($hBSt)])
      (by simp [smPows, Expr.eval, ($hSm)]) rfl (by simpa using $hOn) $hC0 (by simpa [smPows, Expr.eval] using $hPows) $hLe)) fun _ => ?_
  refine sim_ite (by simp [Expr.eval]) ($hA) ?_))

local macro "init_mid_steps" S:ident "(" hA:term ")" hBSt:ident hOn:ident hC0:ident hLe:ident : tactic => `(tactic| (
  refine sim_bindV (liftBase_eval_congr rfl) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr rfl) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (resolveSigPkC_sim $S (by simp [($hBSt)]) (by simp [Expr.eval])
      (by simpa using Nat.le_trans ($hOn).prin_le $hC0) $hLe)) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (qSigVerify_congr (by simp [encEC_eval, buSpkB, Expr.eval]))) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (qSigVerify_congr (by simp [encKEM_eval, buPqspkB, Expr.eval]))) fun _ => ?_
  refine sim_ite (by simp [Expr.eval]) ($hA) ?_
  refine sim_bindV (liftBase_eval_congr (qKemEncaps_congr (by simp [Expr.eval]))) fun _ => ?_
  refine sim_caseOptV (by simp) ($hA) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (qX25519Base_congr (by simp))) fun _ => ?_
  refine sim_letV (by simp [litB_eval, Expr.eval]; rfl) fun _ => ?_))

local macro "init_patch_steps" S:ident env1:ident hBSt:ident hBSt1:ident hBSt2:ident hOn:ident hC0:ident hLe:ident hSm:ident hPows:ident hB:ident hCtr:ident hInv:ident sm1:ident fgSh1:ident fgFull:ident
    patchR:ident hfgL':ident hfgSh':ident hsmV:ident : tactic => `(tactic| (
  refine sim_bindV (liftBase_eval_congr (lookupSpkSkC_sim $S (by simp [($hBSt)]) (by simp [smPows, Expr.eval, ($hSm)])
      (by simp [Expr.eval]) (by simpa using Nat.le_trans ($hOn).spks_le $hC0) (by simpa [smPows, Expr.eval] using $hPows) $hLe)) fun _ => ?_
  refine sim_bindV (computePosC_congr (by simp [Expr.eval]) (by simp) (by simp [Expr.eval])
      (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computePosC_congr (by simp) (by simp [litB_eval]) (by simp) (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computePosC_congr (by simp) (by simp [litB_eval]) (by simp) (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computeOptPosInitC_congr (by simp) (by simp) (by simp [Expr.eval])) fun _ => ?_
  refine sim_letV (by simp [Expr.eval]) fun _ => ?_
  refine sim_fgPatch ((v $sm1).eval $env1) ((v $fgSh1).eval $env1) $fgFull rfl rfl rfl rfl rfl
    (by simp [smFgL, Expr.eval]) (by simp [smFgL, Expr.eval, ← $hSm]) (by simp [Expr.eval]) (by simp [Expr.eval])
    $hB $hCtr $hInv fun $patchR => ?_
  refine sim_letV_cond (by simp [Expr.eval]) fun _ _ => ?_
  refine sim_letV_cond (by simp [Expr.eval]) fun _ $hfgL' => ?_
  refine sim_letV_lhs_cond fun _ $hfgSh' => ?_
  refine sim_letV_cond (by simp [optFst, eCaseOpt, buOpkB, Expr.eval]; try rfl) fun _ _ => ?_
  refine sim_bindV_cond (liftBase_eval_congr (honestPeerC_sim $S (by simp [($hBSt)]) (by simp [Expr.eval]; try rfl)
      (by simpa using Nat.le_trans ($hOn).prin_le $hC0) $hLe)) fun _ => ?_
  refine sim_bindV_cond (liftBase_eval_congr (checkProvC_sim $S (by simp [($hBSt)]) (by simp)
      (by simpa using $hOn) $hC0 $hLe)) fun _ => ?_
  refine sim_letV_cond (by simp [optSnd, eCaseOpt, isSomeE, buOpkB, Expr.eval]; try rfl) fun _ _ => ?_
  refine sim_bindV_cond (chooseInitRandC_sim $S (by simp [($hBSt)]) (by simp)
      (by simpa using Nat.le_trans ($hOn).resps_le $hC0) $hLe) fun _ => ?_
  refine sim_letV_cond (by simp only [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
      stUsedO, stUsedN, stKyb, stRo, stAdv, smRaw, smLog, smPows, seUpd, Expr.eval,
      v_eval_cons, v_zero_eval, ($hBSt1), ($hBSt2), ($hSm)]) fun _ $hsmV => ?_))

/-- Arm-level simulation and `GdhSimInv` preservation for `initiateGdh2ShadowB` vs `initiateGdh2B`. -/
theorem initiateGdh2ShadowB_sim (S : Setup) (b : QueryBudget) (hasOpk : Bool)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (pa₁ : Var Γ₁a params2Ty) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a initQTy)
    (pa₂ : Var Γ₁b params2Ty) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (x₂ : Var Γ₄b initQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : (v pa₁).eval env₁ = (v pa₂).eval env₂)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (initiateGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ hasOpk x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initiateGdh2B
        S b.q_total pa₂ sm₂ bSt₂ hasOpk x₂).eval env₂ ∧
    ∀ r ∈ support
      ((initiateGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ hasOpk x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  have hbStEq : (v bSt₁).eval env₁ = (v bSt₂).eval env₂ := by rw [hbSt, hbSt₂, hsm]
  have hOn : BaseOnlineLenInv c ((v bSt₁).eval env₁) := by
    have h := hInv.online_len
    change BaseOnlineLenInv c (projVal keyIndStateTy (embedVal keyIndStateTy ((v sm₁).eval env₁).1)) at h
    rwa [projVal_embedVal, ← hbSt] at h
  have hc0K : c 0 ≤ (keyIndKFuelsOfBudget S b).kOn := by simpa [keyIndKFuelsOfBudget, keyIndSimBounds] using hB 0
  have hkOnLe : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hPowsLe : ((v sm₁).eval env₁).2.2.2.2.length ≤ (keyIndKFuelsOfBudget S b).kOn := by
    simpa [embedVal] using hInv.smPows_length_le_kOn hB
  have hCtrRoom : ((v fgSh₁).eval env₁).2 + 1 ≤ b.q_total := hInv.ctr_add_one_le_q_total hRoom
  let proj : (Ty.prod keyIndRespTy (.prod simTy fgSessCtrTy)).denote → (Ty.prod keyIndRespTy simTy).denote :=
    fun r => (r.1, r.2.1)
  have hAbort : ∀ {Γa Γb : List PT} {e₁ : E Γa keyIndRespTy} {e₂ : E Γb keyIndRespTy}
      {ρ₁ : Env Γa} {ρ₂ : Env Γb} {smV₁ : E Γa simTy} {fgShV₁ : E Γa fgSessCtrTy} {smV₂ : E Γb simTy},
      e₁.eval ρ₁ = e₂.eval ρ₂ → smV₁.eval ρ₁ = (v sm₁).eval env₁ →
      fgShV₁.eval ρ₁ = (v fgSh₁).eval env₁ → smV₂.eval ρ₂ = (v sm₂).eval env₂ →
      proj <$> (Comp.ret (.pair e₁ (.pair smV₁ fgShV₁)) : C pqGapDhIface _ _).eval ρ₁ =
        (Comp.ret (.pair e₂ smV₂) : C pqGapDhIface _ _).eval ρ₂ ∧
      ∀ r ∈ support ((Comp.ret (.pair e₁ (.pair smV₁ fgShV₁)) : C pqGapDhIface _ _).eval ρ₁),
        GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
          (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
    intro _ _ _ _ _ _ _ _ _ he hsm1 hfg1 hsm2
    refine ⟨by simp [proj, Comp.eval, Expr.eval, map_pure, he, hsm1, hsm2, hsm], fun r hr => ?_⟩
    simp only [Comp.eval, Expr.eval, hsm1, hfg1, mem_support_pure_iff] at hr; subst hr
    exact GdhSimInv_bump_online ht0 ht1 hInv
  change proj <$> _ = _ ∧ _
  unfold initiateGdh2ShadowB initiateGdh2B
  init_prefix_steps S hasOpk (hAbort (by simp [rNone, Expr.eval]) rfl rfl rfl) hx hbStEq hOn hc0K hkOnLe hsm hPowsLe
  refine sim_letV (by simp only [pa2DhFlag, pa2EphTarget, ephSidMatchesE, eCaseOpt, eCaseSum,
    nat2Eq, natEq, Expr.eval, v_eval_cons, v_zero_eval, hpa]; rfl) fun _ => ?_
  init_mid_steps S (hAbort (by simp [rNone, Expr.eval]) rfl rfl rfl) hbStEq hOn hc0K hkOnLe
  refine sim_letV (by simp [pa2U, Expr.eval, hpa]) fun _ => ?_
  init_patch_steps S env₁ hbStEq hbSt hbSt₂ hOn hc0K hkOnLe hsm hPowsLe hB hCtrRoom hInv sm₁ fgSh₁ fgShFull patchR hfgL' hfgSh' hsmV
  refine sim_bindV_cond (liftBase_eval_congr (findHonestC_sim S (by simp [hbStEq]) (by simp [Expr.eval])
    (by simpa using Nat.le_trans hOn.prin_le hc0K) hkOnLe)) fun fh => ?_
  refine ⟨by cases fh <;> simp [proj, Comp.eval, eCaseOpt, map_pure, rInitUnfresh, rHdr, Expr.eval], fun hPatch r hr => ?_⟩
  cases fh <;> (
    simp only [Comp.eval, eCaseOpt, Expr.eval, v_eval_cons, v_zero_eval, mem_support_pure_iff] at hr
    subst hr; rw [hsmV, hfgSh']
    simpa [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
      stUsedO, stUsedN, stKyb, stRo, stAdv, smRaw, smLog, smPows, Expr.eval, hbSt, hfgL'] using
      gdhSimInv_online_cons_sess ((v sm₁).eval env₁) ((v fgSh₁).eval env₁) patchR fgShFull _ ht0 ht1 hInv hPatch)

private theorem fixParamsSent_fields {S : Setup} {b : QueryBudget} {pa₁ pa₂ : paramsTy.denote}
    (h : embedVal paramsTy pa₂ = fixParamsSent S b (embedVal paramsTy pa₁)) :
    pa₁.1 = pa₂.1 ∧ pa₁.2.2.2.2.2.1 = pa₂.2.2.2.2.2.1 ∧
    pa₂.2.2.2.2.2.2.1 = fixSent S b pa₁.2.2.2.2.2.2.1 ∧
    pa₁.2.2.2.2.2.2.2.2.1 = pa₂.2.2.2.2.2.2.2.2.1 := by
  rcases pa₁ with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  rcases pa₂ with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  dsimp [embedVal, fixParamsSent] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1.symm⟩

private theorem pair_snd_eq_of_cases {A B C D : Type} {o : Option A} {r : B × ((C × D) × Nat)}
    {c₁ c₂ : C} {d₁ d₂ : D} {n₁ n₂ : Nat}
    (h : (o = none → r.2 = ((c₁, d₁), n₁)) ∧ (∀ a, o = some a → r.2 = ((c₁, d₁), n₁)))
    (hc : c₁ = c₂) (hd : d₁ = d₂) (hn : n₁ = n₂) :
    r.2.1.1 = c₂ ∧ r.2.1.2 = d₂ ∧ r.2.2 = n₂ := by
  cases o with
  | none => rw [h.1 rfl]; exact ⟨hc, hd, hn⟩
  | some a => rw [h.2 a rfl]; exact ⟨hc, hd, hn⟩

private theorem initiateActive_abort {S : Setup} {b : QueryBudget}
    {Γ₂a Γ₆a Γ₅a Δ₁ Γ₂b Γ₅b Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₆a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₂b Δ₂] [Ext Γ₅b Δ₂]
    {sm₁ : Var Γ₂a simTy} {fgSh₁ : Var Γ₆a fgSessCtrTy} {sendOpkCnt₁ : Var Γ₅a .nat}
    {sm₂ : Var Γ₂b simTy} {sendOpkCnt₂ : Var Γ₅b .nat}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ} {t : KeyIndQuery S}
    {fgShFull : fgShadowAtomicTy.denote}
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hcnt : (v sendOpkCnt₁).eval env₁ = (v sendOpkCnt₂).eval env₂)
    (hcntLe : (v sendOpkCnt₁).eval env₁ ≤ c 0)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hc0Bump : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2))))
    {Γa Γb : List PT} {e₁ : E Γa keyIndRespTy} {e₂ : E Γb keyIndRespTy}
    {ρ₁ : Env Γa} {ρ₂ : Env Γb} {smV₁ : E Γa simTy} {fgShV₁ : E Γa fgSessCtrTy}
    {cntV₁ : E Γa .nat} {smV₂ : E Γb simTy} {cntV₂ : E Γb .nat}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂) (hsm1 : smV₁.eval ρ₁ = (v sm₁).eval env₁)
    (hfg1 : fgShV₁.eval ρ₁ = (v fgSh₁).eval env₁) (hcnt1 : cntV₁.eval ρ₁ = (v sendOpkCnt₁).eval env₁)
    (hsm2 : smV₂.eval ρ₂ = (v sm₂).eval env₂) (hcnt2 : cntV₂.eval ρ₂ = (v sendOpkCnt₂).eval env₂) :
    (fun r : (Ty.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)).denote => (r.1, (r.2.1.1, r.2.2))) <$>
        (Comp.ret (.pair e₁ (.pair (.pair smV₁ fgShV₁) cntV₁)) : C pqGapDhIface _ _).eval ρ₁ =
      (Comp.ret (.pair e₂ (.pair smV₂ cntV₂)) : C pqGapDhIface _ _).eval ρ₂ ∧
    ∀ r ∈ support ((Comp.ret (.pair e₁ (.pair (.pair smV₁ fgShV₁) cntV₁)) : C pqGapDhIface _ _).eval ρ₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1.1, ((embedVal fgSessCtrTy r.2.1.2).1, ((embedVal fgSessCtrTy r.2.1.2).2,
            fgShFull.2.2))) ∧
      r.2.2 ≤ bumpPred (keyIndSimPred S) c t 0 := by
  refine ⟨by simp [Comp.eval, Expr.eval, map_pure, he, hsm1, hsm2, hsm, hcnt1, hcnt2, hcnt], fun r hr => ?_⟩
  simp only [Comp.eval, Expr.eval, hsm1, hfg1, hcnt1, mem_support_pure_iff] at hr; subst hr
  exact ⟨GdhSimInv_bump_online ht0 ht1 hInv, hc0Bump ▸ Nat.le_succ_of_le hcntLe⟩

/-- Arm-level simulation, `GdhSimInv` preservation, and `sendOpkCnt` bound preservation for
    `initiateGdhActiveShadowInnerB` vs `initiateGdhActiveInnerB`. -/
theorem initiateGdhActiveShadowInnerB_sim (S : Setup) (b : QueryBudget) (hasOpk : Bool)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Γ₆a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Γ₅b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₆a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂] [Ext Γ₅b Δ₂]
    (pa₁ : Var Γ₁a paramsTy) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₆a fgSessCtrTy) (sendOpkCnt₁ : Var Γ₅a .nat) (x₁ : Var Γ₄a initQTy)
    (pa₂ : Var Γ₁b paramsTy) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (sendOpkCnt₂ : Var Γ₅b .nat) (x₂ : Var Γ₄b initQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : embedVal paramsTy ((v pa₂).eval env₂) =
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase.fixParamsSent
        S b (embedVal paramsTy ((v pa₁).eval env₁)))
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hcnt : (v sendOpkCnt₁).eval env₁ = (v sendOpkCnt₂).eval env₂)
    (hcntLe : (v sendOpkCnt₁).eval env₁ ≤ c 0)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, (r.2.1.1, r.2.2))) <$>
      (initiateGdhActiveShadowInnerB S (keyIndKFuelsOfBudget S b)
        pa₁ sm₁ bSt₁ fgSh₁ sendOpkCnt₁ hasOpk x₁).eval env₁ =
      (Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.initiateGdhActiveInnerB
        S b.q_total pa₂ sm₂ bSt₂ sendOpkCnt₂ hasOpk x₂).eval env₂ ∧
    ∀ r ∈ support
      ((initiateGdhActiveShadowInnerB S (keyIndKFuelsOfBudget S b)
        pa₁ sm₁ bSt₁ fgSh₁ sendOpkCnt₁ hasOpk x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1.1,
          ((embedVal fgSessCtrTy r.2.1.2).1, ((embedVal fgSessCtrTy r.2.1.2).2, fgShFull.2.2))) ∧
      r.2.2 ≤ bumpPred (keyIndSimPred S) c t 0 := by
  obtain ⟨hpaU, hpaDf, hpaEi, hpaOm⟩ := fixParamsSent_fields hpa
  have hbStEq : (v bSt₁).eval env₁ = (v bSt₂).eval env₂ := by rw [hbSt, hbSt₂, hsm]
  have hOn : BaseOnlineLenInv c ((v bSt₁).eval env₁) := by
    have h := hInv.online_len
    change BaseOnlineLenInv c (projVal keyIndStateTy (embedVal keyIndStateTy ((v sm₁).eval env₁).1)) at h
    rwa [projVal_embedVal, ← hbSt] at h
  have hc0Bump : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp only [bumpPred, ht0, ↓reduceIte]
  have hc0K : c 0 ≤ (keyIndKFuelsOfBudget S b).kOn := hB 0
  have hkOnLe : (keyIndKFuelsOfBudget S b).kOn ≤ b.q_total := Nat.min_le_right _ _
  have hSessLenM : ((v bSt₁).eval env₁).2.2.2.2.1.length ≤ min b.q_on b.q_total := Nat.le_trans hOn.sess_le hc0K
  have hCntM : (v sendOpkCnt₁).eval env₁ ≤ min b.q_on b.q_total := Nat.le_trans hcntLe hc0K
  have hPowsLe : ((v sm₁).eval env₁).2.2.2.2.length ≤ (keyIndKFuelsOfBudget S b).kOn := by
    simpa only [embedVal, List.length_map] using hInv.smPows_length_le_kOn hB
  have hCtrRoom : ((v fgSh₁).eval env₁).2 + 1 ≤ b.q_total := hInv.ctr_add_one_le_q_total hRoom
  let proj : (Ty.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat)).denote →
      (Ty.prod keyIndRespTy (.prod simTy .nat)).denote := fun r => (r.1, (r.2.1.1, r.2.2))
  change proj <$> _ = _ ∧ _
  unfold initiateGdhActiveShadowInnerB initiateGdhActiveInnerB
  init_prefix_steps S hasOpk (initiateActive_abort hsm hcnt hcntLe ht0 ht1 hc0Bump hInv
      (by simp only [rNone, Expr.eval]) rfl rfl rfl rfl rfl) hx hbStEq hOn hc0K hkOnLe hsm hPowsLe
  refine sim_letV ?_ fun _ => ?_
  · cases hasOpk
    · simp only [ite_false, Bool.false_eq_true, natEq_eval, paDhFlag, paOpkMode, paEphIdx, stSess,
        Expr.eval, v_eval_cons, hpaDf, hpaOm, hpaEi, ← hbStEq]
      rw [← beq_fixSent_of_le_mOn hSessLenM]
    · simp only [ite_true, natEq_eval, paDhFlag, paOpkMode, paEphIdx, stSess,
        Expr.eval, v_eval_cons, hpaDf, hpaOm, hpaEi, ← hcnt, ← hbStEq]
      cases ((v pa₂).eval env₂).2.2.2.2.2.2.2.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte, ← beq_fixSent_of_le_mOn hSessLenM]
      · simp only [↓reduceIte, ← beq_fixSent_of_le_mOn hCntM]
  · init_mid_steps S (initiateActive_abort hsm hcnt hcntLe ht0 ht1 hc0Bump hInv (by simp only [rNone, Expr.eval]) rfl rfl rfl rfl rfl) hbStEq hOn hc0K hkOnLe
    refine sim_letV (by simp only [paU, Expr.eval, v_eval_cons, v_zero_eval, hpaU]) fun _ => ?_
    init_patch_steps S env₁ hbStEq hbSt hbSt₂ hOn hc0K hkOnLe hsm hPowsLe hB hCtrRoom hInv sm₁ fgSh₁ fgShFull patchR hfgL' hfgSh' hsmV
    refine sim_letV_cond (by cases hasOpk <;> simp only [Bool.false_eq_true, ↓reduceIte, Expr.eval, v_eval_cons, hcnt]) fun _ hcntV => ?_
    refine sim_bindV_cond (liftBase_eval_congr (findHonestC_sim S (by simp only [v_eval_cons, hbStEq]) (by simp only [Expr.eval, v_eval_cons, v_zero_eval])
      (by simp only [stPrinList, v_eval_cons]; exact Nat.le_trans hOn.prin_le hc0K) hkOnLe)) fun fh => ?_
    refine ⟨by cases fh <;> simp only [proj, Comp.eval, eCaseOpt, map_pure, rInitUnfresh, rHdr, Expr.eval, v_eval_cons, v_zero_eval], fun hPatch r hr => ?_⟩
    simp only [Expr.eval, v_eval_cons, v_zero_eval] at hfgSh'
    have hrSnd := pair_snd_eq_of_cases (o := fh) (r := r)
      ⟨fun hfh => by subst hfh; simp only [Comp.eval, eCaseOpt, Expr.eval, v_eval_cons, v_zero_eval, mem_support_pure_iff] at hr; rw [hr],
       fun a hfh => by subst hfh; simp only [Comp.eval, eCaseOpt, Expr.eval, v_eval_cons, v_zero_eval, mem_support_pure_iff] at hr; rw [hr]⟩
      hsmV hfgSh' hcntV
    refine ⟨?_, ?_⟩
    · rw [hrSnd.1, hrSnd.2.1]
      conv => arg 4; arg 1; arg 2; simp only [smUpd, smMk, stUpd, stSecb, stPrin, stSpks, stOpks, stSess, stResps,
        stUsedO, stUsedN, stKyb, stRo, stAdv, smRaw, smLog, smPows, Expr.eval,
        v_eval_cons, v_zero_eval, hbSt, hfgL']
      with_reducible
        exact gdhSimInv_online_cons_sess ((v sm₁).eval env₁) ((v fgSh₁).eval env₁) patchR fgShFull _ ht0 ht1 hInv hPatch
    · rw [hrSnd.2.2, hc0Bump]
      cases hasOpk
      · simp only [Bool.false_eq_true, ↓reduceIte, v_eval_cons]; exact Nat.le_succ_of_le hcntLe
      · simp only [↓reduceIte, Expr.eval, v_eval_cons]; exact Nat.add_le_add_right hcntLe 1

private theorem kyberCheckE_snd_length_le {K : Nat} {Δ : List PT}
    (used : E Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (entry : E Δ (.prod .nat (.prod U32 (.prod U32 (B 32))))) (env : Env Δ) :
    (((kyberCheckE K used entry).eval env).2).length ≤ (used.eval env).length + 1 := by
  have hIte : ∀ {α : Type} (c : Bool) (xs : List α) (e : α),
      ((if c = true then (false, xs) else (true, e :: xs)).2).length ≤ xs.length + 1 :=
    fun c _ _ => by cases c <;> simp
  simp only [kyberCheckE, eLet2, eLet, Expr.eval, v_eval_cons, v_zero_eval]
  exact hIte _ _ _

private theorem mem_support_finishAcceptGdhC (S : Setup) (K : Nat) (hasOpk : Bool)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    {sm : Var Γ₂ simTy} {bSt : Var Γ₃ keyIndStateTy} {x : Var Γ₄ accQTy}
    {ke : Var Γ₅ (.prod .nat principalEntryTy)} {be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {opkPkOpt : E Δ (.opt (B 32))} {opks' : E Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO' usedN' : E Δ (.list (.prod .nat (.prod .nat .nat)))}
    {kyb' : E Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))} {env : Env Δ}
    {accRes : (Ty.prod keyIndRespTy simTy).denote}
    (hMem : accRes ∈ support
        ((finishAcceptGdhC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR).eval env)) :
    stPrinList accRes.2.1 = stPrinList ((v bSt).eval env) ∧
    stSpksList accRes.2.1 = stSpksList ((v bSt).eval env) ∧
    stOpksList accRes.2.1 = opks'.eval env ∧
    stSessList accRes.2.1 = stSessList ((v bSt).eval env) ∧
    (stRespsList accRes.2.1).length = (stRespsList ((v bSt).eval env)).length + 1 ∧
    stUsedOList accRes.2.1 = usedO'.eval env ∧
    stUsedNList accRes.2.1 = usedN'.eval env ∧
    stKybList accRes.2.1 = kyb'.eval env ∧
    stAdvList accRes.2.1 = stAdvList ((v bSt).eval env) ∧
    accRes.2.2.1 = ((v patchR).eval env).2 ∧
    accRes.2.2.2 = ((v sm).eval env).2.2 := by
  simp only [finishAcceptGdhC, letV_eval, bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hMem
  rcases hMem with ⟨shOpt, _, _, _, rfl⟩
  cases shOpt <;>
    simp [eCaseOpt, smUpd, smMk, stUpd, stMk, stPrin, stSpks, stSess, stResps, stAdv, smRaw, smLog, smPows,
      stPrinList, stSpksList, stOpksList, stSessList, stRespsList, stUsedOList, stUsedNList, stKybList, stAdvList, Expr.eval]

private theorem sim_ret_none {S : Setup} {b : QueryBudget} {c : Fin 3 → ℕ} {t : KeyIndQuery S}
    {fgShFull : fgShadowAtomicTy.denote} {Γ₂a Γ₅a Δ₁ Γ₂b Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₂b Δ₂]
    {sm₁ : Var Γ₂a simTy} {fgSh₁ : Var Γ₅a fgSessCtrTy} {sm₂ : Var Γ₂b simTy}
    {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    (hsm : (v sm₁).eval ρ₁ = (v sm₂).eval ρ₂)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval ρ₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval ρ₁)).1, ((embedVal fgSessCtrTy ((v fgSh₁).eval ρ₁)).2, fgShFull.2.2)))) :
    (fun (r : (Ty.prod keyIndRespTy (.prod simTy fgSessCtrTy)).denote) =>
        ((r.1, r.2.1) : (Ty.prod keyIndRespTy simTy).denote)) <$>
      (Comp.ret (.pair rNone (.pair (v sm₁) (v fgSh₁))) : C pqGapDhIface Δ₁ _).eval ρ₁ =
      (Comp.ret (.pair rNone (v sm₂)) : C pqGapDhIface Δ₂ _).eval ρ₂ ∧
    ∀ r ∈ support ((Comp.ret (.pair rNone (.pair (v sm₁) (v fgSh₁))) : C pqGapDhIface Δ₁ _).eval ρ₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  refine ⟨by simp [Comp.eval, rNone, Expr.eval, map_pure, hsm], fun r hr => ?_⟩
  simp only [Comp.eval, mem_support_pure_iff, Expr.eval] at hr; subst hr
  exact GdhSimInv_bump_online ht0 ht1 hInv

private theorem patchAndFinishAccept_sim (S : Setup) (b : QueryBudget) (hasOpk : Bool)
    {Γ₂a Γ₃a Γ₄a Γ₅a Γ₆a Γ₇a Γp1a Γp2a Γp3a Γp4a Γssa Δ₁
     Γ₂b Γ₃b Γ₄b Γ₆b Γ₇b Γp1b Γp2b Γp3b Γp4b Γssb Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁] [Ext Γ₆a Δ₁] [Ext Γ₇a Δ₁]
    [Ext Γp1a Δ₁] [Ext Γp2a Δ₁] [Ext Γp3a Δ₁] [Ext Γp4a Δ₁] [Ext Γssa Δ₁]
    [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂] [Ext Γ₆b Δ₂] [Ext Γ₇b Δ₂]
    [Ext Γp1b Δ₂] [Ext Γp2b Δ₂] [Ext Γp3b Δ₂] [Ext Γp4b Δ₂] [Ext Γssb Δ₂]
    {sm₁ : Var Γ₂a simTy} {bSt₁ : Var Γ₃a keyIndStateTy} {fgSh₁ : Var Γ₅a fgSessCtrTy}
    {x₁ : Var Γ₄a accQTy} {ke₁ : Var Γ₆a (.prod .nat principalEntryTy)}
    {be₁ : Var Γ₇a (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {p1₁ : Var Γp1a fgPosTy} {p2₁ : Var Γp2a fgPosTy} {p3₁ : Var Γp3a fgPosTy}
    {p4₁ : Var Γp4a (.opt fgPosTy)} {ss₁ : Var Γssa (B 32)}
    {opkPkOpt₁' : E (.prod drKeyTy (.list fgPatchEntryTy) :: .prod drKeyTy fgListAndShadowTy :: Δ₁) (.opt (B 32))}
    {opks₁ : E (.prod drKeyTy (.list fgPatchEntryTy) :: .prod drKeyTy fgListAndShadowTy :: Δ₁) (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₁ usedN₁ : E (.prod drKeyTy (.list fgPatchEntryTy) :: .prod drKeyTy fgListAndShadowTy :: Δ₁) (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₁ : E (.prod drKeyTy (.list fgPatchEntryTy) :: .prod drKeyTy fgListAndShadowTy :: Δ₁) (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {sm₂ : Var Γ₂b simTy} {bSt₂ : Var Γ₃b keyIndStateTy} {x₂ : Var Γ₄b accQTy}
    {ke₂ : Var Γ₆b (.prod .nat principalEntryTy)} {be₂ : Var Γ₇b (.prod (.prod .nat .nat) spkBundleEntryTy)}
    {p1₂ : Var Γp1b fgPosTy} {p2₂ : Var Γp2b fgPosTy} {p3₂ : Var Γp3b fgPosTy}
    {p4₂ : Var Γp4b (.opt fgPosTy)} {ss₂ : Var Γssb (B 32)}
    {opkPkOpt₂ : E (.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) (.opt (B 32))}
    {opks₂ : E (.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))}
    {usedO₂ usedN₂ : E (.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) (.list (.prod .nat (.prod .nat .nat)))}
    {kyb₂ : E (.prod drKeyTy (.list fgPatchEntryTy) :: Δ₂) (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))}
    {env₁ : Env Δ₁} {env₂ : Env Δ₂} {c : Fin 3 → ℕ} {t : KeyIndQuery S} {fgShFull : fgShadowAtomicTy.denote}
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂) (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1) (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (hke : (v ke₁).eval env₁ = (v ke₂).eval env₂) (hbe : (v be₁).eval env₁ = (v be₂).eval env₂)
    (hp1 : (v p1₁).eval env₁ = (v p1₂).eval env₂) (hp2 : (v p2₁).eval env₁ = (v p2₂).eval env₂)
    (hp3 : (v p3₁).eval env₁ = (v p3₂).eval env₂) (hp4 : (v p4₁).eval env₁ = (v p4₂).eval env₂)
    (hss : (v ss₁).eval env₁ = (v ss₂).eval env₂)
    (hopkPk : ∀ pf pr, opkPkOpt₁'.eval (.cons pr (.cons pf env₁)) = opkPkOpt₂.eval (.cons pr env₂))
    (hopks : ∀ pf pr, opks₁.eval (.cons pr (.cons pf env₁)) = opks₂.eval (.cons pr env₂))
    (husedO : ∀ pf pr, usedO₁.eval (.cons pr (.cons pf env₁)) = usedO₂.eval (.cons pr env₂))
    (husedN : ∀ pf pr, usedN₁.eval (.cons pr (.cons pf env₁)) = usedN₂.eval (.cons pr env₂))
    (hkyb : ∀ pf pr, kyb₁.eval (.cons pr (.cons pf env₁)) = kyb₂.eval (.cons pr env₂))
    (hopksLen : ∀ pf pr, (opks₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1)
    (husedOLen : ∀ pf pr, (usedO₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1)
    (husedNLen : ∀ pf pr, (usedN₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1)
    (hkybLen : ∀ pf pr, (kyb₁.eval (.cons pr (.cons pf env₁))).length ≤ c 0 + 1)
    (ht0 : keyIndSimPred S 0 t = true) (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j) (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1, ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2,
            fgShFull.2.2)))) :
    let f := keyIndKFuelsOfBudget S b
    (fun r => (r.1, r.2.1)) <$>
      (bindV (fgPatchShadowC f.kFg p1₁ p2₁ p3₁ p4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁)) (.snd
          (v fgSh₁))) fun patchFull =>
       letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
       bindV (finishAcceptGdhC S f.kOn sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁' opks₁ usedO₁ usedN₁ kyb₁ patchR) fun accRes =>
       .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))).eval env₁ =
      (bindV (fgPatchC b.q_total p1₂ p2₂ p3₂ p4₂ ss₂ (smFgL (v sm₂))) fun patchR =>
       finishAcceptGdhC S b.q_total sm₂ bSt₂ hasOpk x₂ ke₂ be₂ opkPkOpt₂ opks₂ usedO₂ usedN₂ kyb₂ patchR).eval env₂ ∧
    ∀ r ∈ support
      ((bindV (fgPatchShadowC f.kFg p1₁ p2₁ p3₁ p4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁)) (.snd
          (v fgSh₁))) fun patchFull =>
        letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
        bindV (finishAcceptGdhC S f.kOn sm₁ bSt₁ hasOpk x₁ ke₁ be₁ opkPkOpt₁' opks₁ usedO₁ usedN₁ kyb₁ patchR) fun accRes =>
        .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  intro f
  have hcOn : c 0 ≤ f.kOn := by simpa [keyIndSimBounds, f, keyIndKFuelsOfBudget] using hB 0
  have hLe : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have hBaseInv : BaseOnlineLenInv c ((v bSt₁).eval env₁) := by
    have hP : projVal keyIndStateTy (embedVal simTy ((v sm₁).eval env₁)).1 = (v bSt₁).eval env₁ := by
      rw [hbSt]; exact congrArg Prod.fst (projVal_embedVal simTy ((v sm₁).eval env₁))
    exact hP ▸ hInv.online_len
  have hPatch := fgPatchShadowC_sim (S := S) (b := b)
    p1₁ p2₁ p3₁ p4₁ ss₁ (smFgL (v sm₁)) (.fst (v fgSh₁)) (.snd (v fgSh₁))
    p1₂ p2₂ p3₂ p4₂ ss₂ (smFgL (v sm₂)) env₁ env₂ fgShFull.2.2.1 hp1 hp2 hp3 hp4 hss
    (by simp [smFgL, Expr.eval, hsm])
    (by simpa [smFgL, Expr.eval, embedVal] using hInv.fgL_length_le_kFg hB)
    (by simpa [smFgL, Expr.eval, embedVal] using hInv.fgL_length_le_q_total hB)
    (by simpa [Expr.eval, embedVal] using hInv.ctr_add_one_le_q_total hRoom)
    (by simpa [smFgL, Expr.eval, embedVal] using hInv.fg_shadow)
  constructor
  · simp only [bindV, letV_eval, Comp.eval, map_bind, map_pure, v_zero_eval, v_eval_cons, Expr.eval]
    rw [← hPatch.1, ← bind_pure_comp, bind_assoc]
    refine bind_congr' rfl fun pf => ?_
    simp only [pure_bind]
    change (_ >>= pure) = _
    rw [bind_pure]
    apply finishAcceptGdhC_sim S hasOpk
    · simp [hsm]
    · simp [hbSt, hbSt₂, hsm]
    · simp [hx]
    · simp [hke]
    · simp [hbe]
    · exact hopkPk pf (pf.1, pf.2.1)
    · exact hopks pf (pf.1, pf.2.1)
    · exact husedO pf (pf.1, pf.2.1)
    · exact husedN pf (pf.1, pf.2.1)
    · exact hkyb pf (pf.1, pf.2.1)
    · simp
    · simpa using hBaseInv
    · exact hcOn
    · exact hLe
  · intro r hr
    simp only [bindV, letV_eval, Comp.eval, mem_support_bind_iff, mem_support_pure_iff,
      v_zero_eval, v_eval_cons, Expr.eval] at hr
    rcases hr with ⟨pf, hpf, accRes, hacc, rfl⟩
    obtain ⟨hSessLen, hSh'⟩ := hPatch.2 pf hpf
    obtain ⟨hPrin', hSpks', hOpks', hSess', hResps', hUsedO', hUsedN', hKyb', hAdv', hFgL', hRest'⟩ :=
      mem_support_finishAcceptGdhC S f.kOn hasOpk hacc
    have hc0' : bumpPred (keyIndSimPred S) c t 0 = c 0 + 1 := by simp [bumpPred, ht0]
    have hAccEq : accRes.2 = (accRes.2.1, (pf.2.1, ((v sm₁).eval env₁).2.2)) :=
      Prod.ext rfl (Prod.ext hFgL' hRest')
    rw [hAccEq]
    exact GdhSimInv_after_fgPatch ((v sm₁).eval env₁) ((v fgSh₁).eval env₁) fgShFull
      accRes.2.1 pf.2.1 pf.2.2 ht0 ht1 hInv
      ⟨by rw [hPrin', hc0']; exact Nat.le_succ_of_le hBaseInv.prin_le,
       by rw [hSpks', hc0']; exact Nat.le_succ_of_le hBaseInv.spks_le,
       by rw [hOpks', hc0']; exact hopksLen pf (pf.1, pf.2.1),
       by rw [hSess', hc0']; exact Nat.le_succ_of_le hBaseInv.sess_le,
       by rw [hResps', hc0']; exact Nat.add_le_add_right hBaseInv.resps_le 1,
       by rw [hUsedO', hc0']; exact husedOLen pf (pf.1, pf.2.1),
       by rw [hUsedN', hc0']; exact husedNLen pf (pf.1, pf.2.1),
       by rw [hKyb', hc0']; exact hkybLen pf (pf.1, pf.2.1),
       by rw [hAdv', hc0']; exact Nat.le_succ_of_le hBaseInv.adv_le,
       bumpPred_keyIndSimPred_sum t hInv.online_len.counts_eq⟩ hSessLen hSh'

private theorem acceptGuardOk_eval_congr {Γ₁ Γ₂ : List PT}
    {x₁ : E Γ₁ accQTy} {x₂ : E Γ₂ accQTy} {opkId₁ : E Γ₁ (.opt U32)} {opkId₂ : E Γ₂ (.opt U32)}
    {env₁ : Env Γ₁} {env₂ : Env Γ₂} (hx : x₁.eval env₁ = x₂.eval env₂) (hopk : opkId₁.eval env₁ = opkId₂.eval env₂) :
    (Expr.not (Expr.and (.and (.and (.and (eqU32 (hdSpkId (qHdr x₁)) (u32OfNat (qJ x₁)))
      (eqU32 (hdPqspkId (qHdr x₁)) (u32OfNat (qJ x₁)))) (optU32Eq (hdOpkId (qHdr x₁)) opkId₁))
      (natEq (lenB (hdIkAPk (qHdr x₁))) (.nat 32))) (natEq (lenB (hdEkAPk (qHdr x₁))) (.nat 32)))).eval env₁ =
    (Expr.not (Expr.and (.and (.and (.and (eqU32 (hdSpkId (qHdr x₂)) (u32OfNat (qJ x₂)))
      (eqU32 (hdPqspkId (qHdr x₂)) (u32OfNat (qJ x₂)))) (optU32Eq (hdOpkId (qHdr x₂)) opkId₂))
      (natEq (lenB (hdIkAPk (qHdr x₂))) (.nat 32))) (natEq (lenB (hdEkAPk (qHdr x₂))) (.nat 32)))).eval env₂ := by
  have h1 : (eqU32 (hdSpkId (qHdr x₁)) (u32OfNat (qJ x₁))).eval env₁ =
      (eqU32 (hdSpkId (qHdr x₂)) (u32OfNat (qJ x₂))).eval env₂ :=
    op_eval_congr _ (Prod.ext (by simp only [qHdr, Expr.eval, hx]) (op_eval_congr _ (congrArg (·.2.1) hx)))
  have h2 : (eqU32 (hdPqspkId (qHdr x₁)) (u32OfNat (qJ x₁))).eval env₁ =
      (eqU32 (hdPqspkId (qHdr x₂)) (u32OfNat (qJ x₂))).eval env₂ :=
    op_eval_congr _ (Prod.ext (by simp only [qHdr, Expr.eval, hx]) (op_eval_congr _ (congrArg (·.2.1) hx)))
  have h3 : (optU32Eq (hdOpkId (qHdr x₁)) opkId₁).eval env₁ =
      (optU32Eq (hdOpkId (qHdr x₂)) opkId₂).eval env₂ := by
    simp only [optU32Eq, eLet2, eLet, eCaseOpt, eqU32, hdOpkId, qHdr, Expr.eval, v_zero_eval, v_eval_cons]
    rw [hx, hopk]
  have h4 : (natEq (lenB (hdIkAPk (qHdr x₁))) (.nat 32)).eval env₁ =
      (natEq (lenB (hdIkAPk (qHdr x₂))) (.nat 32)).eval env₂ :=
    congrArg (fun n => decide (n = 32)) (op_eval_congr _ (congrArg (·.2.2.2.1) hx))
  have h5 : (natEq (lenB (hdEkAPk (qHdr x₁))) (.nat 32)).eval env₁ =
      (natEq (lenB (hdEkAPk (qHdr x₂))) (.nat 32)).eval env₂ :=
    congrArg (fun n => decide (n = 32)) (op_eval_congr _ (congrArg (·.2.2.2.2.1) hx))
  simp only [Expr.eval, h1, h2, h3, h4, h5]

local macro "accept_common_steps" S:ident hsm:ident hbStEq:ident hx:ident hBaseInv:ident hcOn:ident hPowsLen:ident hLe:ident ht0:ident ht1:ident hInv:ident : tactic => `(tactic| (
  refine sim_bindV (liftBase_eval_congr (koskSenderOkPowsC_sim $S (by simp [($hbStEq)])
      (by simp [smPows, Expr.eval, ($hsm)]) (by simp [qHdr, Expr.eval, ($hx)])
      (by simpa using Nat.le_trans ($hBaseInv).prin_le $hcOn) (by simpa [smPows, Expr.eval] using $hPowsLen) $hLe)) fun _ => ?_
  refine sim_ite rfl (sim_ret_none (by simp [($hsm)]) $ht0 $ht1 (by simpa using $hInv)) ?_
  refine sim_caseOptV (eFind_congr_le (by simp [Expr.eval, ($hbStEq)])
      (by simpa [stPrinList, Expr.eval] using Nat.le_trans ($hBaseInv).prin_le $hcOn) $hLe fun _ => by
        simp only [natEq, qK, Expr.eval, v_zero_eval, v_eval_cons, ($hx)]; rfl)
    (sim_ret_none (by simp [($hsm)]) $ht0 $ht1 (by simpa using $hInv)) fun _ => ?_
  refine sim_caseOptV (eFind_congr_le (by simp [Expr.eval, ($hbStEq)])
      (by simpa [stSpksList, Expr.eval] using Nat.le_trans ($hBaseInv).spks_le $hcOn) $hLe fun _ => by
        simp only [nat2Eq, natEq, qK, qJ, Expr.eval, v_zero_eval, v_eval_cons, ($hx)]; rfl)
    (sim_ret_none (by simp [($hsm)]) $ht0 $ht1 (by simpa using $hInv)) fun _ => ?_))

local macro "accept_kyb_dhz_steps" hx:ident hbStEq:ident hBaseInv:ident hcOn:ident hLe:ident hKybEq:ident : tactic => `(tactic| (
  refine sim_letV_eq (kyberCheckE_sim (by simp [Expr.eval, ($hbStEq)]) (by simp [qK, qHdr, Expr.eval, ($hx)])
      (by simpa [stKybList, Expr.eval] using Nat.le_trans ($hBaseInv).kyb_le $hcOn) $hLe) fun _ $hKybEq => ?_
  refine sim_bindV (liftBase_eval_congr (qIsCanonical_congr (by simp [qHdr, Expr.eval, ($hx)]))) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (qX25519_congr (by simp [qHdr, Expr.eval, ($hx)]))) fun _ => ?_
  refine sim_bindV (liftBase_eval_congr (qX25519_congr (by simp [qHdr, Expr.eval, ($hx)]))) fun _ => ?_))

local macro "accept_decaps_pos3" hsm:ident hx:ident ht0:ident ht1:ident hInv:ident : tactic => `(tactic| (
  refine sim_bindV (liftBase_eval_congr (qKemDecaps_congr (by simp [qHdr, Expr.eval, ($hx)]))) fun _ => ?_
  refine sim_ite (by simp [nonZero32, eqB, litB, Expr.eval])
    (sim_ret_none (by simp [($hsm)]) $ht0 $ht1 (by simpa using $hInv)) ?_
  refine sim_caseOptV rfl (sim_ret_none (by simp [($hsm)]) $ht0 $ht1 (by simpa using $hInv)) fun _ => ?_
  refine sim_bindV (computePosC_congr rfl (by simp [Expr.eval]) (by simp [qHdr, Expr.eval, ($hx)])
      (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computePosC_congr rfl (by simp [Expr.eval]) (by simp [qHdr, Expr.eval, ($hx)])
      (by simp [Expr.eval])) fun _ => ?_
  refine sim_bindV (computePosC_congr rfl (by simp [Expr.eval]) (by simp [qHdr, Expr.eval, ($hx)])
      (by simp [Expr.eval])) fun _ => ?_))

local macro "accept_opk_post_p4" S:ident b:ident hsm:ident hbSt:ident hbSt2:ident hbStEq:ident hx:ident hBaseInv:ident hcOn:ident hLe:ident hKybEq:ident ht0:ident ht1:ident hB:ident hRoom:ident hInv:ident : tactic => `(tactic| (
  refine sim_letV rfl fun _ => ?_
  exact patchAndFinishAccept_sim $S $b true
    (by simp [($hsm)]) (by simp [($hbSt)]) (by simp [($hbSt2)]) (by simp [($hx)])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ _ => by simp [Expr.eval])
    (fun _ _ => eMap_congr_le (by simp [Expr.eval, ($hbStEq)])
      (by simpa [stOpksList, Expr.eval] using Nat.le_trans ($hBaseInv).opks_le $hcOn) $hLe fun _ => by
        simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, oeUpd, oeOpkSk, oeOpkPk, Expr.eval, v_zero_eval,
            v_eval_cons, ($hx)]
        rfl)
    (fun _ _ => by simp [qKJO, qK, qJ, qO, Expr.eval, ($hbStEq), ($hx)])
    (fun _ _ => by simp [Expr.eval, ($hbStEq)]) (fun _ _ => rfl)
    (fun _ _ => Nat.le_succ_of_le (Nat.le_trans (eMap_length_le _ _ _)
      (by simpa [stOpksList, Expr.eval] using ($hBaseInv).opks_le)))
    (fun _ _ => by simp only [Expr.eval, v_eval_cons, List.length_cons]; exact Nat.add_le_add_right ($hBaseInv).usedO_le 1)
    (fun _ _ => by simpa [stUsedNList, Expr.eval] using Nat.le_succ_of_le ($hBaseInv).usedN_le)
    (fun _ _ => by
      simp only [Expr.eval, v_eval_cons, v_zero_eval]; rw [($hKybEq)]
      exact Nat.le_trans (kyberCheckE_snd_length_le _ _ _)
        (Nat.add_le_add_right (by simpa [stKybList, Expr.eval] using ($hBaseInv).kyb_le) 1))
    $ht0 $ht1 $hB $hRoom (by simpa using $hInv)))

/-- Arm-level simulation and `GdhSimInv` preservation for `acceptOpkGdh2ShadowB` vs `acceptOpkGdh2B`. -/
theorem acceptOpkGdh2ShadowB_sim (S : Setup) (b : QueryBudget)
    {Γ₁a Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₁b Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₁a Δ₁] [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₁b Δ₂] [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (pa₁ : Var Γ₁a params2Ty) (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a accQTy)
    (pa₂ : Var Γ₁b params2Ty) (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy)
    (x₂ : Var Γ₄b accQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hpa : (v pa₁).eval env₁ = (v pa₂).eval env₂)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (acceptOpkGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptOpkGdh2B
        S b.q_total pa₂ sm₂ bSt₂ x₂).eval env₂ ∧
    ∀ r ∈ support
      ((acceptOpkGdh2ShadowB S (keyIndKFuelsOfBudget S b) pa₁ sm₁ bSt₁ fgSh₁ x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  let f := keyIndKFuelsOfBudget S b
  have hcOn : c 0 ≤ f.kOn := by simpa [keyIndSimBounds, f, keyIndKFuelsOfBudget] using hB 0
  have hLe : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have hBaseInv : BaseOnlineLenInv c ((v bSt₁).eval env₁) := by
    have hP : projVal keyIndStateTy (embedVal simTy ((v sm₁).eval env₁)).1 = (v bSt₁).eval env₁ := by
      rw [hbSt]; exact congrArg Prod.fst (projVal_embedVal simTy ((v sm₁).eval env₁))
    exact hP ▸ hInv.online_len
  have hbStEq : (v bSt₁).eval env₁ = (v bSt₂).eval env₂ := by rw [hbSt, hbSt₂, hsm]
  have hPowsLen : ((smPows (v sm₁)).eval env₁).length ≤ f.kOn := by
    simpa [smPows, Expr.eval, embedVal] using hInv.smPows_length_le_kOn hB
  let proj : (Ty.prod keyIndRespTy (.prod simTy fgSessCtrTy)).denote → (Ty.prod keyIndRespTy simTy).denote :=
    fun r => (r.1, r.2.1)
  change proj <$> _ = _ ∧ _
  simp only [acceptOpkGdh2ShadowB, letV_eval]
  unfold acceptOpkGdhCoreShadowB acceptOpkGdh2B; dsimp only
  refine sim_ite ?_ ?_ ?_
  · have hx' : (v x₁).eval (Env.cons ((pa2OpkMode (v pa₁)).eval env₁) env₁) = (v x₂).eval env₂ := by simp [hx]
    exact acceptGuardOk_eval_congr hx' (congrArg some (op_eval_congr _ (congrArg (·.2.2.1) hx')))
  · exact sim_ret_none (by simp [hsm]) ht0 ht1 (by simpa using hInv)
  refine sim_ite (eAny_congr_le (by simp [Expr.eval, hbStEq])
      (by simpa [stUsedOList, Expr.eval] using Nat.le_trans hBaseInv.usedO_le hcOn) hLe fun _ => by
        simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, Expr.eval, v_zero_eval, v_eval_cons, hx]; rfl)
    (sim_ret_none (by simp [hsm]) ht0 ht1 (by simpa using hInv)) ?_
  accept_common_steps S hsm hbStEq hx hBaseInv hcOn hPowsLen hLe ht0 ht1 hInv
  refine sim_caseOptV (eFind_congr_le (by simp [Expr.eval, hbStEq])
      (by simpa [stOpksList, Expr.eval] using Nat.le_trans hBaseInv.opks_le hcOn) hLe fun _ => by
        simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, Expr.eval, v_zero_eval, v_eval_cons, hx]; rfl)
    (sim_ret_none (by simp [hsm]) ht0 ht1 (by simpa using hInv)) fun _ => ?_
  refine sim_ite rfl (sim_ret_none (by simp [hsm]) ht0 ht1 (by simpa using hInv)) ?_
  accept_kyb_dhz_steps hx hbStEq hBaseInv hcOn hLe hKybEq
  refine sim_ite (by simp [pa2OpkMode, Expr.eval, hpa]) ?_ ?_
  · accept_decaps_pos3 hsm hx ht0 ht1 hInv
    refine sim_bindV (computePosC_congr rfl (by simp [Expr.eval]) (by simp [qHdr, Expr.eval, hx])
        (by simp [Expr.eval])) fun _ => ?_
    accept_opk_post_p4 S b hsm hbSt hbSt₂ hbStEq hx hBaseInv hcOn hLe hKybEq ht0 ht1 hB hRoom hInv
  · refine sim_bindV (liftBase_eval_congr (qX25519_congr (by simp [qHdr, Expr.eval, hx]))) fun _ => ?_
    accept_decaps_pos3 hsm hx ht0 ht1 hInv
    refine sim_bindV (mkSecretPosC_congr rfl) fun _ => ?_
    accept_opk_post_p4 S b hsm hbSt hbSt₂ hbStEq hx hBaseInv hcOn hLe hKybEq ht0 ht1 hB hRoom hInv

/-- Arm-level simulation and `GdhSimInv` preservation for `acceptNoOpkGdhShadowB` vs `acceptNoOpkGdhB`. -/
theorem acceptNoOpkGdhShadowB_sim (S : Setup) (b : QueryBudget)
    {Γ₂a Γ₃a Γ₄a Γ₅a Δ₁ Γ₂b Γ₃b Γ₄b Δ₂ : List PT}
    [Ext Γ₂a Δ₁] [Ext Γ₃a Δ₁] [Ext Γ₄a Δ₁] [Ext Γ₅a Δ₁]
    [Ext Γ₂b Δ₂] [Ext Γ₃b Δ₂] [Ext Γ₄b Δ₂]
    (sm₁ : Var Γ₂a simTy) (bSt₁ : Var Γ₃a keyIndStateTy)
    (fgSh₁ : Var Γ₅a fgSessCtrTy) (x₁ : Var Γ₄a accQTy)
    (sm₂ : Var Γ₂b simTy) (bSt₂ : Var Γ₃b keyIndStateTy) (x₂ : Var Γ₄b accQTy)
    (env₁ : Env Δ₁) (env₂ : Env Δ₂)
    (c : Fin 3 → ℕ) (t : KeyIndQuery S)
    (fgShFull : fgShadowAtomicTy.denote)
    (hsm : (v sm₁).eval env₁ = (v sm₂).eval env₂)
    (hbSt : (v bSt₁).eval env₁ = ((v sm₁).eval env₁).1)
    (hbSt₂ : (v bSt₂).eval env₂ = ((v sm₂).eval env₂).1)
    (hx : (v x₁).eval env₁ = (v x₂).eval env₂)
    (ht0 : keyIndSimPred S 0 t = true)
    (ht1 : keyIndSimPred S 1 t = false)
    (hB : ∀ j, c j ≤ keyIndSimBounds b j)
    (hRoom : ∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j)
    (hInv : GdhSimInv S b c
      (embedVal simTy ((v sm₁).eval env₁),
        ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).1,
          ((embedVal fgSessCtrTy ((v fgSh₁).eval env₁)).2, fgShFull.2.2)))) :
    (fun r => (r.1, r.2.1)) <$>
      (acceptNoOpkGdhShadowB S (keyIndKFuelsOfBudget S b) sm₁ bSt₁ fgSh₁ x₁).eval env₁ =
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.acceptNoOpkGdhB
        S b.q_total sm₂ bSt₂ x₂).eval env₂ ∧
    ∀ r ∈ support
      ((acceptNoOpkGdhShadowB S (keyIndKFuelsOfBudget S b) sm₁ bSt₁ fgSh₁ x₁).eval env₁),
      GdhSimInv S b (bumpPred (keyIndSimPred S) c t)
        (embedVal simTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, fgShFull.2.2))) := by
  let f := keyIndKFuelsOfBudget S b
  have hcOn : c 0 ≤ f.kOn := by simpa [keyIndSimBounds, f, keyIndKFuelsOfBudget] using hB 0
  have hLe : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have hBaseInv : BaseOnlineLenInv c ((v bSt₁).eval env₁) := by
    have hP : projVal keyIndStateTy (embedVal simTy ((v sm₁).eval env₁)).1 = (v bSt₁).eval env₁ := by
      rw [hbSt]; exact congrArg Prod.fst (projVal_embedVal simTy ((v sm₁).eval env₁))
    exact hP ▸ hInv.online_len
  have hbStEq : (v bSt₁).eval env₁ = (v bSt₂).eval env₂ := by rw [hbSt, hbSt₂, hsm]
  have hPowsLen : ((smPows (v sm₁)).eval env₁).length ≤ f.kOn := by
    simpa [smPows, Expr.eval, embedVal] using hInv.smPows_length_le_kOn hB
  let proj : (Ty.prod keyIndRespTy (.prod simTy fgSessCtrTy)).denote → (Ty.prod keyIndRespTy simTy).denote :=
    fun r => (r.1, r.2.1)
  change proj <$> _ = _ ∧ _
  unfold acceptNoOpkGdhShadowB acceptNoOpkGdhB; dsimp only
  refine sim_ite ?_ ?_ ?_
  · exact acceptGuardOk_eval_congr hx rfl
  · exact sim_ret_none hsm ht0 ht1 hInv
  refine sim_ite (eAny_congr_le (by simp [Expr.eval, hbStEq])
      (by simpa [stUsedNList, Expr.eval] using Nat.le_trans hBaseInv.usedN_le hcOn) hLe fun _ => by
        simp only [nat3Eq, nat2Eq, natEq, qKJO, qK, qJ, qO, Expr.eval, v_zero_eval, v_eval_cons, hx]; rfl)
    (sim_ret_none hsm ht0 ht1 hInv) ?_
  accept_common_steps S hsm hbStEq hx hBaseInv hcOn hPowsLen hLe ht0 ht1 hInv
  accept_kyb_dhz_steps hx hbStEq hBaseInv hcOn hLe hKybEq
  accept_decaps_pos3 hsm hx ht0 ht1 hInv
  refine sim_letV rfl fun _ => ?_
  exact patchAndFinishAccept_sim S b false
    (by simp [hsm]) (by simp [hbSt]) (by simp [hbSt₂]) (by simp [hx])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ _ => rfl) (fun _ _ => by simp [Expr.eval, hbStEq]) (fun _ _ => by simp [Expr.eval, hbStEq])
    (fun _ _ => by simp [qKJO, qK, qJ, qO, Expr.eval, hbStEq, hx]) (fun _ _ => rfl)
    (fun _ _ => by simpa [stOpksList, Expr.eval] using Nat.le_succ_of_le hBaseInv.opks_le)
    (fun _ _ => by simpa [stUsedOList, Expr.eval] using Nat.le_succ_of_le hBaseInv.usedO_le)
    (fun _ _ => by simp only [Expr.eval, v_eval_cons, List.length_cons]; exact Nat.add_le_add_right hBaseInv.usedN_le 1)
    (fun _ _ => by
      simp only [Expr.eval, v_eval_cons, v_zero_eval, hKybEq]
      exact Nat.le_trans (kyberCheckE_snd_length_le _ _ _)
        (Nat.add_le_add_right (by simpa [stKybList, Expr.eval] using hBaseInv.kyb_le) 1))
    ht0 ht1 hB hRoom (by simpa using hInv)

section SessProgramWrappers

set_option allowUnsafeReducibility true
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.sigAndDdhSpec
  _root_.SignalPqxdh.sigOracleSpec
  _root_.SignalPqxdh.gapDhOracleSpec
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  sigKeyInd1KeyActiveAtomicProg
  fgKeyInd1KeyGapDhActiveAtomicProg
  sigKeyInd1KeyActiveDslProg
  fgKeyInd1KeyGapDhActiveDslProg
  _root_.ReductionDsl.CostedReduction.σ
  Env.get

private theorem sessWrap_simPred_0 {S : Setup} {t : KeyIndQuery S} (hOn : keyIndQueryKind t = 0) :
    keyIndSimPred S 0 t = (true = true) := propext ⟨fun _ => rfl, fun _ => (keyIndSimPred_zero_iff_kind t).mpr hOn⟩

private theorem sessWrap_simPred_1 {S : Setup} {t : KeyIndQuery S} (hOn : keyIndQueryKind t = 0) :
    keyIndSimPred S 1 t = (false = true) := by
  have hNot : ¬ keyIndSimPred S 1 t := by rw [keyIndSimPred_one_iff_kind, hOn]; decide
  exact propext ⟨fun h => False.elim (hNot h), Bool.noConfusion⟩

@[local simp] private theorem sessWrap_liftGdhToSigDdh_unsupported {Γ : List PT} {t : PT}
    (c : C pqGapDhIface Γ t) :
    (liftGdhToSigDdh c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) =
      c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.queries]

@[local simp] private theorem liftGdhComp_unsup_fg {Γ : List PT} {t : PT} (c : C pqGapDhIface Γ t) :
    (liftGdhComp c).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) =
      c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.queries]

@[local simp] private theorem sessWrap_liftBase_queries_loc {Ch : ChallengerOracle}
    (w : (pqChalIface Ch).Tag → ℕ) (ws : (pqChalIface Ch).smp.Samp → ℕ) {Γ : List PT} {τ : PT}
    (c : C pqPrimIface Γ τ) :
    (liftBase (C := Ch) c).queries w ws = Comp.queries (I := pqPrimIface) (fun g => w (.inl g)) (fun s => ws s) c := by
  induction c <;> simp_all [liftBase, Comp.queries]

@[local simp] private theorem sessWrap_comp_rename_queries_loc {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List PT} {t : PT} (c : C I Γ t) (ρ : ∀ {τ},
        Var Γ τ → Var Δ τ), (c.rename ρ).queries w ws = c.queries w ws := by
  intro _ Δ _ c ρ; induction c generalizing Δ <;> simp_all [_root_.ReductionDsl.Comp.rename, Comp.queries]

@[local simp] private theorem renameComp_queries_fg {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List PT} {t : PT} (ρ : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.Ren Γ Δ) (c : C I Γ t),
      (renameComp ρ c).queries w ws = c.queries w ws := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp_all [renameComp, Comp.queries]

@[local simp] private theorem sigChalQ_dsl_unsup_fg (m : ℕ+) {Γ : List PT} (msg : E Γ (B m)) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.sigChalQ_dsl m msg).queries
      tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

@[local simp] private theorem sessWrap_wrapBase2_unsupported {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (c : C pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = c.queries keyIndUnsupportedPrimW (fun _ => 0) := by
  simp [wrapBase2, gPrim, bindV, Comp.queries, tlGapDhKeyInd]

@[local simp] private theorem sessWrap_wrapSim2_unsupported {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty) (c : C pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = c.queries tlGapDhKeyInd.unsupportedW (fun _ => 0) := by
  simp [wrapSim2, bindV, Comp.queries]

private theorem sessWrap_gdhHandle2_unsupported (S : Setup) (K : Nat) :
    (gdhHandle2 S K).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [gdhHandle2, sessWrap_wrapBase2_unsupported, sessWrap_wrapSim2_unsupported, entryMatchesC_unsupported_zero,
    initPrinGdh2B, genSpkGdh2B, genOpkGdh2B, initiateGdh2B, acceptOpkGdh2B, acceptNoOpkGdhB, finishAcceptGdhC,
    corruptB, testB, roParsedC, roRawFallbackC, revealB, registerGdhB, revealSpkB, gPrim,
    chooseInitRandC, chooseRespRandC, lookupSpkSkC, computePosC, mkPairPosC, fgPatchC, findHonestC, honestPeerC,
    checkProvC, koskBundleOkPowsC, koskSenderOkPowsC, computeOptPosInitC, mkSecretPosC, isGameSpkC, isGameOpkC,
    resolveSigPkC, partnerC, findMV, anyMV, sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, caseSumV, Comp.queries]
  simp [sBytes32, sRandom64, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigPkGen, qSigSign, qSigVerify,
    qKemKeyGen, qKemEncaps, qKemDecaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

@[local simp] private theorem callGdhActiveHandle_unsup_fg (S : Setup) (K : Nat) {Δ : List PT}
    (stA : Var Δ gdh1KeyActiveStateTy) (q : Var Δ keyIndQueryTy) :
    (callGdhActiveHandle S K stA q).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  have hGdh := sessWrap_gdhHandle2_unsupported S K
  simp [callGdhActiveHandle, hGdh, letV, bindV, Comp.queries]

private theorem acceptOpkGdh2ShadowB_unsup (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (acceptOpkGdh2ShadowB S f (Δ := Δ) pa sm bSt fgSh x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [acceptOpkGdh2ShadowB, acceptOpkGdhCoreShadowB,
    finishAcceptGdhC, fgPatchShadowC, entryMatchesC_unsupported_zero,
    gPrim, chooseRespRandC, computePosC, mkPairPosC, mkSecretPosC,
    findHonestC, koskSenderOkPowsC, partnerC, findMV,
    sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

private theorem acceptNoOpkGdhShadowB_unsup (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) :
    (acceptNoOpkGdhShadowB S f (Δ := Δ) sm bSt fgSh x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [acceptNoOpkGdhShadowB,
    finishAcceptGdhC, fgPatchShadowC, entryMatchesC_unsupported_zero,
    gPrim, chooseRespRandC, computePosC, mkPairPosC, mkSecretPosC,
    findHonestC, koskSenderOkPowsC, partnerC, findMV,
    sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, Comp.queries]
  simp [sDrKey96, qX25519, qPow8, qIsCanonical, qKemDecaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

private theorem extract1KeyActiveC_unsup (S : Setup) (K : Nat)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    (extract1KeyActiveC S K (Δ := Δ) st bu).queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp only [extract1KeyActiveC, s1Prim, honestPeerC, findHonestC, findMV,
    sessWrap_liftBase_queries_loc, letV, bindV, Comp.queries]
  simp [qSigVerify, qPow8, Comp.queries, tlSigDdhKeyInd, keyIndUnsupportedPrimW]

private theorem initiateGdh2ShadowB_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ initQTy) :
    (initiateGdh2ShadowB S f (Δ := Δ) pa sm bSt fgSh hasOpk x).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  cases hasOpk <;> (
    simp only [initiateGdh2ShadowB, fgPatchShadowC, entryMatchesC_unsupported_zero,
      gPrim, chooseInitRandC, lookupSpkSkC, computePosC, mkPairPosC, mkSecretPosC,
      findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, computeOptPosInitC,
      isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV,
      sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, Comp.queries]
    simp [sBytes32, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigVerify,
      qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW])

private theorem initiateGdhActiveShadowInnerB_unsup (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ]
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₆ fgSessCtrTy) (sendOpkCnt : Var Γ₅ .nat) (x : Var Γ₄ initQTy) :
    (initiateGdhActiveShadowInnerB S f (Δ := Δ) pa sm bSt fgSh sendOpkCnt hasOpk x).queries
      tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  cases hasOpk <;> (
    simp only [initiateGdhActiveShadowInnerB, fgPatchShadowC, entryMatchesC_unsupported_zero,
      gPrim, chooseInitRandC, lookupSpkSkC, computePosC, mkPairPosC, mkSecretPosC,
      findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, computeOptPosInitC,
      isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV,
      sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, Comp.queries]
    simp [sBytes32, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigVerify,
      qKemEncaps, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW])

private theorem gdhHandle2_eval_initiate (S : Setup) (K : Nat) (hasOpk : Bool)
    (pa : params2Ty.denote) (sm : simTy.denote) (q : initQTy.denote) :
    ∃ (Δ Γ₁ Γ₂ Γ₃ Γ₄ : List PT) (_ : Ext Γ₁ Δ) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ)
      (paV : Var Γ₁ params2Ty) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy) (xV : Var Γ₄ initQTy)
      (env : Env Δ),
      ((gdhHandle2 S K).eval (.cons (pa, sm)
        (.cons (match hasOpk with
                | true => .inr (.inr (.inr (.inr (.inl q))))
                | false => .inr (.inr (.inr (.inr (.inr (.inl q)))))) .nil)) =
        ((_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initiateGdh2B S K paV smV bStV hasOpk xV).eval env >>=
          fun r => pure (r.1, (pa, r.2)))) ∧
      (v paV).eval env = pa ∧ (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧ (v xV).eval env = q := by
  cases hasOpk <;> (
    simp only [gdhHandle2, wrapSim2, letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩)

private theorem gdhHandle2_eval_acceptOPK (S : Setup) (K : Nat)
    (pa : params2Ty.denote) (sm : simTy.denote) (q : accQTy.denote) :
    ∃ (Δ Γ₁ Γ₂ Γ₃ Γ₄ : List PT) (_ : Ext Γ₁ Δ) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ)
      (paV : Var Γ₁ params2Ty) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy) (xV : Var Γ₄ accQTy)
      (env : Env Δ),
      ((gdhHandle2 S K).eval (.cons (pa, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))) .nil)) =
        ((acceptOpkGdh2B S K paV smV bStV xV).eval env >>= fun r => pure (r.1, (pa, r.2)))) ∧
      (v paV).eval env = pa ∧ (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧ (v xV).eval env = q := by
  simp only [gdhHandle2, wrapSim2, letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem gdhHandle2_eval_acceptNoOPK (S : Setup) (K : Nat)
    (pa : params2Ty.denote) (sm : simTy.denote) (q : accQTy.denote) :
    ∃ (Δ Γ₂ Γ₃ Γ₄ : List PT) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ)
      (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy) (xV : Var Γ₄ accQTy)
      (env : Env Δ),
      ((gdhHandle2 S K).eval (.cons (pa, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))) .nil)) =
        ((acceptNoOpkGdhB S K smV bStV xV).eval env >>= fun r => pure (r.1, (pa, r.2)))) ∧
      (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧ (v xV).eval env = q := by
  simp only [gdhHandle2, wrapSim2, letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩

private theorem liftGdhToSigDdh_eval_eq {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (env : Env Γ) :
    (liftGdhToSigDdh c).eval env = liftGdhToSign (c.eval env) :=
  liftGdhToSigDdh_eval c env

private theorem sigKindAcceptOpkSessLeg_eval (S : Setup) (f : KeyIndKFuels)
    (tp? : Option Nat) (sm : simTy.denote) (ord : Nat) (pk : (B 32).denote) (sigB : Nat)
    (fgSc : fgSessCtrTy.denote) (q : accQTy.denote) :
    let pa2 : params2Ty.denote := ([], (pk, ([], (none, (false, (none, (none, (false, (none, 1)))))))))
    ∃ (Δ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : List PT) (_ : Ext Γ₁ Δ) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ) (_ : Ext Γ₅ Δ)
      (paV : Var Γ₁ params2Ty) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
      (fgShV : Var Γ₅ fgSessCtrTy) (xV : Var Γ₄ accQTy) (env : Env Δ),
      ((sigKindAcceptOpkSessLeg S f).eval (.cons ((tp?, (sm, (ord, (pk, (sigB, none))))), fgSc) (.cons q .nil)) =
        (liftGdhToSign ((acceptOpkGdh2ShadowB S f paV smV bStV fgShV xV).eval env) >>= fun r =>
          pure (r.1, ((tp?, (r.2.1, (ord, (pk, (sigB, none))))), r.2.2)))) ∧
      (v paV).eval env = pa2 ∧ (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧
      (v fgShV).eval env = fgSc ∧ (v xV).eval env = q := by
  simp only [sigKindAcceptOpkSessLeg, saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, pa2Mk, smBase, litB,
    isSomeE, liftGdhToSigDdh_eval_eq, letV_eval, bindV, Comp.eval, Expr.eval, v, Ext.wk, Env.get,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sigKindAcceptNoOpkSessLeg_eval (S : Setup) (f : KeyIndKFuels)
    (tp? : Option Nat) (sm : simTy.denote) (ord : Nat) (pk : (B 32).denote) (sigB : Nat)
    (fgSc : fgSessCtrTy.denote) (q : accQTy.denote) :
    ∃ (Δ Γ₂ Γ₃ Γ₄ Γ₅ : List PT) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ) (_ : Ext Γ₅ Δ)
      (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
      (fgShV : Var Γ₅ fgSessCtrTy) (xV : Var Γ₄ accQTy) (env : Env Δ),
      ((sigKindAcceptNoOpkSessLeg S f).eval (.cons ((tp?, (sm, (ord, (pk, (sigB, none))))), fgSc) (.cons q .nil)) =
        (liftGdhToSign ((acceptNoOpkGdhShadowB S f smV bStV fgShV xV).eval env) >>= fun r =>
          pure (r.1, ((tp?, (r.2.1, (ord, (pk, (sigB, none))))), r.2.2)))) ∧
      (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧
      (v fgShV).eval env = fgSc ∧ (v xV).eval env = q := by
  simp only [sigKindAcceptNoOpkSessLeg, saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, smBase,
    isSomeE, liftGdhToSigDdh_eval_eq, letV_eval, bindV, Comp.eval, Expr.eval, v, Ext.wk, Env.get,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem gdhKindAcceptOpkSessLeg_eval (S : Setup) (f : KeyIndKFuels)
    (pa : paramsTy.denote) (sm : simTy.denote) (sigB : Nat) (rp? : Option Nat) (cnt : Nat)
    (fgSc : fgSessCtrTy.denote) (q : accQTy.denote) :
    let pa2 : params2Ty.denote :=
      (pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, 1)))))))))
    ∃ (Δ Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ : List PT) (_ : Ext Γ₁ Δ) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ) (_ : Ext Γ₅ Δ)
      (paV : Var Γ₁ params2Ty) (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
      (fgShV : Var Γ₅ fgSessCtrTy) (xV : Var Γ₄ accQTy) (env : Env Δ),
      ((gdhKindAcceptOpkSessLeg S f).eval (.cons ((((pa, sm), sigB), rp?, cnt), fgSc) (.cons q .nil)) =
        (liftGdhToSign ((acceptOpkGdh2ShadowB S f paV smV bStV fgShV xV).eval env) >>= fun res =>
          pure (res.1, ((((pa, res.2.1), sigB), rp?, cnt), res.2.2)))) ∧
      (v paV).eval env = pa2 ∧ (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧
      (v fgShV).eval env = fgSc ∧ (v xV).eval env = q := by
  simp only [gdhKindAcceptOpkSessLeg, liftGdhComp_eval, pa2Mk, paU, paV, paUp, paOpkMode, smBase,
    letV, bindV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem gdhKindAcceptNoOpkSessLeg_eval (S : Setup) (f : KeyIndKFuels)
    (pa : paramsTy.denote) (sm : simTy.denote) (sigB : Nat) (rp? : Option Nat) (cnt : Nat)
    (fgSc : fgSessCtrTy.denote) (q : accQTy.denote) :
    ∃ (Δ Γ₂ Γ₃ Γ₄ Γ₅ : List PT) (_ : Ext Γ₂ Δ) (_ : Ext Γ₃ Δ) (_ : Ext Γ₄ Δ) (_ : Ext Γ₅ Δ)
      (smV : Var Γ₂ simTy) (bStV : Var Γ₃ keyIndStateTy)
      (fgShV : Var Γ₅ fgSessCtrTy) (xV : Var Γ₄ accQTy) (env : Env Δ),
      ((gdhKindAcceptNoOpkSessLeg S f).eval (.cons ((((pa, sm), sigB), rp?, cnt), fgSc) (.cons q .nil)) =
        (liftGdhToSign ((acceptNoOpkGdhShadowB S f smV bStV fgShV xV).eval env) >>= fun res =>
          pure (res.1, ((((pa, res.2.1), sigB), rp?, cnt), res.2.2)))) ∧
      (v smV).eval env = sm ∧ (v bStV).eval env = sm.1 ∧
      (v fgShV).eval env = fgSc ∧ (v xV).eval env = q := by
  simp only [gdhKindAcceptNoOpkSessLeg, liftGdhComp_eval, smBase,
    letV, bindV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem sig1KeyActiveHandleC_eval_acceptOPK (S : Setup) (K : Nat)
    (tp? : Option Nat) (sm : simTy.denote) (ord : Nat) (pk : (B 32).denote) (sigB : Nat)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    let pa2 : params2Ty.denote := ([], (pk, ([], (none, (false, (none, (none, (false, (none, 1)))))))))
    (sig1KeyActiveHandleC S K).eval
      (.cons (tp?, (sm, (ord, (pk, (sigB, none))))) (.cons ((keyIndCodec S).qenc (.acceptOPK k j o hdr)) .nil)) =
      liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k.val, (j.val, (o.val, hdrV hdr)))))))))) .nil))) >>=
        fun r => pure (r.1, (tp?, (r.2.2, (ord, (pk, (sigB, none)))))) := by
  simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, keyIndCodec, keyIndQenc,
    Comp.rename_eval, _root_.ReductionDsl.Env.ofRename, renamePair,
    saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, pa2Mk, litB, isSomeE, liftGdhToSigDdh_eval,
    letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, Bool.false_eq_true, ↓reduceIte,
    pure_bind]
  rfl

private theorem sig1KeyActiveHandleC_eval_acceptNoOPK (S : Setup) (K : Nat)
    (tp? : Option Nat) (sm : simTy.denote) (ord : Nat) (pk : (B 32).denote) (sigB : Nat)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    let pa2 : params2Ty.denote := ([], (pk, ([], (none, (false, (none, (none, (false, (none, 1)))))))))
    (sig1KeyActiveHandleC S K).eval
      (.cons (tp?, (sm, (ord, (pk, (sigB, none))))) (.cons ((keyIndCodec S).qenc (.acceptNoOPK k j l hdr)) .nil)) =
      liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k.val, (j.val, (l.val, hdrV hdr))))))))))) .nil))) >>=
        fun r => pure (r.1, (tp?, (r.2.2, (ord, (pk, (sigB, none)))))) := by
  simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, keyIndCodec, keyIndQenc,
    Comp.rename_eval, _root_.ReductionDsl.Env.ofRename, renamePair,
    saInner, saTP, s1Forgery, s1Pk, s1Fg, s1Upd, pa2Mk, litB, isSomeE, liftGdhToSigDdh_eval,
    letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, Bool.false_eq_true, ↓reduceIte,
    pure_bind]
  rfl

private theorem gdh1KeyActiveHandle_eval_acceptOPK (S : Setup) (K : Nat)
    (pa : paramsTy.denote) (sm : simTy.denote) (sigB : Nat) (rp? : Option Nat) (cnt : Nat)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    let pa2 : params2Ty.denote :=
      (pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, 1)))))))))
    (gdh1KeyActiveHandle S K).eval
      (.cons (((pa, sm), sigB), rp?, cnt) (.cons ((keyIndCodec S).qenc (.acceptOPK k j o hdr)) .nil)) =
      liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k.val, (j.val, (o.val, hdrV hdr)))))))))) .nil))) >>=
        fun res => pure (res.1, (((pa, res.2.2), sigB), rp?, cnt)) := by
  simp only [gdh1KeyActiveHandle, callGdhActiveHandle, keyIndCodec, keyIndQenc,
    renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, pa2Mk, paU, paV, paUp, paOpkMode,
    letV, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind]

private theorem gdh1KeyActiveHandle_eval_acceptNoOPK (S : Setup) (K : Nat)
    (pa : paramsTy.denote) (sm : simTy.denote) (sigB : Nat) (rp? : Option Nat) (cnt : Nat)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr) :
    let pa2 : params2Ty.denote :=
      (pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, 1)))))))))
    (gdh1KeyActiveHandle S K).eval
      (.cons (((pa, sm), sigB), rp?, cnt) (.cons ((keyIndCodec S).qenc (.acceptNoOPK k j l hdr)) .nil)) =
      liftGdhToSign ((gdhHandle2 S K).eval (.cons (pa2, sm)
        (.cons (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (k.val, (j.val, (l.val, hdrV hdr))))))))))) .nil))) >>=
        fun res => pure (res.1, (((pa, res.2.2), sigB), rp?, cnt)) := by
  simp only [gdh1KeyActiveHandle, callGdhActiveHandle, keyIndCodec, keyIndQenc,
    renameComp_eval, pullEnv_twoVarRen, liftGdhComp_eval, pa2Mk, paU, paV, paUp, paOpkMode,
    letV, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get, pure_bind]

set_option hygiene false in
local macro "close_sig_unsup" : tactic => `(tactic| (
  simp only [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkB,
    sig1KeyActiveInitiateCheckC, gdh1KeyActiveHandle, callGdhActiveHandle_unsup_fg,
    initPrin1KeyActiveGdhB, genSpk1KeyActiveGdhB, genSpkGdhActiveB, genOpkActiveGdhB,
    initiateActiveGdhB, initiateGdhActiveInnerB,
    sigKindInitiateSessLeg, sigKindAcceptOpkSessLeg, sigKindAcceptNoOpkSessLeg,
    gdhKindInitiateSessLeg, gdhKindAcceptOpkSessLeg, gdhKindAcceptNoOpkSessLeg,
    extract1KeyActiveC_unsup, initiateGdh2ShadowB_unsup, initiateGdhActiveShadowInnerB_unsup,
    acceptOpkGdh2ShadowB_unsup, acceptNoOpkGdhShadowB_unsup,
    finishAcceptGdhC, fgPatchShadowC, fgPatchC, entryMatchesC_unsupported_zero,
    sessWrap_liftGdhToSigDdh_unsupported, liftGdhComp_unsup_fg, sigChalQ_dsl_unsup_fg,
    sessWrap_comp_rename_queries_loc, sessWrap_gdhHandle2_unsupported,
    s1Prim, gPrim, chooseInitRandC, chooseRespRandC, lookupSpkSkC, computePosC, mkPairPosC, mkSecretPosC,
    findHonestC, honestPeerC, checkProvC, koskBundleOkPowsC, koskSenderOkPowsC, computeOptPosInitC,
    isGameSpkC, isGameOpkC, resolveSigPkC, partnerC, findMV, anyMV,
    sessWrap_liftBase_queries_loc, letV, bindV, caseOptV, caseSumV, Comp.queries]
  all_goals simp [sBytes32, sRandom64, sDrKey96, qX25519, qX25519Base, qPow8, qIsCanonical, qSigSign, qSigVerify,
    qKemKeyGen, qKemEncaps, qKemDecaps, qSigDdhSign, Comp.queries, tlSigDdhKeyInd, tlGapDhKeyInd, keyIndUnsupportedPrimW]))

private theorem sessWrap_liftSigDdhSessArm_eval (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
        (embedTy qPayTy))
    (arm : C pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (hUnsup : arm.queries tlSigDdhKeyInd.unsupportedW (fun _ => 0) = 0)
    (payA : PayAtomic.denote) (stL : stTy.denote) (fgSc : fgSessCtrTy.denote) (sh : fgShadowAtomicTy.denote)
    (hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc) (qEnc : (pqKeyIndCodec S).Q.denote) (payLeg : qPayTy.denote)
    (hPay : payE.eval (.cons payA (.cons (embedVal stTy stL, sh) (.cons qEnc .nil))) = embedVal qPayTy payLeg) :
    (liftSigDdhSessArm S payE arm).eval (.cons payA (.cons (embedVal stTy stL, sh) (.cons qEnc .nil))) =
      (fun r => (embedVal keyIndRespTy r.1, (embedVal stTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        arm.eval (.cons (stL, fgSc) (.cons payLeg .nil)) := by
  simp only [liftSigDdhSessArm, Comp.eval, runAt2_eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, hSc, hPay]
  change (do let r ← (mapComp tlSigDdhKeyInd arm).eval (embedEnv (.cons (stL, fgSc) (.cons payLeg .nil)))
             pure (r.1, (r.2.1, (r.2.2.1, (r.2.2.2, sh.2.2))))) = _
  rw [mapComp_eval tlSigDdhKeyInd arm hUnsup, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [bind_assoc, pure_bind, Function.comp_def]; rfl

private theorem sessWrap_initPay_eval {N_s : ℕ} (S : Setup) {σ' : Ty pqAtomicSig}
    (u : Fin S.N_id) (i : Fin N_s) (bu : _root_.SignalPqxdh.PreKeyBundleInput) (s : σ'.denote) (qEnc :
        (pqKeyIndCodec S).Q.denote) :
    (initPayToNatE N_s S (Γ := [_, σ', (pqKeyIndCodec S).Q]) .v0).eval
        (.cons (u, (i, _root_.ReductionDsl.bundleV bu)) (.cons s (.cons qEnc .nil))) =
      embedVal initQTy (u.val, (i.val, bundleV bu)) := by
  rcases bu with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl

private theorem sessWrap_accPay_eval {N_o : ℕ} (S : Setup) {σ' : Ty pqAtomicSig}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin N_o) (hdr : _root_.SignalPqxdh.HandshakeHdr)
    (s : σ'.denote) (qEnc : (pqKeyIndCodec S).Q.denote) :
    (accPayToNatE N_o S (Γ := [_, σ', (pqKeyIndCodec S).Q]) .v0).eval
        (.cons (k, (j, (o, _root_.ReductionDsl.hdrV hdr))) (.cons s (.cons qEnc .nil))) =
      embedVal accQTy (k.val, (j.val, (o.val, hdrV hdr))) := by
  rcases hdr with ⟨_, _, _, _ | _, _, _⟩ <;> rfl

private def sessWrap_fixSigLeg (S : Setup) (b : QueryBudget) (st : sig1KeyActiveStTy.denote) : sig1KeyActiveStTy.denote :=
  (st.1, (st.2.1, (fixSent S b st.2.2.1, st.2.2.2)))

private def fixParamsLeg_fg (S : Setup) (b : QueryBudget) (pa : paramsTy.denote) : paramsTy.denote :=
  let (u, (vPk, (up, (prinFlag, (prinIdx, (dhFlag, (ephIdx, (spkIdx, (opkMode, (opkIdx, mode)))))))))) := pa
  (u, (vPk, (up, (prinFlag, (fixSent S b prinIdx,
    (dhFlag, (fixSent S b ephIdx, (fixSent S b spkIdx, (opkMode, (fixSent S b opkIdx, mode))))))))))

private def fixGdhLeg_fg (S : Setup) (b : QueryBudget) (stA : gdh1KeyActiveStateTy.denote) : gdh1KeyActiveStateTy.denote :=
  (((fixParamsLeg_fg S b stA.1.1.1, stA.1.1.2), stA.1.2), stA.2)

private theorem liftGdh_bind_sim_fg {α β γ δ : Type}
    {m₁ : OracleComp GdhSimSpec α} {m₂ : OracleComp GdhSimSpec β}
    (proj : α → β) {k₁ : α → γ} {k₁' : α → δ} {k₂ : β → δ} {Q : γ → Prop} {R : α → Prop}
    (hSim : proj <$> m₁ = m₂ ∧ ∀ r ∈ support m₁, R r)
    (hk : ∀ r, k₁' r = k₂ (proj r)) (hQR : ∀ r, R r → Q (k₁ r)) :
    (liftGdhToSign m₁ >>= fun r => pure (k₁' r)) = (liftGdhToSign m₂ >>= fun b => pure (k₂ b)) ∧
    ∀ p ∈ support (liftGdhToSign m₁ >>= fun r => pure (k₁ r)), Q p := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h1 := congrArg liftGdhToSign hSim.1
    rw [liftGdhToSign_map, map_eq_bind_pure_comp] at h1
    rw [← h1, bind_assoc]; simp only [Function.comp_def, pure_bind, hk]
  · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
    rcases hp with ⟨r, hr, rfl⟩; exact hQR r (hSim.2 r (mem_support_liftGdhToSign hr))

private theorem bind_sim_sig {ι : Type} {T : OracleSpec ι} {α γ δ : Type}
    {m₁ m₂ : OracleComp T α} {k₁ : α → OracleComp T γ} {k₁' : α → OracleComp T δ}
    {k₂ : α → OracleComp T δ} {Q : γ → Prop}
    (hm : m₁ = m₂) (hk : ∀ a, k₁' a = k₂ a ∧ ∀ y ∈ support (k₁ a), Q y) :
    (m₁ >>= k₁') = (m₂ >>= k₂) ∧ ∀ y ∈ support (m₁ >>= k₁), Q y := by
  refine ⟨by rw [hm]; exact congrArg (m₂ >>= ·) (funext fun a => (hk a).1), fun y hy => ?_⟩
  rw [mem_support_bind_iff] at hy; rcases hy with ⟨a, _, hya⟩; exact (hk a).2 y hya

private theorem sigStep_split (S : Setup) (b : QueryBudget) {qPayTy : PT}
    (t : KeyIndQuery S) (pay : qPayTy.denote) (hOn : keyIndQueryKind t = 0)
    (legC : C pqSigAndDdhIface [.prod sig1KeyActiveStTy fgSessCtrTy, qPayTy]
      (.prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)))
    (hLhs : ∀ stL fgSc sh, (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc →
      (sig1KeyKindHandleC S b).eval (.cons (embedVal sig1KeyActiveStTy stL, sh) (.cons
          ((pqKeyIndCodec S).qenc t) .nil)) =
      (fun r => (embedVal keyIndRespTy r.1, (embedVal sig1KeyActiveStTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        legC.eval (.cons (stL, fgSc) (.cons pay .nil)))
    (hLegSome : ∀ tp? sm ord pk sigB fgVal fgSc,
      legC.eval (.cons ((tp?, sm, ord, pk, sigB, some fgVal), fgSc) (.cons pay .nil)) =
        pure (((rNone : E [] keyIndRespTy).eval .nil), ((tp?, sm, ord, pk, sigB, some fgVal), fgSc)))
    (hNone : ∀ c tp? sm ord pk sigB fgSc sh, (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc →
      (∀ j, c j ≤ keyIndSimBounds b j) → (∀ j, keyIndSimPred S j t → c j + 1 ≤ keyIndSimBounds b j) →
      Sig1KeyActiveSimInv S b c (embedVal sig1KeyActiveStTy (tp?, (sm, (ord, (pk, (sigB, none))))), sh) →
      let outK := (fun r => (embedVal keyIndRespTy r.1, (embedVal sig1KeyActiveStTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        legC.eval (.cons ((tp?, (sm, (ord, (pk, (sigB, none))))), fgSc) (.cons pay .nil))
      Prod.map id (forgetSig1KeyActiveK S b) <$> outK =
        embedVal S1ARS <$> (sig1KeyActiveHandleC S b.q_total).eval
          (.cons (sessWrap_fixSigLeg S b (tp?, (sm, (ord, (pk, (sigB, none)))))) (.cons
              ((keyIndCodec S).qenc t) .nil)) ∧
      ∀ y ∈ support outK, Sig1KeyActiveSimInv S b (bumpPred (keyIndSimPred S) c t) y.2) :
    KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle t := by
  intro c ⟨stA, sh⟩ hB hRoom hInv
  set stL := projVal sig1KeyActiveStTy stA
  set fgSc := projVal fgSessCtrTy (sh.1, sh.2.1)
  have hStA : stA = embedVal sig1KeyActiveStTy stL := (embedVal_projVal sig1KeyActiveStTy stA).symm
  have hSc : (sh.1, sh.2.1) = embedVal fgSessCtrTy fgSc := (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm
  rw [hStA] at hInv ⊢
  have hOldE : (sigKeyInd1KeyActiveAtomicProg S b).handle.eval
      (.cons (forgetSig1KeyActiveK S b (embedVal sig1KeyActiveStTy stL, sh)) (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      embedVal S1ARS <$> (sig1KeyActiveHandleC S b.q_total).eval
        (.cons (sessWrap_fixSigLeg S b stL) (.cons ((keyIndCodec S).qenc t) .nil)) :=
    liftKeyIndHandle_eval tlSigDdhKeyInd S (sigKeyInd1KeyActiveDslProg S b).handle
      (by change (sig1KeyActiveHandleC S b.q_total).queries _ _ = 0; close_sig_unsup) (sessWrap_fixSigLeg S b stL) t
  rw [hLhs stL fgSc sh hSc, hOldE]
  rcases stL with ⟨tp?, sm, ord, pk, sigB, _ | fgVal⟩
  · exact hNone c tp? sm ord pk sigB fgSc sh hSc hB hRoom hInv
  · rw [hLegSome]
    have hLegOld : (sig1KeyActiveHandleC S b.q_total).eval
        (.cons (sessWrap_fixSigLeg S b (tp?, sm, ord, pk, sigB, some fgVal)) (.cons ((keyIndCodec S).qenc t) .nil)) =
        pure (((rNone : E [] keyIndRespTy).eval .nil), sessWrap_fixSigLeg S b (tp?, sm, ord, pk, sigB, some fgVal)) :=
          by
      simp [sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sessWrap_fixSigLeg,
        saInner, s1Forgery, isSomeE, rNone, bindV, caseSumV, Comp.eval, Expr.eval, v]
    rw [hLegOld]; simp only [map_pure, Prod.map_apply, ← hSc]
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact GdhSimInv_bump_online (sessWrap_simPred_0 hOn) (sessWrap_simPred_1 hOn) hInv

set_option hygiene false in
local macro "prove_sig_initiate" hasOpk:ident ctor:ident : tactic => `(tactic| (
  intro u i bu
  refine sigStep_split S b (.$ctor u i bu) (u.val, (i.val, bundleV bu)) rfl
    (sigKindInitiateSessLeg S (keyIndKFuelsOfBudget S b) $hasOpk)
    (fun stL fgSc sh hSc => by
      unfold sig1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
      exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ stL fgSc sh hSc _ _ (sessWrap_initPay_eval S u i bu _ _))
    (fun _ _ _ _ _ _ _ => by simp [sigKindInitiateSessLeg, saInner, s1Forgery, isSomeE, rNone, letV_eval, Comp.eval, Expr.eval, v])
    (fun c tp? sm ord pk sigB fgSc sh hSc hB hRoom hInv => ?_)
  dsimp only
  simp only [sigKindInitiateSessLeg, sig1KeyActiveHandleC, sig1KeyActivePreDispatchC, sig1KeyActiveInitiateCheckC,
    sessWrap_fixSigLeg, keyIndCodec, keyIndQenc, saInner, saTP, s1Forgery, s1Upd, isSomeE, eCaseOpt,
    letV_eval, bindV, caseSumV, Comp.eval, Expr.eval, v, Ext.wk, Env.get,
    Bool.false_eq_true, ↓reduceIte, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  refine bind_sim_sig (extract1KeyActiveC_sim S _ _ _ _ _ _ rfl rfl rfl rfl rfl
    (congrArg Prod.fst (projVal_embedVal simTy sm) ▸ hInv.online_len) (hB 0) (Nat.min_le_right _ _)) fun fg => ?_
  cases fg with
  | some fgVal =>
    simp only [↓reduceIte, pure_bind, Function.comp_apply]
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy
    change GdhSimInv S b (bumpPred (keyIndSimPred S) c (.$ctor u i bu))
      (embedVal simTy sm, ((embedVal fgSessCtrTy fgSc).1, ((embedVal fgSessCtrTy fgSc).2, sh.2.2)))
    rw [(congrArg Prod.fst hSc).symm, (congrArg Prod.snd hSc).symm]
    exact GdhSimInv_bump_online (sessWrap_simPred_0 rfl) (sessWrap_simPred_1 rfl) hInv
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, Comp.rename_eval, _root_.ReductionDsl.Env.ofRename,
      renamePair, saInner, saTP, s1Pk, s1Fg, s1Upd, pa2Mk, smBase,
      litB, sessWrap_fixSigLeg, liftGdhToSigDdh_eval, letV_eval, bindV, Comp.eval, Expr.eval, v,
      Ext.wk, Env.get, embedGdhSigDdh_bind, embedGdhSigDdh_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
    obtain ⟨_, _, _, _, _, _, _, _, _, pa₂, sm₂, bSt₂, x₂, env₂, hGdh, hpa₂, hsm₂, hbSt₂, hx₂⟩ :=
      gdhHandle2_eval_initiate S b.q_total $hasOpk _ sm (u.val, (i.val, bundleV bu))
    rw [hGdh]
    simp only [embedGdhSigDdh_bind, embedGdhSigDdh_pure, pure_bind, Function.comp_apply, bind_assoc]
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1)) ?_ (fun _ => rfl) (fun _ h => h)
    exact initiateGdh2ShadowB_sim S b $hasOpk _ _ _ _ _ pa₂ sm₂ bSt₂ x₂ _ env₂ c (.$ctor u i bu) sh
      hpa₂.symm hsm₂.symm rfl (hbSt₂.trans (congrArg Prod.fst hsm₂.symm)) hx₂.symm (sessWrap_simPred_0 rfl) (sessWrap_simPred_1 rfl) hB hRoom
      (by change GdhSimInv S b c (embedVal simTy sm, ((embedVal fgSessCtrTy fgSc).1, ((embedVal fgSessCtrTy fgSc).2, sh.2.2)))
          rw [(congrArg Prod.fst hSc).symm, (congrArg Prod.snd hSc).symm]; exact hInv)))

/-- `.initiateOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_initiateOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.initiateOPK u i bu) := by
  prove_sig_initiate true initiateOPK

/-- `.initiateNoOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_initiateNoOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.initiateNoOPK u i bu) := by
  prove_sig_initiate false initiateNoOPK

/-- `.acceptOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_acceptOPK (S : Setup) (b : QueryBudget) :
    ∀ k j o hdr, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.acceptOPK k j o hdr) := by
  intro k j o hdr
  refine sigStep_split S b (.acceptOPK k j o hdr) (k.val, (j.val, (o.val, hdrV hdr))) rfl
    (sigKindAcceptOpkSessLeg S (keyIndKFuelsOfBudget S b))
    (fun stL fgSc sh hSc => by
      unfold sig1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
      exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ stL fgSc sh hSc _ _ (sessWrap_accPay_eval S k j o hdr _ _))
    (fun _ _ _ _ _ _ _ => by simp [sigKindAcceptOpkSessLeg, saInner, s1Forgery, isSomeE, rNone, letV_eval, Comp.eval, Expr.eval, v])
    (fun c tp? sm ord pk sigB fgSc sh hSc hB hRoom hInv => ?_)
  dsimp only [sessWrap_fixSigLeg]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pa₁, sm₁, bSt₁, fgSh₁, x₁, env₁, hLeg, hpa₁, hsm₁, hbSt₁, hfg₁, hx₁⟩ :=
    sigKindAcceptOpkSessLeg_eval S (keyIndKFuelsOfBudget S b) tp? sm ord pk sigB fgSc (k.val, (j.val, (o.val, hdrV hdr)))
  obtain ⟨_, _, _, _, _, _, _, _, _, pa₂, sm₂, bSt₂, x₂, env₂, hGdh, hpa₂, hsm₂, hbSt₂, hx₂⟩ :=
    gdhHandle2_eval_acceptOPK S b.q_total _ sm (k.val, (j.val, (o.val, hdrV hdr)))
  rw [hLeg, sig1KeyActiveHandleC_eval_acceptOPK, hGdh]
  simp only [liftGdhToSign_bind, liftGdhToSign_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  with_reducible
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c (.acceptOPK k j o hdr))
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))
      ?_ ?_ ?_
  · exact acceptOpkGdh2ShadowB_sim S b pa₁ sm₁ bSt₁ fgSh₁ x₁ pa₂ sm₂ bSt₂ x₂ env₁ env₂ c (.acceptOPK k j o hdr) sh
      (hpa₁.trans hpa₂.symm) (hsm₁.trans hsm₂.symm) (hbSt₁.trans (congrArg Prod.fst hsm₁.symm))
      (hbSt₂.trans (congrArg Prod.fst hsm₂.symm)) (hx₁.trans hx₂.symm)
      (sessWrap_simPred_0 rfl) (sessWrap_simPred_1 rfl) hB hRoom
      (by rw [hsm₁, hfg₁, (congrArg Prod.fst hSc).symm, (congrArg Prod.snd hSc).symm]; exact hInv)
  · intro _; rfl
  · intro _ h; exact h

/-- `.acceptNoOPK` step simulation for active 1-key `sigKeyInd1KeyKindAtomicProg`. -/
theorem sigKeyInd1KeyKindAtomicProg_hStep_acceptNoOPK (S : Setup) (b : QueryBudget) :
    ∀ k j l hdr, KeyIndStepSim S b (forgetSig1KeyActiveK S b) (Sig1KeyActiveSimInv S b)
      (sig1KeyKindHandleC S b) (sigKeyInd1KeyActiveAtomicProg S b).handle
      (.acceptNoOPK k j l hdr) := by
  intro k j l hdr
  refine sigStep_split S b (.acceptNoOPK k j l hdr) (k.val, (j.val, (l.val, hdrV hdr))) rfl
    (sigKindAcceptNoOpkSessLeg S (keyIndKFuelsOfBudget S b))
    (fun stL fgSc sh hSc => by
      unfold sig1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
      exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ stL fgSc sh hSc _ _ (sessWrap_accPay_eval S k j l hdr _ _))
    (fun _ _ _ _ _ _ _ => by simp [sigKindAcceptNoOpkSessLeg, saInner, s1Forgery, isSomeE, rNone, letV_eval, Comp.eval, Expr.eval, v])
    (fun c tp? sm ord pk sigB fgSc sh hSc hB hRoom hInv => ?_)
  dsimp only [sessWrap_fixSigLeg]
  obtain ⟨_, _, _, _, _, _, _, _, _, sm₁, bSt₁, fgSh₁, x₁, env₁, hLeg, hsm₁, hbSt₁, hfg₁, hx₁⟩ :=
    sigKindAcceptNoOpkSessLeg_eval S (keyIndKFuelsOfBudget S b) tp? sm ord pk sigB fgSc (k.val, (j.val, (l.val, hdrV hdr)))
  obtain ⟨_, _, _, _, _, _, _, sm₂, bSt₂, x₂, env₂, hGdh, hsm₂, hbSt₂, hx₂⟩ :=
    gdhHandle2_eval_acceptNoOPK S b.q_total _ sm (k.val, (j.val, (l.val, hdrV hdr)))
  rw [hLeg, sig1KeyActiveHandleC_eval_acceptNoOPK, hGdh]
  simp only [liftGdhToSign_bind, liftGdhToSign_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  with_reducible
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c (.acceptNoOPK k j l hdr))
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))
      ?_ ?_ ?_
  · exact acceptNoOpkGdhShadowB_sim S b sm₁ bSt₁ fgSh₁ x₁ sm₂ bSt₂ x₂ env₁ env₂ c (.acceptNoOPK k j l hdr) sh
      (hsm₁.trans hsm₂.symm) (hbSt₁.trans (congrArg Prod.fst hsm₁.symm))
      (hbSt₂.trans (congrArg Prod.fst hsm₂.symm)) (hx₁.trans hx₂.symm)
      (sessWrap_simPred_0 rfl) (sessWrap_simPred_1 rfl) hB hRoom
      (by rw [hsm₁, hfg₁, (congrArg Prod.fst hSc).symm, (congrArg Prod.snd hSc).symm]; exact hInv)
  · intro _; rfl
  · intro _ h; exact h

private theorem gdhActiveAtomic_handle_eval_fg (S : Setup) (b : QueryBudget)
    (stA : gdh1KeyActiveStateTy.denote) (t : KeyIndQuery S) :
    (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle.eval
        (.cons (embedVal gdh1KeyActiveStateTy stA : (fgKeyInd1KeyGapDhActiveAtomicProg S b).σ.denote)
          (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      embedVal (.prod keyIndRespTy gdh1KeyActiveStateTy) <$>
        (gdh1KeyActiveHandle S b.q_total).eval (.cons stA (.cons ((keyIndCodec S).qenc t) .nil)) :=
  liftKeyIndHandle_eval tlSigDdhKeyInd S (fgKeyInd1KeyGapDhActiveDslProg S b).handle
    (by change (gdh1KeyActiveHandle S b.q_total).queries _ _ = 0; close_sig_unsup) stA t

set_option hygiene false in
local macro "gdh_step_setup" t:term "," legC:term "," payE:term : tactic => `(tactic| (
  intro c ⟨stA, sh⟩ hB hRoom hInv
  set stL := projVal gdh1KeyActiveStateTy stA
  have hStA : stA = embedVal gdh1KeyActiveStateTy stL := (embedVal_projVal gdh1KeyActiveStateTy stA).symm
  rw [hStA] at hInv ⊢
  rcases stL with ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩
  have hK : (gdh1KeyKindHandleC S b).eval
      (.cons (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), rp?, cnt), sh) (.cons
          ((pqKeyIndCodec S).qenc $t) .nil)) =
      (fun r => (embedVal keyIndRespTy r.1, (embedVal gdh1KeyActiveStateTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        ($legC).eval (.cons ((((pa, sm), sigB), rp?, cnt), projVal fgSessCtrTy (sh.1, sh.2.1)) (.cons $payE .nil)) := by
    unfold gdh1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
    exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ _ (projVal fgSessCtrTy (sh.1, sh.2.1)) sh
      (embedVal_projVal fgSessCtrTy (sh.1,
          sh.2.1)).symm _ _ (by first | exact sessWrap_initPay_eval S _ _ _ _ _ | exact sessWrap_accPay_eval S _ _ _ _ _ _)
  have hFgSc : embedVal fgSessCtrTy (projVal fgSessCtrTy (sh.1, sh.2.1)) = (sh.1, sh.2.1) :=
    embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)
  have hFgForg : forgetGdh1KeyActiveK S b (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), rp?, cnt), sh) =
      embedVal gdh1KeyActiveStateTy (fixGdhLeg_fg S b (((pa, sm), sigB), rp?, cnt)) := rfl
  rw [hK, hFgForg, gdhActiveAtomic_handle_eval_fg]))

set_option hygiene false in
local macro "prove_gdh_initiate" hasOpk:ident ctor:ident : tactic => `(tactic| (
  intro u i bu
  gdh_step_setup ($ctor u i bu), (gdhKindInitiateSessLeg S (keyIndKFuelsOfBudget S b) $hasOpk), (u.val, (i.val,
      bundleV bu))
  have hFixPa : embedVal paramsTy (fixParamsLeg_fg S b pa) = fixParamsSent S b (embedVal paramsTy pa) := by
    rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl
  simp only [gdhKindInitiateSessLeg, gdh1KeyActiveHandle, initiateActiveGdhB, fixGdhLeg_fg,
    keyIndCodec, keyIndQenc, letV, bindV, caseSumV, Comp.eval, liftGdhComp_eval, Expr.eval, v,
    Ext.wk, Env.get, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  apply liftGdh_bind_sim_fg (fun r => (r.1, (r.2.1.1, r.2.2)))
  · exact initiateGdhActiveShadowInnerB_sim S b $hasOpk _ _ _ _ _ _ _ _ _ _ _ _ _ c ($ctor u i bu) sh
      hFixPa rfl rfl rfl rfl hInv.sendOpkCnt_le rfl (sessWrap_simPred_0 rfl) (sessWrap_simPred_1 rfl) hB hRoom
      (by simp only [Expr.eval, v, Ext.wk, Env.get, hFgSc]; exact hInv.sim_inv)
  · intro _; rfl
  · intro _ h; exact ⟨h.1, h.2⟩))

/-- `.initiateOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_initiateOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.initiateOPK u i bu) := by
  prove_gdh_initiate true KeyIndQuery.initiateOPK

/-- `.initiateNoOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_initiateNoOPK (S : Setup) (b : QueryBudget) :
    ∀ u i bu, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.initiateNoOPK u i bu) := by
  prove_gdh_initiate false KeyIndQuery.initiateNoOPK

private theorem gdh1KeyKindHandleC_eval_acceptOPK (S : Setup) (b : QueryBudget)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr)
    (stL : gdh1KeyActiveStateTy.denote) (sh : fgShadowAtomicTy.denote) :
    (gdh1KeyKindHandleC S b).eval
      (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons
          ((pqKeyIndCodec S).qenc (.acceptOPK k j o hdr)) .nil)) =
      (fun r => (embedVal keyIndRespTy r.1, (embedVal gdh1KeyActiveStateTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        (gdhKindAcceptOpkSessLeg S (keyIndKFuelsOfBudget S b)).eval
          (.cons (stL, projVal fgSessCtrTy (sh.1, sh.2.1)) (.cons (k.val, (j.val, (o.val, hdrV hdr))) .nil)) := by
  unfold gdh1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
  exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ _ (projVal fgSessCtrTy (sh.1, sh.2.1)) sh
    (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm _ _ (sessWrap_accPay_eval S k j o hdr _ _)

/-- `.acceptOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_acceptOPK (S : Setup) (b : QueryBudget) :
    ∀ k j o hdr, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.acceptOPK k j o hdr) := by
  intro k j o hdr c ⟨stA, sh⟩ hB hRoom hInv
  set stL := projVal gdh1KeyActiveStateTy stA
  have hStA : stA = embedVal gdh1KeyActiveStateTy stL := (embedVal_projVal gdh1KeyActiveStateTy stA).symm
  rw [hStA] at hInv ⊢
  rcases stL with ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩
  have hFgSc : embedVal fgSessCtrTy (projVal fgSessCtrTy (sh.1, sh.2.1)) = (sh.1, sh.2.1) :=
    embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)
  have hFgForg : forgetGdh1KeyActiveK S b (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), rp?, cnt), sh) =
      embedVal gdh1KeyActiveStateTy (fixGdhLeg_fg S b (((pa, sm), sigB), rp?, cnt)) := rfl
  rw [gdh1KeyKindHandleC_eval_acceptOPK, hFgForg, gdhActiveAtomic_handle_eval_fg]
  have ht0 : keyIndSimPred S 0 (.acceptOPK k j o hdr) = true := sessWrap_simPred_0 rfl
  dsimp only [fixGdhLeg_fg]
  let paF := fixParamsLeg_fg S b pa
  let pa2F : params2Ty.denote :=
    (paF.1, (paF.2.1, (paF.2.2.1, (none, (false, (none, (none, (paF.2.2.2.2.2.2.2.2.1, (none, 1)))))))))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pa₁, sm₁, bSt₁, fgSh₁, x₁, env₁, hLeg, hpa₁, hsm₁, hbSt₁, hfg₁, hx₁⟩ :=
    gdhKindAcceptOpkSessLeg_eval S (keyIndKFuelsOfBudget S b) pa sm sigB rp? cnt
      (projVal fgSessCtrTy (sh.1, sh.2.1)) (k.val, (j.val, (o.val, hdrV hdr)))
  obtain ⟨_, _, _, _, _, _, _, _, _, pa₂, sm₂, bSt₂, x₂, env₂, hGdh, hpa₂, hsm₂, hbSt₂, hx₂⟩ :=
    gdhHandle2_eval_acceptOPK S b.q_total pa2F sm (k.val, (j.val, (o.val, hdrV hdr)))
  have hPa2Eq : ((pa.1, (pa.2.1, (pa.2.2.1, (none, (false, (none, (none, (pa.2.2.2.2.2.2.2.2.1, (none, 1))))))))) :
      params2Ty.denote) = pa2F := by
    rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl
  rw [hLeg, gdh1KeyActiveHandle_eval_acceptOPK, hGdh]
  simp only [liftGdhToSign_bind, liftGdhToSign_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  with_reducible
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c (.acceptOPK k j o hdr))
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))
      ?_ ?_ ?_
  · exact acceptOpkGdh2ShadowB_sim S b pa₁ sm₁ bSt₁ fgSh₁ x₁ pa₂ sm₂ bSt₂ x₂ env₁ env₂ c (.acceptOPK k j o hdr) sh
      ((hpa₁.trans hPa2Eq).trans hpa₂.symm) (hsm₁.trans hsm₂.symm) (hbSt₁.trans (congrArg Prod.fst hsm₁.symm))
      (hbSt₂.trans (congrArg Prod.fst hsm₂.symm)) (hx₁.trans hx₂.symm) ht0 (sessWrap_simPred_1 rfl) hB hRoom
      (by rw [hsm₁, hfg₁, hFgSc]; exact hInv.sim_inv)
  · intro _; rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl
  · intro _ h; exact ⟨h, by simp only [bumpPred, ht0, ↓reduceIte]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le⟩

private theorem gdh1KeyKindHandleC_eval_acceptNoOPK (S : Setup) (b : QueryBudget)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (hdr : _root_.SignalPqxdh.HandshakeHdr)
    (stL : gdh1KeyActiveStateTy.denote) (sh : fgShadowAtomicTy.denote) :
    (gdh1KeyKindHandleC S b).eval
      (.cons (embedVal gdh1KeyActiveStateTy stL, sh) (.cons
          ((pqKeyIndCodec S).qenc (.acceptNoOPK k j l hdr)) .nil)) =
      (fun r => (embedVal keyIndRespTy r.1, (embedVal gdh1KeyActiveStateTy r.2.1,
        ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))) <$>
        (gdhKindAcceptNoOpkSessLeg S (keyIndKFuelsOfBudget S b)).eval
          (.cons (stL, projVal fgSessCtrTy (sh.1, sh.2.1)) (.cons (k.val, (j.val, (l.val, hdrV hdr))) .nil)) := by
  unfold gdh1KeyKindHandleC; dsimp only; rw [dispatchKeyIndQ_eval]
  exact sessWrap_liftSigDdhSessArm_eval S _ _ (by close_sig_unsup) _ _ (projVal fgSessCtrTy (sh.1, sh.2.1)) sh
    (embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)).symm _ _ (sessWrap_accPay_eval S k j l hdr _ _)

/-- `.acceptNoOPK` step simulation for active 1-key `fgKeyInd1KeyGapDhKindAtomicProg`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProg_hStep_acceptNoOPK (S : Setup) (b : QueryBudget) :
    ∀ k j l hdr, KeyIndStepSim S b (forgetGdh1KeyActiveK S b) (Gdh1KeyActiveSimInv S b)
      (gdh1KeyKindHandleC S b) (fgKeyInd1KeyGapDhActiveAtomicProg S b).handle
      (.acceptNoOPK k j l hdr) := by
  intro k j l hdr c ⟨stA, sh⟩ hB hRoom hInv
  set stL := projVal gdh1KeyActiveStateTy stA
  have hStA : stA = embedVal gdh1KeyActiveStateTy stL := (embedVal_projVal gdh1KeyActiveStateTy stA).symm
  rw [hStA] at hInv ⊢
  rcases stL with ⟨⟨⟨pa, sm⟩, sigB⟩, rp?, cnt⟩
  have hFgSc : embedVal fgSessCtrTy (projVal fgSessCtrTy (sh.1, sh.2.1)) = (sh.1, sh.2.1) :=
    embedVal_projVal fgSessCtrTy (sh.1, sh.2.1)
  have hFgForg : forgetGdh1KeyActiveK S b (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), rp?, cnt), sh) =
      embedVal gdh1KeyActiveStateTy (fixGdhLeg_fg S b (((pa, sm), sigB), rp?, cnt)) := rfl
  rw [gdh1KeyKindHandleC_eval_acceptNoOPK, hFgForg, gdhActiveAtomic_handle_eval_fg]
  have ht0 : keyIndSimPred S 0 (.acceptNoOPK k j l hdr) = true := sessWrap_simPred_0 rfl
  dsimp only [fixGdhLeg_fg]
  obtain ⟨_, _, _, _, _, _, _, _, _, sm₁, bSt₁, fgSh₁, x₁, env₁, hLeg, hsm₁, hbSt₁, hfg₁, hx₁⟩ :=
    gdhKindAcceptNoOpkSessLeg_eval S (keyIndKFuelsOfBudget S b) pa sm sigB rp? cnt
      (projVal fgSessCtrTy (sh.1, sh.2.1)) (k.val, (j.val, (l.val, hdrV hdr)))
  obtain ⟨_, _, _, _, _, _, _, sm₂, bSt₂, x₂, env₂, hGdh, hsm₂, hbSt₂, hx₂⟩ :=
    gdhHandle2_eval_acceptNoOPK S b.q_total _ sm (k.val, (j.val, (l.val, hdrV hdr)))
  rw [hLeg, gdh1KeyActiveHandle_eval_acceptNoOPK, hGdh]
  simp only [liftGdhToSign_bind, liftGdhToSign_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
  with_reducible
    refine liftGdh_bind_sim_fg (fun r => (r.1, r.2.1))
      (R := fun r => GdhSimInv S b (bumpPred (keyIndSimPred S) c (.acceptNoOPK k j l hdr))
        (embedVal simTy r.2.1, ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sh.2.2))))
      ?_ ?_ ?_
  · exact acceptNoOpkGdhShadowB_sim S b sm₁ bSt₁ fgSh₁ x₁ sm₂ bSt₂ x₂ env₁ env₂ c (.acceptNoOPK k j l hdr) sh
      (hsm₁.trans hsm₂.symm) (hbSt₁.trans (congrArg Prod.fst hsm₁.symm))
      (hbSt₂.trans (congrArg Prod.fst hsm₂.symm)) (hx₁.trans hx₂.symm) ht0 (sessWrap_simPred_1 rfl) hB hRoom
      (by rw [hsm₁, hfg₁, hFgSc]; exact hInv.sim_inv)
  · intro _; rcases pa with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl
  · intro _ h; exact ⟨h, by simp only [bumpPred, ht0, ↓reduceIte]; exact Nat.le_succ_of_le hInv.sendOpkCnt_le⟩

end SessProgramWrappers

end

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimSess
