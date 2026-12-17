/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
-- proof-setup: allow-public-import (`PqAuthRegimePrim`, `PqAuthRegimeComp`, `REnv`, `WorkP` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
-- proof-setup: allow-public-import (`NoDhSecretsAuth` in exported response-serializer signatures)
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
-- proof-setup: allow-public-import (`AuthKindFuels`, `dispatchAuthQ`, `roBaseShadowArmC` in signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
-- proof-setup: allow-public-import (`liftAuthPrim1`, `dropShadow0` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
-- proof-setup: allow-public-import (`costAtS` in exported cost lower-bound signatures)
public import Computational.Proofs.WordRAM.Form1.GenOKCAt
-- proof-setup: allow-public-import (`AuthPTagMax` in exported `costAtS` overhead signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
-- proof-setup: allow-public-import (`pqECNatAuthPrimG`, `auAuthPrimCapG` in `exactX` signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
-- proof-setup: allow-public-import (`authM5StateTy`, `roM5ShadowArmC`, `liftM5Comp1` in signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase
-- proof-setup: allow-public-import (`shA` in exported M5 shape signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH
-- proof-setup: allow-public-import (`shadowArmC`, `shadowBindC` in exported combinator signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import ProofLib.Solvers

/-!
# Compositional Per-Arm `CompOkAt` Framework & Shared `Auth` Arm Certificates (`PqAuthRegimeArms`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides:
1. Pure kernel-checked `krfl` tactic, `CompOkAt`, combinators (`ret`, `bind`, `caseOpt`, `caseSum`,
   `compRename`, `dispatchAuthQ`, `shadow*`), and unified `reSampC` transport;
2. Shared `Auth` / `M5` shapes, response-length + `NoDhSecretsAuth` lemmas, decidable `wpOk*` /
   `check*` / `compLitsLeBI` certifiers, and pre-certified shared base arms;
3. Unified `mapQueryComp` / `embedPrim` / `canonAuthPrimC` / `canonPrfHmacC` / `canonPrfMkC` /
   `clampPhase1` transport and `costAtS` helpers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMSnapshot)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB PTag Sig Ty Var bits
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyBundleInput PreKeyMsg QueryBudget Setup
  SetupFits32 authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec hmacPrfOracle msgKeyPrfOracle
  pqAuthChalIface pqAuthPrimIface pqPrfHmacIface pqPrfMkIface preKeyMsgT preKeyMsgV)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.ReductionDsl (authSessionEntryTy authStateTy drKeyTy opkEntryTy
  preKeyBundleTy principalEntryTy recvdNoOPKEventTy recvdOPKEventTy sentNoOPKEventTy
  sentOPKEventTy sessionIdTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (letV recvQTy sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authHybridStateTy idealAuthSessionTy
  idealShadowTy initKemRecordTy liftPrimComp msgKeysTy p8PeerTy recvKemRecordTy)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfHmac aiPrfMk
  aop compRename embedCtx embedTy embedVal exprRename liftRen mapComp mapExpr tlAuthPrim tlPrfHmac
  tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authBaseShadowStTy authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  corruptKB dispatchAuthQ genOpkKB initPrin1KeyKB registerKB roAvlTy roBaseShadowArmC roBothAvlTy
  roListAtomicTy roRootAvlTy roRootBaseShadowArmC roRootListAtomicTy syncRoBothC syncRoHeadB192C
  syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy idealRootCacheTy liftM5Comp1 liftM5PrimChal1
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5MkSaltCacheTy m5RegisterB roM5ShadowArmC
  roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH
  (authM5ShadowStHTy shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBindC shadowFstC shadowInitC skipShadowRen swapShadowRen)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (SampSuppSub
  compFitsW_reSampC_of compQFit_reSampC_of gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoOKRel PostTrue RelTrue
  compFitsW_renameM compQFit_renameM dynX_renameM pullEnv pullEnv_fitsW pullEnv_get
  wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB
  pqAuthEMF_opTableOKSize_opB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (canonAuthPrimC_compRename
  compRename_costAtS cost_canonAuthPTagQuery_overhead costAtS_caseSum_inl costAtS_caseSum_inr
  pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  PrfHmacTagInRange PrfMkTagInRange canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonPrfHmacC
  canonPrfHmacQuery canonPrfMkC canonPrfMkQuery canonSaltE canonSaltE_eval castPB fit32VarE
  k_add_pnatSub mapQueryComp tightWidths widenAeadDom widenDmkDom widenPBE widenPBE_eval
  widenSigDom widenSpqrRecvDom zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (AuthPTagMax
  mapQueryComp_cost_le_add_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks
  RIfHooksSound compLoopCaps evalCompR evalCompR_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  WorkP dynX_reSampC_eq_of_suppEq pqBaseAbs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk ExprNatLitsOk RegimeCtx
  TagsSmall)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestHmAnsR HonestMkAnsR HonestPrimAnsR PrfHmacDomSmall PrfMkDomSmall
  authPTagWorstOut authPTagWorstOut_ok authQueryOffShpC_sat authQueryOnShp3_sat authQueryOnShp_sat
  authQueryRecvShpH_sat authQueryRecvShortKemShpH_sat authQuerySendShpH_sat bMaxM bundleShp
  compOps_reSampC gsupp_mono_ans linOfM pqBaseSampFn_support_eq pqHmBitsQ pqHmHooksDom
  pqHmHooksDom_sound_plus pqHmHooksHonest pqHmHooksHonest_sound pqHmHooksShort
  pqHmHooksShort_sound pqHmRawAns pqHmRawSiteD pqHmRawSiteDPlus pqHmReSampAns pqHmShortRawAns
  pqHmShortReSampAns pqMkBitsQ pqMkCanonExtra pqMkHooksDom pqMkHooksDom_sound_plus pqMkHooksHonest
  pqMkHooksHonest_sound pqMkHooksShort pqMkHooksShort_sound pqMkRawAns pqMkRawSiteD
  pqMkRawSiteDPlus pqMkReSampAns pqMkShortRawAns pqMkShortReSampAns pqPrimBitsQ pqPrimHooksDom
  pqPrimHooksDom_sound_plus pqPrimHooksHonest pqPrimHooksHonest_sound pqPrimHooksShort
  pqPrimHooksShort_sound pqPrimRawAns pqPrimRawSiteD pqPrimRawSiteDPlus pqPrimReSampAns
  pqPrimShortRawAns pqPrimShortReSampAns preKeyMsgShp preKeyMsgShp3 prfHmacWorstOut
  prfHmacWorstOut_ok prfMkWorstOut prfMkWorstOut_ok respBaseOutH respRecvOutH
  respRecvShortKemOutH respSendOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampPhase1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (mapQueryComp_pureEval?)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_pbytesCat
  pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesWiden)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfHmacCapG auPrfMkCapG
  pqECNatAuthPrimG pqECNatPrfHmacG pqECNatPrfMkG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqPrfHmacQuerySer
  pqPrfMkQuerySer)

/-! ## §1. Pure Kernel `krfl` & Pointwise `CompOkAt` Combinators -/

/-- Pure kernel-checked reflexivity (`Eq.refl rhs`), bypassing slow default-transparency
`Meta.isDefEq` while remaining 100% kernel-checked (`0` axioms). -/
elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tgt ← g.getType
  let some (_, _, rhs) := tgt.eq? | throwError "krfl expects an equality"
  let rhsTy ← Lean.Meta.inferType rhs
  let lvl ← Lean.Meta.getLevel rhsTy
  g.assign (Lean.mkApp2 (.const ``Eq.refl [lvl]) rhsTy rhs)

/-- Pointwise 4-in-1 computation certificate at a single concrete environment `ρ`. -/
@[expose] def CompOkAt {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (w : ℕ) (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD pqAtomicOps I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) (P : t.denote → Prop) (cap : ℕ) : Prop :=
  compFitsW w sEnc A c ρ ∧
  (∀ y ∈ gsupp I A (wireEval c ρ), P y) ∧
  compQFit A Q c ρ ∧
  dynX A W c ρ ≤ cap

theorem compOkAt_mono {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ t} {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ}
    {P P' : t.denote → Prop} {cap cap' : ℕ}
    (h : CompOkAt I w A Q W c ρ P cap) (hP : ∀ y, P y → P' y) (hc : cap ≤ cap') :
    CompOkAt I w A Q W c ρ P' cap' :=
  ⟨h.1, fun y hy => hP y (h.2.1 y hy), h.2.2.1, h.2.2.2.trans hc⟩

theorem compOkAt_of_evalCompR {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {H : RIfHooks I} {litNat : Bool} {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX)
    (hCtx : RegimeCtx w M N0 F) (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t}
    {out : RShp t} {wp : WorkP}
    (heval : evalCompR I H litNat ts ε c = some (out, wp, []))
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    CompOkAt I w A Q W c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t out) y) (wp.eval F M) := by
  have hOK := evalCompR_sound I litNat hWf hCtx hH c ts ε out wp heval hLits hCaps hSm ρ hF hρ trivial
  exact ⟨hOK.1, fun y hy => (hOK.2.1 y hy).1, hOK.2.2.1, hOK.2.2.2⟩

theorem compOkAt_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ t} {e : Expr pqAtomicOps Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} {cap : ℕ}
    (hf : exprFitsW w sEnc e ρ) (hp : P (e.eval ρ)) (hw : exprWork W.f e ρ ≤ cap) :
    CompOkAt I w A Q W (.ret e) ρ P cap :=
  ⟨hf, fun _ hy => by cases mem_gsupp_pure hy; exact hp, trivial, hw⟩

theorem compOkAt_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ a b}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {P1 : a.denote → Prop} {P2 : b.denote → Prop} {w1 w2 : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hc : CompOkAt I w A Q W c ρ P1 w1)
    (hk : ∀ x, ValFitsW w sEnc a x → P1 x → CompOkAt I w A Q W k (.cons x ρ) P2 w2) :
    CompOkAt I w A Q W (.bind c k) ρ P2 (w1 + w2) := by
  have hval := compFitsW_val w sEnc A c ρ hF hc.1
  have hmem := fun x hx => hk x (hval x hx) (hc.2.1 x hx)
  refine ⟨⟨hc.1, fun x hx => ⟨hval x hx, (hmem x hx).1⟩⟩,
    fun y hy => let ⟨x, hx, hxy⟩ := mem_gsupp_bind hy; (hmem x hx).2.1 y hxy,
    ⟨hc.2.2.1, fun x hx => (hmem x hx).2.2.1⟩, Nat.add_le_add hc.2.2.2 ?_⟩
  by_cases hne : ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx, hEq⟩ => hEq ▸ (hmem x hx).2.2.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

theorem compOkAt_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ a t} {e : Expr pqAtomicOps Γ (.opt a)}
    {cn : Comp pqAtomicOps I Γ t} {cs : Comp pqAtomicOps I (a :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop} {we wb : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hfe : exprFitsW w sEnc e ρ) (hwe : exprWork W.f e ρ ≤ we)
    (hN : e.eval ρ = none → CompOkAt I w A Q W cn ρ P wb)
    (hS : ∀ x, e.eval ρ = some x → ValFitsW w sEnc a x → CompOkAt I w A Q W cs (.cons x ρ) P wb) :
    CompOkAt I w A Q W (.caseOpt e cn cs) ρ P (we + wb) := by
  have hval := exprFitsW_val w sEnc e ρ hF hfe
  cases he : e.eval ρ with
  | none =>
      have h := hN he
      refine ⟨⟨hfe, by simpa [he] using h.1⟩, fun y hy => h.2.1 y (by simpa [wireEval, he] using hy),
        by simpa [compQFit, he] using h.2.2.1, by simp only [dynX, he]; exact Nat.add_le_add hwe h.2.2.2⟩
  | some x =>
      have h := hS x he (by simpa [ValFitsW, he] using hval)
      refine ⟨⟨hfe, by simpa [he] using h.1⟩, fun y hy => h.2.1 y (by simpa [wireEval, he] using hy),
        by simpa [compQFit, he] using h.2.2.1, by simp only [dynX, he]; exact Nat.add_le_add hwe h.2.2.2⟩

theorem compOkAt_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ a b t} {e : Expr pqAtomicOps Γ (.sum a b)}
    {cl : Comp pqAtomicOps I (a :: Γ) t} {cr : Comp pqAtomicOps I (b :: Γ) t}
    {ρ : Env Γ} {P : t.denote → Prop} {we wb : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hfe : exprFitsW w sEnc e ρ) (hwe : exprWork W.f e ρ ≤ we)
    (hL : ∀ x, e.eval ρ = .inl x → ValFitsW w sEnc a x → CompOkAt I w A Q W cl (.cons x ρ) P wb)
    (hR : ∀ y, e.eval ρ = .inr y → ValFitsW w sEnc b y → CompOkAt I w A Q W cr (.cons y ρ) P wb) :
    CompOkAt I w A Q W (.caseSum e cl cr) ρ P (we + wb) := by
  have hval := exprFitsW_val w sEnc e ρ hF hfe
  cases he : e.eval ρ with
  | inl x =>
      have h := hL x he (by simpa [ValFitsW, he] using hval)
      refine ⟨⟨hfe, by simpa [he] using h.1⟩, fun z hz => h.2.1 z (by simpa [wireEval, he] using hz),
        by simpa [compQFit, he] using h.2.2.1, by simp only [dynX, he]; exact Nat.add_le_add hwe h.2.2.2⟩
  | inr y =>
      have h := hR y he (by simpa [ValFitsW, he] using hval)
      refine ⟨⟨hfe, by simpa [he] using h.1⟩, fun z hz => h.2.1 z (by simpa [wireEval, he] using hz),
        by simpa [compQFit, he] using h.2.2.1, by simp only [dynX, he]; exact Nat.add_le_add hwe h.2.2.2⟩

private theorem liftRen_fun_eq {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    (fun ⦃a⦄ (v : Var (u :: Γ) a) => liftRen ξ v) =
    _root_.ReductionDsl.liftRen (fun ⦃a⦄ => ξ (a := a)) :=
  funext fun _ => funext fun v => by cases v <;> rfl

private theorem liftRen2_fun_eq {S : Sig} {Γ Δ : List (Ty S)} {u v : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    (fun ⦃a⦄ (w : Var (u :: v :: Γ) a) => liftRen (liftRen ξ) w) =
    _root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen (fun ⦃a⦄ => ξ (a := a))) := by
  funext _ w; cases w with | zero => rfl | succ w1 => cases w1 <;> rfl

private theorem exprRename_eq_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t),
      exprRename ξ e = e.renameM (fun ⦃a⦄ => ξ (a := a))
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .eqN a b | _, _, _, ξ, .lt a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .tget a b => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ a, exprRename_eq_renameM ξ b]
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a | _, _, _, ξ, .not a
  | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a
  | _, _, _, ξ, .some a | _, _, _, ξ, .op _ a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ a]
  | _, _, _, ξ, .ite c a b | _, _, _, ξ, .tset c a b => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ c,
        exprRename_eq_renameM ξ a, exprRename_eq_renameM ξ b]
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b
  | _, _, _, ξ, .mapB _ a b => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ a,
        exprRename_eq_renameM (liftRen ξ) b]; rw [liftRen_fun_eq]
  | _, _, _, ξ, .caseOpt e n s => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ e,
        exprRename_eq_renameM ξ n, exprRename_eq_renameM (liftRen ξ) s]; rw [liftRen_fun_eq]
  | _, _, _, ξ, .caseSum e l r => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ e,
        exprRename_eq_renameM (liftRen ξ) l, exprRename_eq_renameM (liftRen ξ) r]
      rw [liftRen_fun_eq, liftRen_fun_eq]
  | _, _, _, ξ, .foldrB _ l z f => by
      simp only [exprRename, Expr.renameM, exprRename_eq_renameM ξ l,
        exprRename_eq_renameM ξ z, exprRename_eq_renameM (liftRen (liftRen ξ)) f]
      rw [liftRen2_fun_eq]

theorem compRename_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t),
      compRename ξ c = c.renameM (fun ⦃a⦄ => ξ (a := a))
  | _, _, _, ξ, .ret e | _, _, _, ξ, .sample _ e | _, _, _, ξ, .query _ e => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ e]
  | _, _, _, ξ, .bind c k => by
      simp only [compRename, Comp.renameM, compRename_eq_renameM ξ c,
        compRename_eq_renameM (liftRen ξ) k]; rw [liftRen_fun_eq]
  | _, _, _, ξ, .ite e c d => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ e,
        compRename_eq_renameM ξ c, compRename_eq_renameM ξ d]
  | _, _, _, ξ, .caseOpt e n s => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ e,
        compRename_eq_renameM ξ n, compRename_eq_renameM (liftRen ξ) s]; rw [liftRen_fun_eq]
  | _, _, _, ξ, .caseSum e l r => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ e,
        compRename_eq_renameM (liftRen ξ) l, compRename_eq_renameM (liftRen ξ) r]
      rw [liftRen_fun_eq, liftRen_fun_eq]
  | _, _, _, ξ, .iter _ e bd | _, _, _, ξ, .findM _ e bd | _, _, _, ξ, .anyM _ e bd
  | _, _, _, ξ, .mapM _ e bd => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ e,
        compRename_eq_renameM (liftRen ξ) bd]; rw [liftRen_fun_eq]
  | _, _, _, ξ, .consumeFirstM _ l p mk => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ l,
        compRename_eq_renameM (liftRen ξ) p, exprRename_eq_renameM (liftRen ξ) mk]
      rw [liftRen_fun_eq]
  | _, _, _, ξ, .foldM _ l z f => by
      simp only [compRename, Comp.renameM, exprRename_eq_renameM ξ l,
        exprRename_eq_renameM ξ z, compRename_eq_renameM (liftRen (liftRen ξ)) f]
      rw [liftRen2_fun_eq]

theorem compOkAt_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Δ} {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt I w A Q W c (pullEnv ρ (fun ⦃a⦄ => ξ (a := a))) P cap) :
    CompOkAt I w A Q W (compRename ξ c) ρ P cap := by
  rw [compRename_eq_renameM]
  let ξ' : ∀ ⦃a⦄, Var Γ a → Var Δ a := fun ⦃a⦄ => ξ (a := a)
  have hmatch : ∀ ⦃a⦄ (v : Var Γ a), ρ.get (ξ' v) = (pullEnv ρ ξ').get v :=
    fun _ v => (pullEnv_get ρ ξ' v).symm
  exact ⟨(compFitsW_renameM w sEnc A c ξ' (pullEnv ρ ξ') ρ hmatch).2 hc.1,
    fun y hy => hc.2.1 y (by rwa [wireEval_renameM c ξ' (pullEnv ρ ξ') ρ hmatch] at hy),
    (compQFit_renameM A Q c ξ' (pullEnv ρ ξ') ρ hmatch).2 hc.2.2.1,
    by rw [dynX_renameM A W c ξ' (pullEnv ρ ξ') ρ hmatch]; exact hc.2.2.2⟩

theorem compOkAt_compRename_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Δ} {ρ0 : Env Γ} {P : t.denote → Prop} {cap : ℕ}
    (heq : pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0) (hc : CompOkAt I w A Q W c ρ0 P cap) :
    CompOkAt I w A Q W (compRename ξ c) ρ P cap :=
  compOkAt_compRename ξ (heq ▸ hc)

theorem compQFit_compRename_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Δ} {ρ0 : Env Γ}
    (heq : pullEnv ρ (fun ⦃a⦄ => ξ (a := a)) = ρ0) (hc : compQFit A Q c ρ0) :
    compQFit A Q (compRename ξ c) ρ := by
  rw [compRename_eq_renameM]
  exact (compQFit_renameM A Q c (fun ⦃a⦄ => ξ (a := a)) _ ρ
    (fun _ v => (pullEnv_get ρ (fun ⦃a⦄ => ξ (a := a)) v).symm)).2 (heq ▸ hc)

theorem canonAuthPrimC_dispatchAuthQ (W : CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: Γ) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: Γ) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: Γ) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: Γ) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: Γ) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: Γ) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: Γ) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: Γ) out) :
    canonAuthPrimC W (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      dispatchAuthQ qE (canonAuthPrimC W a0) (canonAuthPrimC W a1) (canonAuthPrimC W a2)
        (canonAuthPrimC W a3) (canonAuthPrimC W a4) (canonAuthPrimC W a5) (canonAuthPrimC W a6)
        (canonAuthPrimC W a7) (canonAuthPrimC W a8) (canonAuthPrimC W a9) (canonAuthPrimC W a10)
        (canonAuthPrimC W a11) := by
  dsimp only [dispatchAuthQ]
  have hcs : ∀ {Δ a b} (e : Expr pqAtomicOps Δ (.sum a b))
      (l : Comp pqAtomicOps pqAuthPrimIface (a :: Δ) out)
      (r : Comp pqAtomicOps pqAuthPrimIface (b :: Δ) out),
      canonAuthPrimC W (.caseSum e l r) = .caseSum e (canonAuthPrimC W l) (canonAuthPrimC W r) :=
    fun _ _ _ => rfl
  simp only [hcs, canonAuthPrimC_compRename]

private theorem compOkAt_dispatch_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ a b out} {v : Var Γ (.sum a b)}
    {cl : Comp pqAtomicOps I (a :: Γ) out} {cr : Comp pqAtomicOps I (b :: Γ) out}
    {ρ : Env Γ} {x : a.denote} {P : out.denote → Prop} {cap : ℕ}
    (hx : ρ.get v = .inl x) (hL : CompOkAt I w A Q W cl (.cons x ρ) P cap) :
    CompOkAt I w A Q W (.caseSum (.var v) cl cr) ρ P cap :=
  ⟨⟨trivial, by simpa [Expr.eval, hx] using hL.1⟩,
   fun z hz => hL.2.1 z (by simpa [wireEval, Expr.eval, hx] using hz),
   by simpa [compQFit, Expr.eval, hx] using hL.2.2.1,
   by simpa [dynX, exprWork, Expr.eval, hx] using hL.2.2.2⟩

private theorem compOkAt_dispatch_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ a b out} {v : Var Γ (.sum a b)}
    {cl : Comp pqAtomicOps I (a :: Γ) out} {cr : Comp pqAtomicOps I (b :: Γ) out}
    {ρ : Env Γ} {y : b.denote} {P : out.denote → Prop} {cap : ℕ}
    (hy : ρ.get v = .inr y) (hR : CompOkAt I w A Q W cr (.cons y ρ) P cap) :
    CompOkAt I w A Q W (.caseSum (.var v) cl cr) ρ P cap :=
  ⟨⟨trivial, by simpa [Expr.eval, hy] using hR.1⟩,
   fun z hz => hR.2.1 z (by simpa [wireEval, Expr.eval, hy] using hz),
   by simpa [compQFit, Expr.eval, hy] using hR.2.2.1,
   by simpa [dynX, exprWork, Expr.eval, hy] using hR.2.2.2⟩

/-- Interface-parametric 12-way per-arm `CompOkAt` dispatcher for `dispatchAuthQ (.var (.succ .zero))`. -/
theorem compOkAt_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {S : Setup} {sTy out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (st : sTy.denote) (q : AuthQuery S) (P : out.denote → Prop) (cap : ℕ)
    (h0 : ∀ u, q = .initPrin u →
      CompOkAt I w A Q W a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h1 : ∀ u, q = .corruptIK u →
      CompOkAt I w A Q W a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h2 : ∀ u j, q = .genSPK u j →
      CompOkAt I w A Q W a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h3 : ∀ u j o, q = .genOPK u j o →
      CompOkAt I w A Q W a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      CompOkAt I w A Q W a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      CompOkAt I w A Q W a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      CompOkAt I w A Q W a6 (.cons (k.val, (j.val, (o.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      CompOkAt I w A Q W a7 (.cons (k.val, (j.val, (l.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h8 : ∀ sec, q = .roQuery sec →
      CompOkAt I w A Q W a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h9 : ∀ rk dh, q = .roRootQuery rk dh →
      CompOkAt I w A Q W a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h10 : q = .revealDhSecrets →
      CompOkAt I w A Q W a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap)
    (h11 : ∀ sk, q = .registerKey sk →
      CompOkAt I w A Q W a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap) :
    CompOkAt I w A Q W
      (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons st (.cons ((authCodec S).qenc q) .nil)) P cap := by
  dsimp only [dispatchAuthQ]
  cases q with
  | initPrin u => exact compOkAt_dispatch_inl rfl (h0 u rfl)
  | corruptIK u =>
      exact compOkAt_dispatch_inr rfl (compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h1 u rfl)))
  | genSPK u j =>
      iterate 2 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h2 u j rfl))
  | genOPK u j o =>
      iterate 3 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h3 u j o rfl))
  | sendOPK u i bu m0 m1 =>
      iterate 4 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h4 u i bu m0 m1 rfl))
  | sendNoOPK u i bu m0 m1 =>
      iterate 5 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h5 u i bu m0 m1 rfl))
  | recvOPK k j o msg =>
      iterate 6 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h6 k j o msg rfl))
  | recvNoOPK k j l msg =>
      iterate 7 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h7 k j l msg rfl))
  | roQuery sec =>
      iterate 8 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h8 sec rfl))
  | roRootQuery rk dh =>
      iterate 9 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h9 rk dh rfl))
  | revealDhSecrets =>
      iterate 10 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inl rfl (compOkAt_compRename_eq _ rfl (h10 rfl))
  | registerKey sk =>
      iterate 10 refine compOkAt_dispatch_inr rfl ?_
      exact compOkAt_dispatch_inr rfl (compOkAt_compRename_eq _ rfl (h11 sk rfl))

private theorem compQFit_dispatch_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ a b out} {v : Var Γ (.sum a b)}
    {cl : Comp pqAtomicOps I (a :: Γ) out} {cr : Comp pqAtomicOps I (b :: Γ) out}
    {ρ : Env Γ} {x : a.denote} (hx : ρ.get v = .inl x) (hL : compQFit A Q cl (.cons x ρ)) :
    compQFit A Q (.caseSum (.var v) cl cr) ρ := by simpa [compQFit, Expr.eval, hx] using hL

private theorem compQFit_dispatch_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ a b out} {v : Var Γ (.sum a b)}
    {cl : Comp pqAtomicOps I (a :: Γ) out} {cr : Comp pqAtomicOps I (b :: Γ) out}
    {ρ : Env Γ} {y : b.denote} (hy : ρ.get v = .inr y) (hR : compQFit A Q cr (.cons y ρ)) :
    compQFit A Q (.caseSum (.var v) cl cr) ρ := by simpa [compQFit, Expr.eval, hy] using hR

/-- 12-way per-arm `compQFit` dispatcher for `dispatchAuthQ (.var (.succ .zero))`. -/
theorem compQFit_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {S : Setup} {sTy out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (st : sTy.denote) (q : AuthQuery S)
    (h0 : ∀ u, q = .initPrin u →
      compQFit A Q a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h1 : ∀ u, q = .corruptIK u →
      compQFit A Q a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h2 : ∀ u j, q = .genSPK u j →
      compQFit A Q a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h3 : ∀ u j o, q = .genOPK u j o →
      compQFit A Q a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      compQFit A Q a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      compQFit A Q a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      compQFit A Q a6 (.cons (k.val, (j.val, (o.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      compQFit A Q a7 (.cons (k.val, (j.val, (l.val, preKeyMsgV msg)))
        (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h8 : ∀ sec, q = .roQuery sec →
      compQFit A Q a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h9 : ∀ rk dh, q = .roRootQuery rk dh →
      compQFit A Q a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h10 : q = .revealDhSecrets →
      compQFit A Q a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h11 : ∀ sk, q = .registerKey sk →
      compQFit A Q a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil)))) :
    compQFit A Q (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons st (.cons ((authCodec S).qenc q) .nil)) := by
  dsimp only [dispatchAuthQ]
  cases q with
  | initPrin u => exact compQFit_dispatch_inl rfl (h0 u rfl)
  | corruptIK u =>
      exact compQFit_dispatch_inr rfl (compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h1 u rfl)))
  | genSPK u j =>
      iterate 2 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h2 u j rfl))
  | genOPK u j o =>
      iterate 3 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h3 u j o rfl))
  | sendOPK u i bu m0 m1 =>
      iterate 4 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h4 u i bu m0 m1 rfl))
  | sendNoOPK u i bu m0 m1 =>
      iterate 5 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h5 u i bu m0 m1 rfl))
  | recvOPK k j o msg =>
      iterate 6 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h6 k j o msg rfl))
  | recvNoOPK k j l msg =>
      iterate 7 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h7 k j l msg rfl))
  | roQuery sec =>
      iterate 8 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h8 sec rfl))
  | roRootQuery rk dh =>
      iterate 9 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h9 rk dh rfl))
  | revealDhSecrets =>
      iterate 10 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inl rfl (compQFit_compRename_eq _ rfl (h10 rfl))
  | registerKey sk =>
      iterate 10 refine compQFit_dispatch_inr rfl ?_
      exact compQFit_dispatch_inr rfl (compQFit_compRename_eq _ rfl (h11 sk rfl))

private theorem compOkAt_reSamp_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} (f : SampFn I) (hSupEq : ∀ (s : I.smp.Samp) x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) (qW : ∀ g : I.Tag, (I.dom g).denote → ℕ)
    (EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC pqAtomicOps (reSampI I f))
    (hFin : GsuppFiniteAll (reSampI I f) A)
    (hSmpX : ∀ s x, EC.sampX s x = 6)
    (hQryX : ∀ g x, EC.queryX g x ≤ qW g x)
    {Γ t} (c : Comp pqAtomicOps I Γ t) (hOps : CompOps (fun o => pqAuthMFOpB o = true) c)
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {ρ : Env Γ} {P : t.denote → Prop} {W_b : ℕ}
    (hOK : CompOkAt I w A Q ⟨(pqAuthEMF w).opX, fun _ _ => 6, qW⟩ c ρ P W_b) :
    let cr := reSampC f c
    compFitsW (I := reSampI I f) w sEnc A cr ρ ∧
    (∀ y ∈ gsupp (reSampI I f) A (wireEval cr ρ), P y) ∧
    compQFit (I := reSampI I f) A Q cr ρ ∧
    exactX (I := reSampI I f) A (pqAuthEMF w) EC cr ρ ≤ W_b := by
  have hSub : SampSuppSub f := fun s x y hy => (hSupEq s x) ▸ hy
  let siteR : SiteD pqAtomicOps (reSampI I f) := ⟨(pqAuthEMF w).opX, fun _ _ => 6, qW⟩
  have hEx : exactX (I := reSampI I f) A (pqAuthEMF w) EC (reSampC f c) ρ ≤
      dynX (I := reSampI I f) A siteR (reSampC f c) ρ :=
    exactX_le_dynX (I := reSampI I f) A (pqAuthEMF w) EC siteR hFin
      (fun e _ => ExprOps (fun o => pqAuthMFOpB o = true) e)
      (fun e ρ' he => ExprCalls.imp (fun _ _ _ => le_refl _) e ρ' (exprCalls_of_exprOps e he ρ'))
      (fun s _ e ρ' _ => le_of_eq (hSmpX s (e.eval ρ')))
      (fun g _ e ρ' _ => hQryX g (e.eval ρ'))
      (reSampC f c) ρ (sitesOK_of_compOps _ _ (compOps_reSampC _ f c hOps) ρ)
  have hReDyn : dynX (I := reSampI I f) A siteR (reSampC f c) ρ =
      dynX A ⟨(pqAuthEMF w).opX, fun _ _ => 6, qW⟩ c ρ :=
    dynX_reSampC_eq_of_suppEq f hSupEq A siteR c ρ
  exact ⟨compFitsW_reSampC_of f hSub A c ρ hOK.1,
    fun y hy => hOK.2.1 y (gsupp_reSampC_subset f hSub A c ρ y hy),
    compQFit_reSampC_of f hSub A Q c ρ hOK.2.2.1, hEx.trans (hReDyn.le.trans hOK.2.2.2)⟩

/-- Pointwise `CompOkAt` transport across `reSampC` for `pqAuthPrimIface`. -/
theorem compOkAt_reSamp_transport {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hOps : CompOps (fun o => pqAuthMFOpB o = true) c)
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {ρ : Env Γ} {P : t.denote → Prop} {W_b : ℕ}
    (hOK : CompOkAt pqAuthPrimIface w pqPrimRawAns Q (pqPrimRawSiteD w) c ρ P W_b) :
    let cr := reSampC (pqBaseSampFn w hw0) c
    let Ar := pqPrimReSampAns w hw0
    compFitsW w sEnc Ar cr ρ ∧
    (∀ y ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Ar (wireEval cr ρ), P y) ∧
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Ar Q cr ρ ∧
    exactX Ar (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cr ρ ≤ W_b :=
  compOkAt_reSamp_gen (I := pqAuthPrimIface) (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    pqPrimRawAns (pqPrimBitsQ w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (fun oa => (AuthCoreKReach.pqAuthPrim_gsuppFiniteAll _ authAnsCap oa).subset
      (gsupp_mono_ans (fun g _ _ hy => le_trans hy
        (PqQuerySerG.auPTagCapG_le (by unfold authAnsCap; decide) g)) oa))
    (fun s x => pqECNatReSampG_sampX _ _ _ rfl _ _ s x)
    (fun g x => pqECNatReSampG_queryX_bits_le w hw0 _ rfl (pqAuthPrimQuerySer hw0)
      (auAuthPrimCapG authAnsCap) g x) c hOps hOK

/-! ## §2. Shared `Auth` Shapes & Response Serializer Bounds -/

@[expose] def n0N : NatB := ⟨0, 0, 1⟩
@[expose] def nNext : NatB := ⟨1560, 0, 1⟩
@[expose] def bC (k : ℕ) : LinB := LinB.const k
@[expose] def b32 : LinB := bC 32
@[expose] def b64 : LinB := bC 64
@[expose] def b1568 : LinB := bC 1568
@[expose] def b3168 : LinB := bC 3168
@[expose] def bW : LinB := bC 14563
@[expose] def b29 : LinB := bC 29127
@[expose] def b93 : LinB := bC 932067

@[expose] def o1 : FuelTag := FuelTag.kOn 1 0
@[expose] def o1p : FuelTag := FuelTag.kOn 1 1
@[expose] def r1 : FuelTag := FuelTag.kRo 1 0
@[expose] def cK : FuelTag := FuelTag.kCap
@[expose] def c1 : FuelTag := FuelTag.const 1
@[expose] def tsSync : List FuelTag := [c1, cK, cK, c1, cK, cK]

@[expose] def sidShp : RShp (embedTy sessionIdTy) :=
  (SumTag.any, (n0N, n0N), (SumTag.any, (n0N, n0N),
    (SumTag.any, (n0N, (n0N, n0N)), (n0N, (n0N, n0N)))))

@[expose] def prinShpW : RShp (embedTy principalEntryTy) := (bW, (bW, (bW, (bW, BoolAbs.top))))
@[expose] def spkShpW : RShp (embedTy spkBundleEntryTy) :=
  (bW, (bW, (bW, (b29, (b29, (bW, BoolAbs.top))))))
@[expose] def opkShpW : RShp (embedTy opkEntryTy) := (bW, (bW, BoolAbs.top))
@[expose] def sessShpW : RShp (embedTy authSessionEntryTy) :=
  (sidShp, (bMaxM, (bMaxM, ((OptTag.any, bMaxM), (bMaxM, (BoolAbs.top,
    (BoolAbs.top, (BoolAbs.top, (b32, (b32, (BoolAbs.top, BoolAbs.top)))))))))))
@[expose] def sentOPKShpW : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (b32, BoolAbs.top))))))))
@[expose] def sentNoOPKShpW : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (b32, BoolAbs.top)))))))
@[expose] def recvdOPKShpW : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b32))))))))
@[expose] def recvdNoOPKShpW : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b32)))))))
@[expose] def drKeyShpW : RShp (embedTy drKeyTy) := (b32, (b32, b32))

@[expose] def authStShpW (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpW)), ((nL, ((n0N, n0N), spkShpW)), ((nL, ((n0N, (n0N, n0N)), opkShpW)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, sentOPKShpW), ((nL, sentNoOPKShpW),
    ((nL, recvdOPKShpW), ((nL, recvdNoOPKShpW), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (bW, bW))))))))))))))))))

@[expose] def roBothAvlShpW (nA : NatB) : RShp roBothAvlTy :=
  ((nA, (nA, ((bMaxM, drKeyShpW), (nA, (nA, nA))))),
   (nA, (nA, (((bMaxM, bMaxM), (b32, b32)), (nA, (nA, nA))))))

@[expose] def prinShpH : RShp (embedTy principalEntryTy) := (b32, (b32, (b32, (b32, BoolAbs.top))))
@[expose] def spkShpH : RShp (embedTy spkBundleEntryTy) :=
  (b32, (b32, (b64, (b3168, (b1568, (b64, BoolAbs.top))))))
@[expose] def opkShpH : RShp (embedTy opkEntryTy) := (b32, (b32, BoolAbs.top))

@[expose] def authStShpH (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpH)), ((nL, ((n0N, n0N), spkShpH)), ((nL, ((n0N, (n0N, n0N)), opkShpH)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, sentOPKShpW), ((nL, sentNoOPKShpW),
    ((nL, recvdOPKShpW), ((nL, recvdNoOPKShpW), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (b32, b32))))))))))))))))))

@[expose] def baseShW : RShp authBaseShadowStTy := (authStShpW n0N, roBothAvlShpW n0N)
@[expose] def baseShNextW : RShp authBaseShadowStTy := (authStShpW nNext, roBothAvlShpW nNext)
@[expose] def baseShH : RShp authBaseShadowStTy := (authStShpH n0N, roBothAvlShpW n0N)
@[expose] def baseShNextH : RShp authBaseShadowStTy := (authStShpH nNext, roBothAvlShpW nNext)

@[expose] def respOffOutW : RShp authRespAtomicTy :=
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.inr, RShp.bot _, (.inr, RShp.bot _, (.inr, (), (.inr, RShp.bot _,
      (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

@[expose] def respOnOutW : RShp authRespAtomicTy :=
  let msgW : RShp preKeyMsgT :=
    ((bW, (bW, ((), ((.any, ()), ((), bMaxM))))), (bW, (b93, b93)))
  let buW := (bW, ((), (bW, (bW, ((.any, ((), bW)), ((), (b29, bW)))))))
  (.any, (), (.any, (bW, bW), (.any, bW, (.any, (bW, bW), (.any, buW,
    (.any, msgW, (.any, (drKeyShpW, (b32, (bW, msgW))),
      (.any, (), (.any, (drKeyShpW, (b32, (bW, b93))),
        (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

@[expose] def sendShW : RShp authSendQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (bMaxM, bMaxM))))
@[expose] def sendShH : RShp authSendQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (bundleShp bMaxM, (linOfM, linOfM))))
@[expose] def recvShW : RShp authRecvQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp bMaxM bMaxM)))
@[expose] def recvSh3 (i : Fin 3) : RShp authRecvQAtomicTy :=
  match i.val with
  | 0 => (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp3 (bC 58254) (bC 58254) bMaxM)))
  | 1 => (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp3 (bC 58254) bMaxM (bC 58254))))
  | _ => (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp3 bMaxM (bC 58254) (bC 58254))))
@[expose] def recvShH : RShp authRecvQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (NatB.ofN, preKeyMsgShp bMaxM linOfM)))
@[expose] def recvShShortH : RShp authRecvQAtomicTy :=
  (NatB.ofN, (NatB.ofN, (NatB.ofN,
    ((bMaxM, (bMaxM, ((), ((.any, ()), ((), bC 164))))), (bMaxM, (bMaxM, bMaxM))))))

private theorem pbLen_of_sat_bC {w M idx N0 : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes}
    (hs : AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) (bC c)) bs) :
    bs.length ≤ c := by
  simpa [bC, LinB.const, LinB.eval, RShp.toAbsVal, PqAuthRegimeDomain.BaseShp.toAbsVal,
    PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] using hs.1

private theorem bEnc_bytes_le {bs : Bytes} {c : ℕ} (h : bs.length ≤ c) :
    (BitCodec.encode bs).length ≤ 9 * c + 12 := by rw [bytes_encode_length]; bound_solve

private theorem bEnc_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le k
  have := Nat.log_lt_of_lt_pow (by positivity) (by bound_solve : k + 1 < 2 ^ 5); bound_solve

private theorem bEnc_pkm_le {msg : PreKeyMsg} {c1 c2 c3 : ℕ}
    (h1 : msg.hdr.ikAPk.length ≤ c1) (h2 : msg.hdr.ekAPk.length ≤ c1)
    (h3 : msg.hdr.kemCt.length ≤ c2) (h4 : msg.ephAPk.length ≤ c1)
    (h5 : msg.pqRatchetMsg.length ≤ c3) (h6 : msg.aeadCt.length ≤ c3) :
    (BitCodec.encode msg).length ≤ 27 * c1 + 9 * c2 + 18 * c3 + 200 := by
  have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
  have hopk : (BitCodec.encode msg.hdr.opkId?).length ≤ 33 := by
    cases msg.hdr.opkId? <;> simp [BitCodec.encode]
  have h0 : (BitCodec.encode msg).length =
      (BitCodec.encode msg.hdr.ikAPk).length + (BitCodec.encode msg.hdr.ekAPk).length +
      (BitCodec.encode msg.hdr.spkId).length + (BitCodec.encode msg.hdr.opkId?).length +
      (BitCodec.encode msg.hdr.pqspkId).length + (BitCodec.encode msg.hdr.kemCt).length +
      (BitCodec.encode msg.ephAPk).length + (BitCodec.encode msg.pqRatchetMsg).length +
      (BitCodec.encode msg.aeadCt).length := by
    change ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++
      BitCodec.encode msg.hdr.spkId ++ BitCodec.encode msg.hdr.opkId? ++
      BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
      BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++
      BitCodec.encode msg.aeadCt).length = _
    simp only [List.length_append]
  have b1 := bEnc_bytes_le h1; have b2 := bEnc_bytes_le h2; have b3 := bEnc_bytes_le h3
  have b4 := bEnc_bytes_le h4; have b5 := bEnc_bytes_le h5; have b6 := bEnc_bytes_le h6
  rw [h0, hu32, hu32]; bound_solve

/-- `respOnOutW` guarantees `NoDhSecretsAuth r` and `(bEnc (rdec q r)).length ≤ 36000000`. -/
theorem respOnOutW_noDh_and_len {S : Setup} {w M idx N0 : ℕ} (q : AuthQuery S)
    {r : authRespAtomicTy.denote}
    (h : AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M idx N0 _ respOnOutW) r) :
    NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 36000000 := by
  have hb := @pbLen_of_sat_bC w M idx N0
  have hM : ∀ {k : ℕ+} {bs : Bytes},
      AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) bMaxM) bs →
      bs.length ≤ 116508 := fun hs => hb (c := 116508) hs
  have hPair : ∀ (k : ℕ) (_ : k < 31) {a b : Bytes} {c1 c2 : ℕ},
      a.length ≤ c1 → b.length ≤ c2 → c1 ≤ 14563 → c2 ≤ 14563 →
      (BitCodec.encode k ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 36000000 := by
    intro k hk _ _ _ _ ha hb' _ _; have := bEnc_nat_le12 hk
    have := bEnc_bytes_le ha; have := bEnc_bytes_le hb'
    simp only [List.length_append]; bound_solve
  rcases r with ⟨⟩ | r
  · exact ⟨trivial, (bEnc_nat_le12 (k := 0) (by decide)).trans (by decide)⟩
  rcases r with ⟨a, b⟩ | r
  · exact ⟨trivial, hPair 1 (by decide) (hb h.1) (hb h.2) (by decide) (by decide)⟩
  rcases r with a | r
  · refine ⟨trivial, ?_⟩
    have := bEnc_bytes_le (hb h); have := bEnc_nat_le12 (k := 2) (by decide)
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode a).length ≤ 36000000
    simp only [List.length_append]; bound_solve
  rcases r with ⟨a, b⟩ | r
  · exact ⟨trivial, hPair 3 (by decide) (hb h.1) (hb h.2) (by decide) (by decide)⟩
  rcases r with bu | r
  · rcases bu with ⟨ik, spkId, spk, spkSig, opk?, pqId, pqPk, pqSig⟩
    obtain ⟨s1, -, s2, s3, sopk, -, s4, s5⟩ := h
    refine ⟨trivial, ?_⟩
    have hu32 : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
    have hopkL : (BitCodec.encode opk?).length ≤ 9 * 14563 + 50 := by
      cases opk? with
      | none => simp [BitCodec.encode]
      | some p =>
          have hp := bEnc_bytes_le (hb sopk.2)
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ _
          simp only [List.length_cons, List.length_append, hu32]; dsimp only at *; bound_solve
    have := bEnc_bytes_le (hb s1); have := bEnc_bytes_le (hb s2)
    have := bEnc_bytes_le (hb s3); have := bEnc_bytes_le (hb s4)
    have := bEnc_bytes_le (hb s5); have := bEnc_nat_le12 (k := 4) (by decide)
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode spkId ++
      BitCodec.encode spk ++ BitCodec.encode spkSig ++ BitCodec.encode opk? ++
      BitCodec.encode pqId ++ BitCodec.encode pqPk ++ BitCodec.encode pqSig)).length ≤ 36000000
    simp only [List.length_append, hu32]; dsimp only at *; bound_solve
  rcases r with msg | r
  · rcases msg with ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩
    obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := h
    have := bEnc_pkm_le (msg := ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩)
      (hb s1) (hb s2) (hM s3) (hb s4) (hb s5) (hb s6)
    have := bEnc_nat_le12 (k := 5) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (5 : ℕ) ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ 36000000
    simp only [List.length_append]; dsimp only at *; bound_solve
  rcases r with ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ | r
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := h
    have := bEnc_pkm_le (msg := ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩)
      (hb s1) (hb s2) (hM s3) (hb s4) (hb s5) (hb s6)
    have := bEnc_bytes_le (hb hd1); have := bEnc_bytes_le (hb hd2)
    have := bEnc_bytes_le (hb hd3); have := bEnc_bytes_le (hb hrk)
    have := bEnc_bytes_le (hb hck); have := bEnc_nat_le12 (k := 6) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : PreKeyMsg)).length ≤ 36000000
    simp only [List.length_append]; dsimp only at *; bound_solve
  rcases r with ⟨⟩ | r
  · exact ⟨trivial, (bEnc_nat_le12 (k := 7) (by decide)).trans (by decide)⟩
  rcases r with ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | r
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := h
    have := bEnc_bytes_le (hb hd1); have := bEnc_bytes_le (hb hd2)
    have := bEnc_bytes_le (hb hd3); have := bEnc_bytes_le (hb hrk)
    have := bEnc_bytes_le (hb hck); have := bEnc_bytes_le (hb hpt)
    have := bEnc_nat_le12 (k := 8) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
      BitCodec.encode pt).length ≤ 36000000
    simp only [List.length_append]; dsimp only at *; bound_solve
  rcases r with ⟨d1, d2, d3⟩ | r
  · obtain ⟨hd1, hd2, hd3⟩ := h
    have := bEnc_bytes_le (hb hd1); have := bEnc_bytes_le (hb hd2)
    have := bEnc_bytes_le (hb hd3); have := bEnc_nat_le12 (k := 9) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3)).length ≤ 36000000
    simp only [List.length_append]; dsimp only at *; bound_solve
  rcases r with ⟨a, b⟩ | _
  · exact ⟨trivial, hPair 10 (by decide) (hb h.1) (hb h.2) (by decide) (by decide)⟩
  · exact False.elim h

/-- `respOffOutW` guarantees `NoDhSecretsAuth r` and `(bEnc (rdec q r)).length ≤ 2720`. -/
theorem respOffOutW_noDh_and_len {S : Setup} {w M idx N0 : ℕ} (q : AuthQuery S)
    {r : authRespAtomicTy.denote}
    (h : AbsVal.Sat pqBaseAbs w authRespAtomicTy (RShp.toAbsVal M idx N0 _ respOffOutW) r) :
    NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec q r)).length ≤ 2720 := by
  have hb := @pbLen_of_sat_bC w M idx N0
  rcases r with ⟨⟩ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (⟨d1, d2, d3⟩ | (⟨a, b⟩ | _)))))))))) <;>
    first | exact False.elim h | skip
  · exact ⟨trivial, (bEnc_nat_le12 (k := 0) (by decide)).trans (by decide)⟩
  · obtain ⟨hd1, hd2, hd3⟩ := h
    have := bEnc_bytes_le (hb hd1); have := bEnc_bytes_le (hb hd2)
    have := bEnc_bytes_le (hb hd3); have := bEnc_nat_le12 (k := 9) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3)).length ≤ 2720
    simp only [List.length_append]; dsimp only at *; bound_solve
  · obtain ⟨ha, hb'⟩ := h
    have := bEnc_bytes_le (hb ha); have := bEnc_bytes_le (hb hb')
    have := bEnc_nat_le12 (k := 10) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 2720
    simp only [List.length_append]; dsimp only at *; bound_solve

/-! ## §3. Decidable Certifiers (`wpOk*`, `compLitsLeBI`, `check*`) & Shared Base Arms -/

@[expose] def wpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  decide (w.c0 ≤ c0) && decide (w.cM ≤ cM) && decide (w.cOn ≤ cOn) && (w.cOnM == 0) &&
    decide (w.cRo ≤ cRo) && decide (w.cCap ≤ cCap) && decide (w.cOn2 ≤ cOn2) &&
    (w.cRoM == 0) && (w.cCapM == 0)

@[expose] def wpOk (c0 cOn cRo cCap : ℕ) : WorkP → Bool := wpOkG c0 0 cOn 0 cRo cCap
@[expose] def wpOkQ (c0 cOn cOn2 cRo cCap : ℕ) : WorkP → Bool := wpOkG c0 0 cOn cOn2 cRo cCap
@[expose] def wpOkM (c0 cM cOn cRo cCap : ℕ) : WorkP → Bool := wpOkG c0 cM cOn 0 cRo cCap
@[expose] def wpOkFin (c0 cOn cOn2 : ℕ) : WorkP → Bool := wpOkG c0 0 cOn cOn2 0 0

@[expose] def exprLitsLeB (B : ℕ) : ∀ {Γ t}, Expr pqAtomicOps Γ t → Bool
  | _, _, .nat n => decide (n ≤ B)
  | _, _, .mulK k a => decide (k ≤ 1024) && exprLitsLeB B a
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ B) && exprLitsLeB B a
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .some a | _, _, .inl a | _, _, .inr a | _, _, .fst a | _, _, .snd a
  | _, _, .len a | _, _, .op _ a | _, _, .tconst a => exprLitsLeB B a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprLitsLeB B a && exprLitsLeB B b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprLitsLeB B c && exprLitsLeB B a && exprLitsLeB B b

theorem exprNatLitsOk_of_leB {B N0 : ℕ} (hB : B ≤ N0) :
    ∀ {Γ t} (e : Expr pqAtomicOps Γ t), exprLitsLeB B e = true → ExprNatLitsOk N0 e
  | _, _, .nat _, h => (of_decide_eq_true h).trans hB
  | _, _, .mulK _ a, h => by
      simp only [exprLitsLeB, Bool.and_eq_true] at h
      exact ⟨of_decide_eq_true h.1, exprNatLitsOk_of_leB hB a h.2⟩
  | _, _, .divK _ a, h | _, _, .modK _ a, h => by
      simp only [exprLitsLeB, Bool.and_eq_true] at h
      exact ⟨(of_decide_eq_true h.1).trans hB, exprNatLitsOk_of_leB hB a h.2⟩
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .not a, h | _, _, .some a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .len a, h | _, _, .op _ a, h
  | _, _, .tconst a, h => exprNatLitsOk_of_leB hB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .letE a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .tget a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      simp only [exprLitsLeB, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB a h.1, exprNatLitsOk_of_leB hB b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
      simp only [exprLitsLeB, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB c h.1.1, exprNatLitsOk_of_leB hB a h.1.2,
        exprNatLitsOk_of_leB hB b h.2⟩

/-- Decidable literal-bound checker for any `Iface` using `atomicBaseSamplers 0 Empty`. -/
@[expose] def compLitsLeBI {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (hSmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers 0 Empty) (B : ℕ) :
    ∀ {Γ t}, Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret e | _, _, .query _ e => exprLitsLeB B e
  | _, _, .sample sm e =>
      (match hSmp ▸ sm with | .index n => decide (n ≤ B) | _ => true) && exprLitsLeB B e
  | _, _, .bind c k => compLitsLeBI I hSmp B c && compLitsLeBI I hSmp B k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLitsLeB B e && compLitsLeBI I hSmp B c && compLitsLeBI I hSmp B d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      exprLitsLeB B e && compLitsLeBI I hSmp B bd
  | _, _, .consumeFirstM _ l p mk =>
      exprLitsLeB B l && compLitsLeBI I hSmp B p && exprLitsLeB B mk
  | _, _, .foldM _ l z f => exprLitsLeB B l && exprLitsLeB B z && compLitsLeBI I hSmp B f

theorem compNatLitsOk_of_leBI {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (hSmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers 0 Empty) {B N0 : ℕ} (hB : B ≤ N0) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compLitsLeBI I hSmp B c = true →
      CompNatLitsOk I N0 (fun s => AuthAtomicSmpOk N0 (hSmp ▸ s)) c
  | _, _, .ret e, h | _, _, .query _ e, h => exprNatLitsOk_of_leB hB e h
  | _, _, .sample sm e, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      refine ⟨?_, exprNatLitsOk_of_leB hB e h.2⟩
      dsimp only; have h1 := h.1; generalize hEq : hSmp ▸ sm = s; rw [hEq] at h1
      cases s with | index n => exact (of_decide_eq_true h1).trans hB | _ => trivial
  | _, _, .bind c k, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      exact ⟨compNatLitsOk_of_leBI I hSmp hB c h.1, compNatLitsOk_of_leBI I hSmp hB k h.2⟩
  | _, _, .ite e c d, h | _, _, .caseOpt e c d, h | _, _, .caseSum e c d, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB e h.1.1, compNatLitsOk_of_leBI I hSmp hB c h.1.2,
        compNatLitsOk_of_leBI I hSmp hB d h.2⟩
  | _, _, .iter _ e bd, h | _, _, .findM _ e bd, h | _, _, .anyM _ e bd, h
  | _, _, .mapM _ e bd, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB e h.1, compNatLitsOk_of_leBI I hSmp hB bd h.2⟩
  | _, _, .consumeFirstM _ l p mk, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB l h.1.1, compNatLitsOk_of_leBI I hSmp hB p h.1.2,
        exprNatLitsOk_of_leB hB mk h.2⟩
  | _, _, .foldM _ l z f, h => by
      simp only [compLitsLeBI, Bool.and_eq_true] at h
      exact ⟨exprNatLitsOk_of_leB hB l h.1.1, exprNatLitsOk_of_leB hB z h.1.2,
        compNatLitsOk_of_leBI I hSmp hB f h.2⟩

/-- Decidable literal-bound checker for `CompNatLitsOk` over `pqAuthPrimIface`. -/
@[expose] def compLitsLeB (B : ℕ) {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Bool :=
  compLitsLeBI pqAuthPrimIface rfl B c

theorem compNatLitsOk_of_leB {B N0 : ℕ} (hB : B ≤ N0) {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (h : compLitsLeB B c = true) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c :=
  compNatLitsOk_of_leBI pqAuthPrimIface rfl hB c h

theorem tagsSmall_std {N0 : ℕ} (hN : 1 ≤ N0) (ts : List FuelTag)
    (h : ∀ tg ∈ ts, tg = o1 ∨ tg = o1p ∨ tg = r1 ∨ tg = cK ∨ tg = c1) : TagsSmall N0 ts := by
  induction ts with
  | nil => trivial
  | cons tg tl ih =>
      refine ⟨?_, ih fun x hx => h x (.tail _ hx)⟩
      rcases h tg (.head _) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · trivial
      · exact hN

@[expose] def sentinelDecBytes (cap : ℕ) (bs : List Bool) : Bytes :=
  match BitCodec.decode (α := Bytes) bs with
  | some (x, _) => x
  | none => List.replicate (cap + 1) 0

theorem sentinelDecBytes_encode (cap : ℕ) (x : Bytes) :
    sentinelDecBytes cap (BitCodec.encode x) = x := by
  unfold sentinelDecBytes; have h := lawful_bytes x []; rw [List.append_nil] at h; rw [h]

theorem sentinelDecBytes_decode_some {cap : ℕ} {bs : List Bool} {c : Bytes}
    (hdec : sentinelDecBytes cap bs = c) (hlen : c.length ≤ cap) :
    ∃ c' tail, BitCodec.decode (α := Bytes) bs = some (c', tail) := by
  unfold sentinelDecBytes at hdec
  cases hd : BitCodec.decode (α := Bytes) bs with
  | none =>
      rw [hd] at hdec; have hrep := congrArg List.length hdec
      rw [List.length_replicate] at hrep; bound_solve
  | some p => exact ⟨p.1, p.2, rfl⟩

theorem snap_touched_lt_max (C : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max C (snap.touched.sup id + 1) :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

/-- Raw 1-arg lift without `canonAuthPrimC` (for fast `krfl` certificates). -/
@[expose] def rawPrimLift1 {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] b) :
    Comp pqAtomicOps pqAuthPrimIface [embedTy a] (embedTy b) :=
  mapComp tlAuthPrim c

theorem eval_initPrin_dom (F : AuthKindFuels) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1]
        (.cons (authStShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authStateTy .nat)
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => initPrin1KeyKB F st u)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (authStShpW nNext) && wpOk 8943625 0 0 0 w
     | _ => false) = true := by krfl

theorem eval_initPrin_short (F : AuthKindFuels) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [o1]
        (.cons (authStShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authStateTy .nat)
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => initPrin1KeyKB F st u)) with
     | some (_, _, []) => true | _ => false) = true := by krfl

theorem eval_initPrin_hon (F : AuthKindFuels) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1]
        (.cons (authStShpH n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authStateTy .nat)
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => initPrin1KeyKB F st u)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (authStShpH nNext)
     | _ => false) = true := by krfl

theorem eval_corrupt_dom (F : AuthKindFuels) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1, o1]
        (.cons (authStShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authStateTy .nat)
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => corruptKB F st u)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (authStShpW nNext) && wpOk 0 0 0 0 w
     | _ => false) = true := by krfl

theorem eval_corrupt_hon (F : AuthKindFuels) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1, o1]
        (.cons (authStShpH n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authStateTy .nat)
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => corruptKB F st u)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (authStShpH nNext)
     | _ => false) = true := by krfl

theorem eval_genOpk_dom (F : AuthKindFuels) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1]
        (.cons (authStShpW n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authStateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => genOpkKB F st x)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (authStShpW nNext) && wpOk 8943625 0 0 0 w
     | _ => false) = true := by krfl

theorem eval_genOpk_short (F : AuthKindFuels) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [o1]
        (.cons (authStShpW n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authStateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => genOpkKB F st x)) with
     | some (_, _, []) => true | _ => false) = true := by krfl

theorem eval_genOpk_hon (F : AuthKindFuels) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1]
        (.cons (authStShpH n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authStateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => genOpkKB F st x)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (authStShpH nNext)
     | _ => false) = true := by krfl

theorem eval_register_dom :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true []
        (.cons (authStShpW n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authStateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun sk => registerKB st sk)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (authStShpW nNext) && wpOk 75658426 0 0 0 w
     | _ => false) = true := by krfl

theorem eval_register_short :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true []
        (.cons (authStShpW n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authStateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun sk => registerKB st sk)) with
     | some (_, _, []) => true | _ => false) = true := by krfl

theorem eval_register_hon (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true []
        (.cons (authStShpH n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authStateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun sk => registerKB st sk)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (authStShpH nNext)
     | _ => false) = true := by krfl

theorem auth_lits_initPrin (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (rawPrimLift1 (a := .prod authStateTy .nat)
      (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => initPrin1KeyKB F st u)) = true := by krfl

theorem auth_lits_corrupt (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (rawPrimLift1 (a := .prod authStateTy .nat)
      (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun u => corruptKB F st u)) = true := by krfl

theorem auth_lits_genOpk (F : AuthKindFuels) :
    compLitsLeB (2 ^ 32) (rawPrimLift1 (a := .prod authStateTy (.prod .nat (.prod .nat .nat)))
      (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => genOpkKB F st x)) = true := by krfl

theorem auth_lits_register :
    compLitsLeB (2 ^ 32) (rawPrimLift1 (a := .prod authStateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
      (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun sk => registerKB st sk)) = true := by krfl

/-! ## §4. Shared `compQPred`, `costAtS`, & `bits` / `avlHeightCap` Helpers -/

/-- Decidable tag predicate over all `.query` nodes of a `Comp`. -/
@[expose] def compQPred {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (p : I.Tag → Bool) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Comp pqAtomicOps I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compQPred p c && compQPred p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compQPred p b

theorem compQPred_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : I.Tag → Bool) :
    ∀ {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps I Γ t),
      compQPred p (compRename ξ c) = compQPred p c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp_all [compRename, compQPred]

theorem mapQueryComp_eq_self_of_noQueriesB {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t),
      compQPred (fun _ => false) c = true → mapQueryComp fQ c = c := by
  intro Γ t c; induction c <;> simp_all [compQPred, mapQueryComp]

theorem compQFit_of_noQueriesB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compQPred (fun _ => false) c = true →
      ∀ ρ, compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => nomatch h
  | _, _, .bind c k, h, ρ => by
      simp only [compQPred, Bool.and_eq_true] at h
      exact ⟨compQFit_of_noQueriesB c h.1 ρ, fun x _ => compQFit_of_noQueriesB k h.2 (.cons x ρ)⟩
  | _, _, .ite e c d, h, ρ => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]; split_ifs
      · exact compQFit_of_noQueriesB c h.1 ρ
      · exact compQFit_of_noQueriesB d h.2 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_noQueriesB n h.1 ρ
      · exact compQFit_of_noQueriesB s h.2 (.cons _ ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_of_noQueriesB l h.1 (.cons _ ρ)
      · exact compQFit_of_noQueriesB r h.2 (.cons _ ρ)
  | _, _, .iter _ _ bd, h, _ => fun _ _ _ _ => compQFit_of_noQueriesB bd h _
  | _, _, .findM _ _ p, h, _ | _, _, .anyM _ _ p, h, _ | _, _, .mapM _ _ p, h, _
  | _, _, .consumeFirstM _ _ p _, h, _ => fun _ _ => compQFit_of_noQueriesB p h _
  | _, _, .foldM _ _ _ f, h, _ => fun _ _ _ _ _ _ => compQFit_of_noQueriesB f h _

@[expose] def isCanonTightTag (t : AuthPTag) : Bool := decide (t = canonAuthPTag tightWidths t)
@[expose] def nonCanonOverhead (t : AuthPTag) : ℕ := if isCanonTightTag t then 0 else 262144

theorem mapQueryComp_costAtS_le_add_queries {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Rng : I.Tag → Prop} (δ : I.Tag → ℕ)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hpure : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      (fQ g e).pureEval? ρ = none)
    (hfQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).cost ≤ (Comp.query g e).cost + δ g) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ),
      costAtS (mapQueryComp (fun g e => fQ g e) c) ρ ≤ costAtS c ρ + c.queries δ (fun _ => 0)
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => by
      simp only [mapQueryComp, costAtS, Comp.queries, Nat.add_zero]; exact le_rfl
  | _, _, .query g e, hg, ρ => (costAtS_le_cost (fQ g e) ρ).trans (hfQ g hg e)
  | _, _, .bind c k, h, ρ => by
      have hc := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ c h.1 ρ
      dsimp only [mapQueryComp, costAtS, Comp.queries]; rw [mapQueryComp_pureEval? fQ hpure c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · have := mapQueryComp_cost_le_add_queries δ fQ hfQ k h.2; bound_solve
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ k h.2 (.cons x ρ); bound_solve
  | _, _, .ite _ c d, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; split
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ c h.1 ρ; bound_solve
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ d h.2 ρ; bound_solve
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; rcases e.eval ρ with _ | x <;> dsimp only
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ n h.1 ρ; bound_solve
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ s h.2 (.cons x ρ); bound_solve
  | _, _, .caseSum e l r, h, ρ => by
      simp only [mapQueryComp, costAtS, Comp.queries]; rcases e.eval ρ with x | y <;> dsimp only
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ l h.1 (.cons x ρ); bound_solve
      · have := mapQueryComp_costAtS_le_add_queries δ fQ hpure hfQ r h.2 (.cons y ρ); bound_solve
  | _, _, .iter m e b, hb, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.iter m e b) hb
  | _, _, .findM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.findM K l p) hp
  | _, _, .anyM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.anyM K l p) hp
  | _, _, .mapM K l p, hp, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.mapM K l p) hp
  | _, _, .consumeFirstM K l p mk, hp, _ =>
      mapQueryComp_cost_le_add_queries δ fQ hfQ (.consumeFirstM K l p mk) hp
  | _, _, .foldM K l z f, hf, _ => mapQueryComp_cost_le_add_queries δ fQ hfQ (.foldM K l z f) hf

theorem canonAuthPrimC_costAtS_le_add_queries {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hM : QueriesIn (AuthPTagMax 32768) c) (ρ : Env Γ) :
    costAtS (canonAuthPrimC tightWidths c) ρ ≤
      costAtS c ρ + c.queries nonCanonOverhead (fun _ => 0) := by
  have hTW : tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  have hPN : ∀ a b : ℕ+, (a = b) ↔ (a.val = b.val) := fun _ _ => Subtype.ext_iff
  refine mapQueryComp_costAtS_le_add_queries nonCanonOverhead
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') g e)
    (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths
      (fun t' e' => .query (I := pqAuthPrimIface) t' e') (fun _ _ _ => rfl) g e ρ')
    (fun g hg e => ?_) c hM ρ
  refine (cost_canonAuthPTagQuery_overhead tightWidths
    (fun t' e' => .query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g e).trans ?_
  have hQ : (Comp.query (I := pqAuthPrimIface) g e).cost = e.cost + g.qCost := rfl
  rw [hQ]
  by_cases hEq : g = canonAuthPTag tightWidths g
  · have hNC : nonCanonOverhead g = 0 := by
      unfold nonCanonOverhead isCanonTightTag; rw [decide_eq_true hEq]; rfl
    rw [hNC]
    rcases g with g | g <;> cases g <;> (
      dsimp only [canonAuthPTag] at hEq; cases hEq
      dsimp only [canonAuthPTag, AutoPqCanonMiscRen.canonAuthPTagOverhead,
        AutoPqCanonMiscRen.widenPBEOverhead]
      try simp only [and_self, ↓reduceIte]
      omega)
  · have hNC : nonCanonOverhead g = 262144 := by
      unfold nonCanonOverhead isCanonTightTag; rw [decide_eq_false hEq]; rfl
    rw [hNC]
    rcases g with g | g <;> cases g <;>
      dsimp only [AuthPTagMax, canonAuthPTag, AutoPqCanonMiscRen.canonAuthPTagOverhead,
        AutoPqCanonMiscRen.widenPBEOverhead, AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at hg ⊢ <;>
      (try split_ifs) <;> (try simp only [hPN, hTW] at *) <;> omega

section DispatchCostAtS

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig}
  {S : Setup}
  {a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out}
  {a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out}
  {a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out}
  {a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out}
  {a8 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out}
  {a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out}
  {a10 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out}
  {a11 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out}

theorem dispatchAuthQ_v1_costAtS_ro_eq (s : sTy.denote) (sec : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roQuery sec)
    costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons s (.cons qv .nil)) = costAtS a8 (.cons sec (.cons s (.cons qv .nil))) + 18 := by
  intro qv; dsimp only [dispatchAuthQ]
  repeat rw [costAtS_caseSum_inr _ _ _ _ _ rfl]
  rw [costAtS_caseSum_inl _ _ _ _ _ rfl,
    compRename_costAtS _ a8 (.cons sec (.cons s (.cons qv .nil))) _ (fun {_} v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w)]
  simp only [Expr.cost, Expr.v0]; bound_solve

theorem dispatchAuthQ_v1_costAtS_roRoot_eq (s : sTy.denote) (rk dh : Bytes) :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc (.roRootQuery rk dh)
    costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons s (.cons qv .nil)) = costAtS a9 (.cons (rk, dh) (.cons s (.cons qv .nil))) + 20 := by
  intro qv; dsimp only [dispatchAuthQ]
  repeat rw [costAtS_caseSum_inr _ _ _ _ _ rfl]
  rw [costAtS_caseSum_inl _ _ _ _ _ rfl,
    compRename_costAtS _ a9 (.cons (rk, dh) (.cons s (.cons qv .nil))) _ (fun {_} v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w)]
  simp only [Expr.cost, Expr.v0]; bound_solve

theorem dispatchAuthQ_v1_costAtS_kind1_congr
    {a0' a1' : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out}
    {a2' : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out}
    {a3' : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out}
    {a4' a5' : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out}
    {a6' a7' : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out}
    {a8' : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out}
    {a9' : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out}
    {a10' : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out}
    {a11' : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out}
    (s : sTy.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) (h8 : a8 = a8') (h9 : a9 = a9') :
    let qv : authQueryAtomicTy.denote := (authCodec S).qenc q
    costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons s (.cons qv .nil)) =
      costAtS (dispatchAuthQ (.var (.succ .zero)) a0' a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11')
        (.cons s (.cons qv .nil)) := by
  cases q with
  | roQuery _ => dsimp only; rw [dispatchAuthQ_v1_costAtS_ro_eq, dispatchAuthQ_v1_costAtS_ro_eq, h8]
  | roRootQuery _ _ =>
      dsimp only; rw [dispatchAuthQ_v1_costAtS_roRoot_eq, dispatchAuthQ_v1_costAtS_roRoot_eq, h9]
  | _ => simp [authQueryKind] at hk

end DispatchCostAtS

theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem bits_K_cap_le_three_q_succ (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
  have hCap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have := Nat.min_le_right b.q_on b.q_total
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total; bound_solve
  exact (bits_mono hCap).trans (Nat.succ_le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero _)))

theorem bits_le_div16_add_7 (x : ℕ) : bits x ≤ x / 16 + 7 := by
  have hk : ∀ m : ℕ, 16 * (m + 1) ≤ 2 ^ (m + 6) := by
    intro m; induction m with
    | zero => decide
    | succ r ih => rw [show r + 1 + 6 = (r + 6) + 1 by bound_solve, Nat.pow_succ]; bound_solve
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · decide
  · have hlt : Nat.log 2 x < x / 16 + 6 :=
      (Nat.log_lt_iff_lt_pow (by decide) (by bound_solve)).mpr
        (lt_of_lt_of_le (by bound_solve) (hk (x / 16)))
    unfold bits; bound_solve

theorem avlHeightCap_le_two_bits_add_two (cap : ℕ) : avlHeightCap cap ≤ 2 * bits cap + 2 := by
  unfold avlHeightCap; bound_solve

/-! ## §5. Generic `mapQueryComp` & `canonAuthPrimC` Transport -/

@[expose] def authPTagInRangeB (W : CanonWidths) : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) | .inl (.sigVerify m) => decide (m.val ≤ W.sig.val)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ W.hkdf.val)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) => decide (W.spqrP.val ≤ p.val ∧ W.spqrC.val ≤ c.val)
  | .inr (.spqrInitRecv p c) => decide (W.spqrP.val ≤ p.val ∧ c.val ≤ W.spqrRecvC.val)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ W.dmk.val)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ W.encA.val ∧ m.val ≤ W.encM.val ∧ W.encC.val ≤ c.val)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ W.decA.val ∧ c.val ≤ W.decC.val ∧ W.decM.val ≤ m.val)

@[expose] def canonDomCast (W : CanonWidths) (g : AuthPTag) (x : g.dom.denote) :
    (canonAuthPTag W g).dom.denote := by rcases g with g | g <;> cases g <;> exact x

@[expose] def canonCodCast (W : CanonWidths) (g : AuthPTag) (y : g.cod.denote) :
    (canonAuthPTag W g).cod.denote := by rcases g with g | g <;> cases g <;> exact y

private theorem authPTagInRangeB_ok (W : CanonWidths) (g : AuthPTag)
    (h : authPTagInRangeB W g = true) : AuthPTagInRange W g := by
  rcases g with g | g <;> cases g <;> simp_all [authPTagInRangeB, AuthPTagInRange]

private theorem queriesIn_of_compQPred {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {p : I.Tag → Bool} {P : I.Tag → Prop} (hp : ∀ g, p g = true → P g) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compQPred p c = true → QueriesIn P c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, h => hp g h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      exact ⟨queriesIn_of_compQPred hp c h.1, queriesIn_of_compQPred hp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_of_compQPred hp b h

theorem compQFit_mono_I {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ), compQFit A Q₁ c ρ → compQFit A Q₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h => ⟨compQFit_mono_I hQ c ρ h.1, fun x hx => compQFit_mono_I hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite e c d, ρ, h => by
      dsimp only [compQFit] at h ⊢; split_ifs at h ⊢
      · exact compQFit_mono_I hQ c ρ h
      · exact compQFit_mono_I hQ d ρ h
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ with
      | none => rw [he] at h; exact compQFit_mono_I hQ n ρ h
      | some x => rw [he] at h; exact compQFit_mono_I hQ s (.cons x ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ with
      | inl x => rw [he] at h; exact compQFit_mono_I hQ l (.cons x ρ) h
      | inr x => rw [he] at h; exact compQFit_mono_I hQ r (.cons x ρ) h
  | _, _, .iter _ _ b, ρ, h => fun k hk a ha => compQFit_mono_I hQ b (.cons a ρ) (h k hk a ha)
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h | _, _, .mapM _ _ b, ρ, h
  | _, _, .consumeFirstM _ _ b _, ρ, h => fun x hx => compQFit_mono_I hQ b (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h => fun k hk x hx a ha => compQFit_mono_I hQ f (.cons x (.cons a ρ)) (h k hk x hx a ha)

private theorem envFitsW_cons {w : ℕ} {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {x : a.denote} {ρ : Env Γ} (hx : ValFitsW w sEnc a x) (hρ : EnvFitsW w sEnc ρ) :
    EnvFitsW w sEnc (.cons x ρ) := ⟨hx, hρ⟩

private theorem ioFits_of_le {w n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hio : n ≤ 2 ^ 22) :
    Fits w (opFitsK * w * (n + 1)) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h1 : 16 * w ≤ 16 * 192 := Nat.mul_le_mul_left 16 hw192
  have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hio 1)
  exact h2.trans_lt ((by decide : 16 * 192 * (2 ^ 22 + 1) < 2 ^ 64).trans_le h64)

private theorem castPB_fits {w : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) (ρ : Env Γ) (hf : exprFitsW w sEnc e ρ) :
    exprFitsW w sEnc (castPB h e) ρ := by cases h; exact hf

private theorem castPB_work {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (f : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → ℕ)
    (e : Expr pqAtomicOps Γ (PBT a)) (ρ : Env Γ) :
    exprWork f (castPB h e) ρ = exprWork f e ρ := by cases h; rfl

private theorem widenPBE_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {k M : ℕ+}
    (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ)
    (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ) (hB : (e.eval ρ).length ≤ 2 ^ 25) :
    exprFitsW w sEnc (widenPBE k M e) ρ := by
  unfold widenPBE; split_ifs with h hlt
  · exact castPB_fits h e ρ hf
  · exact castPB_fits (k_add_pnatSub hlt) _ ρ
      ⟨hf, exprFitsW_val w sEnc e ρ hEnv hf,
        ioFits_of_le hw64 hw192 (by change ((e.eval ρ).length + 31) / 32 + 1 + (((e.eval ρ).length + 31) / 32 + 1) ≤ 2 ^ 22; bound_solve)⟩
  · have : k.val ≠ M.val := fun heq => h (Subtype.ext heq); bound_solve

private theorem widenPBE_work {w : ℕ} {k M : ℕ+} (hk : k.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenPBE k M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenPBE; split_ifs with h hlt
  · rw [castPB_work]; bound_solve
  · rw [castPB_work]; dsimp only [exprWork]
    have hE : (pqAuthEMF w).opX (.pbytesWiden k (CanonComp.pnatSub M k hlt)) (e.eval ρ) = 6 :=
      pqEMF_opX_pbytesWiden w k _ (e.eval ρ)
    rw [hE]
  · have : k.val ≠ M.val := fun heq => h (Subtype.ext heq); bound_solve

private theorem widenSigDom_eval {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom; split_ifs with h
  · subst h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSigDom_work {w : ℕ} {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenSigDom m M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenSigDom; split_ifs with h
  · subst h; exact Nat.le_add_right _ 6
  · dsimp only [exprWork]
    have := widenPBE_work (w := w) hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    dsimp only [exprWork] at this; bound_solve

private theorem widenSigDom_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {m M : ℕ+}
    (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ)
    (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ) (hB : (e.eval ρ).2.1.length ≤ 2 ^ 25) :
    exprFitsW w sEnc (widenSigDom m M e) ρ := by
  unfold widenSigDom; split_ifs with h
  · subst h; exact hf
  · exact ⟨hf, trivial, widenPBE_fits hw64 hw192 hm _ (.cons (e.eval ρ) ρ)
      (envFitsW_cons (exprFitsW_val w sEnc e ρ hEnv hf) hEnv) trivial hB, trivial⟩

private theorem widenSpqrRecvDom_eval {c M : ℕ+} (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom; split_ifs with h
  · subst h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenSpqrRecvDom_work {w : ℕ} {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenSpqrRecvDom c M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenSpqrRecvDom; split_ifs with h
  · subst h; exact Nat.le_add_right _ 6
  · dsimp only [exprWork]
    have := widenPBE_work (w := w) hc (.snd (.var .zero)) (.cons (e.eval ρ) ρ)
    dsimp only [exprWork] at this; bound_solve

private theorem widenSpqrRecvDom_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {c M : ℕ+}
    (hc : c.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ)
    (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ) (hB : (e.eval ρ).2.length ≤ 2 ^ 25) :
    exprFitsW w sEnc (widenSpqrRecvDom c M e) ρ := by
  unfold widenSpqrRecvDom; split_ifs with h
  · subst h; exact hf
  · exact ⟨hf, trivial, widenPBE_fits hw64 hw192 hc _ (.cons (e.eval ρ) ρ)
      (envFitsW_cons (exprFitsW_val w sEnc e ρ hEnv hf) hEnv) trivial hB⟩

private theorem widenDmkDom_eval {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom; split_ifs with h
  · subst h; rfl
  · dsimp only [Expr.eval, Env.get]; rcases he : e.eval ρ with ⟨_, _ | _⟩
    · rfl
    · exact Prod.ext rfl (congrArg some (widenPBE_eval hs _ _))

private theorem widenDmkDom_work {w : ℕ} {s M : ℕ+} (hs : s.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenDmkDom s M e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 6 := by
  unfold widenDmkDom; split_ifs with h
  · subst h; exact Nat.le_add_right _ 6
  · dsimp only [exprWork, Expr.eval]
    have hget : ((Env.cons (e.eval ρ) ρ).get Var.zero).2 = (e.eval ρ).2 := rfl
    rw [hget]; cases (e.eval ρ).2 with
    | none => dsimp only [Option.elim]; bound_solve
    | some bs =>
        dsimp only [Option.elim]
        have := widenPBE_work (w := w) hs (.var .zero) (.cons (t := PBT s) bs (.cons (e.eval ρ) ρ))
        dsimp only [exprWork] at this; bound_solve

private theorem widenDmkDom_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {s M : ℕ+}
    (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ)
    (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ)
    (hB : match (e.eval ρ).2 with | none => True | some bs => bs.length ≤ 2 ^ 25) :
    exprFitsW w sEnc (widenDmkDom s M e) ρ := by
  unfold widenDmkDom; split_ifs with h
  · subst h; exact hf
  · have hv := exprFitsW_val w sEnc e ρ hEnv hf
    refine ⟨hf, trivial, trivial, ?_⟩
    dsimp only [exprFitsW, Expr.eval]
    have hget : ((Env.cons (e.eval ρ) ρ).get Var.zero).2 = (e.eval ρ).2 := rfl
    rw [hget]; cases he : (e.eval ρ).2 with
    | none => exact trivial
    | some bs =>
        have hbs : ValFitsW w sEnc (PBT s) bs := by have h2 := hv.2; rwa [he] at h2
        have hB' : bs.length ≤ 2 ^ 25 := by rwa [he] at hB
        exact widenPBE_fits hw64 hw192 hs (.var .zero) (.cons (t := PBT s) bs (.cons (e.eval ρ) ρ))
          (envFitsW_cons hbs (envFitsW_cons hv hEnv)) trivial hB'

private theorem widenAeadDom_eval {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (ρ : Env Γ) : (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

private theorem widenAeadDom_work {w : ℕ} {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (widenAeadDom a b A B e) ρ ≤ exprWork (pqAuthEMF w).opX e ρ + 12 := by
  unfold widenAeadDom; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact Nat.le_add_right _ 12
  · dsimp only [exprWork]
    have h1 := widenPBE_work (w := w) ha (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    have h2 := widenPBE_work (w := w) hb (.snd (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    dsimp only [exprWork] at h1 h2; bound_solve

private theorem widenAeadDom_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {a b A B : ℕ+}
    (ha : a.val ≤ A.val) (hb : b.val ≤ B.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b))))
    (ρ : Env Γ) (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ)
    (hB1 : (e.eval ρ).2.1.length ≤ 2 ^ 25) (hB2 : (e.eval ρ).2.2.length ≤ 2 ^ 25) :
    exprFitsW w sEnc (widenAeadDom a b A B e) ρ := by
  unfold widenAeadDom; split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact hf
  · have hv := exprFitsW_val w sEnc e ρ hEnv hf
    exact ⟨hf, trivial,
      widenPBE_fits hw64 hw192 ha _ (.cons (e.eval ρ) ρ) (envFitsW_cons hv hEnv) trivial hB1,
      widenPBE_fits hw64 hw192 hb _ (.cons (e.eval ρ) ρ) (envFitsW_cons hv hEnv) trivial hB2⟩

private theorem gsupp_mapQueryComp_sub {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} (A : AnsPred I)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hQ1 : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ)
      (y : (I.cod g).denote), y ∈ gsupp I A (wireEval (fQ g e) ρ) → A g (e.eval ρ) y) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ) (y : t.denote),
      y ∈ gsupp I A (wireEval (mapQueryComp (fun g e => fQ g e) c) ρ) →
      y ∈ gsupp I A (wireEval c ρ) := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _ _ hy; exact hy
  | query g e =>
      intro hg ρ y hy
      exact (AutoV3.PipelineTransport.gsupp_query_iff A g (e.eval ρ) y).2 (hQ1 g hg e ρ y hy)
  | bind c k ihc ihk =>
      intro h ρ y hy; obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
      exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2
        ⟨x, ihc h.1 ρ x hx, ihk h.2 (.cons x ρ) y hyx⟩
  | ite e c d ihc ihd =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      split_ifs at hy ⊢ <;> [exact ihc h.1 ρ y hy; exact ihd h.2 ρ y hy]
  | caseOpt e n s ihn ihs =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hy; exact ihn h.1 ρ y hy
      | some x => rw [he] at hy; exact ihs h.2 (.cons x ρ) y hy
  | caseSum e l r ihl ihr =>
      intro h ρ y hy; dsimp only [mapQueryComp, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hy; exact ihl h.1 (.cons x ρ) y hy
      | inr x => rw [he] at hy; exact ihr h.2 (.cons x ρ) y hy
  | iter n e bd ihb =>
      intro h ρ y hy; have h' : QueriesIn Rng bd := h; clear h
      dsimp only [mapQueryComp, wireEval] at hy ⊢; generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hy
      | succ _ ih =>
          obtain ⟨a, ha, hya⟩ := mem_gsupp_bind hy
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨a, ihb h' (.cons x0 ρ) a ha, ih y a hya⟩
  | findM K l p ihp | anyM K l p ihp =>
      intro h ρ y hy; have h' : QueriesIn Rng p := h; clear h
      dsimp only [mapQueryComp, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨b, hb, hyb⟩ := mem_gsupp_bind hy
          refine (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨b, ihp h' (.cons x ρ) b hb, ?_⟩
          cases b <;> [exact ih y hyb; exact hyb]
  | mapM K l f ihf =>
      intro h ρ y hy; have h' : QueriesIn Rng f := h; clear h
      dsimp only [mapQueryComp, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨y1, hy1, hrest⟩ := mem_gsupp_bind hy; obtain ⟨ys, hys, hpure⟩ := mem_gsupp_bind hrest
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2
            ⟨y1, ihf h' (.cons x ρ) y1 hy1,
              (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨ys, ih ys hys, hpure⟩⟩
  | consumeFirstM K l p mk ihp =>
      intro h ρ y hy; have h' : QueriesIn Rng p := h; clear h
      dsimp only [mapQueryComp, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨b, hb, hyb⟩ := mem_gsupp_bind hy
          refine (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨b, ihp h' (.cons x ρ) b hb, ?_⟩
          cases b
          · obtain ⟨r, hr, hpure⟩ := mem_gsupp_bind hyb
            exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨r, ih r hr, hpure⟩
          · exact hyb
  | foldM K l z f ihf =>
      intro h ρ y hy; have h' : QueriesIn Rng f := h; clear h
      dsimp only [mapQueryComp, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨a, ha, hya⟩ := mem_gsupp_bind hy
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2
            ⟨a, ihf h' (.cons x (.cons z0 ρ)) a ha, ih y a hya⟩

private theorem compFitsW_mapQueryComp_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {Rng : I.Tag → Prop} (A : AnsPred I) (Sm : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hG : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ)
      (y : (I.cod g).denote), y ∈ gsupp I A (wireEval (fQ g e) ρ) → A g (e.eval ρ) y)
    (hQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      EnvFitsW w sEnc ρ → compFitsW w sEnc A (.query g e) ρ → Sm g (e.eval ρ) →
      compFitsW w sEnc A (fQ g e) ρ) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ), EnvFitsW w sEnc ρ →
      compFitsW w sEnc A c ρ → compQFit A Sm c ρ →
      compFitsW w sEnc A (mapQueryComp (fun g e => fQ g e) c) ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _ _ hF _; exact hF
  | query g e => intro hg ρ hEnv hF hSm; exact hQ g hg e ρ hEnv hF hSm
  | bind c k ihc ihk =>
      intro h ρ hEnv hF hSm
      refine ⟨ihc h.1 ρ hEnv hF.1 hSm.1, fun x hx => ?_⟩
      have hx1 := gsupp_mapQueryComp_sub A fQ hG c h.1 ρ x hx
      exact ⟨(hF.2 x hx1).1, ihk h.2 (.cons x ρ) (envFitsW_cons (hF.2 x hx1).1 hEnv) (hF.2 x hx1).2 (hSm.2 x hx1)⟩
  | ite e c d ihc ihd =>
      intro h ρ hEnv hF hSm; dsimp only [mapQueryComp, compFitsW, compQFit] at hF hSm ⊢
      refine ⟨hF.1, ?_⟩; split_ifs at hF hSm ⊢
      · exact ihc h.1 ρ hEnv hF.2 hSm
      · exact ihd h.2 ρ hEnv hF.2 hSm
  | caseOpt e n s ihn ihs =>
      intro h ρ hEnv hF hSm; dsimp only [mapQueryComp, compFitsW, compQFit] at hF hSm ⊢
      have hval := exprFitsW_val w sEnc e ρ hEnv hF.1
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | none => rw [he] at hF hSm; exact ihn h.1 ρ hEnv hF.2 hSm
      | some x => rw [he] at hF hSm hval; exact ihs h.2 (.cons x ρ) (envFitsW_cons hval hEnv) hF.2 hSm
  | caseSum e l r ihl ihr =>
      intro h ρ hEnv hF hSm; dsimp only [mapQueryComp, compFitsW, compQFit] at hF hSm ⊢
      have hval := exprFitsW_val w sEnc e ρ hEnv hF.1
      refine ⟨hF.1, ?_⟩; cases he : e.eval ρ with
      | inl x => rw [he] at hF hSm hval; exact ihl h.1 (.cons x ρ) (envFitsW_cons hval hEnv) hF.2 hSm
      | inr x => rw [he] at hF hSm hval; exact ihr h.2 (.cons x ρ) (envFitsW_cons hval hEnv) hF.2 hSm
  | iter n e bd ihb =>
      intro h ρ hEnv hF hSm
      refine ⟨hF.1, hF.2.1, fun k hk a ha => ?_⟩
      have ha1 := gsupp_mapQueryComp_sub A fQ hG (.iter k e bd) h ρ a ha
      exact ⟨(hF.2.2 k hk a ha1).1,
        ihb h (.cons a ρ) (envFitsW_cons (hF.2.2 k hk a ha1).1 hEnv) (hF.2.2 k hk a ha1).2 (hSm k hk a ha1)⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      intro h ρ hEnv hF hSm; have hlv := exprFitsW_val w sEnc l ρ hEnv hF.2.1
      exact ⟨hF.1, hF.2.1, fun x hx =>
        ih h (.cons x ρ) (envFitsW_cons (hlv.2 x (List.mem_of_mem_take hx)) hEnv) (hF.2.2 x hx) (hSm x hx)⟩
  | consumeFirstM _ l _ _ ih =>
      intro h ρ hEnv hF hSm; have hlv := exprFitsW_val w sEnc l ρ hEnv hF.2.1
      exact ⟨hF.1, hF.2.1, fun x hx =>
        ⟨ih h (.cons x ρ) (envFitsW_cons (hlv.2 x (List.mem_of_mem_take hx)) hEnv)
          (hF.2.2 x hx).1 (hSm x hx), (hF.2.2 x hx).2⟩⟩
  | foldM K l z f ihf =>
      intro h ρ hEnv hF hSm; have hlv := exprFitsW_val w sEnc l ρ hEnv hF.2.1
      refine ⟨hF.1, hF.2.1, hF.2.2.1, fun k hk x hx acc hacc => ?_⟩
      have hacc1 : acc ∈ gsupp I A
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have hs := gsupp_mapQueryComp_sub A fQ hG (.foldM k (.take (.nat k) l) z f) h ρ acc
        simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hs
          (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      have hE := hF.2.2.2 k hk x hx acc hacc1
      exact ⟨hE.1, ihf h (.cons x (.cons acc ρ))
        (envFitsW_cons (hlv.2 x (List.mem_of_getElem? hx)) (envFitsW_cons hE.1 hEnv))
        hE.2 (hSm k hk x hx acc hacc1)⟩

private theorem compQFit_mapQueryComp_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hG : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ)
      (y : (I.cod g).denote), y ∈ gsupp I A (wireEval (fQ g e) ρ) → A g (e.eval ρ) y)
    (hQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      Q g (e.eval ρ) → compQFit A Q (fQ g e) ρ) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A Q (mapQueryComp (fun g e => fQ g e) c) ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _ _; trivial
  | query g e => intro hg ρ hq; exact hQ g hg e ρ hq
  | bind c k ihc ihk =>
      intro h ρ hq
      exact ⟨ihc h.1 ρ hq.1, fun x hx =>
        ihk h.2 (.cons x ρ) (hq.2 x (gsupp_mapQueryComp_sub A fQ hG c h.1 ρ x hx))⟩
  | ite e c d ihc ihd =>
      intro h ρ hq; dsimp only [mapQueryComp, compQFit] at hq ⊢
      split_ifs at hq ⊢ <;> [exact ihc h.1 ρ hq; exact ihd h.2 ρ hq]
  | caseOpt e n s ihn ihs =>
      intro h ρ hq; dsimp only [mapQueryComp, compQFit] at hq ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hq; exact ihn h.1 ρ hq
      | some x => rw [he] at hq; exact ihs h.2 (.cons x ρ) hq
  | caseSum e l r ihl ihr =>
      intro h ρ hq; dsimp only [mapQueryComp, compQFit] at hq ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hq; exact ihl h.1 (.cons x ρ) hq
      | inr x => rw [he] at hq; exact ihr h.2 (.cons x ρ) hq
  | iter n e bd ihb =>
      intro h ρ hq k hk a ha
      exact ihb h (.cons a ρ) (hq k hk a (gsupp_mapQueryComp_sub A fQ hG (.iter k e bd) h ρ a ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro h ρ hq x hx; exact ih h (.cons x ρ) (hq x hx)
  | foldM K l z f ihf =>
      intro h ρ hq k hk x hx acc hacc
      have hacc1 : acc ∈ gsupp I A
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have hs := gsupp_mapQueryComp_sub A fQ hG (.foldM k (.take (.nat k) l) z f) h ρ acc
        simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hs
          (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      exact ihf h (.cons x (.cons acc ρ)) (hq k hk x hx acc hacc1)

private theorem sSup_le_of_le {S₁ S₂ : Set ℕ} (hle : ∀ a ∈ S₁, ∃ b ∈ S₂, a ≤ b) (hF : S₂.Finite) :
    sSup S₁ ≤ sSup S₂ := by
  by_cases hne : S₁.Nonempty
  · exact csSup_le hne fun a ha => let ⟨_, hb, hab⟩ := hle a ha; hab.trans (le_csSup hF.bddAbove hb)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _

private theorem dynX_mapQueryComp_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} (A : AnsPred I) (W1 W2 : SiteD pqAtomicOps I)
    (hF : W1.f = W2.f) (hS : W1.s = W2.s) (hfin : GsuppFiniteAll I A)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hG : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ)
      (y : (I.cod g).denote), y ∈ gsupp I A (wireEval (fQ g e) ρ) → A g (e.eval ρ) y)
    (hQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      dynX A W1 (fQ g e) ρ ≤ exprWork W2.f e ρ + W2.q g (e.eval ρ)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn Rng c → ∀ (ρ : Env Γ),
      dynX A W1 (mapQueryComp (fun g e => fQ g e) c) ρ ≤ dynX A W2 c ρ := by
  intro Γ t c; induction c with
  | ret _ => intro _ _; dsimp only [mapQueryComp, dynX]; rw [hF]
  | sample _ _ => intro _ _; dsimp only [mapQueryComp, dynX]; rw [hF, hS]
  | query g e => intro hg ρ; exact hQ g hg e ρ
  | bind c k ihc ihk =>
      intro h ρ; dsimp only [mapQueryComp, dynX]
      refine Nat.add_le_add (ihc h.1 ρ) (sSup_le_of_le ?_ ((hfin (wireEval c ρ)).image _))
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, gsupp_mapQueryComp_sub A fQ hG c h.1 ρ x hx, rfl⟩, ihk h.2 (.cons x ρ)⟩
  | ite e c d ihc ihd =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      split_ifs <;> [exact Nat.add_le_add_left (ihc h.1 ρ) _; exact Nat.add_le_add_left (ihd h.2 ρ) _]
  | caseOpt e n s ihn ihs =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (ihn h.1 ρ) _
      | some x => exact Nat.add_le_add_left (ihs h.2 (.cons x ρ)) _
  | caseSum e l r ihl ihr =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (ihl h.1 (.cons x ρ)) _
      | inr x => exact Nat.add_le_add_left (ihr h.2 (.cons x ρ)) _
  | iter n e bd ihb =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_le_of_le ?_ ?_)) _
      · rintro _ ⟨k, hk, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, a, gsupp_mapQueryComp_sub A fQ hG (.iter k e bd) h ρ a ha, rfl⟩, ihb h (.cons a ρ)⟩
      · refine ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin (_root_.ReductionDsl.iterM (fun a => wireEval bd (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A W2 bd (.cons a ρ))).subset ?_
        rintro _ ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      exact Nat.add_le_add_left (Compile.DynSites.loopX_mono K (l.eval ρ) _ _ fun x _ => ihp h (.cons x ρ)) _
  | consumeFirstM K l p mk ihp =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      exact Nat.add_le_add_left (Compile.DynSites.loopX_mono K (l.eval ρ) _ _
        fun x _ => Nat.add_le_add_right (ihp h (.cons x ρ)) _) _
  | foldM K l z f ihf =>
      intro h ρ; dsimp only [mapQueryComp, dynX]; rw [hF]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_le_of_le ?_ ?_)) _
      · rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have hacc1 : acc ∈ gsupp I A
            (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := by
          have hs := gsupp_mapQueryComp_sub A fQ hG (.foldM k (.take (.nat k) l) z f) h ρ acc
          simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hs
            (by simpa only [mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using hacc)
        exact ⟨_, ⟨k, hk, x, hx, acc, hacc1, rfl⟩, ihf h (.cons x (.cons acc ρ))⟩
      · refine ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX A W2 f (.cons x (.cons acc ρ)))).subset ?_
        rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

private theorem pqPrimRawAns_canon (W : CanonWidths) (g : AuthPTag) (x : g.dom.denote) (y : g.cod.denote) :
    pqPrimRawAns (canonAuthPTag W g) (canonDomCast W g x) (canonCodCast W g y) ↔ pqPrimRawAns g x y := by
  have hEnc : ∀ (t : AuthPTag) (u : t.dom.denote) (v : t.cod.denote),
      Native.Layout.layEnc sEnc (Native.PqAnsBridge.pqAuthPrimAnsBridge.codLay t) v =
        BitCodec.encode (Native.PqAnsBridge.authPTagAnsFwd t u v) := fun t u v => by
    have h1 := Native.PqAnsBridge.authPTagLay_layEnc_primAnswer t u
      (Native.PqAnsBridge.authPTagAnsFwd t u v)
    rwa [Native.PqAnsBridge.authPTag_dec_ansFwd] at h1
  have hCap : auAuthPrimCapG authAnsCap (canonAuthPTag W g) = auAuthPrimCapG authAnsCap g := by
    rcases g with g | g <;> cases g <;> rfl
  have hEq : (Native.Layout.layEnc sEnc
        (Native.PqAnsBridge.pqAuthPrimAnsBridge.codLay (canonAuthPTag W g)) (canonCodCast W g y)).length =
      (Native.Layout.layEnc sEnc (Native.PqAnsBridge.pqAuthPrimAnsBridge.codLay g) y).length := by
    rw [hEnc (canonAuthPTag W g) (canonDomCast W g x) (canonCodCast W g y), hEnc g x y]
    rcases g with g | g <;> cases g <;> rfl
  change (Native.Layout.layEnc sEnc
        (Native.PqAnsBridge.pqAuthPrimAnsBridge.codLay (canonAuthPTag W g)) (canonCodCast W g y)).length ≤
      auAuthPrimCapG authAnsCap (canonAuthPTag W g) ↔
    (Native.Layout.layEnc sEnc (Native.PqAnsBridge.pqAuthPrimAnsBridge.codLay g) y).length ≤
      auAuthPrimCapG authAnsCap g
  rw [hEq, hCap]

private theorem pqPrimShortRawAns_canon (W : CanonWidths) (g : AuthPTag) (x : g.dom.denote)
    (y : g.cod.denote) :
    pqPrimShortRawAns (canonAuthPTag W g) (canonDomCast W g x) (canonCodCast W g y) ↔
      pqPrimShortRawAns g x y :=
  and_congr (by rcases g with g | g <;> cases g <;> exact Iff.rfl) (pqPrimRawAns_canon W g x y)

private theorem valFitsW_cod_canon (W : CanonWidths) {w : ℕ} (g : AuthPTag) (y : g.cod.denote) :
    ValFitsW w sEnc g.cod y → ValFitsW w sEnc (canonAuthPTag W g).cod (canonCodCast W g y) := by
  rcases g with g | g
  · cases g <;> exact id
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ | aeadEnc _ _ _ => exact id
    | spqrInitSend _ _ => rcases y with _ | ⟨_, _ | _, _⟩ <;> exact id
    | spqrInitRecv _ _ => rcases y with _ | ⟨_, _ | _⟩ <;> exact id
    | aeadDec _ _ _ => cases y <;> exact id

private theorem gsupp_canonPTagQ_sub (W : CanonWidths) (A : AnsPred pqAuthPrimIface)
    (hA : ∀ g x y, A (canonAuthPTag W g) (canonDomCast W g x) (canonCodCast W g y) ↔ A g x y)
    {Γ} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (y : g.cod.denote)
    (hy : y ∈ gsupp pqAuthPrimIface A
      (wireEval (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ)) :
    A g (e.eval ρ) y := by
  have hQ1 : ∀ (t : AuthPTag) (e' : Expr pqAtomicOps Γ t.dom) (v : t.cod.denote),
      v ∈ gsupp pqAuthPrimIface A (wireEval (.query t e') ρ) → A t (e'.eval ρ) v :=
    fun t e' _ hv => gsupp_query_inr_subset A t (e'.eval ρ) hv
  rcases g with g | g
  · cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        exact hQ1 _ e y hy
    | sigSign m =>
        have h1 := hQ1 (.inl (.sigSign W.sig)) (widenSigDom m W.sig e) y hy
        rw [widenSigDom_eval hg] at h1; exact (hA (.inl (.sigSign m)) (e.eval ρ) y).1 h1
    | sigVerify m =>
        have h1 := hQ1 (.inl (.sigVerify W.sig)) (widenSigDom m W.sig e) y hy
        rw [widenSigDom_eval hg] at h1; exact (hA (.inl (.sigVerify m)) (e.eval ρ) y).1 h1
    | hkdfDerive96 m =>
        have h1 := hQ1 (.inl (.hkdfDerive96 W.hkdf)) (widenPBE m W.hkdf e) y hy
        rw [widenPBE_eval hg] at h1; exact (hA (.inl (.hkdfDerive96 m)) (e.eval ρ) y).1 h1
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hQ1 _ e y hy
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with h
        · rcases h with ⟨rfl, rfl⟩; exact hQ1 (.inr (.spqrInitSend _ _)) e y hy
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have hz' := (hA (.inr (.spqrInitSend p c)) (e.eval ρ) z).1
            (hQ1 (.inr (.spqrInitSend W.spqrP W.spqrC)) e z hz)
          rcases z with _ | ⟨_, _, _⟩
          · simpa [Expr.eval, Env.get] using hz'
          · simpa [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2] using hz'
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hp
        · subst hp
          have h1 := hQ1 (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) (widenSpqrRecvDom c W.spqrRecvC e) y hy
          rw [widenSpqrRecvDom_eval hg.2] at h1; exact (hA (.inr (.spqrInitRecv W.spqrP c)) (e.eval ρ) y).1 h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have hz' := hQ1 (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) (widenSpqrRecvDom c W.spqrRecvC e) z hz
          rw [widenSpqrRecvDom_eval hg.2] at hz'
          have hz'' := (hA (.inr (.spqrInitRecv p c)) (e.eval ρ) z).1 hz'
          rcases z with _ | ⟨_, _⟩
          · simpa [Expr.eval, Env.get] using hz''
          · simpa [Expr.eval, Env.get, widenPBE_eval hg.1] using hz''
    | deriveMsgKeys s =>
        have h1 := hQ1 (.inr (.deriveMsgKeys W.dmk)) (widenDmkDom s W.dmk e) y hy
        rw [widenDmkDom_eval hg] at h1; exact (hA (.inr (.deriveMsgKeys s)) (e.eval ρ) y).1 h1
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hc
        · subst hc
          have h1 := hQ1 (.inr (.aeadEnc W.encA W.encM W.encC)) (widenAeadDom a m W.encA W.encM e) y hy
          rw [widenAeadDom_eval hg.1 hg.2.1] at h1; exact (hA (.inr (.aeadEnc a m W.encC)) (e.eval ρ) y).1 h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have hz' := hQ1 (.inr (.aeadEnc W.encA W.encM W.encC)) (widenAeadDom a m W.encA W.encM e) z hz
          rw [widenAeadDom_eval hg.1 hg.2.1] at hz'
          simpa [Expr.eval, Env.get, widenPBE_eval hg.2.2] using (hA (.inr (.aeadEnc a m c)) (e.eval ρ) z).1 hz'
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery] at hy; split_ifs at hy with hm
        · subst hm
          have h1 := hQ1 (.inr (.aeadDec W.decA W.decC W.decM)) (widenAeadDom a c W.decA W.decC e) y hy
          rw [widenAeadDom_eval hg.1 hg.2.1] at h1; exact (hA (.inr (.aeadDec a c W.decM)) (e.eval ρ) y).1 h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have hz' := hQ1 (.inr (.aeadDec W.decA W.decC W.decM)) (widenAeadDom a c W.decA W.decC e) z hz
          rw [widenAeadDom_eval hg.1 hg.2.1] at hz'
          have hz'' := (hA (.inr (.aeadDec a c m)) (e.eval ρ) z).1 hz'
          rcases z with _ | _
          · simpa [Expr.eval, Env.get] using hz''
          · simpa [Expr.eval, Env.get, widenPBE_eval hg.2.2] using hz''

private theorem compFitsW_canonPTagQ_dom (W : CanonWidths) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (hEnv : EnvFitsW w sEnc ρ)
    (hF : compFitsW w sEnc pqPrimRawAns (.query g e) ρ) (hSm : AuthPTagDomSmall g (e.eval ρ)) :
    compFitsW w sEnc pqPrimRawAns
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ := by
  have hfe := hF.1; have hval := hF.2; have hA := pqPrimRawAns_canon W
  have hVC := valFitsW_cod_canon W (w := w)
  have hOutB : ∀ (t : AuthPTag) (x : t.dom.denote) (y : t.cod.denote), pqPrimRawAns t x y →
      AbsVal.Sat pqBaseAbs 64 t.cod (RShp.toAbsVal 0 0 0 t.cod (authPTagWorstOut t)) y :=
    fun t x y hy => authPTagWorstOut_ok (w := 64) (M := 0) (idx := 0) (N0 := 0) t x y hy
  have hLe25 : ∀ {k : ℕ+} {c : ℕ} {bs : Bytes}, c ≤ 2 ^ 25 →
      AbsVal.Sat pqBaseAbs 64 (PB k) (RShp.toAbsVal 0 0 0 (PB k) (bC c)) bs → bs.length ≤ 2 ^ 25 :=
    fun hc hs => (pbLen_of_sat_bC hs).trans hc
  rcases g with g | g
  · cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps => exact hF
    | sigSign m =>
        exact ⟨widenSigDom_fits hw64 hw192 hg e ρ hEnv hfe hSm,
          fun y hy => hval y ((hA (.inl (.sigSign m)) (e.eval ρ) y).1 (by rwa [widenSigDom_eval hg] at hy))⟩
    | sigVerify m =>
        exact ⟨widenSigDom_fits hw64 hw192 hg e ρ hEnv hfe hSm,
          fun y hy => hval y ((hA (.inl (.sigVerify m)) (e.eval ρ) y).1 (by rwa [widenSigDom_eval hg] at hy))⟩
    | hkdfDerive96 m =>
        exact ⟨widenPBE_fits hw64 hw192 hg e ρ hEnv hfe hSm,
          fun y hy => hval y ((hA (.inl (.hkdfDerive96 m)) (e.eval ρ) y).1 (by rwa [widenPBE_eval hg] at hy))⟩
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hF
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; exact hF
        · refine ⟨⟨hfe, fun y hy => hVC (.inr (.spqrInitSend p c)) y
              (hval y ((hA (.inr (.spqrInitSend p c)) (e.eval ρ) y).1 hy))⟩, fun y hy => ?_⟩
          have hyA := (hA (.inr (.spqrInitSend p c)) (e.eval ρ) y).1
            (gsupp_query_inr_subset pqPrimRawAns (.inr (.spqrInitSend W.spqrP W.spqrC)) (e.eval ρ) hy)
          have hvy := hVC (.inr (.spqrInitSend p c)) y (hval y hyA)
          refine ⟨hvy, trivial, ?_⟩
          rcases y with _ | ⟨a, b, d⟩
          · trivial
          · have hs := hOutB (.inr (.spqrInitSend p c)) (e.eval ρ) (some (a, b, d)) hyA
            let ρ1 := Env.cons (t := .prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) (a, b, d)
              (.cons (t := .opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) (some (a, b, d)) ρ)
            exact ⟨widenPBE_fits hw64 hw192 hg.1 (.fst (.var .zero)) ρ1 (envFitsW_cons hvy (envFitsW_cons hvy hEnv))
                trivial (hLe25 (by decide) hs.1), trivial,
              widenPBE_fits hw64 hw192 hg.2 (.snd (.snd (.var .zero))) ρ1 (envFitsW_cons hvy (envFitsW_cons hvy hEnv))
                trivial (hLe25 (by decide) hs.2.2)⟩
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery]
        have hev := widenSpqrRecvDom_eval hg.2 e ρ
        have hwf := widenSpqrRecvDom_fits hw64 hw192 hg.2 e ρ hEnv hfe hSm
        split_ifs with hp
        · subst hp
          exact ⟨hwf, fun y hy => hVC (.inr (.spqrInitRecv W.spqrP c)) y
            (hval y ((hA (.inr (.spqrInitRecv W.spqrP c)) (e.eval ρ) y).1 (by rwa [hev] at hy)))⟩
        · refine ⟨⟨hwf, fun y hy => hVC (.inr (.spqrInitRecv p c)) y
              (hval y ((hA (.inr (.spqrInitRecv p c)) (e.eval ρ) y).1 (by rwa [hev] at hy)))⟩, fun y hy => ?_⟩
          have hyA := (hA (.inr (.spqrInitRecv p c)) (e.eval ρ) y).1
            (by rw [← hev]; exact gsupp_query_inr_subset pqPrimRawAns (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) _ hy)
          have hvy := hVC (.inr (.spqrInitRecv p c)) y (hval y hyA)
          refine ⟨hvy, trivial, ?_⟩
          rcases y with _ | ⟨a, b⟩
          · trivial
          · have hs := hOutB (.inr (.spqrInitRecv p c)) (e.eval ρ) (some (a, b)) hyA
            exact ⟨widenPBE_fits hw64 hw192 hg.1 (.fst (.var .zero))
                (.cons (t := .prod (PBT W.spqrP) (.opt (PBT 32))) (a, b)
                  (.cons (t := .opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) (some (a, b)) ρ))
                (envFitsW_cons hvy (envFitsW_cons hvy hEnv)) trivial (hLe25 (by decide) hs.1), trivial⟩
    | deriveMsgKeys s =>
        exact ⟨widenDmkDom_fits hw64 hw192 hg e ρ hEnv hfe hSm,
          fun y hy => hval y ((hA (.inr (.deriveMsgKeys s)) (e.eval ρ) y).1 (by rwa [widenDmkDom_eval hg] at hy))⟩
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery]
        have hev := widenAeadDom_eval hg.1 hg.2.1 e ρ
        have hwf := widenAeadDom_fits hw64 hw192 hg.1 hg.2.1 e ρ hEnv hfe hSm.1 hSm.2
        split_ifs with hc
        · subst hc
          exact ⟨hwf, fun y hy => hval y ((hA (.inr (.aeadEnc a m W.encC)) (e.eval ρ) y).1 (by rwa [hev] at hy))⟩
        · refine ⟨⟨hwf, fun y hy => hval y ((hA (.inr (.aeadEnc a m c)) (e.eval ρ) y).1 (by rwa [hev] at hy))⟩,
            fun y hy => ?_⟩
          have hyA := (hA (.inr (.aeadEnc a m c)) (e.eval ρ) y).1
            (by rw [← hev]; exact gsupp_query_inr_subset pqPrimRawAns (.inr (.aeadEnc W.encA W.encM W.encC)) _ hy)
          have hvy := hVC (.inr (.aeadEnc a m c)) y (hval y hyA)
          exact ⟨hvy, widenPBE_fits hw64 hw192 hg.2.2 (.var .zero) (.cons (t := PBT W.encC) y ρ)
            (envFitsW_cons hvy hEnv) trivial (hLe25 (by decide) (hOutB (.inr (.aeadEnc a m c)) (e.eval ρ) y hyA))⟩
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery]
        have hev := widenAeadDom_eval hg.1 hg.2.1 e ρ
        have hwf := widenAeadDom_fits hw64 hw192 hg.1 hg.2.1 e ρ hEnv hfe hSm.1 hSm.2
        split_ifs with hm
        · subst hm
          exact ⟨hwf, fun y hy => hVC (.inr (.aeadDec a c W.decM)) y
            (hval y ((hA (.inr (.aeadDec a c W.decM)) (e.eval ρ) y).1 (by rwa [hev] at hy)))⟩
        · refine ⟨⟨hwf, fun y hy => hVC (.inr (.aeadDec a c m)) y
              (hval y ((hA (.inr (.aeadDec a c m)) (e.eval ρ) y).1 (by rwa [hev] at hy)))⟩, fun y hy => ?_⟩
          have hyA := (hA (.inr (.aeadDec a c m)) (e.eval ρ) y).1
            (by rw [← hev]; exact gsupp_query_inr_subset pqPrimRawAns (.inr (.aeadDec W.decA W.decC W.decM)) _ hy)
          have hvy := hVC (.inr (.aeadDec a c m)) y (hval y hyA)
          refine ⟨hvy, trivial, ?_⟩
          rcases y with _ | pt
          · trivial
          · exact widenPBE_fits hw64 hw192 hg.2.2 (.var .zero)
              (.cons (t := PBT W.decM) pt (.cons (t := .opt (PBT W.decM)) (some pt) ρ))
              (envFitsW_cons hvy (envFitsW_cons hvy hEnv)) trivial
              (hLe25 (by decide) (hOutB (.inr (.aeadDec a c m)) (e.eval ρ) (some pt) hyA))

private theorem compQFit_canonPTagQ (W : CanonWidths) (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop)
    (hQ : ∀ g x, Q g x → Q (canonAuthPTag W g) (canonDomCast W g x))
    {Γ} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) (hq : Q g (e.eval ρ)) :
    compQFit A Q (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ := by
  rcases g with g | g
  · cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps => exact hq
    | sigSign m => dsimp only [canonAuthPTagQuery, compQFit]; rw [widenSigDom_eval hg]; exact hQ (.inl (.sigSign m)) _ hq
    | sigVerify m => dsimp only [canonAuthPTagQuery, compQFit]; rw [widenSigDom_eval hg]; exact hQ (.inl (.sigVerify m)) _ hq
    | hkdfDerive96 m => dsimp only [canonAuthPTagQuery, compQFit]; rw [widenPBE_eval hg]; exact hQ (.inl (.hkdfDerive96 m)) _ hq
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hq
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; exact hq
        · exact ⟨hQ (.inr (.spqrInitSend p c)) _ hq, fun _ _ => trivial⟩
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hp
        · subst hp; dsimp only [compQFit]; rw [widenSpqrRecvDom_eval hg.2]; exact hQ (.inr (.spqrInitRecv W.spqrP c)) _ hq
        · exact ⟨by dsimp only [compQFit]; rw [widenSpqrRecvDom_eval hg.2]; exact hQ (.inr (.spqrInitRecv p c)) _ hq, fun _ _ => trivial⟩
    | deriveMsgKeys s =>
        dsimp only [canonAuthPTagQuery, compQFit]; rw [widenDmkDom_eval hg]; exact hQ (.inr (.deriveMsgKeys s)) _ hq
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hc
        · subst hc; dsimp only [compQFit]; rw [widenAeadDom_eval hg.1 hg.2.1]; exact hQ (.inr (.aeadEnc a m W.encC)) _ hq
        · exact ⟨by dsimp only [compQFit]; rw [widenAeadDom_eval hg.1 hg.2.1]; exact hQ (.inr (.aeadEnc a m c)) _ hq, fun _ _ => trivial⟩
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery]; split_ifs with hm
        · subst hm; dsimp only [compQFit]; rw [widenAeadDom_eval hg.1 hg.2.1]; exact hQ (.inr (.aeadDec a c W.decM)) _ hq
        · exact ⟨by dsimp only [compQFit]; rw [widenAeadDom_eval hg.1 hg.2.1]; exact hQ (.inr (.aeadDec a c m)) _ hq, fun _ _ => trivial⟩

private theorem finite_bytes_le : ∀ K : ℕ, {bs : Bytes | bs.length ≤ K}.Finite
  | 0 => (Set.finite_singleton []).subset fun bs hbs => by cases bs with | nil => rfl | cons _ _ => simp at hbs
  | K + 1 =>
      ((Set.finite_singleton []).union (Set.finite_iUnion fun b : UInt8 =>
        (finite_bytes_le K).image (b :: ·))).subset fun bs hbs => by
        cases bs with
        | nil => exact Or.inl rfl
        | cons b tl => exact Or.inr (Set.mem_iUnion.2 ⟨b, tl, by simpa using hbs, rfl⟩)

private theorem finite_opt {α : Type} {S : Set α} (hS : S.Finite) :
    {o : Option α | match o with | none => True | some x => x ∈ S}.Finite :=
  ((Set.finite_singleton none).union (hS.image some)).subset fun o ho => by
    cases o with | none => exact Or.inl rfl | some x => exact Or.inr ⟨x, ho, rfl⟩

private theorem gsuppFiniteAll_pqPrimRawAns : GsuppFiniteAll pqAuthPrimIface pqPrimRawAns := by
  refine gsupp_finite_of_ansFinite pqPrimRawAns fun g x => ?_
  have hB := finite_bytes_le 932067
  have hS : ∀ y, pqPrimRawAns g x y →
      AbsVal.Sat pqBaseAbs 64 g.cod (RShp.toAbsVal 0 0 0 g.cod (authPTagWorstOut g)) y :=
    fun y hy => authPTagWorstOut_ok (w := 64) (M := 0) (idx := 0) (N0 := 0) g x y hy
  have hLe : ∀ {k : ℕ+} {c : ℕ} {bs : Bytes}, c ≤ 932067 →
      AbsVal.Sat pqBaseAbs 64 (PB k) (RShp.toAbsVal 0 0 0 (PB k) (bC c)) bs → bs.length ≤ 932067 :=
    fun hc hs => (pbLen_of_sat_bC hs).trans hc
  rcases g with g | g
  · cases g with
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ =>
        exact hB.subset fun y hy => hLe (by decide) (hS y hy)
    | isCanonical | sigVerify _ => exact Set.toFinite _
    | kemKeyGen => exact (hB.prod hB).subset fun y hy => ⟨hLe (by decide) (hS y hy).1, hLe (by decide) (hS y hy).2⟩
    | kemEncaps =>
        exact (finite_opt (hB.prod hB)).subset fun y hy => by
          cases y with | none => trivial | some _ => exact ⟨hLe (by decide) (hS _ hy).1, hLe (by decide) (hS _ hy).2⟩
    | kemDecaps =>
        exact (finite_opt hB).subset fun y hy => by
          cases y with | none => trivial | some _ => exact hLe (by decide) (hS _ hy)
    | hkdfDerive96 _ =>
        exact (hB.prod (hB.prod hB)).subset fun y hy =>
          ⟨hLe (by decide) (hS y hy).1, hLe (by decide) (hS y hy).2.1, hLe (by decide) (hS y hy).2.2⟩
  · cases g with
    | rootCreateChain =>
        exact (hB.prod hB).subset fun y hy => ⟨hLe (by decide) (hS y hy).1, hLe (by decide) (hS y hy).2⟩
    | chainKdfSeed | chainKdfNext | aeadEnc _ _ _ =>
        exact hB.subset fun y hy => hLe (by decide) (hS y hy)
    | spqrInitSend _ _ =>
        exact (finite_opt (hB.prod ((finite_opt hB).prod hB))).subset fun y hy => by
          cases y with
          | none => trivial
          | some v =>
              refine ⟨hLe (by decide) (hS _ hy).1, ?_, hLe (by decide) (hS _ hy).2.2⟩
              cases hv : v.2.1 with
              | none => trivial
              | some _ => have hs := (hS _ hy).2.1; rw [hv] at hs; exact hLe (by decide) hs
    | spqrInitRecv _ _ =>
        exact (finite_opt (hB.prod (finite_opt hB))).subset fun y hy => by
          cases y with
          | none => trivial
          | some v =>
              refine ⟨hLe (by decide) (hS _ hy).1, ?_⟩
              cases hv : v.2 with
              | none => trivial
              | some _ => have hs := (hS _ hy).2; rw [hv] at hs; exact hLe (by decide) hs
    | deriveMsgKeys _ =>
        exact (hB.prod (hB.prod hB)).subset fun y hy =>
          ⟨hLe (by decide) (hS y hy).1, hLe (by decide) (hS y hy).2.1, hLe (by decide) (hS y hy).2.2⟩
    | aeadDec _ _ _ =>
        exact (finite_opt hB).subset fun y hy => by
          cases y with | none => trivial | some _ => exact hLe (by decide) (hS _ hy)

private theorem dynX_canonPTagQ_qW (W : CanonWidths) {w : ℕ} (A : AnsPred pqAuthPrimIface)
    (qW : ∀ t : AuthPTag, t.dom.denote → ℕ)
    (hBq : ∀ (t : AuthPTag) (x : t.dom.denote), qW (canonAuthPTag W t) (canonDomCast W t x) = qW t x)
    {Γ} (g : AuthPTag) (hg : AuthPTagInRange W g)
    (e : Expr pqAtomicOps Γ g.dom) (ρ : Env Γ) :
    dynX A ⟨(pqAuthEMF w).opX, fun _ _ => 6, qW⟩
        (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + (qW g (e.eval ρ) + 20) := by
  have hCs : ∀ {α : Type} {S : Set α} {f : α → ℕ} {B : ℕ}, (∀ a ∈ S, f a ≤ B) → sSup (f '' S) ≤ B := by
    intro _ S f B hB; by_cases hne : (f '' S).Nonempty
    · exact csSup_le hne fun _ ⟨a, ha, hEq⟩ => hEq ▸ hB a ha
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  rcases g with g | g
  · cases g with
    | x25519 | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        dsimp only [canonAuthPTagQuery, dynX]; bound_solve
    | sigSign m =>
        dsimp only [canonAuthPTagQuery, dynX]; rw [widenSigDom_eval hg]
        have := widenSigDom_work (w := w) hg e ρ; have hq := hBq (.inl (.sigSign m)) (e.eval ρ)
        dsimp only [canonAuthPTag, canonDomCast] at hq; rw [hq]; bound_solve
    | sigVerify m =>
        dsimp only [canonAuthPTagQuery, dynX]; rw [widenSigDom_eval hg]
        have := widenSigDom_work (w := w) hg e ρ; have hq := hBq (.inl (.sigVerify m)) (e.eval ρ)
        dsimp only [canonAuthPTag, canonDomCast] at hq; rw [hq]; bound_solve
    | hkdfDerive96 m =>
        dsimp only [canonAuthPTagQuery, dynX]; rw [widenPBE_eval hg]
        have := widenPBE_work (w := w) hg e ρ; have hq := hBq (.inl (.hkdfDerive96 m)) (e.eval ρ)
        dsimp only [canonAuthPTag, canonDomCast] at hq; rw [hq]; bound_solve
  · cases g with
    | rootCreateChain | chainKdfSeed | chainKdfNext => dsimp only [canonAuthPTagQuery, dynX]; bound_solve
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery]; split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; dsimp only [dynX]; bound_solve
        · dsimp only [dynX]; have hq := hBq (.inr (.spqrInitSend p c)) (e.eval ρ)
          dsimp only [canonAuthPTag, canonDomCast] at hq; rw [hq]
          have hpost : ∀ S : Set ((Ty.opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))).denote),
              sSup ((fun x => exprWork (pqAuthEMF w).opX
                (.caseOpt (.var .zero) .none (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero)))
                  (.pair (.fst (.snd (.var .zero))) (widenPBE W.spqrC c (.snd (.snd (.var .zero))))))))
                (.cons (t := .opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) x ρ)) '' S) ≤ 12 :=
            fun _ => hCs fun x _ => by
              cases x with
              | none => simp only [exprWork, Expr.eval, Env.get, Option.elim]; bound_solve
              | some v =>
                  simp only [exprWork, Expr.eval, Env.get, Option.elim]
                  let ρ1 := Env.cons (t := .prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))) v
                    (.cons (t := .opt (.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC)))) (some v) ρ)
                  have h1 := widenPBE_work (w := w) hg.1 (.fst (.var .zero)) ρ1
                  have h2 := widenPBE_work (w := w) hg.2 (.snd (.snd (.var .zero))) ρ1
                  simp only [exprWork, Nat.zero_add] at h1 h2 ⊢; exact Nat.add_le_add h1 h2
          exact (Nat.add_le_add_left (hpost _) _).trans (by bound_solve)
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery]
        have := widenSpqrRecvDom_work (w := w) hg.2 e ρ
        have hq := hBq (.inr (.spqrInitRecv p c)) (e.eval ρ); dsimp only [canonAuthPTag, canonDomCast] at hq
        split_ifs with hp
        · subst hp; dsimp only [dynX]; rw [widenSpqrRecvDom_eval hg.2, hq]; bound_solve
        · dsimp only [dynX]; rw [widenSpqrRecvDom_eval hg.2, hq]
          have hpost : ∀ S : Set ((Ty.opt (.prod (PBT W.spqrP) (.opt (PBT 32)))).denote),
              sSup ((fun x => exprWork (pqAuthEMF w).opX
                (.caseOpt (.var .zero) .none (.some (.pair (widenPBE W.spqrP p (.fst (.var .zero))) (.snd (.var .zero)))))
                (.cons (t := .opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) x ρ)) '' S) ≤ 6 :=
            fun _ => hCs fun x _ => by
              cases x with
              | none => simp only [exprWork, Expr.eval, Env.get, Option.elim]; bound_solve
              | some v =>
                  simp only [exprWork, Expr.eval, Env.get, Option.elim]
                  have h1 := widenPBE_work (w := w) hg.1 (.fst (.var .zero))
                    (.cons (t := .prod (PBT W.spqrP) (.opt (PBT 32))) v
                      (.cons (t := .opt (.prod (PBT W.spqrP) (.opt (PBT 32)))) (some v) ρ))
                  dsimp only [exprWork] at h1; bound_solve
          exact (Nat.add_le_add_left (hpost _) _).trans (by bound_solve)
    | deriveMsgKeys s =>
        dsimp only [canonAuthPTagQuery, dynX]; rw [widenDmkDom_eval hg]
        have := widenDmkDom_work (w := w) hg e ρ; have hq := hBq (.inr (.deriveMsgKeys s)) (e.eval ρ)
        dsimp only [canonAuthPTag, canonDomCast] at hq; rw [hq]; bound_solve
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery]
        have := widenAeadDom_work (w := w) hg.1 hg.2.1 e ρ
        have hq := hBq (.inr (.aeadEnc a m c)) (e.eval ρ); dsimp only [canonAuthPTag, canonDomCast] at hq
        split_ifs with hc
        · subst hc; dsimp only [dynX]; rw [widenAeadDom_eval hg.1 hg.2.1, hq]; bound_solve
        · dsimp only [dynX]; rw [widenAeadDom_eval hg.1 hg.2.1, hq]
          have hpost : ∀ S : Set (PBT W.encC).denote,
              sSup ((fun x => exprWork (pqAuthEMF w).opX (widenPBE W.encC c (.var .zero))
                (.cons (t := PBT W.encC) x ρ)) '' S) ≤ 6 := fun _ => hCs fun x _ => by
            have := widenPBE_work (w := w) hg.2.2 (.var .zero) (.cons (t := PBT W.encC) x ρ)
            dsimp only [exprWork] at this; bound_solve
          exact (Nat.add_le_add_left (hpost _) _).trans (by bound_solve)
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery]
        have := widenAeadDom_work (w := w) hg.1 hg.2.1 e ρ
        have hq := hBq (.inr (.aeadDec a c m)) (e.eval ρ); dsimp only [canonAuthPTag, canonDomCast] at hq
        split_ifs with hm
        · subst hm; dsimp only [dynX]; rw [widenAeadDom_eval hg.1 hg.2.1, hq]; bound_solve
        · dsimp only [dynX]; rw [widenAeadDom_eval hg.1 hg.2.1, hq]
          have hpost : ∀ S : Set (Ty.opt (PBT W.decM)).denote,
              sSup ((fun x => exprWork (pqAuthEMF w).opX
                (.caseOpt (.var .zero) .none (.some (widenPBE W.decM m (.var .zero))))
                (.cons (t := .opt (PBT W.decM)) x ρ)) '' S) ≤ 6 := fun _ => hCs fun x _ => by
            cases x with
            | none => simp only [exprWork, Expr.eval, Env.get, Option.elim]; bound_solve
            | some pt =>
                simp only [exprWork, Expr.eval, Env.get, Option.elim]
                have := widenPBE_work (w := w) hg.2.2 (.var .zero)
                  (.cons (t := PBT W.decM) pt (.cons (t := .opt (PBT W.decM)) (some pt) ρ))
                dsimp only [exprWork] at this; bound_solve
          exact (Nat.add_le_add_left (hpost _) _).trans (by bound_solve)

private theorem compOkAt_mapQueryComp_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {Rng : I.Tag → Prop} (A : AnsPred I)
    (Q Sm : ∀ g : I.Tag, (I.dom g).denote → Prop) (W1 W2 : SiteD pqAtomicOps I)
    (hF : W1.f = W2.f) (hS : W1.s = W2.s) (hfin : GsuppFiniteAll I A)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hG : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ)
      (y : (I.cod g).denote), y ∈ gsupp I A (wireEval (fQ g e) ρ) → A g (e.eval ρ) y)
    (hFit : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      EnvFitsW w sEnc ρ → compFitsW w sEnc A (.query g e) ρ → Sm g (e.eval ρ) →
      compFitsW w sEnc A (fQ g e) ρ)
    (hQ : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      Q g (e.eval ρ) → compQFit A Q (fQ g e) ρ)
    (hW : ∀ {Γ} (g : I.Tag), Rng g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
      dynX A W1 (fQ g e) ρ ≤ exprWork W2.f e ρ + W2.q g (e.eval ρ))
    {Γ t} (c : Comp pqAtomicOps I Γ t) (hIn : QueriesIn Rng c) {ρ : Env Γ} (hEnv : EnvFitsW w sEnc ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt I w A (fun g x => Q g x ∧ Sm g x) W2 c ρ P cap) :
    CompOkAt I w A Q W1 (mapQueryComp (fun g e => fQ g e) c) ρ P cap :=
  ⟨compFitsW_mapQueryComp_gen A Sm fQ hG hFit c hIn ρ hEnv hc.1 (compQFit_mono_I (fun _ _ h => h.2) c ρ hc.2.2.1),
   fun y hy => hc.2.1 y (gsupp_mapQueryComp_sub A fQ hG c hIn ρ y hy),
   compQFit_mapQueryComp_gen A Q fQ hG hQ c hIn ρ (compQFit_mono_I (fun _ _ h => h.1) c ρ hc.2.2.1),
   (dynX_mapQueryComp_gen A W1 W2 hF hS hfin fQ hG hW c hIn ρ).trans hc.2.2.2⟩

/-- Transport worst-case `CompOkAt` across `canonAuthPrimC tightWidths`. -/
theorem compOkAt_canonAuthPrimC_dom {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    (hQ : ∀ g x, Q g x → Q (canonAuthPTag tightWidths g) (canonDomCast tightWidths g x))
    {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hRng : compQPred (authPTagInRangeB tightWidths) c = true)
    {ρ : Env Γ} (hEnv : EnvFitsW w sEnc ρ) {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqAuthPrimIface w pqPrimRawAns (fun g x => Q g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns Q (pqPrimRawSiteD w) (canonAuthPrimC tightWidths c) ρ P cap :=
  compOkAt_mapQueryComp_gen pqPrimRawAns Q AuthPTagDomSmall (pqPrimRawSiteD w) (pqPrimRawSiteDPlus w)
    rfl rfl gsuppFiniteAll_pqPrimRawAns
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') g e)
    (fun g hg e ρ' y hy => gsupp_canonPTagQ_sub tightWidths pqPrimRawAns (pqPrimRawAns_canon tightWidths) g hg e ρ' y hy)
    (fun g hg e ρ' hE hF hSm => compFitsW_canonPTagQ_dom tightWidths hw64 hw192 g hg e ρ' hE hF hSm)
    (fun g hg e ρ' hq => compQFit_canonPTagQ tightWidths pqPrimRawAns Q hQ g hg e ρ' hq)
    (fun g hg e ρ' => dynX_canonPTagQ_qW tightWidths pqPrimRawAns (pqPrimBitsQ w)
      (fun t _ => by rcases t with t | t <;> cases t <;> rfl) g hg e ρ')
    c (queriesIn_of_compQPred (authPTagInRangeB_ok tightWidths) c hRng) hEnv hc

/-- Transport short-answer `compQFit` across `canonAuthPrimC tightWidths` + `reSampC`. -/
theorem compQFit_canonAuthPrimC_reSamp_short {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hRng : compQPred (authPTagInRangeB tightWidths) c = true) {ρ : Env Γ}
    (hq : compQFit pqPrimShortRawAns AuthPTagDomQ c ρ) :
    compQFit (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (pqPrimShortReSampAns w hw0)
      AuthPTagDomQ (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ := by
  let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  exact compQFit_reSampC_of f hSub pqPrimShortRawAns AuthPTagDomQ _ ρ
    (compQFit_mapQueryComp_gen pqPrimShortRawAns AuthPTagDomQ
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') g e)
      (fun g hg e ρ' y hy => gsupp_canonPTagQ_sub tightWidths pqPrimShortRawAns (pqPrimShortRawAns_canon tightWidths) g hg e ρ' y hy)
      (fun g hg e ρ' hq0 => compQFit_canonPTagQ tightWidths pqPrimShortRawAns AuthPTagDomQ
        (fun t _ => by rcases t with t | t <;> cases t <;> exact id) g hg e ρ' hq0)
      c (queriesIn_of_compQPred (authPTagInRangeB_ok tightWidths) c hRng) ρ hq)

/-- Transport honest `gsupp` postcondition across `canonAuthPrimC tightWidths` + `reSampC`. -/
theorem gsupp_canonAuthPrimC_reSamp_honest {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hRng : compQPred (authPTagInRangeB tightWidths) c = true) {ρ : Env Γ} {P : t.denote → Prop}
    (hP : ∀ y ∈ gsupp pqAuthPrimIface HonestPrimAnsR (wireEval c ρ), P y) :
    ∀ y ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) HonestPrimAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ), P y := by
  have hA : ∀ g x y, HonestPrimAnsR (canonAuthPTag tightWidths g)
      (canonDomCast tightWidths g x) (canonCodCast tightWidths g y) ↔ HonestPrimAnsR g x y := by
    intro g x y; rcases g with g | g <;> cases g <;> exact Iff.rfl
  let f : SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x z hz => (pqBaseSampFn_support_eq w hw0 s x) ▸ hz
  intro y hy
  exact hP y (gsupp_mapQueryComp_sub HonestPrimAnsR
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => .query (I := pqAuthPrimIface) t' e') g e)
    (fun g hg e ρ' y' hy' => gsupp_canonPTagQ_sub tightWidths HonestPrimAnsR hA g hg e ρ' y' hy')
    c (queriesIn_of_compQPred (authPTagInRangeB_ok tightWidths) c hRng) ρ y
    (gsupp_reSampC_subset f hSub HonestPrimAnsR _ ρ y hy))

theorem compOkAt_liftAuthPrim1_raw {w : ℕ} {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] b)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {P : (embedTy b).denote → Prop} {cap : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc argE ρ) (hw : exprWork W.f argE ρ = 0)
    (hc : CompOkAt pqAuthPrimIface w A Q W (rawPrimLift1 c) (.cons (argE.eval ρ) .nil) P cap) :
    CompOkAt pqAuthPrimIface w A Q W (liftAuthPrim1 c argE) ρ P cap := by
  change CompOkAt pqAuthPrimIface w A Q W (.bind (.ret argE) (compRename dropShadow0 (rawPrimLift1 c))) ρ P cap
  have h := compOkAt_bind (w1 := 0) (w2 := cap) hF
    (compOkAt_ret (P := fun x => x = argE.eval ρ) hf rfl hw.le)
    (fun x _ hx => by subst hx; exact compOkAt_compRename_eq dropShadow0 rfl hc)
  simpa [Nat.zero_add] using h

theorem wpOkG_eval {c0 cM cOn cOn2 cRo cCap : ℕ} {w : WorkP}
    (h : wpOkG c0 cM cOn cOn2 cRo cCap w = true) (F : AuthKindFuels) (M : ℕ) :
    w.eval F M ≤ c0 + cM * M + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) +
      cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) := by
  simp only [wpOkG, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hOn⟩, hOnM⟩, hRo⟩, hCap⟩, hOn2⟩, hRoM⟩, hCapM⟩ := h
  dsimp only [WorkP.eval]; rw [hOnM, hRoM, hCapM]
  have := Nat.mul_le_mul_right M hM; have := Nat.mul_le_mul_right F.K_on hOn
  have := Nat.mul_le_mul_right (F.K_on * F.K_on) hOn2; have := Nat.mul_le_mul_right F.K_ro hRo
  have := Nat.mul_le_mul hCap (avlHeightCap_le_two_bits_add_two F.K_cap); bound_solve

theorem wpOk_eval {c0 cOn cRo cCap : ℕ} {w : WorkP} (h : wpOk c0 cOn cRo cCap w = true)
    (F : AuthKindFuels) (M : ℕ) :
    w.eval F M ≤ c0 + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) := by
  have := wpOkG_eval h F M; bound_solve

theorem wpOkQ_eval {c0 cOn cOn2 cRo cCap : ℕ} {w : WorkP}
    (h : wpOkQ c0 cOn cOn2 cRo cCap w = true) (F : AuthKindFuels) (M : ℕ) :
    w.eval F M ≤ c0 + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) +
      cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) := by
  have := wpOkG_eval h F M; bound_solve

theorem wpOkM_eval {c0 cM cOn cRo cCap : ℕ} {w : WorkP}
    (h : wpOkM c0 cM cOn cRo cCap w = true) (F : AuthKindFuels) (M : ℕ) :
    w.eval F M ≤ c0 + cM * M + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) := by
  have := wpOkG_eval h F M; bound_solve

theorem wpOkFin_eval {c0 cOn cOn2 : ℕ} {w : WorkP}
    (h : wpOkFin c0 cOn cOn2 w = true) (F : AuthKindFuels) (M : ℕ) :
    w.eval F M ≤ c0 + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) := by
  have := wpOkG_eval h F M; bound_solve

/-! ## §6. Polymorphic `Iface` Certifiers & `AuthShadowWrapH` Combinators -/

theorem compOkAt_of_certI {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t}
    (P : RShp t → WorkP → Bool)
    (hCert : (match evalCompR I H true ts ε c with | some (s, wp, []) => P s wp | _ => false) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hPost : ∀ s wp, P s wp = true →
      (∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) y → OutP y) ∧ wp.eval F M ≤ cap) :
    CompOkAt I w A Q W c ρ OutP cap := by
  rcases he : evalCompR I H true ts ε c with _ | ⟨s, wp, _ | _⟩
  · simp [he] at hCert
  · simp only [he] at hCert; obtain ⟨hO, hW⟩ := hPost s wp hCert
    exact compOkAt_mono (compOkAt_of_evalCompR (I := I) hWf hCtx hH he hCaps hSm hLits ρ hF hρ) hO hW
  · simp [he] at hCert

theorem compOkAt_of_certI_ex {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t} (P : RShp t → Bool)
    (hCert : (match evalCompR I H true ts ε c with | some (s, _, []) => P s | _ => false) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop}
    (hPost : ∀ s, P s = true → ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) y → OutP y) :
    ∃ cap, CompOkAt I w A Q W c ρ OutP cap := by
  rcases he : evalCompR I H true ts ε c with _ | ⟨s, wp, _ | _⟩
  · simp [he] at hCert
  · simp only [he] at hCert
    exact ⟨wp.eval F M, compOkAt_mono (compOkAt_of_evalCompR (I := I) hWf hCtx hH he hCaps hSm hLits ρ hF hρ)
      (hPost s hCert) le_rfl⟩
  · simp [he] at hCert

@[expose] def checkWp1 {t} (outS : RShp t) (c0 c1 c2 c3 : ℕ) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => RShp.le t s outS && wpOk c0 c1 c2 c3 wp
  | _ => false

@[expose] def checkWp2 {t1 t2} (out1 : RShp t1) (out2 : RShp t2) (c0 c1 c2 c3 : ℕ) :
    Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => RShp.le t1 s.1 out1 && RShp.le t2 s.2 out2 && wpOk c0 c1 c2 c3 wp
  | _ => false

@[expose] def checkWpM {t} (outS : RShp t) (c0 cM cOn cRo cCap : ℕ) :
    Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => RShp.le t s outS && wpOkM c0 cM cOn cRo cCap wp
  | _ => false

@[expose] def checkFin (c0 cOn cOn2 : ℕ) : Option (RShp .bool × WorkP × List FuelTag) → Bool
  | some (_, wp, []) => wpOkFin c0 cOn cOn2 wp
  | _ => false

@[expose] def checkShort {t} : Option (RShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

@[expose] def checkHon1 {t} (outS : RShp t) : Option (RShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => RShp.le t s outS
  | _ => false

@[expose] def checkHon2 {t1 t2} (out1 : RShp t1) (out2 : RShp t2) :
    Option (RShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some (s, _, []) => RShp.le t1 s.1 out1 && RShp.le t2 s.2 out2
  | _ => false

theorem compOkAt_of_checkWp1 {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp1 outS c0 c1 c2 c3 (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → OutP y)
    (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt I w A Q W c ρ OutP cap :=
  compOkAt_of_certI I hWf hCtx hH (fun s wp => RShp.le t s outS && wpOk c0 c1 c2 c3 wp)
    hCert hCaps hSm hLits ρ hF hρ fun s wp hp => by
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y (RShp.toAbsVal_le t s outS hp.1) hy),
        (wpOk_eval hp.2 F M).trans hCapW⟩

theorem compOkAt_of_checkWp2 {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : (Ty.prod t1 t2).denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 →
      AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2 → OutP y)
    (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt I w A Q W c ρ OutP cap :=
  compOkAt_of_certI I (t := .prod t1 t2) (ts := ts) (ε := ε) (c := c) hWf hCtx hH
    (fun (s : RShp (.prod t1 t2)) wp => RShp.le t1 s.1 out1 && RShp.le t2 s.2 out2 && wpOk c0 c1 c2 c3 wp)
    (by rcases h : evalCompR I H true ts ε c with _ | ⟨_, _, _ | _⟩ <;> rw [h] at hCert <;> exact hCert)
    hCaps hSm hLits ρ hF hρ fun s wp hp => by
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun y hy => hOut y
        (AbsVal.sat_mono pqBaseAbs w t1 _ _ y.1 (RShp.toAbsVal_le t1 s.1 out1 hp.1.1) hy.1)
        (AbsVal.sat_mono pqBaseAbs w t2 _ _ y.2 (RShp.toAbsVal_le t2 s.2 out2 hp.1.2) hy.2),
        (wpOk_eval hp.2 F M).trans hCapW⟩

theorem compOkAt_of_checkWpM {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t}
    {outS : RShp t} {c0 cM cOn cRo cCap : ℕ}
    (hCert : checkWpM outS c0 cM cOn cRo cCap (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → OutP y)
    (hCapW : c0 + cM * M + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt I w A Q W c ρ OutP cap :=
  compOkAt_of_certI I hWf hCtx hH (fun s wp => RShp.le t s outS && wpOkM c0 cM cOn cRo cCap wp)
    hCert hCaps hSm hLits ρ hF hρ fun s wp hp => by
      simp only [Bool.and_eq_true] at hp
      exact ⟨fun y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y (RShp.toAbsVal_le t s outS hp.1) hy),
        (wpOkM_eval hp.2 F M).trans hCapW⟩

theorem compOkAt_of_checkFin {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ .bool} {c0 cOn cOn2 : ℕ}
    (hCert : checkFin c0 cOn cOn2 (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hCapW : c0 + cOn * F.K_on + cOn2 * (F.K_on * F.K_on) ≤ cap) :
    CompOkAt I w A Q W c ρ (fun _ => True) cap :=
  compOkAt_of_certI I (t := .bool) (ts := ts) (ε := ε) (c := c) hWf hCtx hH
    (fun _ wp => wpOkFin c0 cOn cOn2 wp)
    (by rcases h : evalCompR I H true ts ε c with _ | ⟨_, _, _ | _⟩ <;> rw [h] at hCert <;> exact hCert)
    hCaps hSm hLits ρ hF hρ fun _ wp hp => ⟨fun _ _ => trivial, (wpOkFin_eval hp F M).trans hCapW⟩

theorem compOkAt_of_checkHon1 {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t} {outS : RShp t}
    (hCert : checkHon1 outS (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → OutP y) :
    ∃ cap, CompOkAt I w A Q W c ρ OutP cap :=
  compOkAt_of_certI_ex I hWf hCtx hH (fun s => RShp.le t s outS) hCert hCaps hSm hLits ρ hF hρ
    fun s hs y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y (RShp.toAbsVal_le t s outS hs) hy)

theorem compOkAt_of_checkHon2 {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2}
    (hCert : checkHon2 out1 out2 (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : (Ty.prod t1 t2).denote → Prop}
    (hOut : ∀ y, AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 →
      AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2 → OutP y) :
    ∃ cap, CompOkAt I w A Q W c ρ OutP cap :=
  compOkAt_of_certI_ex I (t := .prod t1 t2) (ts := ts) (ε := ε) (c := c) hWf hCtx hH
    (fun (s : RShp (.prod t1 t2)) => RShp.le t1 s.1 out1 && RShp.le t2 s.2 out2)
    (by rcases h : evalCompR I H true ts ε c with _ | ⟨_, _, _ | _⟩ <;> rw [h] at hCert <;> exact hCert)
    hCaps hSm hLits ρ hF hρ fun s hs y hy => by
      simp only [Bool.and_eq_true] at hs
      exact hOut y (AbsVal.sat_mono pqBaseAbs w t1 _ _ y.1 (RShp.toAbsVal_le t1 s.1 out1 hs.1) hy.1)
        (AbsVal.sat_mono pqBaseAbs w t2 _ _ y.2 (RShp.toAbsVal_le t2 s.2 out2 hs.2) hy.2)

theorem compOkAt_of_checkShort {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w M N0 : ℕ} {F : AuthKindFuels} {H : RIfHooks I} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hCtx : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps I Γ t}
    (hCert : checkShort (evalCompR I H true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps I c) ts) (hSm : TagsSmall N0 ts) (hLits : CompNatLitsOk I N0 sOk c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt I w A Q W c ρ (fun _ => True) cap :=
  compOkAt_of_certI_ex I hWf hCtx hH (fun _ => true) hCert hCaps hSm hLits ρ hF hρ fun _ _ _ _ => trivial

@[expose] def fuelTagRaw (F : AuthKindFuels) : FuelTag → ℕ
  | .const k => k
  | .kOn 1 0 => F.K_on
  | .kOn 1 1 => F.K_on + 1
  | .kOn m c => m * F.K_on + c
  | .kRo 1 0 => F.K_ro
  | .kRo m c => m * F.K_ro + c
  | .kCap => avlHeightCap F.K_cap

theorem fuelTagRaw_le (F : AuthKindFuels) (tg : FuelTag) : fuelTagRaw F tg ≤ tg.eval F := by
  cases tg with
  | const _ | kCap => exact le_rfl
  | kOn m c =>
      rcases m with _ | _ | m
      · exact le_rfl
      · rcases c with _ | _ | c <;> simp [fuelTagRaw, FuelTag.eval]
      · exact le_rfl
  | kRo m c =>
      rcases m with _ | _ | m
      · exact le_rfl
      · rcases c with _ | c <;> simp [fuelTagRaw, FuelTag.eval]
      · exact le_rfl

theorem capsOk_of_rawEq {F : AuthKindFuels} {ks : List ℕ} {ts : List FuelTag}
    (h : ks = ts.map (fuelTagRaw F)) : CapsOk F ks ts := by
  subst h; induction ts with | nil => trivial | cons tg _ ih => exact ⟨fuelTagRaw_le F tg, ih⟩

@[expose] def renHead {S : Sig} {u : Ty S} {Γ : List (Ty S)} : ∀ {a}, Var [u] a → Var (u :: Γ) a
  | _, .zero => .zero

@[expose] def renHead2 {S : Sig} {u1 u2 : Ty S} {Γ : List (Ty S)} :
    ∀ {a}, Var [u1, u2] a → Var (u1 :: u2 :: Γ) a
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero

abbrev SyncInTy : Ty pqAtomicSig :=
  .prod (.list (.prod (PB 192) (.prod (PB 32) (.prod (PB 32) (PB 32)))))
    (.prod (.list (.prod (.prod (PB 32) (PB 32)) (.prod (PB 32) (PB 32)))) roBothAvlTy)

abbrev syncBodyC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} (cap : ℕ) :
    Comp pqAtomicOps I [SyncInTy] roBothAvlTy :=
  .bind (syncRoHeadB192C (I := I) cap (.fst .v0) (.fst (.snd (.snd .v0))))
    (.bind (syncRoHeadPair32C (I := I) cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))))
      (.ret (.pair .v1 .v0)))

theorem pullEnv_of_get {Δ : List (Ty pqAtomicSig)} (ρ : Env Δ) :
    ∀ {Γ : List (Ty pqAtomicSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ0 : Env Γ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ.get (ξ v) = ρ0.get v) → pullEnv ρ ξ = ρ0
  | [], _, .nil, _ => rfl
  | _ :: _, ξ, .cons _ ρ0, h =>
      congrArg₂ Env.cons (h .zero)
        (pullEnv_of_get ρ (fun _ v => ξ (.succ v)) ρ0 fun _ v => h (.succ v))

theorem compOkAt_liftM5Comp1_raw {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} {A_if : AtomicIface T}
    (tl : TagLift I A_if) {w : ℕ} {A : AnsPred A_if.toIface}
    {Q : ∀ g : A_if.toIface.Tag, (A_if.toIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps A_if.toIface}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I [a] b)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {P : (embedTy b).denote → Prop} {cap : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc argE ρ) (hw : exprWork W.f argE ρ = 0)
    (hc : CompOkAt A_if.toIface w A Q W (mapComp tl c) (.cons (argE.eval ρ) .nil) P cap) :
    CompOkAt A_if.toIface w A Q W (liftM5Comp1 tl c argE) ρ P cap := by
  unfold liftM5Comp1
  refine compOkAt_mono (cap := 0 + cap) ?_ (fun _ h => h) (by bound_solve)
  exact compOkAt_bind hF (compOkAt_ret (P := fun x => x = argE.eval ρ) hf rfl hw.le) fun x _ hx => by
    subst hx
    exact compOkAt_compRename_eq (Γ := [embedTy a]) (Δ := embedTy a :: Γ) (fun | .zero => .zero) rfl hc

theorem compOkAt_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {P : (r.prod σR).denote → Prop} {cap : ℕ}
    (hF : EnvFitsW w sEnc (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))
    (harm : CompOkAt I w A Q W arm (.cons av (.cons sR ρ)) P cap) :
    CompOkAt I w A Q W (shadowArmC arm) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ))
      (fun u => P (u.1, u.2.1) ∧ u.2.2 = sH) cap := by
  unfold shadowArmC
  refine compOkAt_mono (cap := 0 + (cap + 0)) ?_ (fun _ h => h) (by bound_solve)
  refine compOkAt_bind hF (compOkAt_ret (P := fun x => x = sR) trivial rfl (le_refl 0)) fun x hfx hx => by
    subst hx
    refine compOkAt_bind ⟨hfx, hF⟩ (compOkAt_compRename_eq swapShadowRen (pullEnv_of_get _ _ _ fun _ v => by
      cases v with | zero => rfl | succ v => cases v <;> rfl) harm)
      fun _ _ hy => compOkAt_ret ⟨trivial, trivial, trivial⟩ ⟨hy, rfl⟩ (le_refl 0)

theorem compOkAt_shadowFstC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {P : r.denote → Prop} {cap : ℕ}
    (hF : EnvFitsW w sEnc (.cons (t := .prod σR sh) (sR, sH) ρ))
    (hc : CompOkAt I w A Q W c (.cons sR ρ) P cap) :
    CompOkAt I w A Q W (shadowFstC c) (.cons (t := .prod σR sh) (sR, sH) ρ) P cap := by
  unfold shadowFstC
  refine compOkAt_mono (cap := 0 + cap) ?_ (fun _ h => h) (by bound_solve)
  exact compOkAt_bind hF (compOkAt_ret (P := fun x => x = sR) trivial rfl (le_refl 0)) fun x _ hx => by
    subst hx
    exact compOkAt_compRename_eq skipShadowRen (pullEnv_of_get _ _ _ fun _ v => by cases v <;> rfl) hc

theorem compOkAt_shadowInitC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I Γ (.prod u σR)) (sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh)
    (ρ : Env Γ) {P : (u.prod σR).denote → Prop} {cap : ℕ}
    (hF : EnvFitsW w sEnc ρ) (hc : CompOkAt I w A Q W c ρ P cap)
    (hshF : ∀ x, ValFitsW w sEnc (.prod u σR) x → exprFitsW w sEnc sh0 (.cons x ρ))
    (hshW : ∀ x, exprWork W.f sh0 (.cons x ρ) = 0) :
    CompOkAt I w A Q W (shadowInitC c sh0) ρ
      (fun z => P (z.1, z.2.1) ∧ z.2.2 = sh0.eval (.cons (z.1, z.2.1) ρ)) cap := by
  unfold shadowInitC
  refine compOkAt_mono (cap := cap + 0) ?_ (fun _ h => h) (by bound_solve)
  exact compOkAt_bind hF hc fun x hfx hx =>
    compOkAt_ret ⟨trivial, trivial, hshF x hfx⟩ ⟨hx, rfl⟩ (by dsimp only [exprWork, Expr.v0]; rw [hshW x])

theorem compOkAt_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    {P1 : t.denote → sh.denote → Prop} {P2 : r.denote → σR.denote → sh.denote → Prop} {w1 w2 : ℕ}
    (hF : EnvFitsW w sEnc (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))
    (hPre : CompOkAt I w A Q W pre (.cons av (.cons sR (.cons sH ρ))) (fun p => P1 p.1 p.2) w1)
    (hPost : ∀ tv sh', ValFitsW w sEnc t tv → ValFitsW w sEnc sh sh' → P1 tv sh' →
      CompOkAt I w A Q W post (.cons tv (.cons av (.cons sR ρ))) (fun q => P2 q.1 q.2 sh') w2) :
    CompOkAt I w A Q W (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ))
      (fun u => P2 u.1 u.2.1 u.2.2) (w1 + w2) := by
  unfold shadowBindC
  refine compOkAt_mono (cap := 0 + (0 + (w1 + ((0 + w2) + 0)))) ?_ (fun _ h => h) (by bound_solve)
  refine compOkAt_bind hF (compOkAt_ret (P := fun x => x = sR) trivial rfl (le_refl 0)) fun _ hfsR hsR => by
    subst hsR
    refine compOkAt_bind ⟨hfsR, hF⟩ (compOkAt_ret (P := fun x => x = sH) trivial rfl (le_refl 0)) fun _ hfsH hsH => by
      subst hsH
      refine compOkAt_bind ⟨hfsH, hfsR, hF⟩
        (compOkAt_compRename_eq shPreRen (pullEnv_of_get _ _ _ fun _ v => by
          cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl) hPre)
        fun p hfp hp =>
          compOkAt_bind ⟨hfp, hfsH, hfsR, hF⟩
            (compOkAt_bind ⟨hfp, hfsH, hfsR, hF⟩ (compOkAt_ret (P := fun x => x = p.1) trivial rfl (le_refl 0))
              fun _ _ htv => by
                subst htv
                exact compOkAt_compRename_eq shPostRen (pullEnv_of_get _ _ _ fun _ v => by
                  cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
                  (hPost p.1 p.2 hfp.1 hfp.2 hp))
            fun _ _ hq => compOkAt_ret ⟨trivial, trivial, trivial⟩ hq (le_refl 0)

/-! ## §7. `embedPrim`, `pqPrfHmacIface`, M5 Shapes/Arms, `pqPrfMkIface`, & `clampPhase1` -/

@[expose] def embedPrim (C : _root_.SignalPqxdh.Costed.ChallengerOracle) :
    ∀ {Γ t}, Comp pqAtomicOps pqAuthPrimIface Γ t → Comp pqAtomicOps (pqAuthChalIface C) Γ t
  | _, _, .ret e => .ret e
  | _, _, .sample s e => Comp.sample (I := pqAuthChalIface C) s e
  | _, _, .query t e => Comp.query (I := pqAuthChalIface C) (Sum.inl t) e
  | _, _, .bind c k => .bind (embedPrim C c) (embedPrim C k)
  | _, _, .ite e c d => .ite e (embedPrim C c) (embedPrim C d)
  | _, _, .caseOpt e n s => .caseOpt e (embedPrim C n) (embedPrim C s)
  | _, _, .caseSum e l r => .caseSum e (embedPrim C l) (embedPrim C r)
  | _, _, .iter n e b => .iter n e (embedPrim C b)
  | _, _, .findM K l p => .findM K l (embedPrim C p)
  | _, _, .anyM K l p => .anyM K l (embedPrim C p)
  | _, _, .mapM K l f => .mapM K l (embedPrim C f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (embedPrim C p) mk
  | _, _, .foldM K l z f => .foldM K l z (embedPrim C f)

private theorem canonAuthPTagQuery_embedPrim (C : _root_.SignalPqxdh.Costed.ChallengerOracle)
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthChalIface C) (.inl t') e') t e =
      embedPrim C (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) := by
  rcases t with t | t <;> cases t <;>
    (try dsimp only [canonAuthPTagQuery, embedPrim]; try split_ifs with h) <;>
    first | rfl | (rcases h with ⟨rfl, rfl⟩; rfl)

private theorem gsupp_embedPrim_sub (C : _root_.SignalPqxdh.Costed.ChallengerOracle)
    (Ac : AnsPred (pqAuthChalIface C)) (Ap : AnsPred pqAuthPrimIface)
    (hA : ∀ t x y, Ac (.inl t) x y → Ap t x y) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ) (y : t.denote),
      y ∈ gsupp (pqAuthChalIface C) Ac (wireEval (embedPrim C c) ρ) →
      y ∈ gsupp pqAuthPrimIface Ap (wireEval c ρ) := by
  intro Γ t c; induction c with
  | ret _ => intro _ _ hy; exact (AutoV3.PipelineTransport.mem_gsupp_pure_iff _ _).2 (mem_gsupp_pure hy)
  | sample s e =>
      intro ρ y hy
      change y ∈ gsupp (pqAuthChalIface C) Ac
        (simulateQ (Compile.Interface.wireCoins (pqAuthChalIface C)) (pqAuthPrimIface.smp.samp s (e.eval ρ))) at hy
      rw [Compile.AutoAbsIntV2.LoweringPipe.gsupp_coins_eq_support_local] at hy
      change y ∈ gsupp pqAuthPrimIface Ap
        (simulateQ (Compile.Interface.wireCoins pqAuthPrimIface) (pqAuthPrimIface.smp.samp s (e.eval ρ)))
      rwa [Compile.AutoAbsIntV2.LoweringPipe.gsupp_coins_eq_support_local]
  | query g e =>
      intro ρ y hy
      exact (AutoV3.PipelineTransport.gsupp_query_iff Ap g (e.eval ρ) y).2
        (hA g (e.eval ρ) y (gsupp_query_inr_subset Ac (.inl g) (e.eval ρ) hy))
  | bind c k ihc ihk =>
      intro ρ y hy; obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
      exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨x, ihc ρ x hx, ihk (.cons x ρ) y hyx⟩
  | ite e c d ihc ihd =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢
      split_ifs at hy ⊢ <;> [exact ihc ρ y hy; exact ihd ρ y hy]
  | caseOpt e n s ihn ihs =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | none => rw [he] at hy; exact ihn ρ y hy
      | some x => rw [he] at hy; exact ihs (.cons x ρ) y hy
  | caseSum e l r ihl ihr =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢
      cases he : e.eval ρ with
      | inl x => rw [he] at hy; exact ihl (.cons x ρ) y hy
      | inr x => rw [he] at hy; exact ihr (.cons x ρ) y hy
  | iter n e bd ihb =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢; generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hy
      | succ _ ih =>
          obtain ⟨a, ha, hya⟩ := mem_gsupp_bind hy
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨a, ihb (.cons x0 ρ) a ha, ih y a hya⟩
  | findM K l p ihp | anyM K l p ihp =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨b, hb, hyb⟩ := mem_gsupp_bind hy
          refine (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨b, ihp (.cons x ρ) b hb, ?_⟩
          cases b <;> [exact ih y hyb; exact hyb]
  | mapM K l f ihf =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨y1, hy1, hrest⟩ := mem_gsupp_bind hy; obtain ⟨ys, hys, hpure⟩ := mem_gsupp_bind hrest
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2
            ⟨y1, ihf (.cons x ρ) y1 hy1,
              (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨ys, ih ys hys, hpure⟩⟩
  | consumeFirstM K l p mk ihp =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨b, hb, hyb⟩ := mem_gsupp_bind hy
          refine (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨b, ihp (.cons x ρ) b hb, ?_⟩
          cases b
          · obtain ⟨r, hr, hpure⟩ := mem_gsupp_bind hyb
            exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2 ⟨r, ih r hr, hpure⟩
          · exact hyb
  | foldM K l z f ihf =>
      intro ρ y hy; dsimp only [embedPrim, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hy
      | cons x _ ih =>
          obtain ⟨a, ha, hya⟩ := mem_gsupp_bind hy
          exact (AutoV3.PipelineTransport.mem_gsupp_bind_iff _ _ _).2
            ⟨a, ihf (.cons x (.cons z0 ρ)) a ha, ih y a hya⟩

private theorem compFitsW_embedPrim (C : _root_.SignalPqxdh.Costed.ChallengerOracle) {w : ℕ}
    (Ac : AnsPred (pqAuthChalIface C)) (Ap : AnsPred pqAuthPrimIface)
    (hA : ∀ t x y, Ac (.inl t) x y → Ap t x y) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ),
      compFitsW w sEnc Ap c ρ → compFitsW w sEnc Ac (embedPrim C c) ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ h; exact h
  | query g e => intro ρ h; exact ⟨h.1, fun y hy => h.2 y (hA g (e.eval ρ) y hy)⟩
  | bind c k ihc ihk =>
      intro ρ h; exact ⟨ihc ρ h.1, fun x hx =>
        let hx1 := gsupp_embedPrim_sub C Ac Ap hA c ρ x hx; ⟨(h.2 x hx1).1, ihk (.cons x ρ) (h.2 x hx1).2⟩⟩
  | ite e c d ihc ihd =>
      intro ρ h; dsimp only [embedPrim, compFitsW] at h ⊢
      refine ⟨h.1, ?_⟩; split_ifs at h ⊢ <;> [exact ihc ρ h.2; exact ihd ρ h.2]
  | caseOpt e n s ihn ihs =>
      intro ρ h; dsimp only [embedPrim, compFitsW] at h ⊢; refine ⟨h.1, ?_⟩
      cases he : e.eval ρ with | none => rw [he] at h; exact ihn ρ h.2 | some x => rw [he] at h; exact ihs (.cons x ρ) h.2
  | caseSum e l r ihl ihr =>
      intro ρ h; dsimp only [embedPrim, compFitsW] at h ⊢; refine ⟨h.1, ?_⟩
      cases he : e.eval ρ with | inl x => rw [he] at h; exact ihl (.cons x ρ) h.2 | inr x => rw [he] at h; exact ihr (.cons x ρ) h.2
  | iter n e bd ihb =>
      intro ρ h; exact ⟨h.1, h.2.1, fun k hk a ha =>
        let ha1 := gsupp_embedPrim_sub C Ac Ap hA (.iter k e bd) ρ a ha; ⟨(h.2.2 k hk a ha1).1, ihb (.cons a ρ) (h.2.2 k hk a ha1).2⟩⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro ρ h; exact ⟨h.1, h.2.1, fun x hx => ih (.cons x ρ) (h.2.2 x hx)⟩
  | consumeFirstM _ _ _ _ ih =>
      intro ρ h; exact ⟨h.1, h.2.1, fun x hx => ⟨ih (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | foldM K l z f ihf =>
      intro ρ h; refine ⟨h.1, h.2.1, h.2.2.1, fun k hk x hx acc hacc => ?_⟩
      have hacc1 : acc ∈ gsupp pqAuthPrimIface Ap
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have hs := gsupp_embedPrim_sub C Ac Ap hA (.foldM k (.take (.nat k) l) z f) ρ acc
        simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hs
          (by simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      exact ⟨(h.2.2.2 k hk x hx acc hacc1).1, ihf (.cons x (.cons acc ρ)) (h.2.2.2 k hk x hx acc hacc1).2⟩

private theorem compQFit_embedPrim (C : _root_.SignalPqxdh.Costed.ChallengerOracle)
    (Ac : AnsPred (pqAuthChalIface C)) (Ap : AnsPred pqAuthPrimIface)
    (Qc : ∀ g : (pqAuthChalIface C).Tag, ((pqAuthChalIface C).dom g).denote → Prop)
    (Qp : ∀ t : AuthPTag, t.dom.denote → Prop)
    (hA : ∀ t x y, Ac (.inl t) x y → Ap t x y) (hQ : ∀ t x, Qp t x → Qc (.inl t) x) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ),
      compQFit Ap Qp c ρ → compQFit Ac Qc (embedPrim C c) ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
      intro ρ h; exact ⟨ihc ρ h.1, fun x hx => ihk (.cons x ρ) (h.2 x (gsupp_embedPrim_sub C Ac Ap hA c ρ x hx))⟩
  | ite e c d ihc ihd =>
      intro ρ h; dsimp only [embedPrim, compQFit] at h ⊢; split_ifs at h ⊢ <;> [exact ihc ρ h; exact ihd ρ h]
  | caseOpt e n s ihn ihs =>
      intro ρ h; dsimp only [embedPrim, compQFit] at h ⊢
      cases he : e.eval ρ with | none => rw [he] at h; exact ihn ρ h | some x => rw [he] at h; exact ihs (.cons x ρ) h
  | caseSum e l r ihl ihr =>
      intro ρ h; dsimp only [embedPrim, compQFit] at h ⊢
      cases he : e.eval ρ with | inl x => rw [he] at h; exact ihl (.cons x ρ) h | inr x => rw [he] at h; exact ihr (.cons x ρ) h
  | iter n e bd ihb =>
      intro ρ h k hk a ha; exact ihb (.cons a ρ) (h k hk a (gsupp_embedPrim_sub C Ac Ap hA (.iter k e bd) ρ a ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ h x hx; exact ih (.cons x ρ) (h x hx)
  | foldM K l z f ihf =>
      intro ρ h k hk x hx acc hacc
      have hacc1 : acc ∈ gsupp pqAuthPrimIface Ap
          (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        have hs := gsupp_embedPrim_sub C Ac Ap hA (.foldM k (.take (.nat k) l) z f) ρ acc
        simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hs
          (by simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hacc)
      exact ihf (.cons x (.cons acc ρ)) (h k hk x hx acc hacc1)

private theorem dynX_embedPrim_le0 (C : _root_.SignalPqxdh.Costed.ChallengerOracle)
    (Ac : AnsPred (pqAuthChalIface C)) (Ap : AnsPred pqAuthPrimIface)
    (Wc : SiteD pqAtomicOps (pqAuthChalIface C)) (Wp : SiteD pqAtomicOps pqAuthPrimIface)
    (hF : Wc.f = Wp.f) (hS : Wc.s = Wp.s) (hA : ∀ t x y, Ac (.inl t) x y → Ap t x y)
    (hfin : GsuppFiniteAll pqAuthPrimIface Ap) (hQ : ∀ t x, Wc.q (.inl t) x ≤ Wp.q t x) :
    ∀ {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ),
      dynX Ac Wc (embedPrim C c) ρ ≤ dynX Ap Wp c ρ := by
  intro Γ t c; induction c with
  | ret _ => intro _; dsimp only [embedPrim, dynX]; rw [hF]
  | sample _ _ => intro _; dsimp only [embedPrim, dynX]; rw [hF, hS]
  | query g e => intro ρ; dsimp only [embedPrim, dynX]; rw [hF]; exact Nat.add_le_add_left (hQ g (e.eval ρ)) _
  | bind c k ihc ihk =>
      intro ρ; dsimp only [embedPrim, dynX]
      refine Nat.add_le_add (ihc ρ) (sSup_le_of_le ?_ ((hfin (wireEval c ρ)).image _))
      rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, gsupp_embedPrim_sub C Ac Ap hA c ρ x hx, rfl⟩, ihk (.cons x ρ)⟩
  | ite e c d ihc ihd =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      split_ifs <;> [exact Nat.add_le_add_left (ihc ρ) _; exact Nat.add_le_add_left (ihd ρ) _]
  | caseOpt e n s ihn ihs =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      cases e.eval ρ with
      | none => exact Nat.add_le_add_left (ihn ρ) _
      | some x => exact Nat.add_le_add_left (ihs (.cons x ρ)) _
  | caseSum e l r ihl ihr =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (ihl (.cons x ρ)) _
      | inr x => exact Nat.add_le_add_left (ihr (.cons x ρ)) _
  | iter n e bd ihb =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_le_of_le ?_ ?_)) _
      · rintro _ ⟨k, hk, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, a, gsupp_embedPrim_sub C Ac Ap hA (.iter k e bd) ρ a ha, rfl⟩, ihb (.cons a ρ)⟩
      · refine ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin (_root_.ReductionDsl.iterM (fun a => wireEval bd (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX Ap Wp bd (.cons a ρ))).subset ?_
        rintro _ ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      exact Nat.add_le_add_left (Compile.DynSites.loopX_mono K (l.eval ρ) _ _ fun x _ => ihp (.cons x ρ)) _
  | consumeFirstM K l p mk ihp =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      exact Nat.add_le_add_left (Compile.DynSites.loopX_mono K (l.eval ρ) _ _
        fun x _ => Nat.add_le_add_right (ihp (.cons x ρ)) _) _
  | foldM K l z f ihf =>
      intro ρ; dsimp only [embedPrim, dynX]; rw [hF]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_le_of_le ?_ ?_)) _
      · rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have hacc1 : acc ∈ gsupp pqAuthPrimIface Ap
            (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) := by
          have hs := gsupp_embedPrim_sub C Ac Ap hA (.foldM k (.take (.nat k) l) z f) ρ acc
          simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hs
            (by simpa only [embedPrim, wireEval, Expr.eval, List.take_take, min_self] using hacc)
        exact ⟨_, ⟨k, hk, x, hx, acc, hacc1, rfl⟩, ihf (.cons x (.cons acc ρ))⟩
      · refine ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin (_root_.ReductionDsl.foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX Ap Wp f (.cons x (.cons acc ρ)))).subset ?_
        rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

@[expose] def prfHmacTagInRangeB (W : CanonWidths) : pqPrfHmacIface.Tag → Bool
  | .inl t => authPTagInRangeB W t
  | .inr m => decide (m.val ≤ W.hmac.val)

theorem prfHmacTagInRangeB_ok (W : CanonWidths) (g : pqPrfHmacIface.Tag)
    (h : prfHmacTagInRangeB W g = true) : PrfHmacTagInRange W g := by
  rcases g with t | m
  · exact authPTagInRangeB_ok W t h
  · dsimp only [PrfHmacTagInRange]; exact of_decide_eq_true h

private theorem gsuppFiniteAll_pqHmRawAns : GsuppFiniteAll pqPrfHmacIface pqHmRawAns := by
  refine gsupp_finite_of_ansFinite pqHmRawAns fun g x => ?_
  rcases g with t | m
  · exact (gsuppFiniteAll_pqPrimRawAns (wireEval (O := pqAtomicOps)
      (Comp.query (O := pqAtomicOps) (I := pqAuthPrimIface) t (.var .zero)) (.cons x .nil))).subset
      fun y hy => (AutoV3.PipelineTransport.gsupp_query_iff pqPrimRawAns t x y).2 hy
  · exact (finite_bytes_le 932067).subset fun y hy =>
      (pbLen_of_sat_bC (prfHmacWorstOut_ok (w := 64) (M := 0) (idx := 0) (N0 := 0) (.inr m) x y hy)).trans (by decide)

private theorem gsupp_canonHmQ_sub (W : CanonWidths) (A : AnsPred pqPrfHmacIface)
    (Ap : AnsPred pqAuthPrimIface) (hAp : ∀ t x y, A (.inl t) x y ↔ Ap t x y)
    (hApC : ∀ t x y, Ap (canonAuthPTag W t) (canonDomCast W t x) (canonCodCast W t y) ↔ Ap t x y)
    (hHm : ∀ m x y, A (.inr W.hmac) x y → A (.inr m) x y)
    {Γ} (g : pqPrfHmacIface.Tag) (hg : PrfHmacTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) (ρ : Env Γ) (y : (pqPrfHmacIface.cod g).denote)
    (hy : y ∈ gsupp pqPrfHmacIface A (wireEval (canonPrfHmacQuery W g e) ρ)) : A g (e.eval ρ) y := by
  rcases g with t | m
  · rw [canonPrfHmacQuery, canonAuthPTagQuery_embedPrim] at hy
    exact (hAp t (e.eval ρ) y).2 (gsupp_canonPTagQ_sub W Ap hApC t hg e ρ y
      (gsupp_embedPrim_sub hmacPrfOracle A Ap (fun t' x' y' => (hAp t' x' y').1) _ ρ y hy))
  · dsimp only [canonPrfHmacQuery] at hy
    have h1 := gsupp_query_inr_subset A (.inr W.hmac) ((widenPBE m W.hmac e).eval ρ) hy
    rw [widenPBE_eval hg e ρ] at h1; exact hHm m (e.eval ρ) y h1

/-- Transport worst-case `CompOkAt` across `canonPrfHmacC tightWidths`. -/
theorem compOkAt_canonPrfHmacC_dom {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hQp : ∀ t x, Q (.inl t) x → Q (.inl (canonAuthPTag tightWidths t)) (canonDomCast tightWidths t x))
    (hQm : ∀ m x, Q (.inr m) x → Q (.inr tightWidths.hmac) x)
    {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hRng : compQPred (prfHmacTagInRangeB tightWidths) c = true)
    {ρ : Env Γ} (hEnv : EnvFitsW w sEnc ρ) {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqPrfHmacIface w pqHmRawAns (fun g x => Q g x ∧ PrfHmacDomSmall g x)
      (pqHmRawSiteDPlus w) c ρ P cap) :
    CompOkAt pqPrfHmacIface w pqHmRawAns Q (pqHmRawSiteD w) (canonPrfHmacC tightWidths c) ρ P cap :=
  compOkAt_mapQueryComp_gen pqHmRawAns Q PrfHmacDomSmall (pqHmRawSiteD w) (pqHmRawSiteDPlus w)
    rfl rfl gsuppFiniteAll_pqHmRawAns (canonPrfHmacQuery tightWidths)
    (fun g hg e ρ' y hy => gsupp_canonHmQ_sub tightWidths pqHmRawAns pqPrimRawAns
      (fun _ _ _ => Iff.rfl) (pqPrimRawAns_canon tightWidths) (fun _ _ _ h => h) g hg e ρ' y hy)
    (fun g hg e ρ' hE hF hSm => by
      rcases g with t0 | m
      · rw [canonPrfHmacQuery, canonAuthPTagQuery_embedPrim]
        exact compFitsW_embedPrim hmacPrfOracle pqHmRawAns pqPrimRawAns (fun _ _ _ h => h) _ ρ'
          (compFitsW_canonPTagQ_dom tightWidths hw64 hw192 t0 hg e ρ' hE hF hSm)
      · exact ⟨widenPBE_fits hw64 hw192 hg e ρ' hE hF.1 hSm, fun y hy => hF.2 y hy⟩)
    (fun g hg e ρ' hq => by
      rcases g with t0 | m
      · rw [canonPrfHmacQuery, canonAuthPTagQuery_embedPrim]
        exact compQFit_embedPrim hmacPrfOracle pqHmRawAns pqPrimRawAns Q (fun t' x' => Q (.inl t') x')
          (fun _ _ _ h => h) (fun _ _ h => h) _ ρ'
          (compQFit_canonPTagQ tightWidths pqPrimRawAns (fun t' x' => Q (.inl t') x') hQp t0 hg e ρ' hq)
      · exact Eq.mp (congrArg (fun v : Bytes => Q (.inr tightWidths.hmac) v) (widenPBE_eval hg e ρ').symm)
          (hQm m _ hq))
    (fun g hg e ρ' => by
      rcases g with t0 | m
      · rw [canonPrfHmacQuery, canonAuthPTagQuery_embedPrim]
        exact (dynX_embedPrim_le0 hmacPrfOracle pqHmRawAns pqPrimRawAns (pqHmRawSiteD w)
          ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun t' x' => pqHmBitsQ w (.inl t') x'⟩
          rfl rfl (fun _ _ _ h => h) gsuppFiniteAll_pqPrimRawAns (fun _ _ => le_rfl) _ ρ').trans
          (dynX_canonPTagQ_qW tightWidths pqPrimRawAns (fun t' x' => pqHmBitsQ w (.inl t') x')
            (fun t' _ => by rcases t' with t' | t' <;> cases t' <;> rfl) t0 hg e ρ')
      · dsimp only [canonPrfHmacQuery, dynX, pqHmRawSiteD, pqHmRawSiteDPlus]
        have hwb : pqHmBitsQ w (.inr tightWidths.hmac) ((widenPBE m tightWidths.hmac e).eval ρ') =
            pqHmBitsQ w (.inr m) (e.eval ρ') :=
          congrArg (fun v : Bytes => 49 * (@BitCodec.encode (_root_.SignalPqxdh.primSpec.Domain ⊕ Bytes) _ (.inr v)).length +
            68 * 2 ^ 17 + w + 14306) (widenPBE_eval hg e ρ')
        exact (Nat.add_le_add (widenPBE_work (w := w) hg e ρ') hwb.le).trans
          ((Nat.le_of_eq (Nat.add_assoc _ _ _)).trans
            (Nat.add_le_add_left ((Nat.le_of_eq (Nat.add_comm _ _)).trans (Nat.add_le_add_left (by decide : 6 ≤ 20) _)) _)))
    c (queriesIn_of_compQPred (prfHmacTagInRangeB_ok tightWidths) c hRng) hEnv hc

/-- Pointwise `CompOkAt` transport across `reSampC` for `pqPrfHmacIface`. -/
theorem compOkAt_reSampHm_transport {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hOps : CompOps (fun o => pqAuthMFOpB o = true) c)
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {ρ : Env Γ} {P : t.denote → Prop} {W_b : ℕ}
    (hOK : CompOkAt pqPrfHmacIface w pqHmRawAns Q (pqHmRawSiteD w) c ρ P W_b) :
    let cr := reSampC (pqBaseSampFn w hw0) c
    let Ar := pqHmReSampAns w hw0
    compFitsW w sEnc Ar cr ρ ∧
    (∀ y ∈ gsupp (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) Ar (wireEval cr ρ), P y) ∧
    compQFit (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) Ar Q cr ρ ∧
    exactX Ar (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) cr ρ ≤ W_b :=
  compOkAt_reSamp_gen (I := pqPrfHmacIface) (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    pqHmRawAns (pqHmBitsQ w) (pqECNatPrfHmacG w hw0 authAnsCap)
    (fun oa => (AuthCoreKReach.pqPrfHmac_gsuppFiniteAll _ authAnsCap oa).subset
      (gsupp_mono_ans (fun g _ _ hy => le_trans hy (by
        rcases g with t0 | _
        · exact PqQuerySerG.auPTagCapG_le (by unfold authAnsCap; decide) t0
        · change 2 ^ 17 ≤ 2 ^ 23; decide)) oa))
    (fun s x => pqECNatReSampG_sampX _ _ _ rfl _ _ s x)
    (fun g x => pqECNatReSampG_queryX_bits_le w hw0 _ rfl (pqPrfHmacQuerySer hw0)
      (auPrfHmacCapG authAnsCap) g x) c hOps hOK

/-- Transport short-answer `compQFit` across `canonPrfHmacC tightWidths` + `reSampC`. -/
theorem compQFit_canonPrfHmacC_reSamp_short {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hRng : compQPred (prfHmacTagInRangeB tightWidths) c = true) {ρ : Env Γ}
    (hq : compQFit pqHmShortRawAns AuthMkIntRes.AuHmShortDom c ρ) :
    compQFit (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) (pqHmShortReSampAns w hw0)
      AuthMkIntRes.AuHmShortDom (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ := by
  let f : SampFn pqPrfHmacIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  exact compQFit_reSampC_of f hSub pqHmShortRawAns _ _ ρ
    (compQFit_mapQueryComp_gen pqHmShortRawAns _ (canonPrfHmacQuery tightWidths)
      (fun g hg e ρ' y hy => gsupp_canonHmQ_sub tightWidths pqHmShortRawAns
        (fun t' x' y' => pqHmShortRawAns (.inl t') x' y') (fun _ _ _ => Iff.rfl)
        (fun t' x' y' => and_congr (by rcases t' with t' | t' <;> cases t' <;> exact Iff.rfl)
          (pqPrimRawAns_canon tightWidths t' x' y'))
        (fun _ _ _ h => h) g hg e ρ' y hy)
      (fun g hg e ρ' hq0 => by
        rcases g with t0 | _
        · rw [canonPrfHmacQuery, canonAuthPTagQuery_embedPrim]
          exact compQFit_embedPrim hmacPrfOracle pqHmShortRawAns
            (fun t' x' y' => pqHmShortRawAns (.inl t') x' y') _ AuthMkIntRes.AuShortPTag
            (fun _ _ _ h => h) (fun _ _ h => h) _ ρ'
            (compQFit_canonPTagQ tightWidths (fun t' x' y' => pqHmShortRawAns (.inl t') x' y')
              AuthMkIntRes.AuShortPTag (fun t' _ => by rcases t' with t' | t' <;> cases t' <;> exact id) t0 hg e ρ' hq0)
        · trivial)
      c (queriesIn_of_compQPred (prfHmacTagInRangeB_ok tightWidths) c hRng) ρ hq)

/-- Transport honest `gsupp` postcondition across `canonPrfHmacC tightWidths` + `reSampC`. -/
theorem gsupp_canonPrfHmacC_reSamp_honest {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hRng : compQPred (prfHmacTagInRangeB tightWidths) c = true) {ρ : Env Γ} {P : t.denote → Prop}
    (hP : ∀ y ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval c ρ), P y) :
    ∀ y ∈ gsupp (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)) HonestHmAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ), P y := by
  have hA : ∀ t' x' y', HonestPrimAnsR (canonAuthPTag tightWidths t')
      (canonDomCast tightWidths t' x') (canonCodCast tightWidths t' y') ↔ HonestPrimAnsR t' x' y' := by
    intro t' x' y'; rcases t' with t' | t' <;> cases t' <;> exact Iff.rfl
  let f : SampFn pqPrfHmacIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x z hz => (pqBaseSampFn_support_eq w hw0 s x) ▸ hz
  intro y hy
  exact hP y (gsupp_mapQueryComp_sub HonestHmAnsR (canonPrfHmacQuery tightWidths)
    (fun g hg e ρ' y' hy' => gsupp_canonHmQ_sub tightWidths HonestHmAnsR HonestPrimAnsR
      (fun _ _ _ => Iff.rfl) hA (fun _ _ _ h => h) g hg e ρ' y' hy')
    c (queriesIn_of_compQPred (prfHmacTagInRangeB_ok tightWidths) c hRng) ρ y
    (gsupp_reSampC_subset f hSub HonestHmAnsR _ ρ y hy))

/-! ### Shared Audit-M5 Shapes & Pre-Certified Base Arms -/

@[expose] def initKemRecShpW : RShp (embedTy initKemRecordTy) := (sidShp, (bMaxM, (bMaxM, bMaxM)))
@[expose] def recvKemRecShpW : RShp (embedTy recvKemRecordTy) := (n0N, (n0N, (b29, (b29, (bMaxM, bW)))))
@[expose] def msgKeysShpW : RShp (embedTy msgKeysTy) := (bW, (bW, bW))
@[expose] def msgKeysShpH : RShp (embedTy msgKeysTy) := (b32, (b32, bC 16))
@[expose] def iasShpW : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (bW, (bMaxM, (bMaxM, ((.any, bMaxM), (bW, (bMaxM, (bMaxM, (bW, ((.any, b93),
    (b93, (bC 1080000, (b93, (bMaxM, (drKeyShpW, (b32, (b32, (bW, (bW, msgKeysShpW)))))))))))))))))))
@[expose] def iasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (bC 1080000, (linOfM, (drKeyShpW, (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))
@[expose] def p8PeerShpW : RShp (embedTy p8PeerTy) := (bW, (bW, (.any, bW)))
@[expose] def p8PeerShpH : RShp (embedTy p8PeerTy) := (b32, (b32, (.any, b32)))

@[expose] def m5HybShpW (nL : NatB) : RShp (embedTy authHybridStateTy) :=
  (authStShpW nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, iasShpW))))
@[expose] def m5HybShpH (nL : NatB) : RShp (embedTy authHybridStateTy) :=
  (authStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, iasShpH))))

@[expose] def m5StShpW (nL : NatB) : RShp authM5AtomicTy :=
  (m5HybShpW nL, ((nL, ((sidShp, bW), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpW))))
@[expose] def m5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  (m5HybShpH nL, ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))
@[expose] def idealShpW (nL : NatB) : RShp shA := (nL, (iasShpW, p8PeerShpW))

theorem eval_m5InitPrin_dom (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1] (.cons (m5StShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy .nat)
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun u => m5InitPrin1KeyB checkAuth K mst u)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (m5StShpW nNext) && wpOk 20000000 0 0 0 w
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5InitPrin_short (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [o1] (.cons (m5StShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy .nat)
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun u => m5InitPrin1KeyB checkAuth K mst u)) with
     | some (_, _, []) => true | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5InitPrin_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1] (.cons (m5StShpH n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy .nat)
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun u => m5InitPrin1KeyB checkAuth K mst u)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (m5StShpH nNext)
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5Corrupt_dom (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1, o1] (.cons (m5StShpW n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy .nat)
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun u => m5CorruptB checkAuth K mst u)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (m5StShpW nNext) && wpOk 1000000 0 0 0 w
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5Corrupt_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1, o1] (.cons (m5StShpH n0N, NatB.ofN) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy .nat)
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun u => m5CorruptB checkAuth K mst u)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (m5StShpH nNext)
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenSpk_dom (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1, o1] (.cons (m5StShpW n0N, (NatB.ofN, NatB.ofN)) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat .nat))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenSpkB checkAuth K mst x)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (m5StShpW nNext) && wpOk 85000000 0 0 0 w
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenSpk_short (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [o1, o1] (.cons (m5StShpW n0N, (NatB.ofN, NatB.ofN)) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat .nat))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenSpkB checkAuth K mst x)) with
     | some (_, _, []) => true | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenSpk_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1, o1] (.cons (m5StShpH n0N, (NatB.ofN, NatB.ofN)) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat .nat))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenSpkB checkAuth K mst x)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (m5StShpH nNext)
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenOpk_dom (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [o1]
        (.cons (m5StShpW n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenOpkB checkAuth K mst x)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (m5StShpW nNext) && wpOk 20000000 0 0 0 w
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenOpk_short (checkAuth : Bool) (K : ℕ) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [o1]
        (.cons (m5StShpW n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenOpkB checkAuth K mst x)) with
     | some (_, _, []) => true | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5GenOpk_hon (checkAuth : Bool) (K : ℕ) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [o1]
        (.cons (m5StShpH n0N, (NatB.ofN, (NatB.ofN, NatB.ofN))) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (.prod .nat (.prod .nat .nat)))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun x => m5GenOpkB checkAuth K mst x)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (m5StShpH nNext)
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5Register_dom (checkAuth : Bool) :
    (match evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (m5StShpW n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun sk => m5RegisterB checkAuth mst sk)) with
     | some (s, w, []) => RShp.le _ s.1 respOnOutW && RShp.le _ s.2 (m5StShpW nNext) && wpOk 80000000 0 0 0 w
     | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5Register_short (checkAuth : Bool) :
    (match evalCompR pqAuthPrimIface pqPrimHooksShort true [] (.cons (m5StShpW n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun sk => m5RegisterB checkAuth mst sk)) with
     | some (_, _, []) => true | _ => false) = true := by cases checkAuth <;> krfl

theorem eval_m5Register_hon (checkAuth : Bool) (S : Setup) :
    (match evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (m5StShpH n0N, bMaxM) .nil)
        (rawPrimLift1 (a := .prod authM5StateTy (_root_.SignalPqxdh.LegacyCosted.B 32))
          (letV (.fst (.var .zero)) fun mst => letV (.snd (.var (.succ .zero))) fun sk => m5RegisterB checkAuth mst sk)) with
     | some (s, _, []) => RShp.le _ s.1 (respBaseOutH S) && RShp.le _ s.2 (m5StShpH nNext)
     | _ => false) = true := by cases checkAuth <;> krfl

/-! ### `pqPrfMkIface` Canonicalization, `reSampC`, & `clampPhase1` Transport -/

theorem mapComp_tlPrfMk_liftPrimComp {Γ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    {t : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      embedPrim msgKeyPrfOracle (mapComp tlAuthPrim c) := by
  induction c with
  | ret _ => rfl
  | sample s _ => cases s <;> rfl
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [liftPrimComp, mapComp, embedPrim, ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [liftPrimComp, mapComp, embedPrim, ih]; rfl

@[expose] def prfMkTagInRangeB (W : CanonWidths) : pqPrfMkIface.Tag → Bool
  | .inl t => authPTagInRangeB W t
  | .inr _ => true

theorem prfMkTagInRangeB_ok (W : CanonWidths) (g : pqPrfMkIface.Tag)
    (h : prfMkTagInRangeB W g = true) : PrfMkTagInRange W g := by
  rcases g with t | _
  · exact authPTagInRangeB_ok W t h
  · trivial

private theorem gsupp_canonMkQ_sub (W : CanonWidths) (hMk : 32 ≤ W.prfMk.val)
    (Am : AnsPred pqPrfMkIface) (Ap : AnsPred pqAuthPrimIface)
    (hEq : ∀ t x y, Am (.inl t) x y ↔ Ap t x y)
    (hCan : ∀ t x y, Ap (canonAuthPTag W t) (canonDomCast W t x) (canonCodCast W t y) ↔ Ap t x y)
    (hMr : ∀ s x y, Am (.inr W.prfMk) (some (_root_.SignalPqxdh.effectiveHkdfSaltBytes x).toList) y →
      Am (.inr s) x y)
    {Γ} (g : pqPrfMkIface.Tag) (hg : PrfMkTagInRange W g)
    (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) (ρ : Env Γ) (y : (pqPrfMkIface.cod g).denote)
    (hy : y ∈ gsupp pqPrfMkIface Am (wireEval (canonPrfMkQuery W g e) ρ)) : Am g (e.eval ρ) y := by
  rcases g with t | s
  · rw [canonPrfMkQuery, canonAuthPTagQuery_embedPrim] at hy
    exact (hEq t (e.eval ρ) y).2 (gsupp_canonPTagQ_sub W Ap hCan t hg e ρ y
      (gsupp_embedPrim_sub msgKeyPrfOracle Am Ap (fun t' x' y' => (hEq t' x' y').1) _ ρ y hy))
  · dsimp only [canonPrfMkQuery] at hy
    have hq := (AutoV3.PipelineTransport.gsupp_query_iff Am (.inr W.prfMk) ((canonSaltE s W.prfMk e).eval ρ) y).1 hy
    rw [canonSaltE_eval s W.prfMk hMk e ρ] at hq; exact hMr s (e.eval ρ) y hq

private theorem gsuppFiniteAll_pqMkRawAns : GsuppFiniteAll pqPrfMkIface pqMkRawAns := by
  refine gsupp_finite_of_ansFinite pqMkRawAns fun g x => ?_
  rcases g with t | s
  · exact (gsuppFiniteAll_pqPrimRawAns (wireEval (O := pqAtomicOps)
      (Comp.query (O := pqAtomicOps) (I := pqAuthPrimIface) t (.var .zero)) (.cons x .nil))).subset
      fun y hy => (AutoV3.PipelineTransport.gsupp_query_iff pqPrimRawAns t x y).2 hy
  · have hB := finite_bytes_le 14563
    refine (hB.prod (hB.prod hB)).subset fun y hy => ?_
    have hs := prfMkWorstOut_ok (w := 64) (M := 0) (idx := 0) (N0 := 0) (.inr s) x y hy
    exact ⟨pbLen_of_sat_bC (idx := 0) (N0 := 0) hs.1, pbLen_of_sat_bC (idx := 0) (N0 := 0) hs.2.1,
      pbLen_of_sat_bC (idx := 0) (N0 := 0) hs.2.2⟩

private theorem pbytes_valFitsW {w : ℕ} (hw64 : 64 ≤ w) {k : ℕ+} {bs : Bytes}
    (hbs : bs.length ≤ 2 ^ 26) : ValFitsW w sEnc (PBT k) bs := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have := AuthGapDhReach.sEnc_pbytes_len k bs; unfold ValFitsW Fits; omega

private theorem zero32E_fits_work {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exprFitsW w sEnc (zero32E (Γ := Γ)) ρ ∧ exprWork (pqAuthEMF w).opX (zero32E (Γ := Γ)) ρ ≤ 110000 := by
  have hW : (pqAuthEMF w).opX (.pbytesLit 32 (List.replicate 32 0)) () ≤ 110000 := by
    have hG := pqAuthEMF_opTableOKSize_opB w hw64 (.pbytesLit 32 (List.replicate 32 0)) (by decide) ()
    have hSz : Compile.PqDynSites.pqSz w (.pbytesLit 32 (List.replicate 32 0)) () ≤ 6 := by
      change pqAtomicOps.ioW (.pbytesLit 32 (List.replicate 32 0)) () ≤ 6; decide
    have hC : pqAtomicOps.cost (.pbytesLit 32 (List.replicate 32 0)) = 64 := by decide
    bound_solve
  exact ⟨⟨trivial, pbytes_valFitsW hw64 (by change (List.replicate 32 (0 : UInt8)).length ≤ 2 ^ 26; decide),
    ioFits_of_le hw64 hw192 (by change pqAtomicOps.ioW (.pbytesLit 32 (List.replicate 32 0)) () ≤ 2 ^ 22; decide)⟩,
    by dsimp only [zero32E, exprWork, Expr.eval]; bound_solve⟩

private theorem canonSaltE_work {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (s : ℕ+) (e : Expr pqAtomicOps Γ (.opt (PBT s))) (ρ : Env Γ) :
    exprWork (pqAuthEMF w).opX (canonSaltE s tightWidths.prfMk e) ρ ≤
      exprWork (pqAuthEMF w).opX e ρ + pqMkCanonExtra (.inr s) (e.eval ρ) := by
  have hZ := (zero32E_fits_work hw64 hw192 (Γ := Γ) ρ).2
  unfold canonSaltE; cases he : e.eval ρ with
  | none =>
      dsimp only [exprWork, pqMkCanonExtra]; rw [he]; dsimp only [Option.elim]
      have := widenPBE_work (w := w) (k := 32) (M := tightWidths.prfMk) le_rfl zero32E ρ; bound_solve
  | some bs =>
      dsimp only [exprWork, pqMkCanonExtra]; rw [he]; dsimp only [Option.elim]
      have := widenPBE_work (w := w) (k := 32) (M := tightWidths.prfMk) le_rfl (fit32VarE s) (.cons bs ρ)
      have hZc := (zero32E_fits_work hw64 hw192 (Γ := PBT s :: Γ) (.cons bs ρ)).2
      have hCatW : (pqAuthEMF w).opX (.pbytesCat s 32) (bs, List.replicate 32 0) =
          38 * (bs.length + (List.replicate 32 (0 : UInt8)).length) + 66 :=
        pqEMF_opX_pbytesCat w s 32 bs (List.replicate 32 0)
      have hTakeW : (pqAuthEMF w).opX (.pbytesTakeK (s + 32) 32) (bs ++ List.replicate 32 0) =
          38 * (bs ++ List.replicate 32 (0 : UInt8)).length + 66 :=
        pqEMF_opX_pbytesTakeK w (s + 32) 32 (bs ++ List.replicate 32 0)
      have hFw : exprWork (pqAuthEMF w).opX (fit32VarE s) (.cons bs ρ) ≤ 76 * bs.length + 115000 := by
        dsimp only [fit32VarE, exprWork, Expr.eval, Env.get, pqAtomicOps,
          _root_.ReductionDsl.atomicPureOps, AtomicPureOp.eval, zero32E] at hZc ⊢
        change 0 + (0 + (pqAuthEMF w).opX (.pbytesLit 32 (List.replicate 32 0)) ()) +
            (pqAuthEMF w).opX (.pbytesCat s 32) (bs, List.replicate 32 0) +
            (pqAuthEMF w).opX (.pbytesTakeK (s + 32) 32) (bs ++ List.replicate 32 0) ≤ _
        rw [hTakeW, hCatW, List.length_append, List.length_replicate]; bound_solve
      bound_solve

private theorem canonSaltE_fits {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqAtomicSig)} (s : ℕ+) (e : Expr pqAtomicOps Γ (.opt (PBT s))) (ρ : Env Γ)
    (hEnv : EnvFitsW w sEnc ρ) (hf : exprFitsW w sEnc e ρ)
    (hSm : PrfMkDomSmall (.inr s) (e.eval ρ)) :
    exprFitsW w sEnc (canonSaltE s tightWidths.prfMk e) ρ := by
  have hZ := zero32E_fits_work hw64 hw192 (Γ := Γ) ρ
  unfold canonSaltE; refine ⟨hf, ?_⟩
  cases he : e.eval ρ with
  | none =>
      exact widenPBE_fits hw64 hw192 (k := 32) (M := tightWidths.prfMk) le_rfl zero32E ρ hEnv hZ.1
        (by change (List.replicate 32 (0 : UInt8)).length ≤ 2 ^ 25; decide)
  | some bs =>
      have hbs : bs.length ≤ 2 ^ 25 := by rwa [he] at hSm
      have hZc := zero32E_fits_work hw64 hw192 (Γ := PBT s :: Γ) (.cons bs ρ)
      have hCatIo := ioFits_of_le hw64 hw192 (n := pqAtomicOps.ioW (.pbytesCat s 32) (bs, List.replicate 32 0)) (by
        dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, Ops.ioW, AtomicPureOp.dom,
          AtomicPureOp.cod, AtomicPureOp.eval, Ty.io, _root_.ReductionDsl.AtomicSort.io]
        rw [List.length_append, List.length_replicate]; bound_solve)
      have hTakeIo := ioFits_of_le hw64 hw192
        (n := pqAtomicOps.ioW (.pbytesTakeK (s + 32) 32) (bs ++ List.replicate 32 0)) (by
        dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, Ops.ioW, AtomicPureOp.dom,
          AtomicPureOp.cod, AtomicPureOp.eval, Ty.io, _root_.ReductionDsl.AtomicSort.io]
        rw [List.length_take, List.length_append, List.length_replicate]; bound_solve)
      have hFitF : exprFitsW w sEnc (fit32VarE s (Γ := Γ)) (.cons bs ρ) :=
        ⟨⟨⟨trivial, hZc.1⟩, pbytes_valFitsW hw64 (by
            change (bs ++ List.replicate 32 0).length ≤ 2 ^ 26
            rw [List.length_append, List.length_replicate]; bound_solve), hCatIo⟩,
          pbytes_valFitsW hw64 (by
            change ((bs ++ List.replicate 32 0).take 32).length ≤ 2 ^ 26
            rw [List.length_take]; bound_solve), hTakeIo⟩
      exact widenPBE_fits hw64 hw192 (k := 32) (M := tightWidths.prfMk) le_rfl (fit32VarE s) (.cons bs ρ)
        (envFitsW_cons (pbytes_valFitsW hw64 (by bound_solve)) hEnv) hFitF (by
          change ((bs ++ List.replicate 32 0).take 32).length ≤ 2 ^ 25; rw [List.length_take]; bound_solve)

/-- Transport worst-case `CompOkAt` across `canonPrfMkC tightWidths`. -/
theorem compOkAt_canonPrfMkC_dom {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop}
    (hQp : ∀ t x, Q (.inl t) x → Q (.inl (canonAuthPTag tightWidths t)) (canonDomCast tightWidths t x))
    (hQm : ∀ s x, Q (.inr s) x →
      Q (.inr tightWidths.prfMk) (some (_root_.SignalPqxdh.effectiveHkdfSaltBytes x).toList))
    {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hRng : compQPred (prfMkTagInRangeB tightWidths) c = true)
    {ρ : Env Γ} (hEnv : EnvFitsW w sEnc ρ) {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt pqPrfMkIface w pqMkRawAns (fun g x => Q g x ∧ PrfMkDomSmall g x)
      (pqMkRawSiteDPlus w) c ρ P cap) :
    CompOkAt pqPrfMkIface w pqMkRawAns Q (pqMkRawSiteD w) (canonPrfMkC tightWidths c) ρ P cap :=
  compOkAt_mapQueryComp_gen pqMkRawAns Q PrfMkDomSmall (pqMkRawSiteD w) (pqMkRawSiteDPlus w)
    rfl rfl gsuppFiniteAll_pqMkRawAns (canonPrfMkQuery tightWidths)
    (fun g hg e ρ' y hy => gsupp_canonMkQ_sub tightWidths le_rfl pqMkRawAns pqPrimRawAns
      (fun _ _ _ => Iff.rfl) (pqPrimRawAns_canon tightWidths) (fun _ _ _ h => h) g hg e ρ' y hy)
    (fun g hg e ρ' hE hF hSm => by
      rcases g with t0 | s
      · rw [canonPrfMkQuery, canonAuthPTagQuery_embedPrim]
        exact compFitsW_embedPrim msgKeyPrfOracle pqMkRawAns pqPrimRawAns (fun _ _ _ h => h) _ ρ'
          (compFitsW_canonPTagQ_dom tightWidths hw64 hw192 t0 hg e ρ' hE hF hSm)
      · exact ⟨canonSaltE_fits hw64 hw192 s e ρ' hE hF.1 hSm, fun y hy => hF.2 y hy⟩)
    (fun g hg e ρ' hq => by
      rcases g with t0 | s
      · rw [canonPrfMkQuery, canonAuthPTagQuery_embedPrim]
        exact compQFit_embedPrim msgKeyPrfOracle pqMkRawAns pqPrimRawAns Q (fun t' x' => Q (.inl t') x')
          (fun _ _ _ h => h) (fun _ _ h => h) _ ρ'
          (compQFit_canonPTagQ tightWidths pqPrimRawAns (fun t' x' => Q (.inl t') x') hQp t0 hg e ρ' hq)
      · dsimp only [canonPrfMkQuery, compQFit]
        exact Eq.mp (congrArg (fun v : Option Bytes => Q (.inr tightWidths.prfMk) v)
          (canonSaltE_eval s tightWidths.prfMk le_rfl e ρ').symm) (hQm s _ hq))
    (fun g hg e ρ' => by
      rcases g with t0 | s
      · rw [canonPrfMkQuery, canonAuthPTagQuery_embedPrim]
        exact (dynX_embedPrim_le0 msgKeyPrfOracle pqMkRawAns pqPrimRawAns (pqMkRawSiteD w)
          ⟨(pqAuthEMF w).opX, fun _ _ => 6, fun t' x' => pqMkBitsQ w (.inl t') x'⟩
          rfl rfl (fun _ _ _ h => h) gsuppFiniteAll_pqPrimRawAns (fun _ _ => le_rfl) _ ρ').trans
          (dynX_canonPTagQ_qW tightWidths pqPrimRawAns (fun t' x' => pqMkBitsQ w (.inl t') x')
            (fun t' _ => by rcases t' with t' | t' <;> cases t' <;> rfl) t0 hg e ρ')
      · dsimp only [canonPrfMkQuery, dynX, pqMkRawSiteD, pqMkRawSiteDPlus]
        have hwb : pqMkBitsQ w (.inr tightWidths.prfMk) ((canonSaltE s tightWidths.prfMk e).eval ρ') =
            pqMkBitsQ w (.inr s) (e.eval ρ') := by
          dsimp only [pqMkBitsQ, Native.PqAnsBridge.pqPrfMkAnsBridge, Native.PqAnsBridge.pqPrfMkToQ,
            msgKeyPrfOracle, SignalPqxdh.Costed.saltKeyEnc]
          rw [canonSaltE_eval s tightWidths.prfMk le_rfl e ρ', WireIso.effectiveHkdfSaltBytes_some_toList]; rfl
        exact (Nat.add_le_add (canonSaltE_work hw64 hw192 s e ρ') hwb.le).trans
          ((Nat.le_of_eq (Nat.add_assoc _ _ _)).trans
            (Nat.add_le_add_left (Nat.le_of_eq (Nat.add_comm _ _)) _)))
    c (queriesIn_of_compQPred (prfMkTagInRangeB_ok tightWidths) c hRng) hEnv hc

/-- Pointwise `CompOkAt` transport across `reSampC` for `pqPrfMkIface`. -/
theorem compOkAt_reSampMk_transport {w : ℕ} (hw6 : 6 ≤ w) {Γ t}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hOps : CompOps (fun o => pqAuthMFOpB o = true) c)
    {Q : ∀ g : pqPrfMkIface.Tag, (pqPrfMkIface.dom g).denote → Prop}
    {ρ : Env Γ} {P : t.denote → Prop} {W_b : ℕ}
    (hOK : CompOkAt pqPrfMkIface w pqMkRawAns Q (pqMkRawSiteD w) c ρ P W_b) :
    let hw0 : 0 < w := by omega
    let cr := reSampC (pqBaseSampFn w hw0) c
    let Ar := pqMkReSampAns w hw0
    compFitsW w sEnc Ar cr ρ ∧
    (∀ y ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) Ar (wireEval cr ρ), P y) ∧
    compQFit (I := reSampI pqPrfMkIface (pqBaseSampFn w hw0)) Ar Q cr ρ ∧
    exactX Ar (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap) cr ρ ≤ W_b :=
  let hw0 : 0 < w := by bound_solve
  compOkAt_reSamp_gen (I := pqPrfMkIface) (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    pqMkRawAns (pqMkBitsQ w) (pqECNatPrfMkG w hw6 authAnsCap)
    (fun oa => (AuthCoreKReach.pqPrfMk_gsuppFiniteAll _ authAnsCap oa).subset
      (gsupp_mono_ans (fun g _ _ hy => le_trans hy (by
        rcases g with t0 | _
        · exact PqQuerySerG.auPTagCapG_le (by unfold authAnsCap; decide) t0
        · change 2 ^ 17 ≤ 2 ^ 23; decide)) oa))
    (fun s x => pqECNatReSampG_sampX _ _ _ rfl _ _ s x)
    (fun g x => pqECNatReSampG_queryX_bits_le w hw0 _ rfl (pqPrfMkQuerySer hw6)
      (auPrfMkCapG authAnsCap) g x) c hOps hOK

/-- Transport short-answer `compQFit` across `canonPrfMkC tightWidths` + `reSampC`. -/
theorem compQFit_canonPrfMkC_reSamp_short {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hRng : compQPred (prfMkTagInRangeB tightWidths) c = true) {ρ : Env Γ}
    (hq : compQFit pqMkShortRawAns AuthMkIntRes.AuMkShortDom c ρ) :
    compQFit (I := reSampI pqPrfMkIface (pqBaseSampFn w hw0)) (pqMkShortReSampAns w hw0)
      AuthMkIntRes.AuMkShortDom (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths c)) ρ := by
  let f : SampFn pqPrfMkIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  exact compQFit_reSampC_of f hSub pqMkShortRawAns _ _ ρ
    (compQFit_mapQueryComp_gen pqMkShortRawAns _ (canonPrfMkQuery tightWidths)
      (fun g hg e ρ' y hy => gsupp_canonMkQ_sub tightWidths le_rfl pqMkShortRawAns
        (fun t' x' y' => pqMkShortRawAns (.inl t') x' y') (fun _ _ _ => Iff.rfl)
        (fun t' x' y' => and_congr (by rcases t' with t' | t' <;> cases t' <;> exact Iff.rfl)
          (pqPrimRawAns_canon tightWidths t' x' y'))
        (fun _ x' _ h => ⟨by
          have h1 := h.1
          change _root_.MainSecurity.ShortAnsAt (_root_.SignalPqxdh.primSpec + _root_.SignalPqxdh.prfMsgKeysSpec)
            _ (.inr (SignalPqxdh.Costed.saltKeyEnc (some (_root_.SignalPqxdh.effectiveHkdfSaltBytes x').toList))) _ at h1
          unfold SignalPqxdh.Costed.saltKeyEnc at h1
          rwa [WireIso.effectiveHkdfSaltBytes_some_toList] at h1, h.2⟩) g hg e ρ' y hy)
      (fun g hg e ρ' hq0 => by
        rcases g with t0 | _
        · rw [canonPrfMkQuery, canonAuthPTagQuery_embedPrim]
          exact compQFit_embedPrim msgKeyPrfOracle pqMkShortRawAns
            (fun t' x' y' => pqMkShortRawAns (.inl t') x' y') _ AuthMkIntRes.AuShortPTag
            (fun _ _ _ h => h) (fun _ _ h => h) _ ρ'
            (compQFit_canonPTagQ tightWidths (fun t' x' y' => pqMkShortRawAns (.inl t') x' y')
              AuthMkIntRes.AuShortPTag (fun t' _ => by rcases t' with t' | t' <;> cases t' <;> exact id) t0 hg e ρ' hq0)
        · trivial)
      c (queriesIn_of_compQPred (prfMkTagInRangeB_ok tightWidths) c hRng) ρ hq)

/-- Transport honest `gsupp` postcondition across `canonPrfMkC tightWidths` + `reSampC`. -/
theorem gsupp_canonPrfMkC_reSamp_honest {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hRng : compQPred (prfMkTagInRangeB tightWidths) c = true) {ρ : Env Γ} {P : t.denote → Prop}
    (hP : ∀ y ∈ gsupp pqPrfMkIface HonestMkAnsR (wireEval c ρ), P y) :
    ∀ y ∈ gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw0)) HonestMkAnsR
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths c)) ρ), P y := by
  have hA : ∀ t' x' y', HonestPrimAnsR (canonAuthPTag tightWidths t')
      (canonDomCast tightWidths t' x') (canonCodCast tightWidths t' y') ↔ HonestPrimAnsR t' x' y' := by
    intro t' x' y'; rcases t' with t' | t' <;> cases t' <;> exact Iff.rfl
  let f : SampFn pqPrfMkIface := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x z hz => (pqBaseSampFn_support_eq w hw0 s x) ▸ hz
  intro y hy
  exact hP y (gsupp_mapQueryComp_sub HonestMkAnsR (canonPrfMkQuery tightWidths)
    (fun g hg e ρ' y' hy' => gsupp_canonMkQ_sub tightWidths le_rfl HonestMkAnsR HonestPrimAnsR
      (fun _ _ _ => Iff.rfl) hA (fun _ _ _ ⟨a, ha, heq⟩ => ⟨a, ha, heq⟩) g hg e ρ' y' hy')
    c (queriesIn_of_compQPred (prfMkTagInRangeB_ok tightWidths) c hRng) ρ y
    (gsupp_reSampC_subset f hSub HonestMkAnsR _ ρ y hy))

/-- Pointwise `CompOkAt` transport across `clampPhase1` on `PB 32 × PB 32` inputs. -/
theorem compOkAt_clampPhase1_pbPair32 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    (hOp : W.f = (pqAuthEMF w).opX)
    {out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [.prod (PB 32) (PB 32)] out)
    (x : Bytes × Bytes) (hx1 : x.1.length ≤ 2 ^ 20) (hx2 : x.2.length ≤ 2 ^ 20)
    {P : out.denote → Prop} {cap : ℕ}
    (hc : CompOkAt I w A Q W c (.cons (x.1.take 32, x.2.take 32) .nil) P cap) :
    CompOkAt I w A Q W (clampPhase1 c) (.cons x .nil) P (80000000 + cap) := by
  have hEnv : EnvFitsW w sEnc (.cons (t := .prod (PB 32) (PB 32)) x .nil) :=
    envFitsW_cons ⟨pbytes_valFitsW hw64 (by bound_solve), pbytes_valFitsW hw64 (by bound_solve)⟩ trivial
  have hTkIo : ∀ (bs : Bytes), bs.length ≤ 2 ^ 20 →
      Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesTakeK 32 32) bs + 1)) := fun bs hbs =>
    ioFits_of_le hw64 hw192 (by
      dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, Ops.ioW, AtomicPureOp.dom,
        AtomicPureOp.cod, AtomicPureOp.eval, Ty.io, _root_.ReductionDsl.AtomicSort.io]
      rw [List.length_take]; bound_solve)
  have hE : exprFitsW w sEnc (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) :=
    ⟨⟨trivial, pbytes_valFitsW hw64 (by change (x.1.take 32).length ≤ 2 ^ 26; rw [List.length_take]; bound_solve), hTkIo x.1 hx1⟩,
     ⟨trivial, pbytes_valFitsW hw64 (by change (x.2.take 32).length ≤ 2 ^ 26; rw [List.length_take]; bound_solve), hTkIo x.2 hx2⟩⟩
  have hW : exprWork W.f (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) ≤ 80000000 := by
    rw [hOp]; dsimp only [clampFixedE, exprWork, Expr.eval]
    change 0 + (pqAuthEMF w).opX (.pbytesTakeK 32 32) x.1 + (0 + (pqAuthEMF w).opX (.pbytesTakeK 32 32) x.2) ≤ 80000000
    have h1 : (pqAuthEMF w).opX (.pbytesTakeK 32 32) x.1 = 38 * x.1.length + 66 := pqEMF_opX_pbytesTakeK w 32 32 x.1
    have h2 : (pqAuthEMF w).opX (.pbytesTakeK 32 32) x.2 = 38 * x.2.length + 66 := pqEMF_opX_pbytesTakeK w 32 32 x.2
    rw [h1, h2]; bound_solve
  dsimp only [clampPhase1]
  refine compOkAt_bind hEnv (compOkAt_ret (cap := 80000000) hE (P := fun v => v = (x.1.take 32, x.2.take 32)) rfl hW) ?_
  intro v _ hv; subst hv; exact compOkAt_compRename_eq renClamp1 rfl hc

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
