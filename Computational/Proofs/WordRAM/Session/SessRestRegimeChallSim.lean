/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem1Reductions  -- proof-setup: allow-public-import Thm1.Mirror appears in MirrorReach and MirrorFits
public import Computational.Proofs.ReductionDsl.SM.Theorem1  -- proof-setup: allow-public-import mirror expressions appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import fig8SmOpsShallow and smOpMacro appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SrcOK, LExprOK, LiftQFree appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import RAMWidthOK and sessionRAMTimeMax appear in exported signatures
public import Computational.Proofs.WordRAM.Session.PureAuxExprTransfer  -- proof-setup: allow-public-import srcFitsW and macroWork appear in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import ProofLib.Solvers

/-!
# Shared Mirror-Simulator Regime Functor (`SessRestRegimeChallSim`)

**Not trusted.** Unified shared engine for Figure-8 (`#40`, `#41`) and Deliver-Forge (`#53`)
mirror-state simulators: source-invariant `SrcOK` combinators, op-freedom & `SMSamp.bit`,
`MirrorReach`/`MirrorFits`/`MirrorRegimeAt`/`srcFitsW_*`, and wire/literal helpers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (GameState Pos Record SMOp SMSamp boolEq gsEnc healedByE isSomeE leN
  mAcceptE mAfterCorrE mB mChall mChallContainsE mComp mCorrAllowedPaperE mCorrs mDeleteE
  mEpMgmtE mEpMgmtE_eval mEpoch mIdx mLeakE mLeaks mMaxAcc mMk mRecordE mSafeChE
  mSt mTL mTrans mWin maxAccGet maxAccSet maxN maxOpt maxOptE mirrorEnc mirrorTy otherE pGet
  pSet partyDec partyEnc partyEnc_partyDec posEnc posEq posIdx posSender posTy recCt recEnc
  posEpoch recPos recTy sendsInE smIface smIfaceDF smSig)
open CryptoVerification.E2E (Bytes toU8 vecU8)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros RAMWidthOK)
open ReductionDsl (AtomicPureOp Comp Env Expr IdKey Iface Ops Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig fig8SmIface fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr opPure smBlankExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux get_auxVar mapCtx
  mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle
  compilePureAuxExpr compilePureAuxExpr_eval)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8MsgT toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle
  smOpMacro smOpMacro_eval smPureAuxBundle)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK LiftQFree SrcOK
  exprFitsW_liftReX liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8CtV_fig8CtOfV fig8StV_fig8StOfV)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (exprFitsW_compilePureAuxExpr
  exprWork_compilePureAuxExpr macroWork srcFitsW)

/-- Source signature shared by all Figure-8 and Deliver-Forge SM simulators. -/
@[expose, reducible] def SmSrcSig (ℓ : ℕ) (Pt : Type) : Sig :=
  smSig Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Auxiliary identity-key pair type `(IdKey × IdKey)` in `atomicSig ℓ Pt`. -/
@[expose, reducible] def SmAuxT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod IdKey IdKey

theorem fits_mono' {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a :=
  lt_of_le_of_lt h hb

/-! ## §1. Source-Invariant `SrcOK` Combinators & Surjectivity -/

section SrcInvDefs

variable {S₁ S₂ : Sig}

@[expose] def SrcInv (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)}
    (R : auxT.denote → Env Γ → Prop) (ρ : Env (mapCtx f auxT Γ)) : Prop :=
  ∃ aux ρs, ρ = mapEnvAux f toDen aux ρs ∧ R aux ρs

@[expose] def SrcPost (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {t : Ty S₁}
    (R : auxT.denote → Env Γ → Prop) (S : auxT.denote → Env Γ → t.denote → Prop)
    (ρ : Env (mapCtx f auxT Γ)) (y : (mapTy f t).denote) : Prop :=
  ∃ aux ρs v, ρ = mapEnvAux f toDen aux ρs ∧ R aux ρs ∧ y = toVal f toDen t v ∧ S aux ρs v

theorem env_eta {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ = .cons (envHd ρ) (envTl ρ) := by cases ρ; rfl

theorem envHd_eq_get0 {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    envHd ρ = ρ.get .zero := by cases ρ; rfl

private theorem envTl_mapEnvAux (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote)
    {a : Ty S₁} {Γ : List (Ty S₁)} (ρs : Env (a :: Γ)) :
    envTl (mapEnvAux f toDen aux ρs) = mapEnvAux f toDen aux (envTl ρs) := by cases ρs; rfl

private theorem srcInv_cons (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {a : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → a.denote → Prop}
    (ρ' : Env (mapCtx f auxT (a :: Γ))) (h : SrcPost f toDen R S (envTl ρ') (envHd ρ')) :
    SrcInv f toDen (fun aux ρs' => R aux (envTl ρs') ∧ S aux (envTl ρs') (envHd ρs')) ρ' := by
  obtain ⟨aux, ρs, v, h1, hR, h2, hS⟩ := h
  exact ⟨aux, .cons v ρs, by rw [env_eta ρ', h1, h2]; rfl, hR, hS⟩

private theorem srcPost_tl (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {R' : auxT.denote → Env (a :: Γ) → Prop}
    {S : auxT.denote → Env Γ → t.denote → Prop}
    (hR : ∀ aux ρs', R' aux ρs' → R aux (envTl ρs'))
    (ρ' : Env (mapCtx f auxT (a :: Γ))) (y : (mapTy f t).denote)
    (h : SrcPost f toDen R' (fun aux ρs' v => S aux (envTl ρs') v) ρ' y) :
    SrcPost f toDen R S (envTl ρ') y := by
  obtain ⟨aux, ρs', v, h1, hR', h2, hS⟩ := h
  exact ⟨aux, envTl ρs', v, by rw [h1, envTl_mapEnvAux], hR _ _ hR', h2, hS⟩

private theorem toVal_surjective (f : S₁.Base → Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote)
    (hSurj : ∀ b y, ∃ x, toDen b x = y) :
    ∀ (t : Ty S₁) (y : (mapTy f t).denote), ∃ x, toVal f toDen t x = y
  | .unit, () => ⟨(), rfl⟩
  | .bool, b => ⟨b, rfl⟩
  | .nat, n => ⟨n, rfl⟩
  | .base b, y => hSurj b y
  | .prod a b, (ya, yb) =>
      let ⟨xa, ha⟩ := toVal_surjective f toDen hSurj a ya
      let ⟨xb, hb⟩ := toVal_surjective f toDen hSurj b yb
      ⟨(xa, xb), Prod.ext ha hb⟩
  | .sum a _, .inl ya =>
      let ⟨xa, ha⟩ := toVal_surjective f toDen hSurj a ya; ⟨.inl xa, congrArg Sum.inl ha⟩
  | .sum _ b, .inr yb =>
      let ⟨xb, hb⟩ := toVal_surjective f toDen hSurj b yb; ⟨.inr xb, congrArg Sum.inr hb⟩
  | .opt _, none => ⟨none, rfl⟩
  | .opt a, some ya =>
      let ⟨xa, ha⟩ := toVal_surjective f toDen hSurj a ya; ⟨some xa, congrArg Option.some ha⟩
  | .list a, ys => by
      have ih := toVal_surjective f toDen hSurj a
      induction ys with
      | nil => exact ⟨[], rfl⟩
      | cons y ys ihs =>
          obtain ⟨x, hx⟩ := ih y; obtain ⟨xs, hxs⟩ := ihs
          exact ⟨x :: xs, congrArg₂ List.cons hx hxs⟩
  | .tbl a, tbl =>
      ⟨fun n => Classical.choose (toVal_surjective f toDen hSurj a (tbl n)),
       funext fun n => Classical.choose_spec (toVal_surjective f toDen hSurj a (tbl n))⟩

private theorem toDenSM_surjective {ℓ : ℕ} {Pt : Type} :
    ∀ (b : (SmSrcSig ℓ Pt).Base) (y : (fSortSM ℓ Pt b).denote), ∃ x, toDenSM ℓ Pt b x = y
  | .key, () | .st2, () | .rcoins, () => ⟨(), rfl⟩
  | .st, y => ⟨ReductionDsl.fig8StOfV y, fig8StV_fig8StOfV y⟩
  | .msg, (p, m) => ⟨(ReductionDsl.lpubOfV p, m), by simp [toDenSM]⟩
  | .coins, y => ⟨y, rfl⟩
  | .ct, y => ⟨ReductionDsl.fig8CtOfV y, fig8CtV_fig8CtOfV y⟩

theorem toVal_surj_sm {ℓ : ℕ} {Pt : Type} (t : Ty (SmSrcSig ℓ Pt))
    (y : (mapTy (fSortSM ℓ Pt) t).denote) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) t v :=
  let ⟨v, hv⟩ := toVal_surjective (fSortSM ℓ Pt) (toDenSM ℓ Pt) toDenSM_surjective t y
  ⟨v, hv.symm⟩

end SrcInvDefs

section SrcInvComb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LReC" => liftReC C K Dh encPt encT decT lam I hw0

theorem sessOK_callQueryVar {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ : List (Ty S₁)) (g : I.Tag)
    {QPre : (I.dom g).denote → auxT.denote → Prop}
    {QPost : (I.dom g).denote → auxT.denote → (I.cod g).denote → Prop} {Bq : ℕ}
    (hWq : ∀ x a, QPre x a → Wd.q (.inr (.inr g)) x ≤ Bq)
    (hA : ∀ x a y, QPre x a → A (.inr (.inr g)) x y → ValFitsW w enc (I.cod g) y ∧ QPost x a y) :
    SessOK w enc A Wd
      (fun ρ : Env (I.dom g :: mapCtx f auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)))
      (LReC (callMacroAux f auxT Γ (Comp.query (O := FOps) (I := withAtomicSmp I) g (.var .zero))))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)) y) Bq :=
  (Fig8LiftReSOK.SessOK.liftRe_query (A := A) (Wd := Wd) (enc := enc)
    (P := fun ρ : Env (I.dom g :: mapCtx f auxT Γ) =>
      QPre (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)))
    (Q := fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar f auxT Γ)) y)
    (Be := 0) (Bq := Bq) g (.var .zero) rfl
    (fun ρ hp _ => by cases ρ; exact ⟨trivial, le_rfl, hWq _ _ hp⟩)
    (fun ρ hp _ y hy => by cases ρ; exact hA _ _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bq).le

section Bundle

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT}
  {toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote}

variable (w enc M toDen) in
structure LeafKit where
  AuxOK : auxT.denote → Prop
  OpOK : auxT.denote → (o : O₁.Op) → (O₁.dom o).denote → Prop
  hOpE : ∀ (aux : auxT.denote), AuxOK aux → ∀ o x,
    (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
      toVal M.fSort toDen (O₁.cod o) (O₁.eval o x)
  hOp : ∀ aux o x, OpOK aux o x →
    exprFitsW w enc (M.opMacro o) (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil))

variable (K decT hw0 Wd) in
@[expose] def SrcLeaf (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    (R : auxT.denote → Env Γ → Prop) (e : Expr O₁ Γ t) (B : ℕ) : Prop :=
  LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e) ∧
    ∀ aux ρs, R aux ρs → L.AuxOK aux ∧ srcFitsW w (L.OpOK aux) e ρs ∧
      exprWork (macroWork M toDen aux (fun o x => Wd.f (.inl (.inl o)) x)) e ρs ≤ B

private theorem lExprOK_srcLeaf (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {e : Expr O₁ Γ t} {B : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e B)
    (Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop)
    (hQ : ∀ aux ρs, R aux ρs →
      Q (mapEnvAux M.fSort toDen aux ρs) (toVal M.fSort toDen t (e.eval ρs))) :
    LExprOK K decT hw0 enc Wd (SrcInv M.fSort toDen R) (compilePureAuxExpr M e) Q B :=
  ⟨hL.1, fun _ ⟨aux, ρs, heq, hR⟩ _ => by
    subst heq; obtain ⟨hA, hfit, hwork⟩ := hL.2 aux ρs hR
    exact ⟨exprFitsW_compilePureAuxExpr M toDen aux (L.hOpE aux hA) w enc (L.OpOK aux)
      (L.hOp aux) e ρs hfit,
      by rw [exprWork_compilePureAuxExpr M toDen aux (L.hOpE aux hA)]; exact hwork,
      by rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux hA) e ρs]; exact hQ aux ρs hR⟩⟩

theorem SrcOK.ret_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ t} {B : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e B) (hS : ∀ aux ρs, R aux ρs → S aux ρs (e.eval ρs)) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.ret e)
      (SrcPost M.fSort toDen R S) B :=
  .ret (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨aux, ρs, _, rfl, hR, rfl, hS aux ρs hR⟩)

theorem SrcOK.bind_src {Γ : List (Ty S₁)} {a b : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {Sa : auxT.denote → Env Γ → a.denote → Prop}
    {Sb : auxT.denote → Env Γ → b.denote → Prop}
    {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b} {Bc Bk : ℕ}
    (hc : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) c
      (SrcPost M.fSort toDen R Sa) Bc)
    (hk : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ Sa aux (envTl ρs') (envHd ρs')))
      k (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ Sa aux (envTl ρs') (envHd ρs'))
        (fun aux ρs' v => Sb aux (envTl ρs') v)) Bk) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.bind c k)
      (SrcPost M.fSort toDen R Sb) (Bc + Bk) :=
  .bind (SrcPost M.fSort toDen R Sa) hc
    (hk.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)

theorem SrcOK.conseq_src {Γ : List (Ty S₁)} {t : Ty S₁}
    {R R' : auxT.denote → Env Γ → Prop} {S S' : auxT.denote → Env Γ → t.denote → Prop}
    {c : Comp O₁ I₁ Γ t} {B B' : ℕ}
    (h : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) c
      (SrcPost M.fSort toDen R S) B)
    (hR : ∀ aux ρs, R' aux ρs → R aux ρs)
    (hS : ∀ aux ρs v, R aux ρs → S aux ρs v → S' aux ρs v) (hB : B ≤ B') :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R') c
      (SrcPost M.fSort toDen R S') B' :=
  h.conseq (fun _ ⟨aux, ρs, h1, h2⟩ => ⟨aux, ρs, h1, hR _ _ h2⟩)
    (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2, h3, hS _ _ _ h2 h4⟩) hB

theorem SrcOK.caseOpt_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t} {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hn : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ e.eval ρs = none)) n
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ e.eval ρs = none) S) Bb)
    (hs : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = some (envHd ρs'))) s
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = some (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseOpt e n s)
      (SrcPost M.fSort toDen R S) (Be + Bb) := by
  refine .caseOpt (SrcPost M.fSort toDen R (fun aux ρs v => e.eval ρs = some v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR x hx => by
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx; exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩)
    (hn.conseq (fun ρ ⟨⟨aux, ρs, h1, hR⟩, he⟩ => by
      subst h1; rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux (hL.2 aux ρs hR).1)] at he
      exact ⟨aux, ρs, rfl, hR, Option.map_eq_none_iff.mp he⟩)
      (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2.1, h3, h4⟩) le_rfl)
    (hs.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)

theorem SrcOK.ite_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} {Bb Bbody : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R b Bb)
    (hc : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = true)) c
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = true) S) Bbody)
    (hd : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = false)) d
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = false) S) Bbody) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.ite b c d)
      (SrcPost M.fSort toDen R S) (Bb + Bbody) := by
  have br : ∀ (v : Bool) {k},
      SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = v)) k
        (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = v) S) Bbody →
      SrcOK K decT hw0 enc A Wd M
        (fun ρ => SrcInv M.fSort toDen R ρ ∧ (compilePureAuxExpr M b).eval ρ = v) k
        (SrcPost M.fSort toDen R S) Bbody :=
    fun v _ hk => hk.conseq (fun ρ ⟨⟨aux, ρs, h1, hR⟩, he⟩ => by
      subst h1; rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux (hL.2 aux ρs hR).1)] at he
      exact ⟨aux, ρs, rfl, hR, he⟩)
      (fun _ _ _ ⟨aux, ρs, v', h1, h2, h3, h4⟩ => ⟨aux, ρs, v', h1, h2.1, h3, h4⟩) le_rfl
  exact .ite (lExprOK_srcLeaf L hL _ fun _ _ _ => trivial) (br true hc) (br false hd)

theorem SrcOK.query_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} (g : I₁.Tag)
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → (I₁.cod g).denote → Prop}
    {e : Expr O₁ Γ (I₁.dom g)} {Be Bq : ℕ}
    {QPre : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
    {QPost : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hcall : SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.dom g) :: mapCtx M.fSort auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)))
      (LReC (callMacroAux M.fSort auxT Γ (M.queryMacro g)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)) y) Bq)
    (hpre : ∀ aux ρs, R aux ρs → QPre (toVal M.fSort toDen _ (e.eval ρs)) aux)
    (hpost : ∀ aux ρs y, R aux ρs → QPost (toVal M.fSort toDen _ (e.eval ρs)) aux y →
      ∃ v, y = toVal M.fSort toDen _ v ∧ S aux ρs v) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.query g e)
      (SrcPost M.fSort toDen R S) (Be + Bq) :=
  Fig8LiftReSOK.SrcOK.query_of_call g
    (SrcPost M.fSort toDen R (fun aux ρs v => v = e.eval ρs))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨aux, ρs, _, rfl, hR, rfl, rfl⟩) hcall
    (fun _ _ _ ⟨aux, ρs, _, h1, hR, hy, hv⟩ => by rw [h1, get_auxVar, hy, hv]; exact hpre aux ρs hR)
    (fun _ _ y _ ⟨aux, ρs, _, h1, hR, hy, hv⟩ hq => by
      rw [h1, get_auxVar, hy, hv] at hq
      obtain ⟨v', rfl, hS⟩ := hpost aux ρs y hR hq; exact ⟨aux, ρs, v', h1, hR, rfl, hS⟩)

theorem caseSum_src_drop (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop}
    {Rl : auxT.denote → Env (a :: Γ) → Prop} {Rr : auxT.denote → Env (b :: Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hRl : ∀ aux (ρ' : Env (a :: Γ)),
      R aux (envTl ρ') → e.eval (envTl ρ') = .inl (envHd ρ') → Rl aux ρ')
    (hRr : ∀ aux (ρ' : Env (b :: Γ)),
      R aux (envTl ρ') → e.eval (envTl ρ') = .inr (envHd ρ') → Rr aux ρ')
    (hl : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen Rl) l (fun ρ' z => Q (envTl ρ') z) Bb)
    (hr : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen Rr) r (fun ρ' z => Q (envTl ρ') z) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseSum e l r) Q (Be + Bb) := by
  refine .caseSum (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inl v))
    (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inr v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR =>
      ⟨fun _ hx => by cases hv : e.eval ρs <;> rw [hv] at hx <;> cases hx; exact ⟨aux, ρs, _, rfl, hR, rfl, hv⟩,
       fun _ hy => by cases hv : e.eval ρs <;> rw [hv] at hy <;> cases hy; exact ⟨aux, ρs, _, rfl, hR, rfl, hv⟩⟩)
    (hl.conseq (fun ρ' h => let ⟨aux, ρs', h1, h2, h3⟩ := srcInv_cons M.fSort toDen ρ' h.2; ⟨aux, ρs', h1, hRl aux ρs' h2 h3⟩)
      (fun _ _ _ h => h) le_rfl)
    (hr.conseq (fun ρ' h => let ⟨aux, ρs', h1, h2, h3⟩ := srcInv_cons M.fSort toDen ρ' h.2; ⟨aux, ρs', h1, hRr aux ρs' h2 h3⟩)
      (fun _ _ _ h => h) le_rfl)

theorem SrcOK.caseSum_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hl : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))) l
      (SrcPost M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb)
    (hr : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))) r
      (SrcPost M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseSum e l r)
      (SrcPost M.fSort toDen R S) (Be + Bb) :=
  caseSum_src_drop L hL (fun _ _ h he => ⟨h, he⟩) (fun _ _ h he => ⟨h, he⟩)
    (hl.conseq (fun _ h => h) (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
    (hr.conseq (fun _ h => h) (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)

end Bundle
end SrcInvComb

/-! ## §2. Op-Freedom, `smLeafKit`, & `SMSamp.bit` Sampling -/

section OpFree

@[expose] def opsAll {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && opsAll p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => opsAll p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => opsAll p a && opsAll p b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => opsAll p a && opsAll p b && opsAll p c

private theorem exprOps_of_opsAll_false {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), opsAll (fun _ => false) e = true →
      ExprOps (fun _ => False) e := by
  intro Γ t e he; induction e with | op _ _ _ => simp [opsAll] at he | _ => simp_all [opsAll, ExprOps]

private theorem exprWork_eq_zero_of_opsAll {S : Sig} {O : Ops S}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true) (ρ : Env Γ) : exprWork opX e ρ ≤ 0 := by
  simpa using exprWork_le_cost_on (opX := opX) (P := fun _ => False) (cOp := 0)
    (fun _ h => h.elim) e (exprOps_of_opsAll_false e he) ρ

theorem exprWork_eq_zero_of_opFree {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true) (ρ : Env Γ) : exprWork opX e ρ = 0 :=
  Nat.eq_zero_of_le_zero (exprWork_eq_zero_of_opsAll e he ρ)

theorem opsAll_of_opFree {S : Sig} {O : Ops S} (p : O.Op → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : opsAll (fun _ => false) e = true) :
    opsAll p e = true := by
  induction e with | op _ _ _ => simp [opsAll] at he | _ => simp_all [opsAll]

@[expose] def smLiftQFreeOp : SMOp → Bool
  | .eqCt => false
  | _ => true

section AtomicOpFree

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem qFree_inl2_renameM {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree tbl (inlOpsE (inlOpsE (Expr.renameM ξ e))) = qFree tbl (inlOpsE (inlOpsE e)) := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | op o a ih =>
      simp only [Expr.renameM, inlOpsE, qFree]
      exact congrArg (fun z => (!(tbl (Sum.inl (Sum.inl o))).isSome && z)) (ih ξ)
  | _ => simp only [Expr.renameM, inlOpsE, qFree, *]

theorem liftQFree_compilePureAuxExpr_of {ιW : Type} {W : OracleSpec ιW}
    {S₁ : Sig} {O₁ : Ops S₁} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    (p : O₁.Op → Bool)
    (hM : ∀ o, p o = true → LiftQFree (W := W) C K Dh encPt encT decT lam (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t), opsAll p e = true →
      LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e) := by
  intro Γ t e he; simp only [LiftQFree, liftReX] at hM ⊢
  induction e with
  | op o a iha =>
      simp only [opsAll, Bool.and_eq_true] at he
      exact Bool.and_eq_true_iff.2
        ⟨iha he.2, (qFree_inl2_renameM _ _ (M.opMacro o)).trans (hM o he.1)⟩
  | _ => simp_all [opsAll, compilePureAuxExpr, inlOpsE, qFree]

theorem smOpMacro_liftQFree {ιW : Type} {W : OracleSpec ιW} (o : SMOp) (ho : smLiftQFreeOp o = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with | eqCt => cases ho | _ => rfl

omit K decT in
/-- Generic `LeafKit` for any SM `PureAuxBundle` (`smPureAuxBundle` or `smDFPureAuxBundle`). -/
@[expose] def smLeafKitGen (w : ℕ) [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {I₁ : Iface (SmSrcSig ℓ Pt) (unifSpec + W)}
    (smpMac : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) [mapTy (fSortSM ℓ Pt) (I₁.smp.sDom s), SmAuxT ℓ Pt]
      (mapTy (fSortSM ℓ Pt) (I₁.smp.sTy s)))
    (qMac : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) [mapTy (fSortSM ℓ Pt) (I₁.dom g), SmAuxT ℓ Pt]
      (mapTy (fSortSM ℓ Pt) (I₁.cod g)))
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w enc (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil))) :
    LeafKit (I := withAtomicSmp I) w enc
      ({ fSort := fSortSM ℓ Pt, opMacro := smOpMacro ℓ Pt C Dh encPt encT lam,
         sampMacro := smpMac, queryMacro := qMac } :
        PureAuxBundle (SmSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt)
          (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (SmAuxT ℓ Pt))
      (toDenSM ℓ Pt) where
  AuxOK := (· = (idOf .A, idOf .B))
  OpOK := OpOK
  hOpE := by
    rintro _ rfl o x
    exact smOpMacro_eval (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (idOf := idOf) o x
  hOp := hOp

theorem srcLeaf_opFree {w : ℕ} [BitCodec Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) auxT}
    {toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote}
    (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {e : Expr O₁ Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e))
    (hfree : opsAll (fun _ => false) e = true)
    (hR : ∀ aux ρs, R aux ρs → L.AuxOK aux ∧ srcFitsW w (L.OpOK aux) e ρs) :
    SrcLeaf K decT hw0 Wd L R e 0 :=
  ⟨hq, fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2, exprWork_eq_zero_of_opsAll e hfree ρs⟩⟩

private theorem sessOK_sampleBit_lift {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {Renv : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {Bs : ℕ}
    (hBs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (liftReC C K Dh encPt encT decT lam I hw0
        (.bind (.ret Expr.unit)
          (callMacroAux (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ
            (Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
              (I := withAtomicSmp I) UniformSamplerTag.bool .unit))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (t := .bool) Renv (fun _ _ _ => True)) Bs := by
  have hu : SessOK w enc A Wd (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (liftReC C K Dh encPt encT decT lam I hw0 (.ret Expr.unit)) (fun _ _ => True) 0 :=
    Fig8LiftReSOK.SessOK.liftRe_ret (A := A) (Wd := Wd) (enc := enc) .unit rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork])
  have hk := (Fig8LiftReSOK.SessOK.liftRe_sample_bool (A := A) (Wd := Wd) (enc := enc)
      (Be := 0) (Bs := Bs) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], hBs⟩)
      (fun _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
    (P' := fun (ρ : Env (.unit :: mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ)) =>
      SrcInv (S₁ := SmSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv (envTl ρ) ∧ True)
    (Q' := fun (ρ : Env (.unit :: mapCtx (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ)) y =>
      SrcPost (S₁ := SmSrcSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (t := .bool) Renv
        (fun _ _ _ => True) (envTl ρ) y)
    (fun _ _ => trivial)
    (fun _ y ⟨⟨aux, ρs, h1, hR⟩, _⟩ _ => ⟨aux, ρs, y, h1, hR, rfl, trivial⟩) (Nat.zero_add Bs).le
  exact (Fig8LiftReSOK.SessOK.liftRe_bind hu hk).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le

/-- `SMSamp.bit` sampling certificate for `smPureAuxBundle` (Figure-8). -/
theorem srcOK_sample_smBit {w : ℕ} [BitCodec Pt] [SampleableType Pt] {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {Renv : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {Bs : ℕ}
    (hBs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SrcOK K decT hw0 enc A Wd (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (.sample (I := smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)) SMSamp.bit .unit)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (t := .bool) Renv (fun _ _ _ => True)) Bs :=
  SrcOK.lifted (sessOK_sampleBit_lift hBs)

/-- `SMSamp.bit` sampling certificate for `smDFPureAuxBundle` (Deliver-Forge). -/
theorem srcOK_sample_smBitDF {w : ℕ} [BitCodec Pt] [SampleableType Pt] {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {Γ : List (Ty (SmSrcSig ℓ Pt))} {Renv : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {Bs : ℕ}
    (hBs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SrcOK K decT hw0 enc A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) Renv)
      (.sample (I := smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt)) SMSamp.bit .unit)
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) (t := .bool) Renv (fun _ _ _ => True)) Bs :=
  SrcOK.lifted (sessOK_sampleBit_lift hBs)

end AtomicOpFree

section MirrorOpsAll

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)}

theorem opsAll_pGet {Γ} {t : Ty _} (p : O'.Op → Bool)
    (m : Expr O' Γ (.prod t t)) (q : Expr O' Γ .bool)
    (hm : opsAll p m = true) (hq : opsAll p q = true) : opsAll p (pGet m q) = true := by
  simp [pGet, opsAll, Expr.v0, hm, hq]

theorem opsAll_isSomeE {Γ} {a : Ty _} (p : O'.Op → Bool) (e : Expr O' Γ (.opt a))
    (he : opsAll p e = true) : opsAll p (isSomeE e) = true := by simp [isSomeE, opsAll, he]

theorem opsAll_mSafeChE {Γ} (p : O'.Op → Bool) (Δ : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (hs : opsAll p s = true) (hq : opsAll p q = true) :
    opsAll p (mSafeChE Δ s q) = true := by
  simp [mSafeChE, healedByE, mEpoch, mTL, pGet, leN, opsAll, Expr.v0, Expr.v1, hs, hq]

theorem opsAll_mEpMgmtE {Γ} (p : O'.Op → Bool) (Δ qep : ℕ) (s : Expr O' Γ mirrorTy)
    (q bad : Expr O' Γ .bool) (hs : opsAll p s = true) (hq : opsAll p q = true)
    (hb : opsAll p bad = true) : opsAll p (mEpMgmtE Δ qep s q bad) = true := by
  simp [mEpMgmtE, sendsInE, mSafeChE, mLeakE, healedByE, maxOptE, maxN, leN, mMk, mSt, mB,
    mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, pGet, pSet,
    opsAll, Expr.v0, Expr.v1, hs, hq, hb]

theorem opsAll_mRecordE {Γ} (p : O'.Op → Bool) (Δ : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (r : Expr O' Γ recTy) (isChall : Expr O' Γ .bool)
    (hs : opsAll p s = true) (hq : opsAll p q = true) (hr : opsAll p r = true)
    (hc : opsAll p isChall = true) : opsAll p (mRecordE Δ s q r isChall) = true := by
  simp [mRecordE, mSafeChE, healedByE, leN, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans,
    mChall, mComp, mMaxAcc, mLeaks, mCorrs, recPos, posIdx, pSet, pGet, opsAll, Expr.v0,
    Expr.v1, hs, hq, hr, hc]

theorem opsAll_mAcceptE {Γ} (p : O'.Op → Bool) (Kc : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (pos : Expr O' Γ posTy)
    (hs : opsAll p s = true) (hq : opsAll p q = true) (hp : opsAll p pos = true) :
    opsAll p (mAcceptE Kc s q pos) = true := by
  simp [mAcceptE, mDeleteE, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
    mMaxAcc, mLeaks, mCorrs, maxAccGet, maxAccSet, maxN, leN, recPos, posEq, posSender,
    posEpoch, posIdx, boolEq, pGet, pSet, opsAll, Expr.v0, Expr.v1, Expr.v2, hs, hq, hp]

theorem opsAll_mChallContainsE {Γ} (p : O'.Op → Bool) (Kc : ℕ) (s : Expr O' Γ mirrorTy)
    (pos : Expr O' Γ posTy) (hs : opsAll p s = true) (hp : opsAll p pos = true) :
    opsAll p (mChallContainsE Kc s pos) = true := by
  simp [mChallContainsE, mChall, posEq, posSender, posEpoch, posIdx, boolEq, opsAll, Expr.v0,
    Expr.v1, hs, hp]

theorem opsAll_mAfterCorrE {Γ} (p : O'.Op → Bool) (Kc : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (hs : opsAll p s = true) (hq : opsAll p q = true) :
    opsAll p (mAfterCorrE Kc s q) = true := by
  simp [mAfterCorrE, mLeakE, maxOptE, maxN, leN, mMk, mSt, mB, mWin, mEpoch, mIdx, mTL,
    mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs, recPos, posSender, boolEq, otherE, pGet,
    opsAll, Expr.v0, Expr.v1, Expr.v2, hs, hq]

end MirrorOpsAll

end OpFree

/-! ## §3. Unified `MirrorReach`, `MirrorFits`, `MirrorRegimeAt`, & `srcFitsW_*` -/

section MirrorModel

structure MirrorReach {Msg C : Type} (MsgOK : Msg → Prop) (CtOK : C → Prop)
    (B₀ qep qFuel k : ℕ) (st : CryptoGames.SM.Thm1.Mirror Msg C) : Prop where
  k_le : k ≤ qFuel
  trans_le : st.trans.length + k ≤ qFuel
  chall_le : st.chall.length + k ≤ qFuel
  leaks_le : st.leaks.length + k ≤ qFuel
  corrs_le : st.corrs.length + k ≤ qFuel
  comp_le : st.comp.length ≤ (qFuel - k) * qFuel
  epoch_le : ∀ P, st.epoch P ≤ max qep B₀
  idx_le : ∀ P, st.idx P + k ≤ qFuel
  tL_ok : ∀ l, st.tL = some l → l ≤ max qep B₀
  leaks_ok : ∀ l ∈ st.leaks, l ≤ max qep B₀
  corrs_ok : ∀ x ∈ st.corrs, x.2 ≤ max qep B₀
  maxAcc_le : ∀ P t, st.maxAcc P t ≤ max qFuel B₀
  trans_ok : ∀ r ∈ st.trans, r.pos.epoch ≤ qep ∧ r.pos.idx ≤ qFuel ∧ MsgOK r.msg ∧ CtOK r.ct
  chall_pos : ∀ pos ∈ st.chall, pos.epoch ≤ qep ∧ pos.idx ≤ qFuel
  comp_pos : ∀ pos ∈ st.comp, pos.epoch ≤ qep ∧ pos.idx ≤ qFuel

namespace MirrorReach

variable {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop} {B₀ qep qFuel : ℕ}

theorem init (b : Bool) :
    MirrorReach MsgOK CtOK B₀ qep qFuel qFuel
      ({ st := fun _ => (), b := b } : CryptoGames.SM.Thm1.Mirror Msg C) :=
  ⟨le_rfl, by simp, by simp, by simp, by simp, by simp, fun _ => Nat.zero_le _, by simp,
    (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => Nat.zero_le _,
    (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem mono {k₁ k₂ : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hk : k₂ ≤ k₁) (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k₁ st) :
    MirrorReach MsgOK CtOK B₀ qep qFuel k₂ st :=
  ⟨hk.trans hs.k_le, by have := hs.trans_le; omega, by have := hs.chall_le; omega,
    by have := hs.leaks_le; omega, by have := hs.corrs_le; omega,
    hs.comp_le.trans (Nat.mul_le_mul_right qFuel (Nat.sub_le_sub_left hk qFuel)),
    hs.epoch_le, fun P => by have := hs.idx_le P; omega, hs.tL_ok, hs.leaks_ok, hs.corrs_ok,
    hs.maxAcc_le, hs.trans_ok, hs.chall_pos, hs.comp_pos⟩

private theorem maxOpt_le {tL : Option ℕ} {l B : ℕ}
    (htL : ∀ l₀, tL = some l₀ → l₀ ≤ B) (hl : l ≤ B) : maxOpt tL l ≤ B := by
  cases tL with | none => exact hl | some l₀ => exact max_le (htL l₀ rfl) hl

private theorem epMgmt_props {Δ : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C}
    {P : Party} {bad : Bool} {k : ℕ}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st)
    (hep : st.epMgmt Δ qep P bad = some s₁) :
    s₁.epoch P ≤ qep ∧ (∀ Q, s₁.epoch Q ≤ max qep B₀) ∧ (∀ Q, s₁.idx Q ≤ st.idx Q) ∧
      s₁.trans = st.trans ∧ s₁.chall = st.chall ∧ s₁.comp = st.comp ∧
      s₁.corrs = st.corrs ∧ s₁.maxAcc = st.maxAcc ∧ s₁.leaks.length ≤ st.leaks.length + 1 ∧
      (∀ l, s₁.tL = some l → l ≤ max qep B₀) ∧ (∀ l ∈ s₁.leaks, l ≤ max qep B₀) := by
  unfold GameState.epMgmt at hep
  split_ifs at hep with hsend hcap₁ hlk hcap₂ <;> simp only [Option.some.injEq] at hep
  · subst hep
    have hepMax : st.epoch P + 1 ≤ max qep B₀ := le_trans (by omega) (le_max_left _ _)
    have hm := maxOpt_le hs.tL_ok hepMax
    refine ⟨by simp [GameState.leak]; omega,
      fun Q => by by_cases hQ : Q = P <;> simp [GameState.leak, hQ, hepMax, hs.epoch_le Q],
      fun Q => by by_cases hQ : Q = P <;> simp [GameState.leak, hQ],
      rfl, rfl, rfl, rfl, rfl, by simp [GameState.leak],
      fun l hl => by simp only [GameState.leak, Option.some.injEq] at hl; subst hl; exact hm,
      fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl; exact hm; exact hs.leaks_ok l hl⟩
  · subst hep
    have hepMax : st.epoch P + 1 ≤ max qep B₀ := le_trans (by omega) (le_max_left _ _)
    refine ⟨by simp; omega,
      fun Q => by by_cases hQ : Q = P <;> simp [hQ, hepMax, hs.epoch_le Q],
      fun Q => by by_cases hQ : Q = P <;> simp [hQ],
      rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, hs.tL_ok, hs.leaks_ok⟩
  · subst hep
    exact ⟨by omega, hs.epoch_le, fun _ => le_rfl, rfl, rfl, rfl, rfl, rfl,
      Nat.le_succ _, hs.tL_ok, hs.leaks_ok⟩

theorem epMgmt {Δ n : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C} {P : Party} {bad : Bool}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (hep : st.epMgmt Δ qep P bad = some s₁) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n s₁ := by
  obtain ⟨_, hepQ, hidxQ, htr, hch, hcp, hcr, hma, hlkLen, htL, hlks⟩ := epMgmt_props hs hep
  exact ⟨by have := hs.k_le; omega, by rw [htr]; have := hs.trans_le; omega,
    by rw [hch]; have := hs.chall_le; omega, by have := hs.leaks_le; omega,
    by rw [hcr]; have := hs.corrs_le; omega,
    by rw [hcp]; exact hs.comp_le.trans (Nat.mul_le_mul_right qFuel (by omega)),
    hepQ, fun Q => by have := hidxQ Q; have := hs.idx_le Q; omega, htL, hlks,
    hcr ▸ hs.corrs_ok, hma ▸ hs.maxAcc_le, htr ▸ hs.trans_ok, hch ▸ hs.chall_pos, hcp ▸ hs.comp_pos⟩

theorem record {Δ n : ℕ} {st s₁ : CryptoGames.SM.Thm1.Mirror Msg C}
    {P : Party} {bad isChall : Bool} {m : Msg} {c : C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (hep : st.epMgmt Δ qep P bad = some s₁) (hm : MsgOK m) (hc : CtOK c) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n
      (s₁.record Δ P () ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall) := by
  obtain ⟨hepP, hepQ, hidxQ, htr, hch, hcp, hcr, hma, _, htL, hlks⟩ := epMgmt_props hs hep
  have hn := hs.k_le
  have hidxP : s₁.idx P + (n + 1) ≤ qFuel := by have := hidxQ P; have := hs.idx_le P; omega
  have hpos : (⟨P, s₁.epoch P, s₁.idx P + 1⟩ : Pos).epoch ≤ qep ∧
      (⟨P, s₁.epoch P, s₁.idx P + 1⟩ : Pos).idx ≤ qFuel := ⟨hepP, by dsimp; omega⟩
  have hcomp1 : (qFuel - (n + 1)) * qFuel + 1 ≤ (qFuel - n) * qFuel := by
    rw [show qFuel - n = (qFuel - (n + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨by omega, by simp [GameState.record, htr]; have := hs.trans_le; omega,
    by simp only [GameState.record, hch]; cases isChall <;> simp <;> (have := hs.chall_le; omega),
    by simp [GameState.record]; have := hs.leaks_le; omega,
    by simp [GameState.record, hcr]; have := hs.corrs_le; omega,
    by simp only [GameState.record, hcp]; have h0 := hs.comp_le; split_ifs <;> simp <;> omega,
    hepQ, fun Q => by
      simp only [GameState.record]; by_cases hQ : Q = P
      · subst hQ; simp; omega
      · simp [hQ]; have := hidxQ Q; have := hs.idx_le Q; omega,
    htL, hlks, by simpa only [GameState.record, hcr] using hs.corrs_ok,
    by simpa only [GameState.record, hma] using hs.maxAcc_le,
    fun r hr => by
      simp only [GameState.record, htr, List.mem_cons] at hr
      rcases hr with rfl | hr; exact ⟨hpos.1, hpos.2, hm, hc⟩; exact hs.trans_ok r hr,
    fun pos hp => by
      simp only [GameState.record, hch] at hp; split_ifs at hp
      · rcases List.mem_cons.mp hp with rfl | hp; exact hpos; exact hs.chall_pos pos hp
      · exact hs.chall_pos pos hp,
    fun pos hp => by
      simp only [GameState.record, hcp] at hp; split_ifs at hp
      · exact hs.comp_pos pos hp
      · rcases List.mem_cons.mp hp with rfl | hp; exact hpos; exact hs.comp_pos pos hp⟩

theorem accept_take {n K : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st)
    (P : Party) (pos : Pos) (hep : pos.epoch ≤ max qep B₀) (hidx : pos.idx ≤ max qFuel B₀) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n ({ st with comp := st.comp.take K }.accept P () pos) := by
  have hn := hs.k_le
  have hcompSub : (qFuel - (n + 1)) * qFuel ≤ (qFuel - n) * qFuel :=
    Nat.mul_le_mul_right qFuel (by omega)
  refine ⟨by omega,
    by simp only [GameState.accept, GameState.delete]
       have := List.length_filter_le (fun r : Record Msg C => r.pos != pos) st.trans
       have := hs.trans_le; omega,
    by simp only [GameState.accept, GameState.delete]
       have := List.length_filter_le (· != pos) st.chall; have := hs.chall_le; omega,
    by simp [GameState.accept, GameState.delete]; have := hs.leaks_le; omega,
    by simp [GameState.accept, GameState.delete]; have := hs.corrs_le; omega,
    by simp only [GameState.accept, GameState.delete]
       have h1 := List.length_filter_le (· != pos) (st.comp.take K)
       have h2 : (st.comp.take K).length ≤ st.comp.length := by simp
       exact (h1.trans h2).trans (hs.comp_le.trans hcompSub),
    fun Q => by
      simp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self]; exact max_le (hs.epoch_le Q) hep
      · simp only [Function.update_of_ne hQ]; exact hs.epoch_le Q,
    fun Q => by simp [GameState.accept, GameState.delete]; have := hs.idx_le Q; omega,
    hs.tL_ok, hs.leaks_ok, hs.corrs_ok,
    fun Q t => by
      simp only [GameState.accept, GameState.delete]
      split_ifs; exact max_le (hs.maxAcc_le Q t) hidx; exact hs.maxAcc_le Q t,
    fun r hr => hs.trans_ok r (List.mem_of_mem_filter hr),
    fun p hp => hs.chall_pos p (List.mem_of_mem_filter hp),
    fun p hp => hs.comp_pos p (List.mem_of_mem_take (List.mem_of_mem_filter hp))⟩

theorem afterCorr {n : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel (n + 1) st) (P : Party) :
    MirrorReach MsgOK CtOK B₀ qep qFuel n (st.afterCorr P) := by
  have hn := hs.k_le
  have hm := maxOpt_le hs.tL_ok (max_le (hs.epoch_le .A) (hs.epoch_le .B))
  have hcompApp : st.trans.length + st.comp.length ≤ (qFuel - n) * qFuel := by
    have := hs.trans_le; have := hs.comp_le
    rw [show qFuel - n = (qFuel - (n + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨by omega, by simp [GameState.afterCorr, GameState.leak]; have := hs.trans_le; omega,
    by simp [GameState.afterCorr, GameState.leak]; have := hs.chall_le; omega,
    by simp [GameState.afterCorr, GameState.leak]; have := hs.leaks_le; omega,
    by simp [GameState.afterCorr, GameState.leak]; have := hs.corrs_le; omega,
    by simp only [GameState.afterCorr, GameState.leak, List.length_append, List.length_map]
       have := List.length_filter_le (fun r : Record Msg C => r.pos.sender == P.other) st.trans
       omega,
    hs.epoch_le, fun Q => by simp [GameState.afterCorr, GameState.leak]; have := hs.idx_le Q; omega,
    fun l hl => by
      simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hl; subst hl; exact hm,
    fun l hl => by
      simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hl
      rcases hl with rfl | hl; exact hm; exact hs.leaks_ok l hl,
    fun x hx => by
      simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hx
      rcases hx with rfl | hx; exact hs.epoch_le P; exact hs.corrs_ok x hx,
    hs.maxAcc_le, hs.trans_ok, hs.chall_pos,
    fun pos hp => by
      simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨r, hr, rfl⟩ | hp
      · have htr := hs.trans_ok r (List.mem_of_mem_filter hr); exact ⟨htr.1, htr.2.1⟩
      · exact hs.comp_pos pos hp⟩

theorem inTransit_mem [DecidableEq C] {st : CryptoGames.SM.Thm1.Mirror Msg C}
    {Q : Party} {c : C} {r : Record Msg C} (h : st.inTransit Q c = some r) : r ∈ st.trans :=
  List.mem_of_find?_eq_some h

end MirrorReach

structure MirrorFits {Msg C : Type} (w Δ : ℕ) (st : CryptoGames.SM.Thm1.Mirror Msg C) : Prop where
  epoch : ∀ P, Fits w (st.epoch P + 1)
  tL : ∀ l, st.tL = some l → Fits w (l + Δ)
  leaks : Fits w (st.leaks.length + 1)
  trans : Fits w (st.trans.length + 1)
  chall : Fits w (st.chall.length + 1)
  comp : Fits w (st.comp.length + st.trans.length + 1)
  corrs : Fits w (st.corrs.length + 1)

theorem MirrorFits.of_reach {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop}
    {B₀ qep qFuel k w Δ : ℕ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st)
    (hD : Fits w (qFuel * qFuel + qFuel + max qep B₀ + Δ + 1)) : MirrorFits w Δ st := by
  have hcomp : st.comp.length ≤ qFuel * qFuel :=
    hs.comp_le.trans (Nat.mul_le_mul_right qFuel (Nat.sub_le qFuel k))
  exact ⟨fun P => fits_mono' (by have := hs.epoch_le P; omega) hD,
    fun l hl => fits_mono' (by have := hs.tL_ok l hl; omega) hD,
    fits_mono' (by have := hs.leaks_le; omega) hD,
    fits_mono' (by have := hs.trans_le; omega) hD,
    fits_mono' (by have := hs.chall_le; omega) hD,
    fits_mono' (by have := hs.trans_le; omega) hD,
    fits_mono' (by have := hs.corrs_le; omega) hD⟩

/-- Unified mirror word-size regime parameterized by loop/fuel ceiling `K`. -/
structure MirrorRegimeAt (w K qep B₀ : ℕ) : Prop where
  hK : Fits w K
  h2 : Fits w 2
  hΔ : Fits w 3
  hqep : Fits w qep
  hD : Fits w (K * K + K + max qep B₀ + 3 + 1)

theorem MirrorRegimeAt.of_bounds {w q K qep B₀ : ℕ} (hKq : K ≤ q + 2) (hqep : qep ≤ q + 5)
    (hB₀ : B₀ ≤ 2 ^ 60) (hq : Fits w (2 * (q + 2) ^ 2 + 2 ^ 61)) : MirrorRegimeAt w K qep B₀ := by
  have hsq : K * K + K ≤ (q + 2) ^ 2 + (q + 2) := by nlinarith
  have hq5 : q + 5 ≤ (q + 2) ^ 2 + 1 := by nlinarith
  have hmax : max qep B₀ ≤ q + 5 + 2 ^ 60 := by omega
  have hsum : K * K + K + max qep B₀ + 3 + 1 ≤ 2 * (q + 2) ^ 2 + 2 ^ 61 := by nlinarith
  exact ⟨fits_mono' (by nlinarith) hq, fits_mono' (by nlinarith) hq, fits_mono' (by nlinarith) hq,
    fits_mono' (by nlinarith) hq, fits_mono' hsum hq⟩

theorem MirrorRegimeAt.of_hW {ℓ w n qep' q K qep B₀ : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep' q n) n)
    (hKq : K ≤ q + 2) (hqep : qep ≤ q + 5) (hB₀ : B₀ ≤ 2 ^ 60) : MirrorRegimeAt w K qep B₀ := by
  have hH := sessionRAMTimeMax_fits_headroom64 hw64 hW
  refine MirrorRegimeAt.of_bounds hKq hqep hB₀ ?_
  unfold Fits
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hY' : 2 ^ 48 * (q + 2) ^ 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hH
  clear hH hW; generalize (q + 2) ^ 2 = Y at hY' ⊢; generalize 2 ^ w = X at hY' h64 ⊢; omega

theorem MirrorRegimeAt.fits_le {w K qep B₀ qFuel k : ℕ} {Msg C : Type}
    {MsgOK : Msg → Prop} {CtOK : C → Prop} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hR : MirrorRegimeAt w K qep B₀) (hqf : qFuel ≤ K)
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st) : MirrorFits w 3 st :=
  MirrorFits.of_reach hs (fits_mono' (by nlinarith) hR.hD)

theorem MirrorRegimeAt.idx_succ_fits {w K qep B₀ qFuel k : ℕ} {Msg C : Type}
    {MsgOK : Msg → Prop} {CtOK : C → Prop} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hR : MirrorRegimeAt w K qep B₀) (hqf : qFuel ≤ K)
    (hs : MirrorReach MsgOK CtOK B₀ qep qFuel k st) (P : Party) : Fits w (st.idx P + 1) :=
  fits_mono' (by have := hs.idx_le P; omega) hR.hD

/-- Unified `ValFitsW` for encoded `Thm1.Mirror` states at any `qFuel ≤ K`. -/
theorem valFitsW_toVal_mirrorEnc {ℓ w K qep capNat qFuel k : ℕ} {Pt : Type} [BitCodec Pt]
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    {st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hReg : MirrorRegimeAt w K qep capNat) (hqf : qFuel ≤ K)
    (hMsg : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCt : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (fSortSM ℓ Pt) mirrorTy)
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) mirrorTy (mirrorEnc st)) := by
  have hqepF : ∀ n, n ≤ qep → Fits w n := fun _ hn => fits_mono' hn hReg.hqep
  have hqFF : ∀ n, n ≤ qFuel → Fits w n := fun _ hn => fits_mono' (hn.trans hqf) hReg.hK
  have hMaxEp : ∀ n, n ≤ max qep capNat → Fits w n := fun _ hn => fits_mono' (by omega) hReg.hD
  have hMaxIdx : ∀ n, n ≤ max qFuel capNat → Fits w n := fun _ hn =>
    fits_mono' (by have : max qFuel capNat ≤ qFuel + max qep capNat := Nat.max_le.mpr ⟨by omega, by omega⟩; omega) hReg.hD
  have hCompLen : Fits w st.comp.length :=
    fits_mono' ((hreach.comp_le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans
      ((Nat.mul_le_mul hqf hqf).trans (by omega))) hReg.hD
  dsimp only [mirrorEnc, gsEnc, toVal, ValFitsW]
  refine ⟨⟨trivial, trivial⟩, trivial, trivial,
    ⟨hMaxEp _ (hreach.epoch_le .A), hMaxEp _ (hreach.epoch_le .B)⟩,
    ⟨hqFF _ (by have := hreach.idx_le .A; omega), hqFF _ (by have := hreach.idx_le .B; omega)⟩,
    by cases htL : st.tL with | none => trivial | some l => exact hMaxEp l (hreach.tL_ok l htL),
    ?_, ?_, ?_,
    ⟨fun i _ => hMaxIdx _ (hreach.maxAcc_le .A i), fun i _ => hMaxIdx _ (hreach.maxAcc_le .B i)⟩,
    ?_, ?_⟩
  · simp only [List.length_map, List.mem_map]
    refine ⟨hqFF _ (by have := hreach.trans_le; omega), ?_⟩
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨hep, hidx, hm, hc⟩ := hreach.trans_ok r hr
    exact ⟨⟨trivial, hqepF _ hep, hqFF _ hidx⟩, hMsg r.msg hm, hCt r.ct hc⟩
  · simp only [List.length_map, List.mem_map]
    refine ⟨hqFF _ (by have := hreach.chall_le; omega), ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hep, hidx⟩ := hreach.chall_pos p hp; exact ⟨trivial, hqepF _ hep, hqFF _ hidx⟩
  · simp only [List.length_map, List.mem_map]
    refine ⟨hCompLen, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hep, hidx⟩ := hreach.comp_pos p hp; exact ⟨trivial, hqepF _ hep, hqFF _ hidx⟩
  · simp only [List.length_map, List.mem_map]
    refine ⟨hqFF _ (by have := hreach.leaks_le; omega), ?_⟩
    rintro _ ⟨l, hl, rfl⟩; exact hMaxEp l (hreach.leaks_ok l hl)
  · simp only [List.length_map, List.mem_map]
    refine ⟨hqFF _ (by have := hreach.corrs_le; omega), ?_⟩
    rintro _ ⟨_, ⟨pe, hpe, rfl⟩, rfl⟩; exact ⟨trivial, hMaxEp _ (hreach.corrs_ok pe hpe)⟩

section MirrorExprFits

local syntax "vfits" : tactic
local macro_rules
  | `(tactic| vfits) => `(tactic| first
      | exact True.intro | assumption | (refine ⟨?_, ?_⟩ <;> vfits) | (split <;> vfits))

section GenFits
variable {S' : Sig} {O' : Ops S'} {w : ℕ} {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}

theorem srcFitsW_ite_of {Γ : List (Ty S')} {t : Ty S'} {c : Expr O' Γ .bool}
    {a b : Expr O' Γ t} {ρ : Env Γ} (hc : srcFitsW w OpOK c ρ) (ha : srcFitsW w OpOK a ρ)
    (hb : srcFitsW w OpOK b ρ) : srcFitsW w OpOK (.ite c a b) ρ := ⟨hc, by split <;> assumption⟩

theorem srcFitsW_pGet {Γ} {t : Ty S'} {m : Expr O' Γ (.prod t t)} {p : Expr O' Γ .bool}
    {ρ : Env Γ} (hm : srcFitsW w OpOK m ρ) (hp : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (pGet m p) ρ := by vfits

theorem srcFitsW_isSomeE {Γ} {a : Ty S'} {e : Expr O' Γ (.opt a)} {ρ : Env Γ}
    (he : srcFitsW w OpOK e ρ) : srcFitsW w OpOK (isSomeE e) ρ :=
  ⟨he, by cases e.eval ρ <;> exact trivial⟩

private theorem length_foldr_le {α β : Type} (f : α → List β → List β)
    (hf : ∀ y acc, (f y acc).length ≤ acc.length + 1) :
    ∀ (xs : List α) (z : List β), (xs.foldr f z).length ≤ z.length + xs.length
  | [], _ => by simp
  | y :: ys, z => by
      have ih := length_foldr_le f hf ys z; have := hf y (ys.foldr f z); simp; omega

private theorem fits_foldr_window {α β : Type} {w : ℕ} (f : α → List β → List β)
    (hf : ∀ y acc, (f y acc).length ≤ acc.length + 1) (l : List α) (z : List β) (j K : ℕ)
    (hb : Fits w (z.length + l.length + 1)) :
    Fits w ((((l.take K).drop (j + 1)).foldr f z).length + 1) := by
  refine fits_mono' ?_ hb
  have := length_foldr_le f hf ((l.take K).drop (j + 1)) z
  have : ((l.take K).drop (j + 1)).length ≤ l.length := by simp
  omega

private theorem length_ite_cons_le {α : Type} (c : Bool) (a : α) (l : List α) :
    (if c = true then a :: l else l).length ≤ l.length + 1 := by cases c <;> simp

end GenFits

section MirrorBookkeepingFits

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)} {w : ℕ}
  {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}

theorem fits_pGet_succ {Γ : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
    {m : Expr O' Γ (.prod .nat .nat)} {q : Expr O' Γ .bool} {ρ : Env Γ} {a b : ℕ}
    (h : m.eval ρ = (a, b)) (ha : Fits w (a + 1)) (hb : Fits w (b + 1)) :
    Fits w ((pGet m q).eval ρ + 1) := by
  simp only [pGet, Expr.eval, Expr.v0, h]; split <;> assumption

theorem srcFitsW_mSafeChE {Γ} {Δ : ℕ} {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool}
    {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mSafeChE Δ s p) ρ := by
  refine ⟨⟨hsF, hpF⟩, ⟨trivial, srcFitsW_pGet trivial trivial⟩, trivial, ?_⟩
  split
  · exact trivial
  · rename_i l h; simp only [mTL, Expr.eval, Expr.v0, hs] at h; have := hF.tL l h; vfits

private theorem srcFitsW_pSet {Γ} {t : Ty _} {m : Expr O' Γ (.prod t t)} {p : Expr O' Γ .bool}
    {v : Expr O' Γ t} {ρ : Env Γ} (hm : srcFitsW w OpOK m ρ) (hp : srcFitsW w OpOK p ρ)
    (hv : srcFitsW w OpOK v ρ) : srcFitsW w OpOK (pSet m p v) ρ := by vfits

private theorem srcFitsW_boolEq {Γ} {a b : Expr O' Γ .bool} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (boolEq a b) ρ := by vfits

private theorem srcFitsW_posEq {Γ} {a b : Expr O' Γ posTy} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (posEq a b) ρ := by vfits

private theorem srcFitsW_maxN {Γ} {a b : Expr O' Γ .nat} {ρ : Env Γ}
    (ha : srcFitsW w OpOK a ρ) (hb : srcFitsW w OpOK b ρ) :
    srcFitsW w OpOK (maxN a b) ρ := by vfits

private theorem srcFitsW_maxOptE {Γ} {o : Expr O' Γ (.opt .nat)} {x : Expr O' Γ .nat} {ρ : Env Γ}
    (ho : srcFitsW w OpOK o ρ) (hx : srcFitsW w OpOK x ρ) :
    srcFitsW w OpOK (maxOptE o x) ρ := by vfits

private theorem srcFitsW_maxAccSet {Γ} {m : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O' Γ .bool} {k v : Expr O' Γ .nat} {ρ : Env Γ}
    (hm : srcFitsW w OpOK m ρ) (hp : srcFitsW w OpOK p ρ)
    (hk : srcFitsW w OpOK k ρ) (hv : srcFitsW w OpOK v ρ) :
    srcFitsW w OpOK (maxAccSet m p k v) ρ := by vfits

private theorem srcFitsW_maxAccGet {Γ} {m : Expr O' Γ (.prod (.tbl .nat) (.tbl .nat))}
    {p : Expr O' Γ .bool} {k : Expr O' Γ .nat} {ρ : Env Γ}
    (hm : srcFitsW w OpOK m ρ) (hp : srcFitsW w OpOK p ρ) (hk : srcFitsW w OpOK k ρ) :
    srcFitsW w OpOK (maxAccGet m p k) ρ := by vfits

private theorem mLens {Γ} {s : Expr O' Γ mirrorTy} {ρ : Env Γ}
    {st : CryptoGames.SM.Thm1.Mirror Msg C} (hs : s.eval ρ = mirrorEnc st) :
    ((mTrans s).eval ρ).length = st.trans.length ∧ ((mChall s).eval ρ).length = st.chall.length ∧
      ((mComp s).eval ρ).length = st.comp.length ∧ ((mLeaks s).eval ρ).length = st.leaks.length ∧
      ((mCorrs s).eval ρ).length = st.corrs.length := by
  simp only [mTrans, mChall, mComp, mLeaks, mCorrs, Expr.eval, hs, mirrorEnc, gsEnc,
    List.length_map, and_self]

private theorem srcFitsW_mLeakE' {Γ} {s : Expr O' Γ mirrorTy} {l : Expr O' Γ .nat} {ρ : Env Γ}
    (hL : Fits w (((mLeaks s).eval ρ).length + 1))
    (hsF : srcFitsW w OpOK s ρ) (hlF : srcFitsW w OpOK l ρ) :
    srcFitsW w OpOK (mLeakE s l) ρ :=
  ⟨⟨hsF, hlF⟩, trivial, trivial, trivial, trivial, trivial, srcFitsW_maxOptE trivial trivial,
    trivial, trivial, trivial, trivial, ⟨srcFitsW_maxOptE trivial trivial, trivial, hL⟩, trivial⟩

theorem srcFitsW_mRecordE {Γ} {Δ : ℕ} {s : Expr O' Γ mirrorTy} {p isChall : Expr O' Γ .bool}
    {r : Expr O' Γ recTy} {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hrF : srcFitsW w OpOK r ρ)
    (hcF : srcFitsW w OpOK isChall ρ) :
    srcFitsW w OpOK (mRecordE Δ s p r isChall) ρ := by
  have hs0 : (Expr.fst (Expr.v0 (O := O') (Γ := Γ)
      (t := .prod mirrorTy (.prod .bool (.prod recTy .bool))))).eval
      (.cons ((Expr.pair s (.pair p (.pair r isChall))).eval ρ) ρ) = mirrorEnc st := hs
  have hL := mLens hs0
  refine ⟨⟨hsF, hpF, hrF, hcF⟩, srcFitsW_pSet trivial trivial trivial, trivial, trivial, trivial,
    srcFitsW_pSet trivial trivial trivial, trivial, ⟨trivial, trivial, ?_⟩,
    srcFitsW_ite_of trivial ⟨trivial, trivial, ?_⟩ trivial,
    srcFitsW_ite_of (srcFitsW_mSafeChE hs0 hF hΔ trivial trivial) trivial ⟨trivial, trivial, ?_⟩,
    trivial, trivial, trivial⟩
  · rw [hL.1]; exact hF.trans
  · rw [hL.2.1]; exact hF.chall
  · rw [hL.2.2.1]; exact fits_mono' (by omega) hF.comp

theorem srcFitsW_mChallContainsE {Γ} {K : ℕ} {s : Expr O' Γ mirrorTy} {pos : Expr O' Γ posTy}
    {ρ : Env Γ} (hK : Fits w K) (hsF : srcFitsW w OpOK s ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mChallContainsE K s pos) ρ :=
  ⟨⟨hsF, hposF⟩, hK, trivial, fun _ _ => srcFitsW_posEq trivial trivial⟩

theorem srcFitsW_mAcceptE {Γ} {K Δ : ℕ} {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool}
    {pos : Expr O' Γ posTy} {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hposF : srcFitsW w OpOK pos ρ) :
    srcFitsW w OpOK (mAcceptE K s p pos) ρ := by
  have hs0 : (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy posTy))).eval
      (.cons ((Expr.pair s pos).eval ρ) ρ) = mirrorEnc st := hs
  have hL := mLens hs0
  have hDel : srcFitsW w OpOK (mDeleteE K s pos) ρ := by
    refine ⟨⟨hsF, hposF⟩, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨hK, trivial, trivial, fun j _ _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial) ⟨trivial, trivial, ?_⟩ trivial⟩,
      ⟨hK, trivial, trivial, fun j _ _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial) ⟨trivial, trivial, ?_⟩ trivial⟩,
      ⟨hK, trivial, trivial, fun j _ _ => srcFitsW_ite_of (srcFitsW_posEq trivial trivial) ⟨trivial, trivial, ?_⟩ trivial⟩,
      trivial, trivial, trivial⟩
    · refine fits_foldr_window _ (fun _ _ => length_ite_cons_le _ _ _) _ _ j K ?_
      rw [hL.1]; simpa [Expr.eval] using hF.trans
    · refine fits_foldr_window _ (fun _ _ => length_ite_cons_le _ _ _) _ _ j K ?_
      rw [hL.2.1]; simpa [Expr.eval] using hF.chall
    · refine fits_foldr_window _ (fun _ _ => length_ite_cons_le _ _ _) _ _ j K ?_
      rw [hL.2.2.1]; exact fits_mono' (by simp only [Expr.eval, List.length_nil]; omega) hF.comp
  exact ⟨⟨hDel, hpF, hposF⟩, srcFitsW_pSet trivial trivial trivial, trivial, trivial,
    srcFitsW_pSet trivial trivial (srcFitsW_maxN (srcFitsW_pGet trivial trivial) trivial),
    trivial, trivial, trivial, trivial, trivial,
    srcFitsW_maxAccSet trivial trivial trivial
      (srcFitsW_maxN (srcFitsW_maxAccGet trivial trivial trivial) trivial),
    trivial, trivial⟩

theorem srcFitsW_mAfterCorrE {Γ} {K Δ : ℕ} {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool}
    {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mAfterCorrE K s p) ρ := by
  have hs0 : (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy .bool))).eval
      (.cons ((Expr.pair s p).eval ρ) ρ) = mirrorEnc st := hs
  have hL := mLens hs0
  let eMk : Expr O' (.prod mirrorTy .bool :: Γ) mirrorTy :=
    mMk (mSt (.fst .v0)) (mB (.fst .v0)) (mWin (.fst .v0)) (mEpoch (.fst .v0))
      (mIdx (.fst .v0)) (mTL (.fst .v0)) (mTrans (.fst .v0)) (mChall (.fst .v0))
      (.foldrB K (mTrans (.fst .v0)) (mComp (.fst .v0))
        (.ite (boolEq (posSender (recPos .v0)) (otherE (.snd (.var (.succ (.succ .zero))))))
          (.cons (recPos .v0) .v1) .v1))
      (mMaxAcc (.fst .v0)) (mLeaks (.fst .v0)) (mCorrs (.fst .v0))
  have hMk : srcFitsW w OpOK eMk (.cons ((Expr.pair s p).eval ρ) ρ) := by
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨hK, trivial, trivial, fun j _ _ => srcFitsW_ite_of (srcFitsW_boolEq trivial trivial) ⟨trivial, trivial, ?_⟩ trivial⟩,
      trivial, trivial, trivial⟩
    refine fits_foldr_window _ (fun _ _ => length_ite_cons_le _ _ _) _ _ j K ?_
    rw [hL.2.2.1, hL.1]; exact hF.comp
  have hLeak : srcFitsW w OpOK
      (mLeakE eMk (maxN (.fst (mEpoch (.fst .v0))) (.snd (mEpoch (.fst .v0)))))
      (.cons ((Expr.pair s p).eval ρ) ρ) :=
    srcFitsW_mLeakE' (by change Fits w (((mLeaks (.fst .v0)).eval _).length + 1); rw [hL.2.2.2.1]; exact hF.leaks)
      hMk (srcFitsW_maxN trivial trivial)
  refine ⟨⟨hsF, hpF⟩, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak, hLeak,
    ⟨⟨trivial, srcFitsW_pGet trivial trivial⟩, hLeak, ?_⟩⟩
  change Fits w (((mCorrs (Expr.fst (Expr.v0 (O := O') (Γ := Γ) (t := .prod mirrorTy .bool)))).eval
    (.cons ((Expr.pair s p).eval ρ) ρ)).length + 1)
  rw [hL.2.2.2.2]; exact hF.corrs

theorem srcFitsW_mEpMgmtE {Γ} {Δ qep : ℕ} {s : Expr O' Γ mirrorTy} {p bad : Expr O' Γ .bool}
    {ρ : Env Γ} {st : CryptoGames.SM.Thm1.Mirror Msg C}
    (hs : s.eval ρ = mirrorEnc st) (hF : MirrorFits w Δ st) (hΔ : Fits w Δ) (h2 : Fits w 2)
    (hqep : Fits w qep)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) (hbF : srcFitsW w OpOK bad ρ) :
    srcFitsW w OpOK (mEpMgmtE Δ qep s p bad) ρ := by
  have h0 : Fits w 0 := fits_mono' (by omega) h2
  have h1 : Fits w 1 := fits_mono' (by omega) h2
  have hs0 : (Expr.fst (Expr.v0 (O := O') (Γ := Γ)
      (t := .prod mirrorTy (.prod .bool .bool)))).eval
      (.cons ((Expr.pair s (.pair p bad)).eval ρ) ρ) = mirrorEnc st := hs
  have hE : (mEpoch (Expr.fst (Expr.v0 (O := O') (Γ := Γ)
      (t := .prod mirrorTy (.prod .bool .bool))))).eval
      (.cons ((Expr.pair s (.pair p bad)).eval ρ) ρ) = (st.epoch .A, st.epoch .B) := by
    simp only [mEpoch, Expr.eval, Expr.v0, Env.get_cons_zero, hs, mirrorEnc, gsEnc]
  have hEpSucc := fits_pGet_succ (q := .fst (.snd .v0)) hE (hF.epoch .A) (hF.epoch .B)
  have hAdd1 : srcFitsW w OpOK (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
      (.cons ((Expr.pair s (.pair p bad)).eval ρ) ρ) := ⟨srcFitsW_pGet trivial trivial, h1, hEpSucc⟩
  have hIteE : ∀ {Γ' : List (Ty (smSig Key St St₂ Msg Coins RCoins C))}
      {c : Expr O' Γ' .bool} {a b : Expr O' Γ' mirrorTy} {ρ' : Env Γ'},
      (mEpoch a).eval ρ' = (st.epoch .A, st.epoch .B) →
      (mEpoch b).eval ρ' = (st.epoch .A, st.epoch .B) →
      (mEpoch (Expr.v0 (O := O') (t := mirrorTy))).eval (.cons ((Expr.ite c a b).eval ρ') ρ') =
        (st.epoch .A, st.epoch .B) := by
    intro _ _ _ _ _ ha hb; simp only [Expr.eval]; split <;> assumption
  have hLk : srcFitsW w OpOK
      (mLeakE (.fst .v0) (.add (pGet (mEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
      (.cons ((Expr.pair s (.pair p bad)).eval ρ) ρ) :=
    srcFitsW_mLeakE' (by rw [(mLens hs0).2.2.2.1]; exact hF.leaks) trivial hAdd1
  refine ⟨⟨hsF, hpF, hbF⟩, srcFitsW_ite_of (by vfits)
    (srcFitsW_ite_of ⟨hqep, hAdd1⟩ trivial
      ⟨srcFitsW_ite_of ⟨trivial, srcFitsW_mSafeChE hs0 hF hΔ trivial trivial⟩ hLk trivial,
        trivial, trivial, trivial,
        by refine ⟨⟨trivial, trivial, srcFitsW_pGet trivial trivial, h1,
             fits_pGet_succ (hIteE hE hE) (hF.epoch .A) (hF.epoch .B)⟩, by vfits⟩,
        by vfits, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    (srcFitsW_ite_of ⟨hqep, srcFitsW_pGet trivial trivial⟩ trivial trivial)⟩

theorem srcFitsW_mCorrAllowedPaperE {Γ} {K : ℕ} {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool}
    {ρ : Env Γ} (hK : Fits w K) (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mCorrAllowedPaperE K s p) ρ :=
  ⟨⟨hsF, hpF⟩, hK, trivial, fun _ _ => ⟨trivial, by split <;> trivial⟩⟩

end MirrorBookkeepingFits
end MirrorExprFits

theorem smBlankExpr_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (x : (fig8MsgT ℓ Pt).denote) (aux : IdentityKey × IdentityKey) :
    exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam .blank)
      (.cons x (.cons aux .nil)) := by
  refine ⟨trivial, trivial, ?_, ?_⟩
  · show (BitCodec.encode (List.Vector.replicate ℓ (0 : BitVec 8))).length < 2 ^ w
    rw [encode_plain_len]
    exact lt_of_lt_of_le (by omega) (by bound_solve : 2 ^ 64 ≤ 2 ^ w)
  · unfold Fits opFitsK
    have hio : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (.inl (.inl .plainDefault)) () ≤ ℓ / 32 + 4 := by
      change ReductionDsl.Ty.io .unit () +
          ReductionDsl.Ty.io ReductionDsl.PlainT (List.Vector.replicate ℓ 0#8) ≤ ℓ / 32 + 4
      dsimp only [ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
        ReductionDsl.AtomicSort.blocks]; omega
    have hm : 16 * w * ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).ioW
        (.inl (.inl .plainDefault)) () + 1) ≤ 16 * 192 * (10 ^ 6 / 32 + 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    exact lt_of_le_of_lt hm (lt_of_lt_of_le (by decide) (by bound_solve : 2 ^ 64 ≤ 2 ^ w))

theorem smBlankExpr_work {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (wf : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ)
    (x : (fig8MsgT ℓ Pt).denote) (aux : IdentityKey × IdentityKey) :
    exprWork wf (smOpMacro ℓ Pt C Dh encPt encT lam .blank) (.cons x (.cons aux .nil)) =
      wf (.inl (.inl AtomicPureOp.plainDefault)) () := by
  simp [smOpMacro, smBlankExpr, opPure, exprWork, Expr.eval]

end MirrorModel

/-! ## §4. Shared Wire-Expression, `idKeyLit`, & Mirror-Eval Helpers -/

section WireAndEval

/-- Fast Boolean check that an `Expr` uses pure structural wiring only (zero ops/nats/lists). -/
@[expose] def isWireExpr {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a => isWireExpr a
  | _, _, .pair a b | _, _, .letE a b => isWireExpr a && isWireExpr b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isWireExpr a && isWireExpr b && isWireExpr c
  | _, _, _ => false

theorem isWireExpr_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      isWireExpr (e.renameM ξ) = isWireExpr e := by
  intro Γ Δ ξ t e; induction e generalizing Δ <;> simp_all [Expr.renameM, isWireExpr]

theorem exprFitsW_of_isWire {S : Sig} {O : Ops S} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      isWireExpr e = true → exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _; trivial
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => intro ρ h; exact ih ρ h
  | pair _ _ iha ihb => intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb ρ h.2⟩
  | letE a _ iha ihb => intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb (.cons (a.eval ρ) ρ) h.2⟩
  | ite a _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      exact ⟨iha ρ h.1.1, by cases a.eval ρ; exact ihc ρ h.2; exact ihb ρ h.1.2⟩
  | caseOpt a _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      exact ⟨iha ρ h.1.1, by cases a.eval ρ; exact ihb ρ h.1.2; exact ihc (.cons _ ρ) h.2⟩
  | caseSum a _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      exact ⟨iha ρ h.1.1, by cases a.eval ρ; exact ihb (.cons _ ρ) h.1.2; exact ihc (.cons _ ρ) h.2⟩
  | _ => intro _ h; cases h

theorem exprWork_of_isWire {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      isWireExpr e = true → exprWork opX e ρ = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _; rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => intro ρ h; exact ih ρ h
  | pair _ _ iha ihb | letE _ _ iha ihb =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, iha ρ h.1, ihb _ h.2, Nat.add_zero]
  | ite _ _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, iha ρ h.1.1, ihb ρ h.1.2, ihc ρ h.2]; rfl
  | caseOpt a _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, iha ρ h.1.1, Nat.zero_add]
      cases a.eval ρ; exact ihb ρ h.1.2; exact ihc (.cons _ ρ) h.2
  | caseSum a _ _ iha ihb ihc =>
      intro ρ h; simp only [isWireExpr, Bool.and_eq_true] at h
      simp only [exprWork, iha ρ h.1.1, Nat.zero_add]
      cases a.eval ρ; exact ihb (.cons _ ρ) h.1.2; exact ihc (.cons _ ρ) h.2
  | _ => intro _ h; cases h

section AtomicWire

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem liftQFree_of_isWire {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      isWireExpr e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  intro Γ t e; induction e <;> simp_all [isWireExpr, LiftQFree, liftReX, inlOpsE, qFree]

theorem isWireExpr_liftReX :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      isWireExpr e = true → isWireExpr (liftReX C K Dh encPt encT decT lam e) = true := by
  intro Γ t e; induction e <;> simp_all [isWireExpr, liftReX, inlOpsE]

private theorem vecU8_idKey_len32 (ik : IdentityKey) : (vecU8 ik.publicKey.bytes).length = 32 := by
  simp [vecU8, toU8, ik.publicKey.bytes.toList_length]

omit [DecidableEq Pt] [Zero Pt] C K Dh encPt encT decT lam in
private theorem enc_idKey_len [BitCodec Pt] (ik : IdentityKey) :
    (aEnc ℓ Pt ReductionDsl.AtomicSort.idKey ik).length = 256 := by
  rcases ik with ⟨pk⟩; simp [aEnc, BitCodec.encode]

omit [DecidableEq Pt] [Zero Pt] C K Dh encPt encT decT lam in
theorem valFitsW_smAux {w : ℕ} [BitCodec Pt] (hw64 : 64 ≤ w) (ikA ikB : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) (SmAuxT ℓ Pt) (ikA, ikB) := by
  have h256 : Fits w 256 := by unfold Fits; bound_solve
  exact ⟨by show Fits w (aEnc ℓ Pt .idKey ikA).length; rw [enc_idKey_len]; exact h256,
    by show Fits w (aEnc ℓ Pt .idKey ikB).length; rw [enc_idKey_len]; exact h256⟩

omit K decT in
theorem idKeyLit_exprFitsW {w : ℕ} [BitCodec Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (ik : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik) ρ := by
  have hl := vecU8_idKey_len32 ik
  have hp : (aEnc ℓ Pt (.pbytes 32) (vecU8 ik.publicKey.bytes)).length = 289 := by
    change (BitCodec.encode (vecU8 ik.publicKey.bytes)).length = 289
    rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_pbytes_length, hl]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
  · show Fits w (aEnc ℓ Pt (.pbytes 32) (vecU8 ik.publicKey.bytes)).length
    rw [hp]; unfold Fits; bound_solve
  · change 16 * w * ((1 + ((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1) + 1) < 2 ^ w
    rw [hl]; exact lt_of_lt_of_le (by omega) (by bound_solve : 2 ^ 64 ≤ 2 ^ w)
  · have hlenIk : (aEnc ℓ Pt .idKey ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).eval
        (.inl (.inl .idKeyOfPbytes)) ((opPure ℓ Pt C Dh encPt encT lam
        (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) .unit).eval ρ))).length = 256 := enc_idKey_len _
    exact lt_of_lt_of_le (hlenIk.symm ▸ (by decide : 256 < 2 ^ 64)) (by bound_solve : 2 ^ 64 ≤ 2 ^ w)
  · change 16 * w * ((((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 + 2) + 1) < 2 ^ w
    rw [hl]; exact lt_of_lt_of_le (by omega) (by bound_solve : 2 ^ 64 ≤ 2 ^ w)

theorem idKeyLit_exprWork_le {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (ik : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ) :
    exprWork (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.f
      (liftReX C K Dh encPt encT decT lam (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik)) ρ ≤ 150000 := by
  have hl := vecU8_idKey_len32 ik
  simp only [idKeyLitExpr, liftReX, inlOpsE, opPure, exprWork, Expr.eval, Nat.zero_add]
  change (1377 * (32 + (vecU8 ik.publicKey.bytes).length) +
    1377 * (1 + ((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1)) +
    (1377 * 33 + 1377 * (((vecU8 ik.publicKey.bytes).length + 31) / 32 + 1 + 2)) ≤ 150000
  rw [hl]; norm_num

theorem sessOK_kitLiftE_qFree {w : ℕ} [BitCodec Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq' : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q B := by
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  exact SessOK.ret A Wd
    (fun ρ hp hρ => (exprFitsW_liftReX C K Dh encPt encT decT lam (aEnc ℓ Pt) e ρ).mpr (hfits ρ hp hρ))
    (fun ρ hp hρ => by rw [liftReX_eval]; exact hq' ρ hp hρ) hdyn

end AtomicWire

theorem sessOK_exists {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {α : Sort*} {P : α → Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O I Γ t} {B : ℕ}
    (h : ∀ x : α, SessOK w enc A Wd (P x) c Q B) :
    SessOK w enc A Wd (fun ρ => ∃ x, P x ρ) c Q B :=
  ⟨fun ρ ⟨x, hx⟩ hρ => (h x).fits ρ hx hρ, fun ρ ⟨x, hx⟩ hρ y hy => (h x).post ρ hx hρ y hy,
    fun ρ ⟨x, hx⟩ hρ => (h x).dyn ρ hx hρ⟩

theorem epMgmt_some_of_eval {ℓ qep : ℕ} {Pt : Type} [DecidableEq Pt]
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {eS : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy} {eP eBad : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {ρs : Env Γ} {v : (mirrorTy : Ty (SmSrcSig ℓ Pt)).denote}
    (hs : eS.eval ρs = mirrorEnc st) (hep : (mEpMgmtE 3 qep eS eP eBad).eval ρs = some v) :
    ∃ s₁, st.epMgmt 3 qep (partyDec (eP.eval ρs)) (eBad.eval ρs) = some s₁ ∧ v = mirrorEnc s₁ := by
  have hev := mEpMgmtE_eval 3 qep eS eP eBad ρs st (partyDec (eP.eval ρs)) hs (partyEnc_partyDec _).symm
  obtain ⟨s₁, h1, h2⟩ := Option.map_eq_some_iff.mp (hev.symm.trans hep); exact ⟨s₁, h1, h2.symm⟩

theorem mIdx_pGet_eval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {s₁ : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {eS : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy} {eP : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {ρs : Env Γ} (hs : eS.eval ρs = mirrorEnc s₁) :
    (pGet (mIdx eS) eP).eval ρs = s₁.idx (partyDec (eP.eval ρs)) := by
  simp only [pGet, mIdx, Expr.eval, Expr.v0, Env.get_cons_zero, hs, mirrorEnc, gsEnc]
  cases eP.eval ρs <;> rfl

end WireAndEval

end Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim
