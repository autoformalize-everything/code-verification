/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimHandlers  -- proof-setup: allow-public-import SmHandlerCerts, SmQOk, smHandleBudget appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8SimPkg appears in exported types
import Computational.Proofs.WordRAM.Session.SessKitSOK
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.LibsignalCli.HeadlineSession
import ProofLib.Solvers

/-!
# Adapter wrapper & `Fig8SimPkg` constructors for `challSim` (#40) & `privRedB` (#41) (`ChallSimAdapters`)

**Not trusted.** Lifts `ChallSimHandlers` through `compilePureAuxRed`, `compileSmAtomic`, and
`v1SessionRedsHaltedClamped.fig8.{challSim,privRedB i}`, reusing shared adapter/wire lemmas from
`SessRestRegimeChallSim`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (challSimProg mirrorEnc mirrorTy privRedBProg smCodec)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr Sig Ty Var atomicFig8Ops atomicSig fig8SmCodec
  fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimAdapters

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callAdaptR callAdaptR_eval
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM fig8AdaptQ
  fig8AdaptQ_eval_sm fig8AdaptR fig8SplitIn fig8SplitIn_eval smToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmHandlerCerts SmQOk SmSQ SmSR
  SmSrcIface SmSrcOutOk challSim_finish_srcOK privRedB_finish_srcOK simHandleC_srcOK simInitC_srcOK
  smHandleBudget)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_fig8AdaptQ exprOps_fig8AdaptR
  exprOps_fig8SplitIn exprOps_smOpMacro redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK
  dummyFig8SmRed_fig8SimPkg dummyRed_inlNone_fig8SimPkg liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.SessKitSOK (kitSOK_compilePureAuxRed_finish
  kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim (MirrorReach SmAuxT SmSrcSig
  SrcInv SrcPost exprFitsW_of_isWire exprWork_of_isWire idKeyLit_exprFitsW idKeyLit_exprWork_le
  isWireExpr isWireExpr_liftReX isWireExpr_renameM liftQFree_of_isWire sessOK_exists
  sessOK_kitLiftE_qFree toVal_surj_sm valFitsW_smAux valFitsW_toVal_mirrorEnc)

/-- Unbundled source reduction (`challSimProg` for `none`, `privRedBProg i` for `some i`). -/
@[expose] noncomputable def smSrcRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (q qep : ℕ) : Option ℕ →
    CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool
  | none =>
      challSimProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q (2 + 1) qep
  | some i =>
      privRedBProg (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q (2 + 1) qep i

section Adapters

variable {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
  {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
  {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
    Option (BitVec 256) → Prop}
  {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
  {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp xI xS xF : ℕ}
  {Q_in : (Fig8G Pt ℓ).Domain → Prop}

local notation "TOVAL" =>
  toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SMCODEC" =>
  smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)
local notation "Mty" => mirrorTy (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
  (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
local notation "F8BASE" =>
  sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "F8RS" hw0 =>
  reSampI F8BASE (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)

omit [SampleableType Pt] in
private theorem smSrcOutOk_adaptR (t : (Fig8G Pt ℓ).Domain) (r₁ : (SmSR ℓ Pt).denote)
    (h : SmSrcOutOk (ℓ := ℓ) (Pt := Pt) w n q ((SMCODEC).qenc t) r₁) :
    let r₂ := (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
      (.cons (TOVAL (SmSR ℓ Pt) r₁) (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
    Fig8RMatch t r₂ ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r₂ := by
  rcases t with (((⟨p, m, r⟩ | ⟨p, m₀, m₁, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · rcases r₁ with (((ct? | _) | _) | _) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), by cases ct? <;> exact h⟩
  · rcases r₁ with (((_ | ct?) | _) | _) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), by cases ct? <;> exact h⟩
  · rcases r₁ with ((_ | rr?) | _) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), h⟩
  · rcases r₁ with (_ | rr?) | _ <;> try exact False.elim h
    exact ⟨Or.inr (Or.inr (Or.inr trivial)), h⟩
  · rcases r₁ with _ | st? <;> try exact False.elim h
    rcases h with ⟨hbd, htail⟩
    cases st? with
    | none => exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbd⟩
    | some _ => exact ⟨Or.inr (Or.inr (Or.inr (htail _ _ _ _ _ _ _ rfl))), hbd⟩

private def SmReach (idOf : Party → IdentityKey)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (B₀ qep q k : ℕ) (s : (Ty.prod (mapTy (fSortSM ℓ Pt) Mty) (SmAuxT ℓ Pt)).denote) : Prop :=
  s.2 = (idOf .A, idOf .B) ∧
    ∃ st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
      s.1 = TOVAL mirrorTy (mirrorEnc st) ∧ MirrorReach MsgOK CtOK B₀ qep q k st

private noncomputable def smGen_fig8SimPkg (idOf : Party → IdentityKey)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {Ans : AnsPred (F8RS (by omega))}
    (hfin : GsuppFiniteAll (F8RS (by omega)) Ans) (qc : QueryCode F8BASE)
    (hc : SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W idOf MsgOK CtOK QTrOk QChOk QDlOk QIjOk
      QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk ((SMCODEC).qenc t))
    (initC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) [.unit] (.prod .unit mirrorTy))
    (handleC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      [mirrorTy, SmSQ ℓ Pt] (.prod (SmSR ℓ Pt) mirrorTy))
    (finishC : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) [mirrorTy, .bool] .bool)
    (hInitS : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
      (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) initC))
      (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
        (fun _ _ v => ∃ st, v.2 = mirrorEnc st ∧ MirrorReach MsgOK CtOK B₀ qep q q st)) Bsmp)
    (hHandleS : ∀ (k : ℕ)
      (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)),
      MirrorReach MsgOK CtOK B₀ qep q (k + 1) st → ∀ (sq : (SmSQ ℓ Pt).denote),
      SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
            aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq))
        (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) handleC))
        (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
          (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
            aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq)
          (fun _ _ v => SmSrcOutOk (ℓ := ℓ) (Pt := Pt) w n q sq v.1 ∧
            ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) xS)
    (hFinishS : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (kitLiftC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) finishC))
      (SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B))
        (fun _ _ _ => True)) 0)
    (hxI : 300000 + Bsmp ≤ xI) :
    let Rsrc : CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
        (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
        (SMCODEC) .unit .unit .bool .bool :=
      { σ := mirrorTy, init := initC, handle := handleC, finish := finishC }
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
        (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc) := by
  intro Rsrc; let M := smPureAuxBundle ℓ Pt C Dh encPt encT lam
  let Ad := smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
  have hOps₀ : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true)
      (compilePureAuxRed M Ad Rsrc) :=
    redOps_compilePureAuxRed M Ad Rsrc exprOps_smOpMacro (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) (by trivial)
      exprOps_fig8AdaptQ exprOps_fig8AdaptR (by trivial) (by trivial)
  refine Fig8SimPkg.of_sessOK hw64 hw192 hfin qc (compilePureAuxRed M Ad Rsrc) hOps₀
    (SmReach idOf MsgOK CtOK B₀ qep q) hQinVal
    (fun _ s _ ⟨haux, st, hst, hmr⟩ =>
      ⟨by rw [hst]; exact valFitsW_toVal_mirrorEnc hc.reg le_rfl hMsgFit hCtFit hmr,
       by rw [haux]; exact valFitsW_smAux hw64 _ _⟩) ?_ ?_ ?_
  · exact (kitSOK_compilePureAuxRed_init (I := fig8SmIface ℓ Pt) M Ad Rsrc
      (Pin := fun _ => True) (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
      (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B))
      (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (B₁ := 300000) (B₂ := 0) (B₃ := 0) (Bc := Bsmp) (B₄ := 0)
      (sessOK_kitLiftE_qFree (e := fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) rfl
        (fun ρ _ _ => ⟨trivial, idKeyLit_exprFitsW hw64 hw192 (idOf .A) ρ,
          idKeyLit_exprFitsW hw64 hw192 (idOf .B) ρ⟩)
        (fun ρ _ _ => by cases ρ; exact fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
        (fun ρ _ _ => by
          have hA := idKeyLit_exprWork_le hw64 hw192 hfin qc (idOf .A) ρ
          have hB := idKeyLit_exprWork_le hw64 hw192 hfin qc (idOf .B) ρ
          change 0 + (exprWork _ (liftReX _ _ _ _ _ _ _
              (ReductionDsl.Fig8Atomic.idKeyLitExpr _ _ _ _ _ _ _ (idOf .A))) ρ +
            exprWork _ (liftReX _ _ _ _ _ _ _
              (ReductionDsl.Fig8Atomic.idKeyLitExpr _ _ _ _ _ _ _ (idOf .B))) ρ) ≤ 300000
          bound_solve))
      (sessOK_kitLiftE_qFree (e := .snd (.var .zero)) rfl (fun _ _ _ => trivial)
        (fun ρ h _ => by cases ρ; simpa [Expr.eval, envHd] using congrArg Prod.snd h)
        (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree (e := .fst (.var (.succ .zero))) rfl (fun _ _ _ => trivial)
        (fun _ h _ => h) (fun _ _ _ => le_rfl))
      hInitS
      (fun ρ h => by rcases ρ with _ | ⟨x, _ | ⟨aux, _⟩⟩; exact ⟨aux, .cons () .nil, by rcases x; rfl, h⟩)
      (sessOK_kitLiftE_qFree rfl
        (fun _ _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun ρ ⟨hP₃, aux, ρs, v, _, _, hv, st, hst, hmr⟩ _ => by
          rcases ρ with _ | ⟨r0, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨hP₃, st, (congrArg Prod.snd hv).trans (congrArg (TOVAL mirrorTy) hst), hmr⟩)
        (fun _ _ _ => le_rfl))).conseq (fun _ _ => trivial) (fun _ _ _ h => h) (by bound_solve)
  · intro k hk t ht
    let sq := (SMCODEC).qenc t; have hsq : SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq := hQinOk t ht
    let σ₀ : Ty (atomicSig ℓ Pt) := Ty.prod (mapTy (fSortSM ℓ Pt) (mirrorTy : Ty (SmSrcSig ℓ Pt))) (SmAuxT ℓ Pt)
    have hWireQ : isWireExpr (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = true := rfl
    have hWireR : isWireExpr (fig8AdaptR ℓ Pt C Dh encPt encT lam) = true := rfl
    have hQw : isWireExpr (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 Ad.adaptQ) :
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            [SmAuxT ℓ Pt, σ₀, (fig8SmCodec ℓ Pt).Q] (mapTy (fSortSM ℓ Pt) (SmSQ ℓ Pt))) = true := by
      dsimp only [Ad, smToFig8Adapters]
      simp only [isWireExpr, Expr.wkTop1, isWireExpr_renameM, hWireQ]; rfl
    have hRw : isWireExpr (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.pair (.letE (.fst (.var .zero)) (callAdaptR Ad.adaptR))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            [mapTy (fSortSM ℓ Pt) (Ty.prod (SmSR ℓ Pt) (mirrorTy : Ty (SmSrcSig ℓ Pt))),
              mapTy (fSortSM ℓ Pt) (mirrorTy : Ty (SmSrcSig ℓ Pt)),
              mapTy (fSortSM ℓ Pt) (SmSQ ℓ Pt), SmAuxT ℓ Pt, σ₀, (fig8SmCodec ℓ Pt).Q]
            (Ty.prod (fig8SmCodec ℓ Pt).R σ₀)) = true := by
      dsimp only [Ad, smToFig8Adapters]
      simp only [isWireExpr, callAdaptR, isWireExpr_renameM, hWireR]; rfl
    exact (sessOK_exists fun st => sessOK_exists fun (hmr : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st) =>
      kitSOK_compilePureAuxRed_handle (I := fig8SmIface ℓ Pt) M Ad Rsrc
        (Pin := fun ρ => (envHd ρ).2 = (idOf .A, idOf .B) ∧
          (envHd ρ).1 = TOVAL mirrorTy (mirrorEnc st) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t)
        (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧
          (envHd (envTl ρ)).1 = TOVAL mirrorTy (mirrorEnc st) ∧
          envHd (envTl (envTl ρ)) = (fig8SmCodec ℓ Pt).qenc t)
        (P₂ := fun ρ => envHd ρ = TOVAL (SmSQ ℓ Pt) sq ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
          (envHd (envTl (envTl ρ))).1 = TOVAL mirrorTy (mirrorEnc st) ∧
          envHd (envTl (envTl (envTl ρ))) = (fig8SmCodec ℓ Pt).qenc t)
        (P₃ := fun ρ => envHd ρ = TOVAL mirrorTy (mirrorEnc st) ∧
          envHd (envTl ρ) = TOVAL (SmSQ ℓ Pt) sq ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
          envHd (envTl (envTl (envTl (envTl ρ)))) = (fig8SmCodec ℓ Pt).qenc t)
        (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := xS) (B₄ := 0)
        (sessOK_kitLiftE_qFree (e := .snd (.var .zero)) rfl (fun _ _ _ => trivial)
          (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) (fun _ _ _ => le_rfl))
        (sessOK_kitLiftE_qFree (liftQFree_of_isWire _ hQw)
          (fun ρ _ _ => exprFitsW_of_isWire _ ρ hQw)
          (fun ρ ⟨ha, hs, hq⟩ _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨q', _⟩⟩⟩
            have hq' : q' = (fig8SmCodec ℓ Pt).qenc t := hq; refine ⟨?_, ha, hs, hq⟩
            change (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)).eval (.cons q' _) = _
            rw [Expr.wkTop1_eval, hq']; exact fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam t)
          (fun ρ _ _ => Nat.le_of_eq (exprWork_of_isWire _ _ ρ (isWireExpr_liftReX _ hQw))))
        (sessOK_kitLiftE_qFree (e := .fst (.var (.succ (.succ .zero)))) rfl
          (fun _ _ _ => trivial)
          (fun ρ ⟨hq', ha, hs, hq⟩ _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hs, hq', ha, hq⟩)
          (fun _ _ _ => le_rfl))
        (hHandleS k st hmr sq hsq)
        (fun ρ ⟨hs, hq', ha, _⟩ => by
          rcases ρ with _ | ⟨s, _ | ⟨q', _ | ⟨a, _⟩⟩⟩
          refine ⟨(idOf .A, idOf .B), .cons (mirrorEnc st) (.cons sq .nil), ?_, rfl, rfl, rfl⟩
          change Env.cons s (Env.cons q' (Env.cons a Env.nil)) =
            Env.cons (TOVAL mirrorTy (mirrorEnc st))
              (Env.cons (TOVAL (SmSQ ℓ Pt) sq) (Env.cons (idOf .A, idOf .B) Env.nil))
          change s = _ at hs; change q' = _ at hq'; change a = _ at ha; rw [hs, hq', ha])
        (sessOK_kitLiftE_qFree (liftQFree_of_isWire _ hRw)
          (fun ρ _ _ => exprFitsW_of_isWire _ ρ hRw)
          (fun ρ ⟨⟨_, _, ha, hq⟩, aux, ρs, v, _, _, hv, hout, st', hst', hmr'⟩ _ => by
            rcases ρ with _ | ⟨r, _ | ⟨u1, _ | ⟨u2, _ | ⟨a', _ | ⟨u3, _ | ⟨q', rest⟩⟩⟩⟩⟩⟩
            cases rest
            have ha' : a' = (idOf .A, idOf .B) := ha
            have hq' : q' = (fig8SmCodec ℓ Pt).qenc t := hq
            have hv1 : r.1 = TOVAL (SmSR ℓ Pt) v.1 := congrArg Prod.fst hv
            have hv2 : r.2 = TOVAL mirrorTy (mirrorEnc st') :=
              (congrArg Prod.snd hv).trans (congrArg (TOVAL mirrorTy) hst')
            have hAdapt := smSrcOutOk_adaptR (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
              (lam := lam) t v.1 hout
            have hEval : (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
                (.cons r.1 (.cons r (.cons u1 (.cons u2 (.cons a' (.cons u3 (.cons q' .nil))))))) =
                (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval
                  (.cons (TOVAL (SmSR ℓ Pt) v.1) (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) := by
              rw [callAdaptR_eval, hv1, hq']
            refine ⟨⟨ha', st', hv2, hmr'⟩, ?_, ?_⟩
            · change Fig8RMatch t ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval _)
              simp only [Expr.eval, Env.get]; rw [hEval]; exact hAdapt.1
            · change Fig8ROutBound w n q ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval _)
              simp only [Expr.eval, Env.get]; rw [hEval]; exact hAdapt.2)
          (fun ρ _ _ => Nat.le_of_eq (exprWork_of_isWire _ _ ρ (isWireExpr_liftReX _ hRw))))).conseq
      (fun ρ ⟨⟨haux, st, hst, hmr⟩, hqeq⟩ => ⟨st, hmr, haux, hst, hqeq⟩)
      (fun _ _ _ h => h) (by bound_solve)
  · intro k _
    exact (kitSOK_compilePureAuxRed_finish (I := fig8SmIface ℓ Pt) M Ad Rsrc
      (Qout := fun _ _ => True) (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := 0) (B₄ := 0)
      (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B))
      (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (P₃ := fun ρ => envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (sessOK_kitLiftE_qFree (e := .snd (.var .zero)) rfl (fun _ _ _ => trivial)
        (fun ρ h _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree rfl
        (fun _ _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun _ h _ => h) (fun _ _ _ => le_rfl))
      (sessOK_kitLiftE_qFree (e := .fst (.var (.succ (.succ .zero)))) rfl (fun _ _ _ => trivial)
        (fun _ h _ => h) (fun _ _ _ => le_rfl))
      hFinishS
      (fun ρ h => by
        rcases ρ with _ | ⟨s, _ | ⟨b, _ | ⟨aux, _⟩⟩⟩
        obtain ⟨s₁, rfl⟩ := toVal_surj_sm mirrorTy s; exact ⟨aux, .cons s₁ (.cons b .nil), rfl, h⟩)
      (sessOK_kitLiftE_qFree rfl
        (fun _ _ _ => by dsimp [exprFitsW, Ad, smToFig8Adapters, Expr.wkTop1, Expr.renameM]; trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)

private noncomputable def smCoreGuardPkg (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (idA idB : IdentityKey) {Ans : AnsPred (F8RS (by omega))}
    (hfin : GsuppFiniteAll (F8RS (by omega)) Ans) (qc : QueryCode F8BASE)
    (hc : SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (CryptoVerification.E2E.idsOf idA idB)
      MsgOK CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk ((SMCODEC).qenc t))
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    (hxI : 300000 + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch ≤ xS) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
          (smToFig8Adapters ℓ Pt C Dh encPt encT (CryptoVerification.E2E.idsOf idA idB) lam)
          (smSrcRed ℓ Pt q qep realEpoch))
        .unit (.inl .none) (.bool false)) :=
  Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _
    (fun _ => by
      cases realEpoch with
      | none =>
          exact smGen_fig8SimPkg _ hw64 hw192 hfin qc hc hMsgFit hCtFit hQinVal hQinOk
            _ _ _ (simInitC_srcOK hc).sessOK
            (fun k st hmr sq hsq => ((simHandleC_srcOK hc none hEp k st hmr sq hsq).conseq
              (fun _ h => h) (fun _ _ _ h => h) hxS).sessOK)
            (challSim_finish_srcOK hc).sessOK hxI
      | some i =>
          exact smGen_fig8SimPkg _ hw64 hw192 hfin qc hc hMsgFit hCtFit hQinVal hQinOk
            _ _ _ (simInitC_srcOK hc).sessOK
            (fun k st hmr sq hsq => ((simHandleC_srcOK hc (some i) hEp k st hmr sq hsq).conseq
              (fun _ h => h) (fun _ _ _ h => h) hxS).sessOK)
            (privRedB_finish_srcOK hc).sessOK hxI)
    (fun _ => (dummyRed_inlNone_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
      Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

/-- Full `Fig8SimPkg` for `v1SessionRedsHaltedClamped.fig8.challSim` (#40). -/
noncomputable def clamped_challSim_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (idA idB : IdentityKey) {Ans : AnsPred (F8RS (by omega))}
    (hfin : GsuppFiniteAll (F8RS (by omega)) Ans) (qc : QueryCode F8BASE)
    (hc : SmHandlerCerts (n := n) (q := q) (qep := min qep (q + 4) + 1) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (CryptoVerification.E2E.idsOf idA idB)
      MsgOK CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk ((SMCODEC).qenc t))
    (hxI : 300000 + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank none ≤ xS) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs with hqep <;>
  · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact smCoreGuardPkg hw64 hw192 idA idB hfin qc
      (by first | (rw [min_eq_left hqep] at hc; exact hc) | (rw [min_eq_right (by omega)] at hc; exact hc))
      hMsgFit hCtFit hQinVal hQinOk none (fun _ h => by cases h) hxI hxS

/-- Full `Fig8SimPkg` for `v1SessionRedsHaltedClamped.fig8.privRedB i` (#41). -/
noncomputable def clamped_privRedB_fig8SimPkg
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (idA idB : IdentityKey) (i : ℕ)
    {Ans : AnsPred (F8RS (by omega))} (hfin : GsuppFiniteAll (F8RS (by omega)) Ans)
    (qc : QueryCode F8BASE)
    (hc : SmHandlerCerts (n := n) (q := q) (qep := min qep (q + 4) + 1) (B₀ := B₀) (by omega) Ans
      (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W (CryptoVerification.E2E.idsOf idA idB)
      MsgOK CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp)
    (hMsgFit : ∀ m, MsgOK m → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m))
    (hCtFit : ∀ c, CtOK c → ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c))
    (hQinVal : ∀ t, Q_in t → ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t))
    (hQinOk : ∀ t, Q_in t → SmQOk QTrOk QChOk QDlOk QIjOk QCrOk ((SMCODEC).qenc t))
    (hiFit : i < min qep (q + 4) + 2 → Fits w i)
    (hxI : 300000 + Bsmp ≤ xI)
    (hxS : smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank (some i) ≤ xS)
    (hi : qep ≤ q + 4 → i < qep + 2) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) n q Ans qc Q_in q
      xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs with hqep
  · rw [v1SessionRedsHaltedRaw_eq]
    have hqeq : min qep (q + 4) = qep := min_eq_left hqep
    exact smCoreGuardPkg hw64 hw192 idA idB hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit hCtFit
      hQinVal hQinOk (some i) (fun _ h => by cases h; exact hiFit (by rw [hqeq]; exact hi hqep))
      hxI hxS
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    have hqeq : min qep (q + 4) = q + 4 := min_eq_right (by omega)
    exact Fig8SimPkg.ite _
      (fun hlt => smCoreGuardPkg hw64 hw192 idA idB hfin qc (by rw [hqeq] at hc; exact hc) hMsgFit
        hCtFit hQinVal hQinOk (some i) (fun _ h => by cases h; exact hiFit (by rw [hqeq]; omega))
        hxI hxS)
      (fun _ => (dummyFig8SmRed_fig8SimPkg hw64 hw192 C K Dh encPt encT decT lam _ n q hfin qc
        Q_in hQinVal q).mono_bounds (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

end Adapters

end Computational.Proofs.WordRAM.Session.ChallSimAdapters
