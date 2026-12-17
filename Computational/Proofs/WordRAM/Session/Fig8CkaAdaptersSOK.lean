/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaToFig8Adapters, fig8SplitIn, fig8AdaptQ, fig8AdaptR, and fSortCKA appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC/kitLiftE, SessOK, and PureAuxBundle wrappers appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound and Fig8RMatch appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import re-exports shared adapter SessOK and BitCodec length bounds
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs

/-!
# `ckaToFig8Adapters` `SessOK` & `Fig8RMatch` / `Fig8ROutBound` Bridges (`Fig8CkaAdaptersSOK`)

**Not trusted.** Parametric `SessOK` adapter layer for `Bundles.ckaToFig8Adapters` and output
length/match bridges (`Fig8RMatch`, `Fig8ROutBound`) shared across all seven Figure 8 reductions.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ops Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8CtT fig8SmCodec lctOfV)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK

open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (
  sessReI fig8AdaptAIn_pair_sessOK encode_nat_len_le_124 encode_lctOfV_len_eq
  fig8SmRTSer_bits_arm0_some_le_of_lct
)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaToFig8Adapters fSortCKA fig8AdaptQ
  fig8AdaptR fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE
  isSamplePt noSamp ptStbl sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none
  fig8SmRTSer fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8RMatch_inr_inl_none
  fig8RMatch_inr_inr_none fig8ROutBound_inl_none fig8ROutBound_inr_inl_none
  fig8ROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.SessKitSOK (kitSOK_compilePureAuxRed_finish
  kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)

/-! ## §1. Parametric `SessOK` certificates for `Bundles.ckaToFig8Adapters` -/

section AdapterSessOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {hw0 : 0 < w}

local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "aSess" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sReI" => sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0
local notation "kLiftE" => kitLiftE C K Dh encPt encT decT lam I hw0
local notation "kLiftC" => kitLiftC C K Dh encPt encT decT lam I hw0

/-- Pure mapping performed by `Bundles.fig8AdaptQ` (re-associating right-nested 5-way sum
`(fig8SmCodec ℓ Pt).Q` to left-nested `fig8SrcQT ℓ Pt`). -/
@[expose] def adaptQVal (q : ((fig8SmCodec ℓ Pt).Q).denote) : (fig8SrcQT ℓ Pt).denote :=
  match q with
  | .inl x => .inl (.inl (.inl (.inl x)))
  | .inr (.inl x) => .inl (.inl (.inl (.inr x)))
  | .inr (.inr (.inl x)) => .inl (.inl (.inr x))
  | .inr (.inr (.inr (.inl x))) => .inl (.inr x)
  | .inr (.inr (.inr (.inr x))) => .inr x

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptQ_eval_eq (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons q .nil) = adaptQVal q := by
  rcases q with x | x | x | x | x <;> rfl

/-- Pure mapping performed by `Bundles.fig8AdaptR` (`(fig8SrcRT, fig8SmCodec.Q) → fig8SmCodec.R`). -/
@[expose] def adaptRVal (r : (fig8SrcRT ℓ Pt).denote) (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    ((fig8SmCodec ℓ Pt).R).denote :=
  match q with
  | .inl _ => match r with | .inl (.inl (.inl (.inl ct?))) => .inl ct? | _ => .inl none
  | .inr (.inl _) => match r with | .inl (.inl (.inl (.inr ct?))) => .inl ct? | _ => .inl none
  | .inr (.inr (.inl _)) =>
      match r with | .inl (.inl (.inr rr?)) => .inr (.inl rr?) | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inl _))) =>
      match r with | .inl (.inr rr?) => .inr (.inl rr?) | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inr _))) =>
      match r with | .inr st? => .inr (.inr st?) | _ => .inr (.inr none)

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptR_eval_eq (r : (fig8SrcRT ℓ Pt).denote)
    (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons r (.cons q .nil)) = adaptRVal r q := by
  rcases q with _ | _ | _ | _ | _ <;> rcases r with ((((x | x) | x) | x) | x) <;> rfl

/-- Structural predicate for pure wiring `Expr`s (no `.op`, arithmetic, or loops). -/
private def isWiringExpr {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .none => True
  | _, _, .inl e | _, _, .inr e | _, _, .some e | _, _, .fst e | _, _, .snd e => isWiringExpr e
  | _, _, .pair a b | _, _, .letE a b => isWiringExpr a ∧ isWiringExpr b
  | _, _, .caseSum s l r => isWiringExpr s ∧ isWiringExpr l ∧ isWiringExpr r
  | _, _, _ => False

private theorem isWiringExpr_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      isWiringExpr e → isWiringExpr (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .none, _ => trivial
  | _, _, _, ξ, .inl e, h | _, _, _, ξ, .inr e, h | _, _, _, ξ, .some e, h
  | _, _, _, ξ, .fst e, h | _, _, _, ξ, .snd e, h => isWiringExpr_renameM ξ e h
  | _, _, _, ξ, .pair a b, h => ⟨isWiringExpr_renameM ξ a h.1, isWiringExpr_renameM ξ b h.2⟩
  | _, _, _, ξ, .letE a b, h => ⟨isWiringExpr_renameM ξ a h.1, isWiringExpr_renameM _ b h.2⟩
  | _, _, _, ξ, .caseSum s l r, h =>
      ⟨isWiringExpr_renameM ξ s h.1, isWiringExpr_renameM _ l h.2.1,
        isWiringExpr_renameM _ r h.2.2⟩

/-- Combined `qFree`, `eval`, `exprFitsW`, and `exprWork = 0` for doubly-embedded wiring `Expr`s. -/
private theorem wiring_inl2_props {S : Sig} {O₁ O₂ O₃ : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl (Ops.sum (Ops.sum O₁ O₂) O₃) T)
    (f : (o : (Ops.sum (Ops.sum O₁ O₂) O₃).Op) → ((Ops.sum (Ops.sum O₁ O₂) O₃).dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), isWiringExpr e →
      let e' : Expr (Ops.sum (Ops.sum O₁ O₂) O₃) Γ t :=
        inlOpsE (O₁ := Ops.sum O₁ O₂) (O₂ := O₃) (inlOpsE (O₁ := O₁) (O₂ := O₂) e)
      qFree tbl e' = true ∧
        ∀ ρ : Env Γ, e'.eval ρ = e.eval ρ ∧ exprFitsW w enc e' ρ ∧ exprWork f e' ρ = 0
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ => ⟨rfl, fun _ => ⟨rfl, trivial, rfl⟩⟩
  | _, _, .inl e, h =>
      let ⟨hq, hp⟩ := wiring_inl2_props w enc tbl f e h
      ⟨hq, fun ρ => let ⟨he, hf, hw⟩ := hp ρ; ⟨congrArg Sum.inl he, hf, hw⟩⟩
  | _, _, .inr e, h =>
      let ⟨hq, hp⟩ := wiring_inl2_props w enc tbl f e h
      ⟨hq, fun ρ => let ⟨he, hf, hw⟩ := hp ρ; ⟨congrArg Sum.inr he, hf, hw⟩⟩
  | _, _, .some e, h =>
      let ⟨hq, hp⟩ := wiring_inl2_props w enc tbl f e h
      ⟨hq, fun ρ => let ⟨he, hf, hw⟩ := hp ρ; ⟨congrArg Option.some he, hf, hw⟩⟩
  | _, _, .fst e, h =>
      let ⟨hq, hp⟩ := wiring_inl2_props w enc tbl f e h
      ⟨hq, fun ρ => let ⟨he, hf, hw⟩ := hp ρ; ⟨congrArg Prod.fst he, hf, hw⟩⟩
  | _, _, .snd e, h =>
      let ⟨hq, hp⟩ := wiring_inl2_props w enc tbl f e h
      ⟨hq, fun ρ => let ⟨he, hf, hw⟩ := hp ρ; ⟨congrArg Prod.snd he, hf, hw⟩⟩
  | _, _, .pair a b, h =>
      let ⟨hqa, hpa⟩ := wiring_inl2_props w enc tbl f a h.1
      let ⟨hqb, hpb⟩ := wiring_inl2_props w enc tbl f b h.2
      ⟨by dsimp only [inlOpsE, qFree]; rw [hqa, hqb]; rfl, fun ρ =>
        let ⟨hea, hfa, hwa⟩ := hpa ρ; let ⟨heb, hfb, hwb⟩ := hpb ρ
        ⟨congrArg₂ Prod.mk hea heb, ⟨hfa, hfb⟩, by change _ + _ = 0; rw [hwa, hwb]⟩⟩
  | _, _, .letE a b, h =>
      let ⟨hqa, hpa⟩ := wiring_inl2_props w enc tbl f a h.1
      let ⟨hqb, hpb⟩ := wiring_inl2_props w enc tbl f b h.2
      ⟨by dsimp only [inlOpsE, qFree]; rw [hqa, hqb]; rfl, fun ρ =>
        let ⟨hea, hfa, hwa⟩ := hpa ρ
        let ⟨heb, hfb, hwb⟩ := hpb (.cons (a.eval ρ) ρ)
        ⟨by dsimp only [inlOpsE, Expr.eval]; rw [hea, heb],
          ⟨hfa, by change exprFitsW w enc _ (.cons ((inlOpsE (inlOpsE a)).eval ρ) ρ); rw [hea]; exact hfb⟩,
          by change _ + _ = 0; rw [hwa, hea, hwb]⟩⟩
  | _, _, .caseSum s l r, h =>
      let ⟨hqs, hps⟩ := wiring_inl2_props w enc tbl f s h.1
      let ⟨hql, hpl⟩ := wiring_inl2_props w enc tbl f l h.2.1
      let ⟨hqr, hpr⟩ := wiring_inl2_props w enc tbl f r h.2.2
      ⟨by dsimp only [inlOpsE, qFree]; rw [hqs, hql, hqr]; rfl, fun ρ => by
        obtain ⟨hes, hfs, hws⟩ := hps ρ
        refine ⟨?_, ⟨hfs, ?_⟩, ?_⟩
        · dsimp only [inlOpsE, Expr.eval]; rw [hes]
          cases s.eval ρ with
          | inl va => exact (hpl (.cons va ρ)).1
          | inr vb => exact (hpr (.cons vb ρ)).1
        · rw [hes]
          cases s.eval ρ with
          | inl va => exact (hpl (.cons va ρ)).2.1
          | inr vb => exact (hpr (.cons vb ρ)).2.1
        · dsimp only [inlOpsE, exprWork]; rw [hws, hes]
          cases s.eval ρ with
          | inl va => exact Nat.zero_add _ |>.trans (hpl (.cons va ρ)).2.2
          | inr vb => exact Nat.zero_add _ |>.trans (hpr (.cons vb ρ)).2.2⟩

private theorem kitLiftE_wiring_sessOK {A : AnsPred sReI} {Wd : SiteD aSess sReI}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr aFig8 Γ t) (he : isWiringExpr e) :
    SessOK w (aEnc ℓ Pt) A Wd P (kLiftE e) (fun ρ y => y = e.eval ρ) 0 := by
  let e' : Expr aSess Γ t := inlOpsE (inlOpsE e)
  have ⟨hq, hp⟩ := wiring_inl2_props w (aEnc ℓ Pt)
    (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    Wd.f e he
  have heq : kLiftE e = .ret e' := by
    have hlift : liftC (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC (.ret e))) = .ret e' := by
      dsimp only [inlOpsC, liftC]
      cases e <;> first
        | exact False.elim he
        | rfl
        | (dsimp only [e', inlOpsE, liftE, guardQ] at hq ⊢; simp only [hq, ↓reduceIte])
    have hdrop : ∀ {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {TT : OracleSpec ιT}
        {J : Iface (atomicSig ℓ Pt) TT} {c : Comp O (withAtomicSmp J) Γ t}
        (hns : noSamp isSamplePt c = true) (e₁ : Expr O Γ t),
        c = .ret e₁ → dropSamplePtC c hns = .ret e₁ := by
      rintro _ _ _ _ c hns e₁ rfl; rfl
    exact congrArg
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (hdrop _ _ hlift)
  rw [heq]
  exact SessOK.ret A Wd (fun ρ _ _ => (hp ρ).2.1) (fun ρ _ _ => (hp ρ).1)
    (fun ρ _ _ => (hp ρ).2.2.le)

private theorem fig8AdaptQ_sessOK {A : AnsPred sReI} {Wd : SiteD aSess sReI}
    {σT : Ty (atomicSig ℓ Pt)}
    {P : Env [.prod IdKey IdKey, σT, (fig8SmCodec ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kLiftE (.letE (.var (.succ (.succ .zero)))
        (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))))
      (fun ρ y => y = adaptQVal (envHd (envTl (envTl ρ)))) 0 := by
  have hQ : isWiringExpr (fig8AdaptQ ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptQ, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr (.letE (.var (.succ (.succ .zero)))
      (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) :
        Expr aFig8 [.prod IdKey IdKey, σT, (fig8SmCodec ℓ Pt).Q] (fig8SrcQT ℓ Pt)) :=
    ⟨trivial, isWiringExpr_renameM _ _ hQ⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]
  rcases ρ with _ | ⟨a, _ | ⟨s, _ | ⟨q, _ | _⟩⟩⟩
  change ((fig8AdaptQ ℓ Pt C Dh encPt encT lam).renameM _).eval
      (.cons q (.cons a (.cons s (.cons q .nil)))) = adaptQVal q
  rw [Expr.renameM_eval (ρ₁ := .cons q .nil) _ (fun _ v => by cases v with | zero => rfl | succ w => nomatch w)]
  exact fig8AdaptQ_eval_eq C Dh encPt encT lam q

private theorem fig8AdaptR_pair_sessOK {A : AnsPred sReI} {Wd : SiteD aSess sReI}
    {σ₁ : Ty (atomicSig ℓ Pt)}
    {P : Env [Ty.prod (fig8SrcRT ℓ Pt) σ₁, σ₁, fig8SrcQT ℓ Pt, .prod IdKey IdKey,
      .prod σ₁ (.prod IdKey IdKey), (fig8SmCodec ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kLiftE (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))
      (fun ρ y => y =
        (adaptRVal (envHd ρ).1 (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))),
         ((envHd ρ).2, envHd (envTl (envTl (envTl ρ)))))) 0 := by
  have hR : isWiringExpr (fig8AdaptR ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptR, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr
      (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
          Expr aFig8 [Ty.prod (fig8SrcRT ℓ Pt) σ₁, σ₁, fig8SrcQT ℓ Pt, .prod IdKey IdKey,
            .prod σ₁ (.prod IdKey IdKey), (fig8SmCodec ℓ Pt).Q]
            (.prod (fig8SmCodec ℓ Pt).R (.prod σ₁ (.prod IdKey IdKey)))) :=
    ⟨⟨trivial, isWiringExpr_renameM _ _ hR⟩, trivial, trivial⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]
  rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨qv, _ | ⟨aux, _ | ⟨st, _ | ⟨q, _ | _⟩⟩⟩⟩⟩⟩
  dsimp only [Expr.eval, Env.get, envHd, envTl, callAdaptR]
  refine Prod.ext ?_ rfl
  rw [Expr.renameM_eval (ρ₁ := .cons r (.cons q .nil)) _ (fun _ v => by
    cases v with
    | zero => rfl
    | succ v' => cases v' with | zero => rfl | succ w => nomatch w)]
  exact fig8AdaptR_eval_eq C Dh encPt encT lam r q

section Wrappers

variable {O₁ : Ops (CryptoGames.CKA.ckaSig (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))}
  {I₁ : Iface _ (unifSpec + W)}

local notation "ckaSM" =>
  CryptoGames.CKA.ckaSMCodec (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "CkaPAB" =>
  PureAuxBundle _ (atomicSig ℓ Pt) O₁ aFig8 I₁ (withAtomicSmp I) (Ty.prod IdKey IdKey)
local notation "MTy" => mapTy (fSortCKA ℓ Pt)

/-- One-shot `init` `SessOK` wrapper for `compilePureAuxRed M (ckaToFig8Adapters …) R` (`Bsplit + Bc`). -/
theorem ckaCompilePureAuxRed_init_sessOK (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) → Expr aFig8 [MTy (O₁.dom o), .prod IdKey IdKey] (MTy (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.smp.sDom s), .prod IdKey IdKey] (MTy (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.dom g), .prod IdKey IdKey] (MTy (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) ckaSM .unit .unit .bool .bool)
    {A : AnsPred sReI} {Wd : SiteD aSess sReI} {Bsplit Bc : ℕ}
    {Pin : Env [.unit] → Prop}
    {Qc : (Ty.prod .unit (MTy R.σ)).denote → Prop}
    {Qout : (Ty.prod .unit (Ty.prod (MTy R.σ) (.prod IdKey IdKey))).denote → Prop}
    (hsplit : SessOK w (aEnc ℓ Pt) A Wd Pin
      (kLiftE (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) Bsplit)
    (hcore : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
        R.init)) (fun _ y => Qc y) Bc)
    (hpost : ∀ s : (MTy R.σ).denote, Qc ((), s) → Qout ((), (s, (idOf .A, idOf .B)))) :
    SessOK w (aEnc ℓ Pt) A Wd Pin
      (kLiftC (compilePureAuxRed (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).init)
      (fun _ y => Qout y) (Bsplit + Bc) := by
  let M : CkaPAB := ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
  have hmain := kitSOK_compilePureAuxRed_init M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := Pin) (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
    (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = ((), (idOf .A, idOf .B)))
    (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Pc := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Qc := fun _ y => Qc y) (B₁ := Bsplit) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    hsplit
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; exact ⟨congrArg Prod.snd h, h⟩)
      (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial) (fun ρ h _ => h.1) (fun _ _ _ => le_rfl))
    hcore (fun _ h => h)
    ((fig8AdaptAIn_pair_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun ρ y hp hy => by
        rcases hp with ⟨haux, hqc⟩
        rcases ρ with _ | ⟨⟨⟨⟩, s⟩, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux; change y = ((), (s, aux)) at hy
        rw [hy, haux]; exact hpost s hqc) le_rfl)
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- One-shot `handle` `SessOK` wrapper for `compilePureAuxRed M (ckaToFig8Adapters …) R` (`Bc`). -/
theorem ckaCompilePureAuxRed_handle_sessOK (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) → Expr aFig8 [MTy (O₁.dom o), .prod IdKey IdKey] (MTy (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.smp.sDom s), .prod IdKey IdKey] (MTy (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.dom g), .prod IdKey IdKey] (MTy (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) ckaSM .unit .unit .bool .bool)
    {A : AnsPred sReI} {Wd : SiteD aSess sReI} {Bc : ℕ}
    {Pst : (MTy R.σ).denote → Prop} {q : ((fig8SmCodec ℓ Pt).Q).denote}
    {Qc : (MTy R.σ).denote → (fig8SrcRT ℓ Pt).denote × (MTy R.σ).denote → Prop}
    {Qout : ((fig8SmCodec ℓ Pt).R).denote ×
      ((MTy R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
    (hcore : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal q ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
        R.handle)) (fun ρ y => Qc (envHd ρ) y) Bc)
    (hpost : ∀ s r s', Pst s → Qc s (r, s') →
      Qout (adaptRVal r q, (s', (idOf .A, idOf .B)))) :
    let M : CkaPAB := ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
    let R' := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK (I := sReI) (Γ := [R'.σ, (fig8SmCodec ℓ Pt).Q])
      (t := Ty.prod (fig8SmCodec ℓ Pt).R R'.σ) w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 =
          (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
      (kLiftC R'.handle)
      (fun _ y => Qout (show ((fig8SmCodec ℓ Pt).R).denote ×
          ((MTy R.σ).denote × (IdentityKey × IdentityKey)) from y)) Bc := by
  have hmain := kitSOK_compilePureAuxRed_handle
    (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := fun ρ =>
      Pst (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 =
          (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
    (Qout := fun _ y => Qout (show ((fig8SmCodec ℓ Pt).R).denote ×
        ((MTy R.σ).denote × (IdentityKey × IdentityKey)) from y))
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1 ∧
      envHd (envTl (envTl ρ)) = q)
    (P₂ := fun ρ => envHd ρ = adaptQVal q ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
      Pst (envHd (envTl (envTl ρ))).1 ∧ envHd (envTl (envTl (envTl ρ))) = q)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal q ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
      envHd (envTl (envTl (envTl (envTl ρ)))) = q)
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal q ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun ρ y => Qc (envHd ρ) y) (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨s, aux⟩, _ | ⟨q', _⟩⟩; exact ⟨h.2.1, h.1, h.2.2⟩)
      (fun _ _ _ => le_rfl))
    ((fig8AdaptQ_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun ρ y hp hy => ⟨by rw [hy, hp.2.2]; rfl, hp.1, hp.2.1, hp.2.2⟩) le_rfl)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by
        rcases ρ with _ | ⟨qv, _ | ⟨aux, _ | ⟨⟨s, _⟩, _ | ⟨q', _⟩⟩⟩⟩
        exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩)
      (fun _ _ _ => le_rfl))
    hcore (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    ((fig8AdaptR_pair_sessOK C K Dh encPt encT decT lam I).conseq (fun _ _ => trivial)
      (fun ρ y hp hy => by
        rcases hp with ⟨⟨hpst, _, haux, hq⟩, hqc⟩
        rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _ | ⟨q', _⟩⟩⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux; change q' = q at hq
        change y = (adaptRVal r q', (s', aux)) at hy
        rw [hy, haux, hq]; exact hpost s r s' hpst hqc) le_rfl)
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h)
    (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

/-- One-shot `finish` `SessOK` wrapper for `compilePureAuxRed M (ckaToFig8Adapters …) R` (`Bc`). -/
theorem ckaCompilePureAuxRed_finish_sessOK (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) → Expr aFig8 [MTy (O₁.dom o), .prod IdKey IdKey] (MTy (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.smp.sDom s), .prod IdKey IdKey] (MTy (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp aFig8 (withAtomicSmp I) [MTy (I₁.dom g), .prod IdKey IdKey] (MTy (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) ckaSM .unit .unit .bool .bool)
    {A : AnsPred sReI} {Wd : SiteD aSess sReI} {Bc : ℕ}
    {Pst : (MTy R.σ).denote → Prop} {Qout : Bool → Prop}
    (hcore : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kLiftC (compilePureAuxComp (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
        R.finish)) (fun _ y => Qout y) Bc) :
    let M : CkaPAB := ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
    let R' := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK (I := sReI) (Γ := [R'.σ, .bool]) (t := .bool) w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 =
          (idOf .A, idOf .B))
      (kLiftC R'.finish) (fun _ y => Qout y) Bc := by
  have hmain := kitSOK_compilePureAuxRed_finish
    (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ : CkaPAB)
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := fun ρ =>
      Pst (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (MTy R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).2 =
          (idOf .A, idOf .B))
    (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1)
    (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B) ∧ Pst (envHd (envTl (envTl ρ))).1)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun _ y => Qout y) (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨s, aux⟩, _ | ⟨b, _⟩⟩; exact ⟨h.2, h.1⟩)
      (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ h _ => h) (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨b, _ | ⟨aux, _ | ⟨⟨s, _⟩, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨h.2, h.1⟩)
      (fun _ _ _ => le_rfl))
    hcore (fun _ h => h)
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ h _ => by rcases ρ with _ | ⟨y, _⟩; exact h.2) (fun _ _ _ => le_rfl))
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h)
    (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

end Wrappers

end AdapterSessOK

/-! ## §2. `Fig8RMatch` & Parametric `Fig8ROutBound` Bridges -/

section OutputLengthBounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Direct `Fig8ROutBound` arm 0 from raw `ct.length`. -/
theorem fig8ROutBound_arm0_of_ctLen {w n q ep i : ℕ} (t? : Option Pt)
    {ct : Bytes} {tag : BitVec 64} {salt : BitVec 256}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : 9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 26) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inl (some ((ep, t?), (i, ((ct, tag), salt))))) := by
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤
      (9 * ct.length + 1) + 444 := by
    rw [encode_lctOfV_len_eq]; have := encode_nat_len_le_124 hi; omega
  have h := fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc
  exact le_trans (by omega) hct

/-- General parametric arm 0 `Fig8ROutBound` adapter. -/
theorem fig8ROutBound_arm0_of_le {w n q : ℕ} (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 26) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl ct?) :=
  h

/-- `Fig8ROutBound` arm 1 on `some (.inl ())` (`.rejected`). -/
theorem fig8ROutBound_arm1_rejected (w n q : ℕ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]; change 2 ≤ _; omega

/-- `Fig8ROutBound` arm 1 on `some (.inr (ep, (i, none)))`. -/
theorem fig8ROutBound_arm1_accepted_none {w n q ep i : ℕ}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, none)))))) := by
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append]
  have h1 := encode_nat_len_le_124 hep; have h2 := encode_nat_len_le_124 hi
  simp only [List.length_singleton]; omega

/-- Unified `adaptRVal` output-bridge dispatcher producing
`Fig8RMatch t (adaptRVal r (qenc t)) ∧ Fig8ROutBound w n q (adaptRVal r (qenc t))`. -/
theorem fig8AdaptR_match_and_outBound {w n q : ℕ}
    (t : (Fig8G Pt ℓ).Domain) (r : (fig8SrcRT ℓ Pt).denote)
    (htr : ∀ ct?, r = .inl (.inl (.inl (.inl (some ct?)))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hch : ∀ ct?, r = .inl (.inl (.inl (.inr (some ct?)))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hdl : ∀ rr?, r = .inl (.inl (.inr (some rr?))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hij : ∀ rr?, r = .inl (.inr (some rr?)) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hcr : ∀ st, r = .inr (some st) →
      (∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) := by
  rcases t with (((_ | _) | _) | _) | _
  · rcases r with ((((x | _) | _) | _) | _)
    · cases x with
      | none => exact ⟨fig8RMatch_inl_none _, fig8ROutBound_inl_none w n q⟩
      | some v => exact ⟨Or.inr (Or.inr (Or.inr trivial)), htr v rfl⟩
    all_goals exact ⟨fig8RMatch_inl_none _, fig8ROutBound_inl_none w n q⟩
  · rcases r with ((((_ | x) | _) | _) | _)
    · exact ⟨fig8RMatch_inl_none _, fig8ROutBound_inl_none w n q⟩
    · cases x with
      | none => exact ⟨fig8RMatch_inl_none _, fig8ROutBound_inl_none w n q⟩
      | some v => exact ⟨Or.inr (Or.inr (Or.inr trivial)), hch v rfl⟩
    all_goals exact ⟨fig8RMatch_inl_none _, fig8ROutBound_inl_none w n q⟩
  · rcases r with ((((_ | _) | x) | _) | _)
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
    · cases x with
      | none => exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
      | some v => exact ⟨Or.inr (Or.inr (Or.inr trivial)), hdl v rfl⟩
    all_goals exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
  · rcases r with ((((_ | _) | _) | x) | _)
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
    · cases x with
      | none => exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
      | some v => exact ⟨Or.inr (Or.inr (Or.inr trivial)), hij v rfl⟩
    · exact ⟨fig8RMatch_inr_inl_none _, fig8ROutBound_inr_inl_none w n q⟩
  · rcases r with ((((_ | _) | _) | _) | x)
    · exact ⟨fig8RMatch_inr_inr_none _, fig8ROutBound_inr_inr_none w n q⟩
    · exact ⟨fig8RMatch_inr_inr_none _, fig8ROutBound_inr_inr_none w n q⟩
    · exact ⟨fig8RMatch_inr_inr_none _, fig8ROutBound_inr_inr_none w n q⟩
    · exact ⟨fig8RMatch_inr_inr_none _, fig8ROutBound_inr_inr_none w n q⟩
    · cases x with
      | none => exact ⟨fig8RMatch_inr_inr_none _, fig8ROutBound_inr_inr_none w n q⟩
      | some v => exact ⟨Or.inr (Or.inr (Or.inr (hcr v rfl).1)), (hcr v rfl).2⟩

end OutputLengthBounds

end Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
