/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compQFit in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (adapterBaseMP / X25519Pt in witness statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (prefixNoSessQDom / prefixStage2QDom in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase

/-!
# Stage-1 & Stage-2 `compQFit` Closers for `#67` (`HaltedPrefixCompQFit`)

Establishes wire-query domain `compQFit` across all 6 phases of both `haltedPurePrefixRed2Sat`
and `haltedPurePrefixRed2Guarded`:
1. **Stage-1 (`prefixNoSessQDom`)**: `haltedPrefix_stage1_compQFit`, `haltedPrefixGuarded_stage1_compQFit`.
2. **Stage-2 (`prefixStage2QDom`)**: `haltedPrefix_stage2_compQFit`, `haltedPrefixGuarded_stage2_compQFit`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (HandshakeHdr Primitives QueryBudget Setup)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (E2EPureOp boolToParty e2eOps e2ePartneredInnerBytes e2eSig
  hdrT partyToBool)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface liftRen prefixCtxT smQT smQenc)
open Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq wk1Comp wk1Ren)
open Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed liftC liftE qFree
  withOpQ)
open Proofs.ReductionDsl.OpQueryE2EBij (e2ePrimBij e2eRest modelRawTbl)
open Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Proofs.ReductionDsl.OpQuerySess (noStbl)
open Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eDecodePreKeyMsg)
open WordRAM.Compile.CanonQueries (compQFit_of_queriesIn)
open WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open WordRAM.Compile.CompileSim (compQFit)
open WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open WordRAM.Compile.InlineWordOps (encode_bytes_length)
open WordRAM.Compile.Interface (AnsPred wireEval)
open WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR2)
open HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded)
open HaltedPrefixPhaseHalt (prefixNoSessQDom
  prefixStage2QDom)
open HaltedPrefixReachSOKDBase (liftC_renameM
  liftE_of_qFree qFree_castExpr queriesIn_isLeft_liftE reSampC_renameM renComp_eq_renameM
  wireEval_compUnInl)
open Inst1 (hwPos)
open Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR liftPureRed2 prefixLiftIface prefixWireBij)
open PureifyOps (IsInlOp compUnInl exprUnInl_eval)
open WireBij (e2eSessionToQ)
open Form1.LeafAllWalk (compQFit_mono)
open WordRAM.Session.ElimDynTransferBase (compQFit_inlR_iff
  compQFit_lift1_wk1 compQFit_lift1_wk3 compQFit_lift2_wk2 compQFit_renameM_iff compQFit_wk1)
open Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted)
open Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Proofs.E2E.Dsl.HaltedDrSessionSimAux (liftVal_smQenc_eq)
open Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC)
open Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftE2EExpr_eval liftE2EOp liftSessionComp liftSessionTag)
open Proofs.E2E.Dsl.PqxdhSimTypes (Ext.wk bindV caseSumV eCaseOpt eCaseSum eLet
  eval_isSomeE eval_optMapE hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId isSomeE optMapE v)
open Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePreHalted_queries prefixKiStepHaltedC_queries prefixRedHalted)
open Proofs.E2E.Dsl.StartAndExtSm (extSmStepC filterDeliverE filterInjectE
  filterSmQueryE forwardExtSmC mkDeliverSmQE mkInjectSmQE)
open Proofs.E2E.Dsl.StartAndExtSmAux (bhDrvSessionInitPrinE bhInitRegIdE hdrEqE
  imBobAccepted miHdr miSid optPu32EqE)
open Proofs.E2E.Dsl.TablesHonest (e2ePureOp eval_e2ePureOp)

section CompQFitStage2

local notation "bEnc" => BitCodec.encode
local notation "eSmQT" => CryptoVerification.E2E.Costed.smQT
local notation "eSmQenc" => CryptoVerification.E2E.Costed.smQenc
local notation "eSessI(" ℓ ")" => CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
local notation "SI(" ℓ ", " Pt ")" => e2eSessionTargetIface ℓ Pt
local notation "SIR(" ℓ ", " Pt ", " w ", " hw0 ")" => e2eSessionTargetIfaceR ℓ Pt w hw0
local notation "PI(" ℓ ", " Pt ", " MP ", " w ", " hw0 ")" => prefixLiftIface ℓ Pt MP w hw0
local notation "RT(" ℓ ", " Pt ", " MP ")" => modelRawTbl ℓ Pt (SessG ℓ) MP
local notation "mE(" ℓ ", " Pt ")" => modelE ℓ Pt (SessG ℓ)
local notation "aPO(" ℓ ", " Pt ")" => atomicPureOps ℓ Pt
local notation "CdS(" S ", " ℓ ", " Pt ", " w ")" => e2eTargetGameCodecSat S ℓ Pt w
local notation "ATy(" ℓ ", " Pt ")" => Ty (atomicSig ℓ Pt)
local notation "ETy(" ℓ ")" => Ty (e2eSig ℓ)
local notation "IsL" => (fun o => Sum.isLeft o = true)

private abbrev AE (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev EO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-! ### §1. Generic `compQFit` Transport Across `compUnInl`, `liftE`, and `liftC` -/

private theorem compQFit_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c) (ρ : Env Γ), compQFit A Q (compUnInl c h) ρ ↔ compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query _ e, h, ρ => by simp only [compUnInl, compQFit, exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, compQFit, wireEval_compUnInl c h.1 ρ, compQFit_compUnInl A Q c h.1 ρ]
      exact and_congr_right fun _ => forall₂_congr fun x _ => compQFit_compUnInl A Q k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval b h.1 ρ]
      cases b.eval ρ <;> simp [compQFit_compUnInl A Q c h.2.1 ρ, compQFit_compUnInl A Q d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | none => exact compQFit_compUnInl A Q n h.2.1 ρ
      | some x => exact compQFit_compUnInl A Q s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | inl x => exact compQFit_compUnInl A Q l h.2.1 (.cons x ρ)
      | inr y => exact compQFit_compUnInl A Q r h.2.2 (.cons y ρ)
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) = fun a => wireEval body (.cons a ρ) :=
        funext fun a => wireEval_compUnInl body h.2 (.cons a ρ)
      simp only [compUnInl, compQFit, exprUnInl_eval e h.1 ρ, hb]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ => compQFit_compUnInl A Q body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ
  | _, _, .mapM _ l p, h, ρ | _, _, .consumeFirstM _ l p _, h, ρ => by
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ]
      exact forall₂_congr fun x _ => compQFit_compUnInl A Q _ _ (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ)) :=
        funext fun x => funext fun acc => wireEval_compUnInl f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, compQFit, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ, hf]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => compQFit_compUnInl A Q f h.2.2 (.cons x (.cons acc ρ))

section LiftZero
variable {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
  (I₀ : Iface S₀ T₀) (E₀ : TEmbed T₀ T') (tbl : OpQTbl O T') (stbl : SampQTbl I₀ T')
  (A : AnsPred (withOpQ I₀ E₀ tbl stbl))
  (Q : ∀ g : (withOpQ I₀ E₀ tbl stbl).Tag, ((withOpQ I₀ E₀ tbl stbl).dom g).denote → Prop)

private theorem compQFit_liftE (hInl : ∀ g₀ x, Q (.inl g₀) x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) :
    compQFit A Q (liftE I₀ E₀ tbl stbl e) ρ :=
  compQFit_mono A (fun g x hg => by rcases g with g₀ | _; exact hInl g₀ x; exact Bool.noConfusion hg)
    _ ρ (compQFit_of_queriesIn (withOpQ I₀ E₀ tbl stbl) _ ρ (queriesIn_isLeft_liftE I₀ E₀ tbl stbl e))

private theorem compQFit_liftC_of_queries_zero (hStbl : ∀ s, (stbl s).isSome = false)
    (hInl : ∀ g₀ x, Q (.inl g₀) x) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → ∀ ρ : Env Γ, compQFit A Q (liftC I₀ E₀ tbl stbl c) ρ := by
  have hE := fun {Γ t} e ρ => compQFit_liftE I₀ E₀ tbl stbl A Q hInl (Γ := Γ) (t := t) e ρ
  have hK0 : ∀ {K : ℕ} {α : Type} {l : List α} {x}, x ∈ l.take K → K ≠ 0 := fun h h0 => by subst h0; simp at h
  intro Γ t c; induction c with
  | ret e => intro _ ρ; exact hE e ρ
  | sample s e =>
      intro _ ρ; dsimp only [liftC]; simp only [hStbl s, Bool.false_eq_true, ↓reduceDIte]
      by_cases hqf : qFree tbl e = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · trivial
      · exact ⟨hE e ρ, fun _ _ => trivial⟩
  | query _ _ => intro hq; simp [Comp.queries] at hq
  | bind _ _ ihc ihk =>
      intro hq ρ; simp only [Comp.queries, Nat.add_eq_zero_iff] at hq
      exact ⟨ihc hq.1 ρ, fun x _ => ihk hq.2 (.cons x ρ)⟩
  | ite b _ _ ihc ihd =>
      intro hq ρ; simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl b = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [compQFit]; split_ifs <;> [exact ihc hq.1 ρ; exact ihd hq.2 ρ]
      · refine ⟨hE b ρ, fun bv _ => ?_⟩
        cases bv <;> simp only [compQFit, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte]
        · exact (compQFit_wk1 (a := .bool) A Q _ false ρ).2 (ihd hq.2 ρ)
        · exact (compQFit_wk1 (a := .bool) A Q _ true ρ).2 (ihc hq.1 ρ)
  | caseOpt e _ _ ihn ihs =>
      intro hq ρ; simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl e = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [compQFit]; cases e.eval ρ with | none => exact ihn hq.1 ρ | some x => exact ihs hq.2 (.cons x ρ)
      · refine ⟨hE e ρ, fun ev _ => ?_⟩; dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
        | none => exact (compQFit_wk1 A Q _ _ ρ).2 (ihn hq.1 ρ)
        | some x => exact (compQFit_lift1_wk1 A Q _ x _ ρ).2 (ihs hq.2 (.cons x ρ))
  | caseSum e _ _ ihl ihr =>
      intro hq ρ; simp only [Comp.queries, Nat.max_eq_zero_iff] at hq; dsimp only [liftC, Comp.wk1]
      by_cases hqf : qFree tbl e = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · dsimp only [compQFit]; cases e.eval ρ with | inl x => exact ihl hq.1 (.cons x ρ) | inr y => exact ihr hq.2 (.cons y ρ)
      · refine ⟨hE e ρ, fun ev _ => ?_⟩; dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
        | inl x => exact (compQFit_lift1_wk1 A Q _ x _ ρ).2 (ihl hq.1 (.cons x ρ))
        | inr y => exact (compQFit_lift1_wk1 A Q _ y _ ρ).2 (ihr hq.2 (.cons y ρ))
  | iter m e _ ih =>
      intro hq ρ; dsimp only [Comp.queries] at hq
      have hb := fun j (hj : j < m) a => ih ((Nat.mul_eq_zero.mp hq).resolve_left (by omega)) (.cons a ρ)
      dsimp only [liftC]; by_cases hqf : qFree tbl e = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · exact fun j hj a _ => hb j hj a
      · exact ⟨hE e ρ, fun ev _ j hj a _ => (compQFit_lift1_wk1 A Q _ a ev ρ).2 (hb j hj a)⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      intro hq ρ; dsimp only [Comp.queries] at hq
      have hp := fun (hK : K ≠ 0) x => ih ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      dsimp only [liftC]; by_cases hqf : qFree tbl l = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · exact fun x hx => hp (hK0 hx) x
      · exact ⟨hE l ρ, fun lv _ x hx => (compQFit_lift1_wk1 A Q _ x lv ρ).2 (hp (hK0 hx) x)⟩
  | consumeFirstM K l _ mk ih =>
      intro hq ρ; dsimp only [Comp.queries] at hq
      have hp := fun (hK : K ≠ 0) x => ih ((Nat.mul_eq_zero.mp hq).resolve_left hK) (.cons x ρ)
      dsimp only [liftC]
      by_cases hqf : (qFree tbl l && qFree tbl mk) = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · exact fun x hx => hp (hK0 hx) x
      · exact ⟨hE l ρ, fun lv _ => ⟨fun x _ => ⟨(compQFit_lift1_wk1 A Q _ x lv ρ).2 (hE mk (.cons x ρ)),
            fun _ _ => trivial⟩, fun mps _ => ⟨fun xp hxp => ⟨trivial, fun xv _ =>
            (compQFit_lift1_wk3 A Q _ xv xp mps lv ρ).2 (hp (hK0 hxp) xv)⟩, fun _ _ => trivial⟩⟩⟩
  | foldM K l z _ ih =>
      intro hq ρ; dsimp only [Comp.queries] at hq
      have hf := fun j (hj : j < K) x acc => ih ((Nat.mul_eq_zero.mp hq).resolve_left (by omega)) (.cons x (.cons acc ρ))
      dsimp only [liftC, Comp.wk1]
      by_cases hqf : (qFree tbl l && qFree tbl z) = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      · exact fun j hj x _ acc _ => hf j hj x acc
      · exact ⟨hE l ρ, fun lv _ => ⟨(compQFit_wk1 A Q _ lv ρ).2 (hE z ρ),
          fun zv _ j hj x _ acc _ => (compQFit_lift2_wk2 A Q _ x acc zv lv ρ).2 (hf j hj x acc)⟩⟩

end LiftZero

/-! ### §2. Prefix Lift Definitions & Query-Domain Helpers -/

/-- Lifted op-as-query expression over `prefixLiftIface ℓ Pt MP w hw0` (prior to `compUnInl`). -/
@[expose] def liftPrefixE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (PI(ℓ, Pt, MP, w, hw0)) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftE (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _) e)

/-- Lifted op-as-query + resampled computation over `prefixLiftIface ℓ Pt MP w hw0`. -/
@[expose] def liftPrefixC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (SI(ℓ, Pt)) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (PI(ℓ, Pt, MP, w, hw0)) Γ t :=
  Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftC (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c))

private theorem prefixQDom_inl_inl_elim {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (g : {o : (AE ℓ MP).Op // (RT(ℓ, Pt, MP) o).isSome = true})
    (x : ((PI(ℓ, Pt, MP, w, hw0)).dom (.inl (.inl g))).denote)
    {sq : (SessG ℓ).Domain}
    (hEq : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x = .inr sq) : False := by
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl g)) x =
      .inl ((e2ePrimBij ℓ Pt (SessG ℓ) MP (SIR(ℓ, Pt, w, hw0))).toP (.inl g) x) := rfl
  rw [h1] at hEq; exact nomatch hEq

private theorem prefixStage2QDom_inl_inr_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (gS : (SI(ℓ, Pt)).Tag) (x : ((SI(ℓ, Pt)).dom gS).denote)
    (hlen : (bEnc (e2eSessionToQ ℓ Pt gS x)).length ≤ nIO) :
    prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl (.inr (.inr gS))) x := by
  intro sq hEq
  have h1 : (prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inr (.inr gS))) x =
      .inr (e2eSessionToQ ℓ Pt gS x) := rfl
  rw [h1] at hEq; cases Sum.inr.inj hEq; exact hlen

private theorem compQFit_liftPrefixC_of_queries_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0)))
    (Q : ∀ g : (PI(ℓ, Pt, MP, w, hw0)).Tag, ((PI(ℓ, Pt, MP, w, hw0)).dom g).denote → Prop)
    (hInl : ∀ g₀ x, Q (.inl (.inl g₀)) x)
    {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)} (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ) :
    compQFit A Q (liftPrefixC MP w hw0 c) ρ :=
  (compQFit_inlR_iff _ (e2eRest ℓ Pt (SessG ℓ)) A Q _ ρ).2
    (compQFit_liftC_of_queries_zero (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)
      (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) (fun _ => rfl) hInl
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)
      ((queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c).trans hq) ρ)

/-! ### §3. Session-Query Encoding Length & `filterSmQueryE` Bounds -/

private theorem encode_party_len (p : Party) : (bEnc p).length = 1 := by cases p <;> rfl

private theorem encode_sess_dl_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (bEnc (Sum.inl (Sum.inl (Sum.inr (p, c))) : (SessG ℓ).Domain)).length =
      3 + 1 + (9 * c.length + 1) := by
  change (false :: false :: true :: (bEnc p ++ bEnc c)).length = _
  simp only [List.length_cons, List.length_append, encode_party_len, encode_bytes_length]; omega

private theorem encode_sess_ij_len {ℓ : ℕ} (p : Party) (c : Bytes) :
    (bEnc (Sum.inl (Sum.inr (p, c)) : (SessG ℓ).Domain)).length =
      2 + 1 + (9 * c.length + 1) := by
  change (false :: true :: (bEnc p ++ bEnc c)).length = _
  simp only [List.length_cons, List.length_append, encode_party_len, encode_bytes_length]; omega

private theorem encode_sess_le_bh {S : Setup} {ℓ : ℕ} (i : ℕ) (sq : (SessG ℓ).Domain) :
    (bEnc sq).length ≤ (bEnc (Sum.inr (i, sq) : (BhG S ℓ).Domain)).length := by
  change (bEnc sq).length ≤ (true :: (bEnc i ++ bEnc sq)).length
  simp only [List.length_cons, List.length_append]; omega

private theorem partneredInnerBytes_len_le {bobAcc : Bool} {regIdA : BitVec 32}
    {hdr : HandshakeHdr} {c inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) : inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h
  rcases hdec : e2eDecodePreKeyMsg c with _ | m
  · cases bobAcc <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    · rw [hdec] at h; cases h
    · cases c with
      | nil => cases hdec; cases h
      | cons _ _ => dsimp only at h; split_ifs at h <;> rw [hdec] at h <;> cases h; exact Nat.le_succ _
  · cases bobAcc <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
    · rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _
    · cases c with
      | nil => rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _
      | cons _ _ =>
          dsimp only at h
          split_ifs at h <;> (rw [hdec] at h; dsimp only at h; split_ifs at h; cases h; exact List.length_take_le _ _)

private theorem parsePreKeyWire_len_le (ℓ : ℕ) {c : Bytes} {parsed : _}
    (h : E2EPureOp.eval ℓ .parsePreKeyWire c = some parsed) : parsed.2.2.length ≤ c.length := by
  dsimp only [E2EPureOp.eval] at h
  rcases Option.map_eq_some_iff.mp h with ⟨_, _, rfl⟩; exact List.length_take_le _ _

private theorem filterSmQueryE_some_len_le {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (ETy(ℓ))}
    (dE imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ eSmQT) (ρ : Env Γ) {sq : (SessG ℓ).Domain}
    (hsq : sqE.eval ρ = eSmQenc sq) {qVal : (eSmQT : ETy(ℓ)).denote}
    (hFilt : (filterSmQueryE (S := S) (Pt := Pt) dE imE sqE).eval ρ = some qVal) :
    ∃ sq' : (SessG ℓ).Domain, qVal = eSmQenc sq' ∧ (bEnc sq').length ≤ (bEnc sq).length := by
  have hMk : ∀ (isDl : Bool) (p0 : Party) (c0 : Bytes),
      let mkQ (b : Bool) (c : Bytes) : (SessG ℓ).Domain :=
        if isDl then .inl (.inl (.inr (boolToParty b, c))) else .inl (.inr (boolToParty b, c))
      ∀ (bOut : Bool) (cOut : Bytes), cOut.length ≤ c0.length →
        qVal = eSmQenc (mkQ bOut cOut) →
        ∃ sq' : (SessG ℓ).Domain, qVal = eSmQenc sq' ∧ (bEnc sq').length ≤ (bEnc (mkQ (partyToBool p0) c0)).length := by
    intro isDl p0 c0 mkQ bOut cOut hle hq
    refine ⟨mkQ bOut cOut, hq, ?_⟩
    cases isDl <;> simp only [mkQ, Bool.false_eq_true, ↓reduceIte] <;>
      [rw [encode_sess_ij_len, encode_sess_ij_len]; rw [encode_sess_dl_len, encode_sess_dl_len]] <;> omega
  have hEqP : ∀ (p : Party), boolToParty (partyToBool p) = p := fun p => by cases p <;> rfl
  rcases sq with (((qTr | qCh) | ⟨pDl, cDl⟩) | ⟨pIj, cIj⟩) | qCr
  · simp only [filterSmQueryE, eLet, eCaseSum, v, Ext.wk, Expr.eval, Env.get, hsq,
      CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inl qTr))), hFilt.symm, le_rfl⟩
  · simp only [filterSmQueryE, eLet, eCaseSum, v, Ext.wk, Expr.eval, Env.get, hsq,
      CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inl (.inl (.inl (.inr qCh))), hFilt.symm, le_rfl⟩
  · have hDl := fun (bOut : Bool) (cOut : Bytes) hle (hq : qVal = .inr (.inr (.inl (bOut, cOut)))) => by
      simpa only [hEqP pDl] using hMk true pDl cDl bOut cOut hle (hq.trans (by cases bOut <;> rfl))
    cases pDl
    · simp only [filterSmQueryE, filterDeliverE, mkDeliverSmQE, eLet, eCaseSum, eval_isSomeE, eval_e2ePureOp,
        v, Ext.wk, Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, partyToBool, Bool.false_eq_true,
        ↓reduceIte] at hFilt
      split_ifs at hFilt; simp only [Option.some.injEq] at hFilt; exact hDl false cDl le_rfl hFilt.symm
    · simp only [filterSmQueryE, filterDeliverE, mkDeliverSmQE, eLet, eCaseSum, eCaseOpt, eval_optMapE,
        eval_e2ePureOp, v, Ext.wk, Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, partyToBool,
        ↓reduceIte] at hFilt
      split_ifs at hFilt
      · dsimp only [E2EPureOp.eval] at hFilt
        rcases Option.map_eq_some_iff.mp hFilt with ⟨inner, hI, hq⟩
        exact hDl true inner (partneredInnerBytes_len_le hI) hq.symm
      · rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cDl with _ | parsed <;> rw [hP] at hFilt
        · simp only [Option.some.injEq] at hFilt; exact hDl true cDl le_rfl hFilt.symm
        · dsimp only at hFilt; split_ifs at hFilt; simp only [Option.some.injEq] at hFilt
          exact hDl true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) hFilt.symm
  · have hIj := fun (bOut : Bool) (cOut : Bytes) hle (hq : qVal = .inr (.inr (.inr (.inl (bOut, cOut))))) => by
      simpa only [hEqP pIj] using hMk false pIj cIj bOut cOut hle (hq.trans (by cases bOut <;> rfl))
    cases pIj
    · simp only [filterSmQueryE, filterInjectE, mkInjectSmQE, eLet, eCaseSum, eval_isSomeE, eval_e2ePureOp,
        v, Ext.wk, Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, partyToBool, Bool.false_eq_true,
        ↓reduceIte] at hFilt
      split_ifs at hFilt; simp only [Option.some.injEq] at hFilt; exact hIj false cIj le_rfl hFilt.symm
    · simp only [filterSmQueryE, filterInjectE, mkInjectSmQE, eLet, eCaseSum, eCaseOpt, eval_e2ePureOp,
        v, Ext.wk, Expr.eval, Env.get, hsq, CryptoVerification.E2E.Costed.smQenc, partyToBool, ↓reduceIte] at hFilt
      split_ifs at hFilt
      rcases hP : E2EPureOp.eval ℓ .parsePreKeyWire cIj with _ | parsed <;> rw [hP] at hFilt
      · simp only [Option.some.injEq] at hFilt; exact hIj true cIj le_rfl hFilt.symm
      · dsimp only at hFilt; split_ifs at hFilt; simp only [Option.some.injEq] at hFilt
        exact hIj true parsed.2.2 (parsePreKeyWire_len_le ℓ hP) hFilt.symm
  · simp only [filterSmQueryE, eLet, eCaseSum, v, Ext.wk, Expr.eval, Env.get, hsq,
      CryptoVerification.E2E.Costed.smQenc, Option.some.injEq] at hFilt
    exact ⟨.inr qCr, hFilt.symm, le_rfl⟩

/-! ### §4. Pure `liftE2EExpr` `qFree` & `extSmStepHaltedC` Stage-2 `compQFit` -/

private theorem qFree_modelRawTbl_liftE2EExpr_of_pure {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (EO ℓ MP) Γ t) (hp : ExprOps (fun o => Sum.isLeft o = true) e) :
    qFree (RT(ℓ, Pt, MP)) (liftE2EExpr (Pt := Pt) e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with p | _
      · dsimp only [liftE2EExpr]; rw [qFree_castExpr]
        have hNone : (RT(ℓ, Pt, MP) (liftE2EOp (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl p))).isSome = false := rfl
        dsimp only [qFree]; rw [hNone, Bool.not_false, Bool.true_and, qFree_castExpr]; exact ih hp.2
      · exact Bool.noConfusion hp.1
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih => simp only [liftE2EExpr, qFree, ih hp]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb => simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2, Bool.and_self]
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      simp only [liftE2EExpr, qFree, iha hp.1, ihb hp.2.1, ihc hp.2.2, Bool.and_self]

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_hdrEqE {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (h1E h2E : Expr (e2eOps ℓ P C K decT encT) Γ hdrT)
    (hh1 : ExprOps (fun o => Sum.isLeft o = true) h1E)
    (hh2 : ExprOps (fun o => Sum.isLeft o = true) h2E) :
    ExprOps (fun o => Sum.isLeft o = true) (hdrEqE h1E h2E) := by
  unfold hdrEqE optPu32EqE
  simp [e2ePureOp, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt, eLet, eCaseOpt, v,
    Ext.wk, ExprOps, hh1, hh2]

set_option linter.unusedSimpArgs false in
private theorem exprOps_isLeft_filterSmQueryE {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (dE imE : Expr (e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ eSmQT)
    (hd : ExprOps (fun o => Sum.isLeft o = true) dE)
    (him : ExprOps (fun o => Sum.isLeft o = true) imE)
    (hsq : ExprOps (fun o => Sum.isLeft o = true) sqE) :
    ExprOps (fun o => Sum.isLeft o = true) (filterSmQueryE (S := S) (Pt := Pt) dE imE sqE) := by
  unfold filterSmQueryE filterDeliverE filterInjectE
  simp [mkDeliverSmQE, mkInjectSmQE, imBobAccepted, miSid, miHdr, bhInitRegIdE,
    bhDrvSessionInitPrinE, optMapE, isSomeE, eLet, eCaseSum, eCaseOpt, v, Ext.wk, e2ePureOp,
    ExprOps, hd, him, hsq]
  exact ⟨exprOps_isLeft_hdrEqE _ _ trivial trivial, exprOps_isLeft_hdrEqE _ _ trivial trivial⟩

private theorem unlift_liftTy_val {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)}
    (v0 : (liftTy (Pt := Pt) a).denote) : ∃ v1 : a.denote, v0 = liftVal (Pt := Pt) v1 :=
  ⟨cast (liftTy_denote_eq (Pt := Pt) a) v0, eq_of_heq ((liftVal_heq _).trans (cast_heq _ v0)).symm⟩

section LiftCStage2Helpers
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w nIO : ℕ} {hw0 : 0 < w}
  {A : AnsPred (PI(ℓ, Pt, MP, w, hw0))}

private abbrev pA (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) :
    AnsPred (withOpQ (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)) :=
  fun g x y => A (.inl g) x y

private abbrev pQ (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w) :
    ∀ g : (withOpQ (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)).Tag,
      ((withOpQ (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)).dom g).denote → Prop :=
  fun g x => prefixStage2QDom ℓ Pt MP w nIO hw0 (.inl g) x

private abbrev liftCStage2 (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)} (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t) :=
  liftC (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _)
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)

private abbrev CQ (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)}
    (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t) (ρ : Env Γ) : Prop :=
  compQFit (pA MP w hw0 A) (pQ MP w nIO hw0) (liftCStage2 MP w hw0 c) ρ

local notation "CQ₀" => CQ MP w nIO hw0 A

private theorem pQ_inl (g₀ : _) (x : _) : pQ MP w nIO hw0 (.inl g₀) x :=
  fun _ h => (prefixQDom_inl_inl_elim MP w hw0 g₀ x h).elim

private theorem compQFit_liftPrefixC_iff {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)}
    (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t) (ρ : Env Γ) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0) (liftPrefixC MP w hw0 c) ρ ↔ CQ₀ c ρ :=
  compQFit_inlR_iff _ (e2eRest ℓ Pt (SessG ℓ)) A (prefixStage2QDom ℓ Pt MP w nIO hw0)
    (liftCStage2 MP w hw0 c) ρ

private theorem compQFit_liftCStage2_ite {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)}
    (b : Expr (AE ℓ MP) Γ .bool) (c d : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t) (ρ : Env Γ)
    (hc : CQ₀ c ρ) (hd : CQ₀ d ρ) : CQ₀ (.ite b c d) ρ := by
  dsimp only [CQ, liftCStage2, reSampC, liftC, Comp.wk1]
  by_cases hqf : qFree (RT(ℓ, Pt, MP)) b = true <;> simp only [hqf, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [compQFit]; split_ifs <;> assumption
  · refine ⟨compQFit_liftE _ _ _ _ _ _ pQ_inl b ρ, fun bv _ => ?_⟩
    cases bv
    · simp only [compQFit, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte]
      exact (compQFit_wk1 (a := .bool) _ _ _ false ρ).2 hd
    · simp only [compQFit, Expr.eval, Env.get, ↓reduceIte]
      exact (compQFit_wk1 (a := .bool) _ _ _ true ρ).2 hc

private theorem compQFit_liftCStage2_caseSum {Γ : List (ATy(ℓ, Pt))} {a b t : ATy(ℓ, Pt)}
    (e : Expr (AE ℓ MP) Γ (.sum a b)) (hqf : qFree (RT(ℓ, Pt, MP)) e = true)
    (l : Comp (AE ℓ MP) (SI(ℓ, Pt)) (a :: Γ) t) (r : Comp (AE ℓ MP) (SI(ℓ, Pt)) (b :: Γ) t)
    (ρ : Env Γ) {v0 : a.denote ⊕ b.denote} (hEv : e.eval ρ = v0)
    (hv : Sum.elim (fun x => CQ₀ l (.cons x ρ)) (fun y => CQ₀ r (.cons y ρ)) v0) :
    CQ₀ (.caseSum e l r) ρ := by
  dsimp only [CQ, liftCStage2, reSampC, liftC]; simp only [hqf, ↓reduceIte]
  dsimp only [compQFit]; rw [hEv]; cases v0 <;> exact hv

private theorem compQFit_liftCStage2_qRet {Γ : List (ATy(ℓ, Pt))} {t : ATy(ℓ, Pt)}
    (gS : (SI(ℓ, Pt)).Tag) (eRet : Expr (AE ℓ MP) ((SI(ℓ, Pt)).cod gS :: (SI(ℓ, Pt)).dom gS :: Γ) t)
    (x : ((SI(ℓ, Pt)).dom gS).denote) (ρ : Env Γ)
    (hlen : (bEnc (e2eSessionToQ ℓ Pt gS x)).length ≤ nIO) :
    CQ₀ (.bind (.query gS (.var .zero)) (.ret eRet)) (.cons x ρ) :=
  ⟨prefixStage2QDom_inl_inr_inr MP w nIO hw0 gS x hlen,
    fun _ _ => compQFit_liftE _ _ _ _ _ _ pQ_inl eRet _⟩

private theorem compQFit_forwardExtSmC {Γ : List (ETy(ℓ))}
    (sqE : Expr (EO ℓ MP) Γ eSmQT) (hqf : qFree (RT(ℓ, Pt, MP)) (liftE2EExpr (Pt := Pt) sqE) = true)
    (ρ₀ : Env Γ) {sq' : (SessG ℓ).Domain} (hsq' : sqE.eval ρ₀ = eSmQenc sq')
    (hLen : (bEnc sq').length ≤ nIO) :
    CQ₀ (liftSessionComp (Pt := Pt) (forwardExtSmC sqE)) (liftEnv (Pt := Pt) ρ₀) := by
  have hEv : (liftE2EExpr (Pt := Pt) sqE).eval (liftEnv (Pt := Pt) ρ₀) =
      liftVal (Pt := Pt) (eSmQenc sq') := (liftE2EExpr_eval sqE ρ₀).trans (congrArg _ hsq')
  unfold forwardExtSmC
  dsimp only [caseSumV, bindV, v, Ext.wk, liftSessionComp, castComp, castExpr, liftSessionTag]
  have cs := fun {Γ a b t} e hq l r ρ {v0} hE hv =>
    compQFit_liftCStage2_caseSum (MP := MP) (w := w) (nIO := nIO) (hw0 := hw0) (A := A) (Γ := Γ) (a := a) (b := b) (t := t) e hq l r ρ (v0 := v0) hE hv
  have qr := fun {Γ t} gS eRet x ρ hl =>
    compQFit_liftCStage2_qRet (MP := MP) (w := w) (nIO := nIO) (hw0 := hw0) (A := A) (Γ := Γ) (t := t) gS eRet x ρ hl
  rcases sq' with (((⟨p, _, r⟩ | ⟨p, _, _, r⟩) | ⟨p, _⟩) | ⟨p, _⟩) | p
  · exact cs _ hqf _ _ _ hEv (qr .tr _ _ _ (by cases p <;> cases r <;> exact hLen))
  · exact cs _ hqf _ _ _ hEv (cs _ rfl _ _ _ rfl (qr .ch _ _ _ (by cases p <;> cases r <;> exact hLen)))
  · exact cs _ hqf _ _ _ hEv (cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl (qr .dl _ _ _ (by cases p <;> exact hLen))))
  · exact cs _ hqf _ _ _ hEv (cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl
      (qr .ij _ _ _ (by cases p <;> exact hLen)))))
  · exact cs _ hqf _ _ _ hEv (cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl
      (qr .cr _ _ _ (by cases p <;> exact hLen)))))

/-- Opaque `e2eSig ℓ`-level `compQFit` wrapper preventing `@[reducible] liftTy` unfolding. -/
private def SessQFit (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) {Γ : List (ETy(ℓ))} {t : ETy(ℓ)}
    (c : Comp (EO ℓ MP) (eSessI(ℓ)) Γ t) (ρ : Env Γ) : Prop :=
  CQ MP w nIO hw0 A (liftSessionComp (Pt := Pt) c) (liftEnv (Pt := Pt) ρ)

local notation "SQ₀" => SessQFit MP w nIO hw0 A

private theorem sessQFit_ret {Γ : List (ETy(ℓ))} {t : ETy(ℓ)} {e : Expr (EO ℓ MP) Γ t} {ρ : Env Γ} :
    SQ₀ (.ret e) ρ :=
  compQFit_liftE _ _ _ _ _ _ pQ_inl (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ)

private theorem sessQFit_bind_ret_pure {Γ : List (ETy(ℓ))} {a t : ETy(ℓ)}
    {e : Expr (EO ℓ MP) Γ a} {k : Comp (EO ℓ MP) (eSessI(ℓ)) (a :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps IsL e) (hk : SQ₀ k (.cons (e.eval ρ) ρ)) : SQ₀ (.bind (.ret e) k) ρ := by
  unfold SessQFit at hk ⊢
  change compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
    (.bind (liftE _ _ _ _ (liftE2EExpr (Pt := Pt) e))
      (liftCStage2 MP w hw0 (liftSessionComp (Pt := Pt) k)))
    (liftEnv (Pt := Pt) ρ)
  rw [liftE_of_qFree _ _ _ _ _ (qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp)]
  dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v0 hv => ?_⟩; cases mem_gsupp_pure hv; rw [liftE2EExpr_eval]; exact hk

private theorem sessQFit_ite {Γ : List (ETy(ℓ))} {t : ETy(ℓ)} {b : Expr (EO ℓ MP) Γ .bool}
    {c d : Comp (EO ℓ MP) (eSessI(ℓ)) Γ t} {ρ : Env Γ} (hc : SQ₀ c ρ) (hd : SQ₀ d ρ) :
    SQ₀ (.ite b c d) ρ :=
  compQFit_liftCStage2_ite (liftE2EExpr (Pt := Pt) b)
    (liftSessionComp (Pt := Pt) c) (liftSessionComp (Pt := Pt) d) (liftEnv (Pt := Pt) ρ) hc hd

private theorem sessQFit_caseOpt_any {Γ : List (ETy(ℓ))} {u t : ETy(ℓ)}
    {e : Expr (EO ℓ MP) Γ (.opt u)} {n : Comp (EO ℓ MP) (eSessI(ℓ)) Γ t}
    {s : Comp (EO ℓ MP) (eSessI(ℓ)) (u :: Γ) t} {ρ : Env Γ}
    (hn : SQ₀ n ρ) (hs : ∀ x : u.denote, SQ₀ s (.cons x ρ)) : SQ₀ (.caseOpt e n s) ρ := by
  unfold SessQFit at hn hs ⊢
  dsimp only [CQ, liftSessionComp, liftCStage2, reSampC, liftC, Comp.wk1]
  by_cases hqf : qFree (RT(ℓ, Pt, MP)) (liftE2EExpr (Pt := Pt) e) = true
  · simp only [hqf, ↓reduceIte]; dsimp only [compQFit]
    cases (liftE2EExpr (Pt := Pt) e).eval (liftEnv (Pt := Pt) ρ) with
    | none => exact hn
    | some vL => obtain ⟨v0, rfl⟩ := unlift_liftTy_val vL; exact hs v0
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨compQFit_liftE _ _ _ _ _ _ pQ_inl _ _, fun ev _ => ?_⟩
    dsimp only [compQFit, Expr.eval, Env.get]; cases ev with
    | none => exact (compQFit_wk1 _ _ _ _ _).2 hn
    | some vL => obtain ⟨v0, rfl⟩ := unlift_liftTy_val vL; exact (compQFit_lift1_wk1 _ _ _ _ _ _).2 (hs v0)

private theorem sessQFit_caseOpt_pure {Γ : List (ETy(ℓ))} {u t : ETy(ℓ)}
    {e : Expr (EO ℓ MP) Γ (.opt u)} {n : Comp (EO ℓ MP) (eSessI(ℓ)) Γ t}
    {s : Comp (EO ℓ MP) (eSessI(ℓ)) (u :: Γ) t} {ρ : Env Γ}
    (hp : ExprOps IsL e) (hn : SQ₀ n ρ) (hs : ∀ x : u.denote, e.eval ρ = some x → SQ₀ s (.cons x ρ)) :
    SQ₀ (.caseOpt e n s) ρ := by
  unfold SessQFit at hn hs ⊢
  dsimp only [CQ, liftSessionComp, liftCStage2, reSampC, liftC]
  simp only [qFree_modelRawTbl_liftE2EExpr_of_pure MP e hp, ↓reduceIte]
  dsimp only [compQFit]; rw [liftE2EExpr_eval]
  rcases hEv0 : e.eval ρ with _ | x0
  · exact hn
  · exact hs x0 hEv0

private theorem sessQFit_bind_forwardExtSmC {Γ : List (ETy(ℓ))} {t : ETy(ℓ)}
    (sqE : Expr (EO ℓ MP) Γ eSmQT) (e : Expr (EO ℓ MP) (_ :: Γ) t) (hp : ExprOps IsL sqE)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain} (hsq : sqE.eval ρ = eSmQenc sq)
    (hLen : (bEnc sq).length ≤ nIO) : SQ₀ (.bind (forwardExtSmC sqE) (.ret e)) ρ :=
  ⟨compQFit_forwardExtSmC sqE (qFree_modelRawTbl_liftE2EExpr_of_pure MP sqE hp) ρ hsq hLen,
    fun _ _ => compQFit_liftE _ _ _ _ _ _ pQ_inl (liftE2EExpr (Pt := Pt) e) _⟩

private theorem compQFit_lift1Comp_pure {Γ : List (ATy(ℓ, Pt))} {a b : ETy(ℓ)}
    (xE : Expr (AE ℓ MP) Γ (liftTy (Pt := Pt) a)) (hqf : qFree (RT(ℓ, Pt, MP)) xE = true)
    (c : Comp (EO ℓ MP) (eSessI(ℓ)) [a] b) (ρ : Env Γ) {x0 : a.denote}
    (hx0 : xE.eval ρ = liftVal (Pt := Pt) x0) (hc : SQ₀ c (.cons x0 .nil)) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (lift1Comp (Pt := Pt) xE c)) ρ := by
  rw [compQFit_liftPrefixC_iff]; unfold SessQFit at hc; unfold lift1Comp
  change compQFit (pA MP w hw0 A) (pQ MP w nIO hw0)
    (.bind (liftE _ _ _ _ xE) (liftCStage2 MP w hw0 (wk1Comp (liftSessionComp (Pt := Pt) c)))) ρ
  rw [liftE_of_qFree _ _ _ _ _ hqf]; dsimp only [compQFit, wireEval, Comp.eval]
  refine ⟨trivial, fun v0 hv => ?_⟩; cases mem_gsupp_pure hv; rw [hx0]
  let f := e2eSessionReSampFn ℓ Pt w hw0; let cL := liftSessionComp (Pt := Pt) c
  have hLiftRen :
      liftCStage2 MP w hw0 (Comp.renameM (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) cL) =
      Comp.renameM (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) (liftCStage2 MP w hw0 cL) :=
    (congrArg (liftC (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _))
      (reSampC_renameM f cL (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v))).trans
      (liftC_renameM (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _) (reSampC f cL)
        (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v))
  unfold wk1Comp; rw [renComp_eq_renameM wk1Ren, hLiftRen]
  exact (compQFit_renameM_iff (pA MP w hw0 A) (pQ MP w nIO hw0) (fun ⦃_⦄ v => wk1Ren (Γ := Γ) v) _
    (fun _ v => by cases v with | zero => rfl | succ w => nomatch w)).2 hc

end LiftCStage2Helpers

attribute [local irreducible] SessQFit

private theorem sessQFit_extSmStepC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (qStart nCorr nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr (EO ℓ MP) Γ .nat) (σE : Expr (EO ℓ MP) Γ (e2eDrvStateTy S ℓ))
    (sqE : Expr (EO ℓ MP) Γ eSmQT)
    (hk : ExprOps (fun o => Sum.isLeft o = true) kE)
    (hσ : ExprOps (fun o => Sum.isLeft o = true) σE)
    (hsqp : ExprOps (fun o => Sum.isLeft o = true) sqE)
    (ρ : Env Γ) {sq : (SessG ℓ).Domain} (hsq : sqE.eval ρ = eSmQenc sq)
    (hLen : (bEnc sq).length ≤ nIO) :
    SessQFit MP w nIO hw0 A (extSmStepC qStart nCorr nPrins kE σE sqE) ρ := by
  refine sessQFit_bind_ret_pure ⟨hk, hσ, hsqp⟩
    (sessQFit_ite sessQFit_ret (sessQFit_caseOpt_any sessQFit_ret fun d0 =>
      sessQFit_caseOpt_any sessQFit_ret fun im0 =>
        sessQFit_ite sessQFit_ret (sessQFit_caseOpt_pure
          (exprOps_isLeft_filterSmQueryE _ _ _ trivial trivial trivial) sessQFit_ret
          fun qVal0 hFilt0 => ?_)))
  have hsq2 : (Expr.snd (O := EO ℓ MP) (.snd (.var (.succ (.succ .zero))))).eval
      (.cons im0 (.cons d0 (.cons ((Expr.pair kE (.pair σE sqE)).eval ρ) ρ))) = eSmQenc sq := hsq
  obtain ⟨sq', hsq'Eq, hsq'Len⟩ := filterSmQueryE_some_len_le
    (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))) _ hsq2 hFilt0
  exact sessQFit_bind_forwardExtSmC (.var .zero) _ (by dsimp [ExprOps]) _ hsq'Eq (hsq'Len.trans hLen)

private theorem compQFit_extSmStepHaltedC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (b₀ : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (kE : Expr (AE ℓ MP) Γ .nat)
    (σE : Expr (AE ℓ MP) Γ (drvTy S ℓ Pt)) (sqE : Expr (AE ℓ MP) Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (hqfArg : qFree (RT(ℓ, Pt, MP)) (.pair kE (.pair σE sqE)) = true) (ρ : Env Γ)
    {sq : (SessG ℓ).Domain} (hsq : sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq)
    (hLen : (bEnc sq).length ≤ nIO) :
    compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
      (liftPrefixC MP w hw0 (extSmStepHaltedC b₀ qStart kE σE sqE)) ρ := by
  obtain ⟨σ0, hσ0⟩ := unlift_liftTy_val (a := e2eDrvStateTy S ℓ) (σE.eval ρ)
  have hvEq : (Expr.pair kE (.pair σE sqE)).eval ρ =
      liftVal (Pt := Pt) (t := .prod .nat (.prod (e2eDrvStateTy S ℓ) eSmQT))
        (kE.eval ρ, (σ0, eSmQenc sq)) := by
    dsimp only [Expr.eval]; rw [hσ0, hsq, ← liftVal_smQenc_eq (Pt := Pt) sq]; rfl
  exact compQFit_lift1Comp_pure (a := .prod .nat (.prod (e2eDrvStateTy S ℓ) eSmQT))
    (.pair kE (.pair σE sqE)) hqfArg _ ρ hvEq
    (sessQFit_extSmStepC MP w nIO hw0 A qStart b₀.q_total b₀.q_total
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
      (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps]) (by dsimp [Expr.v0, ExprOps])
      _ rfl hLen)

/-! ### §5. Reduction-Level Stage-1 & Stage-2 `compQFit` Theorems -/

private theorem compQFit_double_unInl {S₀ : Sig} {O₁ O₂ O₃ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum (Ops.sum O₁ O₂) O₃) I Γ t)
    (h₁ : CompOps IsInlOp c) (h₂ : CompOps IsInlOp (compUnInl c h₁)) (ρ : Env Γ)
    (h : compQFit A Q c ρ) :
    compQFit A Q (compUnInl (compUnInl c h₁) h₂) ρ :=
  (compQFit_compUnInl A Q _ h₂ ρ).2 ((compQFit_compUnInl A Q c h₁ ρ).2 h)

local notation "PRed2(" S ", " ℓ ", " Pt ", " MP ", " w ", " hw0 ")" =>
  TwoStageCostedReduction (aPO(ℓ, Pt)) (PI(ℓ, Pt, MP, w, hw0)) (BhG S ℓ) (CdS(S, ℓ, Pt, w))
    Ty.unit Ty.unit Ty.bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) Ty.bool Ty.bool

/-- `For`-style Stage-1 `compQFit` predicate keeping `haltedPurePrefixRed2Guarded` out of `∀` binders. -/
@[expose] def PrefixStage1CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (R : PRed2(S, ℓ, Pt, MP, w, hw0)) : Prop :=
  let Cd := CdS(S, ℓ, Pt, w); let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
  compQFit A Q_dom₁ R.init (.cons () .nil) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote),
    compQFit A Q_dom₁ R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut : Bool), compQFit A Q_dom₁ R.chDone (.cons s (.cons bOut .nil)))

/-- `For`-style Stage-2 `compQFit` predicate keeping `haltedPurePrefixRed2Guarded` out of `∀` binders. -/
@[expose] def PrefixStage2CompQFitFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (R : PRed2(S, ℓ, Pt, MP, w, hw0)) : Prop :=
  let Cd := CdS(S, ℓ, Pt, w); let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
  (∀ (s : R.σ.denote) (pv : R.π.denote) (y : Bool),
    compQFit A Q_dom₂ R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ (t : (BhG S ℓ).Domain) (s : R.σ.denote), (bEnc t).length ≤ nIO →
    compQFit A Q_dom₂ R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
  (∀ (s : R.σ.denote) (bOut y : Bool),
    compQFit A Q_dom₂ R.finish (.cons s (.cons bOut (.cons y .nil))))

private def prefixSubsP {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let s := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { s with
    promoteSlotKC := fun _ {_} => s.promoteSlotKC nInst
    promoteSlotKCost := fun _ => s.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => s.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} => s.promoteSlotKC_cost nInst
    promoteSlotKC_size := fun _ {_} => s.promoteSlotKC_size nInst
    promoteSlotKC_queries := fun _ {_} => s.promoteSlotKC_queries nInst }

/-- Parametric Stage-2 `compQFit` proof over opaque `subs : HaltedPrefixSubprograms ...`. -/
private theorem compQFit_prefixRedHalted_stage2 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ)
    (hExt : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (kE : Expr (AE ℓ MP) Γ .nat)
      (σE : Expr (AE ℓ MP) Γ subs.drvTy) (sqE : Expr (AE ℓ MP) Γ (smQT (ℓ := ℓ) (Pt := Pt))),
      qFree (RT(ℓ, Pt, MP)) (.pair kE (.pair σE sqE)) = true →
      ∀ (ρ : Env Γ) (sq : (SessG ℓ).Domain), sqE.eval ρ = smQenc (ℓ := ℓ) (Pt := Pt) sq →
      (bEnc sq).length ≤ nIO →
      compQFit A (prefixStage2QDom ℓ Pt MP w nIO hw0)
        (liftPrefixC MP w hw0 (subs.extSmStepC b_on qStart kE σE sqE)) ρ) :
    PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A
      (liftPureRed2 MP (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (prefixRedHalted subs b_on qStart qInst qep k0)))) := by
  let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO hw0
  have hQ0 : ∀ {Γ t} (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → ∀ ρ, compQFit A Q_dom₂ (liftPrefixC MP w hw0 c) ρ :=
    fun c hq ρ => compQFit_liftPrefixC_of_queries_zero MP w hw0 A Q_dom₂
      (fun g₀ x _ h => (prefixQDom_inl_inl_elim MP w hw0 g₀ x h).elim) c hq ρ
  refine ⟨fun s pv y => compQFit_double_unInl A Q_dom₂ _ _ _ _ (hQ0 _ rfl _),
    fun t s ht => compQFit_double_unInl A Q_dom₂ _ _ _ _ ?_,
    fun s bOut y => compQFit_double_unInl A Q_dom₂ _ _ _ _
      (hQ0 _ (subs.finishPrefixC_queries b_on qStart (.fst .v0) .v1 .v2 (fun _ => 1)) _)⟩
  let s0 : (drvHaltedTy subs).denote := s
  change compQFit A Q_dom₂
    (liftPrefixC MP w hw0 (prefixHandlePostHalted subs b_on qStart qInst qep k0))
    (.cons s0 (.cons (CdS(S, ℓ, Pt, w).qenc t) .nil))
  rw [compQFit_liftPrefixC_iff]; unfold prefixHandlePostHalted
  have hRet := fun {Γ t} (e : Expr (AE ℓ MP) Γ t) ρ =>
    compQFit_liftE (SIR(ℓ, Pt, w, hw0)) (mE(ℓ, Pt)) (RT(ℓ, Pt, MP)) (noStbl _) (pA MP w hw0 A) (pQ MP w nIO hw0)
      (pQ_inl (MP := MP) (w := w) (nIO := nIO) (hw0 := hw0)) e ρ
  have cs := fun {Γ a b t} e hq l r ρ {v0} hE hv =>
    compQFit_liftCStage2_caseSum (MP := MP) (w := w) (nIO := nIO) (hw0 := hw0) (A := A) (Γ := Γ) (a := a) (b := b) (t := t) e hq l r ρ (v0 := v0) hE hv
  have hL := fun {Γ t} (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t) hq ρ => (compQFit_liftPrefixC_iff c ρ).1 (hQ0 c hq ρ)
  rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · exact cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl (hL _ (prefixKiStepHaltedC_queries subs b_on _ _ (fun _ => 1)) _))
  · exact cs _ rfl _ _ _ rfl (cs _ rfl _ _ _ rfl
      ⟨hL _ (subs.localStartHaltedC_queries b_on qStart false _ _ (fun _ => 1)) _, fun _ _ => hRet _ _⟩)
  · exact cs _ rfl _ _ _ rfl (compQFit_liftCStage2_ite _ _ _ _
      ⟨(compQFit_liftPrefixC_iff _ _).1
          (hExt (.nat k0) (.fst .v1) (.snd .v0) rfl _ sq rfl ((encode_sess_le_bh i sq).trans ht)),
        fun _ _ => hRet _ _⟩
      ⟨hL _ (subs.haltedStepLocalSmC_queries b_on qStart qInst qep _ _ _ (fun _ => 1)) _, fun _ _ => hRet _ _⟩)

/-- Every Stage-2 phase of `Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixStage2QDom ...)`. -/
theorem haltedPrefix_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (A : AnsPred (PI(ℓ, Pt, MP, w, hwPos hWin))) :
    let nIO := sessionIOBound ℓ qep n
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := CdS(S, ℓ, Pt, w)
    let Q_dom₂ := prefixStage2QDom ℓ Pt MP w nIO (hwPos hWin)
    (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (y : Bool),
      compQFit A Q_dom₂ Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote), (bEnc t).length ≤ nIO →
      compQFit A Q_dom₂ Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut y : Bool),
      compQFit A Q_dom₂ Rp.finish (.cons s (.cons bOut (.cons y .nil)))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  exact compQFit_prefixRedHalted_stage2 MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
    (prefixSubsP S ℓ MP b qStart) b_on qStart qInst qep (min k nInst)
    (fun kE σE sqE hqfArg ρ sq hsq hLen =>
      compQFit_extSmStepHaltedC MP w (sessionIOBound ℓ qep n) (hwPos hWin) A b_on nInst
        kE σE sqE hqfArg ρ hsq hLen)

private theorem compQFit_prefixRedHalted_stage1 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ) :
    PrefixStage1CompQFitFor S ℓ MP w hw0 A
      (liftPureRed2 MP (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (prefixRedHalted subs b_on qStart qInst qep k0)))) := by
  let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w hw0
  have hQ0 : ∀ {Γ t} (c : Comp (AE ℓ MP) (SI(ℓ, Pt)) Γ t),
      c.queries (fun _ => 1) (fun _ => 0) = 0 → ∀ ρ, compQFit A Q_dom₁ (liftPrefixC MP w hw0 c) ρ :=
    fun c hq ρ => compQFit_liftPrefixC_of_queries_zero MP w hw0 A Q_dom₁
      (fun g₀ x _ h => (prefixQDom_inl_inl_elim MP w hw0 g₀ x h).elim) c hq ρ
  exact ⟨compQFit_double_unInl A Q_dom₁ _ _ _ _ (hQ0 _ rfl _),
    fun t s => compQFit_double_unInl A Q_dom₁ _ _ _ _
      (hQ0 _ (prefixHandlePreHalted_queries subs b_on qStart qInst qep k0 (fun _ => 1)) _),
    fun s bOut => compQFit_double_unInl A Q_dom₁ _ _ _ _ (hQ0 _ rfl _)⟩

/-- Every Stage-1 phase of `Rp = haltedPurePrefixRed2Sat` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefix_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (A : AnsPred (PI(ℓ, Pt, MP, w, hwPos hWin))) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := CdS(S, ℓ, Pt, w)
    let Q_dom₁ := prefixNoSessQDom ℓ Pt MP w (hwPos hWin)
    compQFit A Q_dom₁ Rp.init (.cons () .nil) ∧
    (∀ (t : (BhG S ℓ).Domain) (s : Rp.σ.denote),
      compQFit A Q_dom₁ Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ (s : Rp.σ.denote) (bOut : Bool),
      compQFit A Q_dom₁ Rp.chDone (.cons s (.cons bOut .nil))) := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  exact compQFit_prefixRedHalted_stage1 MP w (hwPos hWin) A (prefixSubsP S ℓ MP b qStart)
    b_on qStart qInst qep (min k nInst)

private theorem compQFit_guard_stage1 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (Rp : PRed2(S, ℓ, Pt, MP, w, hw0))
    (h : PrefixStage1CompQFitFor S ℓ MP w hw0 A Rp) :
    PrefixStage1CompQFitFor S ℓ MP w hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]; split; exact h.2.1 t s; trivial

private theorem compQFit_guard_stage2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hw0))) (Rp : PRed2(S, ℓ, Pt, MP, w, hw0))
    (h : PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A Rp) :
    PrefixStage2CompQFitFor S ℓ MP w nIO hw0 A (guardPurePrefixRed2 S ℓ w Rp) := by
  refine ⟨h.1, fun t s ht => ?_, h.2.2⟩
  dsimp only [guardPurePrefixRed2, compQFit]; split; exact h.2.1 t s ht; trivial

/-- Every Stage-1 phase of `haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixNoSessQDom ...)`. -/
theorem haltedPrefixGuarded_stage1_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hwPos hWin))) :
    PrefixStage1CompQFitFor S ℓ MP w (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guard_stage1 S ℓ MP w (hwPos hWin) A _
    (haltedPrefix_stage1_compQFit S ℓ MP qep w hWin b qStart qDR qInst k A)

/-- Every Stage-2 phase of `haltedPurePrefixRed2Guarded` satisfies `compQFit A (prefixStage2QDom ...)`. -/
theorem haltedPrefixGuarded_stage2_compQFit {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (PI(ℓ, Pt, MP, w, hwPos hWin))) :
    PrefixStage2CompQFitFor S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) :=
  compQFit_guard_stage2 S ℓ MP w (sessionIOBound ℓ qep n) (hwPos hWin) A _
    (haltedPrefix_stage2_compQFit S ℓ MP qep w n hWin b qStart qDR qInst k A)

end CompQFitStage2

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
