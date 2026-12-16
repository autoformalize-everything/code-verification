/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Session.LiftCompileJ

/-!
# Guarded 2-Stage Prefix Reduction Query-Bound Preservation (`HaltedPrefixGuardedQb`, #67)

Untrusted, proofs only (`Computational/Proofs/`). `modelCls` (`![0, c]` / `![qTot, c]`) and
per-instance `SessG` (`qs k`) `IsQueryBoundP` preservation for `haltedPurePrefixRed2Guarded`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty
  atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT runFuel
  sidT sidV smQT smQenc)
open CryptoVerification.E2E (bhClassifyTarget bhClassifyTargetOnly bhE2ECostBudgetMin
  e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelCls)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_queries_le prefixHandlePreHalted prefixKiStepHaltedC
  prefixKiStepHaltedC_queries prefixRedHalted)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl
  RestQ SampQTbl TEmbed guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampI reSampR2
  totalCost_reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface red2Ops_isPure_liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl compUnInl_eval
  compUnInl_queries pureifyRed2)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig liftRed2_stage1_queries_wOp_le_totalCost liftRed2_stage1_queries_wOrig
  liftRed2_stage2_queries_wOp_le_totalCost liftRed2_stage2_queries_wOrig_le_totalQueries wOp wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE)

section GuardedQueryBoundsAndSim

namespace Internal

theorem isQueryBoundP_single_query {ι : Type} {spec₀ : OracleSpec ι}
    (P : ι → Prop) [DecidablePred P] (q : ι) (n : ℕ) (h : P q → 0 < n) :
    IsQueryBoundP (OracleSpec.query (spec := spec₀) q : OracleComp spec₀ (spec₀.Range q)) P n :=
  (isQueryBoundP_query_iff (spec := spec₀) P q n).2 h

theorem isQueryBoundP_simulateQ_of_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Prop) [DecidablePred P₂]
    (hImpl0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) P₂ 0)
    (hImpl1 : ∀ q, P₁ q → IsQueryBoundP (impl q) P₂ 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ}
    (hX : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) P₂ m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => simp only [simulateQ_pure]; exact (isQueryBoundP_pure P₂ a 0).mono (Nat.zero_le m)
  | query_bind q kX ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    by_cases hq : P₁ q
    · have := hX.1.resolve_left (not_not.mpr hq)
      exact (isQueryBoundP_bind (hImpl1 q hq) fun u _ => ih u (by simpa [hq] using hX.2 u)).mono (by omega)
    · exact (isQueryBoundP_bind (hImpl0 q hq) fun u _ => ih u (by simpa [hq] using hX.2 u)).mono (by omega)

@[expose] def haltedClampedSubs {Pt SessH : Type} {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) (subs0 : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH) :
    HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH :=
  { subs0 with
    promoteSlotKC := fun _ {_} => subs0.promoteSlotKC nInst
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} => subs0.promoteSlotKC_cost nInst
    promoteSlotKC_size := fun _ {_} => subs0.promoteSlotKC_size nInst
    promoteSlotKC_queries := fun _ {_} => subs0.promoteSlotKC_queries nInst }

theorem of_ite_eq {α : Type} {P : Prop} [inst : Decidable P] {a b c : α} {R : Prop}
    (h : (if P then a else b) = c) (h1 : a = c → R) (h2 : b = c → R) : R := by
  cases inst with | isFalse _ => exact h2 h | isTrue _ => exact h1 h

theorem of_ite_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {b : Ty S₀}
    {cE : Expr O Γ .bool} {tE eE : Expr O Γ b} {ρ : Env Γ} {c : b.denote} {R : Prop}
    (h : (Expr.ite cE tE eE).eval ρ = c)
    (h1 : tE.eval ρ = c → R) (h2 : eE.eval ρ = c → R) : R := of_ite_eq h h1 h2

theorem of_caseOpt_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {optE : Expr O Γ (.opt a)} {nE : Expr O Γ b} {sE : Expr O (a :: Γ) b} {ρ : Env Γ}
    {c : b.denote} {R : Prop}
    (h : (Expr.caseOpt optE nE sE).eval ρ = c)
    (h1 : nE.eval ρ = c → R) (h2 : ∀ x, sE.eval (.cons x ρ) = c → R) : R := by
  dsimp only [Expr.eval] at h; generalize optE.eval ρ = o at h
  cases o with | none => exact h1 h | some x => exact h2 x h

theorem of_mem_support_ite {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : Prop} [inst : Decidable P] {a b : OracleComp T α} {v : α} {R : Prop}
    (hv : v ∈ support (if P then a else b))
    (h1 : v ∈ support a → R) (h2 : v ∈ support b → R) : R := by
  cases inst with | isFalse _ => exact h2 hv | isTrue _ => exact h1 hv

theorem of_mem_support_ite_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {b : Ty S₀}
    {cE : Expr O Γ .bool} {tC eC : Comp O I₀ Γ b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.ite cE tC eC).eval ρ))
    (h1 : v ∈ support (tC.eval ρ) → R) (h2 : v ∈ support (eC.eval ρ) → R) : R :=
  of_mem_support_ite hv h1 h2

theorem of_mem_support_caseOpt_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {optE : Expr O Γ (.opt a)} {nC : Comp O I₀ Γ b} {sC : Comp O I₀ (a :: Γ) b} {ρ : Env Γ}
    {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.caseOpt optE nC sC).eval ρ))
    (h1 : v ∈ support (nC.eval ρ) → R)
    (h2 : ∀ x, v ∈ support (sC.eval (.cons x ρ)) → R) : R := by
  dsimp only [Comp.eval] at hv; generalize optE.eval ρ = o at hv
  cases o with | none => exact h1 hv | some x => exact h2 x hv

theorem of_mem_support_ret_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {b : Ty S₀}
    {e : Expr O Γ b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.ret (I := I₀) e).eval ρ))
    (h : v = e.eval ρ → R) : R := by
  change v ∈ support (pure (e.eval ρ)) at hv; rw [support_pure, Set.mem_singleton_iff] at hv; exact h hv

theorem of_mem_support_ret_bind_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {e : Expr O Γ a} {k : Comp O I₀ (a :: Γ) b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.bind (I := I₀) (.ret e) k).eval ρ))
    (h : v ∈ support (k.eval (.cons (e.eval ρ) ρ)) → R) : R := by
  change v ∈ support (pure (e.eval ρ) >>= fun x => k.eval (.cons x ρ)) at hv
  rw [pure_bind] at hv; exact h hv

theorem of_mem_support_bind_eval {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {c : Comp O I₀ Γ a} {k : Comp O I₀ (a :: Γ) b} {ρ : Env Γ} {v : b.denote} {R : Prop}
    (hv : v ∈ support ((Comp.bind c k).eval ρ))
    (h : ∀ x ∈ support (c.eval ρ), v ∈ support (k.eval (.cons x ρ)) → R) : R := by
  change v ∈ support (c.eval ρ >>= fun x => k.eval (.cons x ρ)) at hv
  rw [mem_support_bind_iff] at hv; obtain ⟨x, hx, hv⟩ := hv; exact h x hx hv

end Internal

open Internal

private theorem isQueryBoundP_false_zero {ι₀ : Type} {spec₀ : OracleSpec ι₀} {α : Type}
    (X : OracleComp spec₀ α) : X.IsQueryBoundP (fun _ => False) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih => rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun u => by simp [ih u]⟩

private theorem comp_inlR_queries {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I₁ : Iface S₀ T₁) (Rest : RestQ S₀ T₁) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c0 : Comp O I₁ Γ t) (wBase : I₁.Tag → ℕ) (wRest : Rest.R → ℕ) :
    (Comp.inlR I₁ Rest c0).queries (Sum.elim wBase wRest) (fun _ => 0) =
      c0.queries wBase (fun _ => 0) := by
  induction c0 <;> simp_all [Comp.inlR, Comp.queries]

private theorem fwdU_prefixLift_qb0 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (j : Fin 2) (n : ℕ) :
    ((prefixLiftIface ℓ Pt MP w hw0).fwdU n).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) 0 := by
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  fin_cases j
  · exact fwdU_withOpQ_isQueryBoundP_zero (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
      (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true)
      (fun m' => IsQueryBoundP.of_imp
        (fun i hi => by cases i <;> simp [modelE, TEmbed.mid, modelCls, wQ] at hi ⊢)
        (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 m')) n
  · exact fwdU_withOpQ_isQueryBoundP_zero (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
      (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true)
      (fun m' => IsQueryBoundP.of_imp (fun i hi => by cases i <;> cases hi)
        (isQueryBoundP_false_zero (I.fwdU m'))) n

private theorem guardPure_liftPureRed2_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hq1 : R_orig.init.queries (fun _ => 1) (fun _ => 0) +
      R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (hq2 : R_orig.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot)
    (hc : R_orig.totalCost qTot ≤ c) :
    let Rp' := guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    (∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  intro Rp'
  let f := e2eSessionReSampFn ℓ Pt w hw0
  let I := reSampI (e2eSessionTargetIface ℓ Pt) f
  let Emb := modelE ℓ Pt (SessG ℓ)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  let R_sat := withCodec2Sat w (reSampR2 f R_orig)
  let R_lift0 := liftRed2 I Emb tbl (noStbl I) R_sat
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hq1' : R_sat.init.queries (fun _ => 1) (fun _ => 0) +
      qTot * R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_sat.chDone.queries (fun _ => 1) (fun _ => 0) ≤ 0 := by
    have h1 : R_sat.init.queries (fun _ => 1) (fun _ => 0) = R_orig.init.queries (fun _ => 1) (fun _ => 0) :=
      queries_reSampC f (fun _ => 1) (fun _ => 0) R_orig.init
    have h2 : R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) = R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) :=
      queries_reSampC f (fun _ => 1) (fun _ => 0) R_orig.handlePre
    have h3 : R_sat.chDone.queries (fun _ => 1) (fun _ => 0) = R_orig.chDone.queries (fun _ => 1) (fun _ => 0) :=
      queries_reSampC f (fun _ => 1) (fun _ => 0) R_orig.chDone
    rw [h1, h2, h3]; have h20 : R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
    rw [h20, Nat.mul_zero]; omega
  have hq2' : R_sat.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot :=
    (totalQueries_reSampR2 _ R_orig (fun _ => 1) (fun _ => 0) qTot).trans_le hq2
  have hc' : R_sat.totalCost qTot ≤ c := (totalCost_reSampR2 _ R_orig qTot).trans_le hc
  have hQ : ∀ (wL : (withOpQ I Emb tbl (noStbl I)).Tag → ℕ) (wR : (e2eRest ℓ Pt (SessG ℓ)).R → ℕ),
      Rp'.init.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.init.queries wL (fun _ => 0) ∧
      Rp'.handlePre.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.handlePre.queries wL (fun _ => 0) ∧
      Rp'.chDone.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.chDone.queries wL (fun _ => 0) ∧
      Rp'.resume.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.resume.queries wL (fun _ => 0) ∧
      Rp'.handlePost.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.handlePost.queries wL (fun _ => 0) ∧
      Rp'.finish.queries (Sum.elim wL wR) (fun _ => 0) = R_lift0.finish.queries wL (fun _ => 0) :=
    fun wL wR =>
      let hP := fun {Γ t} (c : Comp _ _ Γ t) {h1 h2} =>
        (compUnInl_queries (Sum.elim wL wR) (fun _ => 0)
          (compUnInl (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c) h1) h2).trans
          ((compUnInl_queries (Sum.elim wL wR) (fun _ => 0)
            (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c) h1).trans
            (comp_inlR_queries _ (e2eRest ℓ Pt (SessG ℓ)) c wL wR))
      ⟨hP _, (Nat.max_zero _).trans (hP _), hP _, hP _, (Nat.max_zero _).trans (hP _), hP _⟩
  let wL0 := wOrig I Emb tbl (noStbl I) (fun _ => 1)
  let wL1 := wOp I Emb tbl (noStbl I)
  let wT0 : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ := Sum.elim wL0 (fun _ => 0)
  let wT1 : (prefixLiftIface ℓ Pt MP w hw0).Tag → ℕ := Sum.elim wL1 (fun _ => 1)
  have hwTag0 : ∀ g z, modelCls ℓ Pt (SessG ℓ).Domain 0 ((prefixLiftIface ℓ Pt MP w hw0).enc g z) = true →
      1 ≤ wT0 g := by
    rintro ((⟨o, ho⟩ | (⟨_, hs⟩ | g)) | (r1 | r2 | r3)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      change modelCls ℓ Pt (SessG ℓ).Domain 0 ((withOpQ I Emb tbl (noStbl I)).enc (.inl ⟨o, ho⟩) z) = true at hp
      simp only [withOpQ, tbl, hio, Option.get_some] at hp; exact absurd hp (by simp [hf])
    · cases hs
    · exact le_rfl
    · cases r1 <;> cases hp
    · cases r2 <;> cases hp
    · cases r3; cases hp
  have hwTag1 : ∀ g z, modelCls ℓ Pt (SessG ℓ).Domain 1 ((prefixLiftIface ℓ Pt MP w hw0).enc g z) = true →
      1 ≤ wT1 g := by
    rintro ((⟨_, _⟩ | (⟨_, hs⟩ | g)) | _) z hp
    · exact le_rfl
    · cases hs
    · change modelCls ℓ Pt (SessG ℓ).Domain 1 (Emb.emb (I.enc g z)) = true at hp
      cases hq : I.enc g z <;> rw [hq] at hp <;> cases hp
    · exact le_rfl
  refine ⟨fun Adv x dflt j => ?_, fun m y dflt j => ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine (TwoStageCostedReduction.eval1_queryBound Rp'
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) wT0 (fun _ => 0) hwTag0
        (fwdU_prefixLift_qb0 MP hw0 0) Adv x qTot dflt).mono ?_
      obtain ⟨h1, h2, h3, -, -, -⟩ := hQ wL0 (fun _ => 0); erw [h1, h2, h3]
      exact (liftRed2_stage1_queries_wOrig (I := I) (Emb := Emb) (tbl := tbl) (stbl := noStbl I)
        (fun _ => 1) R_sat qTot).trans_le hq1'
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (TwoStageCostedReduction.eval1_queryBound Rp'
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) wT1 (fun _ => 0) hwTag1
        (fwdU_prefixLift_qb0 MP hw0 1) Adv x qTot dflt).mono ?_
      obtain ⟨h1, h2, h3, -, -, -⟩ := hQ wL1 (fun _ => 1); erw [h1, h2, h3]
      exact (liftRed2_stage1_queries_wOp_le_totalCost (I := I) (Emb := Emb) (tbl := tbl) (stbl := noStbl I)
        (fun o io h => (htbl o io h).1) R_sat qTot).trans hc'
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      refine (TwoStageCostedReduction.eval2_queryBound Rp'
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) wT0 (fun _ => 0) hwTag0
        (fwdU_prefixLift_qb0 MP hw0 0) m y qTot dflt).mono ?_
      obtain ⟨-, -, -, h4, h5, h6⟩ := hQ wL0 (fun _ => 0); erw [h4, h5, h6]
      exact (liftRed2_stage2_queries_wOrig_le_totalQueries (I := I) (Emb := Emb) (tbl := tbl)
        (stbl := noStbl I) (fun _ => 1) R_sat qTot).trans hq2'
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (TwoStageCostedReduction.eval2_queryBound Rp'
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 1 i = true) wT1 (fun _ => 0) hwTag1
        (fwdU_prefixLift_qb0 MP hw0 1) m y qTot dflt).mono ?_
      obtain ⟨-, -, -, h4, h5, h6⟩ := hQ wL1 (fun _ => 1); erw [h4, h5, h6]
      exact (liftRed2_stage2_queries_wOp_le_totalCost (I := I) (Emb := Emb) (tbl := tbl) (stbl := noStbl I)
        (fun o io h => (htbl o io h).1) R_sat qTot).trans hc'

/-- Stage-1 (`![0, c]`) and Stage-2 (`![qTot, c]`) syntactic `modelCls` bounds on
`haltedPurePrefixRed2Guarded` (preserving `1×` `c = bhE2ECostBudget`, since `qEncBundle32OkPureE`
emits zero oracle queries). -/
theorem haltedPurePrefixRed2Guarded_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    (∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  intro qDR qInst qTot c Rp'
  have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qs).1.2 k hk
  have hCost := redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qs k
  exact guardPure_liftPureRed2_modelCls_bounds S ℓ MP w qTot c hw0
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
      MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hFam.2.2.1 hFam.2.2.2.1 hCost

private theorem paused_qb_of_mem_support_run1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src] {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ}, oa.IsQueryBoundP P_src q →
      ∀ fuel s t c p s' cont, Mid.paused t c p s' cont ∈ support (R.run1 dflt oa fuel s) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ h; simp [TwoStageCostedReduction.run1] at h
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hmem
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := fun u => by
      by_cases hp : P_src q_oa <;> simp only [hp, ↓reduceIte] at hq
      · exact (hq.2 u).mono (by omega)
      · exact hq.2 u
    rcases q_oa with n | g
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
      obtain ⟨u, -, hmem⟩ := hmem; exact ih u (hmx u) fuel s t c p s' cont hmem
    · cases fuel with
      | zero => simp [TwoStageCostedReduction.run1] at hmem
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨v, s₁⟩ | ⟨c₁, p₁, s₁⟩, -, hmem⟩ := hmem
        · exact ih (Cd.rdec g v) (hmx _) f s₁ t c p s' cont hmem
        · simp only [support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hmem
          obtain ⟨rfl, -, -, -, hcont⟩ := hmem; cases hcont; exact hmx

private theorem paused_qb_of_mem_support_eval1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) (q : ℕ)
    (hAdv : ∀ a, (Adv a).IsQueryBoundP P_src q) {c0 t c p s' cont}
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (R.eval1 Adv x fuel dflt)) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  dsimp only [TwoStageCostedReduction.eval1] at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨a0, s0⟩, -, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨m0, hm0, hmem⟩ := hmem
  cases m0 with
  | done _ _ =>
    dsimp only at hmem; rw [mem_support_bind_iff] at hmem; obtain ⟨_, -, hmem⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem; cases Prod.mk.inj hmem |>.2
  | paused _ _ _ _ _ =>
    dsimp only at hmem; rw [support_pure, Set.mem_singleton_iff] at hmem
    rw [← (Prod.mk.inj hmem).2] at hm0
    exact paused_qb_of_mem_support_run1 R dflt (hAdv a0) fuel s0 t c p s' cont hm0

private theorem not_paused_of_handlePre_inl_any {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hInl : ∀ s q res, res ∈ support (R.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v)
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : m ∈ support (R.run1 dflt oa fuel s)) :
    ∃ b_out s_out, m = .done b_out s_out := by
  induction oa using OracleComp.inductionOn generalizing fuel s m with
  | pure b =>
    simp only [TwoStageCostedReduction.run1, construct_pure, support_pure, Set.mem_singleton_iff] at hm
    exact ⟨b, s, hm⟩
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
      obtain ⟨v, -, hm'⟩ := hm; exact ih v fuel s m hm'
    · cases fuel with
      | zero =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, support_pure,
          Set.mem_singleton_iff] at hm
        exact ⟨dflt, s, hm⟩
      | succ fuel' =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
        obtain ⟨res, hres, hm'⟩ := hm; obtain ⟨⟨v, s'⟩, rfl⟩ := hInl s (Cd.qenc t) res hres
        exact ih (Cd.rdec t v) fuel' s' m hm'

private theorem support_simulateQ_mem {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (mx : OracleComp spec₁ α) {a : α} (ha : a ∈ support (simulateQ impl mx)) :
    a ∈ support mx := by
  revert a
  induction mx using OracleComp.inductionOn with
  | pure _ => intro a ha; rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha; subst ha; simp
  | query_bind q k ih =>
    intro a ha; rw [simulateQ_query_bind, mem_support_bind_iff] at ha
    obtain ⟨u, -, hau⟩ := ha; rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, ih u hau⟩

private theorem liftE_qFree_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a : Ty S₀} (e : Expr O Γ a) (hq : qFree tbl e = true) (ρ : Env Γ) :
    (liftE I Emb tbl stbl e).eval ρ = pure (e.eval ρ) := by
  cases e with
  | op o a =>
    dsimp only [liftE]; rw [dite_eq_right_iff.mpr fun h => by simp [qFree, h] at hq]
    dsimp only [guardQ]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]; rfl

private theorem liftC_caseSum_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {a b r : Ty S₀}
    (e : Expr O Γ (.sum a b)) (hq : qFree tbl e = true)
    (c1 : Comp O I (a :: Γ) r) (c2 : Comp O I (b :: Γ) r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.caseSum e c1 c2)).eval ρ =
      match e.eval ρ with
      | .inl va => (liftC I Emb tbl stbl c1).eval (.cons va ρ)
      | .inr vb => (liftC I Emb tbl stbl c2).eval (.cons vb ρ) := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem liftC_ite_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {r : Ty S₀}
    (e : Expr O Γ .bool) (hq : qFree tbl e = true) (c1 c2 : Comp O I Γ r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.ite e c1 c2)).eval ρ =
      if e.eval ρ then (liftC I Emb tbl stbl c1).eval ρ
      else (liftC I Emb tbl stbl c2).eval ρ := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem liftPureC_isQueryBoundP_of_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ) {qW : ℕ}
    (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ qW) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    IsQueryBoundP ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c))).eval ρ)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) qW := by
  intro I; have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP; rw [Comp.inlR_eval]
  have hwTag : ∀ g z, modelCls ℓ Pt (SessG ℓ).Domain 0
      ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) = true →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨_, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z; simp only [withOpQ, hio, Option.get_some] at hp; rw [hf] at hp; cases hp
    · cases hs
    · simp [wOrig]
  refine (Comp.queryBound_eval
    (I := withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I))
    _ _ (fun _ => 0) hwTag (fun n => fwdU_prefixLift_qb0 MP hw0 0 n)
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)) ρ).mono ?_
  exact ((liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) _).trans
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c)).le.trans hq

private theorem promoteSlotK_nInst_support_inl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE0 = true) (ρ : Env Γ) {vProm0}
    (hvProm0 : vProm0 ∈ support
      ((liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (.bind (.ret (.pair (.nat nInst) (.pair idxOptE σE0)))
            (.ite (.lt (.fst .v0) (.nat nInst))
              (promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
              (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))))).eval ρ)) :
    ∃ p0, vProm0 = .inl p0 := by
  let I := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  dsimp only [reSampC] at hvProm0
  have hqP : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair (.nat nInst) (.pair idxOptE σE0)) = true := by
    dsimp only [qFree]; rw [hqi, hqσ]; rfl
  change vProm0 ∈ support ((liftE I _ _ _ _).eval ρ >>= fun x => _) at hvProm0
  rw [liftE_qFree_eval I _ _ _ _ hqP, pure_bind, liftC_ite_eval I _ _ _ (.lt (.fst .v0) (.nat nInst)) rfl] at hvProm0
  have hF : (Expr.lt (.fst .v0) (.nat nInst) :
      Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)) :: _) .bool).eval
      (.cons ((Expr.pair (.nat nInst) (.pair idxOptE σE0)).eval ρ) ρ) = false :=
    decide_eq_false (Nat.lt_irrefl nInst)
  rw [hF] at hvProm0
  change vProm0 ∈ support ((liftE I _ _ _ _).eval _) at hvProm0
  rw [liftE_qFree_eval I _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hvProm0
  exact ⟨(idxOptE.eval ρ, σE0.eval ρ), hvProm0⟩

private theorem runFuel_qb_aux {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {aOut σ : Ty S₀}
    (cPost : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (P_src : (unifSpec + G).Domain → Prop) [DecidablePred P_src] (hSrcL : ∀ u, ¬ P_src (.inl u))
    (P_tgt : T.Domain → Prop) [DecidablePred P_tgt] (hU : ∀ m', (I.fwdU m').IsQueryBoundP P_tgt 0)
    (hStep : ∀ t' s', IsQueryBoundP (cPost.eval (.cons s' (.cons (Cd.qenc t') .nil))) P_tgt
      (if P_src (.inr t') then 1 else 0))
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) :
    ∀ {q_k : ℕ}, oa.IsQueryBoundP P_src q_k →
      ∀ fuel s, IsQueryBoundP (runFuel (C := Cd) cPost dflt oa fuel s) P_tgt q_k := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro q_k _ fuel s; cases fuel <;> exact (isQueryBoundP_pure P_tgt (a, s) 0).mono (Nat.zero_le q_k)
  | query_bind q _ ih =>
    intro q_k hoa fuel s; have hoa' := (isQueryBoundP_query_bind_iff P_src q _ q_k).mp hoa
    rcases q with u | t'
    · simp only [runFuel, construct_query_bind]; simp only [hSrcL u, ↓reduceIte] at hoa'
      exact (isQueryBoundP_bind (hU u) fun v _ => ih v (hoa'.2 v) fuel s).mono (by omega)
    · cases fuel with
      | zero => simp only [runFuel, construct_query_bind]; exact (isQueryBoundP_pure P_tgt (dflt, s) 0).mono (Nat.zero_le q_k)
      | succ f =>
        simp only [runFuel, construct_query_bind]
        by_cases hpt : P_src (.inr t')
        · have := hoa'.1.resolve_left (not_not.mpr hpt)
          simp only [hpt, ↓reduceIte] at hoa'
          have hSt := hStep t' s; simp only [hpt, ↓reduceIte] at hSt
          exact (isQueryBoundP_bind hSt fun pr _ => ih (Cd.rdec t' pr.1) (hoa'.2 _) f pr.2).mono (by omega)
        · simp only [hpt, ↓reduceIte] at hoa'
          have hSt := hStep t' s; simp only [hpt, ↓reduceIte] at hSt
          exact (isQueryBoundP_bind hSt fun pr _ => ih (Cd.rdec t' pr.1) (hoa'.2 _) f pr.2).mono (by omega)

private theorem prefixHandlePreHalted_liftC_inl_of_ge {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst nInst : ℕ)
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true →
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true → ∀ ρ vProm,
      vProm ∈ support ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
          (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) → ∃ p0, vProm = .inl p0)
    (s : (drvHaltedTy subs).denote) (q0 : (e2eTargetGameCodec S ℓ Pt).Q.denote) {res'}
    (hres' : res' ∈ support ((liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixHandlePreHalted subs b_on qStart qInst qep nInst))).eval
        (.cons (t := drvHaltedTy subs) s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) q0 .nil)))) :
    ∃ v, res' = .inl v := by
  let I := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  dsimp only [prefixHandlePreHalted, reSampC] at hres'
  rw [liftC_caseSum_eval I _ _ _ .v1 rfl] at hres'
  rcases q0 with (kq | sid) | ⟨i, sq⟩
  · simp only [Expr.eval, Expr.v1, Env.get] at hres'; rw [liftC_caseSum_eval I _ _ _ .v0 rfl] at hres'
    change res' ∈ support (_ >>= fun x => (liftE I _ _ _ (.inl .v0)).eval (.cons x _)) at hres'
    rw [mem_support_bind_iff] at hres'; obtain ⟨v, -, hres'⟩ := hres'
    rw [liftE_qFree_eval I _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hres'; exact ⟨v, hres'⟩
  · simp only [Expr.eval, Expr.v1, Env.get] at hres'; rw [liftC_caseSum_eval I _ _ _ .v0 rfl] at hres'
    change res' ∈ support (_ >>= fun _ => _ >>= fun vProm => (liftC I _ _ _ (.caseSum .v0 _ _)).eval (.cons vProm _)) at hres'
    rw [mem_support_bind_iff] at hres'; obtain ⟨x, -, hres'⟩ := hres'
    rw [mem_support_bind_iff] at hres'; obtain ⟨vProm, hvProm, hres'⟩ := hres'
    rw [← Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))] at hvProm
    obtain ⟨p0, rfl⟩ := hPromFalse (.fst .v0) (.fst (.snd .v0)) rfl rfl _ vProm hvProm
    rw [liftC_caseSum_eval I _ _ _ .v0 rfl] at hres'
    change res' ∈ support ((liftE I _ _ _ (.inl _)).eval (.cons p0 _)) at hres'
    rw [liftE_qFree_eval I _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hres'; exact ⟨_, hres'⟩
  · simp only [Expr.eval, Expr.v1, Env.get] at hres'
    change res' ∈ support (_ >>= fun x => (liftE I _ _ _ (.inl _)).eval (.cons x _)) at hres'
    rw [mem_support_bind_iff] at hres'; obtain ⟨v, -, hres'⟩ := hres'
    rw [liftE_qFree_eval I _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hres'; exact ⟨_, hres'⟩

local macro "PurePfxRed2T" S:term:max ℓ:term:max Pt:term:max w:term:max I:term:max : term =>
  `(TwoStageCostedReduction (atomicPureOps $ℓ $Pt) $I (BhG $S $ℓ)
      (e2eTargetGameCodecSat $S $ℓ $Pt $w) .unit .unit .bool prefixCtxT .bool .bool)

private theorem guardPurePrefixRed2_eval2_qb_step {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : PurePfxRed2T S ℓ Pt w I)
    {P : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain → Prop} [DecidablePred P]
    (hFwdU : ∀ q, IsQueryBoundP (I.fwdU q) P 0)
    (k qTot q_k : ℕ) (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hInst0 : oa.IsQueryBoundP
      (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true) q_k)
    (flip : Bool)
    (hfin : ∀ s b, IsQueryBoundP (Rp.finish.eval (.cons s (.cons b (.cons flip .nil)))) P 0)
    (hres : ∀ s p_idx, IsQueryBoundP (Rp.resume.eval (.cons s (.cons p_idx (.cons flip .nil)))) P 0)
    (hStep : ∀ (t' : (BhG S ℓ).Domain) (s' : Rp.σ.denote),
      IsQueryBoundP (Rp.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil))) P
        (if bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) (.inr t') = true then 1 else 0))
    {p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote (guardPurePrefixRed2 S ℓ w Rp).π.denote
        (guardPurePrefixRed2 S ℓ w Rp).σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : p ∈ support ((guardPurePrefixRed2 S ℓ w Rp).eval1 (fun _ => oa) () qTot false)) :
    IsQueryBoundP ((guardPurePrefixRed2 S ℓ w Rp).eval2 p.2 flip qTot false) P q_k := by
  let Rp' := guardPurePrefixRed2 S ℓ w Rp
  rcases p with ⟨c0, ⟨b_out, s_out⟩ | ⟨t, c, p_idx, s_p, cont⟩⟩
  · dsimp only [TwoStageCostedReduction.eval2]; rw [pure_bind]
    exact (hfin s_out b_out).mono (Nat.zero_le _)
  · have hcont := paused_qb_of_mem_support_eval1 Rp' (fun _ => oa) () qTot false q_k (fun _ => hInst0) hp
    have hStep' : ∀ (t' : (BhG S ℓ).Domain) (s' : Rp'.σ.denote),
        IsQueryBoundP (Rp'.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil))) P
          (if bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) (.inr t') = true then 1 else 0) := by
      intro t' s'
      change IsQueryBoundP (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval
          (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)) = true
        then Rp.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil))
        else pure ((.inl (.inl (.inl ())), s'))) P _
      cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval
          (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil))
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      · simp only [↓reduceIte]; exact hStep t' s'
    dsimp only [TwoStageCostedReduction.eval2]
    refine (isQueryBoundP_bind (hres s_p p_idx) fun rs _ => ?_).mono (by show 0 + (q_k + 0) ≤ q_k; omega)
    exact isQueryBoundP_bind
      (runFuel_qb_aux (aOut := .bool) Rp'.handlePost
        (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true)
        (fun _ h => Bool.false_ne_true h) P hFwdU hStep' false
        (cont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1)) (hcont _) qTot rs.2)
      fun pOut _ => hfin pOut.2 pOut.1

private theorem guardPurePrefixRed2_eval2_qb_inl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : PurePfxRed2T S ℓ Pt w I)
    {P : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain → Prop} [DecidablePred P]
    (qTot q_k : ℕ) (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (flip : Bool)
    (hfin : ∀ s b, IsQueryBoundP (Rp.finish.eval (.cons s (.cons b (.cons flip .nil)))) P 0)
    (hInl : ∀ (s : Rp.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) res,
      res ∈ support (Rp.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v)
    {p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote (guardPurePrefixRed2 S ℓ w Rp).π.denote
        (guardPurePrefixRed2 S ℓ w Rp).σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : p ∈ support ((guardPurePrefixRed2 S ℓ w Rp).eval1 (fun _ => oa) () qTot false)) :
    IsQueryBoundP ((guardPurePrefixRed2 S ℓ w Rp).eval2 p.2 flip qTot false) P q_k := by
  let Rp' := guardPurePrefixRed2 S ℓ w Rp
  have hInl' : ∀ (s : Rp'.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) res,
      res ∈ support (Rp'.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v := by
    intro s q res hres
    change res ∈ support (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil)) = true
      then Rp.handlePre.eval (.cons s (.cons q .nil))
      else pure (.inl ((.inl (.inl (.inl ())), s)))) at hres
    cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil))
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, support_pure] at hres; exact ⟨_, hres⟩
    · simp only [hg, ↓reduceIte] at hres; exact hInl s q res hres
  dsimp only [TwoStageCostedReduction.eval1] at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨⟨_, s0⟩, -, hp⟩ := hp
  rw [mem_support_bind_iff] at hp; obtain ⟨m0, hm0, hp⟩ := hp
  obtain ⟨b_out, s_out, rfl⟩ := not_paused_of_handlePre_inl_any Rp' hInl' false oa qTot s0 m0 hm0
  dsimp only at hp; rw [mem_support_bind_iff] at hp; obtain ⟨_, -, hp⟩ := hp
  rw [support_pure, Set.mem_singleton_iff] at hp
  rw [congrArg Prod.snd hp]; dsimp only [TwoStageCostedReduction.eval2]; rw [pure_bind]
  exact (hfin s_out b_out).mono (Nat.zero_le _)

section
attribute [local irreducible] Comp.eval

private theorem guardedPrefixRed_eval2_sess_isQueryBoundP_aux {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst qTot k nInst q_k : ℕ) (hnInst : nInst + 1 ≤ 2 ^ (w - 2))
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true →
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true → ∀ ρ vProm,
      vProm ∈ support ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
          (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
          (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) → ∃ p0, vProm = .inl p0)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hInst0 : oa.IsQueryBoundP
      (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true) q_k)
    (p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (BhG S ℓ) Ty.bool.denote (Ty.opt .nat).denote (drvHaltedTy subs).denote
        (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp_raw : p ∈ support
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval1
          (fun _ => oa) () qTot false)) (flip : Bool) :
    IsQueryBoundP
      ((guardPurePrefixRed2 S ℓ w
        (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixRedHalted subs b_on qStart qInst qep (min k nInst)))))).eval2 p.2 flip qTot false)
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k := by
  let f := e2eSessionReSampFn ℓ Pt w hw0
  let I := reSampI (e2eSessionTargetIface ℓ Pt) f
  let Emb := modelE ℓ Pt (SessG ℓ)
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  let R_orig := prefixRedHalted subs b_on qStart qInst qep (min k nInst)
  let R_sat := withCodec2Sat w (reSampR2 f R_orig)
  let R_lift := liftRestRed2 I Emb tbl (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) R_sat
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  have hPreEq : ∀ ρ, Rp.handlePre.eval ρ = R_lift.handlePre.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hPostEq : ∀ ρ, Rp.handlePost.eval ρ = R_lift.handlePost.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hResEq : ∀ ρ, Rp.resume.eval ρ = R_lift.resume.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hFinEq : ∀ ρ, Rp.finish.eval ρ = R_lift.finish.eval ρ :=
    fun ρ => (compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ)
  have hfin : ∀ s_out b_out, IsQueryBoundP (Rp.finish.eval (.cons s_out (.cons b_out (.cons flip .nil))))
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := fun s_out b_out => by
    rw [hFinEq]
    exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.finish _
      (subs.finishPrefixC_queries b_on qStart (Γ := [drvHaltedTy subs, .bool, .bool]) (.fst .v0) .v1 .v2 (fun _ => 1)).le
  by_cases hkInst : k < nInst
  · have hkMin : min k nInst = k := Nat.min_eq_left (Nat.le_of_lt hkInst)
    refine guardPurePrefixRed2_eval2_qb_step S ℓ w Rp (fwdU_prefixLift_qb0 MP hw0 0) k qTot q_k oa hInst0 flip hfin ?_ ?_ hp_raw
    · intro _ _; rw [hResEq]
      exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.resume _ (by simp [R_orig, Comp.queries])
    · intro t' s'; rw [hPostEq]
      let s0 : (drvHaltedTy subs).denote := s'
      let L := fun {Γ t} (c : Comp _ (e2eSessionTargetIface ℓ Pt) Γ t) =>
        Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (liftC I Emb tbl (noStbl I) (reSampC f c))
      rcases t' with (kq | qctl) | ⟨i, sq⟩
      · rw [e2eTargetGameCodecSat_qenc_inl]
        simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
        have hB : R_lift.handlePost.eval (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) =
            (L (prefixKiStepHaltedC subs b_on .v2 .v0)).eval (.cons (keyIndQenc kq)
              (.cons (t := .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inl (keyIndQenc kq))
                (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)))) := by
          dsimp only [R_lift, liftRestRed2, inlRed2, L]; simp only [Comp.inlR_eval]
          change (liftC I _ _ _ (reSampC _ (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
            (.cons (t := drvHaltedTy subs) s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil)) = _
          dsimp only [prefixHandlePostHalted, reSampC]
          rw [liftC_caseSum_eval I _ _ _ .v1 rfl]; simp only [Expr.eval, Expr.v1, Env.get]
          rw [liftC_caseSum_eval I _ _ _ .v0 rfl]; simp only [Expr.eval, Expr.v0, Env.get]
        exact hB.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0 _ _
          (prefixKiStepHaltedC_queries subs b_on .v2 .v0 (fun _ => 1)).le
      · cases qctl with
        | startDR sid =>
          rw [e2eTargetGameCodecSat_qenc_inl]
          simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
          let cCtl : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (e2eSessionTargetIface ℓ Pt)
              [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
                drvHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
              (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs)) :=
            .bind (subs.localStartHaltedC b_on qStart false .v2 .v0) (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))
          have hB : R_lift.handlePost.eval (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr (.startDR sid)))) .nil)) =
              (L cCtl).eval (.cons (sidV sid)
                (.cons (t := .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inr (sidV sid))
                  (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr (.startDR sid)))) .nil)))) := by
            dsimp only [R_lift, liftRestRed2, inlRed2, L]; simp only [Comp.inlR_eval]
            change (liftC I _ _ _ (reSampC _ (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
              (.cons (t := drvHaltedTy subs) s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inr (.startDR sid)))) .nil)) = _
            dsimp only [prefixHandlePostHalted, cCtl, reSampC]
            rw [liftC_caseSum_eval I _ _ _ .v1 rfl]; simp only [Expr.eval, Expr.v1, Env.get]
            rw [liftC_caseSum_eval I _ _ _ .v0 rfl]; simp only [Expr.eval, Expr.v0, Env.get]; rfl
          exact hB.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0 cCtl _
            (by simp [cCtl, Comp.queries, subs.localStartHaltedC_queries])
      · rw [e2eTargetGameCodecSat_qenc_inr]
        by_cases hik : (i == k) = true
        · simp only [bhClassifyTarget, bhClassifyTargetOnly, hik, ↓reduceIte]
          exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.handlePost _
            (prefixHandlePostHalted_queries_le subs b_on qStart qInst qep (min k nInst))
        · simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.eq_false_iff.mpr hik, Bool.false_eq_true, ↓reduceIte]
          have hne : min i (2 ^ (w - 2)) ≠ min k nInst := by
            rw [hkMin]; have : i ≠ k := fun h => hik (beq_iff_eq.mpr h)
            by_cases hi : i ≤ 2 ^ (w - 2)
            · rwa [Nat.min_eq_left hi]
            · rw [Nat.min_eq_right (by omega)]; omega
          let cLoc : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (e2eSessionTargetIface ℓ Pt)
              [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
              (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs)) :=
            .bind (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
              (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))
          have hB : R_lift.handlePost.eval
                (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil)) =
              (L cLoc).eval (.cons (min i (2 ^ (w - 2)), smQenc sq)
                (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) := by
            dsimp only [R_lift, liftRestRed2, inlRed2, L]; simp only [Comp.inlR_eval]
            change (liftC I _ _ _ (reSampC _ (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
              (.cons (t := drvHaltedTy subs) s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil)) = _
            dsimp only [prefixHandlePostHalted, cLoc, reSampC]
            rw [liftC_caseSum_eval I _ _ _ .v1 rfl]; simp only [Expr.eval, Expr.v1, Env.get]
            rw [liftC_ite_eval I _ _ _ (.eqN (.fst .v0) (.nat (min k nInst))) rfl]
            have hC : (Expr.eqN (.fst .v0) (.nat (min k nInst)) :
                Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                  [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q] .bool).eval
                (.cons (min i (2 ^ (w - 2)), smQenc sq)
                  (.cons s0 (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩)) .nil))) = false :=
              decide_eq_false hne
            rw [hC]; rfl
          exact hB.symm ▸ liftPureC_isQueryBoundP_of_queries MP hw0 cLoc _
            (by simp [cLoc, Comp.queries, subs.haltedStepLocalSmC_queries])
  · have hkMin : min k nInst = nInst := Nat.min_eq_right (Nat.not_lt.mp hkInst)
    refine guardPurePrefixRed2_eval2_qb_inl S ℓ w Rp qTot q_k oa flip hfin ?_ hp_raw
    intro s q res hres; rw [hPreEq] at hres
    change res ∈ support ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I Emb tbl (noStbl I) (reSampC f (prefixHandlePreHalted subs b_on qStart qInst qep (min k nInst))))).eval
      (.cons (t := drvHaltedTy subs) s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) q .nil))) at hres
    rw [Comp.inlR_eval, hkMin] at hres
    exact prefixHandlePreHalted_liftC_inl_of_ge S ℓ MP qep w hw0 b_on qStart qInst nInst subs
      hPromFalse s q hres
end

section
attribute [local irreducible] TwoStageCostedReduction.eval1 TwoStageCostedReduction.eval2

/-- All-branch per-instance `SessG ℓ` bound `![qs k, c] 0 = qs k` on
`haltedPurePrefixRed2Guarded.eval2`. -/
theorem haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S oa b qStart qs)
    {ιo : Type} {spec' : OracleSpec ιo}
    (impl : QueryImpl (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (OracleComp spec'))
    (P_sess : ιo → Prop) [DecidablePred P_sess]
    (hImpl0 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = false → IsQueryBoundP (impl q) P_sess 0)
    (hImpl1 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = true → IsQueryBoundP (impl q) P_sess 1)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    ∀ p ∈ support (simulateQ impl
        (Rp'.eval1 (fun _ => oa) () (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false)),
      ∀ flip : Bool,
        IsQueryBoundP
          (simulateQ impl
            (Rp'.eval2 p.2 flip (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false))
          P_sess (qs k) := by
  intro p hp flip
  apply isQueryBoundP_simulateQ_of_imp impl
    (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) P_sess
    (fun q hqf => hImpl0 q (Bool.eq_false_iff.mpr hqf)) hImpl1
  have hp_raw0 := support_simulateQ_mem impl _ hp
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hRpEq : Rp' = guardPurePrefixRed2 S ℓ w
      (liftPureRed2 (W := SessG ℓ) MP
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted
            (haltedClampedSubs nInst (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart))
            b_on qStart (Finset.sup (Finset.range qStart) qs) qep (min k nInst))))) :=
    hRp'
  subst hRpEq
  exact guardedPrefixRed_eval2_sess_isQueryBoundP_aux S ℓ MP qep w hw0 b_on qStart
    (Finset.sup (Finset.range qStart) qs) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    k nInst (qs k) hwInst
    (haltedClampedSubs nInst (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart))
    (fun idxOptE σE hqi hqσ ρ _ hv => promoteSlotK_nInst_support_inl S ℓ MP w hw0 nInst idxOptE σE hqi hqσ ρ
      (by rwa [Comp.inlR_eval] at hv))
    oa (hBh.inst k hk) p hp_raw0 flip

end

end GuardedQueryBoundsAndSim

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
