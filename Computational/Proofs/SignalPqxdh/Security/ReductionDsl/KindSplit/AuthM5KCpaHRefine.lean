/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableSpec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
meta import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine
public meta import Lean -- shake: keep

/-!
# Program-Level `primElim0` Refinement & Shared `m5IdealS` Invariants (`AuthM5KCpaHRefine`)

1. Exports reusable `m5IdealS` preservation lemmas for all shared Audit M5 base building blocks
   (`m5InitPrin1KeyB`, `m5CorruptB`, `m5GenSpkB`, `m5GenOpkB`, `m5RegisterB`, `roM5ShadowArmC`,
   `roRootM5ShadowArmC`, `syncM5ShadowRespC`, `prepareAuthM5RecvKC`, `finishAuthM5RecvKC`) so
   both `AuthM5KCpaHRefine` and `AuthM5KIntHRefine` reuse them directly.
2. Proves the full two-stage `TwoStageForgetSimUnder (primElim0 P)` refinement between
   `aeadCpaM5_1KeyKindProg S b` and `aeadCpaM5_1KeyKindProgH S b`, exporting
   `aeadCpaM5_1KeyKindProgH_eval1_elim` and `aeadCpaM5_1KeyKindProgH_eval2_elim`.
3. Proves the pure-DSL stage-1 plaintext-length bound `aeadCpaM5_1KeyKindProg_choose_msgs_le`
   needed by `AuthM5WBase.authM5_cpa_adv_eq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthQuery Bytes PrimBaseSpec Primitives authSpec
  authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp Env Iface Mid TwoStageCostedReduction
  pqAtomicSig pqAtomicOps PB)
open _root_.Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open _root_.Computational.Proofs.ReductionDsl.StepSimTwoStage (MidSimInv forgetMid forgetPreOut)
open _root_.Computational.Proofs.ReductionDsl.StepSimUnder (TwoStageForgetSimUnder)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  AtomicIface embedTy embedVal projVal projVal_embedVal embedVal_projVal tlAuthPrim aiAuthPrim
  compRename compRename_eval mapComp mapComp_eval comp_queries_zero_of_zero)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV caseSumV
  idealAuthSessionTy idealShadowTy sendQTy recvQTy recvFinishTagTy authHybridStateTy
  ahsBase ahsIdealSessions ahsUpd ahsMk
  peIkAPk pkbIkB pkbOpkB? aNone)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfShadowRefine (
  ShElimInv ext_refl_wk get_cons_zero get_cons_succ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfRecvShadowRefine (
  ext_step_wk)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSendShadowRefine (shOf)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels roBothAvlTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE
  dispatchAuthQ)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy RSM5 authM5AtomicTy authM5ShadowStTy
  m5Hyb m5Upd m5SetBase m5Irc m5Mkc
  roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC liftM5Comp1
  m5InitPrin1KeyB m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB
  preparedM5SendTy pmsIsFresh pmsIsIdeal pmsM01 pmsMsgPlain m5PersistPreparedSendE
  finishAuthM5SendNoPE prepareAuthM5SendKC
  preparedM5RecvTy pmrHstDec pmrTag m5RecvSchedResTy prepareAuthM5RecvKC finishAuthM5RecvKC
  evalIdealRootCacheKC finishRecvG3_7TailKC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseSim (
  liftM5Comp1_eval liftExpr2_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  shA prepareAuthM5SendHC finishAuthM5SendNoPHC prepareAuthM5RecvHC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHRefine (
  m5IdealS m5AtomicIdealS m5ShadowIdealS
  prepareAuthM5SendHC_elim finishAuthM5SendNoPHC_elim m5IdealS_m5PersistPreparedSendE
  prepareAuthM5RecvHC_elim
  shadowInitC_elim_lift shadowFstC_elim_lift shadowArmC_elim_lift shadowBindC_elim_lift)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (
  m5CpaMetaTy m5CpaShadowStTy m5CpaPayloadTy m5CpaPayloadAtomTy m5CpaChOutLegTy m5CpaChOutAtomTy
  m5CpaResLegTy m5CpaPreLegTy m5CpaPreAtomTy
  cmIdx cmSendCount cmIncSend m5CpaEraseEventsE m5GetDBytesE
  m5CpaSampleCkKC evalRecvScheduleForcedNoneKC m5CpaRecvKC m5CpaRecvClosedKC
  m5CpaFinishNormalSendKC m5CpaFinishPreSendKC m5CpaSendPreKC m5CpaSendPostKC
  m5CpaSendPreClosedKC m5CpaSendPostClosedKC m5CpaInitLegC m5CpaChDoneLegC m5CpaResumeLegC
  cpaM5WrapInl cpaM5BaseArmC cpaM5RoArmC cpaM5RoRootArmC cpaM5RecvArmC
  cpaM5SendPreArmC cpaM5SendPostArmC
  cpaM5KindInitC cpaM5KindHandlePreC cpaM5KindChDoneC cpaM5KindResumeC
  cpaM5KindHandlePostC cpaM5KindFinishC aeadCpaM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  m5CpaShadowStHTy m5CpaResLegHTy m5CpaPreLegHTy m5CpaPreAtomHTy
  m5CpaRecvHC m5CpaRecvClosedHC
  m5CpaFinishNormalSendHC m5CpaFinishPreSendHC m5CpaSendPreHC m5CpaSendPostHC
  m5CpaSendPreClosedHC m5CpaSendPostClosedHC m5CpaResumeLegHC
  cpaM5WrapInlH cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC
  cpaM5KindInitHC cpaM5KindHandlePreHC cpaM5KindChDoneHC cpaM5KindResumeHC
  cpaM5KindHandlePostHC cpaM5KindFinishHC aeadCpaM5_1KeyKindProgH)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkHmArmsElim (
  ce_bind ce_ite ce_caseOpt ce_caseSum ce_findM ce_anyM ce_mapM ce_iter ce_consumeFirstM ce_foldM
  ce_ret ce_query ce_sample ckx_step_wk ckx_refl_wk ckx_get_succ ckx_get_zero
  findHonestC_ce koskSenderOkC_ce koskBundleOkC_ce resolveSigPkC_ce
  checkBundleSpkHonIdealC_ce matchIdealAuthHandshakeC_ce matchSentOPKC_ce matchSentNoOPKC_ce
  hkdfRoC_ce rootRoC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfHmKHRefine (
  checkBundleProvenanceExactC_ce)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthPrfMkKHRefine (
  dispatchAuthQEval_initPrin dispatchAuthQEval_corruptIK dispatchAuthQEval_genSPK
  dispatchAuthQEval_genOPK dispatchAuthQEval_sendOPK dispatchAuthQEval_sendNoOPK
  dispatchAuthQEval_recvOPK dispatchAuthQEval_recvNoOPK dispatchAuthQEval_roQuery
  dispatchAuthQEval_roRootQuery dispatchAuthQEval_revealDhSecrets dispatchAuthQEval_registerKey
  projVal_pair mem_support_bind_ret)

local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseSumV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-! ## Section 1: Small Support-Propagation Helpers -/

private theorem supp_ret {Γ : List PT} {t : PT} {e : Expr pqxdhOps Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : P (e.eval ρ)) :
    ∀ x ∈ support ((Comp.ret (I := pqPrimIface) e).eval ρ), P x := by
  intro x hx
  simp only [Comp.eval, mem_support_pure_iff] at hx
  exact hx ▸ h

private theorem supp_letV {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : ∀ x ∈ support ((k .zero).eval (.cons (e.eval ρ) ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x := by
  intro x hx
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.eval, pure_bind] at hx
  exact h x hx

private theorem supp_letV_any {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ}
    {P : t.denote → Prop} (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((letV e k).eval ρ), P x :=
  supp_letV (h (e.eval ρ))

private theorem supp_bindV {Γ : List PT} {a t : PT} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ}
    {P : t.denote → Prop}
    (h : ∀ u ∈ support (c.eval ρ), ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x := by
  intro x hx
  simp only [bindV, Comp.eval, mem_support_bind_iff] at hx
  obtain ⟨u, hu, hxu⟩ := hx
  exact h u hu x hxu

private theorem supp_ite {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h₁ : b.eval ρ = true → ∀ x ∈ support (c₁.eval ρ), P x)
    (h₂ : b.eval ρ = false → ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support ((Comp.ite b c₁ c₂).eval ρ), P x := by
  intro x hx
  simp only [Comp.eval] at hx
  cases hb : b.eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx; exact h₂ hb x hx
  · simp only [hb, ↓reduceIte] at hx; exact h₁ hb x hx

private theorem supp_caseOptV {Γ : List PT} {a t : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {cN : Comp pqxdhOps pqPrimIface Γ t}
    {cS : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hN : e.eval ρ = none → ∀ x ∈ support (cN.eval ρ), P x)
    (hS : ∀ u, e.eval ρ = some u → ∀ x ∈ support ((cS .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseOptV e cN cS).eval ρ), P x := by
  intro x hx
  simp only [caseOptV, Comp.eval] at hx
  cases he : e.eval ρ with
  | none => rw [he] at hx; exact hN he x hx
  | some u => rw [he] at hx; exact hS u he x hx

private theorem supp_caseSumV {Γ : List PT} {a b t : PT} {e : Expr pqxdhOps Γ (.sum a b)}
    {cL : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t}
    {cR : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hL : ∀ u, e.eval ρ = .inl u → ∀ x ∈ support ((cL .zero).eval (.cons u ρ)), P x)
    (hR : ∀ u, e.eval ρ = .inr u → ∀ x ∈ support ((cR .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((caseSumV e cL cR).eval ρ), P x := by
  intro x hx
  simp only [caseSumV, Comp.eval] at hx
  cases he : e.eval ρ with
  | inl u => rw [he] at hx; exact hL u he x hx
  | inr u => rw [he] at hx; exact hR u he x hx

private theorem supp_bind_any {Γ : List PT} {a t : PT} {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) t} {ρ : Env Γ}
    {P : t.denote → Prop}
    (h : ∀ u, ∀ x ∈ support ((k .zero).eval (.cons u ρ)), P x) :
    ∀ x ∈ support ((bindV c k).eval ρ), P x :=
  supp_bindV fun u _ => h u

private theorem supp_if_checkAuth (checkAuth : Bool) {Γ : List PT} {t : PT}
    {b : Expr pqxdhOps Γ .bool} {c₁ c₂ : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env Γ}
    {P : t.denote → Prop}
    (h₁ : ∀ x ∈ support (c₁.eval ρ), P x)
    (h₂ : ∀ x ∈ support (c₂.eval ρ), P x) :
    ∀ x ∈ support (((if checkAuth then fun body => Comp.ite b c₁ body else id) c₂).eval ρ), P x := by
  cases checkAuth
  · exact h₂
  · exact supp_ite (fun _ => h₁) (fun _ => h₂)

/-! ## Section 2: Reusable `m5IdealS` Preservation Lemmas for Shared M5 Building Blocks -/

/-- Projection of `idealSessions` from `recvFinishTagTy.denote`. -/
@[expose, reducible] def recvTagIdealS : recvFinishTagTy.denote → List idealAuthSessionTy.denote
  | .inl t => t.2.2.2.2.2.2.2.2.2
  | .inr t => t.2.2.2.2.2.2.2.2

theorem m5InitPrin1KeyB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5InitPrin1KeyB checkAuth K mst u (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5InitPrin1KeyB
  apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; rfl
  apply supp_ite
  · intro _; apply supp_ret; rfl
  intro _
  apply supp_bind_any; intro _
  apply supp_bind_any; intro _
  apply supp_ret; rfl

theorem m5CorruptB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5CorruptB checkAuth K mst u (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5CorruptB
  apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; rfl
  apply supp_caseOptV
  · intro _; apply supp_ret; rfl
  intro _ _
  apply supp_ret; rfl

theorem m5GenSpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5GenSpkB checkAuth K mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5GenSpkB
  apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; rfl
  apply supp_ite
  · intro _; apply supp_ret; rfl
  intro _
  apply supp_caseOptV
  · intro _; apply supp_ret; rfl
  intro _ _
  iterate 8 (apply supp_bind_any; intro _)
  apply supp_ret; rfl

theorem m5GenOpkB_idealS (checkAuth : Bool) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5GenOpkB checkAuth K mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5GenOpkB
  apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; rfl
  apply supp_ite
  · intro _; apply supp_ret; rfl
  intro _
  apply supp_bind_any; intro _
  apply supp_bind_any; intro _
  apply supp_ret; rfl

theorem m5RegisterB_idealS (checkAuth : Bool) {Γ₁ Γ₂ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5RegisterB checkAuth mst sk (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5RegisterB
  apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; rfl
  apply supp_ite
  · intro _; apply supp_ret; rfl
  intro _
  apply supp_bind_any; intro _
  apply supp_bind_any; intro _
  apply supp_ret; rfl

private theorem supp_bind_ret_eval_mem {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop} (h : ∀ u ∈ support (c.eval ρ), P (e.eval (.cons u ρ))) :
    ∀ p ∈ support ((Comp.bind c (.ret e)).eval ρ), P p := by
  intro p hp
  simp only [Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  exact h u hu

private theorem supp_bind_ret_eval {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ a) (e : Expr pqAtomicOps (a :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop} (h : ∀ u : a.denote, P (e.eval (.cons u ρ))) :
    ∀ p ∈ support ((Comp.bind c (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem c e ρ (fun u _ => h u)

private theorem m5AtomicIdealS_m5SetRoCacheE {Γ : List (Ty pqAtomicSig)}
    (m : Expr pqAtomicOps Γ authM5AtomicTy)
    (rc : Expr pqAtomicOps Γ (embedTy AuthM5KBase.roCacheLegTy)) (ρ : Env Γ) :
    m5AtomicIdealS ((AuthM5KBase.m5SetRoCacheE m rc).eval ρ) = m5AtomicIdealS (m.eval ρ) := by
  simp only [m5AtomicIdealS, m5IdealS, AuthM5KBase.m5SetRoCacheE, liftExpr2_eval,
    projVal_embedVal, m5SetBase, m5Upd, m5Hyb, ahsUpd, ahsMk, ahsIdealSessions,
    Expr.eval, Env.get]

private theorem m5AtomicIdealS_m5SetRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (m : Expr pqAtomicOps Γ authM5AtomicTy)
    (rc : Expr pqAtomicOps Γ (embedTy AuthM5KBase.rootRoCacheLegTy)) (ρ : Env Γ) :
    m5AtomicIdealS ((AuthM5KBase.m5SetRootRoCacheE m rc).eval ρ) = m5AtomicIdealS (m.eval ρ) := by
  simp only [m5AtomicIdealS, m5IdealS, AuthM5KBase.m5SetRootRoCacheE, liftExpr2_eval,
    projVal_embedVal, m5SetBase, m5Upd, m5Hyb, ahsUpd, ahsMk, ahsIdealSessions,
    Expr.eval, Env.get]

private theorem supp_let_bind_ret {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {t a b : Ty pqAtomicSig}
    (e₁ : Expr pqAtomicOps Γ t) (c : Comp pqAtomicOps I (t :: Γ) a)
    (e₂ : Expr pqAtomicOps (a :: t :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop} (h : ∀ u : a.denote, P (e₂.eval (.cons u (.cons (e₁.eval ρ) ρ)))) :
    ∀ p ∈ support ((Comp.bind (.ret e₁) (.bind c (.ret e₂))).eval ρ), P p := by
  intro p hp
  rw [Comp.eval, Comp.eval, pure_bind] at hp
  exact supp_bind_ret_eval c e₂ (.cons (e₁.eval ρ) ρ) h p hp

private theorem supp_let_ite_ret_bind_ret {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    {t a b : Ty pqAtomicSig}
    (e₁ : Expr pqAtomicOps Γ t) (cond : Expr pqAtomicOps (t :: Γ) .bool)
    (eT : Expr pqAtomicOps (t :: Γ) b) (c : Comp pqAtomicOps I (t :: Γ) a)
    (e₂ : Expr pqAtomicOps (a :: t :: Γ) b)
    (ρ : Env Γ) {P : b.denote → Prop}
    (hT : P (eT.eval (.cons (e₁.eval ρ) ρ)))
    (hF : ∀ u : a.denote, P (e₂.eval (.cons u (.cons (e₁.eval ρ) ρ)))) :
    ∀ p ∈ support ((Comp.bind (.ret e₁) (.ite cond (.ret eT) (.bind c (.ret e₂)))).eval ρ), P p := by
  intro p hp
  rw [Comp.eval, Comp.eval, pure_bind, Comp.eval] at hp
  split at hp
  · rw [Comp.eval, mem_support_pure_iff] at hp; rw [hp]; exact hT
  · exact supp_bind_ret_eval c e₂ (.cons (e₁.eval ρ) ρ) hF p hp

theorem roM5ShadowArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    ∀ p ∈ support ((roM5ShadowArmC A checkAuth cap msE secE).eval ρ),
      m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  cases checkAuth
  · dsimp only [roM5ShadowArmC]; simp only [Bool.false_eq_true, ↓reduceIte]
    with_reducible
      refine supp_let_bind_ret _ _ _ ρ
        (P := fun (p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote) =>
          m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ)) ?_
    intro u
    simpa only [m5ShadowIdealS, Expr.eval, Env.get, Expr.v0, Expr.v1] using
      m5AtomicIdealS_m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))
        (.cons u (.cons ((msE.pair secE).eval ρ) ρ))
  · dsimp only [roM5ShadowArmC]; simp only [↓reduceIte]
    with_reducible
      refine supp_let_ite_ret_bind_ret _ _ _ _ _ ρ
        (P := fun (p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote) =>
          m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ)) ?_ ?_
    · rfl
    · intro u
      simpa only [m5ShadowIdealS, Expr.eval, Env.get, Expr.v0, Expr.v1] using
        m5AtomicIdealS_m5SetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))
          (.cons u (.cons ((msE.pair secE).eval ρ) ρ))

theorem roRootM5ShadowArmC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) :
    ∀ p ∈ support ((roRootM5ShadowArmC A checkAuth cap msE inpE).eval ρ),
      m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ) := by
  cases checkAuth
  · dsimp only [roRootM5ShadowArmC]; simp only [Bool.false_eq_true, ↓reduceIte]
    with_reducible
      refine supp_let_bind_ret _ _ _ ρ
        (P := fun (p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote) =>
          m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ)) ?_
    intro u
    simpa only [m5ShadowIdealS, Expr.eval, Env.get, Expr.v0, Expr.v1] using
      m5AtomicIdealS_m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))
        (.cons u (.cons ((msE.pair inpE).eval ρ) ρ))
  · dsimp only [roRootM5ShadowArmC]; simp only [↓reduceIte]
    with_reducible
      refine supp_let_ite_ret_bind_ret _ _ _ _ _ ρ
        (P := fun (p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote) =>
          m5ShadowIdealS p.2 = m5ShadowIdealS (msE.eval ρ)) ?_ ?_
    · rfl
    · intro u
      simpa only [m5ShadowIdealS, Expr.eval, Env.get, Expr.v0, Expr.v1] using
        m5AtomicIdealS_m5SetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))
          (.cons u (.cons ((msE.pair inpE).eval ρ) ρ))

theorem syncM5ShadowRespC_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) :
    ∀ p ∈ support ((syncM5ShadowRespC (I := I) cap rsmE roBothE).eval ρ),
      m5ShadowIdealS p.2 = m5AtomicIdealS (rsmE.eval ρ).2 := by
  dsimp only [syncM5ShadowRespC]
  with_reducible
    refine supp_let_bind_ret _ _ _ ρ
      (P := fun (p : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote) =>
        m5ShadowIdealS p.2 = m5AtomicIdealS (rsmE.eval ρ).2) ?_
  intro _
  rfl

attribute [local irreducible] SplitRo.AvlRoTableDefs.avlInsertAtPathC in
private theorem syncRoHeadB192C_eval_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (l1 : Expr pqAtomicOps Γ₁ AuthCoreK.roListAtomicTy) (t1 : Expr pqAtomicOps Γ₁ AuthCoreK.roAvlTy)
    (l2 : Expr pqAtomicOps Γ₂ AuthCoreK.roListAtomicTy) (t2 : Expr pqAtomicOps Γ₂ AuthCoreK.roAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hl : l1.eval ρ₁ = l2.eval ρ₂) (ht : t1.eval ρ₁ = t2.eval ρ₂) :
    (AuthCoreK.syncRoHeadB192C (I := I) cap l1 t1).eval ρ₁ =
      (AuthCoreK.syncRoHeadB192C (I := I) cap l2 t2).eval ρ₂ := by
  dsimp only [AuthCoreK.syncRoHeadB192C]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]; rw [hl, ht]
  dsimp only [Comp.eval, AuthCoreK.listHeadOptE, Expr.eval, Expr.v0, Env.get]
  cases l2.eval ρ₂ with
  | nil => rfl
  | cons hd tl =>
    simp only [List.take, List.find?, pure_bind, Env.get, Expr.v1]
    refine congrArg₂ Bind.bind ?_ (funext fun sr => ?_)
    · simp only [SplitRo.AvlRoTableDefs.avlSearchB192C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, SplitRo.AvlRoTableDefs.avlRootE, SplitRo.AvlRoTableDefs.avlShapeE,
        SplitRo.AvlRoTableDefs.avlKvE]
    · cases sr.1 with
      | some _ => rfl
      | none =>
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        symm
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        congr 1

attribute [local irreducible] SplitRo.AvlRoTableDefs.avlInsertAtPathC in
private theorem syncRoHeadPair32C_eval_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (l1 : Expr pqAtomicOps Γ₁ AuthCoreK.roRootListAtomicTy) (t1 : Expr pqAtomicOps Γ₁ AuthCoreK.roRootAvlTy)
    (l2 : Expr pqAtomicOps Γ₂ AuthCoreK.roRootListAtomicTy) (t2 : Expr pqAtomicOps Γ₂ AuthCoreK.roRootAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hl : l1.eval ρ₁ = l2.eval ρ₂) (ht : t1.eval ρ₁ = t2.eval ρ₂) :
    (AuthCoreK.syncRoHeadPair32C (I := I) cap l1 t1).eval ρ₁ =
      (AuthCoreK.syncRoHeadPair32C (I := I) cap l2 t2).eval ρ₂ := by
  dsimp only [AuthCoreK.syncRoHeadPair32C]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]; rw [hl, ht]
  dsimp only [Comp.eval, AuthCoreK.listHeadOptE, Expr.eval, Expr.v0, Env.get]
  cases l2.eval ρ₂ with
  | nil => rfl
  | cons hd tl =>
    simp only [List.take, List.find?, pure_bind, Env.get, Expr.v1]
    refine congrArg₂ Bind.bind ?_ (funext fun sr => ?_)
    · simp only [SplitRo.AvlRoTableDefs.avlSearchPair32C, Comp.eval, Expr.eval, pure_bind, Env.get,
        Expr.v0, Expr.v1, Expr.v2, SplitRo.AvlRoTableDefs.avlRootE, SplitRo.AvlRoTableDefs.avlShapeE,
        SplitRo.AvlRoTableDefs.avlKvE, SplitRo.AvlRoTableDefs.orBoolE]
    · cases sr.1 with
      | some _ => rfl
      | none =>
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        symm
        rw [SplitRo.AvlRoTableSpec.avlInsertAtPathC_eval_congr]
        congr 1

theorem syncM5ShadowRespC_eval_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (rsm1 : Expr pqAtomicOps Γ₁ (.prod authRespAtomicTy authM5AtomicTy))
    (rb1 : Expr pqAtomicOps Γ₁ roBothAvlTy)
    (rsm2 : Expr pqAtomicOps Γ₂ (.prod authRespAtomicTy authM5AtomicTy))
    (rb2 : Expr pqAtomicOps Γ₂ roBothAvlTy)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hrsm : rsm1.eval ρ₁ = rsm2.eval ρ₂)
    (hrb : rb1.eval ρ₁ = rb2.eval ρ₂) :
    (syncM5ShadowRespC (I := I) cap rsm1 rb1).eval ρ₁ =
      (syncM5ShadowRespC (I := I) cap rsm2 rb2).eval ρ₂ := by
  dsimp only [syncM5ShadowRespC, AuthCoreK.syncRoBothC]
  rw [Comp.eval, Comp.eval, Comp.eval, Comp.eval, pure_bind, pure_bind]
  dsimp only [Expr.eval]; rw [hrsm, hrb]
  simp only [Comp.eval, Expr.eval, pure_bind]
  have hRo : (AuthM5KBase.m5RoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₁) =
      (AuthM5KBase.m5RoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₂) := by
    rw [AuthM5KBaseSim.m5RoCacheE_eval, AuthM5KBaseSim.m5RoCacheE_eval]; rfl
  have hRt : (AuthM5KBase.m5RootRoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₁) =
      (AuthM5KBase.m5RootRoCacheE (.snd (.fst Expr.v0))).eval (.cons (rsm2.eval ρ₂, rb2.eval ρ₂) ρ₂) := by
    rw [AuthM5KBaseSim.m5RootRoCacheE_eval, AuthM5KBaseSim.m5RootRoCacheE_eval]; rfl
  rw [hRo, hRt]
  refine congrArg₂ Bind.bind ?_ (funext fun _ => rfl)
  refine congrArg₂ Bind.bind (syncRoHeadB192C_eval_eq cap _ _ _ _ _ _ rfl rfl) (funext fun _ => ?_)
  refine congrArg₂ Bind.bind (syncRoHeadPair32C_eval_eq cap _ _ _ _ _ _ rfl rfl) (funext fun _ => rfl)

attribute [local irreducible] AuthM5KBase.syncM5ShadowRespC AuthM5KBase.roM5ShadowArmC
  AuthM5KBase.roRootM5ShadowArmC

theorem syncM5ShadowRespC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface pqAtomicSig T} (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy)
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5AtomicIdealS (rsmE.eval ρ).2 → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (syncM5ShadowRespC (I := I) cap rsmE roBothE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (syncM5ShadowRespC (I := I) cap rsmE roBothE) e ρ
    (fun w hw => h w (syncM5ShadowRespC_idealS (I := I) cap rsmE roBothE ρ w hw))

theorem roM5ShadowArmC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5ShadowIdealS (msE.eval ρ) → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (roM5ShadowArmC A checkAuth cap msE secE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (roM5ShadowArmC A checkAuth cap msE secE) e ρ
    (fun w hw => h w (roM5ShadowArmC_idealS A checkAuth cap msE secE ρ w hw))

theorem roRootM5ShadowArmC_bind_ret_idealS {ι : Type} {T : OracleSpec.{0, 0} ι} (A : AtomicIface T)
    (checkAuth : Bool) (cap : ℕ) {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (e : Expr pqAtomicOps (.prod authRespAtomicTy authM5ShadowStTy :: Γ) b) (ρ : Env Γ)
    {P : b.denote → Prop}
    (h : ∀ w : (Ty.prod authRespAtomicTy authM5ShadowStTy).denote,
      m5ShadowIdealS w.2 = m5ShadowIdealS (msE.eval ρ) → P (e.eval (.cons w ρ))) :
    ∀ p ∈ support ((Comp.bind (roRootM5ShadowArmC A checkAuth cap msE inpE) (.ret e)).eval ρ), P p :=
  supp_bind_ret_eval_mem (roRootM5ShadowArmC A checkAuth cap msE inpE) e ρ
    (fun w hw => h w (roRootM5ShadowArmC_idealS A checkAuth cap msE inpE ρ w hw))

theorem prepareAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ p? ∈ support ((prepareAuthM5RecvKC checkAuth S K_on opk mst x (Δ := Δ)).eval ρ),
      match p? with
      | none => True
      | some p =>
        p.2.2.2.2.2.2.2.2.2.2.1.2.2.2 = m5IdealS ((v mst).eval ρ) ∧
        recvTagIdealS p.2.2.2.2.2.2.2.2.2.2.2 = m5IdealS ((v mst).eval ρ) := by
  unfold prepareAuthM5RecvKC
  apply supp_letV; apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; trivial
  iterate 3 apply supp_letV
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_bind_any; intro _
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_caseOptV
  · intro _; apply supp_ret; trivial
  intro _ _
  apply supp_caseOptV
  · intro _; apply supp_ret; trivial
  intro _ _
  iterate 3 apply supp_letV
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iterate 2 (apply supp_bind_any; intro _)
    apply supp_ite
    · intro _; apply supp_ret; trivial
    intro _
    apply supp_bind_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret; trivial
    intro _ _
    iterate 2 apply supp_letV
    iterate 3 (apply supp_bind_any; intro _)
    apply supp_letV
    iterate 2 (apply supp_bind_any; intro _)
    iterate 5 apply supp_letV
    iterate 2 (apply supp_bind_any; intro _)
    iterate 2 apply supp_letV
    apply supp_ret; exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte]
    apply supp_caseOptV
    · intro _; apply supp_ret; trivial
    intro _ _
    apply supp_letV
    apply supp_ite
    · intro _; apply supp_ret; trivial
    intro _
    iterate 2 (apply supp_bind_any; intro _)
    apply supp_ite
    · intro _; apply supp_ret; trivial
    intro _
    apply supp_bind_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret; trivial
    intro _ _
    iterate 2 apply supp_letV
    iterate 4 (apply supp_bind_any; intro _)
    apply supp_letV
    iterate 2 (apply supp_bind_any; intro _)
    iterate 5 apply supp_letV
    iterate 2 (apply supp_bind_any; intro _)
    iterate 2 apply supp_letV
    apply supp_ret; exact ⟨rfl, rfl⟩

theorem finishAuthM5RecvKC_idealS (checkAuth : Bool) (S : Setup) (K_on : ℕ)
    {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (schedRes : Expr pqxdhOps Δ m5RecvSchedResTy) [Ext Γ₁ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((finishAuthM5RecvKC checkAuth S K_on tag schedRes (Δ := Δ)).eval ρ),
      m5IdealS r.2 = recvTagIdealS ((v tag).eval ρ) := by
  unfold finishAuthM5RecvKC
  iterate 6 (apply supp_letV_any; intro _)
  apply supp_caseSumV
  · intro u hu
    have hu' : ρ.get (Ext.wk tag) = .inl u := by
      simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hu
    iterate 6 (apply supp_letV_any; intro _)
    apply supp_letV
    apply supp_letV_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    intro _ _
    iterate 5 (apply supp_letV_any; intro _)
    apply supp_bind_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    intro _ _
    apply supp_ite
    · intro _
      apply supp_letV_any; intro _
      apply supp_bind_any; intro _
      apply supp_letV_any; intro _
      apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    · intro _
      apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
  · intro u hu
    have hu' : ρ.get (Ext.wk tag) = .inr u := by
      simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hu
    iterate 5 (apply supp_letV_any; intro _)
    apply supp_letV
    apply supp_letV_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    intro _ _
    iterate 4 (apply supp_letV_any; intro _)
    apply supp_bind_any; intro _
    apply supp_caseOptV
    · intro _; apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    intro _ _
    apply supp_ite
    · intro _
      apply supp_letV_any; intro _
      apply supp_bind_any; intro _
      apply supp_letV_any; intro _
      apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']
    · intro _
      apply supp_ret
      simp only [m5IdealS, recvTagIdealS, ahsIdealSessions, Expr.eval, v,
        ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero, hu']

/-! ## Section 3: Cross-Context Congruence (`ceAuto`) & Subroutine `primElim0` Refinements -/

private theorem m5IdealS_m5CpaEraseEventsE {Γ : List PT}
    (m : Expr pqxdhOps Γ authM5StateTy) (ρ : Env Γ) :
    m5IdealS ((m5CpaEraseEventsE m).eval ρ) = m5IdealS (m.eval ρ) := rfl

section CrossCtx

private theorem evalIdealRootCacheKC_ce (K_on : ℕ) {Γ' Γ : List PT} {ρ' : Env Γ'} {ρ : Env Γ}
    {irc' : Expr pqxdhOps Γ' _} {irc : Expr pqxdhOps Γ _}
    {sid' : Expr pqxdhOps Γ' _} {sid : Expr pqxdhOps Γ _}
    {dh' : Expr pqxdhOps Γ' _} {dh : Expr pqxdhOps Γ _}
    (h1 : irc'.eval ρ' = irc.eval ρ) (h2 : sid'.eval ρ' = sid.eval ρ)
    (h3 : dh'.eval ρ' = dh.eval ρ) :
    (evalIdealRootCacheKC K_on irc' sid' dh').eval ρ' =
      (evalIdealRootCacheKC K_on irc sid dh).eval ρ := by
  unfold evalIdealRootCacheKC; ceAuto []

private theorem finishRecvG3_7TailKC_ce {Γ' Γ : List PT} {ρ' : Env Γ'} {ρ : Env Γ}
    {dk' : Expr pqxdhOps Γ' _} {dk : Expr pqxdhOps Γ _}
    {rk' : Expr pqxdhOps Γ' _} {rk : Expr pqxdhOps Γ _}
    {ms' : Expr pqxdhOps Γ' _} {ms : Expr pqxdhOps Γ _}
    {c1' : Expr pqxdhOps Γ' _} {c1 : Expr pqxdhOps Γ _}
    {ad' : Expr pqxdhOps Γ' _} {ad : Expr pqxdhOps Γ _}
    {pq' : Expr pqxdhOps Γ' _} {pq : Expr pqxdhOps Γ _}
    {ct' : Expr pqxdhOps Γ' _} {ct : Expr pqxdhOps Γ _}
    {rc' : Expr pqxdhOps Γ' _} {rc : Expr pqxdhOps Γ _}
    {rrc' : Expr pqxdhOps Γ' _} {rrc : Expr pqxdhOps Γ _}
    {irc' : Expr pqxdhOps Γ' _} {irc : Expr pqxdhOps Γ _}
    {mkc' : Expr pqxdhOps Γ' _} {mkc : Expr pqxdhOps Γ _}
    (h1 : dk'.eval ρ' = dk.eval ρ) (h2 : rk'.eval ρ' = rk.eval ρ)
    (h3 : ms'.eval ρ' = ms.eval ρ) (h4 : c1'.eval ρ' = c1.eval ρ)
    (h5 : ad'.eval ρ' = ad.eval ρ) (h6 : pq'.eval ρ' = pq.eval ρ)
    (h7 : ct'.eval ρ' = ct.eval ρ) (h8 : rc'.eval ρ' = rc.eval ρ)
    (h9 : rrc'.eval ρ' = rrc.eval ρ) (h10 : irc'.eval ρ' = irc.eval ρ)
    (h11 : mkc'.eval ρ' = mkc.eval ρ) :
    (finishRecvG3_7TailKC dk' rk' ms' c1' ad' pq' ct' rc' rrc' irc' mkc').eval ρ' =
      (finishRecvG3_7TailKC dk rk ms c1 ad pq ct rc rrc irc mkc).eval ρ := by
  unfold finishRecvG3_7TailKC; ceAuto []

private theorem evalRecvScheduleForcedNoneKC_ce (K_on K_ro : ℕ)
    {Γ₁' Γ₂' Δ' Γ₁ Γ₂ Δ : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {mst' : Var Γ₁' authM5StateTy} {p' : Var Γ₂' preparedM5RecvTy}
    {mst : Var Γ₁ authM5StateTy} {p : Var Γ₂ preparedM5RecvTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hp : (v p' (Δ := Δ')).eval ρ' = (v p (Δ := Δ)).eval ρ) :
    (evalRecvScheduleForcedNoneKC K_on K_ro mst' p').eval ρ' =
      (evalRecvScheduleForcedNoneKC K_on K_ro mst p).eval ρ := by
  unfold evalRecvScheduleForcedNoneKC
  ceAuto [hkdfRoC_ce, rootRoC_ce, evalIdealRootCacheKC_ce, finishRecvG3_7TailKC_ce]

set_option maxHeartbeats 600000 in
private theorem finishAuthM5RecvKC_ce (S : Setup) (K_on : ℕ)
    {Γ₁' Δ' Γ₁ Δ : List PT} [Ext Γ₁' Δ'] [Ext Γ₁ Δ]
    {tag' : Var Γ₁' recvFinishTagTy} {sr' : Expr pqxdhOps Δ' m5RecvSchedResTy}
    {tag : Var Γ₁ recvFinishTagTy} {sr : Expr pqxdhOps Δ m5RecvSchedResTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (ht : (v tag' (Δ := Δ')).eval ρ' = (v tag (Δ := Δ)).eval ρ)
    (hs : sr'.eval ρ' = sr.eval ρ) :
    (finishAuthM5RecvKC false S K_on tag' sr').eval ρ' =
      (finishAuthM5RecvKC false S K_on tag sr).eval ρ := by
  unfold finishAuthM5RecvKC
  ceAuto [findHonestC_ce, matchSentOPKC_ce, matchSentNoOPKC_ce]

set_option maxHeartbeats 600000 in
private theorem prepareAuthM5RecvKC_ce (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁' Γ₂' Δ' Γ₁ Γ₂ Δ : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {mst' : Var Γ₁' authM5StateTy} {x' : Var Γ₂' recvQTy}
    {mst : Var Γ₁ authM5StateTy} {x : Var Γ₂ recvQTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hx : (v x' (Δ := Δ')).eval ρ' = (v x (Δ := Δ)).eval ρ) :
    (prepareAuthM5RecvKC false S K_on opk mst' x').eval ρ' =
      (prepareAuthM5RecvKC false S K_on opk mst x).eval ρ := by
  cases opk
  all_goals
    unfold prepareAuthM5RecvKC
    ceAuto [koskSenderOkC_ce, findHonestC_ce, matchIdealAuthHandshakeC_ce]

set_option maxHeartbeats 600000 in
private theorem prepareAuthM5SendKC_ce (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁' Γ₂' Δ' Γ₁ Γ₂ Δ : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {id' : Expr pqxdhOps Δ' .bool} {idE : Expr pqxdhOps Δ .bool}
    {mst' : Var Γ₁' authM5StateTy} {x' : Var Γ₂' sendQTy}
    {mst : Var Γ₁ authM5StateTy} {x : Var Γ₂ sendQTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hi : id'.eval ρ' = idE.eval ρ)
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hx : (v x' (Δ := Δ')).eval ρ' = (v x (Δ := Δ)).eval ρ) :
    (prepareAuthM5SendKC false S K_on K_ro opk id' mst' x').eval ρ' =
      (prepareAuthM5SendKC false S K_on K_ro opk idE mst x).eval ρ := by
  cases opk
  all_goals
    unfold prepareAuthM5SendKC
    ceAuto [findHonestC_ce, koskBundleOkC_ce, resolveSigPkC_ce,
      checkBundleProvenanceExactC_ce, checkBundleSpkHonIdealC_ce, hkdfRoC_ce, rootRoC_ce]

private theorem m5CpaSampleCkKC_ce {Γ' Γ : List PT} {ρ' : Env Γ'} {ρ : Env Γ}
    {b' : Expr pqxdhOps Γ' .bool} {b : Expr pqxdhOps Γ .bool}
    {c' : Expr pqxdhOps Γ' (B 32)} {c : Expr pqxdhOps Γ (B 32)}
    (hb : b'.eval ρ' = b.eval ρ) (hc : c'.eval ρ' = c.eval ρ) :
    (m5CpaSampleCkKC b' c').eval ρ' = (m5CpaSampleCkKC b c).eval ρ := by
  unfold m5CpaSampleCkKC; ceAuto []

private theorem m5CpaRecvKC_ce (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁' Γ₂' Δ' Γ₁ Γ₂ Δ : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    {mst' : Var Γ₁' authM5StateTy} {x' : Var Γ₂' recvQTy}
    {mst : Var Γ₁ authM5StateTy} {x : Var Γ₂ recvQTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hx : (v x' (Δ := Δ')).eval ρ' = (v x (Δ := Δ)).eval ρ) :
    (m5CpaRecvKC S K_on K_ro opk mst' x').eval ρ' =
      (m5CpaRecvKC S K_on K_ro opk mst x).eval ρ := by
  unfold m5CpaRecvKC
  ceAuto [prepareAuthM5RecvKC_ce, evalRecvScheduleForcedNoneKC_ce, finishAuthM5RecvKC_ce]

private theorem m5CpaEraseEventsE_ce {Γ₁ Γ₂ : List PT} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    {m₁ : Expr pqxdhOps Γ₁ authM5StateTy} {m₂ : Expr pqxdhOps Γ₂ authM5StateTy}
    (h : m₁.eval ρ₁ = m₂.eval ρ₂) :
    (m5CpaEraseEventsE m₁).eval ρ₁ = (m5CpaEraseEventsE m₂).eval ρ₂ := by
  unfold m5CpaEraseEventsE
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet, v, ext_step_wk, ext_refl_wk,
    Expr.eval, get_cons_zero, get_cons_succ, h]
  rfl

private theorem finishAuthM5SendNoPE_ce {Γ' Γ : List PT} {ρ' : Env Γ'} {ρ : Env Γ}
    {p' : Expr pqxdhOps Γ' preparedM5SendTy} {p : Expr pqxdhOps Γ preparedM5SendTy}
    {ms' : Expr pqxdhOps Γ' (B 32)} {ms : Expr pqxdhOps Γ (B 32)}
    {c1' : Expr pqxdhOps Γ' (B 32)} {c1 : Expr pqxdhOps Γ (B 32)}
    {sa' : Expr pqxdhOps Γ' (.opt (B 32))} {sa : Expr pqxdhOps Γ (.opt (B 32))}
    {pq' : Expr pqxdhOps Γ' (B authMaxWireLen)} {pq : Expr pqxdhOps Γ (B authMaxWireLen)}
    {mk' : Expr pqxdhOps Γ' _} {mk : Expr pqxdhOps Γ _}
    {ad' : Expr pqxdhOps Γ' (B 8318)} {ad : Expr pqxdhOps Γ (B 8318)}
    {ct' : Expr pqxdhOps Γ' (B authMaxWireLen)} {ct : Expr pqxdhOps Γ (B authMaxWireLen)}
    {mp' : Expr pqxdhOps Γ' (B authMaxMsgLen)} {mp : Expr pqxdhOps Γ (B authMaxMsgLen)}
    {m' : Expr pqxdhOps Γ' authM5StateTy} {m : Expr pqxdhOps Γ authM5StateTy}
    (h1 : p'.eval ρ' = p.eval ρ) (h2 : ms'.eval ρ' = ms.eval ρ)
    (h3 : c1'.eval ρ' = c1.eval ρ) (h4 : sa'.eval ρ' = sa.eval ρ)
    (h5 : pq'.eval ρ' = pq.eval ρ) (h6 : mk'.eval ρ' = mk.eval ρ)
    (h7 : ad'.eval ρ' = ad.eval ρ) (h8 : ct'.eval ρ' = ct.eval ρ)
    (h9 : mp'.eval ρ' = mp.eval ρ) (h10 : m'.eval ρ' = m.eval ρ) :
    (finishAuthM5SendNoPE p' ms' c1' sa' pq' mk' ad' ct' mp' m').eval ρ' =
      (finishAuthM5SendNoPE p ms c1 sa pq mk ad ct mp m).eval ρ := by
  unfold finishAuthM5SendNoPE; ceAuto []

private theorem m5CpaFinishNormalSendKC_ce
    {Γ₁' Γ₂' Γ₃' Δ' Γ₁ Γ₂ Γ₃ Δ : List PT}
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    {p' : Var Γ₁' preparedM5SendTy} {mst' : Var Γ₂' authM5StateTy} {mt' : Var Γ₃' m5CpaMetaTy}
    {p : Var Γ₁ preparedM5SendTy} {mst : Var Γ₂ authM5StateTy} {mt : Var Γ₃ m5CpaMetaTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hp : (v p' (Δ := Δ')).eval ρ' = (v p (Δ := Δ)).eval ρ)
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hmt : (v mt' (Δ := Δ')).eval ρ' = (v mt (Δ := Δ)).eval ρ) :
    (m5CpaFinishNormalSendKC p' mst' mt').eval ρ' = (m5CpaFinishNormalSendKC p mst mt).eval ρ := by
  unfold m5CpaFinishNormalSendKC
  ceAuto [m5CpaSampleCkKC_ce, finishAuthM5SendNoPE_ce, m5CpaEraseEventsE_ce]

private theorem m5CpaFinishPreSendKC_ce
    {Γ₁' Γ₂' Γ₃' Δ' Γ₁ Γ₂ Γ₃ Δ : List PT}
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    {p' : Var Γ₁' preparedM5SendTy} {mst' : Var Γ₂' authM5StateTy} {mt' : Var Γ₃' m5CpaMetaTy}
    {p : Var Γ₁ preparedM5SendTy} {mst : Var Γ₂ authM5StateTy} {mt : Var Γ₃ m5CpaMetaTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hp : (v p' (Δ := Δ')).eval ρ' = (v p (Δ := Δ)).eval ρ)
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hmt : (v mt' (Δ := Δ')).eval ρ' = (v mt (Δ := Δ)).eval ρ) :
    (m5CpaFinishPreSendKC p' mst' mt').eval ρ' = (m5CpaFinishPreSendKC p mst mt).eval ρ := by
  unfold m5CpaFinishPreSendKC
  ceAuto [m5CpaSampleCkKC_ce, finishAuthM5SendNoPE_ce, m5CpaEraseEventsE_ce]

private theorem m5CpaSendPreKC_ce (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁' Γ₂' Γ₃' Δ' Γ₁ Γ₂ Γ₃ Δ : List PT}
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    {mst' : Var Γ₁' authM5StateTy} {mt' : Var Γ₂' m5CpaMetaTy} {x' : Var Γ₃' sendQTy}
    {mst : Var Γ₁ authM5StateTy} {mt : Var Γ₂ m5CpaMetaTy} {x : Var Γ₃ sendQTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hmt : (v mt' (Δ := Δ')).eval ρ' = (v mt (Δ := Δ)).eval ρ)
    (hx : (v x' (Δ := Δ')).eval ρ' = (v x (Δ := Δ)).eval ρ) :
    (m5CpaSendPreKC S K_on K_ro opk mst' mt' x').eval ρ' =
      (m5CpaSendPreKC S K_on K_ro opk mst mt x).eval ρ := by
  cases opk
  all_goals
    unfold m5CpaSendPreKC
    ceAuto [prepareAuthM5SendKC_ce, m5CpaFinishPreSendKC_ce]

private theorem m5CpaSendPostKC_ce (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁' Γ₂' Γ₃' Δ' Γ₁ Γ₂ Γ₃ Δ : List PT}
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ'] [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    {mst' : Var Γ₁' authM5StateTy} {mt' : Var Γ₂' m5CpaMetaTy} {x' : Var Γ₃' sendQTy}
    {mst : Var Γ₁ authM5StateTy} {mt : Var Γ₂ m5CpaMetaTy} {x : Var Γ₃ sendQTy}
    {ρ' : Env Δ'} {ρ : Env Δ}
    (hm : (v mst' (Δ := Δ')).eval ρ' = (v mst (Δ := Δ)).eval ρ)
    (hmt : (v mt' (Δ := Δ')).eval ρ' = (v mt (Δ := Δ)).eval ρ)
    (hx : (v x' (Δ := Δ')).eval ρ' = (v x (Δ := Δ)).eval ρ) :
    (m5CpaSendPostKC S K_on K_ro opk mst' mt' x').eval ρ' =
      (m5CpaSendPostKC S K_on K_ro opk mst mt x).eval ρ := by
  cases opk
  all_goals
    unfold m5CpaSendPostKC
    ceAuto [prepareAuthM5SendKC_ce, m5CpaFinishNormalSendKC_ce]

end CrossCtx

attribute [local irreducible] AuthM5KBase.finishAuthM5SendNoPE AuthM5KBaseH.finishAuthM5SendNoPHC
  AuthM5KCpa.m5CpaEraseEventsE

private theorem cpa_bindV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} (c : Comp pqxdhOps I Γ α)
    (k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β) (ρ : Env Γ) :
    (bindV c k).eval ρ = c.eval ρ >>= fun a => (k .zero).eval (.cons a ρ) := rfl

private theorem cpa_letV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} (e : Expr pqxdhOps Γ α)
    (k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β) (ρ : Env Γ) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind]

private theorem cpa_caseOptV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {α β : PT} (e : Expr pqxdhOps Γ (.opt α))
    (cN : Comp pqxdhOps I Γ β) (cS : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β) (ρ : Env Γ) :
    (caseOptV e cN cS).eval ρ =
      match e.eval ρ with | none => cN.eval ρ | some a => (cS .zero).eval (.cons a ρ) := by
  dsimp only [caseOptV, Comp.eval]; cases e.eval ρ <;> rfl

private theorem cpa_ite_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {β : PT} (b : Expr pqxdhOps Γ .bool)
    (cT cF : Comp pqxdhOps I Γ β) (ρ : Env Γ) :
    (Comp.ite b cT cF).eval ρ = if b.eval ρ = true then cT.eval ρ else cF.eval ρ := rfl

private theorem m5CpaRecvKC_idealS (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ r ∈ support ((m5CpaRecvKC S K_on K_ro opk mst x (Δ := Δ)).eval ρ),
      m5IdealS r.2 = m5IdealS ((v mst).eval ρ) := by
  unfold m5CpaRecvKC
  refine supp_bindV fun prep? hprep? => ?_
  have hPrep := prepareAuthM5RecvKC_idealS false S K_on opk mst x ρ prep? hprep?
  refine supp_caseOptV (fun _ => supp_ret rfl) ?_
  intro prep hEq
  have hEq' : prep? = some prep := by
    simpa [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero] using hEq
  subst hEq'
  dsimp only at hPrep
  apply supp_letV
  apply supp_bind_any; intro _
  apply supp_letV
  refine supp_bindV fun res hres => ?_
  have hFin := finishAuthM5RecvKC_idealS false S K_on _ _ _ res hres
  apply supp_ret
  simp only [m5IdealS_m5CpaEraseEventsE, Expr.eval, v, ext_step_wk, ext_refl_wk,
    get_cons_succ, get_cons_zero] at hFin ⊢
  exact hFin.trans hPrep.2

private theorem m5CpaRecvHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaRecvHC S K_on K_ro opk mst x sh (Δ := Δ)).eval ρ) =
      simulateQ (primElim0 P) ((m5CpaRecvKC S K_on K_ro opk mst x (Δ := Δ)).eval ρ) := by
  unfold m5CpaRecvHC m5CpaRecvKC
  unfold_vhelpers
  simp only [Comp.eval, simulateQ_bind]
  rw [prepareAuthM5RecvHC_elim P false S K_on opk mst x sh ρ hSh]

private theorem m5CpaFinishNormalSendHC_elim (P : Primitives)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaFinishNormalSendHC p mst metaV sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5CpaFinishNormalSendKC p mst metaV (Δ := Δ)).eval ρ) := by
  unfold m5CpaFinishNormalSendHC m5CpaFinishNormalSendKC
  rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun ckP => ?_
  rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun sp? => ?_
  rw [cpa_caseOptV_eval, cpa_caseOptV_eval]
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [Comp.eval, simulateQ_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (by
      simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE,
        v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
  | some sp =>
    dsimp only
    rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
    refine bind_congr fun mk => ?_
    rw [cpa_letV_eval, cpa_letV_eval, cpa_bindV_eval, cpa_bindV_eval,
      simulateQ_bind, simulateQ_bind, map_bind]
    refine bind_congr fun ct => ?_
    rw [cpa_bindV_eval, cpa_letV_eval, simulateQ_bind]
    rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
    simp only [pure_bind, Comp.eval, simulateQ_pure, map_pure]
    generalize (finishAuthM5SendNoPE _ _ _ _ _ _ _ _ _ _).eval _ = rsm
    refine congrArg pure (Prod.ext (Prod.ext (Prod.ext rfl (m5CpaEraseEventsE_ce rfl)) rfl) ?_)
    simp only [Expr.eval, get_cons_zero]
    rw [m5IdealS_m5CpaEraseEventsE]; rfl

private theorem m5CpaFinishPreSendHC_elim (P : Primitives)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (metaV : Var Γ₃ m5CpaMetaTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaFinishPreSendHC p mst metaV sh (Δ := Δ)).eval ρ) =
      Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id <$>
        simulateQ (primElim0 P) ((m5CpaFinishPreSendKC p mst metaV (Δ := Δ)).eval ρ) := by
  unfold m5CpaFinishPreSendHC m5CpaFinishPreSendKC
  rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun ckP => ?_
  rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun sp? => ?_
  rw [cpa_caseOptV_eval, cpa_caseOptV_eval]
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
  cases sp? with
  | none =>
    simp only [Comp.eval, simulateQ_pure, map_pure]
    exact congrArg (fun x => pure (Sum.inl x)) (Prod.ext rfl (by
      simpa only [ShElimInv, shOf, m5IdealS_m5PersistPreparedSendE,
        v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh))
  | some sp =>
    dsimp only
    rw [cpa_letV_eval, cpa_letV_eval, cpa_ite_eval, cpa_ite_eval]
    split
    · simp only [Comp.eval, simulateQ_pure, map_pure]; rfl
    · rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
      refine bind_congr fun mk => ?_
      rw [cpa_bindV_eval, cpa_bindV_eval, simulateQ_bind, simulateQ_bind, map_bind]
      refine bind_congr fun ct => ?_
      rw [cpa_bindV_eval, cpa_letV_eval, simulateQ_bind]
      rw [finishAuthM5SendNoPHC_elim P _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)]
      simp only [pure_bind, Comp.eval, simulateQ_pure, map_pure]
      generalize (finishAuthM5SendNoPE _ _ _ _ _ _ _ _ _ _).eval _ = rsm
      refine congrArg (fun x => pure (Sum.inl x))
        (Prod.ext (Prod.ext (Prod.ext rfl (m5CpaEraseEventsE_ce rfl)) rfl) ?_)
      simp only [Expr.eval, get_cons_zero]
      rw [m5IdealS_m5CpaEraseEventsE]; rfl

private theorem m5CpaSendPreHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaSendPreHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).eval ρ) =
      Sum.map (fun r => (r, shOf P (m5IdealS r.1.2))) id <$>
        simulateQ (primElim0 P) ((m5CpaSendPreKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ) := by
  unfold m5CpaSendPreHC m5CpaSendPreKC
  unfold_vhelpers
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, pure_bind]
    split
    · simp only [simulateQ_pure, map_pure]
      exact congrArg (fun z => pure (Sum.inl z)) (Prod.ext rfl (by
        simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh))
    · simp only [simulateQ_bind, map_bind]
      rw [prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x]
      refine bind_congr fun p? => ?_
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
      cases p? with
      | none =>
        simp only [simulateQ_pure, map_pure, Sum.map_inl]
        exact congrArg (fun z => pure (Sum.inl z)) (Prod.ext rfl (by
          simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
            get_cons_succ, get_cons_zero] using hSh))
      | some p =>
        exact m5CpaFinishPreSendHC_elim P _ mst metaV sh _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)
  · simp only [↓reduceIte, Comp.eval, pure_bind]
    split
    · simp only [simulateQ_pure, map_pure]
      exact congrArg (fun z => pure (Sum.inl z)) (Prod.ext rfl (by
        simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh))
    · simp only [simulateQ_bind, map_bind]
      rw [prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x]
      refine bind_congr fun p? => ?_
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
      cases p? with
      | none =>
        simp only [simulateQ_pure, map_pure, Sum.map_inl]
        exact congrArg (fun z => pure (Sum.inl z)) (Prod.ext rfl (by
          simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
            get_cons_succ, get_cons_zero] using hSh))
      | some p =>
        exact m5CpaFinishPreSendHC_elim P _ mst metaV sh _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)

private theorem m5CpaSendPostHC_elim (P : Primitives) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy)
    (x : Var Γ₃ sendQTy) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env Δ)
    (hSh : ShElimInv P ((v sh).eval ρ) (m5IdealS ((v mst).eval ρ))) :
    simulateQ (primElim0 P) ((m5CpaSendPostHC S K_on K_ro opk mst metaV x sh (Δ := Δ)).eval ρ) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P) ((m5CpaSendPostKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ) := by
  unfold m5CpaSendPostHC m5CpaSendPostKC
  unfold_vhelpers
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, pure_bind]
    split
    · simp only [simulateQ_pure, map_pure]
      exact congrArg pure (Prod.ext rfl (by
        simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh))
    · simp only [simulateQ_bind, map_bind]
      rw [prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x]
      refine bind_congr fun p? => ?_
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
      cases p? with
      | none =>
        simp only [simulateQ_pure, map_pure]
        exact congrArg pure (Prod.ext rfl (by
          simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
            get_cons_succ, get_cons_zero] using hSh))
      | some p =>
        exact m5CpaFinishNormalSendHC_elim P _ mst metaV sh _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)
  · simp only [↓reduceIte, Comp.eval, pure_bind]
    split
    · simp only [simulateQ_pure, map_pure]
      exact congrArg pure (Prod.ext rfl (by
        simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
          get_cons_succ, get_cons_zero] using hSh))
    · simp only [simulateQ_bind, map_bind]
      rw [prepareAuthM5SendHC_elim P false S K_on K_ro _ _ mst x]
      refine bind_congr fun p? => ?_
      simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero]
      cases p? with
      | none =>
        simp only [simulateQ_pure, map_pure]
        exact congrArg pure (Prod.ext rfl (by
          simpa only [ShElimInv, shOf, v, Expr.eval, ext_step_wk, ext_refl_wk,
            get_cons_succ, get_cons_zero] using hSh))
      | some p =>
        exact m5CpaFinishNormalSendHC_elim P _ mst metaV sh _
          (by simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using hSh)

private theorem m5CpaResumeLegHC_elim (P : Primitives)
    (mst : authM5StateTy.denote) (mt : m5CpaMetaTy.denote)
    (pd : m5CpaPayloadTy.denote) (ct? : (Ty.opt (B authMaxWireLen)).denote)
    (sh : idealShadowTy.denote) (hSh : ShElimInv P sh (m5IdealS mst)) :
    simulateQ (primElim0 P)
        (m5CpaResumeLegHC.eval (.cons (((mst, mt), (pd, ct?)), sh) .nil)) =
      (fun r => (r, shOf P (m5IdealS r.1.2))) <$>
        simulateQ (primElim0 P)
          (m5CpaResumeLegC.eval (.cons ((mst, mt), (pd, ct?)) .nil)) := by
  unfold m5CpaResumeLegHC m5CpaResumeLegC
  repeat rw [cpa_letV_eval]
  rw [cpa_bindV_eval, simulateQ_bind]
  simp only [v, ext_step_wk, ext_refl_wk, Expr.eval, get_cons_zero, get_cons_succ]
  rw [finishAuthM5SendNoPHC_elim P]
  swap
  · exact hSh
  simp only [pure_bind, Comp.eval, simulateQ_pure, map_pure, Expr.eval, get_cons_zero, get_cons_succ]
  let ρH : Env [idealShadowTy, .opt (B authMaxWireLen), m5CpaPayloadTy, m5CpaMetaTy, authM5StateTy,
      .prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
        idealShadowTy] :=
    .cons sh (.cons ct? (.cons pd (.cons mt (.cons mst (.cons (((mst, mt), (pd, ct?)), sh) .nil)))))
  let ρL : Env [.opt (B authMaxWireLen), m5CpaPayloadTy, m5CpaMetaTy, authM5StateTy,
      .prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))] :=
    .cons ct? (.cons pd (.cons mt (.cons mst (.cons ((mst, mt), (pd, ct?)) .nil))))
  have hGet : (m5GetDBytesE (.var (.succ .zero))).eval ρH =
      (m5GetDBytesE (.var .zero)).eval ρL := by
    unfold m5GetDBytesE; cases ct? <;> rfl
  let ρH' : Env [B 8318, B authMaxWireLen, .opt (B 32), B 32, B 32, preparedM5SendTy,
      B authMaxWireLen, idealShadowTy, .opt (B authMaxWireLen), m5CpaPayloadTy, m5CpaMetaTy,
      authM5StateTy,
      .prod (.prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
        idealShadowTy] :=
    .cons pd.2.2.2.2.2 (.cons pd.2.2.2.2.1 (.cons pd.2.2.2.1 (.cons pd.2.2.1 (.cons pd.2.1
      (.cons pd.1 (.cons ((m5GetDBytesE (.var (.succ .zero))).eval ρH) ρH))))))
  let ρL' : Env [B 8318, B authMaxWireLen, .opt (B 32), B 32, B 32, preparedM5SendTy,
      B authMaxWireLen, .opt (B authMaxWireLen), m5CpaPayloadTy, m5CpaMetaTy, authM5StateTy,
      .prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))] :=
    .cons pd.2.2.2.2.2 (.cons pd.2.2.2.2.1 (.cons pd.2.2.2.1 (.cons pd.2.2.1 (.cons pd.2.1
      (.cons pd.1 (.cons ((m5GetDBytesE (.var .zero)).eval ρL) ρL))))))
  have hFin :
      (finishAuthM5SendNoPE
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ .zero)))
        (.var (.succ .zero))
        AuthM5KBase.dummyMsgKeysE
        (.var .zero)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB authMaxMsgLen [])
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))).eval ρH' =
      (finishAuthM5SendNoPE
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ .zero)))
        (.var (.succ .zero))
        AuthM5KBase.dummyMsgKeysE
        (.var .zero)
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB authMaxMsgLen [])
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))).eval ρL' :=
    finishAuthM5SendNoPE_ce rfl rfl rfl rfl rfl rfl rfl hGet rfl rfl
  refine congrArg (pure (f := OracleComp PrimBaseSpec))
    (Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) ?_)
  · dsimp only; exact congrArg Prod.fst hFin
  · dsimp only; exact m5CpaEraseEventsE_ce (congrArg Prod.snd hFin)
  · dsimp only
    rw [m5IdealS_m5CpaEraseEventsE]
    exact congrArg (fun r : RSM5.denote => shOf P (m5IdealS r.2)) hFin

/-! ## Section 4: Atomic Arm Lifts & Two-Stage `TwoStageForgetSimUnder` -/

attribute [local irreducible] AuthM5KCpa.m5CpaRecvKC
  AuthM5KCpa.m5CpaResumeLegC AuthM5KCpaH.m5CpaResumeLegHC

/-- Ideal-session list stored in `m5CpaShadowStTy.denote`. -/
@[expose, reducible] def m5CpaIdealS (sR : m5CpaShadowStTy.denote) :
    List idealAuthSessionTy.denote :=
  m5ShadowIdealS sR.1

/-- Shadow-state lift `m5CpaShadowStTy → m5CpaShadowStHTy`. -/
@[expose, reducible] def liftM5Cpa (P : Primitives) (sR : m5CpaShadowStTy.denote) :
    m5CpaShadowStHTy.denote :=
  (sR, embedVal idealShadowTy (shOf P (m5CpaIdealS sR)))

private theorem cpaM5BaseArmC_idealS {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hStep : ∀ (mst : authM5StateTy.denote) (x : arg.denote)
      (p : (authM5StateTy.prod arg).denote) (rsm : RSM5.denote),
      rsm ∈ support ((step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
          (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).eval
        (.cons x (.cons mst (.cons p .nil)))) →
        m5IdealS rsm.2 = m5IdealS mst)
    (xv : (embedTy arg).denote) (sR : m5CpaShadowStTy.denote) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) :
    ∀ p ∈ support ((cpaM5BaseArmC step).eval (.cons xv (.cons sR ρ))),
      m5CpaIdealS p.2 = m5CpaIdealS sR := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_support_bind_ret _ _ _ p hp
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), support_map, Set.mem_image] at hu
  obtain ⟨rsm, hrsm, rfl⟩ := hu
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.eval, pure_bind, Expr.v0, Expr.v1, Expr.eval, Env.get] at hrsm
  rw [projVal_pair (a := authM5StateTy) (b := arg)] at hrsm
  have hEq := hStep _ _ _ rsm hrsm
  change m5IdealS (projVal authM5StateTy (embedVal authM5StateTy rsm.2)) =
    m5IdealS (projVal authM5StateTy sR.1.1)
  rw [projVal_embedVal]
  exact hEq

private theorem cpaM5RoArmC_idealS (cap : ℕ) (xv : (PB 192).denote) (sR : m5CpaShadowStTy.denote)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    ∀ p ∈ support ((cpaM5RoArmC cap).eval (.cons xv (.cons sR ρ))),
      m5CpaIdealS p.2 = m5CpaIdealS sR :=
  roM5ShadowArmC_bind_ret_idealS aiAuthPrim false cap (.fst .v1) .v0
    (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))) (.cons xv (.cons sR ρ))
    (P := fun (p : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
      m5CpaIdealS p.2 = m5CpaIdealS sR)
    (fun _ hw => hw)

private theorem cpaM5RoRootArmC_idealS (cap : ℕ) (xv : (Ty.prod (PB 32) (PB 32)).denote)
    (sR : m5CpaShadowStTy.denote) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    ∀ p ∈ support ((cpaM5RoRootArmC cap).eval (.cons xv (.cons sR ρ))),
      m5CpaIdealS p.2 = m5CpaIdealS sR :=
  roRootM5ShadowArmC_bind_ret_idealS aiAuthPrim false cap (.fst .v1) .v0
    (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))) (.cons xv (.cons sR ρ))
    (P := fun (p : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
      m5CpaIdealS p.2 = m5CpaIdealS sR)
    (fun _ hw => hw)

private theorem cpaM5WrapInl_elim_lift (S : Setup) (P : Primitives) {a : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStTy))
    (mH : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStHTy))
    (xv : a.denote) (sR : m5CpaShadowStTy.denote) (qv : ((authCodec S).Q).denote)
    (hm : simulateQ (primElim0 P) (mH.eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) (m.eval (.cons xv (.cons sR (.cons qv .nil))))) :
    simulateQ (primElim0 P)
        ((cpaM5WrapInlH mH).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) ((cpaM5WrapInl m).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  simp only [cpaM5WrapInlH, cpaM5WrapInl, Comp.eval, simulateQ_bind, simulateQ_pure,
    Expr.eval, Env.get, Expr.v0, hm, bind_map_left, map_bind, map_pure]
  rfl

private theorem bind_congr_support_eq {ι : Type} {T : OracleSpec.{0, 0} ι} {α β : Type}
    {oa ob : OracleComp T α} {f g : α → OracleComp T β}
    (hab : oa = ob) (hfg : ∀ x ∈ support ob, f x = g x) :
    (oa >>= f) = (ob >>= g) := by
  rw [hab]; exact bind_congr_support ob f g hfg

private theorem cpaM5RecvArmHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk : Bool) (xv : authRecvQAtomicTy.denote) (sR : m5CpaShadowStTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5RecvArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5RecvArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5RecvArmHC cpaM5RecvArmC
  refine shadowBindC_elim_lift (primElim0 P) P m5CpaIdealS _ _ _
    (fun (rsm : (embedTy RSM5).denote) => m5AtomicIdealS rsm.2) xv sR (.cons qv .nil) ?_ ?_
  · simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      simulateQ_bind, simulateQ_pure]
    rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), liftM5Comp1_eval tlAuthPrim (fun _ => rfl),
      simulateQ_map, simulateQ_map, bind_map_left, Functor.map_map]
    simp only [m5CpaRecvClosedHC, m5CpaRecvClosedKC, letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind,
      Expr.eval, Env.get]
    rw [projVal_pair (a := .prod authM5StateTy recvQTy) (b := idealShadowTy),
      projVal_pair (a := authM5StateTy) (b := recvQTy), projVal_embedVal idealShadowTy]
    dsimp only
    have hSh : ShElimInv P (shOf P (m5CpaIdealS sR)) (m5IdealS (projVal authM5StateTy sR.1.1)) := rfl
    rw [m5CpaRecvHC_elim P S F.K_on F.K_ro opk]
    swap; · exact hSh
    rw [map_eq_bind_pure_comp]
    refine bind_congr_support_eq
      (congrArg (simulateQ (primElim0 P)) (m5CpaRecvKC_ce S F.K_on F.K_ro opk (hm := rfl) (hx := rfl)))
      fun rsm hrsm => ?_
    have hrsm' := mem_support_simulateQ (primElim0 P) _ hrsm
    have hId := m5CpaRecvKC_idealS S F.K_on F.K_ro opk
      (Δ := [recvQTy, authM5StateTy, .prod authM5StateTy recvQTy])
      (.zero : Var [authM5StateTy, .prod authM5StateTy recvQTy] _)
      (.zero : Var [recvQTy, authM5StateTy, .prod authM5StateTy recvQTy] _)
      (.cons (projVal recvQTy xv) (.cons (projVal authM5StateTy sR.1.1)
        (.cons (t := .prod authM5StateTy recvQTy) (projVal authM5StateTy sR.1.1, projVal recvQTy xv) .nil)))
      rsm hrsm'
    simp only [Function.comp_apply, m5AtomicIdealS]
    change pure (embedVal RSM5 rsm, embedVal idealShadowTy (shOf P (m5CpaIdealS sR))) =
      pure (embedVal RSM5 rsm, embedVal idealShadowTy (shOf P (m5IdealS (projVal authM5StateTy (embedVal RSM5 rsm).2))))
    have h2 : projVal authM5StateTy (embedVal RSM5 rsm).2 = rsm.2 := projVal_embedVal authM5StateTy rsm.2
    rw [h2, hId]; rfl
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap .v0 (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
        m5CpaIdealS q.2 = m5AtomicIdealS u.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElim0 P) _ hq)

private theorem cpaM5SendPostArmHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk : Bool) (xv : authSendQAtomicTy.denote) (sR : m5CpaShadowStTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5SendPostArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5SendPostArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5SendPostArmHC cpaM5SendPostArmC
  refine shadowBindC_elim_lift (primElim0 P) P m5CpaIdealS _ _ _
    (fun (r : (embedTy m5CpaResLegTy).denote) => m5AtomicIdealS r.1.2) xv sR (.cons qv .nil) ?_ ?_
  · rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), liftM5Comp1_eval tlAuthPrim (fun _ => rfl),
      simulateQ_map, simulateQ_map, Functor.map_map]
    simp only [m5CpaSendPostClosedHC, m5CpaSendPostClosedKC, letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind,
      Expr.eval, Env.get, Expr.v0, Expr.v1, Expr.v2]
    rw [projVal_pair (a := .prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) (b := idealShadowTy),
      projVal_pair (a := .prod authM5StateTy m5CpaMetaTy) (b := sendQTy),
      projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy), projVal_embedVal idealShadowTy]
    dsimp only
    have hSh : ShElimInv P (shOf P (m5CpaIdealS sR)) (m5IdealS (projVal authM5StateTy sR.1.1)) := rfl
    rw [m5CpaSendPostHC_elim P S F.K_on F.K_ro opk]
    swap; · exact hSh
    rw [Functor.map_map]
    refine congrArg₂ Functor.map (funext fun r => ?_)
      (congrArg (simulateQ (primElim0 P))
        (m5CpaSendPostKC_ce S F.K_on F.K_ro opk (hm := rfl) (hmt := rfl) (hx := rfl)))
    refine Prod.ext rfl ?_
    change embedVal idealShadowTy (shOf P (m5IdealS r.1.2)) =
      embedVal idealShadowTy
        (shOf P (m5IdealS (projVal authM5StateTy (embedVal m5CpaResLegTy r).1.2)))
    have h2 : projVal authM5StateTy (embedVal m5CpaResLegTy r).1.2 = r.1.2 :=
      projVal_embedVal authM5StateTy r.1.2
    rw [h2]
  · intro u _ q hq
    exact syncM5ShadowRespC_bind_ret_idealS F.K_cap (.fst .v0) (.snd (.fst .v2))
      (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))
      (.cons u (.cons xv (.cons sR (.cons qv .nil))))
      (P := fun (q : (Ty.prod authRespAtomicTy m5CpaShadowStTy).denote) =>
        m5CpaIdealS q.2 = m5AtomicIdealS u.1.2)
      (fun _ hw => hw) q (mem_support_simulateQ (primElim0 P) _ hq)

private theorem cpaM5SendPreArmHC_elim_lift (S : Setup) (F : AuthKindFuels) (P : Primitives)
    (opk : Bool) (xv : authSendQAtomicTy.denote) (sR : m5CpaShadowStTy.denote)
    (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((cpaM5SendPreArmHC S F opk).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5SendPreArmC S F opk).eval (.cons xv (.cons sR (.cons qv .nil)))) := by
  unfold cpaM5SendPreArmHC cpaM5SendPreArmC
  simp only [Comp.eval, simulateQ_bind, map_bind]
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), liftM5Comp1_eval tlAuthPrim (fun _ => rfl),
    simulateQ_map, simulateQ_map, bind_map_left, bind_map_left]
  simp only [m5CpaSendPreClosedHC, m5CpaSendPreClosedKC, letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind,
    Expr.eval, Env.get, Expr.v0, Expr.v1]
  rw [projVal_pair (a := .prod (.prod authM5StateTy m5CpaMetaTy) sendQTy) (b := idealShadowTy),
    projVal_pair (a := .prod authM5StateTy m5CpaMetaTy) (b := sendQTy),
    projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy), projVal_embedVal idealShadowTy]
  dsimp only
  have hSh : ShElimInv P (shOf P (m5CpaIdealS sR)) (m5IdealS (projVal authM5StateTy sR.1.1)) := rfl
  rw [m5CpaSendPreHC_elim P S F.K_on F.K_ro opk]
  swap; · exact hSh
  rw [bind_map_left]
  refine bind_congr_support_eq
    (congrArg (simulateQ (primElim0 P))
      (m5CpaSendPreKC_ce S F.K_on F.K_ro opk (hm := rfl) (hmt := rfl) (hx := rfl)))
    fun res _ => ?_
  rcases res with r | chp
  · rw [Sum.map_inl,
      show embedVal m5CpaPreLegHTy (Sum.inl (r, shOf P (m5IdealS r.1.2))) =
        Sum.inl (embedVal m5CpaResLegHTy (r, shOf P (m5IdealS r.1.2))) from rfl,
      show embedVal m5CpaPreLegTy (Sum.inl r) = Sum.inl (embedVal m5CpaResLegTy r) from rfl]
    simp only [simulateQ_bind, map_bind]
    have hSyncEq := syncM5ShadowRespC_eval_eq (I := pqAuthPrimIface) F.K_cap
      (.fst (.fst (.var .zero))) (.snd (.fst (.fst .v3)))
      (.fst (.var .zero)) (.snd (.fst .v3))
      (.cons (t := embedTy m5CpaResLegHTy) (embedVal m5CpaResLegHTy (r, shOf P (m5IdealS r.1.2)))
        (.cons (t := embedTy m5CpaPreLegHTy)
          (Sum.inl (embedVal m5CpaResLegHTy (r, shOf P (m5IdealS r.1.2))))
          (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))))
      (.cons (t := embedTy m5CpaResLegTy) (embedVal m5CpaResLegTy r)
        (.cons (t := embedTy m5CpaPreLegTy) (Sum.inl (embedVal m5CpaResLegTy r))
          (.cons xv (.cons sR (.cons qv .nil)))))
      rfl rfl
    rw [hSyncEq]
    refine bind_congr_support _ _ _ fun w hw => ?_
    have hw' := mem_support_simulateQ (primElim0 P) _ hw
    have hId := syncM5ShadowRespC_idealS F.K_cap (.fst (.var .zero)) (.snd (.fst .v3)) _ w hw'
    rw [simulateQ_pure, simulateQ_pure, map_pure]
    change pure (Sum.inl (w.1, ((w.2, embedVal m5CpaMetaTy r.2),
        embedVal idealShadowTy (shOf P (m5IdealS r.1.2))))) =
      pure (Sum.inl (w.1, liftM5Cpa P (w.2, embedVal m5CpaMetaTy r.2)))
    have hId' : m5CpaIdealS (w.2, embedVal m5CpaMetaTy r.2) = m5IdealS r.1.2 := by
      have h2 : projVal authM5StateTy (embedVal m5CpaResLegTy r).1.2 = r.1.2 :=
        projVal_embedVal authM5StateTy r.1.2
      simpa only [m5CpaIdealS, m5ShadowIdealS, m5AtomicIdealS, Expr.eval, Env.get, h2] using hId
    rw [liftM5Cpa, hId']
  · simp only [Sum.map_inr, id_eq, embedVal, Expr.eval, Env.get, Expr.v3,
      simulateQ_pure, map_pure]
    rfl

private theorem cpaM5KindInitHC_elim_lift (S : Setup) (b : QueryBudget) (P : Primitives) (x : Unit) :
    simulateQ (primElim0 P) ((cpaM5KindInitHC S b).eval (.cons x .nil)) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P) ((cpaM5KindInitC S b).eval (.cons x .nil)) := by
  unfold cpaM5KindInitHC
  refine shadowInitC_elim_lift (primElim0 P) P m5CpaIdealS (cpaM5KindInitC S b) (.cons x .nil) ?_
  intro p hp
  have hp' := mem_support_simulateQ (primElim0 P) _ hp
  unfold cpaM5KindInitC at hp'
  obtain ⟨u, hu, rfl⟩ := mem_support_bind_ret _ _ _ p hp'
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), support_map, Set.mem_image] at hu
  obtain ⟨v0, hv0, rfl⟩ := hu
  simp only [m5CpaInitLegC, bindV, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hv0
  obtain ⟨idx, _, secb, _, rfl⟩ := hv0
  simp only [Expr.eval, embedVal]
  rfl

private theorem cpaM5KindResumeHC_elim_lift (S : Setup) (P : Primitives)
    (plA : m5CpaPayloadAtomTy.denote) (sR : m5CpaShadowStTy.denote)
    (ctA : (Ty.opt (PB authMaxWireLen)).denote) :
    simulateQ (primElim0 P)
        ((cpaM5KindResumeHC S).eval (.cons (liftM5Cpa P sR) (.cons plA (.cons ctA .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindResumeC S).eval (.cons sR (.cons plA (.cons ctA .nil)))) := by
  unfold cpaM5KindResumeHC cpaM5KindResumeC
  simp only [Comp.eval, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), liftM5Comp1_eval tlAuthPrim (fun _ => rfl),
    simulateQ_map, simulateQ_map, bind_map_left, bind_map_left]
  change (simulateQ (primElim0 P)
      (m5CpaResumeLegHC.eval (.cons (projVal (.prod (.prod (.prod authM5StateTy m5CpaMetaTy)
          (.prod m5CpaPayloadTy (.opt (B authMaxWireLen)))) idealShadowTy)
        ((((sR.1.1, sR.2), (plA, ctA)), embedVal idealShadowTy (shOf P (m5CpaIdealS sR))))) .nil)) >>= fun a =>
      pure ((embedVal m5CpaResLegHTy a).1.1.1,
        (((embedVal m5CpaResLegHTy a).1.1.2, sR.1.2), (embedVal m5CpaResLegHTy a).1.2),
        (embedVal m5CpaResLegHTy a).2)) =
    (simulateQ (primElim0 P)
      (m5CpaResumeLegC.eval (.cons (projVal (.prod (.prod authM5StateTy m5CpaMetaTy)
          (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
        ((sR.1.1, sR.2), (plA, ctA))) .nil)) >>= fun a =>
      pure (Prod.map id (liftM5Cpa P)
        ((embedVal m5CpaResLegTy a).1.1,
          ((embedVal m5CpaResLegTy a).1.2, sR.1.2), (embedVal m5CpaResLegTy a).2)))
  rw [projVal_pair (a := .prod (.prod authM5StateTy m5CpaMetaTy) (.prod m5CpaPayloadTy (.opt (B authMaxWireLen))))
        (b := idealShadowTy),
      projVal_pair (a := .prod authM5StateTy m5CpaMetaTy) (b := .prod m5CpaPayloadTy (.opt (B authMaxWireLen))),
      projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy),
      projVal_pair (a := m5CpaPayloadTy) (b := .opt (B authMaxWireLen)),
      projVal_embedVal idealShadowTy]
  have hSh : ShElimInv P (shOf P (m5CpaIdealS sR)) (m5IdealS (projVal authM5StateTy sR.1.1)) := rfl
  rw [m5CpaResumeLegHC_elim P _ _ _ _ _ hSh, bind_map_left]
  refine bind_congr fun r => ?_
  change pure (embedVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy r.1.1,
      (((embedVal authM5StateTy r.1.2, sR.1.2), embedVal m5CpaMetaTy r.2),
        embedVal idealShadowTy (shOf P (m5IdealS r.1.2)))) =
    pure (embedVal _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy r.1.1,
      liftM5Cpa P ((embedVal authM5StateTy r.1.2, sR.1.2), embedVal m5CpaMetaTy r.2))
  simp only [liftM5Cpa, m5CpaIdealS, m5ShadowIdealS, m5AtomicIdealS, projVal_embedVal]

private theorem dispatchAuthQ_eval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ AuthCoreK.authQueryAtomicTy) (ρ : Env Γ) (t : AuthQuery S)
    (hQ : qE.eval ρ = (authCodec S).qenc t)
    (armInitPrin armCorrupt : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk
      armRo armRoRoot armRevealDh armRegister).eval ρ =
    match t with
    | .initPrin u => armInitPrin.eval (.cons u.val ρ)
    | .corruptIK u => armCorrupt.eval (.cons u.val ρ)
    | .genSPK u j => armGenSpk.eval (.cons (u.val, j.val) ρ)
    | .genOPK k j o => armGenOpk.eval (.cons (k.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 => armSendOpk.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) ρ)
    | .sendNoOPK u i bu m0 m1 => armSendNoOpk.eval (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) ρ)
    | .recvOPK k j o msg => armRecvOpk.eval (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
    | .recvNoOPK k j l msg => armRecvNoOpk.eval (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) ρ)
    | .roQuery sec => armRo.eval (.cons sec ρ)
    | .roRootQuery rk dh => armRoRoot.eval (.cons (rk, dh) ρ)
    | .revealDhSecrets => armRevealDh.eval (.cons () ρ)
    | .registerKey sk => armRegister.eval (.cons sk ρ) := by
  rw [dispatchAuthQ_eval_qenc qE ρ t hQ]
  cases t <;> rfl

private theorem cpaM5BaseArmC_shadow_elim_lift (S : Setup) (P : Primitives) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hStep : ∀ (mst : authM5StateTy.denote) (x : arg.denote)
      (p : (authM5StateTy.prod arg).denote) (rsm : RSM5.denote),
      rsm ∈ support ((step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
          (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).eval
        (.cons x (.cons mst (.cons p .nil)))) →
        m5IdealS rsm.2 = m5IdealS mst)
    (xv : (embedTy arg).denote) (sR : m5CpaShadowStTy.denote) (qv : ((authCodec S).Q).denote) :
    simulateQ (primElim0 P)
        ((shadowArmC (cpaM5BaseArmC step)).eval (.cons xv (.cons (liftM5Cpa P sR) (.cons qv .nil)))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5BaseArmC step).eval (.cons xv (.cons sR (.cons qv .nil)))) :=
  shadowArmC_elim_lift (primElim0 P) P m5CpaIdealS (cpaM5BaseArmC step) xv sR (.cons qv .nil)
    fun p hp => cpaM5BaseArmC_idealS step hStep xv sR (.cons qv .nil) p
      (mem_support_simulateQ (primElim0 P) _ hp)

private theorem cpaM5KindHandlePreHC_elim_lift (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : m5CpaShadowStTy.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    simulateQ (primElim0 P)
        ((cpaM5KindHandlePreHC S F).eval (.cons (liftM5Cpa P sR) (.cons ((authCodec S).qenc t) .nil))) =
      forgetPreOut id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindHandlePreC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  intro F
  dsimp only [cpaM5KindHandlePreHC, cpaM5KindHandlePreC]
  rw [dispatchAuthQ_eval_match _ _ t rfl, dispatchAuthQ_eval_match _ _ t rfl]
  cases t with
  | initPrin u =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .nat) _ ?_ _ sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5InitPrin1KeyB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | corruptIK u =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .nat) _ ?_ _ sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5CorruptB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | genSPK u j =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .prod .nat .nat) _ ?_ _ sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenSpkB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | genOPK k j o =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .prod .nat (.prod .nat .nat)) _ ?_ _ sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenOpkB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | sendOPK u i bu m0 m1 =>
    dsimp only
    with_reducible exact cpaM5SendPreArmHC_elim_lift S F P true _ sR _
  | sendNoOPK u i bu m0 m1 =>
    dsimp only
    with_reducible exact cpaM5SendPreArmHC_elim_lift S F P false _ sR _
  | recvOPK k j o msg =>
    dsimp only
    with_reducible exact cpaM5WrapInl_elim_lift S P _ _ _ sR _ (cpaM5RecvArmHC_elim_lift S F P true _ sR _)
  | recvNoOPK k j l msg =>
    dsimp only
    with_reducible exact cpaM5WrapInl_elim_lift S P _ _ _ sR _ (cpaM5RecvArmHC_elim_lift S F P false _ sR _)
  | roQuery sec =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine shadowArmC_elim_lift (primElim0 P) P m5CpaIdealS _ _ sR _ ?_
    intro p hp
    exact cpaM5RoArmC_idealS F.K_cap sec sR _ p (mem_support_simulateQ (primElim0 P) _ (by with_reducible exact hp))
  | roRootQuery rk dh =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine shadowArmC_elim_lift (primElim0 P) P m5CpaIdealS _ _ sR _ ?_
    intro p hp
    exact cpaM5RoRootArmC_idealS F.K_cap (rk, dh) sR _ p (mem_support_simulateQ (primElim0 P) _ (by with_reducible exact hp))
  | revealDhSecrets =>
    dsimp only
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v1]; rfl
  | registerKey sk =>
    dsimp only
    with_reducible refine cpaM5WrapInl_elim_lift S P _ _ _ sR _ ?_
    with_reducible refine cpaM5BaseArmC_shadow_elim_lift S P (arg := B 32) _ ?_ _ sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5RegisterB_idealS false (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr

private theorem cpaM5KindHandlePostHC_elim_lift (S : Setup) (b : QueryBudget) (P : Primitives)
    (sR : m5CpaShadowStTy.denote) (t : AuthQuery S) :
    let F := AuthKindFuels.ofBudget S b
    simulateQ (primElim0 P)
        ((cpaM5KindHandlePostHC S F).eval (.cons (liftM5Cpa P sR) (.cons ((authCodec S).qenc t) .nil))) =
      Prod.map id (liftM5Cpa P) <$>
        simulateQ (primElim0 P)
          ((cpaM5KindHandlePostC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))) := by
  intro F
  dsimp only [cpaM5KindHandlePostHC, cpaM5KindHandlePostC]
  erw [dispatchAuthQ_eval_match _ _ t rfl, dispatchAuthQ_eval_match _ _ t rfl]
  cases t with
  | initPrin u =>
    dsimp only
    refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .nat)
      (fun mst u => m5InitPrin1KeyB false F.K_on mst u) ?_ u.val sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5InitPrin1KeyB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | corruptIK u =>
    dsimp only
    refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .nat)
      (fun mst u => m5CorruptB false F.K_on mst u) ?_ u.val sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5CorruptB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy .nat] _)
        (.zero : Var [.nat, authM5StateTy, .prod authM5StateTy .nat] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | genSPK u j =>
    dsimp only
    refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .prod .nat .nat)
      (fun mst x => m5GenSpkB false F.K_on mst x) ?_ (u.val, j.val) sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenSpkB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | genOPK k j o =>
    dsimp only
    refine cpaM5BaseArmC_shadow_elim_lift S P (arg := .prod .nat (.prod .nat .nat))
      (fun mst x => m5GenOpkB false F.K_on mst x) ?_ (k.val, (j.val, o.val)) sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5GenOpkB_idealS false F.K_on (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr
  | sendOPK u i bu m0 m1 =>
    dsimp only
    exact cpaM5SendPostArmHC_elim_lift S F P true _ sR _
  | sendNoOPK u i bu m0 m1 =>
    dsimp only
    exact cpaM5SendPostArmHC_elim_lift S F P false _ sR _
  | recvOPK k j o msg =>
    dsimp only
    exact cpaM5RecvArmHC_elim_lift S F P true _ sR _
  | recvNoOPK k j l msg =>
    dsimp only
    exact cpaM5RecvArmHC_elim_lift S F P false _ sR _
  | roQuery sec =>
    dsimp only
    refine shadowArmC_elim_lift (primElim0 P) P m5CpaIdealS (cpaM5RoArmC F.K_cap) sec sR _ ?_
    intro p hp
    exact cpaM5RoArmC_idealS F.K_cap sec sR _ p (mem_support_simulateQ (primElim0 P) _ (by with_reducible exact hp))
  | roRootQuery rk dh =>
    dsimp only
    refine shadowArmC_elim_lift (primElim0 P) P m5CpaIdealS (cpaM5RoRootArmC F.K_cap) (rk, dh) sR _ ?_
    intro p hp
    exact cpaM5RoRootArmC_idealS F.K_cap (rk, dh) sR _ p (mem_support_simulateQ (primElim0 P) _ (by with_reducible exact hp))
  | revealDhSecrets =>
    dsimp only
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v1]; rfl
  | registerKey sk =>
    dsimp only
    refine cpaM5BaseArmC_shadow_elim_lift S P (arg := B 32)
      (fun mst sk => m5RegisterB false mst sk) ?_ sk sR _
    intro mst xv p0 r hr
    simpa only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero] using
      m5RegisterB_idealS false (.zero : Var [authM5StateTy, .prod authM5StateTy _] _)
        (.zero : Var [_, authM5StateTy, .prod authM5StateTy _] _)
        (.cons xv (.cons mst (.cons p0 .nil))) r hr

/-- Unhoisted stage-1 outcome (`Mid`) type of `aeadCpaM5_1KeyKindProg S b`. -/
abbrev AuthM5CpaMid (S : Setup) : Type :=
  Mid (authSpec S) (Ty.bool : Ty pqAtomicSig).denote m5CpaPayloadAtomTy.denote
    m5CpaShadowStTy.denote m5CpaChOutAtomTy.denote

/-- Two-stage `TwoStageForgetSimUnder (primElim0 P)` witness from
`aeadCpaM5_1KeyKindProg S b` to `aeadCpaM5_1KeyKindProgH S b` via
`forgetπ := id` and `forgetσ := liftM5Cpa P`. -/
theorem aeadCpaM5_1KeyKindProgH_forgetSim (S : Setup) (b : QueryBudget) (P : Primitives)
    (x : Unit) :
    TwoStageForgetSimUnder (primElim0 P)
      (aeadCpaM5_1KeyKindProg S b)
      (aeadCpaM5_1KeyKindProgH S b)
      id (liftM5Cpa P) (m := 0) (fun _ _ => False) (fun _ => 0) x
      (fun _ _ => True) (fun _ _ _ => True) where
  hInit :=
    ⟨by rw [simulateQ_map]; exact (cpaM5KindInitHC_elim_lift S b P x).symm, fun _ _ => trivial⟩
  hPre _ sR t _ _ _ :=
    ⟨by rw [simulateQ_map]; exact (cpaM5KindHandlePreHC_elim_lift S b P sR t).symm,
      fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ sR bOut _ _ := by
    dsimp only [aeadCpaM5_1KeyKindProg, aeadCpaM5_1KeyKindProgH, cpaM5KindChDoneHC]
    exact (shadowFstC_elim_lift (primElim0 P) cpaM5KindChDoneC sR _ (.cons bOut .nil)).symm
  hResume _ plA sR ctA _ _ :=
    ⟨by rw [simulateQ_map]; exact (cpaM5KindResumeHC_elim_lift S P plA sR ctA).symm,
      fun _ _ => trivial⟩
  hPost _ sR t _ _ _ :=
    ⟨by rw [simulateQ_map]; exact (cpaM5KindHandlePostHC_elim_lift S b P sR t).symm,
      fun _ _ => trivial⟩
  hFinish _ sR bOut ctA _ _ := by
    dsimp only [aeadCpaM5_1KeyKindProg, aeadCpaM5_1KeyKindProgH, cpaM5KindFinishHC]
    exact (shadowFstC_elim_lift (primElim0 P) (cpaM5KindFinishC S _) sR _ (.cons bOut (.cons ctA .nil))).symm

/-- Stage-1 `primElim0 P` equality for `aeadCpaM5_1KeyKindProgH` up to `forgetMid id (liftM5Cpa P)`. -/
theorem aeadCpaM5_1KeyKindProgH_eval1_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (Adv : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (x : Unit) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProgH S b).eval1 Adv x fuel dflt) =
      Prod.map id (forgetMid (G := authSpec S) id (liftM5Cpa P)) <$>
        simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProg S b).eval1 Adv x fuel dflt) := by
  have h := ((aeadCpaM5_1KeyKindProgH_forgetSim S b P x).eval1_eq Adv
    (fun _ j => j.elim0) fuel dflt).1
  exact h.symm.trans (simulateQ_map (primElim0 P) _ _)

/-- Stage-2 `primElim0 P` equality for `aeadCpaM5_1KeyKindProgH` from any stage-1 outcome `m`. -/
theorem aeadCpaM5_1KeyKindProgH_eval2_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (m : AuthM5CpaMid S)
    (y : (Ty.opt (PB authMaxWireLen) : Ty pqAtomicSig).denote) (fuel : Nat) (dflt : Bool) :
    simulateQ (primElim0 P)
        ((aeadCpaM5_1KeyKindProgH S b).eval2
          (forgetMid (G := authSpec S) id (liftM5Cpa P) m) y fuel dflt) =
      simulateQ (primElim0 P) ((aeadCpaM5_1KeyKindProg S b).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := authSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial, fun _ j => j.elim0⟩
  exact ((aeadCpaM5_1KeyKindProgH_forgetSim S b P ()).eval2_eq m hm y fuel dflt).symm

/-! ## Section 5: Pure-DSL Stage-1 Challenge Plaintext-Length Bound -/

private theorem prepareAuthM5SendKC_msgs_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ)
    (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (idAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) :
    ∀ p? ∈ support ((prepareAuthM5SendKC checkAuth S K_on K_ro opk idAead mst x).eval ρ),
      match p? with
      | none => True
      | some p =>
        let m0 := ((v x (Δ := Δ)).eval ρ).2.2.2.1
        let m1 := ((v x (Δ := Δ)).eval ρ).2.2.2.2
        p.2.2.2.2.2.1.1 = m0 ∧ (p.2.2.2.2.2.2.2.2.2.1 = m0 ∨ p.2.2.2.2.2.2.2.2.2.1 = m1) := by
  unfold prepareAuthM5SendKC
  iterate 2 apply supp_letV
  apply supp_if_checkAuth
  · apply supp_ret; trivial
  iterate 6 apply supp_letV
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_caseOptV
  · intro _; apply supp_ret; trivial
  intro _ _
  apply supp_letV
  apply supp_bind_any; intro _
  apply supp_letV
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_letV
  apply supp_bind_any; intro _
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  iterate 7 (apply supp_bind_any; intro _)
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  apply supp_bind_any; intro _
  apply supp_caseOptV
  · intro _; apply supp_ret; trivial
  intro _ _
  iterate 2 apply supp_letV
  iterate 3 (apply supp_bind_any; intro _)
  apply supp_letV
  iterate 4 (apply supp_bind_any; intro _)
  apply supp_letV
  iterate 4 (apply supp_bind_any; intro _)
  apply supp_ret
  simp only [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_succ, get_cons_zero]
  refine ⟨trivial, ?_⟩
  repeat (first | exact Or.inl rfl | exact Or.inr rfl | split)

private theorem m5CpaSendPreKC_paused_msgs_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (metaV : Var Γ₂ m5CpaMetaTy) (x : Var Γ₃ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) :
    ∀ out ∈ support ((m5CpaSendPreKC S K_on K_ro opk mst metaV x (Δ := Δ)).eval ρ),
      match out with
      | .inl _ => True
      | .inr chp =>
        let m0 := ((v x (Δ := Δ)).eval ρ).2.2.2.1
        let m1 := ((v x (Δ := Δ)).eval ρ).2.2.2.2
        chp.1.2.1 = m0 ∧ (chp.1.2.2 = m0 ∨ chp.1.2.2 = m1) := by
  unfold m5CpaSendPreKC
  apply supp_letV
  apply supp_ite
  · intro _; apply supp_ret; trivial
  intro _
  refine supp_bindV fun p? hp? => ?_
  have hP := prepareAuthM5SendKC_msgs_eq false S K_on K_ro opk _ mst x _ p? hp?
  refine supp_caseOptV (fun _ => supp_ret trivial) ?_
  intro p hpEq
  have hpEq' : p? = some p := by
    simpa [v, Expr.eval, ext_step_wk, ext_refl_wk, get_cons_zero] using hpEq
  subst hpEq'
  dsimp only at hP
  unfold m5CpaFinishPreSendKC
  iterate 2 (apply supp_bind_any; intro _)
  refine supp_caseOptV (fun _ => supp_ret trivial) ?_
  intro sp _
  apply supp_letV
  apply supp_ite
  · intro _
    apply supp_ret
    simpa only [pmsM01, pmsMsgPlain, v, Expr.eval, ext_step_wk, ext_refl_wk,
      get_cons_succ, get_cons_zero] using hP
  · intro _
    iterate 2 (apply supp_bind_any; intro _)
    apply supp_letV
    apply supp_ret; trivial

private theorem cpaM5KindHandlePreC_paused_msgs_pred (S : Setup) (F : AuthKindFuels)
    (Q : _root_.SignalPqxdh.Bytes → Prop)
    (sR : m5CpaShadowStTy.denote) (t : AuthQuery S)
    (ht : match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
      | _ => True) :
    ∀ out ∈ support ((cpaM5KindHandlePreC S F).eval (.cons sR (.cons ((authCodec S).qenc t) .nil))),
      match out with
      | .inl _ => True
      | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
  dsimp only [cpaM5KindHandlePreC]
  rw [dispatchAuthQ_eval_match _ _ t rfl]
  have hInl : ∀ {a : Ty pqAtomicSig}
      (m : Comp pqAtomicOps pqAuthPrimIface [a, m5CpaShadowStTy, (authCodec S).Q]
        (.prod authRespAtomicTy m5CpaShadowStTy)) (xv : a.denote) (qv : ((authCodec S).Q).denote),
      ∀ out ∈ support ((cpaM5WrapInl m).eval (.cons xv (.cons sR (.cons qv .nil)))),
        match out with
        | .inl _ => True
        | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
    intro a m xv qv out hout
    simp only [cpaM5WrapInl, Comp.eval, mem_support_bind_iff, mem_support_pure_iff] at hout
    obtain ⟨_, _, rfl⟩ := hout
    trivial
  have hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote) (qv : ((authCodec S).Q).denote)
      (_ : Q xv.2.2.2.1 ∧ Q xv.2.2.2.2),
      ∀ out ∈ support ((cpaM5SendPreArmC S F opk).eval
          (.cons xv (.cons sR (.cons qv .nil)))),
        match out with
        | .inl _ => True
        | .inr chp => Q chp.1.2.1 ∧ Q chp.1.2.2 := by
    intro opk xv qv hxv out hout
    unfold cpaM5SendPreArmC at hout
    simp only [Comp.eval, mem_support_bind_iff] at hout
    obtain ⟨preA, hpreA, hout⟩ := hout
    rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), support_map, Set.mem_image] at hpreA
    obtain ⟨preL, hpreL, rfl⟩ := hpreA
    simp only [m5CpaSendPreClosedKC, letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, Comp.eval, pure_bind,
      Expr.eval, Env.get, Expr.v0, Expr.v1] at hpreL
    rw [projVal_pair (a := .prod authM5StateTy m5CpaMetaTy) (b := sendQTy),
      projVal_pair (a := authM5StateTy) (b := m5CpaMetaTy)] at hpreL
    dsimp only at hpreL
    have hM := m5CpaSendPreKC_paused_msgs_eq S F.K_on F.K_ro opk _ _ _ _ preL hpreL
    rcases preL with r | chp
    · rw [show embedVal m5CpaPreLegTy (Sum.inl r) = Sum.inl (embedVal m5CpaResLegTy r) from rfl] at hout
      simp only [Expr.eval, Env.get, Expr.v0, mem_support_bind_iff, mem_support_pure_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      trivial
    · rw [show embedVal m5CpaPreLegTy (Sum.inr chp) =
        Sum.inr ((chp.1, embedVal _ chp.2)) from rfl] at hout
      simp only [Expr.eval, Env.get, Expr.v0, mem_support_pure_iff] at hout
      subst hout
      change Q chp.1.2.1 ∧ Q chp.1.2.2
      have hxv' : Q (projVal sendQTy xv).2.2.2.1 ∧ Q (projVal sendQTy xv).2.2.2.2 := hxv
      simp only [v, Expr.eval, ext_refl_wk, get_cons_zero] at hM
      obtain ⟨h1, h2 | h2⟩ := hM
      · exact ⟨by simpa [h1] using hxv'.1, by simpa [h2] using hxv'.1⟩
      · exact ⟨by simpa [h1] using hxv'.1, by simpa [h2] using hxv'.2⟩
  cases t with
  | initPrin u => dsimp only; with_reducible exact hInl _ _ _
  | corruptIK u => dsimp only; with_reducible exact hInl _ _ _
  | genSPK u j => dsimp only; with_reducible exact hInl _ _ _
  | genOPK k j o => dsimp only; with_reducible exact hInl _ _ _
  | sendOPK u i bu m0 m1 =>
    dsimp only
    with_reducible refine hSend true _ _ ?_
    exact ht
  | sendNoOPK u i bu m0 m1 =>
    dsimp only
    with_reducible refine hSend false _ _ ?_
    exact ht
  | recvOPK k j o msg => dsimp only; with_reducible exact hInl _ _ _
  | recvNoOPK k j l msg => dsimp only; with_reducible exact hInl _ _ _
  | roQuery sec => dsimp only; with_reducible exact hInl _ _ _
  | roRootQuery rk dh => dsimp only; with_reducible exact hInl _ _ _
  | revealDhSecrets =>
    dsimp only
    intro out hout
    rw [Comp.eval, mem_support_pure_iff] at hout
    subst hout; trivial
  | registerKey sk => dsimp only; with_reducible exact hInl _ _ _

private theorem cpaM5KindChDoneC_msgs_pred (Q : _root_.SignalPqxdh.Bytes → Prop) (hNil : Q [])
    (sR : m5CpaShadowStTy.denote) (bOut : Bool) :
    ∀ ch ∈ support (cpaM5KindChDoneC.eval (.cons sR (.cons (t := .bool) bOut .nil))),
      Q ch.2.1 ∧ Q ch.2.2 := by
  intro ch hch
  unfold cpaM5KindChDoneC at hch
  change ch ∈ support ((liftM5Comp1 tlAuthPrim m5CpaChDoneLegC .unit :
    Comp pqAtomicOps aiAuthPrim.toIface _ _).eval (.cons sR (.cons (t := .bool) bOut .nil))) at hch
  rw [liftM5Comp1_eval tlAuthPrim (fun _ => rfl), support_map, Set.mem_image] at hch
  obtain ⟨chL, hchL, rfl⟩ := hch
  simp only [m5CpaChDoneLegC, Comp.eval, mem_support_pure_iff] at hchL
  subst hchL
  exact ⟨hNil, hNil⟩

/-- Structural predicate asserting every game query in `oa : OracleComp (unifSpec + G) α`
satisfies `P`. -/
@[expose] def AllGameQueriesM5 {κ : Type} {G : OracleSpec κ} (P : G.Domain → Prop) :
    {α : Type} → OracleComp (unifSpec + G) α → Prop :=
  fun oa =>
    OracleComp.construct (C := fun _ => Prop)
      (fun _ => True)
      (fun q _ r => match q with
        | .inl _ => ∀ u, r u
        | .inr t => P t ∧ ∀ u, r u)
      oa

/-- Pure-DSL stage-1 plaintext predicate for `aeadCpaM5_1KeyKindProg S b`: every challenge
plaintext pair `(m0, m1)` output by `eval1` satisfies `Q m0 ∧ Q m1` whenever `Q []` and all
`sendOPK`/`sendNoOPK` queries issued by `oa` satisfy `Q m0 ∧ Q m1`. -/
theorem aeadCpaM5_1KeyKindProg_choose_msgs_pred (S : Setup) (b : QueryBudget)
    (Q : _root_.SignalPqxdh.Bytes → Prop) (hNil : Q []) (fuel : ℕ)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAll : AllGameQueriesM5 (fun t : AuthQuery S => match t with
      | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
      | _ => True) oa) :
    ∀ cm ∈ support ((aeadCpaM5_1KeyKindProg S b).eval1 (fun _ => oa) () fuel false),
      Q cm.1.2.1 ∧ Q cm.1.2.2 := by
  intro cm hcm
  unfold TwoStageCostedReduction.eval1 at hcm
  simp only [mem_support_bind_iff] at hcm
  obtain ⟨⟨_, s0⟩, _, m, hm, hcm⟩ := hcm
  have hRun : ∀ (oa' : OracleComp (unifSpec + authSpec S) Bool),
      AllGameQueriesM5 (fun t : AuthQuery S => match t with
        | .sendOPK _ _ _ m0 m1 | .sendNoOPK _ _ _ m0 m1 => Q m0 ∧ Q m1
        | _ => True) oa' →
      ∀ (k : ℕ) (s : m5CpaShadowStTy.denote) (m'),
        m' ∈ support ((aeadCpaM5_1KeyKindProg S b).run1 false oa' k s) →
        match m' with
        | .done _ _ => True
        | .paused _ c _ _ _ => Q c.2.1 ∧ Q c.2.2 := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure bOut =>
      intro _ k s m' hm'
      simp only [TwoStageCostedReduction.run1, construct_pure] at hm'
      rw [mem_support_pure_iff] at hm'
      subst hm'; trivial
    | query_bind q kCont ih =>
      intro hAll' k s m' hm'
      rcases q with uq | t
      · simp only [AllGameQueriesM5, construct_query_bind] at hAll'
        simp only [TwoStageCostedReduction.run1, construct_query_bind] at hm'
        rw [mem_support_bind_iff] at hm'
        obtain ⟨u, _, hm'⟩ := hm'
        exact ih u (hAll' u) k s m' hm'
      · simp only [AllGameQueriesM5, construct_query_bind] at hAll'
        cases k with
        | zero =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind] at hm'
          rw [mem_support_pure_iff] at hm'
          subst hm'; trivial
        | succ k' =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind] at hm'
          rw [mem_support_bind_iff] at hm'
          obtain ⟨out, hout, hm'⟩ := hm'
          have hOut := cpaM5KindHandlePreC_paused_msgs_pred S (AuthKindFuels.ofBudget S b) Q s t
            hAll'.1 out hout
          rcases out with ⟨resp, s'⟩ | ⟨ch, pl, s'⟩
          · exact ih ((authCodec S).rdec t resp) (hAll'.2 _) k' s' m' hm'
          · rw [mem_support_pure_iff] at hm'
            subst hm'
            exact hOut
  have hm' := hRun oa hAll fuel s0 m hm
  cases m with
  | done bOut s' =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hcm
    obtain ⟨c, hc, rfl⟩ := hcm
    exact cpaM5KindChDoneC_msgs_pred Q hNil s' bOut c hc
  | paused t c p s' k =>
    simp only [mem_support_pure_iff] at hcm
    subst hcm
    exact hm'

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
