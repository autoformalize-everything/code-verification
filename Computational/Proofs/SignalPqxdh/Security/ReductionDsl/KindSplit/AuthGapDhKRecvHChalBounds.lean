/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost

/-!
# Direct `H.eval` Signing & DDH Challenge Query Caps for `a1g2RecvKindProgH`

Proves the `P`-free direct `H.eval` challenge-oracle query caps required by `gdhAdvOf`
for the hoisted M5 `gdhRecv` reduction `a1g2RecvKindProgH`:
1. `a1g2RecvKindProgH_sigBounded`: `isSigChalQuery ≤ 2 * min S.N_spk_tot S.N_recv`.
2. `a1g2RecvKindProgH_ddhBounded`: `isDdhChalQuery ≤ authGdhQueryBudget S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Expr Comp Env CostedReduction pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh (Setup QueryBudget Bytes AuthQuery AuthAdversary BoundedAdv PrimBaseSpec
  sigAndDdhSpec isSigChalQuery isDdhChalQuery)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface pqSigAndDdhIface gapDhDdhOracle)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authChalIfaceSigQueryWeight
  authChalIfaceDdhQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  letV bindV caseOptV findMV anyMV fgSimTy sendQTy recvQTy isAuthSessionQ gdhChalW gdhWS)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal embedEnv compRename compRename_eval mapComp mapComp_eval
  comp_queries_zero_of_zero tlAuthSigDdh tlAuthSigDdh_sigW tlAuthSigDdh_ddhW authQenc_eq)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels authQueryAtomicTy authRespAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase (
  dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  a1g2ShadowStTy sessAuxLegTy auxSessSliceE auxPutSessSliceE liftGdh1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  a1g2KindHandleH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecv (
  m5RecvExtraTy a1g2RecvShadowStTy a1gRecvLiftA1gArm liftA1gArmRen sampleMsgKeys80GdhC
  fgInitRecv2Dsl a1g2RecvInitDsl a1g2RecvKindInit a1g2RecvKindFinish)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvCost (
  a1g2RecvKindInit_queries_zero a1g2RecvKindFinish_sig_eq a1g2RecvKindFinish_ddh_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvH (
  checkBundleProvExactGdhCH checkBundleSpkHonIdealGdhCH matchIdealAuthHandshakePreC
  fgM5RecvSendShadowCH fgM5RecvSendShadowLegCH fgM5RecvShadowCH fgM5RecvShadowBH
  a1gRecvArm_sendH a1gRecvArm_recvH a1g2RecvKindHandleH a1g2RecvKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHCost (
  a1gRecvArm_sendH_bounds a1gRecvArm_recvH_bounds a1g2RecvKindHandleH_ddhQueries_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhChalBoundsH (
  IsSigQ IsDdhQ IsDdhLegQ StepQPost StepSigPot
  atomicComp_sigZero stepQPost_ret stepQPost_ite stepQPost_bind stepQPost_liftCs1_ddh
  stepSigPot_of_qPost patchWithShadowC_ddh_post rootPatchWithShadowC_ddh_post
  legGdh0_ddh legGdh0_liftChal legGdh0_sampleBytes32 legGdh0_queryPrim legGdh0_twoSide
  legGdh0_twoSideOpt legGdh0_mkSecretPos
  stepDdhL_ret stepDdhL_let stepDdhL_bind0 stepDdhL_bind stepDdhL_ite stepDdhL_caseOpt
  embedVal_fgSim_roLists a1g2RecvLike_sigBounded a1g2RecvLike_ddhBounded)

private theorem a1gRecvLiftA1gArm_eval {qTy : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [qTy, a1g2ShadowStTy, authQueryAtomicTy]
      (.prod authRespAtomicTy a1g2ShadowStTy))
    (qv : qTy.denote) (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote)
    (q : authQueryAtomicTy.denote) :
    (a1gRecvLiftA1gArm arm).eval (.cons qv (.cons (s, e) (.cons q .nil))) =
      (fun p => (p.1, (p.2, e))) <$> arm.eval (.cons qv (.cons s (.cons q .nil))) := by
  dsimp only [a1gRecvLiftA1gArm, Comp.eval, Expr.eval, Expr.v0, Expr.v1]
  simp only [Env.get, pure_bind]
  have hren := compRename_eval arm
    (liftA1gArmRen (a := qTy) (b := a1g2ShadowStTy) (c := a1g2RecvShadowStTy) (d := authQueryAtomicTy))
    (.cons qv (.cons s (.cons q .nil)))
    (.cons s (.cons qv (.cons ((s, e) : a1g2RecvShadowStTy.denote) (.cons q .nil))))
    (fun {a} v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => nomatch v)
  rw [hren, map_eq_bind_pure_comp]
  rfl

private theorem a1g2RecvKindHandleH_eval_nonSess (S : Setup) (b : QueryBudget)
    (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote) (t : AuthQuery S)
    (ht : isAuthSessionQ t = false) :
    (a1g2RecvKindHandleH S b).eval (.cons (s, e) (.cons ((authCodec S).qenc t) .nil)) =
      (fun p => (p.1, (p.2, e))) <$>
        (a1g2KindHandleH S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [a1g2RecvKindHandleH, a1g2KindHandleH]
  rw [dispatchAuthQ_eval_qenc .v1 _ t rfl, dispatchAuthQ_eval_qenc .v1 _ t rfl]
  dsimp only [dispatchAuthQEval]
  rw [authQenc_eq t]
  cases t <;> simp [isAuthSessionQ] at ht
  all_goals exact a1gRecvLiftA1gArm_eval _ _ s e _

private theorem mem_support_bind_ret_local {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {Sp : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg Sp}
    {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (e : Expr O (α :: Γ) β) (ρ : Env Γ) {p : β.denote}
    (hp : p ∈ support ((Comp.bind c (.ret e)).eval ρ)) :
    ∃ r0 ∈ support (c.eval ρ), p = e.eval (.cons r0 ρ) := by
  change p ∈ support (c.eval ρ >>= fun r0 => pure (e.eval (.cons r0 ρ))) at hp
  rw [mem_support_bind_iff] at hp
  obtain ⟨r0, hr0, hp⟩ := hp
  simp only [support_pure, Set.mem_singleton_iff] at hp
  exact ⟨r0, hr0, hp⟩

private theorem mem_support_bind_local {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {Sp : OracleSpec ι} {I : _root_.ReductionDsl.Iface Sg Sp}
    {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (d : Comp O I (α :: Γ) β) (ρ : Env Γ) {p : β.denote}
    (hp : p ∈ support ((Comp.bind c d).eval ρ)) :
    ∃ r0 ∈ support (c.eval ρ), p ∈ support (d.eval (.cons r0 ρ)) := by
  change p ∈ support (c.eval ρ >>= fun r0 => d.eval (.cons r0 ρ)) at hp
  rw [mem_support_bind_iff] at hp
  exact hp

private theorem a1g2RecvKindInit_post (S : Setup) (b : QueryBudget) (uv : Bytes × Bytes) :
    ∀ p ∈ support ((a1g2RecvKindInit S b).eval (.cons uv .nil)),
      2 * p.2.1.1.2 ≤ 2 * min S.N_spk_tot S.N_recv ∧
      p.2.1.1.1.2.2.1.length = 0 ∧ p.2.1.2.1.length = 0 ∧
      p.2.1.1.1.2.2.2.1.length = 0 ∧ p.2.1.2.2.2.2.1.length = 0 := by
  intro p hp
  obtain ⟨r0, hr0, rfl⟩ := mem_support_bind_ret_local _ _ _ hp
  have hEnv : (Env.cons uv .nil : Env [embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))]) =
      embedEnv (.cons (projVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32)) uv) .nil) := by
    simp [embedEnv, embedVal_projVal]
  have hr0' : r0 ∈ support (embedVal (.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy) <$>
      (a1g2RecvInitDsl S b.q_total).eval
        (.cons (projVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
          (_root_.SignalPqxdh.LegacyCosted.B 32)) uv) .nil)) := by
    erw [← mapComp_eval tlAuthSigDdh (a1g2RecvInitDsl S b.q_total)
      (comp_queries_zero_of_zero (fun _ => rfl) _)
      (.cons (projVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32)) uv) .nil)]
    erw [← hEnv]
    exact hr0
  rw [support_map, Set.mem_image] at hr0'
  obtain ⟨r1, hr1, rfl⟩ := hr0'
  obtain ⟨r2, hr2, rfl⟩ := mem_support_bind_ret_local _ _ _ hr1
  dsimp only [fgInitRecv2Dsl, liftGdhComp, bindV] at hr2
  obtain ⟨_, _, hr2⟩ := mem_support_bind_local _ _ _ hr2
  obtain ⟨_, _, hr2⟩ := mem_support_bind_local _ _ _ hr2
  obtain ⟨_, _, rfl⟩ := mem_support_bind_ret_local _ _ _ hr2
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  exact Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)

private theorem a1gRecvArm_sendH_sigPot (S : Setup) (b : QueryBudget) (opk : Bool)
    (qv : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy.denote)
    (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote) (q : authQueryAtomicTy.denote) :
    StepSigPot (fun p => 2 * p.2.1.1.2)
      ((a1gRecvArm_sendH S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons qv (.cons (s, e) (.cons q .nil))))
      (2 * s.1.2) := by
  refine stepSigPot_of_qPost ?_
  refine ⟨atomicComp_sigZero _ (a1gRecvArm_sendH_bounds S b opk).2.2.1 _, fun p hp => ?_⟩
  unfold a1gRecvArm_sendH at hp
  dsimp only [Comp.eval] at hp
  split at hp
  · change p ∈ support (pure (f := OracleComp (PrimBaseSpec + sigAndDdhSpec)) _) at hp
    rw [mem_support_pure_iff] at hp
    subst hp; exact le_rfl
  · change p ∈ support (Bind.bind
      (m := OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec)) _ _) at hp
    rw [mem_support_bind_iff] at hp
    rcases hp with ⟨_, _, hr⟩
    change p ∈ support (pure
      (f := OracleComp (PrimBaseSpec + _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec)) _) at hr
    rw [mem_support_pure_iff] at hr
    subst hr; exact le_rfl

private theorem mem_support_ite_ret_bind_ret_le {Sg : _root_.ReductionDsl.Sig}
    {O : _root_.ReductionDsl.Ops Sg} {ι : Type} {Sp : OracleSpec ι}
    {I : _root_.ReductionDsl.Iface Sg Sp} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (cond : Expr O Γ .bool) (e1 : Expr O Γ β) (c : Comp O I Γ α) (e2 : Expr O (α :: Γ) β)
    (ρ : Env Γ) (f : β.denote → ℕ) (k : ℕ)
    (h1 : f (e1.eval ρ) ≤ k) (h2 : ∀ r, f (e2.eval (.cons r ρ)) ≤ k)
    {p : β.denote} (hp : p ∈ support ((Comp.ite cond (.ret e1) (.bind c (.ret e2))).eval ρ)) :
    f p ≤ k := by
  change p ∈ support (if cond.eval ρ then pure (e1.eval ρ)
    else c.eval ρ >>= fun r => pure (e2.eval (.cons r ρ))) at hp
  split at hp
  · rw [mem_support_pure_iff] at hp; subst hp; exact h1
  · rw [mem_support_bind_iff] at hp
    rcases hp with ⟨r, _, hr⟩
    rw [mem_support_pure_iff] at hr; subst hr; exact h2 r

private theorem a1gRecvArm_recvH_sigPot (S : Setup) (b : QueryBudget) (opk : Bool)
    (qv : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy.denote)
    (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote) (q : authQueryAtomicTy.denote) :
    StepSigPot (fun p => 2 * p.2.1.1.2)
      ((a1gRecvArm_recvH S (AuthKindFuels.ofBudget S b) opk).eval
        (.cons qv (.cons (s, e) (.cons q .nil))))
      (2 * s.1.2) := by
  refine stepSigPot_of_qPost
    ⟨atomicComp_sigZero _ (a1gRecvArm_recvH_bounds S b opk).2.2.1 _, fun p hp => ?_⟩
  unfold a1gRecvArm_recvH at hp
  generalize liftGdh1 (fgM5RecvShadowBH S (AuthKindFuels.ofBudget S b) opk)
    (.pair (.snd (.fst (.fst (.fst .v1))))
      (.pair (auxSessSliceE (.snd (.fst .v1))) (.pair (.snd .v1) .v0))) = c at hp
  exact mem_support_ite_ret_bind_ret_le _ _ c _ _
    (β := .prod authRespAtomicTy a1g2RecvShadowStTy)
    (fun p => 2 * p.2.1.1.2) (2 * s.1.2)
    le_rfl (fun _ => le_rfl) hp

/-- Direct `H.eval` signing query cap (`2 * min S.N_spk_tot S.N_recv`) for `a1g2RecvKindProgH`. -/
theorem a1g2RecvKindProgH_sigBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2RecvKindProgH S b).eval (fun _ => A.1.run) uv)
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
  a1g2RecvLike_sigBounded S b (embedTy m5RecvExtraTy)
    (a1g2RecvKindInit S b) (a1g2RecvKindHandleH S b) (a1g2RecvKindFinish S b)
    (a1g2RecvKindInit_queries_zero S b authChalIfaceSigQueryWeight
      _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight tlAuthSigDdh_sigW)
    (a1g2RecvKindFinish_sig_eq S b)
    (fun x p hp => (a1g2RecvKindInit_post S b x p hp).1)
    (a1g2RecvKindHandleH_eval_nonSess S b)
    (fun s e t ht => by
      dsimp only [a1g2RecvKindHandleH]
      rw [dispatchAuthQ_eval_qenc .v1 _ t rfl]
      dsimp only [dispatchAuthQEval]
      rw [authQenc_eq t]
      cases t <;> simp [isAuthSessionQ] at ht
      · exact a1gRecvArm_sendH_sigPot S b true _ s e _
      · exact a1gRecvArm_sendH_sigPot S b false _ s e _
      · exact a1gRecvArm_recvH_sigPot S b true _ s e _
      · exact a1gRecvArm_recvH_sigPot S b false _ s e _)
    A uv

/-! ## Bilinear + quadratic DDH cap for `a1g2RecvKindProgH` -/

private theorem legGdh0_sampleDrKey96 {Δ : List (Ty pqSig)} (ρ : Env Δ) :
    ((liftGdhComp Comp.sampleDrKey96C).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ rfl ρ

private theorem legGdh0_sampleMsgKeys80 {Δ : List (Ty pqSig)} (ρ : Env Δ) :
    ((liftGdhComp sampleMsgKeys80GdhC).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ rfl ρ

private theorem legGdh0_checkBundleProvExactGdhCH (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (bu : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env Δ) :
    ((liftGdhComp (checkBundleProvExactGdhCH S F st bu)).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ (by
    simp [checkBundleProvExactGdhCH, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
      Comp.liftChal, letV, bindV, caseOptV, findMV, anyMV, Comp.letC, Comp.caseOptC,
      Comp.findBoundedM, Comp.anyBoundedM, Comp.queryPrim, Comp.queryPrimC, gdhChalW, Comp.queries]) ρ

private theorem legGdh0_checkBundleSpkHonIdealGdhCH (S : Setup) (F : AuthKindFuels)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (bu : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ] (ρ : Env Δ) :
    ((liftGdhComp (checkBundleSpkHonIdealGdhCH S F st bu)).eval ρ).IsQueryBoundP IsDdhLegQ 0 :=
  legGdh0_ddh _ (by
    simp [checkBundleSpkHonIdealGdhCH, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.findHonestHC,
      Comp.liftChal, letV, bindV, caseOptV, findMV, anyMV, Comp.letC, Comp.caseOptC,
      Comp.findBoundedM, Comp.anyBoundedM, Comp.queryPrim, Comp.queryPrimC, gdhChalW, Comp.queries]) ρ

private theorem fgM5RecvSendShadowLegCH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy))).denote) :
    StepQPost IsDdhLegQ ((liftGdhComp (fgM5RecvSendShadowLegCH S F opk)).eval (.cons inp .nil))
      (4 * inp.1.2.1.length + inp.1.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ inp.1.2.1.length + 1 ∧
        out.2.2.1.1.length ≤ inp.2.1.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ inp.1.2.2.1.length + 1 ∧
        out.2.2.1.2.2.1.length ≤ inp.2.1.2.2.1.length + 1) := by
  have hRefl :
      inp.1.2.1.length ≤ inp.1.2.1.length + 1 ∧
      inp.2.1.1.length ≤ inp.2.1.1.length + 1 ∧
      inp.1.2.2.1.length ≤ inp.1.2.2.1.length + 1 ∧
      inp.2.1.2.2.1.length ≤ inp.2.1.2.2.1.length + 1 :=
    ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  unfold fgM5RecvSendShadowLegCH fgM5RecvSendShadowCH
  dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <|
    stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun uE => ?_
  refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun pp => ?_
  refine stepDdhL_let ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun ok => ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun ekSk => ?_
  refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun coins => ?_
  refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun ephSk => ?_
  refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun spqrCoins => ?_
  refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun spk => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun v1 => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun v2 => ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun enc => ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun sc => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ekPk => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ephPk => ?_
  refine stepDdhL_bind0 (legGdh0_checkBundleProvExactGdhCH S F _ _ _) fun prov => ?_
  refine stepDdhL_bind0 (legGdh0_checkBundleSpkHonIdealGdhCH S F _ _ _) fun spkHonId => ?_
  refine stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_ite ?_ ?_
  · refine stepDdhL_bind0 (legGdh0_sampleDrKey96 _) fun drKey => ?_
    refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun rk1 => ?_
    refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun ck10 => ?_
    refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun mkSeed => ?_
    refine stepDdhL_bind0 (legGdh0_sampleBytes32 _) fun ck11 => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun sp? => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun sp => ?_
    refine stepDdhL_bind0 (legGdh0_sampleMsgKeys80 _) fun mk => ?_
    refine stepDdhL_let ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ct => ?_
    refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
    exact stepDdhL_ret hRefl
  · refine stepDdhL_let ?_
    refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun spkSk => ?_
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p1 => ?_
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p2 => ?_
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p3 => ?_
    refine stepDdhL_bind0 (legGdh0_twoSideOpt _ _) fun p4 => ?_
    refine stepDdhL_let ?_
    refine stepDdhL_bind (k2 := inp.1.2.2.1.length)
      (patchWithShadowC_ddh_post F.K_ro Var.vz _ _ _ _)
      (fun dr hdr => ?_) le_rfl
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun dhR => ?_
    refine stepDdhL_bind0 (legGdh0_mkSecretPos _ _) fun posR => ?_
    refine stepDdhL_bind (k2 := 0) (rootPatchWithShadowC_ddh_post F.K_ro _ _ _ _ _ _)
      (fun rkOut hrk => ?_) (Nat.add_zero _).le
    refine stepDdhL_bind0 (k := 0) (legGdh0_queryPrim _ _ _) fun mkSeed => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ck11 => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun sp? => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret ⟨hdr.1, hdr.2, hrk.1, hrk.2⟩) fun sp => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun mk => ?_
    refine stepDdhL_let ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ct => ?_
    refine stepDdhL_let <| stepDdhL_let ?_
    exact stepDdhL_ret ⟨hdr.1, hdr.2, hrk.1, hrk.2⟩

private theorem fgM5RecvShadowCH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (simR : fgSimTy.denote) (saux : sessAuxLegTy.denote) (extra : m5RecvExtraTy.denote)
    (x : recvQTy.denote)
    (hdr : _root_.SignalPqxdh.Security.ReductionDsl.handshakeHdrTy.denote)
    (sim0 : fgSimTy.denote)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))).denote) :
    StepQPost IsDdhLegQ
      ((liftGdhComp (fgM5RecvShadowCH S F opk
        (Γ₁ := fgSimTy :: _root_.SignalPqxdh.Security.ReductionDsl.handshakeHdrTy :: recvQTy :: m5RecvExtraTy :: sessAuxLegTy :: fgSimTy :: [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))])
        (Γ₂ := sessAuxLegTy :: fgSimTy :: [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))])
        (Γ₃ := m5RecvExtraTy :: sessAuxLegTy :: fgSimTy :: [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))])
        (Γ₄ := recvQTy :: m5RecvExtraTy :: sessAuxLegTy :: fgSimTy :: [.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))])
        Var.vz Var.vz Var.vz Var.vz)).eval
        (.cons simR (.cons hdr (.cons x (.cons extra (.cons saux (.cons sim0 (.cons inp .nil))))))))
      (4 * simR.2.1.length + simR.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ simR.2.1.length + 1 ∧
        out.2.2.1.length ≤ saux.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ simR.2.2.1.length + 1 ∧
        out.2.2.2.2.1.length ≤ saux.2.2.1.length + 1) := by
  have hRefl :
      simR.2.1.length ≤ simR.2.1.length + 1 ∧
      saux.1.length ≤ saux.1.length + 1 ∧
      simR.2.2.1.length ≤ simR.2.2.1.length + 1 ∧
      saux.2.2.1.length ≤ saux.2.2.1.length + 1 :=
    ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩
  unfold fgM5RecvShadowCH
  dsimp only [liftGdhComp, letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC]
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun ok => ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun kE => ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun bE => ?_
  refine stepDdhL_bind0 (legGdh0_ddh _ (by cases opk <;> simp [Comp.queries]) _) fun oChk => ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun oKey => ?_
  refine stepDdhL_let ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun can => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun canE => ?_
  refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ss? => ?_
  refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun ss => ?_
  refine stepDdhL_bind0 (legGdh0_twoSideOpt _ _) fun p4 => ?_
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pIk1 => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pPeerIk1 => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pSpk1 => ?_
  refine stepDdhL_bind0 ((stepDdhL_caseOpt (Post := fun _ => True) (stepDdhL_ret trivial)
    fun _ => stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun _ => stepDdhL_ret trivial).1) fun pOpk1? => ?_
  refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pEk1 => ?_
  refine stepDdhL_let <| stepDdhL_let ?_
  refine stepDdhL_bind0 (legGdh0_ddh _ (by
    simp [findMV, Comp.findBoundedM, matchIdealAuthHandshakePreC, bindV, caseOptV, Comp.caseOptC,
      Comp.queryPrimC, gdhChalW, Comp.queries]) _) fun matched? => ?_
  refine stepDdhL_let ?_
  refine stepDdhL_caseOpt ?_ (fun s => ?_)
  · refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p1 => ?_
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p2 => ?_
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun p3 => ?_
    refine stepDdhL_let ?_
    refine stepDdhL_bind (k2 := simR.2.2.1.length)
      (patchWithShadowC_ddh_post F.K_ro Var.vz _ _ _ _)
      (fun dkL hdk => ?_) le_rfl
    refine stepDdhL_bind0 (legGdh0_twoSide _ _) fun posR => ?_
    refine stepDdhL_bind (k2 := 0) (rootPatchWithShadowC_ddh_post F.K_ro _ _ _ _ _ _)
      (fun rkOut hrk => ?_) (Nat.add_zero _).le
    refine stepDdhL_let <| stepDdhL_let ?_
    refine stepDdhL_bind0 (k := 0) (legGdh0_liftChal _ _) fun sp => ?_
    refine stepDdhL_ite (stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun mkSeed => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun ck11 => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun spqr? => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) fun spqr => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun mk => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pt? => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩) fun pt => ?_
    refine stepDdhL_let ?_
    exact stepDdhL_ret ⟨hdk.1, hdk.2, hrk.1, hrk.2⟩
  · refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pEph1 => ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun pEph2 => ?_
    refine stepDdhL_ite (stepDdhL_ret hRefl) ?_
    refine stepDdhL_bind0 (legGdh0_queryPrim _ _ _) fun spqr? => ?_
    refine stepDdhL_caseOpt (stepDdhL_ret hRefl) fun spqr => ?_
    refine stepDdhL_ite ?_ (stepDdhL_ret hRefl)
    refine stepDdhL_bind0 (legGdh0_liftChal _ _) fun sp => ?_
    refine stepDdhL_let ?_
    exact stepDdhL_ret hRefl

private theorem fgM5RecvShadowBH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy))).denote) :
    StepQPost IsDdhLegQ ((liftGdhComp (fgM5RecvShadowBH S F opk)).eval (.cons inp .nil))
      (4 * inp.1.2.1.length + inp.1.2.2.1.length)
      (fun out => out.2.1.2.1.length ≤ inp.1.2.1.length + 1 ∧
        out.2.2.1.length ≤ inp.2.1.1.length + 1 ∧
        out.2.1.2.2.1.length ≤ inp.1.2.2.1.length + 1 ∧
        out.2.2.2.2.1.length ≤ inp.2.1.2.2.1.length + 1) := by
  unfold fgM5RecvShadowBH
  dsimp only [liftGdhComp, letV, Comp.letC]
  refine stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let <| stepDdhL_let ?_
  exact fgM5RecvShadowCH_ddh_post S F opk _ _ _ _ _ _ _

private theorem a1gRecvArm_sendH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (qv : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy.denote)
    (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote) (q : authQueryAtomicTy.denote) :
    StepQPost IsDdhQ
      ((a1gRecvArm_sendH S F opk).eval (.cons qv (.cons (s, e) (.cons q .nil))))
      (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length)
      (fun p => p.2.1.1.1.2.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧
        p.2.1.2.1.length ≤ s.2.1.length + 1 ∧
        p.2.1.1.1.2.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧
        p.2.1.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1) := by
  unfold a1gRecvArm_sendH
  refine stepQPost_ite _ _ _ _
    (stepQPost_ret _ _ ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) ?_
  have hLenS : (projVal fgSimTy s.1.1.2).2.1.length = s.1.1.2.2.1.length ∧
      (projVal fgSimTy s.1.1.2).2.2.1.length = s.1.1.2.2.2.1.length := by
    refine ⟨?_, ?_⟩
    · change (s.1.1.2.2.1.map _).length = _; exact List.length_map _
    · change (s.1.1.2.2.2.1.map _).length = _; exact List.length_map _
  refine stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_liftCs1_ddh (liftGdhComp (fgM5RecvSendShadowLegCH S F opk)) _ _
      (by
        have h := fgM5RecvSendShadowLegCH_ddh_post S F opk
          (projVal (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy sendQTy)))
            (s.1.1.2, ((s.2.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), (e, qv))))
        change StepQPost IsDdhLegQ _ (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length) _
        rw [← hLenS.1, ← hLenS.2]
        exact h)
      (Post := fun r => r.2.1.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧
        r.2.2.1.1.length ≤ s.2.1.length + 1 ∧
        r.2.1.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧
        r.2.2.1.2.2.1.length ≤ s.2.2.2.2.1.length + 1)
      (fun v hv => by
        obtain ⟨h1, h2, h3, h4⟩ := hv
        have he1 := (embedVal_fgSim_roLists s.1.1.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2.1 v.2.1.2.2.2.2).1
        have he2 := (embedVal_fgSim_roLists s.1.1.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2.1 v.2.1.2.2.2.2).2.1
        change (embedVal fgSimTy v.2.1).2.1.length ≤ _ ∧
          (v.2.2.1.1.map _).length ≤ _ ∧
          (embedVal fgSimTy v.2.1).2.2.1.length ≤ _ ∧
          (v.2.2.1.2.2.1.map _).length ≤ _
        rw [he1, he2, List.length_map, List.length_map]
        have hp1 : (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqFgEntryTy) s.2.1).length = s.2.1.length := by
          change (s.2.1.map _).length = _; exact List.length_map _
        have hp2 : (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) s.2.2.2.2.1).length = s.2.2.2.2.1.length := by
          change (s.2.2.2.2.1.map _).length = _; exact List.length_map _
        change v.2.1.2.1.length ≤ (projVal fgSimTy s.1.1.2).2.1.length + 1 at h1
        change v.2.2.1.1.length ≤ (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqFgEntryTy) s.2.1).length + 1 at h2
        change v.2.1.2.2.1.length ≤ (projVal fgSimTy s.1.1.2).2.2.1.length + 1 at h3
        change v.2.2.1.2.2.1.length ≤ (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) s.2.2.2.2.1).length + 1 at h4
        rw [hLenS.1] at h1; rw [hp1] at h2; rw [hLenS.2] at h3; rw [hp2] at h4
        exact ⟨h1, h2, h3, h4⟩))
    (fun r hr => stepQPost_ret _ _ hr) (Nat.add_zero _).le

private theorem a1gRecvArm_recvH_ddh_post (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (qv : _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy.denote)
    (s : a1g2ShadowStTy.denote) (e : (embedTy m5RecvExtraTy).denote) (q : authQueryAtomicTy.denote) :
    StepQPost IsDdhQ
      ((a1gRecvArm_recvH S F opk).eval (.cons qv (.cons (s, e) (.cons q .nil))))
      (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length)
      (fun p => p.2.1.1.1.2.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧
        p.2.1.2.1.length ≤ s.2.1.length + 1 ∧
        p.2.1.1.1.2.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧
        p.2.1.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1) := by
  unfold a1gRecvArm_recvH
  refine stepQPost_ite _ _ _ _
    (stepQPost_ret _ _ ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, Nat.le_succ _⟩) ?_
  have hLenS : (projVal fgSimTy s.1.1.2).2.1.length = s.1.1.2.2.1.length ∧
      (projVal fgSimTy s.1.1.2).2.2.1.length = s.1.1.2.2.2.1.length := by
    refine ⟨?_, ?_⟩
    · change (s.1.1.2.2.1.map _).length = _; exact List.length_map _
    · change (s.1.1.2.2.2.1.map _).length = _; exact List.length_map _
  refine stepQPost_bind (k2 := 0) _ _ _
    (stepQPost_liftCs1_ddh (liftGdhComp (fgM5RecvShadowBH S F opk)) _ _
      (by
        have h := fgM5RecvShadowBH_ddh_post S F opk
          (projVal (.prod fgSimTy (.prod sessAuxLegTy (.prod m5RecvExtraTy recvQTy)))
            (s.1.1.2, ((s.2.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1), (e, qv))))
        change StepQPost IsDdhLegQ _ (4 * s.1.1.2.2.1.length + s.1.1.2.2.2.1.length) _
        rw [← hLenS.1, ← hLenS.2]
        exact h)
      (Post := fun r => r.2.1.2.1.length ≤ s.1.1.2.2.1.length + 1 ∧
        r.2.2.1.length ≤ s.2.1.length + 1 ∧
        r.2.1.2.2.1.length ≤ s.1.1.2.2.2.1.length + 1 ∧
        r.2.2.2.2.1.length ≤ s.2.2.2.2.1.length + 1)
      (fun v hv => by
        obtain ⟨h1, h2, h3, h4⟩ := hv
        have he1 := (embedVal_fgSim_roLists s.1.1.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2.1 v.2.1.2.2.2.2).1
        have he2 := (embedVal_fgSim_roLists s.1.1.2 v.2.1.1 v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2.1 v.2.1.2.2.2.2).2.1
        change (embedVal fgSimTy v.2.1).2.1.length ≤ _ ∧
          (v.2.2.1.map _).length ≤ _ ∧
          (embedVal fgSimTy v.2.1).2.2.1.length ≤ _ ∧
          (v.2.2.2.2.1.map _).length ≤ _
        rw [he1, he2, List.length_map, List.length_map]
        have hp1 : (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqFgEntryTy) s.2.1).length = s.2.1.length := by
          change (s.2.1.map _).length = _; exact List.length_map _
        have hp2 : (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) s.2.2.2.2.1).length = s.2.2.2.2.1.length := by
          change (s.2.2.2.2.1.map _).length = _; exact List.length_map _
        change v.2.1.2.1.length ≤ (projVal fgSimTy s.1.1.2).2.1.length + 1 at h1
        change v.2.2.1.length ≤ (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqFgEntryTy) s.2.1).length + 1 at h2
        change v.2.1.2.2.1.length ≤ (projVal fgSimTy s.1.1.2).2.2.1.length + 1 at h3
        change v.2.2.2.2.1.length ≤ (projVal (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.seqRootEntryTy) s.2.2.2.2.1).length + 1 at h4
        rw [hLenS.1] at h1; rw [hp1] at h2; rw [hLenS.2] at h3; rw [hp2] at h4
        exact ⟨h1, h2, h3, h4⟩))
    (fun r hr => stepQPost_ret _ _ hr) (Nat.add_zero _).le

/-- Direct `H.eval` DDH query cap (`authGdhQueryBudget S b`) for `a1g2RecvKindProgH`. -/
theorem a1g2RecvKindProgH_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (uv : Bytes × Bytes) :
    IsQueryBoundP (spec := PrimBaseSpec + sigAndDdhSpec)
      ((a1g2RecvKindProgH S b).eval (fun _ => A.1.run) uv)
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
  a1g2RecvLike_ddhBounded S b (embedTy m5RecvExtraTy)
    (a1g2RecvKindInit S b) (a1g2RecvKindHandleH S b) (a1g2RecvKindFinish S b)
    (a1g2RecvKindInit_queries_zero S b authChalIfaceDdhQueryWeight
      _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight tlAuthSigDdh_ddhW)
    (a1g2RecvKindHandleH_ddhQueries_le S b)
    (a1g2RecvKindFinish_ddh_le S b)
    (fun x p hp => (a1g2RecvKindInit_post S b x p hp).2)
    (a1g2RecvKindHandleH_eval_nonSess S b)
    (fun s e t ht => by
      dsimp only [a1g2RecvKindHandleH]
      rw [dispatchAuthQ_eval_qenc .v1 _ t rfl]
      dsimp only [dispatchAuthQEval]
      rw [authQenc_eq t]
      cases t <;> simp [isAuthSessionQ] at ht
      · exact a1gRecvArm_sendH_ddh_post S (AuthKindFuels.ofBudget S b) true _ s e _
      · exact a1gRecvArm_sendH_ddh_post S (AuthKindFuels.ofBudget S b) false _ s e _
      · exact a1gRecvArm_recvH_ddh_post S (AuthKindFuels.ofBudget S b) true _ s e _
      · exact a1gRecvArm_recvH_ddh_post S (AuthKindFuels.ofBudget S b) false _ s e _)
    A uv

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKRecvHChalBounds
