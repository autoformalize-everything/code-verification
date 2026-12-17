/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhSigBound
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdComb -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDh -- proof-setup: allow-public-import

/-!
# One-Key `Auth` `GapDhWithSign` `ReductionDsl` Adversary Wiring

**Checked by Lean.** Packages `fgAuth1KeyGapDhProg S b.q_total` as `fgAuth1KeyGapDhDslAdv` and
proves `gapDhWithSignExp` equivalence with `fgAuth1KeyGapDhAdv4` together with
`GapDhWithSignAdv.Bounded` for both adversaries.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security Proofs.SignalPqxdh.Security.FgGapDh1Key
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
open OracleSpec OracleComp

/-- One-key `Auth` `GapDhWithSign` reduction `fgAuth1KeyGapDhProg S b.q_total` packaged as a
    `GapDhWithSignAdv`. -/
@[expose] def fgAuth1KeyGapDhDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := (fgAuth1KeyGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

section Helpers
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle

private theorem primBaseImpl_eq (P : Primitives) : primBaseImpl P = QueryImpl.ofLift unifSpec ProbComp + primImpl P :=
  rfl

private theorem isQueryBoundP_unifGdhSign_zero {α : Type} (mx : ProbComp α)
    (P : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Prop) [DecidablePred P] (hUnif : ∀ n : ℕ,
      ¬ P (Sum.inl (Sum.inl n))) :
    IsQueryBoundP (unifGdhSign mx) P 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure P a 0
  | query_bind n r ih =>
    change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>= fun u =>
      unifGdhSign (r u)) P 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hUnif n), fun u => (ih u).mono (Nat.zero_le _)⟩

private theorem mem_support_unifGdhSign {α : Type} {mx : ProbComp α} {x : α} (hx : x ∈ support (unifGdhSign mx)) :
    x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    change x ∈ support (pure a : OracleComp GdhSignSimSpec α) at hx
    simpa using hx
  | query_bind n r ih =>
    change x ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>= fun u =>
      unifGdhSign (r u)) at hx
    rw [MonadAttach.mem_support_bind] at hx ⊢
    rcases hx with ⟨u, _, hru⟩
    exact ⟨u, mem_support_query _ _, ih u hru⟩

private theorem isQueryBoundP_fgAuth1KeyGapDhProg_of_runAt (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (P : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Prop) [DecidablePred P] (N : ℕ) (hUnif : ∀ n : ℕ,
      ¬ P (Sum.inl (Sum.inl n)))
    (hAt : ∀ useDh1 t sIdx, IsQueryBoundP (fgAuth1KeyGapDhRunAt useDh1 t sIdx S b A U V) P N) :
    IsQueryBoundP ((fgAuth1KeyGapDhProg S b.q_total).eval (fun _ => A.1.run) (U, V)) P N := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [fgAuth1KeyGapDhProg]
  rw [a1g2InitDsl_eval]
  simp only [bind_assoc, pure_bind]
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ P hUnif) fun role hRole => ?_).mono (Nat.zero_add N).le
  obtain ⟨useDh1, t, rfl⟩ := sampleRole2Prob_mem_support S (mem_support_unifGdhSign hRole)
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ P hUnif) fun spk hSpk => ?_).mono (Nat.zero_add N).le
  obtain ⟨sIdx, rfl⟩ := sampleSpkPair2Prob_mem_support S (mem_support_unifGdhSign hSpk)
  convert hAt useDh1 t sIdx using 1
  exact congrArg (unifGdhSign ($ᵗ Bool) >>= ·) (funext fun secb =>
    a1g2Run_eq S b.q_total U V useDh1 t sIdx A.1.run hA secb)

private def a1g2AtInitDsl (S : Setup) (K : Nat) : CS [a1gParams2Ty] (.prod .unit a1g2StTy) :=
  bindV (Comp.sampleBoolC (Γ := [a1gParams2Ty])) fun secb =>
  .ret (.pair .litUnit
    (.pair (.pair (.var (.vs .vz)) (emptySimE (v secb))) (.litNat (min K (min S.N_spk_tot S.N_recv)))))

private def a1g2AtProg (S : Setup) (K : Nat) :
    CostedReduction pqxdhOps pqSigAndDdhIface (authSpec S) (authCodec S) a1gParams2Ty .unit .bool (B 32) where
  σ := a1g2StTy; init := a1g2AtInitDsl S K; handle := a1g2HandleDsl S K; finish := a1g2FinishDsl S K

private theorem a1g2AtInitDsl_eval (S : Setup) (K : Nat) (pa : a1gParams2Ty.denote) :
    (a1g2AtInitDsl S K).eval (.cons pa .nil) =
    (unifGdhSign ($ᵗ Bool) >>= fun secb => pure ((), a1g2StToVal S K pa (FgAuth1KeySimState.empty S secb))) := by
  simp only [a1g2AtInitDsl, bindV, Comp.eval, unifGdhSign, pqSigAndDdhIface, pqChalIface]
  exact congrArg (_ >>= ·) (funext fun secb => by
    simp only [v, emptySimE, emptyAuthStE, fsMk, stMk, Expr.eval, Env.get_vz, Env.get_vs, Ext.refl_wk, a1g2StToVal,
      a1gClampedSigB, FgAuth1KeySimState.empty, Nat.sub_self, Nat.sub_zero]
    rfl)

section BilinearSignHelpers
open Proofs.SignalPqxdh.Security.FgGapDh
open _root_.ReductionDsl (isQueryBoundP_of_imp isQueryBoundP_or_add)

private abbrev a1g_isDdhSign (q : GdhSignSimSpec.Domain) : Prop := isDdhChalQuery q = true
private theorem ddhSign_pure {α : Type} (x : α) (n : ℕ) :
    IsQueryBoundP (pure x : OracleComp GdhSignSimSpec α) a1g_isDdhSign n :=
  isQueryBoundP_pure _ x n
private theorem ddhSign_bind0 {α β : Type} {n : ℕ} {mx : OracleComp GdhSignSimSpec α}
    {f : α → OracleComp GdhSignSimSpec β}
    (h1 : IsQueryBoundP mx a1g_isDdhSign 0) (h2 : ∀ x ∈ support mx, IsQueryBoundP (f x) a1g_isDdhSign n) :
    IsQueryBoundP (mx >>= f) a1g_isDdhSign n := by
  simpa using isQueryBoundP_bind h1 h2

private theorem ddhSign_lift {α : Type} {n : ℕ} {mx : OracleComp FgGapDh.GdhSimSpec α}
    (h : IsQueryBoundP mx a1g_isDdhGdh n) :
    IsQueryBoundP (liftGdhToSign mx) a1g_isDdhSign n := by
  induction mx using OracleComp.inductionOn generalizing n with
  | pure a => exact ddhSign_pure a n
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    cases t with
    | inl bq =>
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>= fun u =>
        liftGdhToSign (r u)) a1g_isDdhSign n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun hc => by cases hc), fun u => by
        simpa [a1g_isDdhSign, isDdhChalQuery] using ih u (by simpa [a1g_isDdhGdh] using h.2 u)⟩
    | inr dq =>
      have hn : 0 < n := h.1.resolve_left (by simp [a1g_isDdhGdh])
      change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        liftGdhToSign (r u)) a1g_isDdhSign n
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr hn, fun u => by
        simpa [a1g_isDdhSign, isDdhChalQuery] using ih u (by simpa [a1g_isDdhGdh] using h.2 u)⟩

private theorem mem_support_liftGdhToSign_iff {α : Type} (mx : OracleComp FgGapDh.GdhSimSpec α) (x : α) :
    x ∈ support (liftGdhToSign mx) ↔ x ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [liftGdhToSign]
  | query_bind t r ih =>
    cases t with
    | inl bq =>
      change x ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>= fun u =>
        liftGdhToSign (r u)) ↔
        x ∈ support (liftM (OracleSpec.query (spec := FgGapDh.GdhSimSpec) (Sum.inl bq)) >>= r)
      simp only [mem_support_bind_iff, mem_support_query, true_and, ih]
      exact Iff.rfl
    | inr dq =>
      change x ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        liftGdhToSign (r u)) ↔
        x ∈ support (liftM (OracleSpec.query (spec := FgGapDh.GdhSimSpec) (Sum.inr dq)) >>= r)
      simp only [mem_support_bind_iff, mem_support_query, true_and, ih]
      exact Iff.rfl

private theorem ddhSign_unif {α : Type} (mx : OracleComp unifSpec α) :
    IsQueryBoundP (unifGdhSign mx) a1g_isDdhSign 0 :=
  ddhSign_lift (ddhGdh_unif mx)
private theorem ddhSign_primQ (t : PrimQuery) : IsQueryBoundP (primGdhSignQ t) a1g_isDdhSign 0 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) a1g_isDdhSign (Sum.inl (Sum.inr t)) 0).2 (fun hc => by cases hc)
private theorem ddhSign_sigChalQ (m : Bytes) : IsQueryBoundP (sigChalQ m) a1g_isDdhSign 0 :=
  (isQueryBoundP_query_iff (spec := GdhSignSimSpec) a1g_isDdhSign (Sum.inr (Sum.inl (.sign m))) 0).2 (fun hc => by
  cases hc)

private theorem ddhGdh_fgRunRecvOPKAuthGdh (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st st0 : FgAuthSimState S) (hFgEq : st.fgL = st0.fgL) (hRtEq : st.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgRunRecvOPKAuthGdh S maxLen k j o msg st) a1g_isDdhGdh (4 * (a1g_rDone st0 + a1g_sDone st0) +
      (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgRunRecvOPKAuthGdh S maxLen k j o msg st), a1g_SessStepPost st0 p.2 := by
  have hSt0 : a1g_SessStepPost st0 st := by
    unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone
    rw [hFgEq, hRtEq]
    exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  unfold fgRunRecvOPKAuthGdh
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_embedPrim _) fun _ _ => ?_
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.principals.find? _ with _ | ⟨_, kEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.spkBundles.find? _ with _ | ⟨_, bEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.opkEntries.find? _ with _ | ⟨_, _⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  dsimp only
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ?_
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
  rcases ss? with _ | ss
  · exact ddhGdh_step_pure _ _ _ hSt0
  exact ddhGdh_step_bind0 (ddhGdh_twoSide _ _ _ _) fun pos4 _ =>
    ddhGdh_fgFinishRecvAuthGdh S maxLen k j msg kEntry bEntry ss (some pos4) _ st st0 hFgEq hRtEq

private theorem ddhGdh_fgRunRecvNoOPKAuthGdh (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st st0 : FgAuthSimState S) (hFgEq : st.fgL = st0.fgL) (hRtEq : st.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgRunRecvNoOPKAuthGdh S maxLen k j l msg st) a1g_isDdhGdh (4 * (a1g_rDone st0 + a1g_sDone st0) +
      (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgRunRecvNoOPKAuthGdh S maxLen k j l msg st), a1g_SessStepPost st0 p.2 := by
  have hSt0 : a1g_SessStepPost st0 st := by
    unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone
    rw [hFgEq, hRtEq]
    exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  unfold fgRunRecvNoOPKAuthGdh
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_embedPrim _) fun _ _ => ?_
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.principals.find? _ with _ | ⟨_, kEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.spkBundles.find? _ with _ | ⟨_, bEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  dsimp only
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ?_
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
  rcases ss? with _ | ss
  · exact ddhGdh_step_pure _ _ _ hSt0
  exact ddhGdh_fgFinishRecvAuthGdh S maxLen k j msg kEntry bEntry ss none _ st st0 hFgEq hRtEq

private theorem ddhSign_liftAuthSimStep1Key {S : Setup} {n : ℕ}
    {f : FgAuthSimState S → OracleComp FgGapDh.GdhSimSpec (AuthResponse × FgAuthSimState S)}
    {st : FgAuth1KeySimState S} {P : FgAuthSimState S → Prop} (hf : IsQueryBoundP (f st.sim) a1g_isDdhGdh n ∧
      ∀ p ∈ support (f st.sim), P p.2) :
    IsQueryBoundP (liftAuthSimStep1Key f st) a1g_isDdhSign n ∧ ∀ p ∈ support
    (liftAuthSimStep1Key f st), P p.2.sim := by
  unfold liftAuthSimStep1Key
  refine ⟨(isQueryBoundP_bind (n := n) (m := 0) (ddhSign_lift hf.1) fun _ _ => ddhSign_pure _ 0).mono (by omega),
    fun p hp => ?_⟩
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨⟨r, sim'⟩, hsim, rfl⟩
  exact hf.2 (r, sim') ((mem_support_liftGdhToSign_iff _ _).mp hsim)

private def a1g_FgEqPost {S : Setup} (st st' : FgAuthSimState S) : Prop := st'.fgL = st.fgL ∧ st'.fgRootL = st.fgRootL
private def a1g_RoRootStepPost {S : Setup} (st st' : FgAuthSimState S) : Prop :=
  a1g_rtRDone st' ≤ a1g_rtRDone st + 1 ∧ a1g_rtSDone st' = a1g_rtSDone st ∧ st'.fgL = st.fgL
private theorem ddhSign_step_pure {α : Type} (x : α) (n : ℕ) {P : α → Prop} (h : P x) :
    IsQueryBoundP (pure x : OracleComp GdhSignSimSpec α) a1g_isDdhSign n ∧
    ∀ p ∈ support (pure x : OracleComp GdhSignSimSpec α), P p :=
  ⟨ddhSign_pure x n, fun _ hp => by simp only [support_pure, Set.mem_singleton_iff] at hp; rwa [hp]⟩

private theorem ddhSign_fgAuthInitPrin1KeyGdh {S : Setup} (prinFlag : Bool) (prinIdx : ℕ) (Up : Bytes)
    (u : Fin S.N_id) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuthInitPrin1KeyGdh prinFlag prinIdx Up u st) a1g_isDdhSign 0 ∧ ∀ p ∈ support
    (fgAuthInitPrin1KeyGdh prinFlag prinIdx Up u st), a1g_FgEqPost st.sim p.2.sim := by
  unfold fgAuthInitPrin1KeyGdh
  split
  · exact ddhSign_step_pure _ 0 ⟨rfl, rfl⟩
  · exact ⟨ddhSign_bind0 (ddhSign_unif _) fun _ _ => ddhSign_bind0 (ddhSign_primQ _) fun _ _ =>
      ddhSign_pure _ 0, fun _ hp => by
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, _, _, _, rfl⟩
      exact ⟨rfl, rfl⟩⟩

private theorem ddhSign_fgAuthGenSPK1KeyGdh (prinFlag : Bool) (prinIdx : ℕ) (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes) (u : Fin S.N_id) (j : Fin S.N_recv)
    (st : FgAuth1KeySimState S) :
    IsQueryBoundP
    (fgAuthGenSPK1KeyGdh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st) a1g_isDdhSign 0 ∧
    ∀ p ∈ support
    (fgAuthGenSPK1KeyGdh prinFlag prinIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st),
    a1g_FgEqPost st.sim p.2.sim := by
  unfold fgAuthGenSPK1KeyGdh
  split
  · split
    · exact ddhSign_step_pure _ 0 ⟨rfl, rfl⟩
    · rcases st.sim.base.principals.find? _ with _ | ⟨_, _⟩
      · exact ddhSign_step_pure _ 0 ⟨rfl, rfl⟩
      · dsimp only
        split
        · exact ddhSign_step_pure _ 0 ⟨rfl, rfl⟩
        · exact ⟨ddhSign_bind0 (ddhSign_unif _) fun _ _ => ddhSign_bind0 (ddhSign_primQ _) fun _ _ =>
            ddhSign_bind0 (ddhSign_sigChalQ _) fun _ _ => ddhSign_bind0 (ddhSign_unif _) fun _ _ =>
            ddhSign_bind0 (ddhSign_primQ _) fun ⟨_, _⟩ _ => ddhSign_bind0 (ddhSign_sigChalQ _) fun _ _ =>
            ddhSign_pure _ 0,
            fun _ hp => by
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
              rcases hp with ⟨_, _, _, _, _, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
              exact ⟨rfl, rfl⟩⟩
  · refine ddhSign_liftAuthSimStep1Key ?_
    dsimp only [fgAuthStep]
    split
    · exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    · rcases st.sim.base.principals.find? _ with _ | ⟨_, _⟩
      · exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
      · exact ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun ⟨_, _⟩ _ =>
          ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
          ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩

private def a1g_isAuthSessQ {S : Setup} :
    AuthQuery S → Bool | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => true | _ => false
private def a1g_isAuthRoQ {S : Setup} : AuthQuery S → Bool | .roQuery _ => true | _ => false
private def a1g_isAuthRootQ {S : Setup} : AuthQuery S → Bool | .roRootQuery _ _ => true | _ => false

private theorem ddhSign_fgAuth1KeyStepHalt_ro (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (secrets : Bytes) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V (.roQuery secrets) st) a1g_isDdhSign
      (4 * a1g_sDone st.sim) ∧
    ∀ p ∈ support
    (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V (.roQuery secrets) st),
    a1g_RoStepPost st.sim p.2.sim := by
  unfold fgAuth1KeyStepHalt
  split
  exacts [ddhSign_step_pure _ _ ⟨Nat.le_succ _, rfl, rfl⟩,
    ddhSign_liftAuthSimStep1Key (ddhGdh_fgRoQueryAuthGdh maxLen secrets st.sim)]

private theorem ddhSign_fgAuth1KeyStepHalt_root (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (rk dh : Bytes) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V
      (.roRootQuery rk dh) st) a1g_isDdhSign (a1g_rtSDone st.sim) ∧
    ∀ p ∈ support
    (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V (.roRootQuery rk dh) st),
    a1g_RoRootStepPost st.sim p.2.sim := by
  unfold fgAuth1KeyStepHalt
  split
  exacts [ddhSign_step_pure _ _ ⟨Nat.le_succ _, rfl, rfl⟩,
    ddhSign_liftAuthSimStep1Key (ddhGdh_fgRoRootQueryAuthGdh maxLen rk dh st.sim)]

private theorem ddhSign_fgAuth1KeyStepHalt_sess (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S) (hS : a1g_isAuthSessQ gq = true) (st : FgAuth1KeySimState S) :
    IsQueryBoundP (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V gq st) a1g_isDdhSign (4 *
      (a1g_rDone st.sim + a1g_sDone st.sim) + (a1g_rtRDone st.sim + a1g_rtSDone st.sim)) ∧
    ∀ p ∈ support
    (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V gq st), a1g_SessStepPost st.sim p.2.sim := by
  unfold fgAuth1KeyStepHalt
  split
  · exact ddhSign_step_pure _ _ (a1g_sessStepPost_refl st.sim)
  · cases gq with
    | sendOPK u i bundle m0 m1 =>
      refine ddhSign_liftAuthSimStep1Key ?_
      dsimp only [fgAuthStep]
      split
      exacts [ddhGdh_step_pure _ _ _ (a1g_sessStepPost_refl st.sim),
        ddhGdh_fgRunSendAuthGdh useDh1 targetIdx S maxLen U (.sendOPK u i) u bundle m0 m1 st.sim]
    | sendNoOPK u i bundle m0 m1 =>
      refine ddhSign_liftAuthSimStep1Key ?_
      dsimp only [fgAuthStep]
      split
      exacts [ddhGdh_step_pure _ _ _ (a1g_sessStepPost_refl st.sim),
        ddhGdh_fgRunSendAuthGdh useDh1 targetIdx S maxLen U (.sendNoOPK u i) u bundle m0 m1 st.sim]
    | recvOPK k j o msg =>
        exact ddhSign_liftAuthSimStep1Key (ddhGdh_fgRunRecvOPKAuthGdh S maxLen k j o msg _ st.sim rfl rfl)
    | recvNoOPK k j l msg =>
        exact ddhSign_liftAuthSimStep1Key (ddhGdh_fgRunRecvNoOPKAuthGdh S maxLen k j l msg _ st.sim rfl rfl)
    | _ => cases hS

private theorem ddhSign_fgAuth1KeyStepHalt_other (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (gq : AuthQuery S)
    (hRo : a1g_isAuthRoQ gq = false) (hRt : a1g_isAuthRootQ gq = false) (hS : a1g_isAuthSessQ gq =
      false) (st : FgAuth1KeySimState S) :
    IsQueryBoundP
    (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V gq st) a1g_isDdhSign 0 ∧ ∀ p ∈ support
    (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V gq st), a1g_FgEqPost st.sim p.2.sim := by
  unfold fgAuth1KeyStepHalt
  split
  · exact ddhSign_step_pure _ 0 ⟨rfl, rfl⟩
  · cases gq with
    | initPrin u => exact ddhSign_fgAuthInitPrin1KeyGdh useDh1 targetIdx U u st
    | genSPK u j =>
        exact ddhSign_fgAuthGenSPK1KeyGdh useDh1 targetIdx useDh1 targetIdx targetSpkIdx S maxLen U V u j st
    | corruptIK _ =>
      refine ddhSign_liftAuthSimStep1Key ?_
      dsimp only [fgAuthStep]
      rcases st.sim.base.principals.find? _ with _ | ⟨_, _⟩ <;> exact ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩
    | genOPK _ _ _ =>
      refine ddhSign_liftAuthSimStep1Key ?_
      dsimp only [fgAuthStep]
      split
      exacts [ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩,
        ddhGdh_step_bind0 (ddhGdh_unif _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
        ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩]
    | revealDhSecrets => exact ddhSign_liftAuthSimStep1Key (ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩)
    | registerKey _ =>
      refine ddhSign_liftAuthSimStep1Key ?_
      dsimp only [fgAuthStep]
      split
      exacts [ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩,
        ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_step_bind0 (ddhGdh_primQ _) fun _ _ =>
        ddhGdh_step_pure _ _ _ ⟨rfl, rfl⟩]
    | roQuery _ => cases hRo
    | roRootQuery _ _ => cases hRt
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => cases hS

private def a1g_onAuthGame {S : Setup} (pred : AuthQuery S → Bool) :
    (unifSpec + authSpec S).Domain → Prop | .inl _ => False | .inr q => pred q = true
private instance {S : Setup} (pred : AuthQuery S → Bool) :
    DecidablePred (a1g_onAuthGame pred)
  | .inl _ => isFalse False.elim
  | .inr q => inferInstanceAs (Decidable (pred q = true))

private theorem ddhSign_runWithGdhSignStep_phi (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) {α : Type} (mx : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rR rtRR sR : ℕ) (st : FgAuth1KeySimState S), mx.IsQueryBoundP (a1g_onAuthGame a1g_isAuthRoQ) rR →
      mx.IsQueryBoundP (a1g_onAuthGame a1g_isAuthRootQ) rtRR → mx.IsQueryBoundP (a1g_onAuthGame a1g_isAuthSessQ) sR →
      IsQueryBoundP
    (runWithGdhSignStep (fgAuth1KeyStepHalt useDh1 targetIdx targetSpkIdx S maxLen U V) mx st) a1g_isDdhSign
    (a1g_authPhi st.sim rR rtRR sR) := by
  induction mx using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _
    rw [runWithGdhSignStep_pure]
    exact ddhSign_pure _ _
  | query_bind q k ih =>
    intro rR rtRR sR st hRo hRt hS
    rw [isQueryBoundP_query_bind_iff] at hRo hRt hS
    cases q with
    | inl _ =>
      rw [runWithGdhSignStep_query_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun hc => by cases hc), fun u => ih u rR rtRR sR st (by simpa [a1g_onAuthGame] using hRo.2 u) (by
        simpa [a1g_onAuthGame] using hRt.2 u) (by simpa [a1g_onAuthGame] using hS.2 u)⟩
    | inr gq =>
      rw [runWithGdhSignStep_query_inr]
      cases gq with
      | roQuery secrets =>
        have hPos : 0 < rR := hRo.1.resolve_left (by simp [a1g_onAuthGame, a1g_isAuthRoQ])
        obtain ⟨r', rfl⟩ : ∃ r', rR = r' + 1 := ⟨rR - 1, by omega⟩
        have hs := ddhSign_fgAuth1KeyStepHalt_ro useDh1 targetIdx targetSpkIdx S maxLen U V secrets st
        refine (isQueryBoundP_bind (n := 4 *
          a1g_sDone st.sim) (m := a1g_phiMain (a1g_rDone st.sim + 1) (a1g_sDone st.sim) r' sR +
          a1g_phiRoot (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rtRR sR) hs.1 fun p hp => ?_).mono ?_
        · obtain ⟨hrL, hsE, hrtE⟩ := hs.2 p hp
          refine (ih p.1 r' rtRR sR p.2 (by simpa [a1g_onAuthGame, a1g_isAuthRoQ] using hRo.2 p.1) (by
            simpa [a1g_onAuthGame, a1g_isAuthRootQ] using hRt.2 p.1) (by
              simpa [a1g_onAuthGame, a1g_isAuthSessQ] using hS.2 p.1)).mono ?_
          unfold a1g_authPhi a1g_rtRDone a1g_rtSDone a1g_phiMain
          rw [hsE, hrtE]
          have := Nat.mul_le_mul_right sR (Nat.mul_le_mul_left 4 hrL)
          omega
        · unfold a1g_authPhi
          have := a1g_phiMain_ro (a1g_rDone st.sim) (a1g_sDone st.sim) r' sR (a1g_rDone st.sim + 1) le_rfl
          omega
      | roRootQuery rk dh =>
        have hPos : 0 < rtRR := hRt.1.resolve_left (by simp [a1g_onAuthGame, a1g_isAuthRootQ])
        obtain ⟨rt', rfl⟩ : ∃ rt', rtRR = rt' + 1 := ⟨rtRR - 1, by omega⟩
        have hs := ddhSign_fgAuth1KeyStepHalt_root useDh1 targetIdx targetSpkIdx S maxLen U V rk dh st
        refine (isQueryBoundP_bind (n := a1g_rtSDone st.sim)
          (m := a1g_phiMain (a1g_rDone st.sim) (a1g_sDone st.sim) rR sR +
          a1g_phiRoot (a1g_rtRDone st.sim + 1) (a1g_rtSDone st.sim) rt' sR) hs.1 fun p hp => ?_).mono ?_
        · obtain ⟨hrtL, hrtSE, hfgE⟩ := hs.2 p hp
          refine (ih p.1 rR rt' sR p.2 (by simpa [a1g_onAuthGame, a1g_isAuthRoQ] using hRo.2 p.1) (by
            simpa [a1g_onAuthGame, a1g_isAuthRootQ] using hRt.2 p.1) (by
              simpa [a1g_onAuthGame, a1g_isAuthSessQ] using hS.2 p.1)).mono ?_
          unfold a1g_authPhi a1g_rDone a1g_sDone a1g_phiRoot
          rw [hrtSE, hfgE]
          have := Nat.mul_le_mul_right sR hrtL
          omega
        · unfold a1g_authPhi
          have := a1g_phiRoot_ro (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rt' sR (a1g_rtRDone st.sim + 1) le_rfl
          omega
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        have hPos : 0 < sR := hS.1.resolve_left (by simp [a1g_onAuthGame, a1g_isAuthSessQ])
        obtain ⟨s', rfl⟩ : ∃ s', sR = s' + 1 := ⟨sR - 1, by omega⟩
        refine (isQueryBoundP_bind (n := 4 * (a1g_rDone st.sim + a1g_sDone st.sim) +
          (a1g_rtRDone st.sim + a1g_rtSDone st.sim))
          (m := a1g_authPhi st.sim rR rtRR (s' + 1) -
            (4 * (a1g_rDone st.sim + a1g_sDone st.sim) + (a1g_rtRDone st.sim + a1g_rtSDone st.sim)))
          (ddhSign_fgAuth1KeyStepHalt_sess useDh1 targetIdx targetSpkIdx S maxLen U V _ rfl st).1 fun p hp =>
            ?_).mono ?_
        · have hPost := (ddhSign_fgAuth1KeyStepHalt_sess useDh1 targetIdx targetSpkIdx S maxLen U V _ rfl st).2 p hp
          have h1 := a1g_phiMain_sess (a1g_rDone st.sim) (a1g_sDone st.sim) rR s' (a1g_rDone p.2.sim)
            (a1g_sDone p.2.sim) hPost.1
          have h2 := a1g_phiRoot_sess (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rtRR s' (a1g_rtRDone p.2.sim)
            (a1g_rtSDone p.2.sim) hPost.2
          exact (ih p.1 rR rtRR s' p.2 (by simpa [a1g_onAuthGame, a1g_isAuthRoQ] using hRo.2 p.1) (by
            simpa [a1g_onAuthGame, a1g_isAuthRootQ] using hRt.2 p.1) (by
              simpa [a1g_onAuthGame, a1g_isAuthSessQ] using hS.2 p.1)).mono (by unfold a1g_authPhi at *; omega)
        · have h1 := a1g_phiMain_sess (a1g_rDone st.sim) (a1g_sDone st.sim) rR s' (a1g_rDone st.sim)
            (a1g_sDone st.sim) (Or.inl ⟨rfl, rfl⟩)
          have h2 := a1g_phiRoot_sess (a1g_rtRDone st.sim) (a1g_rtSDone st.sim) rtRR s' (a1g_rtRDone st.sim)
            (a1g_rtSDone st.sim) (Or.inl ⟨rfl, rfl⟩)
          unfold a1g_authPhi
          omega
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | registerKey _ =>
        refine ddhSign_bind0
          (ddhSign_fgAuth1KeyStepHalt_other useDh1 targetIdx targetSpkIdx S maxLen U V _ rfl rfl rfl st).1
          fun p hp => ?_
        obtain ⟨hfg, hrt⟩ :=
          (ddhSign_fgAuth1KeyStepHalt_other useDh1 targetIdx targetSpkIdx S maxLen U V _ rfl rfl rfl st).2 p hp
        simpa [a1g_authPhi, a1g_rDone, a1g_sDone, a1g_rtRDone, a1g_rtSDone, hfg, hrt] using ih p.1 rR rtRR sR p.2 (by
          simpa [a1g_onAuthGame, a1g_isAuthRoQ] using hRo.2 p.1) (by
            simpa [a1g_onAuthGame, a1g_isAuthRootQ] using hRt.2 p.1) (by
              simpa [a1g_onAuthGame, a1g_isAuthSessQ] using hS.2 p.1)

private theorem ddhGdh_extractCdhFromAuthSimState (S : Setup) (useDh1 : Bool) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthSimState S) :
    IsQueryBoundP (extractCdhFromAuthSimState S useDh1 maxLen U V st) a1g_isDdhGdh
    (maxLen + S.N_dh + S.N_sess_tot) := by
  unfold extractCdhFromAuthSimState
  have hLog : ∀ f : Bytes →
    Bytes, IsQueryBoundP
    (FgGapDh.findMGdh (fun z => FgGapDh.ddhGdhQ U V z) ((st.advRoLog.take maxLen).map f)) a1g_isDdhGdh maxLen :=
    fun f =>
    (ddhGdh_findM_weight _ (fun _ => 1) (fun z => ddhGdh_ddhQ U V z) _).mono (by
      rw [a1g_sum_map_const_eq, Nat.one_mul, List.length_map]
      exact List.length_take_le maxLen st.advRoLog)
  have hResp : ∀ cand : AuthRespRecord → OracleComp FgGapDh.GdhSimSpec Bytes, (∀ r,
    IsQueryBoundP (cand r) a1g_isDdhGdh 0) →
      IsQueryBoundP (FgGapDh.findMapMGdh cand U V (st.respRecs.take S.N_sess_tot)) a1g_isDdhGdh S.N_sess_tot :=
        fun cand hc =>
    (ddhGdh_findMapM_len cand hc U V _).mono (List.length_take_le S.N_sess_tot st.respRecs)
  split_ifs
  · refine (isQueryBoundP_bind (n := maxLen) (m := S.N_dh + S.N_sess_tot) (hLog _) fun m1 _ => ?_).mono (by omega)
    rcases m1 with _ | _
    · refine ddhGdh_bind0 (ddhGdh_spkPows _) fun spkPows _ => ?_
      have hInit := (ddhGdh_findMapM_len (initAuthDh1CandWithPowsGdh st.base.principals spkPows st.advKeyPows)
        (fun _ => by
          unfold initAuthDh1CandWithPowsGdh
          exact ddhGdh_bind0 (ddhGdh_primQ _) fun _ _ => ddhGdh_primQ _)
        U V (st.base.sessions.take S.N_dh)).mono (List.length_take_le S.N_dh st.base.sessions)
      refine (isQueryBoundP_bind (n := S.N_dh) (m := S.N_sess_tot) hInit fun m2 _ => ?_).mono (by omega)
      rcases m2 with _ | _
      · exact (isQueryBoundP_bind (n := S.N_sess_tot) (m := 0) (hResp _ fun _ => ddhGdh_primQ _) fun m3 _ => by
          cases m3 <;> exact ddhGdh_pure _ 0).mono (by omega)
      · exact ddhGdh_pure _ _
    · exact ddhGdh_pure _ _
  · refine (isQueryBoundP_bind (n := maxLen) (m := S.N_dh + S.N_sess_tot) (hLog _) fun m1 _ => ?_).mono (by omega)
    rcases m1 with _ | _
    · have hInit := (ddhGdh_findMapM_len initAuthDh3CandGdh
        (fun _ => by
          unfold initAuthDh3CandGdh
          split_ifs
          · exact ddhGdh_pure _ 0
          · exact ddhGdh_primQ _)
        U V (st.base.sessions.take S.N_dh)).mono
          (List.length_take_le S.N_dh st.base.sessions)
      refine (isQueryBoundP_bind (n := S.N_dh) (m := S.N_sess_tot) hInit fun m2 _ => ?_).mono (by omega)
      rcases m2 with _ | _
      · exact (isQueryBoundP_bind (n := S.N_sess_tot) (m := 0) (hResp _ fun _ => ddhGdh_primQ _) fun m3 _ => by
          cases m3 <;> exact ddhGdh_pure _ 0).mono (by omega)
      · exact ddhGdh_pure _ _
    · exact ddhGdh_pure _ _

private theorem isQueryBoundP_fgAuth1KeyGapDhRunAt_ddh_bilinear (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    let M_ro := min b.q_ro b.q_total
    let M_root := min b.q_roRoot b.q_total
    let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
    IsQueryBoundP (fgAuth1KeyGapDhRunAt useDh1 targetIdx targetSpkIdx S b A U V) (fun q => isDdhChalQuery q = true)
      ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) + b.q_total + S.N_dh + S.N_sess_tot) := by
  intro M_ro M_root M_sess; obtain ⟨hRoRaw, hSend, hRecv, hRootRaw, hTotRaw, hOnRaw⟩ := A.2
  have hAnyTot : ∀ pred : AuthQuery S → Bool, A.1.run.IsQueryBoundP (a1g_onAuthGame pred) b.q_total :=
    fun pred => isQueryBoundP_of_imp (fun t ht => by rcases t with _ | _ <;> [exact ht.elim; rfl]) hTotRaw
  have hMin : ∀ {p : (unifSpec + authSpec S).Domain → Prop} [DecidablePred p] {x y : ℕ}, A.1.run.IsQueryBoundP p x →
    A.1.run.IsQueryBoundP p y → A.1.run.IsQueryBoundP p (min x y) :=
    fun {_} _ {x y} hx hy => by
      by_cases h : x ≤ y
      · simpa [Nat.min_eq_left h] using hx
      · simpa [Nat.min_eq_right (Nat.le_of_not_le h)] using hy
  have hRoM := hMin (isQueryBoundP_of_imp (fun t ht => by
    rcases t with _ | gq <;> [exact ht.elim; (cases gq <;> simp_all [a1g_onAuthGame, a1g_isAuthRoQ,
      isAuthRoQuery])]) hRoRaw) (hAnyTot a1g_isAuthRoQ)
  have hRootM := hMin (isQueryBoundP_of_imp (fun t ht => by
    rcases t with _ | gq <;> [exact ht.elim; (cases gq <;> simp_all [a1g_onAuthGame, a1g_isAuthRootQ,
      isAuthRoRootQuery])]) hRootRaw) (hAnyTot a1g_isAuthRootQ)
  have hSessM := hMin (hMin (isQueryBoundP_of_imp (fun t ht => by
    rcases t with _ | gq <;> [exact ht.elim; (cases gq <;> simp_all [a1g_onAuthGame, a1g_isAuthSessQ,
      isAuthOnlineQuery])]) hOnRaw) (hAnyTot a1g_isAuthSessQ))
    (isQueryBoundP_or_add (p₁ := isAuthSendQuery) (p₂ := isAuthRecvQuery) (fun t ht => by
      rcases t with _ | gq <;> [exact ht.elim; (cases gq <;> simp_all [a1g_onAuthGame, a1g_isAuthSessQ,
        isAuthSendQuery, isAuthRecvQuery])]) hSend hRecv)
  unfold fgAuth1KeyGapDhRunAt; refine ddhSign_bind0 (ddhSign_unif _) fun secb _ => ?_
  have hPhi := ddhSign_runWithGdhSignStep_phi useDh1 targetIdx targetSpkIdx S b.q_total U V A.1.run M_ro M_root M_sess
    (FgAuth1KeySimState.empty S secb) hRoM hRootM hSessM
  have hPhiEmpty : a1g_authPhi (FgAuth1KeySimState.empty S secb).sim M_ro M_root M_sess =
    (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) := by
      change a1g_phiMain 0 0 M_ro M_sess + a1g_phiRoot 0 0 M_root M_sess = _
      unfold a1g_phiMain a1g_phiRoot
      ring
  rw [hPhiEmpty] at hPhi
  exact (isQueryBoundP_bind (n := (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) (m := b.q_total + S.N_dh +
    S.N_sess_tot) hPhi fun p _ =>
    ddhSign_lift (ddhGdh_extractCdhFromAuthSimState S useDh1 b.q_total U V p.2.sim)).mono (by omega)

end BilinearSignHelpers

private theorem isQueryBoundP_fgAuth1KeyGapDhRunAt_ddh (useDh1 : Bool) (t sIdx : ℕ) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP (fgAuth1KeyGapDhRunAt useDh1 t sIdx S b A U V) (fun q => isDdhChalQuery q = true)
    (authGdhQueryBudget S b) := by
  let M_ro := min b.q_ro b.q_total
  let M_root := min b.q_roRoot b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  by_cases hLe : 5 * b.q_total ^ 2 ≤ (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)
  · have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
      convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
      funext q
      cases q <;> rfl
    have hEvalEq : (a1g2AtProg S b.q_total).eval (fun _ =>
      A.1.run) (pa2Val S U V useDh1 t sIdx) = fgAuth1KeyGapDhRunAt useDh1 t sIdx S b A U V := by
      unfold CostedReduction.eval CostedReduction.impl fgAuth1KeyGapDhRunAt
      dsimp only [a1g2AtProg]
      rw [a1g2AtInitDsl_eval]
      simp only [bind_assoc, pure_bind]
      exact congrArg (unifGdhSign ($ᵗ Bool) >>= ·) (funext fun secb =>
        a1g2Run_eq S b.q_total U V useDh1 t sIdx A.1.run hA secb)
    rw [← hEvalEq]
    refine (CostedReduction.queryBound_eval (a1g2AtProg S b.q_total) (fun q => isDdhChalQuery q =
      true) SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
      (fun g _ hx => by
        rcases g with t | m | ⟨⟩ <;> simp [pqSigAndDdhIface, pqChalIface, sigAndDdhOracle, isDdhChalQuery,
          SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight] at hx ⊢)
      (fun n => by
        change IsQueryBoundP
          (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl n)))) _ 0
        rw [isQueryBoundP_query_iff]
        simp [isDdhChalQuery])
      (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) (pa2Val S U V useDh1 t sIdx)).mono ?_
    dsimp only [CostedReduction.totalQueries, a1g2AtProg]
    have hH := a1g_handle_ddh_le S b.q_total
    have hF := a1g_finish_ddh_le S b.q_total
    change 0 + b.q_total *
      (fgAuth1KeyGapDhProg S b.q_total).handle.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key +
      (fgAuth1KeyGapDhProg S b.q_total).finish.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key ≤
      min (5 * b.q_total ^ 2) ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) + b.q_total + S.N_dh +
        S.N_sess_tot
    rw [Nat.min_eq_left hLe]
    have : b.q_total *
      (fgAuth1KeyGapDhProg S b.q_total).handle.queries KeyInd1KeyGapDh.wDdh1Key KeyInd1KeyGapDh.wsZero1Key ≤
      5 * b.q_total ^ 2 := by
      have := Nat.mul_le_mul_left b.q_total hH
      rw [pow_two]
      linarith
    omega
  · refine (isQueryBoundP_fgAuth1KeyGapDhRunAt_ddh_bilinear useDh1 t sIdx S b A U V).mono ?_
    unfold authGdhQueryBudget
    dsimp only
    change _ ≤ min (5 * b.q_total ^ 2) ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) + b.q_total +
      S.N_dh + S.N_sess_tot
    rw [Nat.min_eq_right (Nat.le_of_not_le hLe)]

set_option linter.style.haveILetI false in
private theorem a1g_gapDhWithSignExp_eq_of_eval_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes) (A₁ A₂ : GapDhWithSignAdv)
    (h : ∀ U V (chalImpl : QueryImpl sigAndDdhSpec ProbComp),
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl P) + chalImpl) (A₁.run U V)] =
      𝒟[simulateQ ((QueryImpl.ofLift unifSpec ProbComp + primImpl P) + chalImpl) (A₂.run U V)]) :
    𝒟[gapDhWithSignExp P isValidDhTriple pow8 A₁] = 𝒟[gapDhWithSignExp P isValidDhTriple pow8 A₂] := by
  letI : DiscreteMeasurableSpace (List UInt8) := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace (B 32).denote := ⟨fun _ => trivial⟩
  unfold gapDhWithSignExp
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun u => ?_)
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  refine congrArg (𝒟[sampleScalar32].bind ·) (funext fun v => ?_)
  dsimp only
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, primBaseImpl_eq]
  exact congrArg (fun μ : MeasureTheory.Measure Bytes => μ.bind _) (h (P.x25519Base u) (P.x25519Base v) _)

end Helpers

/-- `fgAuth1KeyGapDhDslAdv` and `fgAuth1KeyGapDhAdv4` induce the same `gapDhWithSignExp`
    distribution. -/
theorem fgAuth1KeyGapDhDslAdv_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[gapDhWithSignExp P isValidDhTriple pow8 (fgAuth1KeyGapDhDslAdv S b A)] =
      𝒟[gapDhWithSignExp P isValidDhTriple pow8 (fgAuth1KeyGapDhAdv4 S b A)] :=
  a1g_gapDhWithSignExp_eq_of_eval_eq P isValidDhTriple pow8 _ _ fun U V chalImpl =>
    fgAuth1KeyGapDhProg_eval_eq S b A U V (primImpl P) chalImpl

/-- `fgAuth1KeyGapDhDslAdv` satisfies `GapDhWithSignAdv.Bounded`. -/
theorem fgAuth1KeyGapDhDslAdv_bounded (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (fgAuth1KeyGapDhDslAdv S b A).Bounded :=
  ⟨fun U V => isQueryBoundP_fgAuth1KeyGapDhProg_of_runAt S b A U V (fun q => isDdhChalQuery q =
    true) (authGdhQueryBudget S b) (fun _ => by simp [isDdhChalQuery]) (fun u t s =>
    isQueryBoundP_fgAuth1KeyGapDhRunAt_ddh u t s S b A U V),
   fun U V => isQueryBoundP_fgAuth1KeyGapDhProg_of_runAt S b A U V (fun q =>
     isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) (fun _ => by simp [isSigChalQuery]) (fun u t s =>
     isQueryBoundP_fgAuth1KeyGapDhRunAt_sig u t s S b A U V),
   fun U V => fgAuth1KeyGapDhProg_primBounded_gdhPrimQueryBudget S b.q_total b A U V⟩

/-- `fgAuth1KeyGapDhDslAdv` and `fgAuth1KeyGapDhAdv4` have equal `GapDhWithSign` advantage. -/
theorem fgAuth1KeyGapDhProg_gapDhWithSign_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign P isValidDhTriple pow8 (fgAuth1KeyGapDhDslAdv S b A) = GapDhWithSign P isValidDhTriple pow8
    (fgAuth1KeyGapDhAdv4 S b A) := by
  simp only [GapDhWithSign, fgAuth1KeyGapDhDslAdv_eq]

/-! ## Case-C (`DH3`-only) send-mixture adversary `fgAuth1KeyGapDhSendDslAdv` -/

/-- Case-C (`DH3`-only) one-key `Auth` `GapDhWithSign` reduction `fgAuth1KeyGapDhSendProg S b.q_total`
    packaged as a `GapDhWithSignAdv`. -/
@[expose] def fgAuth1KeyGapDhSendDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := (fgAuth1KeyGapDhSendProg S b.q_total).eval (fun _ => A.1.run) (U, V)
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

section SendHelpers
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle

private theorem isQueryBoundP_fgAuth1KeyGapDhSendProg_of_runAt (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes)
    (P : (PrimBaseSpec + sigAndDdhOracle.spec).Domain → Prop) [DecidablePred P] (N : ℕ) (hUnif : ∀ n : ℕ,
      ¬ P (Sum.inl (Sum.inl n)))
    (hAt : ∀ t sIdx, IsQueryBoundP (fgAuth1KeyGapDhRunAt false t sIdx S b A U V) P N) :
    IsQueryBoundP ((fgAuth1KeyGapDhSendProg S b.q_total).eval (fun _ => A.1.run) (U, V)) P N := by
  have hA : IsQueryBoundP A.1.run (fun q : ℕ ⊕ AuthQuery S => q.isRight = true) b.q_total := by
    convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
    funext q
    cases q <;> rfl
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [fgAuth1KeyGapDhSendProg]
  rw [a1g2SendInitDsl_eval]
  simp only [bind_assoc, pure_bind]
  refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ P hUnif) fun role hRole => ?_).mono (Nat.zero_add N).le
  by_cases hSend0 : S.N_send_tot = 0
  · have hO : S.N_send_opk_tot = 0 := by
      unfold Setup.N_send_tot at hSend0
      omega
    have hN : S.N_send_no_opk_tot = 0 := by
      unfold Setup.N_send_tot at hSend0
      omega
    have hRole0 : sampleRoleSend2Prob S = pure (.inr (.inl (0, 0))) := by
      unfold sampleRoleSend2Prob
      by_cases hId : S.N_id = 0 <;> simp [hId, hO, hN]
    have hMem := mem_support_unifGdhSign hRole
    rw [hRole0, support_pure, Set.mem_singleton_iff] at hMem
    subst hMem
    refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ P hUnif) fun spk hSpk => ?_).mono (Nat.zero_add N).le
    obtain ⟨sIdx, rfl⟩ := sampleSpkPair2Prob_mem_support S (mem_support_unifGdhSign hSpk)
    convert hAt 0 sIdx using 1
    exact congrArg (unifGdhSign ($ᵗ Bool) >>= ·) (funext fun secb =>
      a1g2Run_eq_sendZero S b.q_total hSend0 U V sIdx A.1.run hA secb)
  · obtain ⟨t, rfl⟩ := sampleRoleSend2Prob_mem_support S (Nat.pos_of_ne_zero hSend0) (mem_support_unifGdhSign hRole)
    refine (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_zero _ P hUnif) fun spk hSpk => ?_).mono (Nat.zero_add N).le
    obtain ⟨sIdx, rfl⟩ := sampleSpkPair2Prob_mem_support S (mem_support_unifGdhSign hSpk)
    convert hAt t sIdx using 1
    exact congrArg (unifGdhSign ($ᵗ Bool) >>= ·) (funext fun secb =>
      a1g2Run_eq S b.q_total U V false t sIdx A.1.run hA secb)

private theorem fgAuth1KeyGapDhSendProg_primBounded_gdhPrimQueryBudget (S : Setup) (K : Nat) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    ((fgAuth1KeyGapDhSendProg S K).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP (fun q => isPrimQuery q = true)
    (gdhPrimQueryBudget S b) := by
  refine (CostedReduction.queryBound_eval₂ (fgAuth1KeyGapDhSendProg S K) (fun q => isPrimQuery q =
    true) SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
    (fun g _ hx => by
      rcases g with t | t <;> simp [pqSigAndDdhIface, pqChalIface, isPrimQuery,
        SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight] at hx ⊢)
    (fun k => by
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl k)))) _ 0
      rw [isQueryBoundP_query_iff]
      simp [isPrimQuery])
    (fun t => isAuthSessionQ t = true) (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12)) (by omega)
    (fun t s _ => a1gHandle_primBound_heavy S K s t) (fun t s ht => a1gHandle_primBound_light S K s t (by
      simpa using ht))
    (fun _ => A.1.run) b.q_total (min b.q_on S.N_sess_tot) (authAdv_gameBound S b A) (fun _ =>
      authAdv_sessionBound_on S b A) (U, V)).mono ?_
  have h0 : (fgAuth1KeyGapDhSendProg S K).init.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := by
    dsimp only [fgAuth1KeyGapDhSendProg]
    unfold a1g2SendInitDsl fgInitSend2Dsl sampleRoleSend2C sampleSpkPair2C bernoulliRatioC
    by_cases h0 : S.N_id = 0 <;> split_ifs <;> simp [liftGdhComp, bindV, Comp.iteC, Comp.sampleIndexC,
      Comp.sampleBoolC, SignalPqxdh.LegacyCosted.samplerZeroQueryWeight, Comp.queries]
  have hF : (fgAuth1KeyGapDhSendProg S K).finish.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ S.N_dh * 4 + S.N_sess_tot * 2 := a1g_finish_prim_le S K
  rw [h0, ← a1g_split_prim_eq_gdhPrimQueryBudget S b]
  set q := b.q_total
  set k := min q (min b.q_on S.N_sess_tot)
  set X := 5 * S.N_dh + S.N_sess_tot + 12
  have hk : k ≤ q := min_le_left _ _
  have hF' : (fgAuth1KeyGapDhSendProg S K).finish.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 16 * X := by omega
  have hEq : q - k + k = q := Nat.sub_add_cancel hk
  have : 16 * (k + 1) * X = (k + 1) * (32 + (16 * X - 32)) := by
    have : 32 + (16 * X - 32) = 16 * X := by omega
    rw [this]
    ring
  nlinarith

end SendHelpers

/-- `fgAuth1KeyGapDhSendDslAdv` and `fgAuth1KeyGapDhSendAdv` induce the same `gapDhWithSignExp`
    distribution. -/
theorem fgAuth1KeyGapDhSendDslAdv_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[gapDhWithSignExp P isValidDhTriple pow8 (fgAuth1KeyGapDhSendDslAdv S b A)] =
      𝒟[gapDhWithSignExp P isValidDhTriple pow8 (fgAuth1KeyGapDhSendAdv S b A)] :=
  a1g_gapDhWithSignExp_eq_of_eval_eq P isValidDhTriple pow8 _ _ fun U V chalImpl =>
    fgAuth1KeyGapDhSendProg_eval_eq S b A U V (primImpl P) chalImpl

/-- `fgAuth1KeyGapDhSendDslAdv` satisfies `GapDhWithSignAdv.Bounded`. -/
theorem fgAuth1KeyGapDhSendDslAdv_bounded (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (fgAuth1KeyGapDhSendDslAdv S b A).Bounded :=
  ⟨fun U V => isQueryBoundP_fgAuth1KeyGapDhSendProg_of_runAt S b A U V (fun q => isDdhChalQuery q =
    true) (authGdhQueryBudget S b) (fun _ => by simp [isDdhChalQuery]) (fun t s =>
    isQueryBoundP_fgAuth1KeyGapDhRunAt_ddh false t s S b A U V),
   fun U V => isQueryBoundP_fgAuth1KeyGapDhSendProg_of_runAt S b A U V (fun q =>
     isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) (fun _ => by simp [isSigChalQuery]) (fun t s =>
     isQueryBoundP_fgAuth1KeyGapDhRunAt_sig false t s S b A U V),
   fun U V => fgAuth1KeyGapDhSendProg_primBounded_gdhPrimQueryBudget S b.q_total b A U V⟩

/-- `fgAuth1KeyGapDhSendDslAdv` and `fgAuth1KeyGapDhSendAdv` have equal `GapDhWithSign`
    advantage. -/
theorem fgAuth1KeyGapDhSendProg_gapDhWithSign_eq (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapDhWithSign P isValidDhTriple pow8 (fgAuth1KeyGapDhSendDslAdv S b A) = GapDhWithSign P isValidDhTriple pow8
    (fgAuth1KeyGapDhSendAdv S b A) := by
  simp only [GapDhWithSign, fgAuth1KeyGapDhSendDslAdv_eq]

end SignalPqxdh.Security.ReductionDsl.AuthHs
