/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds
import Computational.Proofs.SignalPqxdh.Security.Auth1KeySigSigBound
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhSessionSplit
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemProofs
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop

/-!
# Session-Split Primitive and Bilinear DDH Query Bounds for `sigAuth1KeyProg`
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

section Branches
variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

/-- `a1sPreC` with the two `send*` forgery-check arms replaced by `.inr ()` (delegate). -/
@[expose] def a1sPreNSC (_s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CS Δ (.sum a1sRS .unit) :=
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun q =>
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun q =>
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun q =>
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun q =>
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun q =>
  caseSumV (v q) (fun _ => .ret (.inr .litUnit)) fun _ =>
  .ret (.inr .litUnit)

@[expose] def a1sDelegateNSC (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CS Δ a1sRS :=
  letV (a1sG (v s)) fun g =>
  bindV (a1gStepNSC S K g q) fun r =>
  .ret (.pair (.fst (v r)) (a1sMk (.snd (v r)) (a1sTp (v s)) (a1sTpk (v s)) (a1sFg (v s))))

@[expose] def a1sStepNSC (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CS Δ a1sRS :=
  .iteC (isSomeE (a1sFg (v s))) (.ret (.pair aNone (v s))) <|
  bindV (a1sPreNSC s q) fun pre =>
  caseSumV (v pre) (fun r => .ret (v r)) fun _ =>
  a1sDelegateNSC S K s q

end Branches

/-- `a1sHandleDsl` with the session arms replaced by no-ops. -/
@[expose] def a1sHandleNS (S : Setup) (K : Nat) : CS [a1sStTy, authQueryTy] a1sRS :=
  a1sStepNSC S K (.vz : Var [a1sStTy, authQueryTy] a1sStTy)
    (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)

private def a1sDelegate2NSC (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CS Δ a1sRS :=
  letV (.pair (.pair (a1sCaseAPa2 (a1sTpk (v s)) (a1sTp (v s))) (.snd (.fst (a1sG (v s))))) (.snd (a1sG (v s))))
    fun g2 =>
  bindV (a1gStep2NSC K g2 q) fun r =>
  .ret (.pair (.fst (v r))
    (a1sMk (.pair (.pair (.fst (.fst (a1sG (v s)))) (.snd (.fst (.snd (v r))))) (.snd (.snd (v r)))) (a1sTp (v s))
    (a1sTpk (v s)) (a1sFg (v s))))

private def a1sStep2NSC (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    CS Δ a1sRS :=
  .iteC (isSomeE (a1sFg (v s))) (.ret (.pair aNone (v s))) <| bindV (a1sPreNSC s q) fun pre =>
    caseSumV (v pre) (fun r => .ret (v r)) fun _ => a1sDelegate2NSC K s q

private def a1sHandle2NS (K : Nat) : CS [a1sStTy, authQueryTy] a1sRS :=
  a1sStep2NSC K (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)

local macro "a1g_nsc_prim" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$xs,*, Comp.letC, a1g_liftGdhComp_queries_prim, KeyInd1KeyGapDh.sigChalQ_dsl_queries_prim,
    queries_liftChal_gdhPrimW, queries_queryDdh_prim, fgRoC, fgRoRootC, fgRegisterC, onBaseF, corruptB, genOpkB,
    mkSecretPosC, ddhEqC, ddhEqOptC, entryMatchesC, patchC, rootPatchC, findMV, Comp.sampleBytes32,
      Comp.sampleDrKey96C,
    Comp.queryPrim, primW, primWS, gdhPrimW, gdhWS, bindV, letV, caseOptV, caseSumV, Comp.sampleBytes32C,
    Comp.sampleRandom64C, Comp.queryPrimC, a1g_wPrim_inl, a1g_wsZero1Key, Comp.queries,
    Nat.zero_max, Nat.max_zero, max_self, Nat.add_zero, Nat.zero_add, Nat.mul_zero]; omega))

theorem a1gStepNSC_queries_prim_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1gStTy) (q : Var Γ₂ authQueryTy) :
    (a1gStepNSC S K (Δ := Δ) st q).queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key ≤ 32 := by
  a1g_nsc_prim [a1gStepNSC, a1gPreC, a1gInitPrinC, a1gGenSpkC, fgStepNSC, fgInitPrinC, fgGenSpkC]

private theorem a1gStep2NSC_queries_prim_le (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ a1g2StTy) (q : Var Γ₂ authQueryTy) :
    (a1gStep2NSC K (Δ := Δ) st q).queries KeyInd1KeyGapDh.wPrim1Key KeyInd1KeyGapDh.wsZero1Key ≤ 32 := by
  a1g_nsc_prim [a1gStep2NSC, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C, fgStep2NSC, fgInitPrin2C, fgGenSpk2C]

theorem a1sHandleNS_queries_prim_le (S : Setup) (K : Nat) :
    (a1sHandleNS S K).queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 32 := by
  have hD := a1gStepNSC_queries_prim_le S K (Γ₁ := a1gStTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy, authQueryTy])
    (Δ := a1gStTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy, authQueryTy]) Var.vz (.vs .vz : Var [a1sStTy,
      authQueryTy] authQueryTy)
  simp only [a1sHandleNS, a1sStepNSC, a1sPreNSC, a1sDelegateNSC, bindV, letV, caseSumV, Comp.letC, Comp.queries,
    Nat.zero_max, max_self, Nat.add_zero, Nat.zero_add] at hD ⊢
  exact hD

private theorem a1sHandle2NS_queries_prim_le (K : Nat) :
    (a1sHandle2NS K).queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 32 := by
  have hD := a1gStep2NSC_queries_prim_le K (Γ₁ := a1g2StTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy, authQueryTy])
    (Δ := a1g2StTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy, authQueryTy]) Var.vz (.vs .vz : Var [a1sStTy,
      authQueryTy] authQueryTy)
  simp only [a1sHandle2NS, a1sStep2NSC, a1sPreNSC, a1sDelegate2NSC, bindV, letV, caseSumV, Comp.letC, Comp.queries,
    Nat.zero_max, max_self, Nat.add_zero, Nat.zero_add] at hD ⊢
  exact hD

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] Env.get Ext.wk
theorem a1sHandleDsl_eval_NS (S : Setup) (K : Nat) (t : AuthQuery S) (ht : isAuthSessionQ t = false)
    (s : a1sStTy.denote) :
    (a1sHandleDsl S K).eval (.cons s (.cons (authQenc t) .nil)) = (a1sHandleNS S K).eval
    (.cons s (.cons (authQenc t) .nil)) := by
  cases t <;> simp only [isAuthSessionQ, Bool.true_eq_false] at ht <;> rfl
private theorem a1sHandle2Dsl_eval_NS (S : Setup) (K : Nat) (t : AuthQuery S) (ht : isAuthSessionQ t = false)
    (s : a1sStTy.denote) :
    (a1sHandle2Dsl S K).eval (.cons s (.cons (authQenc t) .nil)) = (a1sHandle2NS K).eval
    (.cons s (.cons (authQenc t) .nil)) := by
  cases t <;> simp only [isAuthSessionQ, Bool.true_eq_false] at ht <;> rfl
end

theorem a1sHandle_primBound_heavy (S : Setup) (K : Nat) (s : a1sStTy.denote) (t : AuthQuery S) :
    ((sigAuth1KeyProg S K).handle.eval (.cons s (.cons (authQenc t) .nil))).IsQueryBoundP (fun q =>
      isPrimQuery q = true) (16 * (5 * S.N_dh + S.N_sess_tot + 12)) :=
  KeyInd1KeyGapDh.comp_primBound _ _
    ((a1s_handle_prim_le S K (fun st q => a1gStepC_queries_prim_le S K st q)).trans (by omega))

theorem a1sHandle_primBound_light (S : Setup) (K : Nat) (s : a1sStTy.denote) (t : AuthQuery S)
    (ht : isAuthSessionQ t = false) :
    ((sigAuth1KeyProg S K).handle.eval (.cons s (.cons (authQenc t) .nil))).IsQueryBoundP
    (fun q => isPrimQuery q = true) 32 := by
  change ((a1sHandle2Dsl S K).eval (.cons s (.cons (authQenc t) .nil))).IsQueryBoundP _ _
  rw [a1sHandle2Dsl_eval_NS S K t ht s]
  exact KeyInd1KeyGapDh.comp_primBound _ _ (a1sHandle2NS_queries_prim_le K)

private theorem a1s_split_arith (q k X : ℕ) (hk : k ≤ q) (hX : 2 ≤ X) :
    0 + (q * 32 + k * (16 * X - 32)) + 0 ≤ 32 * (q - k) + 16 * (k + 1) * X := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 16 * X = 32 + d := ⟨16 * X - 32, by omega⟩
  rw [show 16 * X - 32 = d by omega, show k + r - k = r by omega,
    show 16 * (k + 1) * X = (k + 1) * (32 + d) by rw [← hd]; ring]
  nlinarith

/-- Session-split primitive-query bound for `(sigAuth1KeyProg S K).eval`. -/
theorem sigAuth1KeyProg_primBounded_split (S : Setup) (K q m : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ a, (A a).IsQueryBoundP (ReductionDsl.isGameQuery (G := authSpec S)) q)
    (hAH : ∀ a, (A a).IsQueryBoundP (onGame (G := authSpec S) (fun t => isAuthSessionQ t = true)) m) (pk : Bytes) :
    ((sigAuth1KeyProg S K).eval A pk).IsQueryBoundP (fun q => isPrimQuery q = true)
      (32 * (q - min q m) + 16 * (min q m + 1) * (5 * S.N_dh + S.N_sess_tot + 12)) := by
  refine (CostedReduction.queryBound_eval₂ (sigAuth1KeyProg S K) (fun q => isPrimQuery q = true)
    SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ?_ ?_ (fun t =>
      isAuthSessionQ t = true) (kL := 32) (kH := 16 * (5 * S.N_dh + S.N_sess_tot + 12))
    (by omega) (fun t s _ => a1sHandle_primBound_heavy S K s t) (fun t s ht => a1sHandle_primBound_light S K s t (by
      simpa using ht)) A q m hA hAH pk).mono ?_
  · rintro (t | t) _ hx <;> simp [SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight, pqSigAndDdhIface, pqChalIface,
      isPrimQuery] at hx ⊢
  · intro k
    change IsQueryBoundP
      (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhOracle.spec) (Sum.inl (Sum.inl k)))) _ 0
    rw [isQueryBoundP_query_iff]
    simp [isPrimQuery]
  · have hI0 :
      (sigAuth1KeyProg S K).init.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S K _
    have hF0 : (sigAuth1KeyProg S K).finish.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S K _
    rw [hI0, hF0]
    exact a1s_split_arith q (min q m) _ (min_le_left _ _) (by omega)

/-- For a `b`-bounded `Auth` adversary, `(sigAuth1KeyProg S K).eval` makes at most `gdhPrimQueryBudget S b`
    primitive queries. -/
theorem sigAuth1KeyProg_primBounded_gdhPrimQueryBudget (S : Setup) (K : Nat) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    ((sigAuth1KeyProg S K).eval (fun _ => A.1.run) pk).IsQueryBoundP (fun q =>
      isPrimQuery q = true) (gdhPrimQueryBudget S b) :=
  (sigAuth1KeyProg_primBounded_split S K b.q_total (min b.q_on S.N_sess_tot) (fun _ => A.1.run)
    (authAdv_gameBound S b A) (fun _ =>
      authAdv_sessionBound_on S b A) pk).mono (le_of_eq (a1g_split_prim_eq_gdhPrimQueryBudget S b))

section Auth1KeySigBilinearDdh

open Proofs.SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security.FgGapDh Proofs.SignalPqxdh.Security.FgGapDh1Key

private abbrev a1s_isDdh (q : GdhSignSimSpec.Domain) : Prop := isDdhChalQuery q = true

private def SignDdhStep {α : Type} (m : ℕ) (Q : α → Prop) (oa : OracleComp GdhSignSimSpec α) : Prop :=
  oa.IsQueryBoundP a1s_isDdh m ∧ ∀ x ∈ support oa, Q x

private theorem signStep_pure {α : Type} (a : α) {m : ℕ} {Q : α → Prop} (ha : Q a) :
    SignDdhStep m Q (pure a) :=
  ⟨isQueryBoundP_pure _ a m, fun _ hx => by
    simp only [support_pure, Set.mem_singleton_iff] at hx
    rwa [hx]⟩

private theorem signStep_bind0 {α β : Type} {m : ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp GdhSignSimSpec α} {k : α → OracleComp GdhSignSimSpec β}
    (h1 : SignDdhStep 0 P oa) (h2 : ∀ x, P x → SignDdhStep m Q (k x)) :
    SignDdhStep m Q (oa >>= k) :=
  ⟨(isQueryBoundP_bind h1.1 (fun x hx => (h2 x (h1.2 x hx)).1)).mono (Nat.zero_add m).le,
    fun y hy => by
      rw [mem_support_bind_iff] at hy
      rcases hy with ⟨x, hx, hy⟩
      exact (h2 x (h1.2 x hx)).2 y hy⟩

private theorem signStep_bindR0 {α β : Type} {m : ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp GdhSignSimSpec α} {k : α → OracleComp GdhSignSimSpec β}
    (h1 : SignDdhStep m P oa) (h2 : ∀ x, P x → SignDdhStep 0 Q (k x)) :
    SignDdhStep m Q (oa >>= k) :=
  ⟨(isQueryBoundP_bind h1.1 (fun x hx => (h2 x (h1.2 x hx)).1)).mono (Nat.add_zero m).le,
    fun y hy => by
      rw [mem_support_bind_iff] at hy
      rcases hy with ⟨x, hx, hy⟩
      exact (h2 x (h1.2 x hx)).2 y hy⟩

private theorem isQueryBoundP_embedPrim_zero {α : Type} (mx : OracleComp PrimBaseSpec α) :
    (FgGapDh.embedPrim (spec := sigAndDdhSpec) mx).IsQueryBoundP a1s_isDdh 0 := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ a 0
  | query_bind q k ih =>
    change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl q)) >>= fun u =>
      FgGapDh.embedPrim (spec := sigAndDdhSpec) (k u)) a1s_isDdh 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (fun hc => by cases hc), fun u => by simpa [a1s_isDdh, isDdhChalQuery] using ih u⟩

private theorem mem_support_liftGdhToSign {α : Type} (oa : OracleComp GdhSimSpec α) (y : α) :
    y ∈ support (liftGdhToSign oa) ↔ y ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q r ih =>
    rcases q with bq | dq
    · change y ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>= fun u =>
        liftGdhToSign (r u)) ↔ _
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
      exact exists_congr ih
    · change y ∈ support (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        liftGdhToSign (r u)) ↔ _
      simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
      exact exists_congr ih

private theorem isQueryBoundP_liftGdhToSign_ddh {α : Type} (oa : OracleComp GdhSimSpec α) :
    ∀ {m : ℕ}, oa.IsQueryBoundP a1g_isDdhGdh m → (liftGdhToSign oa).IsQueryBoundP a1s_isDdh m := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _
    simp [liftGdhToSign]
  | query_bind q r ih =>
    intro m h
    rw [isQueryBoundP_query_bind_iff] at h
    rcases q with bq | dq
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>= fun u =>
        liftGdhToSign (r u)) a1s_isDdh m
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun hc => by cases hc), fun u => by
        simpa [a1s_isDdh, isDdhChalQuery] using ih u (by simpa [a1g_isDdhGdh] using h.2 u)⟩
    · change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>= fun u =>
        liftGdhToSign (r u)) a1s_isDdh m
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (h.1.resolve_left (by simp [a1g_isDdhGdh])), fun u => by
        simpa [a1s_isDdh, isDdhChalQuery] using ih u (by simpa [a1g_isDdhGdh] using h.2 u)⟩

private theorem liftGdhToSign_step {α : Type} {m : ℕ} {Q : α → Prop} {oa : OracleComp GdhSimSpec α}
    (h : oa.IsQueryBoundP a1g_isDdhGdh m ∧ ∀ x ∈ support oa, Q x) :
    SignDdhStep m Q (liftGdhToSign oa) :=
  ⟨isQueryBoundP_liftGdhToSign_ddh oa h.1, fun x hx => h.2 x ((mem_support_liftGdhToSign oa x).mp hx)⟩

private theorem signStep_unif {α : Type} (mx : ProbComp α) : SignDdhStep 0 (fun _ => True) (unifGdhSign mx) :=
  liftGdhToSign_step ⟨ddhGdh_unif mx, fun _ _ => trivial⟩

private theorem signStep_primQ (op : PrimQuery) : SignDdhStep 0 (fun _ => True) (primGdhSignQ op) :=
  ⟨by
    unfold primGdhSignQ
    change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) _)) _ _
    rw [isQueryBoundP_query_iff]
    simp [a1s_isDdh, isDdhChalQuery], fun _ _ => trivial⟩

private theorem signStep_sigChalQ (msg : Bytes) : SignDdhStep 0 (fun _ => True) (FgGapDh1Key.sigChalQ msg) :=
  ⟨by
    unfold FgGapDh1Key.sigChalQ
    change IsQueryBoundP (liftM (OracleSpec.query (spec := GdhSignSimSpec) _)) _ _
    rw [isQueryBoundP_query_iff]
    simp [a1s_isDdh, isDdhChalQuery], fun _ _ => trivial⟩

private theorem liftAuthSimStep1Key_step {S : Setup} {m : ℕ} {Q : FgAuthSimState S → Prop}
    {f : FgAuthSimState S → OracleComp GdhSimSpec (AuthResponse × FgAuthSimState S)}
    (st : FgAuth1KeySimState S)
    (hf : (f st.sim).IsQueryBoundP a1g_isDdhGdh m ∧ ∀ r ∈ support (f st.sim), Q r.2) :
    SignDdhStep m (fun r => Q r.2.sim) (liftAuthSimStep1Key f st) :=
  signStep_bindR0 (liftGdhToSign_step hf) fun _ hp => signStep_pure _ hp

private theorem sigAuth1KeyDelegate_step {S : Setup} {maxLen m : ℕ} {q : AuthQuery S}
    {st : SigAuth1KeySimState S} {Q : FgAuthSimState S → Prop} (hRefl : Q st.fg.sim)
    (hStep : (fgAuthStep true st.targetParty S.N_spk_tot S maxLen st.targetPk st.targetPk q st.fg.sim).IsQueryBoundP
      a1g_isDdhGdh m ∧
      ∀ r ∈ support (fgAuthStep true st.targetParty S.N_spk_tot S maxLen st.targetPk st.targetPk q st.fg.sim), Q r.2)
    (hNotInitSpk : match q with | .initPrin _ => False | .genSPK _ _ => False | _ => True) :
    SignDdhStep m (fun r => Q r.2.fg.sim) (sigAuth1KeyDelegate S maxLen q st) := by
  unfold sigAuth1KeyDelegate fgAuth1KeyStepHalt
  split
  · exact signStep_bindR0 (signStep_pure _ hRefl) fun _ hp => signStep_pure _ hp
  · have h1 : SignDdhStep m (fun r => Q r.2.sim)
        (fgAuth1KeyStep true st.targetParty S.N_spk_tot S maxLen st.targetPk st.targetPk q st.fg) := by
      cases q <;> try exact False.elim hNotInitSpk
      all_goals exact liftAuthSimStep1Key_step st.fg hStep
    exact signStep_bindR0 h1 fun _ hp => signStep_pure _ hp

local macro "a1s_gdh0" : tactic => `(tactic| repeat' (
  with_reducible apply ddhGdh_step_bind0
  focus (with_reducible (first
    | exact ddhGdh_embedPrim _
    | exact ddhGdh_unif _
    | exact ddhGdh_primQ _
    | exact ddhGdh_twoSide _ _ _ _))
  intro _ _))

private theorem a1s_fgRunRecvOPK_step (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (msg : PreKeyMsg) (st st0 : FgAuthSimState S)
    (hFg : st.fgL = st0.fgL) (hRt : st.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgRunRecvOPKAuthGdh S maxLen k j o msg st) a1g_isDdhGdh
      (4 * (a1g_rDone st0 + a1g_sDone st0) + (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgRunRecvOPKAuthGdh S maxLen k j o msg st), a1g_SessStepPost st0 p.2 := by
  have hSt0 : a1g_SessStepPost st0 st := by
    unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone
    rw [hFg, hRt]
    exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  unfold fgRunRecvOPKAuthGdh
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  a1s_gdh0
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
  a1s_gdh0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
  rcases ss? with _ | ss
  · exact ddhGdh_step_pure _ _ _ hSt0
  exact ddhGdh_step_bind0 (ddhGdh_twoSide _ _ _ _) fun pos4 _ =>
    ddhGdh_fgFinishRecvAuthGdh S maxLen k j msg kEntry bEntry ss (some pos4) _ st st0 hFg hRt

private theorem a1s_fgRunRecvNoOPK_step (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg) (st st0 : FgAuthSimState S)
    (hFg : st.fgL = st0.fgL) (hRt : st.fgRootL = st0.fgRootL) :
    IsQueryBoundP (fgRunRecvNoOPKAuthGdh S maxLen k j l msg st) a1g_isDdhGdh
      (4 * (a1g_rDone st0 + a1g_sDone st0) + (a1g_rtRDone st0 + a1g_rtSDone st0)) ∧
    ∀ p ∈ support (fgRunRecvNoOPKAuthGdh S maxLen k j l msg st), a1g_SessStepPost st0 p.2 := by
  have hSt0 : a1g_SessStepPost st0 st := by
    unfold a1g_SessStepPost a1g_rDone a1g_sDone a1g_rtRDone a1g_rtSDone
    rw [hFg, hRt]
    exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  unfold fgRunRecvNoOPKAuthGdh
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  a1s_gdh0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.principals.find? _ with _ | ⟨_, kEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  rcases st.base.spkBundles.find? _ with _ | ⟨_, bEntry⟩
  · exact ddhGdh_step_pure _ _ _ hSt0
  dsimp only
  a1s_gdh0
  split
  · exact ddhGdh_step_pure _ _ _ hSt0
  refine ddhGdh_step_bind0 (ddhGdh_primQ _) fun ss? _ => ?_
  rcases ss? with _ | ss
  · exact ddhGdh_step_pure _ _ _ hSt0
  exact ddhGdh_fgFinishRecvAuthGdh S maxLen k j msg kEntry bEntry ss none _ st st0 hFg hRt

private theorem sigAuth1KeyStep_sess (S : Setup) (maxLen : ℕ) (q : AuthQuery S) (hq : isAuthSessionQ q = true)
    (st : SigAuth1KeySimState S) :
    SignDdhStep (4 * (a1g_rDone st.fg.sim + a1g_sDone st.fg.sim) + (a1g_rtRDone st.fg.sim + a1g_rtSDone st.fg.sim))
      (fun r => a1g_SessStepPost st.fg.sim r.2.fg.sim) (sigAuth1KeyStep S maxLen q st) := by
  have hRefl := a1g_sessStepPost_refl st.fg.sim
  unfold sigAuth1KeyStep
  split
  · exact signStep_pure _ hRefl
  · cases q with
    | sendOPK u _ bundle m0 m1 | sendNoOPK u _ bundle m0 m1 =>
      dsimp only
      unfold sigAuth1KeySend
      refine signStep_bind0 ⟨isQueryBoundP_embedPrim_zero _, fun _ _ => trivial⟩ fun _ _ => ?_
      split
      · exact signStep_pure _ hRefl
      · refine sigAuth1KeyDelegate_step (Q := a1g_SessStepPost st.fg.sim) hRefl ?_ trivial
        dsimp only [fgAuthStep]
        split
        · exact ddhGdh_step_pure _ _ _ hRefl
        · exact ddhGdh_fgRunSendAuthGdh _ _ S maxLen _ _ u bundle m0 m1 st.fg.sim
    | recvOPK k j o msg =>
      dsimp only
      refine sigAuth1KeyDelegate_step (q := .recvOPK k j o msg) (Q := a1g_SessStepPost st.fg.sim) hRefl ?_ trivial
      exact a1s_fgRunRecvOPK_step S maxLen k j o msg _ st.fg.sim rfl rfl
    | recvNoOPK k j l msg =>
      dsimp only
      refine sigAuth1KeyDelegate_step (q := .recvNoOPK k j l msg) (Q := a1g_SessStepPost st.fg.sim) hRefl ?_ trivial
      exact a1s_fgRunRecvNoOPK_step S maxLen k j l msg _ st.fg.sim rfl rfl
    | _ => simp [isAuthSessionQ] at hq

private theorem sigAuth1KeyStep_other (S : Setup) (maxLen : ℕ) (q : AuthQuery S)
    (hNotRo : ∀ s, q ≠ .roQuery s) (hNotRoot : ∀ rk dh, q ≠ .roRootQuery rk dh)
    (hNotSess : isAuthSessionQ q = false) (st : SigAuth1KeySimState S) :
    SignDdhStep 0 (fun r => r.2.fg.sim.fgL = st.fg.sim.fgL ∧ r.2.fg.sim.fgRootL = st.fg.sim.fgRootL)
      (sigAuth1KeyStep S maxLen q st) := by
  let QEq : FgAuthSimState S → Prop := fun s => s.fgL = st.fg.sim.fgL ∧ s.fgRootL = st.fg.sim.fgRootL
  have hQRefl : QEq st.fg.sim := ⟨rfl, rfl⟩
  unfold sigAuth1KeyStep
  split
  · exact signStep_pure _ hQRefl
  cases q with
  | initPrin _ =>
    dsimp only
    unfold sigAuth1KeyDelegate
    refine signStep_bindR0 (P := fun r => QEq r.2.sim) ?_ fun _ hp => signStep_pure _ hp
    unfold fgAuth1KeyStepHalt
    split
    · exact signStep_pure _ hQRefl
    dsimp only [fgAuth1KeyStep]
    unfold fgAuthInitPrin1KeyGdh
    split
    · exact signStep_pure _ hQRefl
    exact signStep_bind0 (signStep_unif _) fun _ _ =>
      signStep_bind0 (signStep_primQ _) fun _ _ => signStep_pure _ hQRefl
  | genSPK u _ =>
    dsimp only
    unfold sigAuth1KeyDelegate
    refine signStep_bindR0 (P := fun r => QEq r.2.sim) ?_ fun _ hp => signStep_pure _ hp
    unfold fgAuth1KeyStepHalt
    split
    · exact signStep_pure _ hQRefl
    dsimp only [fgAuth1KeyStep]
    unfold fgAuthGenSPK1KeyGdh
    split
    · split
      · exact signStep_pure _ hQRefl
      rcases st.fg.sim.base.principals.find? _ with _ | ⟨_, _⟩
      · exact signStep_pure _ hQRefl
      dsimp only
      split
      · exact signStep_pure _ hQRefl
      exact signStep_bind0 (signStep_unif _) fun _ _ => signStep_bind0 (signStep_primQ _) fun _ _ =>
        signStep_bind0 (signStep_sigChalQ _) fun _ _ => signStep_bind0 (signStep_unif _) fun _ _ =>
        signStep_bind0 (signStep_primQ _) fun ⟨_, _⟩ _ =>
        signStep_bind0 (signStep_sigChalQ _) fun _ _ => signStep_pure _ hQRefl
    · refine liftAuthSimStep1Key_step (Q := QEq) st.fg ?_
      dsimp only [fgAuthStep]
      split
      · exact ddhGdh_step_pure _ _ _ hQRefl
      rcases st.fg.sim.base.principals.find? _ with _ | ⟨_, _⟩
      · exact ddhGdh_step_pure _ _ _ hQRefl
      dsimp only
      a1s_gdh0
      exact ddhGdh_step_pure _ _ _ hQRefl
  | corruptIK _ =>
    refine sigAuth1KeyDelegate_step (Q := QEq) hQRefl ?_ trivial
    dsimp only [fgAuthStep]
    rcases st.fg.sim.base.principals.find? _ with _ | ⟨_, _⟩ <;> exact ddhGdh_step_pure _ _ _ hQRefl
  | genOPK _ _ _ | registerKey _ =>
    refine sigAuth1KeyDelegate_step (Q := QEq) hQRefl ?_ trivial
    dsimp only [fgAuthStep]
    split
    · exact ddhGdh_step_pure _ _ _ hQRefl
    a1s_gdh0
    exact ddhGdh_step_pure _ _ _ hQRefl
  | revealDhSecrets =>
    exact sigAuth1KeyDelegate_step (Q := QEq) hQRefl (ddhGdh_step_pure _ _ _ hQRefl) trivial
  | roQuery s => exact False.elim (hNotRo s rfl)
  | roRootQuery rk dh => exact False.elim (hNotRoot rk dh rfl)
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    simp [isAuthSessionQ] at hNotSess

private def isAuthRoDom {S : Setup} : (unifSpec + authSpec S).Domain → Bool
  | Sum.inr (.roQuery _) => true
  | _ => false

private def isAuthRoRootDom {S : Setup} : (unifSpec + authSpec S).Domain → Bool
  | Sum.inr (.roRootQuery _ _) => true
  | _ => false

private def isAuthSessDom {S : Setup} : (unifSpec + authSpec S).Domain → Bool
  | Sum.inr q => isAuthSessionQ q
  | Sum.inl _ => false

private theorem a1s_qb_f {ι : Type} {spec : OracleSpec ι} {α : Type} {p : spec.Domain → Bool} {q : spec.Domain}
    {k : spec.Range q → OracleComp spec α} {m : ℕ} (hq : p q = false)
    (h : ∀ u, (k u).IsQueryBoundP (fun x => p x = true) (if p q = true then m - 1 else m)) (u : spec.Range q) :
    (k u).IsQueryBoundP (fun x => p x = true) m := by
  simpa [hq] using h u

private theorem a1s_qb_t {ι : Type} {spec : OracleSpec ι} {α : Type} {p : spec.Domain → Bool} {q : spec.Domain}
    {k : spec.Range q → OracleComp spec α} {m' : ℕ} (hq : p q = true)
    (h : ∀ u, (k u).IsQueryBoundP (fun x => p x = true) (if p q = true then (m' + 1) - 1 else m' + 1))
    (u : spec.Range q) :
    (k u).IsQueryBoundP (fun x => p x = true) m' := by
  simpa [hq] using h u

private theorem isQueryBoundP_runWithGdhSignStep_phi {S : Setup} {α : Type} (maxLen : ℕ)
    (mx : OracleComp (unifSpec + authSpec S) α) :
    ∀ (rR rtRR sR : ℕ) (st : SigAuth1KeySimState S),
      mx.IsQueryBoundP (fun q => isAuthRoDom q = true) rR →
      mx.IsQueryBoundP (fun q => isAuthRoRootDom q = true) rtRR →
      mx.IsQueryBoundP (fun q => isAuthSessDom q = true) sR →
      (runWithGdhSignStep (sigAuth1KeyStep S maxLen) mx st).IsQueryBoundP a1s_isDdh
        (a1g_authPhi st.fg.sim rR rtRR sR) := by
  induction mx using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _
    rw [runWithGdhSignStep_pure]
    exact isQueryBoundP_pure _ _ _
  | query_bind q k ih =>
    intro rR rtRR sR st hRo hRt hS
    rw [isQueryBoundP_query_bind_iff] at hRo hRt hS
    cases q with
    | inl _ =>
      rw [runWithGdhSignStep_query_inl, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (fun hc => by cases hc), fun u => ih u rR rtRR sR st (hRo.2 u) (hRt.2 u) (hS.2 u)⟩
    | inr gq =>
      rw [runWithGdhSignStep_query_inr]
      cases gq with
      | roQuery secrets =>
        have hPos : 0 < rR := hRo.1.resolve_left (fun hc => hc rfl)
        obtain ⟨r', rfl⟩ : ∃ r', rR = r' + 1 := ⟨rR - 1, by omega⟩
        have hs : SignDdhStep (4 * a1g_sDone st.fg.sim) (fun r => a1g_RoStepPost st.fg.sim r.2.fg.sim)
            (sigAuth1KeyStep S maxLen (.roQuery secrets) st) := by
          unfold sigAuth1KeyStep
          split
          · exact signStep_pure _ ⟨Nat.le_succ _, rfl, rfl⟩
          · exact sigAuth1KeyDelegate_step (Q := a1g_RoStepPost st.fg.sim) ⟨Nat.le_succ _, rfl, rfl⟩
              (ddhGdh_fgRoQueryAuthGdh maxLen secrets st.fg.sim) trivial
        refine (isQueryBoundP_bind (n := 4 * a1g_sDone st.fg.sim)
          (m := a1g_phiMain (a1g_rDone st.fg.sim + 1) (a1g_sDone st.fg.sim) r' sR +
            a1g_phiRoot (a1g_rtRDone st.fg.sim) (a1g_rtSDone st.fg.sim) rtRR sR) hs.1 fun p hp => ?_).mono ?_
        · obtain ⟨hrL, hsE, hrtE⟩ := hs.2 p hp
          refine (ih p.1 r' rtRR sR p.2 (a1s_qb_t (p := isAuthRoDom) rfl hRo.2 p.1)
            (a1s_qb_f (p := isAuthRoRootDom) rfl hRt.2 p.1)
            (a1s_qb_f (p := isAuthSessDom) rfl hS.2 p.1)).mono ?_
          unfold a1g_authPhi a1g_rtRDone a1g_rtSDone a1g_phiMain
          rw [hsE, hrtE]
          have := Nat.mul_le_mul_right sR (Nat.mul_le_mul_left 4 hrL)
          omega
        · unfold a1g_authPhi
          have := a1g_phiMain_ro (a1g_rDone st.fg.sim) (a1g_sDone st.fg.sim) r' sR (a1g_rDone st.fg.sim + 1) le_rfl
          omega
      | roRootQuery rk dh =>
        have hPos : 0 < rtRR := hRt.1.resolve_left (fun hc => hc rfl)
        obtain ⟨rt', rfl⟩ : ∃ rt', rtRR = rt' + 1 := ⟨rtRR - 1, by omega⟩
        let QRt : FgAuthSimState S → Prop := fun sim =>
          a1g_rtRDone sim ≤ a1g_rtRDone st.fg.sim + 1 ∧ a1g_rtSDone sim = a1g_rtSDone st.fg.sim ∧
            sim.fgL = st.fg.sim.fgL
        have hs : SignDdhStep (a1g_rtSDone st.fg.sim) (fun r => QRt r.2.fg.sim)
            (sigAuth1KeyStep S maxLen (.roRootQuery rk dh) st) := by
          unfold sigAuth1KeyStep
          split
          · exact signStep_pure _ ⟨Nat.le_succ _, rfl, rfl⟩
          · exact sigAuth1KeyDelegate_step (Q := QRt) ⟨Nat.le_succ _, rfl, rfl⟩
              (ddhGdh_fgRoRootQueryAuthGdh maxLen rk dh st.fg.sim) trivial
        refine (isQueryBoundP_bind (n := a1g_rtSDone st.fg.sim)
          (m := a1g_phiMain (a1g_rDone st.fg.sim) (a1g_sDone st.fg.sim) rR sR +
            a1g_phiRoot (a1g_rtRDone st.fg.sim + 1) (a1g_rtSDone st.fg.sim) rt' sR) hs.1 fun p hp => ?_).mono ?_
        · obtain ⟨hrtL, hrtSE, hfgE⟩ := hs.2 p hp
          refine (ih p.1 rR rt' sR p.2 (a1s_qb_f (p := isAuthRoDom) rfl hRo.2 p.1)
            (a1s_qb_t (p := isAuthRoRootDom) rfl hRt.2 p.1)
            (a1s_qb_f (p := isAuthSessDom) rfl hS.2 p.1)).mono ?_
          unfold a1g_authPhi a1g_rDone a1g_sDone a1g_phiRoot
          rw [hrtSE, hfgE]
          have := Nat.mul_le_mul_right sR hrtL
          omega
        · unfold a1g_authPhi
          have := a1g_phiRoot_ro (a1g_rtRDone st.fg.sim) (a1g_rtSDone st.fg.sim) rt' sR
            (a1g_rtRDone st.fg.sim + 1) le_rfl
          omega
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        have hPos : 0 < sR := hS.1.resolve_left (by simp [isAuthSessDom, isAuthSessionQ])
        obtain ⟨s', rfl⟩ : ∃ s', sR = s' + 1 := ⟨sR - 1, by omega⟩
        refine (isQueryBoundP_bind (n := 4 * (a1g_rDone st.fg.sim + a1g_sDone st.fg.sim) +
            (a1g_rtRDone st.fg.sim + a1g_rtSDone st.fg.sim))
          (m := a1g_authPhi st.fg.sim rR rtRR (s' + 1) -
            (4 * (a1g_rDone st.fg.sim + a1g_sDone st.fg.sim) +
              (a1g_rtRDone st.fg.sim + a1g_rtSDone st.fg.sim)))
          (sigAuth1KeyStep_sess S maxLen _ rfl st).1 fun p hp => ?_).mono ?_
        · have hPost := (sigAuth1KeyStep_sess S maxLen _ rfl st).2 p hp
          have h1 := a1g_phiMain_sess (a1g_rDone st.fg.sim) (a1g_sDone st.fg.sim) rR s'
            (a1g_rDone p.2.fg.sim) (a1g_sDone p.2.fg.sim) hPost.1
          have h2 := a1g_phiRoot_sess (a1g_rtRDone st.fg.sim) (a1g_rtSDone st.fg.sim) rtRR s'
            (a1g_rtRDone p.2.fg.sim) (a1g_rtSDone p.2.fg.sim) hPost.2
          exact (ih p.1 rR rtRR s' p.2 (a1s_qb_f (p := isAuthRoDom) rfl hRo.2 p.1)
            (a1s_qb_f (p := isAuthRoRootDom) rfl hRt.2 p.1)
            (a1s_qb_t (p := isAuthSessDom) rfl hS.2 p.1)).mono (by unfold a1g_authPhi at *; omega)
        · have h1 := a1g_phiMain_sess (a1g_rDone st.fg.sim) (a1g_sDone st.fg.sim) rR s'
            (a1g_rDone st.fg.sim) (a1g_sDone st.fg.sim) (Or.inl ⟨rfl, rfl⟩)
          have h2 := a1g_phiRoot_sess (a1g_rtRDone st.fg.sim) (a1g_rtSDone st.fg.sim) rtRR s'
            (a1g_rtRDone st.fg.sim) (a1g_rtSDone st.fg.sim) (Or.inl ⟨rfl, rfl⟩)
          unfold a1g_authPhi
          omega
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | registerKey _ =>
        refine (isQueryBoundP_bind
          (sigAuth1KeyStep_other S maxLen _ (fun _ h => by cases h) (fun _ _ h => by cases h) rfl st).1
          fun p hp => ?_).mono (Nat.zero_add _).le
        obtain ⟨hfg, hrt⟩ :=
          (sigAuth1KeyStep_other S maxLen _ (fun _ h => by cases h) (fun _ _ h => by cases h) rfl st).2 p hp
        simpa [a1g_authPhi, a1g_rDone, a1g_sDone, a1g_rtRDone, a1g_rtSDone, hfg, hrt] using
          ih p.1 rR rtRR sR p.2 (a1s_qb_f (p := isAuthRoDom) rfl hRo.2 p.1)
            (a1s_qb_f (p := isAuthRoRootDom) rfl hRt.2 p.1)
            (a1s_qb_f (p := isAuthSessDom) rfl hS.2 p.1)

private theorem isQueryBoundP_min_tot {S : Setup} {α : Type} {mx : OracleComp (unifSpec + authSpec S) α}
    (p : (unifSpec + authSpec S).Domain → Bool) {m q_tot : ℕ}
    (hp : ∀ n, p (Sum.inl n) = false) (hm : mx.IsQueryBoundP (fun q => p q = true) m)
    (ht : mx.IsQueryBoundP (fun q => SignalPqxdh.isGameQuery q = true) q_tot) :
    mx.IsQueryBoundP (fun q => p q = true) (min m q_tot) := by
  by_cases h : m ≤ q_tot
  · simpa [Nat.min_eq_left h] using hm
  · simpa [Nat.min_eq_right (Nat.le_of_not_le h)] using isQueryBoundP_of_imp (fun t ht' => by
      rcases t with n | _ <;> [simp [hp] at ht'; simp [SignalPqxdh.isGameQuery]]) ht

/-- Bilinear DDH-query bound for the shallow reduction `sigReductionAuth1Key`. -/
theorem isQueryBoundP_sigReductionAuth1Key_ddh_shallow (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (pk : Bytes) :
    ((sigReductionAuth1Key S b A).run pk).IsQueryBoundP (fun q => isDdhChalQuery q = true)
      ((4 * min b.q_ro b.q_total + min b.q_roRoot b.q_total) * min (min b.q_on b.q_total) S.N_sess_tot +
        3 * min (min b.q_on b.q_total) S.N_sess_tot * (min (min b.q_on b.q_total) S.N_sess_tot - 1)) := by
  let M_ro := min b.q_ro b.q_total
  let M_root := min b.q_roRoot b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  obtain ⟨hRoRaw, _, _, hRootRaw, hTotRaw, _⟩ := A.2
  have hRoM := isQueryBoundP_min_tot isAuthRoDom (fun _ => rfl) (isQueryBoundP_of_imp (fun t ht => by
    rcases t with _ | gq <;> [cases ht; cases gq <;> simp_all [isAuthRoDom, isAuthRoQuery]]) hRoRaw) hTotRaw
  have hRootM := isQueryBoundP_min_tot isAuthRoRootDom (fun _ => rfl) (isQueryBoundP_of_imp (fun t ht => by
    rcases t with _ | gq <;> [cases ht; cases gq <;> simp_all [isAuthRoRootDom, isAuthRoRootQuery]]) hRootRaw) hTotRaw
  have hSessM : A.1.run.IsQueryBoundP (fun q => isAuthSessDom q = true) M_sess := by
    rw [show M_sess = min (min b.q_on S.N_sess_tot) b.q_total by dsimp only [M_sess]; omega]
    exact isQueryBoundP_min_tot isAuthSessDom (fun _ => rfl) (isQueryBoundP_of_imp (fun t ht => by
      rcases t with _ | _ <;> [cases ht; exact ht]) (authAdv_sessionBound_on S b A)) hTotRaw
  dsimp only [sigReductionAuth1Key]
  refine (isQueryBoundP_bind (signStep_unif _).1 fun targetParty _ => ?_).mono (Nat.zero_add _).le
  unfold sigReductionAuth1KeyRunAt
  refine (isQueryBoundP_bind (signStep_unif ($ᵗ Bool)).1 fun secb _ => ?_).mono (Nat.zero_add _).le
  have hPhi := isQueryBoundP_runWithGdhSignStep_phi b.q_total A.1.run M_ro M_root M_sess
    (SigAuth1KeySimState.empty S secb targetParty pk) hRoM hRootM hSessM
  have hPhiEmpty : a1g_authPhi (SigAuth1KeySimState.empty S secb targetParty pk).fg.sim M_ro M_root M_sess =
      (4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1) := by
    change a1g_phiMain 0 0 M_ro M_sess + a1g_phiRoot 0 0 M_root M_sess = _
    unfold a1g_phiMain a1g_phiRoot
    ring
  rw [hPhiEmpty] at hPhi
  exact (isQueryBoundP_bind hPhi fun _ _ => isQueryBoundP_pure _ _ 0).mono (Nat.add_zero _).le

end Auth1KeySigBilinearDdh
end SignalPqxdh.Security.ReductionDsl.AuthHs
