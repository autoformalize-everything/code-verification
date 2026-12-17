/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AeadMacInputInj
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import VCVio.EvalDist.Monad.Basic

/-!
# PQXDH authentication: semantic MAC-input discipline calculus (`AuthPrfHmacHA2Base`)

Establishes `primAns`, `primDetImpl`, `MacInputDisciplined'`, `aeadMuIntCtxt_le_gProb_allReal'`,
`goodFirstMsgAD_of`, `macAdGood_goodFirstMsgAD`, and the `PW` / `MuOK` support/discipline calculi.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

/-! ## Deterministic primitive answers -/

@[expose] def primAns (P : Primitives) : (op : PrimQuery) → primSpec.Range op
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

theorem primImpl_eq_pure (P : Primitives) (op : PrimQuery) :
    primImpl P op = pure (primAns P op) := by
  cases op <;> rfl

/-- Answer primitive queries by `P`; re-issue uniform and AEAD-game queries. -/
@[expose] def primDetImpl (P : Primitives) : QueryImpl AeadMuIntSimSpec (OracleComp AeadMuIntSimSpec) :=
  fun t => match t with
  | .inl (.inl n) => liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (.inl (.inl n)))
  | .inl (.inr op) => pure (primAns P op)
  | .inr q => liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (.inr q))

/-- Semantic MAC-input discipline: with primitives answered by `P`, `B` never issues a bad-AD
    query. -/
@[expose] def MacInputDisciplined' (P : Primitives) (Good : Bytes → Bool) (B : AeadMuIntCtxtAdv) : Prop :=
  OracleComp.IsQueryBoundP (simulateQ (primDetImpl P) B.run) (badAdQuery Good) 0

/-- `simulateQ impl` factors through `primDetImpl P` when `impl` answers primitive queries by `P`
    without touching the state. -/
theorem simulateQ_primDet_run {σ : Type} (P : Primitives)
    (impl : QueryImpl AeadMuIntSimSpec (StateT σ ProbComp))
    (hp : ∀ op s, (impl (.inl (.inr op))).run s = pure (primAns P op, s))
    {α : Type} (oa : OracleComp AeadMuIntSimSpec α) :
    ∀ s, (simulateQ impl (simulateQ (primDetImpl P) oa)).run s = (simulateQ impl oa).run s := by
  have hstep : ∀ t s, (simulateQ impl (primDetImpl P t)).run s = (impl t).run s := by
    intro t s
    rcases t with (n | op) | q
    · simp [primDetImpl]
    · simp [primDetImpl, hp]
    · simp [primDetImpl]
  induction oa using OracleComp.inductionOn with
  | pure a => intro s; simp
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, hstep, ih]

/-! ## Hybrid (A0) under the semantic discipline -/

def primDetAdv (P : Primitives) (B : AeadMuIntCtxtAdv) : AeadMuIntCtxtAdv :=
  { B with run := simulateQ (primDetImpl P) B.run }

theorem aeadMuIntCtxt_primDetAdv (P : Primitives) (B : AeadMuIntCtxtAdv) :
    AeadMuIntCtxt P (primDetAdv P B) = AeadMuIntCtxt P B := by
  unfold AeadMuIntCtxt
  rw [ha_exp_eq, ha_exp_eq]
  simp only [primDetAdv]
  rw [simulateQ_primDet_run P (haMuFull P)
    (fun op s => by simp [haMuFull, primBaseImpl, primImpl_eq_pure]) B.run _]

theorem gProb_congr_run (P : Primitives) (b : Bool) (defer : ℕ → Prop) [DecidablePred defer]
    (tag : ℕ → Bytes → OracleComp PrfHmacSimSpec Bytes) (B B' : AeadMuIntCtxtAdv)
    (h : ∀ k s, (simulateQ (gOuter P (prfEvalImpl P b k) defer tag) B'.run).run s =
      (simulateQ (gOuter P (prfEvalImpl P b k) defer tag) B.run).run s) :
    gProb P b defer tag B' = gProb P b defer tag B := by
  unfold gProb
  congr 3
  refine bind_congr fun k => ?_
  have hfull : prfFullImpl P b k = gFull P (prfEvalImpl P b k) := rfl
  unfold gAfter
  rw [hfull, simulateQ_bind, StateT.run_bind, simulateQ_gRun, h, simulateQ_bind,
    StateT.run_bind, simulateQ_gRun]

theorem gProb_primDetAdv (P : Primitives) (b : Bool) (defer : ℕ → Prop) [DecidablePred defer]
    (tag : ℕ → Bytes → OracleComp PrfHmacSimSpec Bytes) (B : AeadMuIntCtxtAdv) :
    gProb P b defer tag (primDetAdv P B) = gProb P b defer tag B :=
  gProb_congr_run P b defer tag B _ (fun k s =>
    simulateQ_primDet_run P _ (fun op s => by simp [gOuter, primBaseImpl, primImpl_eq_pure])
      B.run s)

/-- Bounds multi-key INT-CTXT advantage by the all-real hybrid under `MacInputDisciplined'`. -/
theorem aeadMuIntCtxt_le_gProb_allReal' (P : Primitives) (hP : WellFormedPrimitivesδ P)
    (B : AeadMuIntCtxtAdv) (Good : Bytes → Bool) (hGood : MacAdGood Good)
    (hGG : ∀ ad, Good ad = true → goodFirstMsgAD ad = true)
    (hDisc : MacInputDisciplined' P Good B) :
    AeadMuIntCtxt P B ≤ gProb P false (fun _ => False) unifTag B := by
  rw [← aeadMuIntCtxt_primDetAdv, ← gProb_primDetAdv P false (fun _ => False) unifTag B]
  exact aeadMuIntCtxt_le_gProb_allReal P hP (primDetAdv P B) Good hGood hGG hDisc

/-! ## Good associated data: first-message ADs over 32-byte keys -/

theorem goodFirstMsgAD_of (a b e pq : Bytes) (ha : a.length = 32) (hb : b.length = 32)
    (he : e.length = 32) : goodFirstMsgAD (firstMsgAD a b e pq) = true :=
  (goodFirstMsgAD_iff _).2 ⟨a, b, e, pq, ha, hb, he, rfl⟩

theorem macAdGood_goodFirstMsgAD : MacAdGood goodFirstMsgAD := by
  intro ad ad' body body' h h' hx
  obtain ⟨a, b, e, pq, ha, hb, he, rfl⟩ := (goodFirstMsgAD_iff _).1 h
  obtain ⟨a', b', e', pq', ha', hb', he', rfl⟩ := (goodFirstMsgAD_iff _).1 h'
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    aeadMacInput_firstMsgAD_inj a b e pq body a' b' e' pq' body' ha hb he ha' hb' he' hx
  subst h1 h2 h3 h4 h5
  exact ⟨rfl, rfl⟩

/-! ## Support calculus for `PrimBaseSpec` computations under the real `P` -/

section PW

variable (P : Primitives)

@[expose] def PW {α : Type} (oa : OracleComp PrimBaseSpec α) (Q : α → Prop) : Prop :=
  ∀ x ∈ support (simulateQ (primBaseImpl P) oa), Q x

end PW

/-! ## Discipline calculus for `AeadMuIntSimSpec` computations -/

section MuOK

variable (P : Primitives)

/-- No bad-AD (non-`goodFirstMsgAD`) game query once primitives are answered by `P`, and every
    output satisfies `Q`. -/
@[expose] def MuOK {α : Type} (oa : OracleComp AeadMuIntSimSpec α) (Q : α → Prop) : Prop :=
  IsQueryBoundP (simulateQ (primDetImpl P) oa) (badAdQuery goodFirstMsgAD) 0 ∧
    ∀ x ∈ support (simulateQ (primDetImpl P) oa), Q x

theorem muOK_pure {α : Type} (a : α) (Q : α → Prop) (h : Q a) : MuOK P (pure a) Q := by
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
  subst hx; exact h

theorem muOK_bind {α β : Type} (oa : OracleComp AeadMuIntSimSpec α)
    (f : α → OracleComp AeadMuIntSimSpec β)
    (R : α → Prop) (Q : β → Prop) (h1 : MuOK P oa R) (h2 : ∀ a, R a → MuOK P (f a) Q) :
    MuOK P (oa >>= f) Q := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [simulateQ_bind]
    exact isQueryBoundP_bind h1.1 (fun a ha => (h2 a (h1.2 a ha)).1)
  · simp only [simulateQ_bind, mem_support_bind_iff] at hx
    obtain ⟨a, ha, hx⟩ := hx
    exact (h2 a (h1.2 a ha)).2 x hx

theorem muOK_embedPrimMu {α : Type} (oa : OracleComp PrimBaseSpec α) (Q : α → Prop)
    (h : PW P oa Q) : MuOK P (embedPrimMu oa) Q := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact muOK_pure P a Q (h a (by simp))
  | query_bind t k ih =>
    unfold embedPrimMu
    rw [embedPrim_query_bind]
    rcases t with n | op
    · have hk : ∀ u, PW P (k u) Q := fun u x hx => h x (by
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, mem_support_bind_iff]
        exact ⟨u, by simp [primBaseImpl], hx⟩)
      refine muOK_bind P _ _ (fun _ => True) Q ⟨?_, fun _ _ => trivial⟩ (fun u _ => ih u (hk u))
      simp [primDetImpl, badAdQuery]
    · have hk : PW P (k (primAns P op)) Q := fun x hx => h x (by
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        simpa [primBaseImpl, primImpl_eq_pure] using hx)
      have := ih (primAns P op) hk
      unfold embedPrimMu at this
      refine ⟨?_, fun x hx => ?_⟩
      · simpa [simulateQ_bind, primDetImpl] using this.1
      · exact this.2 x (by simpa [simulateQ_bind, primDetImpl] using hx)

theorem muOK_bind_any {α β : Type} (oa : OracleComp AeadMuIntSimSpec α)
    (f : α → OracleComp AeadMuIntSimSpec β) (Q : β → Prop)
    (h1 : MuOK P oa (fun _ => True)) (h2 : ∀ a, MuOK P (f a) Q) : MuOK P (oa >>= f) Q :=
  muOK_bind P oa f _ Q h1 (fun a _ => h2 a)

theorem muOK_encOnceMuQ (i : Nat) (ad pt : Bytes) (hg : goodFirstMsgAD ad = true) :
    MuOK P (encOnceMuQ i ad pt) (fun _ => True) := by
  refine ⟨?_, fun _ _ => trivial⟩
  simp [encOnceMuQ, primDetImpl, badAdQuery, hg]

theorem muOK_tryForgeMuQ (i : Nat) (ad ct : Bytes) (hg : goodFirstMsgAD ad = true) :
    MuOK P (tryForgeMuQ i ad ct) (fun _ => True) := by
  refine ⟨?_, fun _ _ => trivial⟩
  simp [tryForgeMuQ, primDetImpl, badAdQuery, hg]

theorem muOK_primMuQ (op : PrimQuery) : MuOK P (primMuQ op) (fun _ => True) :=
  muOK_embedPrimMu P _ _ (fun _ _ => trivial)

end MuOK

end SignalPqxdh.Security
