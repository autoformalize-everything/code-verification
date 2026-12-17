/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SendTag -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacD
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHD
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Branch-B `PrfHmac` arm, Joint Disjointness, and `G3.8_send → G4_fn` Hop

Completes the Audit M5 `G3.8_send → G4_fn` authentication hop:

1. **Section 1 (Branch-B `PrfHmac` arm):** Defines `prfHmacBArm` / `prfHmacBExp` (testing the
   truncated 8-byte HMAC tag at MK birth index `j_mk`), proves query bounds (`≤ S.N_recv_tot`
   `prfHmacSpec` queries and `≤ primQueryBudget S b` primitive queries), and proves
   `prob_mkBirth_le_prfHmacBExp_real`.
2. **Section 2 (Joint Disjointness on `G4_joint`):** Defines `runAuthM5JointCounts` recording
   mutually exclusive Branch-A forgery attempts (`cntA`) and Branch-B per-MK-index tag checks
   (`pendB`) with `cntA + pendB.length ≤ S.N_recv_tot`, bounds both ideal-RF tails against
   `runAuthM5JointCounts`, and derives `joint_ideal_rf_tail_le : ≤ (S.N_recv_tot : ℝ) / 2^64`.
3. **Section 3 (Joint `2 * S.N_sess_tot`-arm `prfHmacReductionAuthM5` and `G3.8_send → G4_fn`):**
   Assembles the `2 * S.N_sess_tot`-arm `PrfHmacAdv` (`S.N_sess_tot` Branch-A arms + `S.N_send_tot`
   send-tag arms + `S.N_recv_tot` Branch-B arms), and proves `authM5_hop_G3_8_G4_fn_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Shared expectation-coupling and helper lemmas -/

private theorem evalDist_true_eq_probExpect_hdInd (mx : ProbComp Bool) :
    𝒟[mx] {true} = probExpect mx hdInd := by
  conv_lhs => rw [← bind_pure mx]
  rw [evalDist_bind_true_eq_probExpect_m5]
  congr 1; funext b; cases b <;> simp [hdInd]

/-- One-sided expectation coupling for `ℝ≥0∞`-valued observables. -/
private def CplExp {α β : Type} (R : α → β → Prop) (mx : ProbComp α) (my : ProbComp β) : Prop :=
  ∀ (fL : α → ℝ≥0∞) (fR : β → ℝ≥0∞), (∀ a b, R a b → fL a ≤ fR b) →
    probExpect mx fL ≤ probExpect my fR

private theorem CplExp_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    CplExp R (pure a) (pure b) := fun _ _ hF => by simpa only [probExpect_pure] using hF a b h

private theorem CplExp_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {mx : ProbComp α} {my : ProbComp β} {f : α → ProbComp γ} {g : β → ProbComp δ}
    (h : CplExp R mx my) (hfg : ∀ a b, R a b → CplExp S (f a) (g b)) :
    CplExp S (mx >>= f) (my >>= g) := fun fL fR hF => by
  rw [probExpect_bind, probExpect_bind]
  exact h _ _ (fun a b hab => hfg a b hab fL fR hF)

private theorem CplExp_same {α β γ : Type} {R : β → γ → Prop} (mx : ProbComp α)
    {f : α → ProbComp β} {g : α → ProbComp γ}
    (h : ∀ a ∈ support mx, CplExp R (f a) (g a)) : CplExp R (mx >>= f) (mx >>= g) := fun fL fR hF => by
  rw [probExpect_bind, probExpect_bind]
  exact probExpect_mono_of_support mx _ _ (fun a ha => h a ha fL fR hF)

private theorem CplExp_left_const {α β γ : Type} {R : β → γ → Prop} (mx : ProbComp α)
    {f : α → ProbComp β} {my : ProbComp γ}
    (h : ∀ a ∈ support mx, CplExp R (f a) my) : CplExp R (mx >>= f) my := fun fL fR hF => by
  rw [probExpect_bind]
  exact probExpect_const_le_of_support mx _ _ (fun a ha => h a ha fL fR hF)

private theorem CplExp_simulateQ_sendRecv {S : Setup} {σ₁ σ₂ α : Type}
    (impl₁ : QueryImpl (authSpec S) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (authSpec S) (StateT σ₂ ProbComp))
    (I : Nat → Nat → σ₁ → σ₂ → Prop)
    (himpl : ∀ (gq : AuthQuery S) (E D : Nat) (s₁ : σ₁) (s₂ : σ₂), I E D s₁ s₂ →
      (isAuthSendQuery (.inr gq) → 0 < E) → (isAuthRecvQuery (.inr gq) → 0 < D) →
      CplExp (fun p q => p.1 = q.1 ∧
          I (if isAuthSendQuery (.inr gq) then E - 1 else E)
            (if isAuthRecvQuery (.inr gq) then D - 1 else D) p.2 q.2)
        ((impl₁ gq).run s₁) ((impl₂ gq).run s₂))
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ (E D : Nat),
      OracleComp.IsQueryBoundP oa isAuthSendQuery E →
      OracleComp.IsQueryBoundP oa isAuthRecvQuery D →
      ∀ (s₁ : σ₁) (s₂ : σ₂), I E D s₁ s₂ →
        CplExp (fun p q => p.1 = q.1 ∧ ∃ E' D', I E' D' p.2 q.2)
          ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₁ ProbComp) + impl₁) oa).run s₁)
          ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + impl₂) oa).run s₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro E D _ _ s₁ s₂ hs; simp only [simulateQ_pure, StateT.run_pure]; exact CplExp_pure ⟨rfl, E, D, hs⟩
  | query_bind t mx ih =>
    intro E D hE hD s₁ s₂ hs
    rw [isQueryBoundP_query_bind_iff] at hE hD
    rcases t with uq | gq
    · simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte] at hE hD
      rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5]
      exact CplExp_same ($ᵗ Fin (uq + 1)) fun u _ => ih u E D (hE.2 u) (hD.2 u) s₁ s₂ hs
    · have hSendPos : isAuthSendQuery (.inr gq) → 0 < E := fun h => hE.1.elim (fun hn => False.elim (hn h)) id
      have hRecvPos : isAuthRecvQuery (.inr gq) → 0 < D := fun h => hD.1.elim (fun hn => False.elim (hn h)) id
      rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5]
      refine CplExp_bind (himpl gq E D s₁ s₂ hs hSendPos hRecvPos) ?_
      rintro ⟨u₁, s₁'⟩ ⟨u₂, s₂'⟩ ⟨h1, h2⟩; dsimp only at h1 h2; subst h1
      exact ih u₁ (if isAuthSendQuery (.inr gq) then E - 1 else E)
        (if isAuthRecvQuery (.inr gq) then D - 1 else D) (hE.2 u₁) (hD.2 u₁) s₁' s₂' h2

private theorem aeadDec_isSome_imp_macTag_eq (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad ct : Bytes) (h : (P.aeadDec mk ad ct).isSome = true) :
    24 ≤ ct.length ∧
      (etmTag ct == (hmacSha256Ref P mk.macKey (aeadMacInput ad (etmBody ct))).take 8) = true := by
  have hLen := ha_dec_length P hWF mk ad ct h
  refine ⟨hLen, ?_⟩
  rw [hWF.aeadDec_eq_ref] at h; unfold aes256CbcHmacDecRef at h
  simp only [ge_iff_le, hLen, ↓reduceIte] at h
  split_ifs at h with hTag
  · exact beq_iff_eq.mpr (by simpa [etmTag, etmBody] using hTag)
  · simp at h

private abbrev cacheAuthAdvKeysHyb {S : Setup} (P : Primitives) (h : AuthHybridState S) :
    AuthHybridState S :=
  { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }

private theorem hdEps_ne_top : hdEps ≠ ⊤ := by
  unfold hdEps; exact ENNReal.inv_ne_top.mpr (by norm_num)

/-! ## Section 1: Branch-B `PrfHmac` arm (`prfHmacBArm`, `prfHmacBExp`) -/

/-- State for the Branch-B per-MK-birth `PrfHmac` arm. -/
structure AuthM5PrfBState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornMkKeys    : List (MkKey S) := []
  targetMkKey?  : Option (MkKey S) := none
  forgedMk      : Bool := false

@[expose] def AuthM5PrfBState.empty (S : Setup) (secb : Bool) : AuthM5PrfBState S :=
  { mst := AuthM5State.empty S secb }

/-- Tests the truncated 8-byte HMAC tag via `prfHmacEvalQ` when visiting MK birth index `j_mk`. -/
@[expose] def evalMkBirthTagChal {S : Setup} (j_mk : Nat)
    (bornMkKeys : List (MkKey S)) (targetMkKey? : Option (MkKey S))
    (mkKey : MkKey S) (ad aeadCt : Bytes) :
    OracleComp PrfHmacSimSpec (List (MkKey S) × Option (MkKey S) × Bool) :=
  if bornMkKeys.contains mkKey then
    if targetMkKey? == some mkKey then
      if 24 ≤ aeadCt.length then
        prfHmacEvalQ (aeadMacInput ad (etmBody aeadCt)) >>= fun tag =>
        pure (bornMkKeys, targetMkKey?, etmTag aeadCt == tag.take 8)
      else
        pure (bornMkKeys, targetMkKey?, false)
    else
      pure (bornMkKeys, targetMkKey?, false)
  else
    let bornMk' := mkKey :: bornMkKeys
    if bornMkKeys.length == j_mk then
      if 24 ≤ aeadCt.length then
        prfHmacEvalQ (aeadMacInput ad (etmBody aeadCt)) >>= fun tag =>
        pure (bornMk', some mkKey, etmTag aeadCt == tag.take 8)
      else
        pure (bornMk', some mkKey, false)
    else
      pure (bornMk', targetMkKey?, false)

/-- Receive schedule for `prfHmacBArm` (≤ 1 `prfHmacSpec` query, ≤ 5 primitive queries). -/
@[expose] def evalAuthM5PrfBRecvSchedulePrim {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S) :
    OracleComp PrfHmacSimSpec
      (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) × Option (MkKey S) × Bool) :=
  let mst := bSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      prfHmacUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
      prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bornMk', tk', fMk) =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          bSt.nonB2RootKeys, bornMk', tk', fMk)
  | none =>
    prfHmacUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    prfHmacUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if bSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        prfHmacPrimQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bSt.bornMkKeys, bSt.targetMkKey?, false)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bornMk', tk', fMk) =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, bornMk', tk', fMk)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      embedPrim (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) >>= fun opt =>
      pure ((opt, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        nonB2', bSt.bornMkKeys, bSt.targetMkKey?, false)

/-- Single-query step of `prfHmacBArm S j_mk`. -/
@[expose] def prfHmacBStep (S : Setup) (j_mk : Nat) (q : AuthQuery S)
    (bSt : AuthM5PrfBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5PrfBState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, bSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 bSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p =>
        embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
        pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, bSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 bSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, bSt)
      | some p =>
        embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
        pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, bSt)
    | some p =>
      evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
      embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, bSt)
    | some p =>
      evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
      embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })
  | .roRootQuery rk dh =>
    embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) bSt.mst) >>= fun (resp, mst') =>
    pure (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    embedPrim (stepAuthM5OtherPrim false S q_other bSt.mst) >>= fun (resp, mst') =>
    pure (resp, { bSt with mst := mst' })

/-- Single-MK-birth Branch-B `PrfHmac` arm (`j_mk < S.N_recv_tot`). -/
@[expose] def prfHmacBArm (S : Setup) (j_mk : Nat) (A : AuthAdversary S) :
    OracleComp PrfHmacSimSpec Bool := do
  let secb ← prfHmacUnif ($ᵗ Bool)
  let (_, finalSt) ← runWithChalStepM5 (prfHmacBStep S j_mk) A.run (AuthM5PrfBState.empty S secb)
  return finalSt.forgedMk

/-- `ProbComp` execution of `prfHmacBArm` against `PrfHmac` oracle bit `bit`. -/
@[expose] def prfHmacBExp (bit : Bool) (S : Setup) (P : Primitives) (j_mk : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let k ← sampleBytes32
  let (z, _) ← (simulateQ (prfFullImpl P bit k) (prfHmacBArm S j_mk A)).run []
  return z

/-! ### Query bounds for `prfHmacBArm` -/

private theorem isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_gen {S : Setup} (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (p : PreparedAuthM5Recv S)
    (pred : PrfHmacSimSpec.Domain → Prop) [DecidablePred pred]
    (kPrim kTag kCorr kTot : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (prfHmacUnif u) pred 0)
    (hPrim : ∀ (q : PrimQuery), OracleComp.IsQueryBoundP (prfHmacPrimQ q) pred kPrim)
    (hEval : ∀ x, OracleComp.IsQueryBoundP (prfHmacEvalQ x) pred kTag)
    (hCorr : ∀ drKey rk1 ck1_0, OracleComp.IsQueryBoundP (embedPrim (spec := prfHmacSpec)
        (evalCorruptedTailMuPrim drKey rk1 ck1_0 p)) pred kCorr)
    (hk1 : kPrim + kTag ≤ kTot) (hk2 : kCorr ≤ kTot) :
    OracleComp.IsQueryBoundP (evalAuthM5PrfBRecvSchedulePrim j_mk bSt p) pred kTot := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp PrfHmacSimSpec α) pred n :=
    fun _ _ => (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  have hTag : ∀ (mkKey : MkKey S), OracleComp.IsQueryBoundP
      (evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt) pred kTag := fun _ => by
    unfold evalMkBirthTagChal; split_ifs
    all_goals first | exact hPure _ _ | exact (isQueryBoundP_bind (hEval _) (fun _ _ => hPure _ 0)).mono (by omega)
  unfold evalAuthM5PrfBRecvSchedulePrim
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine isQueryBoundP_bind_le kTot (hUnif _) (fun _ =>
        isQueryBoundP_bind_le kTag (hPrim _) (fun sp? => ?_) (by omega)) (by omega)
      cases sp? with
      | none => exact hPure _ _
      | some _ => exact (isQueryBoundP_bind (hTag _) (fun _ _ => hPure _ 0)).mono (by omega)
    · simp only [↓reduceIte]
      refine isQueryBoundP_bind_le 0 (hPrim _) (fun sp? => ?_) (by omega)
      cases sp? with
      | none => exact hPure _ 0
      | some _ => dsimp only; split_ifs <;> exact hPure _ 0
  | none =>
    dsimp only
    refine isQueryBoundP_bind_le kTot (hUnif _)
      (fun _ => isQueryBoundP_bind_le kTot (hUnif _) (fun _ => ?_) (by omega)) (by omega)
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (isQueryBoundP_bind (hCorr ..) (fun _ _ => hPure _ 0)).mono (by omega)
    · simp only [↓reduceIte]; split_ifs
      · exact hPure _ _
      · refine isQueryBoundP_bind_le kTag (hPrim _) (fun sp? => ?_) (by omega)
        cases sp? with
        | none => exact hPure _ _
        | some _ => exact (isQueryBoundP_bind (hTag _) (fun _ _ => hPure _ 0)).mono (by omega)

private theorem isQueryBoundP_prfHmacBStep_gen {S : Setup} (j_mk : Nat)
    (q : AuthQuery S) (bSt : AuthM5PrfBState S)
    (pred : PrfHmacSimSpec.Domain → Prop) [DecidablePred pred]
    (kPrim kEval : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (prfHmacUnif u) pred 0)
    (hPrim : ∀ op, OracleComp.IsQueryBoundP (prfHmacPrimQ op) pred kPrim)
    (hEval : ∀ x, OracleComp.IsQueryBoundP (prfHmacEvalQ x) pred kEval)
    (hEmb : ∀ {α : Type} (oa : OracleComp PrimBaseSpec α) n,
      PrimBounded oa n → OracleComp.IsQueryBoundP (embedPrim (spec := prfHmacSpec) oa) pred (kPrim * n)) :
    OracleComp.IsQueryBoundP (prfHmacBStep S j_mk q bSt) pred
      (kPrim * (S.N_dh * 26 + 18) + if isAuthRecvQuery (.inr q) then kEval else 0) := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp PrfHmacSimSpec α) pred n :=
    fun _ _ => (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  have hRecvTail : ∀ p? : Option (PreparedAuthM5Recv S), OracleComp.IsQueryBoundP
      ((match p? with
        | none => pure (.noneResp, bSt)
        | some p =>
          evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
          embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, {
            mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
            targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })) :
        OracleComp PrfHmacSimSpec (AuthResponse × AuthM5PrfBState S))
      pred (kPrim * (5 + S.N_dh * 12) + kEval) := fun p? => by
    cases p? with
    | none => exact hPure _ _
    | some p =>
      have hSched := isQueryBoundP_evalAuthM5PrfBRecvSchedulePrim_gen j_mk bSt p pred kPrim kEval (kPrim * 5) (kPrim * 5 + kEval)
        hUnif hPrim hEval (fun _ _ _ => hEmb _ _ (primBounded_evalCorruptedTailMuPrim ..)) (by omega) (by omega)
      exact (isQueryBoundP_bind hSched fun x _ =>
        isQueryBoundP_bind (hEmb _ _ (primBounded_authM5RecvTag_finishPrim false p.tag x.1)) fun _ _ => hPure _ 0).mono
        (by have hM : kPrim * 5 + kPrim * (S.N_dh * 12) = kPrim * (5 + S.N_dh * 12) := by rw [← Nat.mul_add]
            omega)
  unfold prfHmacBStep; cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthRecvQuery, ↓reduceIte, add_zero]; split_ifs
    · exact hPure _ _
    · refine isQueryBoundP_bind_le (kPrim * 5)
        (hEmb _ _ (primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 bSt.mst))
        (fun p? => by
          cases p? with
          | none => exact hPure _ _
          | some p =>
            exact (isQueryBoundP_bind (hEmb _ _ (primBounded_finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys))
              fun _ _ => hPure _ 0).mono (by omega))
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega))
  | recvOPK k j o msg =>
    simp only [isAuthRecvQuery, ↓reduceIte]
    exact isQueryBoundP_bind_le (kPrim * (5 + S.N_dh * 12) + kEval)
      (hEmb _ _ (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst)) hRecvTail
      (by have hM : kPrim * (S.N_dh * 14 + 12) + kPrim * (5 + S.N_dh * 12) ≤ kPrim * (S.N_dh * 26 + 18) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega)
          omega)
  | recvNoOPK k j l msg =>
    simp only [isAuthRecvQuery, ↓reduceIte]
    exact isQueryBoundP_bind_le (kPrim * (5 + S.N_dh * 12) + kEval)
      (hEmb _ _ (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst)) hRecvTail
      (by have hM : kPrim * (S.N_dh * 14 + 12) + kPrim * (5 + S.N_dh * 12) ≤ kPrim * (S.N_dh * 26 + 18) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega)
          omega)
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthRecvQuery, ↓reduceIte, add_zero]
    exact (isQueryBoundP_bind (hEmb _ _ (primBounded_stepAuthM5OtherPrim false S _ bSt.mst))
      fun _ _ => hPure _ 0).mono (by simp only [add_zero]; exact Nat.mul_le_mul_left kPrim (by omega))

theorem isQueryBoundP_prfHmacBArm_right (S : Setup) (b : QueryBudget) (j_mk : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacBArm S j_mk A.1) (fun q => q.isRight = true) S.N_recv_tot := by
  have hStep : ∀ q bSt, OracleComp.IsQueryBoundP (prfHmacBStep S j_mk q bSt)
      (fun q => q.isRight = true) (if isAuthRecvQuery (.inr q) then 1 else 0) := fun q bSt => by
    simpa only [Nat.zero_mul, Nat.zero_add] using
      isQueryBoundP_prfHmacBStep_gen j_mk q bSt _ 0 1
        (fun _ => isQueryBoundP_embedPrim_right _) (fun _ => isQueryBoundP_embedPrim_right _)
        isQueryBoundP_prfHmacEvalQ_right (fun _ _ _ => by simpa only [Nat.zero_mul] using isQueryBoundP_embedPrim_right _)
  unfold prfHmacBArm
  refine isQueryBoundP_bind_le S.N_recv_tot (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
  have hRun := isQueryBoundP_runWithChalStepM5_right_pred (prfHmacBStep S j_mk) isAuthRecvQuery
    (fun q bSt hR => by simpa only [hR, ↓reduceIte] using hStep q bSt)
    (fun q bSt hNR => by simpa only [hNR, ↓reduceIte] using hStep q bSt)
    A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5PrfBState.empty S secb)
  exact (isQueryBoundP_bind hRun (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

theorem isQueryBoundP_prfHmacBArm_prim (S : Setup) (b : QueryBudget) (j_mk : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacBArm S j_mk A.1)
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  have hStep : ∀ q bSt, OracleComp.IsQueryBoundP (prfHmacBStep S j_mk q bSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := fun q bSt => by
    simpa only [Nat.one_mul, ite_self, Nat.add_zero] using
      isQueryBoundP_prfHmacBStep_gen j_mk q bSt _ 1 0
        isQueryBoundP_prfHmacUnif_prim isQueryBoundP_prfHmacPrimQ_prim
        isQueryBoundP_prfHmacEvalQ_prim (fun _ _ h => by simpa only [Nat.one_mul] using isQueryBoundP_embedPrim_prim h)
  unfold prfHmacBArm
  refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim _) (fun secb => ?_) (by omega)
  have hBudget := primQueryBudget_ge_m5 S b
  exact (isQueryBoundP_bind
    (isQueryBoundP_runWithChalStepM5_prim (prfHmacBStep S j_mk) (S.N_dh * 26 + 18) hStep
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5PrfBState.empty S secb))
    (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

/-! ## Section 2: Unified Pure `BWrap` Machine and Generic `prfHmacBStep` Simulation -/

/-- Parameterized pure Branch-B state machine instantiated by `MkBirth` (lazy & eager) and `Joint`. -/
private structure BWrap (S : Setup) (X : Type) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  extra         : X

private def evalBWrapRecv {S : Setup} {X : Type} (P : Primitives)
    (onSameEphDiff : X → X)
    (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (w : BWrap S X) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × X) :=
  let mst := w.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), w.nonB2RootKeys, w.extra)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain), st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            w.nonB2RootKeys, w.extra)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), w.nonB2RootKeys, onSameEphDiff w.extra)
    else
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), w.nonB2RootKeys, w.extra)
      | some (_, spqrSalt?) =>
        onMk p w.extra (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) >>= fun x' =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), w.nonB2RootKeys, x')
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if w.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), w.nonB2RootKeys, w.extra)
      else
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), w.nonB2RootKeys, w.extra)
        | some (_, spqrSalt?) =>
          onMk p w.extra (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes spqrSalt?) >>= fun x' =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), w.nonB2RootKeys, x')
    else
      let nonB2' := drKey.rootKey :: w.nonB2RootKeys
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', w.extra)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
        | none => pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', w.extra)
        | some pt =>
          pure ((some (drKey, rk1, P.chainKdfNext ck1_0, pt), roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', w.extra)

private def bWrapStep {S : Setup} {X : Type} (P : Primitives)
    (onSameEphDiff : X → X)
    (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (q : AuthQuery S) (w : BWrap S X) : ProbComp (AuthResponse × BWrap S X) :=
  let finishRecv (p? : Option (PreparedAuthM5Recv S)) :=
    match p? with
    | none => pure (.noneResp, w)
    | some p =>
      evalBWrapRecv P onSameEphDiff onMk w p >>= fun (schedRes, nonB2', x') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', nonB2RootKeys := nonB2', extra := x' })
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, w)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 w.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, w)
      | some p =>
        finishUnifSendPure P p w.mst w.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { w with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, w)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 w.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, w)
      | some p =>
        finishUnifSendPure P p w.mst w.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { w with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg => finishRecv (prepareAuthM5RecvOPKPure false P k j o msg w.mst)
  | .recvNoOPK k j l msg => finishRecv (prepareAuthM5RecvNoOPKPure false P k j l msg w.mst)
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) w.mst >>= fun (resp, mst') =>
    pure (resp, { w with mst := mst', nonB2RootKeys := rk :: w.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other w.mst >>= fun (resp, mst') =>
    pure (resp, { w with mst := mst' })

/-- Generic branch-by-branch relational traversal of `evalBWrapRecv`, parameterized by an extra
    index type `Prm` (use `Unit` for non-parametric relations, `MessageKeys` for eager sampling). -/
private theorem evalBWrapRecv_rel {S : Setup} {Prm X₁ X₂ : Type} (P : Primitives)
    (Rel : (Prm → ProbComp (AuthM5RecvScheduleRes S × List Bytes × X₁)) →
           ProbComp (AuthM5RecvScheduleRes S × List Bytes × X₂) → Prop)
    (hBind : ∀ {α : Type} (mx : ProbComp α)
      (f : α → Prm → ProbComp (AuthM5RecvScheduleRes S × List Bytes × X₁))
      (g : α → ProbComp (AuthM5RecvScheduleRes S × List Bytes × X₂)),
      (∀ a ∈ support mx, Rel (f a) (g a)) → Rel (fun k => mx >>= fun a => f a k) (mx >>= g))
    (onS1 : Prm → X₁ → X₁) (onMk1 : Prm → PreparedAuthM5Recv S → X₁ → MkKey S → ProbComp X₁)
    (onS2 : X₂ → X₂) (onMk2 : PreparedAuthM5Recv S → X₂ → MkKey S → ProbComp X₂)
    (w1 : BWrap S X₁) (w2 : BWrap S X₂) (p : PreparedAuthM5Recv S)
    (hMst : w1.mst = w2.mst) (hNb : w1.nonB2RootKeys = w2.nonB2RootKeys)
    (hKeep : ∀ sr nb, Rel (fun _ => pure (sr, nb, w1.extra)) (pure (sr, nb, w2.extra)))
    (hSameEph : ∀ sr nb, Rel (fun k => pure (sr, nb, onS1 k w1.extra)) (pure (sr, nb, onS2 w2.extra)))
    (hMk : ∀ sr nb mkKey,
      Rel (fun k => onMk1 k p w1.extra mkKey >>= fun x' => pure (sr, nb, x'))
          (onMk2 p w2.extra mkKey >>= fun x' => pure (sr, nb, x'))) :
    Rel (fun k => evalBWrapRecv P (onS1 k) (onMk1 k) w1 p) (evalBWrapRecv P onS2 onMk2 w2 p) := by
  unfold evalBWrapRecv; rw [hMst, hNb]; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine hBind _ _ _ fun _ _ => ?_
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => exact hKeep .. | some _ => exact hMk ..
    · simp only [↓reduceIte]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => exact hKeep ..
      | some _ =>
        dsimp only; split_ifs
        · exact hKeep ..
        · exact hSameEph ..
  | none =>
    refine hBind _ _ _ fun ⟨drKey, _⟩ _ => hBind _ _ _ fun _ _ => ?_
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => exact hKeep ..
      | some _ => dsimp only; cases P.aeadDec _ _ _ <;> exact hKeep ..
    · simp only [↓reduceIte]; cases w2.nonB2RootKeys.contains drKey.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => exact hKeep .. | some _ => exact hMk ..
      · simp only [↓reduceIte]; exact hKeep ..

/-- Generic extra-component support invariant for `bWrapStep`. -/
private theorem bWrapStep_extra_support {S : Setup} {X : Type} (P : Primitives)
    (onSameEphDiff : X → X) (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (PKeep : X → Prop) (PRecv : X → Prop)
    (q : AuthQuery S) (w : BWrap S X) (hW : PKeep w.extra)
    (hKeep : isAuthRecvQuery (.inr q) → ∀ x, PKeep x → PRecv x)
    (hSameEph : isAuthRecvQuery (.inr q) → ∀ x, PKeep x → PRecv (onSameEphDiff x))
    (hMk : isAuthRecvQuery (.inr q) → ∀ p x mk, PKeep x → ∀ x' ∈ support (onMk p x mk), PRecv x') :
    ∀ y ∈ support (bWrapStep P onSameEphDiff onMk q w),
      if isAuthRecvQuery (.inr q) then PRecv y.2.extra else PKeep y.2.extra := by
  intro y hy
  have hRecv : isAuthRecvQuery (.inr q) → ∀ p, ∀ r ∈ support (evalBWrapRecv P onSameEphDiff onMk w p), PRecv r.2.2 :=
    fun hRq p => evalBWrapRecv_rel (Prm := Unit) P (fun a _ => ∀ r ∈ support (a ()), PRecv r.2.2)
      (fun mx f _ h r hr => by rcases MonadAttach.mem_support_bind.mp hr with ⟨a, ha, hr⟩; exact h a ha r hr)
      (fun _ => onSameEphDiff) (fun _ => onMk) onSameEphDiff onMk w w p rfl rfl
      (fun _ _ r hr => by rw [mem_support_pure_iff] at hr; subst hr; exact hKeep hRq _ hW)
      (fun _ _ r hr => by rw [mem_support_pure_iff] at hr; subst hr; exact hSameEph hRq _ hW)
      (fun _ _ mk r hr => by simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hr; rcases hr with ⟨x', hx', rfl⟩; exact hMk hRq p _ mk hW x' hx')
  unfold bWrapStep at hy; cases q with
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    simp only [isAuthRecvQuery, ↓reduceIte]; dsimp only at hy; split at hy
    · rw [mem_support_pure_iff] at hy; subst hy; exact hKeep trivial _ hW
    · simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩; exact hRecv trivial _ r hr
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [isAuthRecvQuery, ↓reduceIte]; dsimp only at hy; split_ifs at hy
    · rw [mem_support_pure_iff] at hy; subst hy; exact hW
    · rcases MonadAttach.mem_support_bind.mp hy with ⟨p?, _, hy⟩
      cases p? with
      | none => rw [mem_support_pure_iff] at hy; subst hy; exact hW
      | some _ => simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact hW
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthRecvQuery, ↓reduceIte]; dsimp only at hy
    simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hy; rcases hy with ⟨_, _, rfl⟩; exact hW

/-- Generic extra-component commutation for `bWrapStep`. -/
private theorem bWrapStep_map_extra {S : Setup} {X : Type} (P : Primitives)
    (onSameEphDiff : X → X) (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (f : X → X)
    (hSameEph : ∀ x, onSameEphDiff (f x) = f (onSameEphDiff x))
    (hMk : ∀ p x mk, onMk p (f x) mk = f <$> onMk p x mk)
    (q : AuthQuery S) (w : BWrap S X) :
    bWrapStep P onSameEphDiff onMk q { w with extra := f w.extra } =
      (fun y => (y.1, { y.2 with extra := f y.2.extra })) <$> bWrapStep P onSameEphDiff onMk q w := by
  have hRecv : ∀ p, evalBWrapRecv P onSameEphDiff onMk { w with extra := f w.extra } p =
      (fun r => (r.1, r.2.1, f r.2.2)) <$> evalBWrapRecv P onSameEphDiff onMk w p := fun p =>
    evalBWrapRecv_rel (Prm := Unit) P (fun a b => a () = (fun r => (r.1, r.2.1, f r.2.2)) <$> b)
      (fun mx _ _ h => by rw [map_bind]; exact bind_congr_of_support mx _ _ h)
      (fun _ => onSameEphDiff) (fun _ => onMk) onSameEphDiff onMk { w with extra := f w.extra } w p rfl rfl
      (fun _ _ => by simp) (fun _ _ => by simp [hSameEph])
      (fun _ _ _ => by rw [hMk, bind_map_left, map_bind]; exact bind_congr fun _ => by simp)
  unfold bWrapStep; cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only; split_ifs; · simp
    · simp only [map_bind]; exact bind_congr fun p? => by cases p? <;> simp
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    dsimp only; split; · simp
    · rw [hRecv, bind_map_left, map_bind]; exact bind_congr fun _ => by simp
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets => dsimp only; simp

/-- **Unified single-step simulation of `prfHmacBStep` against ANY `bWrapStep`** under ANY
    bind-congruent `ProbComp Bool` relation `Rel` (used for both `bit = true` inequality against
    `MkBirthEager` and `bit = false` equality against `Joint + evalOnlineRf`). -/
private theorem prfHmacBStep_rel_gen {S : Setup} {X : Type}
    (Rel : ProbComp Bool → ProbComp Bool → Prop)
    (hBind : ∀ {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool),
      (∀ x ∈ support mx, Rel (f x) (g x)) → Rel (mx >>= f) (mx >>= g))
    (bit : Bool) (P : Primitives) (j_mk : Nat) (k : Bytes)
    (onSameEphDiff : X → X) (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (gq : AuthQuery S) (bSt : AuthM5PrfBState S) (cache : List (Bytes × Bytes)) (w : BWrap S X)
    (hMst : bSt.mst = cacheAuthAdvKeysM5 P w.mst)
    (hNb : bSt.nonB2RootKeys = w.nonB2RootKeys) (hV : ValidAuthM5 S P w.mst)
    (FL : AuthResponse × AuthM5PrfBState S × List (Bytes × Bytes) → ProbComp Bool)
    (FR : AuthResponse × BWrap S X → ProbComp Bool)
    (hUnch : ∀ r mst' nb', ValidAuthM5 S P mst' →
      Rel (FL (r, ({ bSt with mst := cacheAuthAdvKeysM5 P mst', nonB2RootKeys := nb' }, cache)))
          (FR (r, { w with mst := mst', nonB2RootKeys := nb' })))
    (hSameEph : ∀ r mst', ValidAuthM5 S P mst' →
      Rel (FL (r, ({ bSt with mst := cacheAuthAdvKeysM5 P mst' }, cache)))
          (FR (r, { w with mst := mst', extra := onSameEphDiff w.extra })))
    (hMkTag : ∀ (p : PreparedAuthM5Recv S) (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S),
      ValidAuthM5 S P (p.tag.finishPure false P res).2 →
      p.tag.hstDec.base = w.mst.hyb.base →
      Rel ((simulateQ (prfFullImpl P bit k)
              (evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bm', tk', fMk) =>
               embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res) >>= fun (resp, mst') =>
               pure (resp, {
                 mst := mst', nonB2RootKeys := w.nonB2RootKeys, bornMkKeys := bm',
                 targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
            FL (z.1.1, (z.1.2, z.2)))
          (onMk p w.extra mkKey >>= fun x' =>
            let (resp, mst') := p.tag.finishPure false P res
            FR (resp, { mst := mst', nonB2RootKeys := w.nonB2RootKeys, extra := x' }))) :
    Rel ((simulateQ (prfFullImpl P bit k) (prfHmacBStep S j_mk gq bSt)).run cache >>= fun z =>
          FL (z.1.1, (z.1.2, z.2)))
        (bWrapStep P onSameEphDiff onMk gq w >>= FR) := by
  let simFL (c : OracleComp PrfHmacSimSpec (AuthResponse × AuthM5PrfBState S)) : ProbComp Bool :=
    (simulateQ (prfFullImpl P bit k) c).run cache >>= fun z => FL (z.1.1, (z.1.2, z.2))
  have hSimSpqr : ∀ k0 m c,
      (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ (.spqrInitRecv k0 m))).run c =
        pure (P.spqrInitRecv k0 m, c) :=
    fun k0 m c => sim_prfFull_primQ P bit k (.spqrInitRecv k0 m) (simulateQ_primQ_spqrInitRecv_m5 P k0 m) c
  have hBSelf : { bSt with mst := cacheAuthAdvKeysM5 P w.mst, nonB2RootKeys := w.nonB2RootKeys } = bSt := by
    cases bSt; simp_all
  have hSend : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid)
      (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      Rel (simFL (embedPrim (prepareAuthM5SendPrim false false S sid u bundle m0 m1 bSt.mst) >>= fun p? =>
            match p? with
            | none => pure (.noneResp, bSt)
            | some p =>
              embedPrim (finishUnifSendPrim p bSt.mst bSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
              pure (resp, { bSt with mst := mst', nonB2RootKeys := nonB2' })))
          ((prepareAuthM5SendPure false false P sid u bundle m0 m1 w.mst >>= fun p? =>
            match p? with
            | none => pure (.noneResp, w)
            | some p =>
              finishUnifSendPure P p w.mst w.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
              pure (resp, { w with mst := mst', nonB2RootKeys := nonB2' })) >>= FR) := fun sid hSid u bundle m0 m1 => by
    dsimp only [simFL]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hMst,
      simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (cacheAuthAdvKeysM5 P w.mst)
        (validAuthM5_cacheAuthAdvKeysM5 P w.mst hV) (validAdvKeysPow8_cacheAuthAdvKeysM5 P w.mst),
      prepareAuthM5SendPure_cache, bind_map_left, bind_assoc, bind_assoc]
    refine hBind _ _ _ fun p? hp? => ?_
    cases p? with
    | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; simpa only [hBSelf] using hUnch .noneResp w.mst w.nonB2RootKeys hV
    | some p =>
      obtain ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 w.mst hp?
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, simulateQ_finishUnifSendPrim, hNb,
        finishUnifSendPure_cache, bind_map_left, bind_map_left, bind_assoc, bind_assoc]
      refine hBind _ _ _ fun x hx => ?_
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map]
      exact hUnch x.1 x.2.1 x.2.2 (finishUnifSendPure_valid P p w.mst w.nonB2RootKeys hV (hPSid ▸ hSid) (hPSid ▸ hNotUsed) x hx)
  have hRecv : ∀ (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
      (prepPure : Option (PreparedAuthM5Recv S)),
      simulateQ (primBaseImpl P) prepPrim =
        pure (prepPure.map fun p => { p with hstDec := cacheAuthAdvKeysHyb P p.hstDec, tag := p.tag.mapHst (cacheAuthAdvKeysHyb P) }) →
      (∀ p, prepPure = some p → (∀ res, ValidAuthM5 S P (p.tag.finishPure false P res).2) ∧ p.tag.hstDec.base = w.mst.hyb.base) →
      Rel (simFL (embedPrim prepPrim >>= fun p? =>
            match p? with
            | none => pure (.noneResp, bSt)
            | some p =>
              evalAuthM5PrfBRecvSchedulePrim j_mk bSt p >>= fun (schedRes, nonB2', bornMk', tk', fMk) =>
              embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
              pure (resp,
                { mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
                  targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk })))
          ((match prepPure with
            | none => pure (.noneResp, w)
            | some p =>
              evalBWrapRecv P onSameEphDiff onMk w p >>= fun (schedRes, nonB2', x') =>
              let (resp, mst') := p.tag.finishPure false P schedRes
              pure (resp, { mst := mst', nonB2RootKeys := nonB2', extra := x' })) >>= FR) := fun prepPrim prepPure hSim hInfo => by
    dsimp only [simFL]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hSim, map_pure, pure_bind]
    cases hP : prepPure with
    | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; simpa only [hBSelf] using hUnch .noneResp w.mst w.nonB2RootKeys hV
    | some p =>
      dsimp only [Option.map_some]; obtain ⟨hTagV, hTagBase⟩ := hInfo p hP
      have hTagLen := authM5RecvTag_mapHst_lengths_m5 (cacheAuthAdvKeysHyb P) (fun _ => ⟨rfl, rfl, rfl⟩) p.tag hTagBase hV
      have hFinKeep : ∀ (res : AuthM5RecvScheduleRes S) (nb : List Bytes) (diff : Bool),
          (diff = true → nb = w.nonB2RootKeys) →
          Rel ((simulateQ (prfFullImpl P bit k) (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res))).run cache >>= fun x =>
                FL (x.1.1, ({ bSt with mst := x.1.2, nonB2RootKeys := nb, forgedMk := bSt.forgedMk || false }, x.2)))
              (FR ((p.tag.finishPure false P res).1,
                { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := nb,
                  extra := if diff then onSameEphDiff w.extra else w.extra })) := fun res nb diff hDiff => by
        rw [sim_prfFull_embedPrim,
          simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
          authM5RecvTag_finishPure_cache false P p.tag res, map_pure, pure_bind, Bool.or_false]
        cases diff
        · exact hUnch (p.tag.finishPure false P res).1 (p.tag.finishPure false P res).2 nb (hTagV res)
        · rw [hDiff rfl]; simp only [↓reduceIte]; have hS := hSameEph (p.tag.finishPure false P res).1 (p.tag.finishPure false P res).2 (hTagV res); rwa [hNb] at hS
      unfold evalAuthM5PrfBRecvSchedulePrim evalBWrapRecv; dsimp only [cacheAuthAdvKeysHyb]
      rw [hMst, hNb, show (cacheAuthAdvKeysM5 P w.mst).idealRootCache = w.mst.idealRootCache from rfl,
        show (cacheAuthAdvKeysM5 P w.mst).mkSaltCache = w.mst.mkSaltCache from rfl]
      cases p.matchedSess? with
      | some s =>
        dsimp only; cases p.sameEph
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
          refine hBind _ _ _ fun x _ => ?_; rw [hSimSpqr, pure_bind]
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ false (by simp)
          | some sp =>
            simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc] using
              hMkTag p (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache, x.2, w.mst.mkSaltCache)
                (.inl (s.sid, p.dhRatchet), effectiveHkdfSaltBytes sp.2) (hTagV _) hTagBase
        · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]; rw [hSimSpqr, pure_bind]
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ false (by simp)
          | some _ =>
            dsimp only; split_ifs
            · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ false (by simp)
            · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ true (fun _ => rfl)
      | none =>
        simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
        refine hBind _ _ _ fun ⟨drKey, roCache'⟩ _ => hBind _ _ _ fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
        cases p.isUncorruptedHonestSender
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, simulateQ_evalCorruptedTailMuPrim, map_pure, pure_bind]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep (none, roCache', rootRoCache', w.mst.idealRootCache, w.mst.mkSaltCache) (drKey.rootKey :: w.nonB2RootKeys) false (by simp)
          | some sp =>
            dsimp only; cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) sp.2) p.ad p.msg.aeadCt <;> (
              simp only [simulateQ_pure, StateT.run_pure, pure_bind]
              exact hFinKeep (_, roCache', rootRoCache', w.mst.idealRootCache, w.mst.mkSaltCache) (drKey.rootKey :: w.nonB2RootKeys) false (by simp))
        · simp only [↓reduceIte]; cases w.nonB2RootKeys.contains drKey.rootKey
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]; rw [hSimSpqr, pure_bind]
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ false (by simp)
            | some sp =>
              simpa only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc] using
                hMkTag p (none, roCache', rootRoCache', w.mst.idealRootCache, w.mst.mkSaltCache)
                  (.inr (drKey.rootKey, p.dhRatchet), effectiveHkdfSaltBytes sp.2) (hTagV _) hTagBase
          · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinKeep _ _ false (by simp)
  have hOther : ∀ (q : AuthQuery S) (nbB nbW : List Bytes),
      ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) → nbB = nbW →
      Rel (simFL (embedPrim (stepAuthM5OtherPrim false S q bSt.mst) >>= fun (resp, mst') =>
            pure (resp, { bSt with mst := mst', nonB2RootKeys := nbB })))
          ((authM5Step .g4_fn false S P q w.mst >>= fun (resp, mst') =>
            pure (resp, { w with mst := mst', nonB2RootKeys := nbW })) >>= FR) := fun q nbB nbW hOth hNbEq => by
    dsimp only [simFL]
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hMst,
      simulateQ_stepAuthM5OtherPrim false P .g4_fn q w.mst hOth, bind_map_left, bind_map_left, bind_assoc, bind_assoc]
    refine hBind _ _ _ fun x hx => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, Prod.map, hNbEq]
    exact hUnch x.1 x.2 nbW (authM5Step_other_preserves_valid .g4_fn false P q w.mst hOth hV x hx)
  unfold prfHmacBStep bWrapStep; cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; simpa only [hBSelf] using hUnch .noneResp w.mst w.nonB2RootKeys hV
    · refine hSend _ ?_ u bundle m0 m1; trivial
  | recvOPK k0 j ol msg | recvNoOPK k0 j ol msg =>
    refine hRecv _ _ (by
      first
      | rw [hMst, simulateQ_prepareAuthM5RecvOPKPrim false S P k0 j ol msg (cacheAuthAdvKeysM5 P w.mst)
          (validAuthM5_cacheAuthAdvKeysM5 P w.mst hV) (validAdvKeysPow8_cacheAuthAdvKeysM5 P w.mst), prepareAuthM5RecvOPKPure_cache]
      | rw [hMst, simulateQ_prepareAuthM5RecvNoOPKPrim false S P k0 j ol msg (cacheAuthAdvKeysM5 P w.mst)
          (validAuthM5_cacheAuthAdvKeysM5 P w.mst hV) (validAdvKeysPow8_cacheAuthAdvKeysM5 P w.mst), prepareAuthM5RecvNoOPKPure_cache]) fun p hp => by
      first
      | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k0 j ol msg w.mst hV hp
          ⟨fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (hT ▸ hVP),
           (prepareAuthM5RecvOPKPure_fields_m5 false P k0 j ol msg w.mst hp).tagBase⟩
      | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k0 j ol msg w.mst hV hp
          ⟨fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (hT ▸ hVP),
           (prepareAuthM5RecvNoOPKPure_fields_m5 false P k0 j ol msg w.mst hp).tagBase⟩
  | roRootQuery rk dh =>
    exact hOther (.roRootQuery rk dh) (rk :: bSt.nonB2RootKeys) (rk :: w.nonB2RootKeys)
      ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ (by rw [hNb])
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
    exact hOther _ bSt.nonB2RootKeys w.nonB2RootKeys ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hNb

/-- Whole-arm simulation relation lifting `prfHmacBStep_rel_gen` over `prfHmacBArm` against `bWrapStep`. -/
private theorem prfHmacBArm_sim_rel_gen {S : Setup} {X : Type}
    (Rel : ProbComp Bool → ProbComp Bool → Prop)
    (hBind : ∀ {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool),
      (∀ x ∈ support mx, Rel (f x) (g x)) → Rel (mx >>= f) (mx >>= g))
    (bit : Bool) (P : Primitives) (j_mk : Nat) (k : Bytes)
    (onSameEphDiff : X → X) (onMk : PreparedAuthM5Recv S → X → MkKey S → ProbComp X)
    (Inv : AuthM5PrfBState S → BWrap S X → Prop)
    (obs : AuthM5PrfBState S → List (Bytes × Bytes) → BWrap S X → ProbComp Bool)
    (hPure : ∀ bSt cache w, Inv bSt w → Rel (pure bSt.forgedMk) (obs bSt cache w))
    (hInvMst : ∀ bSt w, Inv bSt w →
      bSt.mst = cacheAuthAdvKeysM5 P w.mst ∧ bSt.nonB2RootKeys = w.nonB2RootKeys ∧ ValidAuthM5 S P w.mst)
    (hUnch : ∀ bSt cache w mst' nb', Inv bSt w → ValidAuthM5 S P mst' →
      Inv { bSt with mst := cacheAuthAdvKeysM5 P mst', nonB2RootKeys := nb' } { w with mst := mst', nonB2RootKeys := nb' } ∧
      ∀ wF, obs { bSt with mst := cacheAuthAdvKeysM5 P mst', nonB2RootKeys := nb' } cache wF = obs bSt cache wF)
    (hSameEph : ∀ bSt cache w mst', Inv bSt w → ValidAuthM5 S P mst' →
      Inv { bSt with mst := cacheAuthAdvKeysM5 P mst' } { w with mst := mst', extra := onSameEphDiff w.extra } ∧
      ∀ wF, obs { bSt with mst := cacheAuthAdvKeysM5 P mst' } cache wF = obs bSt cache wF)
    (hMk : ∀ {α : Type} (bSt : AuthM5PrfBState S) (cache : List (Bytes × Bytes)) (w : BWrap S X),
      Inv bSt w →
      ∀ (p : PreparedAuthM5Recv S) (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S),
        ValidAuthM5 S P (p.tag.finishPure false P res).2 → p.tag.hstDec.base = w.mst.hyb.base →
        ∀ (cont : AuthResponse → OracleComp (unifSpec + authSpec S) α),
        let fullB := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) +
          fun gq => StateT.mk fun s => (simulateQ (prfFullImpl P bit k) (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z => pure (z.1.1, (z.1.2, z.2))
        let fullW := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S X) ProbComp) +
          fun gq => StateT.mk (bWrapStep P onSameEphDiff onMk gq)
        (∀ r bSt' cache' w', Inv bSt' w' →
          Rel ((simulateQ fullB (cont r)).run (bSt', cache') >>= fun x => pure x.2.1.forgedMk)
              ((simulateQ fullW (cont r)).run w' >>= fun y => obs bSt' cache' y.2)) →
        Rel ((simulateQ (prfFullImpl P bit k)
              (evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt >>= fun (bm', tk', fMk) =>
               embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res) >>= fun (resp, mst') =>
               pure (resp,
                 { mst := mst', nonB2RootKeys := w.nonB2RootKeys, bornMkKeys := bm',
                   targetMkKey? := tk', forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
              (simulateQ fullB (cont z.1.1)).run (z.1.2, z.2) >>= fun x => pure x.2.1.forgedMk)
            (onMk p w.extra mkKey >>= fun x' =>
              let (resp, mst') := p.tag.finishPure false P res
              (simulateQ fullW (cont resp)).run { mst := mst', nonB2RootKeys := w.nonB2RootKeys, extra := x' } >>= fun y =>
                obs bSt cache y.2))
    (A : AuthAdversary S) (x0 : X)
    (hInit : ∀ secb, Inv (AuthM5PrfBState.empty S secb) { mst := AuthM5State.empty S secb, extra := x0 }) :
    Rel ((simulateQ (prfFullImpl P bit k) (prfHmacBArm S j_mk A)).run [] >>= fun z => pure z.1)
        (($ᵗ Bool) >>= fun secb =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S X) ProbComp) +
            fun gq => StateT.mk (bWrapStep P onSameEphDiff onMk gq)) A.run).run
            { mst := AuthM5State.empty S secb, extra := x0 } >>= fun y =>
              obs (AuthM5PrfBState.empty S secb) [] y.2) := by
  unfold prfHmacBArm; rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
  refine hBind ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [simulateQ_bind, StateT.run_bind, prfFullImpl,
    simulateQ_runWithChalStepM5 P (prfEvalImpl P bit k) (prfHmacBStep S j_mk) A.run (AuthM5PrfBState.empty S secb) []]
  simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  let bImpl : QueryImpl (authSpec S) (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) :=
    fun gq => StateT.mk fun s =>
      (simulateQ (prfFullImpl P bit k) (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z => pure (z.1.1, (z.1.2, z.2))
  let wImpl : QueryImpl (authSpec S) (StateT (BWrap S X) ProbComp) :=
    fun gq => StateT.mk (bWrapStep P onSameEphDiff onMk gq)
  let fullB := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) + bImpl
  let fullW := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S X) ProbComp) + wImpl
  have hMain : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (bSt : AuthM5PrfBState S) (cache : List (Bytes × Bytes)) (w : BWrap S X), Inv bSt w →
      Rel ((simulateQ fullB oa).run (bSt, cache) >>= fun x => pure x.2.1.forgedMk)
          ((simulateQ fullW oa).run w >>= fun y => obs bSt cache y.2) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro bSt cache w hI; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hPure bSt cache w hI
    | query_bind t mx ih =>
      intro bSt cache w hI; rcases t with uq | gq
      · dsimp only [fullB, fullW]
        rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5, bind_assoc, bind_assoc]
        exact hBind _ _ _ fun u _ => ih u bSt cache w hI
      · dsimp only [fullB, fullW]
        rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5]
        dsimp only [bImpl, wImpl, StateT.run_mk]; simp only [bind_assoc, pure_bind]
        obtain ⟨hM, hNb, hV⟩ := hInvMst bSt w hI
        exact prfHmacBStep_rel_gen Rel hBind bit P j_mk k onSameEphDiff onMk gq bSt cache w hM hNb hV
          (fun z => (simulateQ fullB (mx z.1)).run z.2 >>= fun x => pure x.2.1.forgedMk)
          (fun z => (simulateQ fullW (mx z.1)).run z.2 >>= fun y => obs bSt cache y.2)
          (fun r mst' nb' hV' =>
            let ⟨hI', hO⟩ := hUnch bSt cache w mst' nb' hI hV'
            by simpa only [hO] using ih r _ cache _ hI')
          (fun r mst' hV' =>
            let ⟨hI', hO⟩ := hSameEph bSt cache w mst' hI hV'
            by simpa only [hO] using ih r _ cache _ hI')
          (fun p res mkKey hV' hTB => hMk bSt cache w hI p res mkKey hV' hTB mx ih)
  exact hMain A.run (AuthM5PrfBState.empty S secb) [] { mst := AuthM5State.empty S secb, extra := x0 } (hInit secb)

/-! ### Section 2a: Real-branch domination `prob_mkBirth_le_prfHmacBExp_real` -/

private structure MkBirthX (S : Setup) where
  bornMkKeys   : List (MkKey S) := []
  targetMkKey? : Option (MkKey S) := none
  targetMk?    : Option MessageKeys := none
  forgedMk     : Bool := false

private def mkBirthOnMk {S : Setup} (P : Primitives) (j_mk : Nat) (mk0? : Option MessageKeys)
    (p : PreparedAuthM5Recv S) (x : MkBirthX S) (mkKey : MkKey S) : ProbComp (MkBirthX S) :=
  if x.bornMkKeys.contains mkKey then
    if x.targetMkKey? == some mkKey then
      let fMk := match x.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
      pure { x with forgedMk := x.forgedMk || fMk }
    else pure x
  else
    let bornMk' := mkKey :: x.bornMkKeys
    if x.bornMkKeys.length == j_mk then
      (match mk0? with | some mk0 => pure mk0 | none => sampleMessageKeys80) >>= fun mk0 =>
      pure {
        bornMkKeys := bornMk', targetMkKey? := some mkKey, targetMk? := some mk0,
        forgedMk := x.forgedMk || (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome }
    else pure { x with bornMkKeys := bornMk' }

private def mkBirthToWrap {S : Setup} (m : AuthM5MkBirthState S) : BWrap S (MkBirthX S) :=
  { mst := m.mst, nonB2RootKeys := m.nonB2RootKeys,
    extra := { bornMkKeys := m.bornMkKeys, targetMkKey? := m.targetMkKey?,
               targetMk? := m.targetMk?, forgedMk := m.forgedMk } }

private def mkBirthWrapImpl (S : Setup) (P : Primitives) (j_mk : Nat)
    (mk0? : Option MessageKeys) : QueryImpl (authSpec S) (StateT (BWrap S (MkBirthX S)) ProbComp) :=
  fun q => StateT.mk (bWrapStep P id (mkBirthOnMk P j_mk mk0?) q)

private theorem runAuthM5MkBirth_eq_bWrap (S : Setup) (P : Primitives) (A : AuthAdversary S) (j_mk : Nat) :
    runAuthM5MkBirth S P A j_mk =
      (($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S (MkBirthX S)) ProbComp) +
          mkBirthWrapImpl S P j_mk none) A.run).run
            { mst := AuthM5State.empty S secb, extra := {} } >>= fun x => pure x.2.extra.forgedMk) := by
  unfold runAuthM5MkBirth; refine bind_congr fun secb => ?_
  have hStep : ∀ (gq : AuthQuery S) (m : AuthM5MkBirthState S),
      bWrapStep P id (mkBirthOnMk P j_mk none) gq (mkBirthToWrap m) =
        Prod.map id mkBirthToWrap <$> authM5MkBirthStep S P j_mk gq m := fun gq m => by
    have hRecv : ∀ p, (evalBWrapRecv P id (mkBirthOnMk P j_mk none) (mkBirthToWrap m) p >>= fun (sr, nb, x') =>
        let (r, mst') := p.tag.finishPure false P sr
        pure (r, { mst := mst', nonB2RootKeys := nb, extra := x' })) =
        Prod.map id mkBirthToWrap <$> (evalAuthM5MkBirthRecvSchedule P j_mk m p >>= fun (sr, nb, bm, tk, mk, f) =>
          let (r, mst') := p.tag.finishPure false P sr
          pure (r, {
            mst := mst', nonB2RootKeys := nb, bornMkKeys := bm, targetMkKey? := tk,
            targetMk? := mk, forgedMk := m.forgedMk || f })) := fun p => by
      have hMkEq : ∀ (res : AuthM5RecvScheduleRes S) (mkKey : MkKey S) (fHit : Bool),
          (fHit = match m.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false) →
          (mkBirthOnMk P j_mk none p (mkBirthToWrap m).extra mkKey >>= fun x' =>
            pure ((p.tag.finishPure false P res).1, {
              mst := (p.tag.finishPure false P res).2,
              nonB2RootKeys := m.nonB2RootKeys, extra := x' })) =
          Prod.map id mkBirthToWrap <$> ((if m.bornMkKeys.contains mkKey then
              if m.targetMkKey? == some mkKey then
                pure (res, m.nonB2RootKeys, m.bornMkKeys, m.targetMkKey?, m.targetMk?, fHit)
              else pure (res, m.nonB2RootKeys, m.bornMkKeys, m.targetMkKey?, m.targetMk?, false)
            else if m.bornMkKeys.length == j_mk then
              sampleMessageKeys80 >>= fun mk0 =>
              pure (res, m.nonB2RootKeys, mkKey :: m.bornMkKeys, some mkKey, some mk0, (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome)
            else pure (res, m.nonB2RootKeys, mkKey :: m.bornMkKeys, m.targetMkKey?, m.targetMk?, false)) >>=
            fun (sr, nb, bm, tk, mk, f) =>
              pure ((p.tag.finishPure false P sr).1, {
                mst := (p.tag.finishPure false P sr).2,
                nonB2RootKeys := nb, bornMkKeys := bm, targetMkKey? := tk, targetMk? := mk, forgedMk := m.forgedMk || f })) := fun res mkKey fHit hf => by
        subst hf; unfold mkBirthOnMk mkBirthToWrap; dsimp only
        cases m.bornMkKeys.contains mkKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (m.bornMkKeys.length == j_mk) <;> simp [Bool.or_false]
        · simp only [↓reduceIte]
          cases (m.targetMkKey? == some mkKey) <;> simp [Bool.or_false]
      unfold evalBWrapRecv evalAuthM5MkBirthRecvSchedule; dsimp only [mkBirthToWrap]
      cases p.matchedSess? with
      | some s =>
        dsimp only; cases p.sameEph
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [bind_assoc, bind_assoc, map_bind]
          refine bind_congr fun _ => ?_
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp [Bool.or_false, mkBirthToWrap]
          | some _ => dsimp only; simpa only [mkBirthToWrap, bind_assoc, pure_bind] using hMkEq _ _ _ (by cases m.targetMk? <;> rfl)
        · simp only [↓reduceIte]
          cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp [Bool.or_false, mkBirthToWrap]
          | some _ => dsimp only; split_ifs <;> simp [Bool.or_false, mkBirthToWrap]
      | none =>
        rw [bind_assoc, bind_assoc, map_bind]
        refine bind_congr fun ⟨drKey, _⟩ => ?_
        rw [bind_assoc, bind_assoc, map_bind]
        refine bind_congr fun _ => ?_
        cases p.isUncorruptedHonestSender
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp [Bool.or_false, mkBirthToWrap]
          | some _ => dsimp only; cases P.aeadDec _ _ _ <;> simp [Bool.or_false, mkBirthToWrap]
        · simp only [↓reduceIte]
          by_cases hC : m.nonB2RootKeys.contains drKey.rootKey = true
          · simp only [hC, ↓reduceIte]; simp [Bool.or_false, mkBirthToWrap]
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
            | none => simp [Bool.or_false, mkBirthToWrap]
            | some _ => dsimp only; simpa only [mkBirthToWrap, bind_assoc, pure_bind] using hMkEq _ _ _ (by cases m.targetMk? <;> rfl)
    unfold bWrapStep authM5MkBirthStep; cases gq with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only [mkBirthToWrap]; split_ifs; · simp [mkBirthToWrap]
      · simp only [map_bind]; exact bind_congr fun p? => by cases p? <;> simp [mkBirthToWrap]
    | recvOPK k j ol msg | recvNoOPK k j ol msg =>
      dsimp only [mkBirthToWrap]
      first
      | cases prepareAuthM5RecvOPKPure false P k j ol msg m.mst with
        | none => simp [mkBirthToWrap]
        | some p => exact hRecv p
      | cases prepareAuthM5RecvNoOPKPure false P k j ol msg m.mst with
        | none => simp [mkBirthToWrap]
        | some p => exact hRecv p
    | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | revealDhSecrets => dsimp only [mkBirthToWrap]; simp [mkBirthToWrap]
  exact (simulateQ_proj_inv_obs_m5 (proj := mkBirthToWrap) (Inv := fun _ => True)
    (impl1 := fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
    (impl2 := mkBirthWrapImpl S P j_mk none)
    (fun gq st _ => ⟨by simp only [mkBirthWrapImpl, StateT.run_mk]; exact hStep gq st, fun _ _ => trivial⟩)
    A.run (AuthM5MkBirthState.empty S secb) trivial
    (fun x => pure x.2.forgedMk) (fun x => pure x.2.extra.forgedMk) (fun _ _ => rfl)).symm

private theorem evalDist_mkBirth_eq_eager (S : Setup) (P : Primitives) (A : AuthAdversary S) (j_mk : Nat) :
    𝒟[runAuthM5MkBirth S P A j_mk] =
      𝒟[sampleMessageKeys80 >>= fun mk0 => ($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S (MkBirthX S)) ProbComp) +
          mkBirthWrapImpl S P j_mk (some mk0)) A.run).run
            { mst := AuthM5State.empty S secb, extra := {} } >>= fun x => pure x.2.extra.forgedMk] := by
  rw [runAuthM5MkBirth_eq_bWrap, OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  symm
  refine (evalDist_defer_once_branch_m5 sampleMessageKeys80
    (fun w : BWrap S (MkBirthX S) => decide (j_mk < w.extra.bornMkKeys.length)) (fun _ => True)
    (fun mk0 => mkBirthWrapImpl S P j_mk (some mk0))
    (mkBirthWrapImpl S P j_mk none) ?_ ?_ A.run
    (fun x => pure x.2.extra.forgedMk)).2 { mst := AuthM5State.empty S secb, extra := {} } trivial (by simp)
  · intro mk0 gq w _ hUsed
    dsimp only [mkBirthWrapImpl, StateT.run_mk]
    have hGt : j_mk < w.extra.bornMkKeys.length := decide_eq_true_eq.mp hUsed
    have hOnMkEq : ∀ p mkKey, mkBirthOnMk P j_mk (some mk0) p w.extra mkKey = mkBirthOnMk P j_mk none p w.extra mkKey := fun p mkKey => by
      unfold mkBirthOnMk; rw [beq_false_of_ne (by omega : w.extra.bornMkKeys.length ≠ j_mk)]
      cases w.extra.bornMkKeys.contains mkKey <;> simp
    refine ⟨?_, fun x hx => ⟨trivial, decide_eq_true_eq.mpr ?_⟩⟩
    · unfold bWrapStep; cases gq with
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only; split; · rfl
        · rename_i p _; congr 1
          exact evalBWrapRecv_rel (Prm := Unit) P (fun a b => a () = b)
            (fun mx _ _ h => bind_congr_of_support mx _ _ h)
            (fun _ => id) (fun _ => mkBirthOnMk P j_mk (some mk0)) id (mkBirthOnMk P j_mk none) w w p rfl rfl
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ mkKey => by rw [hOnMkEq p mkKey])
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    · have hSup := bWrapStep_extra_support P id (mkBirthOnMk P j_mk none)
        (fun x => j_mk < x.bornMkKeys.length) (fun x => j_mk < x.bornMkKeys.length) gq w hGt
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ p x mk hX x' hx' => by
          unfold mkBirthOnMk at hx'; rw [beq_false_of_ne (by omega : x.bornMkKeys.length ≠ j_mk)] at hx'
          cases hC : x.bornMkKeys.contains mk <;> simp only [hC, Bool.false_eq_true, ↓reduceIte] at hx'
          · rw [mem_support_pure_iff] at hx'; subst hx'; simp; omega
          · split_ifs at hx' <;> (rw [mem_support_pure_iff] at hx'; subst hx'; exact hX)) x hx
      split_ifs at hSup <;> exact hSup
  · intro gq w _ hUnused f g hF hT
    dsimp only [mkBirthWrapImpl, StateT.run_mk]
    have hLe : w.extra.bornMkKeys.length ≤ j_mk := Nat.not_lt.mp (of_decide_eq_false hUnused)
    have hOtherArm : ∀ gq', ¬ isAuthRecvQuery (.inr gq') →
        (∀ mk0, bWrapStep P id (mkBirthOnMk P j_mk (some mk0)) gq' w = bWrapStep P id (mkBirthOnMk P j_mk none) gq' w) →
        𝒟[sampleMessageKeys80 >>= fun mk0 => bWrapStep P id (mkBirthOnMk P j_mk (some mk0)) gq' w >>= f mk0] =
        𝒟[bWrapStep P id (mkBirthOnMk P j_mk none) gq' w >>= g] := fun gq' hNR hSame => by
      simp_rw [hSame]; rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => hF x trivial ?_
      have hS := bWrapStep_extra_support P id (mkBirthOnMk P j_mk none)
        (fun e => e.bornMkKeys = w.extra.bornMkKeys) (fun _ => True) gq' w rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) x hx
      simp only [hNR, ↓reduceIte] at hS; rw [hS]; exact hUnused
    cases gq with
    | recvOPK k j o msg | recvNoOPK k j o msg =>
      unfold bWrapStep; dsimp only; split
      · simp only [pure_bind]; exact hF _ trivial hUnused
      · rename_i p _
        let wrap (r : AuthM5RecvScheduleRes S × List Bytes × MkBirthX S) : AuthResponse × BWrap S (MkBirthX S) :=
          let (resp, mst') := p.tag.finishPure false P r.1
          (resp, { mst := mst', nonB2RootKeys := r.2.1, extra := r.2.2 })
        simpa only [bind_assoc, pure_bind] using
          evalBWrapRecv_rel (Prm := MessageKeys) P
            (fun m1 m2 => 𝒟[sampleMessageKeys80 >>= fun mk0 => m1 mk0 >>= fun r => f mk0 (wrap r)] = 𝒟[m2 >>= fun r => g (wrap r)])
            (fun mx _ _ h => by
              simp only [bind_assoc]; rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80]
              exact OracleComp.evalDist_bind_congr_of_support mx _ _ h)
            (fun _ => id) (fun mk0 => mkBirthOnMk P j_mk (some mk0)) id (mkBirthOnMk P j_mk none) w w p rfl rfl
            (fun _ _ => by simp only [pure_bind]; exact hF _ trivial hUnused)
            (fun _ _ => by simp only [pure_bind]; exact hF _ trivial hUnused)
            (fun res nb mkKey => by
              simp only [bind_assoc, pure_bind]; unfold mkBirthOnMk; cases w.extra.bornMkKeys.contains mkKey
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases hLen : (w.extra.bornMkKeys.length == j_mk)
                · have hNe : w.extra.bornMkKeys.length ≠ j_mk := by simpa [beq_iff_eq] using hLen
                  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
                  exact hF _ trivial (decide_eq_false (by dsimp only [wrap]; simp; omega))
                · simp only [↓reduceIte, pure_bind, bind_assoc]
                  refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk0 _ => ?_
                  have hEq := beq_iff_eq.mp hLen
                  exact hT mk0 _ trivial (decide_eq_true_eq.mpr (by dsimp only [wrap]; simp; omega))
              · simp only [↓reduceIte]; cases (w.extra.targetMkKey? == some mkKey) <;>
                  (simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hF _ trivial hUnused))
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | roRootQuery _ _ | initPrin _ | corruptIK _
    | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      exact hOtherArm _ (by simp [isAuthRecvQuery]) (fun _ => rfl)

private structure MkBirthRealRel {S : Setup} (P : Primitives) (mk0 : MessageKeys)
    (bSt : AuthM5PrfBState S) (w : BWrap S (MkBirthX S)) : Prop where
  mst_eq     : bSt.mst = cacheAuthAdvKeysM5 P w.mst
  nonB2_eq   : bSt.nonB2RootKeys = w.nonB2RootKeys
  born_eq    : bSt.bornMkKeys = w.extra.bornMkKeys
  tk_eq      : bSt.targetMkKey? = w.extra.targetMkKey?
  tmk_eq     : w.extra.targetMkKey?.isSome = true → w.extra.targetMk? = some mk0
  forged_imp : w.extra.forgedMk = true → bSt.forgedMk = true
  valid      : ValidAuthM5 S P w.mst

/-- **Branch-B real domination:** For every MK birth index `j_mk`, the AEAD forgery probability in
    `runAuthM5MkBirth` is at most the MAC-tag forgery probability in `prfHmacBExp true`. -/
private theorem prob_mkBirth_le_prfHmacBExp_real (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (A : AuthAdversary S) (j_mk : Nat) :
    (𝒟[runAuthM5MkBirth S P A j_mk] {true}).toReal ≤
      (𝒟[prfHmacBExp true S P j_mk A] {true}).toReal := by
  refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  rw [evalDist_mkBirth_eq_eager S P A j_mk]
  have hRhs : 𝒟[prfHmacBExp true S P j_mk A] =
      𝒟[sampleMessageKeys80 >>= fun mk0 =>
        (simulateQ (prfFullImpl P true mk0.macKey) (prfHmacBArm S j_mk A)).run [] >>= fun z => pure z.1] := by
    unfold prfHmacBExp sampleMessageKeys80; simp only [bind_assoc, pure_bind]
    rw [← OracleComp.evalDist_bind_const sampleBytes32]
    refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
      OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun k _ => ?_
    rw [← OracleComp.evalDist_bind_const (word128ToBytes <$> ($ᵗ BitVec 128))]
  rw [hRhs, evalDist_bind_true_eq_probExpect_m5, evalDist_bind_true_eq_probExpect_m5]
  refine probExpect_mono_of_support sampleMessageKeys80 _ _ fun mk0 _ => ?_
  exact prfHmacBArm_sim_rel_gen (fun p q => 𝒟[q] {true} ≤ 𝒟[p] {true})
    (fun mx _ _ h => by rw [evalDist_bind_true_eq_probExpect_m5, evalDist_bind_true_eq_probExpect_m5]; exact probExpect_mono_of_support mx _ _ h)
    true P j_mk mk0.macKey id (mkBirthOnMk P j_mk (some mk0))
    (MkBirthRealRel P mk0) (fun _ _ w => pure w.extra.forgedMk)
    (fun bSt _ w hR => by cases hf : w.extra.forgedMk with | false => simp | true => simp [hR.forged_imp hf])
    (fun _ _ hR => ⟨hR.mst_eq, hR.nonB2_eq, hR.valid⟩)
    (fun _ _ _ _ _ hR hV' => ⟨⟨rfl, rfl, hR.born_eq, hR.tk_eq, hR.tmk_eq, hR.forged_imp, hV'⟩, fun _ => rfl⟩)
    (fun _ _ _ _ hR hV' => ⟨⟨rfl, hR.nonB2_eq, hR.born_eq, hR.tk_eq, hR.tmk_eq, hR.forged_imp, hV'⟩, fun _ => rfl⟩)
    (fun bSt cache w hR p res mkKey hV' hTagBase mx ih => by
      have hTagLen := authM5RecvTag_mapHst_lengths_m5 (cacheAuthAdvKeysHyb P) (fun _ => ⟨rfl, rfl, rfl⟩) p.tag hTagBase hR.valid
      let finP := p.tag.finishPure false P res
      let fullB : QueryImpl (unifSpec + authSpec S) (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) :=
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5PrfBState S × List (Bytes × Bytes)) ProbComp) +
        fun gq => StateT.mk fun s => (simulateQ (prfFullImpl P true mk0.macKey) (prfHmacBStep S j_mk gq s.1)).run s.2 >>= fun z => pure (z.1.1, (z.1.2, z.2))
      let fullW : QueryImpl (unifSpec + authSpec S) (StateT (BWrap S (MkBirthX S)) ProbComp) :=
        (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (BWrap S (MkBirthX S)) ProbComp) +
        (fun gq : AuthQuery S => StateT.mk (bWrapStep P id (mkBirthOnMk P j_mk (some mk0)) gq))
      let lhsW (bm' tk' mk' f1) := 𝒟[(simulateQ fullW (mx finP.1)).run
        { mst := finP.2, nonB2RootKeys := w.nonB2RootKeys,
          extra := { bornMkKeys := bm', targetMkKey? := tk', targetMk? := mk', forgedMk := w.extra.forgedMk || f1 } } >>=
        fun y => pure y.2.extra.forgedMk] {true}
      have hFin : ∀ bm' tk' mk' f1 f2, (tk'.isSome = true → mk' = some mk0) → (f1 = true → f2 = true) →
          lhsW bm' tk' mk' f1 ≤
          𝒟[(simulateQ (prfFullImpl P true mk0.macKey)
              (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res))).run cache >>= fun x =>
              (simulateQ fullB (mx x.1.1)).run ({
                mst := x.1.2, nonB2RootKeys := w.nonB2RootKeys,
                bornMkKeys := bm', targetMkKey? := tk', forgedMk := bSt.forgedMk || f2 }, x.2) >>= fun x => pure x.2.1.forgedMk] {true} :=
        fun bm' tk' mk' f1 f2 hMk' hImp => by
          rw [sim_prfFull_embedPrim, simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
            authM5RecvTag_finishPure_cache false P p.tag res, map_pure, pure_bind]
          exact ih _ _ cache _ ⟨rfl, rfl, rfl, rfl, hMk', fun hF => by
            simp only [Bool.or_eq_true] at hF ⊢; exact hF.elim (fun h => Or.inl (hR.forged_imp h)) (fun h => Or.inr (hImp h)), hV'⟩
      have hChk : ∀ bm' tk',
          lhsW bm' tk' (some mk0) (P.aeadDec mk0 p.ad p.msg.aeadCt).isSome ≤
          𝒟[(simulateQ (prfFullImpl P true mk0.macKey)
              ((if 24 ≤ p.msg.aeadCt.length then
                  prfHmacEvalQ (aeadMacInput p.ad (etmBody p.msg.aeadCt)) >>= fun tag => pure (bm', tk', etmTag p.msg.aeadCt == tag.take 8)
                else pure (bm', tk', false)) >>= fun (bm1, tk1, fMk) =>
                embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res) >>= fun (resp, mst') =>
                pure (resp,
                  { mst := mst', nonB2RootKeys := w.nonB2RootKeys, bornMkKeys := bm1,
                    targetMkKey? := tk1, forgedMk := bSt.forgedMk || fMk }))).run cache >>= fun z =>
              (simulateQ fullB (mx z.1.1)).run (z.1.2, z.2) >>= fun x => pure x.2.1.forgedMk] {true} := fun bm' tk' => by
        by_cases hLen : 24 ≤ p.msg.aeadCt.length
        · simp only [hLen, ↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfHmac_evalQ_true,
            simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
          exact hFin bm' tk' (some mk0) _ _ (fun _ => rfl) (fun h => (aeadDec_isSome_imp_macTag_eq P hWF mk0 p.ad p.msg.aeadCt h).2)
        · simp only [hLen, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
          exact hFin bm' tk' (some mk0) _ false (fun _ => rfl) (fun h => False.elim (hLen (ha_dec_length P hWF mk0 p.ad p.msg.aeadCt h)))
      rw [evalMkBirthTagChal, mkBirthOnMk, hR.born_eq, hR.tk_eq]
      cases w.extra.bornMkKeys.contains mkKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (w.extra.bornMkKeys.length == j_mk)
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
          simpa only [lhsW, Bool.or_false] using hFin (mkKey :: w.extra.bornMkKeys) w.extra.targetMkKey? w.extra.targetMk? false false hR.tmk_eq id
        · simp only [↓reduceIte, pure_bind]; exact hChk (mkKey :: w.extra.bornMkKeys) (some mkKey)
      · simp only [↓reduceIte]; cases hT : (w.extra.targetMkKey? == some mkKey)
        · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
          simpa only [lhsW, Bool.or_false] using hFin w.extra.bornMkKeys w.extra.targetMkKey? w.extra.targetMk? false false hR.tmk_eq id
        · simp only [↓reduceIte, pure_bind]
          rw [hR.tmk_eq (by simp [beq_iff_eq.mp hT])]; exact hChk w.extra.bornMkKeys w.extra.targetMkKey?)
    A {} fun secb => ⟨rfl, rfl, rfl, rfl, by simp, fun h => by simp at h, validAuthM5_empty S P secb⟩

/-! ## Section 3: Joint Disjointness on `G4_joint` (`runAuthM5JointCounts`) -/

private structure JointX (S : Setup) where
  bornMkKeys : List (MkKey S × Nat) := []
  cntA       : Nat := 0
  pendB      : List (Nat × Bytes × Bytes) := []

private def jointOnSameEphDiff {S : Setup} (x : JointX S) : JointX S :=
  { x with cntA := x.cntA + 1 }

private def jointOnMk {S : Setup} (p : PreparedAuthM5Recv S) (x : JointX S) (mkKey : MkKey S) :
    ProbComp (JointX S) :=
  let (mkIdx, bornMk') := recordKey x.bornMkKeys mkKey
  let pendB' :=
    if 24 ≤ p.msg.aeadCt.length then
      (mkIdx, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: x.pendB
    else x.pendB
  pure { x with bornMkKeys := bornMk', pendB := pendB' }

private abbrev AuthM5JointState (S : Setup) := BWrap S (JointX S)

private abbrev authM5JointStep (S : Setup) (P : Primitives) (q : AuthQuery S) (jSt : AuthM5JointState S) :
    ProbComp (AuthResponse × AuthM5JointState S) :=
  bWrapStep P jointOnSameEphDiff jointOnMk q jSt

private def runAuthM5JointCounts (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (AuthM5JointState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
    (fun q => StateT.mk (authM5JointStep S P q))
  let (_, finalSt) ← (simulateQ impl A.run).run { mst := AuthM5State.empty S secb, extra := {} }
  return finalSt

private theorem sum_countP_eq_length_of_lt (N : Nat) (l : List (Nat × Bytes × Bytes))
    (hLt : ∀ e ∈ l, e.1 < N) :
    ∑ j ∈ Finset.range N, l.countP (fun e => e.1 == j) = l.length := by
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih (fun x hx => hLt x (List.mem_cons_of_mem _ hx))]
    have hOne : ∑ j ∈ Finset.range N, (if (e.1 == j) = true then 1 else 0) = 1 := by
      simp only [beq_iff_eq]; rw [Finset.sum_ite_eq (Finset.range N) e.1 (fun _ => 1)]
      simp [Finset.mem_range.mpr (hLt e List.mem_cons_self)]
    rw [hOne]

private theorem support_runAuthM5JointCounts_budget (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ jSt ∈ support (runAuthM5JointCounts S P A.1),
      jSt.extra.cntA + ∑ j_mk ∈ Finset.range S.N_recv_tot, jSt.extra.pendB.countP (fun e => e.1 == j_mk) ≤ S.N_recv_tot := by
  let Inv : Nat → JointX S → Prop := fun D x =>
    x.cntA + x.pendB.length + D ≤ S.N_recv_tot ∧
    x.bornMkKeys.length + D ≤ S.N_recv_tot ∧
    (∀ p ∈ x.bornMkKeys, p.2 < x.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ x.bornMkKeys → (k2, i2) ∈ x.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ e ∈ x.pendB, e.1 < x.bornMkKeys.length)
  have hStep : ∀ (gq : AuthQuery S) (D : Nat) (jSt : AuthM5JointState S),
      Inv D jSt.extra → (isAuthRecvQuery (.inr gq) → 0 < D) →
      ∀ x ∈ support (authM5JointStep S P gq jSt), Inv (if isAuthRecvQuery (.inr gq) then D - 1 else D) x.2.extra := by
    intro gq D jSt hI hPos x hx
    have hSup := bWrapStep_extra_support P jointOnSameEphDiff jointOnMk (Inv D) (Inv (D - 1)) gq jSt hI
      (fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨by omega, by omega, h3, h4, h5⟩)
      (fun hR _ ⟨h1, h2, h3, h4, h5⟩ => by
        have hD := hPos hR
        exact ⟨by dsimp only [jointOnSameEphDiff]; omega, by dsimp only [jointOnSameEphDiff]; omega, h3, h4, h5⟩)
      (fun hR p x0 mk ⟨h1, h2, h3, h4, h5⟩ x' hx' => by
        unfold jointOnMk at hx'; rw [mem_support_pure_iff] at hx'; subst hx'
        obtain ⟨hIdxLt, hLenOr, hLt', hBij', _, _, _, _, _⟩ := recordKey_spec x0.bornMkKeys mk h3 h4
        have hLenLe : (recordKey x0.bornMkKeys mk).2.length ≤ x0.bornMkKeys.length + 1 := by omega
        have hLenGe : x0.bornMkKeys.length ≤ (recordKey x0.bornMkKeys mk).2.length := by omega
        have hD := hPos hR
        refine ⟨by dsimp only; split_ifs <;> (try simp only [List.length_cons]) <;> omega,
          by dsimp only; omega, hLt', hBij', fun e he => by
            dsimp only at he; split_ifs at he
            · rcases List.mem_cons.mp he with rfl | he'
              · exact hIdxLt
              · exact lt_of_lt_of_le (h5 e he') hLenGe
            · exact lt_of_lt_of_le (h5 e he) hLenGe⟩)
      x hx
    split_ifs at hSup ⊢ <;> exact hSup
  let jImpl : QueryImpl (authSpec S) (StateT (AuthM5JointState S) ProbComp) :=
    fun q => StateT.mk (authM5JointStep S P q)
  have hRun : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (D : Nat),
      OracleComp.IsQueryBoundP oa isAuthRecvQuery D → ∀ jSt, Inv D jSt.extra →
        ∀ z ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
            jImpl) oa).run jSt), ∃ D', Inv D' z.2.extra := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure a => intro D _ jSt hI z hz; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz; subst hz; exact ⟨D, hI⟩
    | query_bind t mx ih =>
      intro D hD jSt hI z hz; rw [isQueryBoundP_query_bind_iff] at hD
      rcases t with uq | gq
      · simp only [isAuthRecvQuery, ↓reduceIte] at hD
        rw [simulateQ_run_query_inl_m5, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨u, _, hz⟩; exact ih u D (hD.2 u) jSt hI z hz
      · have hPos : isAuthRecvQuery (.inr gq) → 0 < D := fun h => hD.1.elim (fun hn => False.elim (hn h)) id
        rw [simulateQ_run_query_inr_m5, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨y, hy, hz⟩
        exact ih y.1 (if isAuthRecvQuery (.inr gq) then D - 1 else D) (hD.2 y.1) y.2 (hStep gq D jSt hI hPos y hy) z hz
  intro jSt hjSt; unfold runAuthM5JointCounts at hjSt
  simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hjSt
  rcases hjSt with ⟨secb, _, z, hz, rfl⟩
  obtain ⟨D', hSum, hBornLen, _, _, hPendLt⟩ := hRun A.1.run S.N_recv_tot A.2.2.2.1
    { mst := AuthM5State.empty S secb, extra := {} } ⟨by simp, by simp, by simp, by simp, by simp⟩ z hz
  rw [sum_countP_eq_length_of_lt S.N_recv_tot z.2.extra.pendB (fun e he => lt_of_lt_of_le (hPendLt e he) (by omega))]
  omega

/-! ### Branch-B ideal-RF tail bound via `evalOnlineRf` and `runAuthM5JointCounts` -/

private def evalOnlineRf : List (Bytes × Bytes) → List (Bytes × Bytes) → ProbComp Bool
  | [], _ => pure false
  | (x, tg) :: rest, cache =>
    match cache.find? (fun p => p.1 == x) with
    | some (_, t) => do let r ← evalOnlineRf rest cache; pure ((tg == t.take 8) || r)
    | none => do let t ← sampleBytes32; let r ← evalOnlineRf rest ((x, t) :: cache); pure ((tg == t.take 8) || r)

private theorem evalOnlineRf_cons_cache (x t : Bytes) :
    ∀ (L : List (Bytes × Bytes)) (c1 c2 : List (Bytes × Bytes)),
      (∀ k, c1.find? (fun p => p.1 == k) = if k == x then some (x, t) else c2.find? (fun p => p.1 == k)) →
      𝒟[evalOnlineRf L c1] =
        𝒟[evalOnlineRf (L.filter (fun e => e.1 != x)) c2 >>= fun r =>
          pure (L.any (fun e => e.1 == x && e.2 == t.take 8) || r)]
  | [], _, _, _ => by simp [evalOnlineRf]
  | (x', tg') :: rest, c1, c2, hC => by
    conv_lhs => unfold evalOnlineRf
    rw [hC x']
    by_cases hx : x' = x
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, List.filter_cons, Bool.false_eq_true, List.any_cons, Bool.true_and]
      rw [evalDist_bind_eq_of_evalDist_eq (evalOnlineRf_cons_cache x' t rest c1 c2 hC), bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support (β := Bool) _ _ _ fun r _ => by simp only [pure_bind, Bool.or_assoc]
    · have hBeqF := beq_false_of_ne hx
      have hBneT : (x' != x) = true := by simp [bne, hBeqF]
      simp only [hBeqF, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hBneT, List.any_cons, Bool.false_and, Bool.false_or]
      cases hF : c2.find? (fun p => p.1 == x') with
      | some p =>
        conv_rhs => unfold evalOnlineRf
        simp only [hF, bind_assoc]
        rw [evalDist_bind_eq_of_evalDist_eq (evalOnlineRf_cons_cache x t rest c1 c2 hC), bind_assoc]
        exact OracleComp.evalDist_bind_congr_of_support (β := Bool) _ _ _ fun r _ => by simp only [pure_bind, Bool.or_left_comm]
      | none =>
        conv_rhs => unfold evalOnlineRf
        simp only [hF, bind_assoc]
        refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t' _ => ?_
        have hC' : ∀ k, ((x', t') :: c1).find? (fun p => p.1 == k) =
            if k == x then some (x, t) else ((x', t') :: c2).find? (fun p => p.1 == k) := fun k => by
          simp only [List.find?_cons]
          by_cases hk : k = x'; · subst hk; simp [hBeqF]
          · simp only [beq_false_of_ne (Ne.symm hk)]; exact hC k
        rw [evalDist_bind_eq_of_evalDist_eq (evalOnlineRf_cons_cache x t rest ((x', t') :: c1) ((x', t') :: c2) hC'), bind_assoc]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => by simp only [pure_bind, Bool.or_left_comm]

private theorem probExpect_any_hit_le (x : Bytes) :
    ∀ L : List (Bytes × Bytes),
      probExpect sampleBytes32 (fun t => hdInd (L.any (fun e => e.1 == x && e.2 == t.take 8))) ≤
        (L.countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps
  | [] => by simp [hdInd]
  | (x', tg') :: rest => by
    have hHead : probExpect sampleBytes32 (fun t => if (x' == x) = true then (if t.take 8 = tg' then 1 else 0) else 0) ≤
        (if (x' == x) = true then 1 else 0) * hdEps := by
      by_cases hc : (x' == x) = true
      · simp only [hc, ↓reduceIte, one_mul]; exact hd_tag_bound tg'
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_mul]; exact le_of_eq (probExpect_const _ 0)
    calc probExpect sampleBytes32 (fun t => hdInd (((x', tg') :: rest).any (fun e => e.1 == x && e.2 == t.take 8)))
        ≤ probExpect sampleBytes32 (fun t =>
            (if (x' == x) = true then (if t.take 8 = tg' then 1 else 0) else 0) +
            hdInd (rest.any (fun e => e.1 == x && e.2 == t.take 8))) := by
          apply hd_probExpect_mono; intro t; simp only [List.any_cons]
          rw [show (tg' == t.take 8) = decide (t.take 8 = tg') by
            by_cases h : t.take 8 = tg'
            · subst h; simp
            · simp [h, Ne.symm h]]
          generalize rest.any (fun e => e.1 == x && e.2 == t.take 8) = c; generalize (x' == x) = a
          by_cases h2 : t.take 8 = tg' <;> cases a <;> cases c <;> simp [hdInd, h2]
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (if (x' == x) = true then 1 else 0) * hdEps + (rest.countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps :=
          add_le_add hHead (probExpect_any_hit_le x rest)
      _ = _ := by simp only [List.countP_cons]; push_cast; split_ifs <;> simp [add_mul, add_comm]

private theorem length_filter_bne_add_countP (x : Bytes) :
    ∀ L : List (Bytes × Bytes), (L.filter (fun e => e.1 != x)).length + L.countP (fun e => e.1 == x) = L.length
  | [] => rfl
  | (x', _) :: rest => by
    have ih := length_filter_bne_add_countP x rest
    simp only [List.filter_cons, List.countP_cons, List.length_cons]
    have hBne : (x' != x) = !(x' == x) := rfl
    cases h : (x' == x) <;>
      (simp only [hBne, h, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.length_cons]; omega)

private theorem prob_evalOnlineRf_le :
    ∀ (n : Nat) (L : List (Bytes × Bytes)), L.length ≤ n → 𝒟[evalOnlineRf L []] {true} ≤ (L.length : ℝ≥0∞) * hdEps
  | 0, [], _ => by simp [evalOnlineRf]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [evalOnlineRf]
  | n + 1, (x, tg) :: rest, hLen => by
    have hRestLen : (rest.filter (fun e => e.1 != x)).length ≤ n := by
      have := List.length_filter_le (fun e : Bytes × Bytes => e.1 != x) rest; simp only [List.length_cons] at hLen; omega
    have hDist : 𝒟[evalOnlineRf ((x, tg) :: rest) []] =
        𝒟[sampleBytes32 >>= fun t => evalOnlineRf (rest.filter (fun e => e.1 != x)) [] >>= fun r =>
            pure ((((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) || r)] := by
      conv_lhs => unfold evalOnlineRf
      simp only [List.find?_nil]
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ => ?_
      have hC := evalOnlineRf_cons_cache x t rest [(x, t)] [] (fun k => by
        simp only [List.find?_cons, List.find?_nil]
        by_cases hk : k = x; · subst hk; simp
        · simp [beq_false_of_ne (Ne.symm hk), beq_false_of_ne hk])
      rw [evalDist_bind_eq_of_evalDist_eq hC, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support (β := Bool) _ _ _ fun r _ => by
        simp only [pure_bind, List.any_cons, beq_self_eq_true, Bool.true_and, Bool.or_assoc]
    rw [hDist, evalDist_true_eq_probExpect_hdInd]; simp only [probExpect_bind, probExpect_pure]
    calc probExpect sampleBytes32 (fun t => probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) [])
            (fun r => hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8) || r)))
        ≤ probExpect sampleBytes32 (fun t =>
            hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) +
            probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) []) hdInd) := by
          apply hd_probExpect_mono; intro t
          calc _ ≤ probExpect (evalOnlineRf (rest.filter (fun e => e.1 != x)) [])
                (fun r => hdInd (((x, tg) :: rest).any (fun e => e.1 == x && e.2 == t.take 8)) + hdInd r) :=
                hd_probExpect_mono _ _ _ (fun r => hdInd_or_le _ _)
            _ = _ := hd_probExpect_const_add _ _ _
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (((x, tg) :: rest).countP (fun e => e.1 == x) : ℝ≥0∞) * hdEps +
            ((rest.filter (fun e => e.1 != x)).length : ℝ≥0∞) * hdEps := by
          rw [probExpect_const]
          exact add_le_add (probExpect_any_hit_le x ((x, tg) :: rest))
            (by rw [← evalDist_true_eq_probExpect_hdInd]; exact prob_evalOnlineRf_le n _ hRestLen)
      _ = (((x, tg) :: rest).length : ℝ≥0∞) * hdEps := by
          rw [← add_mul]; congr 1
          have hCnt := length_filter_bne_add_countP x rest
          simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]; norm_cast; omega

private theorem simulateQ_joint_pendB_append {S : Setup} (P : Primitives) {α : Type}
    (oa : OracleComp (unifSpec + authSpec S) α) (jSt : AuthM5JointState S)
    (l : List (Nat × Bytes × Bytes)) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
      (fun q => StateT.mk (authM5JointStep S P q))
    (simulateQ impl oa).run { jSt with extra := { jSt.extra with pendB := l } } =
      (fun y => (y.1, { y.2 with extra := { y.2.extra with pendB := y.2.extra.pendB ++ l } })) <$>
        (simulateQ impl oa).run { jSt with extra := { jSt.extra with pendB := [] } } := by
  intro impl
  let jImpl : QueryImpl (authSpec S) (StateT (AuthM5JointState S) ProbComp) :=
    fun q => StateT.mk (authM5JointStep S P q)
  have hAppStep : ∀ q (st : AuthM5JointState S) (l' : List (Nat × Bytes × Bytes)),
      authM5JointStep S P q { st with extra := { st.extra with pendB := l' } } =
        (fun y => (y.1, { y.2 with extra := { y.2.extra with pendB := y.2.extra.pendB ++ l' } })) <$>
          authM5JointStep S P q { st with extra := { st.extra with pendB := [] } } := fun q st l' => by
    have hM := bWrapStep_map_extra P jointOnSameEphDiff jointOnMk (fun x : JointX S => { x with pendB := x.pendB ++ l' })
      (fun _ => rfl) (fun p x mk => by unfold jointOnMk; dsimp only; split_ifs <;> simp)
      q { st with extra := { st.extra with pendB := [] } }
    unfold authM5JointStep; simpa only [List.nil_append] using hM
  induction oa using OracleComp.inductionOn generalizing jSt l with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind t mx ih =>
    rcases t with uq | gq
    · change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) + jImpl) _).run _ =
        _ <$> (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) + jImpl) _).run _
      rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5, map_bind]
      exact bind_congr fun u => ih u jSt l
    · change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) + jImpl) _).run _ =
        _ <$> (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) + jImpl) _).run _
      rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5]
      dsimp only [jImpl, StateT.run_mk]; rw [hAppStep, bind_map_left, map_bind]
      refine bind_congr fun y => ?_
      have h1 := ih y.1 y.2 (y.2.extra.pendB ++ l)
      have h2 := ih y.1 y.2 y.2.extra.pendB
      dsimp only at h1 h2; rw [h1, h2]; simp only [Functor.map_map, List.append_assoc]

private structure JointBRel {S : Setup} (P : Primitives) (j_mk : Nat)
    (bSt : AuthM5PrfBState S) (jSt : AuthM5JointState S) : Prop where
  mst_eq   : bSt.mst = cacheAuthAdvKeysM5 P jSt.mst
  nonB2_eq : bSt.nonB2RootKeys = jSt.nonB2RootKeys
  born_eq  : bSt.bornMkKeys = jSt.extra.bornMkKeys.map Prod.fst
  tk_eq    : bSt.targetMkKey? = (jSt.extra.bornMkKeys.find? (fun p => p.2 == j_mk)).map Prod.fst
  born_lt  : ∀ p ∈ jSt.extra.bornMkKeys, p.2 < jSt.extra.bornMkKeys.length
  born_bij : ∀ k1 i1 k2 i2, (k1, i1) ∈ jSt.extra.bornMkKeys → (k2, i2) ∈ jSt.extra.bornMkKeys → (k1 = k2 ↔ i1 = i2)
  valid    : ValidAuthM5 S P jSt.mst

private theorem evalDist_prfHmacBExp_false_eq_joint (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (j_mk : Nat) :
    𝒟[prfHmacBExp false S P j_mk A] =
      𝒟[runAuthM5JointCounts S P A >>= fun jSt =>
        evalOnlineRf ((jSt.extra.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) []] := by
  unfold prfHmacBExp runAuthM5JointCounts
  have hDropK : ∀ k : Bytes,
      𝒟[(simulateQ (prfFullImpl P false k) (prfHmacBArm S j_mk A)).run [] >>= fun z => pure z.1] =
      𝒟[($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
            (fun q => StateT.mk (authM5JointStep S P q))) A.run).run { mst := AuthM5State.empty S secb, extra := {} } >>= fun y =>
          evalOnlineRf ((y.2.extra.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) []] := fun k => by
    have hRes := prfHmacBArm_sim_rel_gen (fun p q => 𝒟[p] = 𝒟[q])
      (fun mx f g h => OracleComp.evalDist_bind_congr_of_support mx f g h)
      false P j_mk k jointOnSameEphDiff jointOnMk
      (fun bSt jSt => JointBRel P j_mk bSt jSt ∧ jSt.extra.pendB = [])
      (fun bSt cache y => evalOnlineRf ((y.extra.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) cache >>= fun r =>
        pure (bSt.forgedMk || r))
      (fun _ _ _ ⟨_, hE⟩ => by simp [hE, evalOnlineRf])
      (fun _ _ ⟨hR, _⟩ => ⟨hR.mst_eq, hR.nonB2_eq, hR.valid⟩)
      (fun _ _ _ _ _ ⟨hR, hE⟩ hV' => ⟨⟨⟨rfl, rfl, hR.born_eq, hR.tk_eq, hR.born_lt, hR.born_bij, hV'⟩, hE⟩, fun _ => rfl⟩)
      (fun _ _ _ _ ⟨hR, hE⟩ hV' => ⟨⟨⟨rfl, hR.nonB2_eq, hR.born_eq, hR.tk_eq, hR.born_lt, hR.born_bij, hV'⟩, hE⟩, fun _ => rfl⟩)
      (fun bSt cache jSt ⟨hR, hEmpty⟩ p res mkKey hV' hTagBase mx ih => by
        have hTagLen := authM5RecvTag_mapHst_lengths_m5 (cacheAuthAdvKeysHyb P) (fun _ => ⟨rfl, rfl, rfl⟩) p.tag hTagBase hR.valid
        rw [jointOnMk]; simp only [pure_bind]
        obtain ⟨_, _, hLt', hBij', hMapEq, hTkEq, hIdxEq, _, _⟩ := recordKey_spec jSt.extra.bornMkKeys mkKey hR.born_lt hR.born_bij
        set rMk := recordKey jSt.extra.bornMkKeys mkKey
        set jSt0 : AuthM5JointState S :=
          { mst := (p.tag.finishPure false P res).2, nonB2RootKeys := jSt.nonB2RootKeys,
            extra := { bornMkKeys := rMk.2, cntA := jSt.extra.cntA, pendB := [] } }
        let mkBSt (f : Bool) : AuthM5PrfBState S :=
          { mst := cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2, nonB2RootKeys := jSt.nonB2RootKeys,
            bornMkKeys := rMk.2.map Prod.fst, targetMkKey? := (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, forgedMk := f }
        have hStepEq : evalMkBirthTagChal j_mk bSt.bornMkKeys bSt.targetMkKey? mkKey p.ad p.msg.aeadCt =
            (if (rMk.1 == j_mk) then
              if 24 ≤ p.msg.aeadCt.length then
                prfHmacEvalQ (aeadMacInput p.ad (etmBody p.msg.aeadCt)) >>= fun tag =>
                pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, etmTag p.msg.aeadCt == tag.take 8)
              else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)
            else pure (rMk.2.map Prod.fst, (rMk.2.find? (fun q => q.2 == j_mk)).map Prod.fst, false)) := by
          rw [hR.born_eq, hR.tk_eq]; unfold evalMkBirthTagChal; rw [List.length_map]
          have hIdxJ := hIdxEq j_mk; have hTkJ := hTkEq j_mk
          cases hC : (jSt.extra.bornMkKeys.map Prod.fst).contains mkKey
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hMapEq hTkJ ⊢; rw [hIdxJ, hTkJ, hMapEq]
            cases (jSt.extra.bornMkKeys.length == j_mk)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hNotSome : ((jSt.extra.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst == some mkKey) = false := by
                cases hG : jSt.extra.bornMkKeys.find? (fun q => q.2 == j_mk) with
                | none => rfl
                | some q =>
                  have hNe : q.1 ≠ mkKey := fun hEq => by
                    have hIn := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, List.mem_of_find?_eq_some hG, hEq⟩)
                    rw [hC] at hIn; cases hIn
                  simp [hNe]
              simp [hNotSome]
            · simp
          · simp only [hC, ↓reduceIte] at hMapEq hTkJ ⊢; rw [hIdxJ, hTkJ, hMapEq]
        have hTagSim : ∀ c', (simulateQ (prfFullImpl P false k)
            (embedPrim ((p.tag.mapHst (cacheAuthAdvKeysHyb P)).finishPrim false res))).run c' =
            pure (((p.tag.finishPure false P res).1, cacheAuthAdvKeysM5 P (p.tag.finishPure false P res).2), c') := fun c' => by
          rw [sim_prfFull_embedPrim, simulateQ_authM5RecvTag_finishPrim false P _ res hTagLen.1 hTagLen.2.1 hTagLen.2.2,
            authM5RecvTag_finishPure_cache false P p.tag res, map_pure]; rfl
        rw [hStepEq, hEmpty]
        by_cases hLen : 24 ≤ p.msg.aeadCt.length
        · simp only [hLen, ↓reduceIte]
          have hApp := simulateQ_joint_pendB_append P (mx (p.tag.finishPure false P res).1) jSt0
            [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)]
          let fullJ : QueryImpl (unifSpec + authSpec S) (StateT (AuthM5JointState S) ProbComp) :=
            (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5JointState S) ProbComp) +
            (fun gq : AuthQuery S => StateT.mk (bWrapStep P jointOnSameEphDiff jointOnMk gq))
          change _ = 𝒟[(simulateQ fullJ (mx (p.tag.finishPure false P res).1)).run
              { jSt0 with extra := { jSt0.extra with pendB := [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)] } } >>= _]
          rw [hApp, bind_map_left]
          cases hIdx : (rMk.1 == j_mk)
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, Bool.or_false]
            rw [hTagSim, pure_bind]
            simp_rw [show ∀ l : List (Nat × Bytes × Bytes),
              (l ++ [(rMk.1, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt)]).filter (fun e => e.1 == j_mk) =
                l.filter (fun e => e.1 == j_mk) from fun l => by simp [List.filter_append, hIdx]]
            exact ih _ (mkBSt bSt.forgedMk) cache jSt0 ⟨⟨rfl, rfl, rfl, rfl, hLt', hBij', hV'⟩, rfl⟩
          · set xMac := aeadMacInput p.ad (etmBody p.msg.aeadCt); set tg8 := etmTag p.msg.aeadCt
            simp_rw [show ∀ l : List (Nat × Bytes × Bytes),
              ((l ++ [(rMk.1, xMac, tg8)]).filter (fun e => e.1 == j_mk)).reverse.map Prod.snd =
                (xMac, tg8) :: ((l.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd) from fun l => by simp [List.filter_append, hIdx]]
            simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfHmac_evalQ_false, bind_assoc]
            cases hF : cache.find? (fun (m, _) => m == xMac) with
            | some cp =>
              simp only [pure_bind, simulateQ_pure, StateT.run_pure]; rw [hTagSim, pure_bind]
              rw [ih _ (mkBSt (bSt.forgedMk || (tg8 == cp.2.take 8))) cache jSt0 ⟨⟨rfl, rfl, rfl, rfl, hLt', hBij', hV'⟩, rfl⟩]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
              simp only [evalOnlineRf, hF, bind_assoc]
              exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp only [pure_bind, mkBSt, Bool.or_assoc]
            | none =>
              simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
              simp_rw [hTagSim, pure_bind]
              rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun t _ =>
                    ih _ (mkBSt (bSt.forgedMk || (tg8 == t.take 8))) ((xMac, t) :: cache) jSt0 ⟨⟨rfl, rfl, rfl, rfl, hLt', hBij', hV'⟩, rfl⟩,
                  OracleComp.evalDist_bind_bind_swap sampleBytes32]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
              simp only [evalOnlineRf, hF, bind_assoc]
              exact OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp only [pure_bind, mkBSt, Bool.or_assoc]
        · simp only [hLen, ↓reduceIte, ite_self, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, Bool.or_false]
          rw [hTagSim, pure_bind]
          exact ih _ (mkBSt bSt.forgedMk) cache jSt0 ⟨⟨rfl, rfl, rfl, rfl, hLt', hBij', hV'⟩, rfl⟩)
      A {} fun secb => ⟨⟨rfl, rfl, rfl, rfl, by simp, by simp, validAuthM5_empty S P secb⟩, rfl⟩
    simpa only [AuthM5PrfBState.empty, Bool.false_or, bind_pure] using hRes
  rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun k _ => hDropK k),
    OracleComp.evalDist_bind_const sampleBytes32]
  simp only [bind_assoc, pure_bind]

private theorem prob_prfHmacBExp_false_le_expect_cntB (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (j_mk : Nat) :
    𝒟[prfHmacBExp false S P j_mk A] {true} ≤
      probExpect (runAuthM5JointCounts S P A)
        (fun jSt => ((jSt.extra.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps) := by
  rw [evalDist_prfHmacBExp_false_eq_joint S P A j_mk, evalDist_bind_true_eq_probExpect_m5]
  refine probExpect_mono_of_support (runAuthM5JointCounts S P A) _ _ fun jSt _ => ?_
  refine (prob_evalOnlineRf_le ((jSt.extra.pendB.filter (fun e => e.1 == j_mk)).reverse.map Prod.snd).length _ le_rfl).trans_eq ?_
  simp only [List.length_map, List.length_reverse, List.countP_eq_length_filter]

/-! ### Branch-A ideal-RF tail bound via `pGame` and `runAuthM5JointCounts` -/

private theorem pOuter_inl (P : Primitives) (defer : ℕ → Prop) [DecidablePred defer]
    (q : PrimBaseSpec.Domain) (st : PrfHmacMuState) :
    (pOuter P gen80 defer (fun _ _ => sampleBytes32) (.inl q)).run st =
      (fun a => (a, st)) <$> primBaseImpl P q := by
  simp [pOuter, StateT.run_mk, map_eq_bind_pure_comp]

private theorem pFinish_unif_eq_hdFin (pending : List (ℕ × Bytes × Bytes)) :
    ∀ pts : List (ℕ × Bytes), pFinish (fun _ _ => sampleBytes32) pending pts = hdFin pending pts
  | [] => rfl
  | (_, _) :: pts => by simp only [pFinish, hdFin, pFinish_unif_eq_hdFin pending pts]

private theorem prfHmacPendingHit_eq_false_of_lt (pending : List (ℕ × Bytes × Bytes))
    (r : ℕ) (x t : Bytes) (hLt : ∀ e ∈ pending, e.1 < r) :
    prfHmacPendingHit pending r x t = false := by
  unfold prfHmacPendingHit; rw [List.any_eq_false]; intro e he
  simp [beq_false_of_ne (Nat.ne_of_lt (hLt e he))]

private theorem filter_pending_eq_self_of_lt (pending : List (ℕ × Bytes × Bytes))
    (r : ℕ) (x : Bytes) (hLt : ∀ e ∈ pending, e.1 < r) :
    pending.filter (fun e => !(e.1 == r && e.2.1 == x)) = pending := by
  rw [List.filter_eq_self]; intro e he; simp [beq_false_of_ne (Nat.ne_of_lt (hLt e he))]

private structure JointARel {S : Setup} (P : Primitives) (E D : Nat)
    (muSt : AuthM5MuAState S) (st : PrfHmacMuState) (jSt : AuthM5JointState S) : Prop where
  mst_eq      : muSt.mst = stripMonAMst P jSt.mst
  valid       : ValidAuthM5 S P jSt.mst
  bad_false   : st.bad = false
  pend_le     : st.pending.length ≤ jSt.extra.cntA
  keys_budget : st.keys.length + E + D ≤ S.N_sess_tot
  ranks_lt    : ∀ e ∈ st.keys, e.2.1 < st.keys.length
  pend_lt     : ∀ e ∈ st.pending, e.1 < st.keys.length
  keyInv      : MuAKeyInv jSt.mst muSt st.keys st.chal (fun _ _ => True) (fun _ _ => True)

private theorem jointA_send_cpl {S : Setup} (P : Primitives) (hSess : 0 < S.N_sess_tot)
    (E D : Nat) (hE : 0 < E) (muSt : AuthM5MuAState S) (st : PrfHmacMuState)
    (jSt : AuthM5JointState S) (hR : JointARel P E D muSt st jSt)
    (sid : SessionId S) (hSid : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    let defer : ℕ → Prop := fun r => r ≤ S.N_sess_tot - 1
    CplExp (fun p q => p.1 = q.1 ∧ JointARel P (E - 1) D p.2.1 p.2.2 q.2)
      ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (sendMuABody S sid u bundle m0 m1 muSt)).run st >>= fun z =>
        pure (z.1.1, (z.1.2, z.2)))
      (prepareAuthM5SendPure false false P sid u bundle m0 m1 jSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, jSt)
        | some p =>
          finishUnifSendPure P p jSt.mst jSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })) := by
  intro defer
  have hRelDec : JointARel P (E - 1) D muSt st jSt := { hR with keys_budget := by have := hR.keys_budget; omega }
  rw [simulateQ_sendMuABody_eq P (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (pOuter_inl P defer)
    muSt st jSt.mst hR.mst_eq hR.valid]
  refine CplExp_same _ fun p? hp? => ?_
  cases p? with
  | none => exact CplExp_pure ⟨rfl, hRelDec⟩
  | some p =>
    obtain ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 jSt.mst hp?
    unfold finishUnifSendPure; dsimp only; cases hId : p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none =>
        exact CplExp_pure ⟨rfl, { hRelDec with
          mst_eq := rfl, valid := hR.valid.withCaches _ _ _ _,
          keyInv := hR.keyInv.of_eq rfl rfl (fun _ _ _ => trivial) }⟩
      | some sp =>
        simp only [PreparedAuthM5Send.finish, hId]
        exact CplExp_pure ⟨rfl, { hRelDec with
          mst_eq := rfl,
          valid := by rw [finishAuthM5SendNoP_eq P, hPSid]
                      exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          keyInv := by
            let mk := P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) sp.2.1
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk sp.2.2
            let ct := P.aeadEnc mk ad p.msgPlain
            have hK := hR.keyInv.finishNonIdealSend p hId (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0)
              sp.2.1 sp.2.2 mk ad ct (stripMonAMst P (p.finish (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) sp.2.1 sp.2.2 mk ad ct jSt.mst).2)
            simpa only [PreparedAuthM5Send.finish, hId] using hK }⟩
    · simp only [↓reduceIte, bind_assoc]
      refine CplExp_same sampleBytes32 fun mkSeed _ => CplExp_same sampleBytes32 fun ck1_1 _ => ?_
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none =>
        simp only [pure_bind]
        exact CplExp_pure ⟨rfl, { hRelDec with
          mst_eq := rfl, valid := hR.valid.withCaches _ _ _ _,
          keyInv := hR.keyInv.of_eq rfl rfl (fun _ _ _ => trivial) }⟩
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        have hFresh := hR.keyInv.fresh_ge muSt.nextKey le_rfl
        have hDefR : defer st.keys.length := by change st.keys.length ≤ S.N_sess_tot - 1; have := hR.keys_budget; omega
        have hEncRun : (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (encOnceMuQ muSt.nextKey ad p.msgPlain)).run st =
            sampleMessageKeys80 >>= fun mk => sampleBytes32 >>= fun t =>
              let ct' := etmBody (P.aeadEnc mk ad p.msgPlain) ++ t.take 8
              pure (some ct', {
                keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys,
                chal := (muSt.nextKey, (ad, ct')) :: st.chal, pending := st.pending, bad := false }) := by
          unfold encOnceMuQ
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            pOuter, StateT.run_mk, pStep, hFresh.2, pKey, hFresh.1, gen80, pEncRest, hDefR, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun mk => bind_congr fun t => by
            simp only [filter_pending_eq_self_of_lt st.pending st.keys.length _ hR.pend_lt,
              prfHmacPendingHit_eq_false_of_lt st.pending st.keys.length _ t hR.pend_lt, hR.bad_false, Bool.or_false]
        rw [hEncRun]; simp only [bind_assoc]
        refine CplExp_same sampleMessageKeys80 fun mk _ => CplExp_same sampleBytes32 fun t _ => ?_
        simp only [pure_bind, PreparedAuthM5Send.finish, hId]
        set aeadCt := etmBody (P.aeadEnc mk ad p.msgPlain) ++ t.take 8
        rw [finishAuthM5SendNoP_stripMonA P p true mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA mk ad aeadCt jSt.mst (fun _ => rfl) (by simp)]
        exact CplExp_pure ⟨rfl,
          { mst_eq := rfl,
            valid := by rw [finishAuthM5SendNoP_eq P, hPSid]; exact hR.valid.finishSend sid hSid hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
            bad_false := rfl, pend_le := hR.pend_le,
            keys_budget := by dsimp only; simp only [List.length_cons]; have := hR.keys_budget; omega,
            ranks_lt := fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h => Nat.lt_succ_of_lt (hR.ranks_lt e h)),
            pend_lt := fun e he => Nat.lt_succ_of_lt (hR.pend_lt e he),
            keyInv := by
              have hK := hR.keyInv.finishIdealSend p hId (hPSid ▸ hNotUsed) mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt
                (st.keys.length, mk) (stripMonAMst P (p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt jSt.mst).2) (fun _ _ _ => trivial)
              simpa only [PreparedAuthM5Send.finish, hId, Prod.map_snd] using hK }⟩

private theorem jointA_recv_cpl {S : Setup} (P : Primitives) (hSess : 0 < S.N_sess_tot)
    (E D : Nat) (hD : 0 < D) (muSt : AuthM5MuAState S) (st : PrfHmacMuState)
    (jSt : AuthM5JointState S) (hR : JointARel P E D muSt st jSt)
    (p : PreparedAuthM5Recv S) (hFlds : PrepRecvFields P jSt.mst p)
    (hTagV : ∀ res, ValidAuthM5 S P (p.tag.finishPure false P res).2) :
    let defer : ℕ → Prop := fun r => r ≤ S.N_sess_tot - 1
    CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
      ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
          (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
            embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
            pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run st >>= fun z =>
        pure (z.1.1, (z.1.2, z.2)))
      (evalBWrapRecv P jointOnSameEphDiff jointOnMk jSt p >>= fun (schedRes, nonB2', x') =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', nonB2RootKeys := nonB2', extra := x' })) := by
  intro defer
  have hFinStep : ∀ opt rc rrc irc saltKeys' nextKey' st' nonB2' x',
      let r := p.tag.finishPure false P (opt, rc, rrc, irc, jSt.mst.mkSaltCache)
      st'.bad = false → st'.pending.length ≤ x'.cntA → st'.keys.length + E + (D - 1) ≤ S.N_sess_tot →
      (∀ e ∈ st'.keys, e.2.1 < st'.keys.length) → (∀ e ∈ st'.pending, e.1 < st'.keys.length) →
      MuAKeyInv r.2 { mst := stripMonAMst P r.2, sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }
        st'.keys st'.chal (fun _ _ => True) (fun _ _ => True) →
      CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
        (pure (r.1, ({ mst := stripMonAMst P r.2, sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }, st')))
        (pure (r.1, { mst := r.2, nonB2RootKeys := nonB2', extra := x' })) :=
    fun _ _ _ _ _ _ _ _ _ hBad hPLe hKB hRLt hPLt hKI =>
      CplExp_pure ⟨rfl, ⟨rfl, hTagV _, hBad, hPLe, hKB, hRLt, hPLt, hKI⟩⟩
  have hFinUnch : ∀ opt rc rrc irc nonB2' (x' : JointX S), x'.cntA = jSt.extra.cntA →
      let r := p.tag.finishPure false P (opt, rc, rrc, irc, jSt.mst.mkSaltCache)
      CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
        (pure (r.1, ({ muSt with mst := stripMonAMst P r.2 }, st)))
        (pure (r.1, { mst := r.2, nonB2RootKeys := nonB2', extra := x' })) :=
    fun opt rc rrc irc nonB2' x' hCnt =>
      hFinStep opt rc rrc irc muSt.saltKeys muSt.nextKey st nonB2' x'
        hR.bad_false (hCnt ▸ hR.pend_le) (by have := hR.keys_budget; omega) hR.ranks_lt hR.pend_lt
        (hR.keyInv.of_eq (hFlds.tagUsed _) (hFlds.tagIdeal _) (fun _ _ _ => trivial))
  have hTryForgeExisting : ∀ (idx r : Nat) (mk : MessageKeys),
      st.keys.lookup idx = some (r, mk) → st.chal.lookup idx ≠ some (p.ad, p.msg.aeadCt) →
      let res := p.tag.finishPure false P (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache,
        jSt.mst.idealRootCache, jSt.mst.mkSaltCache)
      CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
        ((simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (tryForgeMuQ idx p.ad p.msg.aeadCt)).run st >>= fun x =>
          pure (res.1, ({ muSt with mst := stripMonAMst P res.2 }, x.2)))
        (pure (res.1, { mst := res.2, nonB2RootKeys := jSt.nonB2RootKeys, extra := jointOnSameEphDiff jSt.extra })) := fun idx r mk hKeyEq hNeChal => by
    have hrLt : r < st.keys.length := hR.ranks_lt _ (mem_of_lookup_eq_some_m5 hKeyEq)
    have hDefR : defer r := by dsimp only [defer]; have := hR.keys_budget; omega
    have hTryRun : (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (tryForgeMuQ idx p.ad p.msg.aeadCt)).run st =
        pure (false, if pFresh st.chal idx p.ad p.msg.aeadCt = true ∧ 24 ≤ p.msg.aeadCt.length then
          { st with pending := (r, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: st.pending } else st) := by
      unfold tryForgeMuQ
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        pOuter, StateT.run_mk, pStep, hNeChal, ↓reduceIte, pKey, hKeyEq, pForgeRest, hDefR, pure_bind]
      split_ifs <;> rfl
    dsimp only; rw [hTryRun, pure_bind]; split_ifs
    · exact hFinStep none _ _ _ muSt.saltKeys muSt.nextKey _ jSt.nonB2RootKeys (jointOnSameEphDiff jSt.extra)
        hR.bad_false (by dsimp only [jointOnSameEphDiff]; simp only [List.length_cons]; have := hR.pend_le; omega)
        (by dsimp only; have := hR.keys_budget; omega) hR.ranks_lt
        (fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact hrLt) (fun h => hR.pend_lt e h))
        (hR.keyInv.of_eq (hFlds.tagUsed _) (hFlds.tagIdeal _) (fun _ _ _ => trivial))
    · exact hFinStep none _ _ _ muSt.saltKeys muSt.nextKey st jSt.nonB2RootKeys (jointOnSameEphDiff jSt.extra)
        hR.bad_false (by dsimp only [jointOnSameEphDiff]; have := hR.pend_le; omega) (by have := hR.keys_budget; omega)
        hR.ranks_lt hR.pend_lt (hR.keyInv.of_eq (hFlds.tagUsed _) (hFlds.tagIdeal _) (fun _ _ _ => trivial))
  rw [simulateQ_recvMuABody_eq P (pOuter P gen80 defer (fun _ _ => sampleBytes32)) (pOuter_inl P defer)
    muSt st jSt.mst hR.mst_eq hR.valid p hFlds]
  unfold evalBWrapRecv jointOnMk; dsimp only
  cases hM : p.matchedSess? with
  | some s =>
    have hsMem : s ∈ jSt.mst.hyb.idealSessions := List.mem_of_find?_eq_some (hFlds.matched.symm.trans hM)
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine CplExp_same (evalIdealRootCache jSt.mst.idealRootCache s.sid p.dhRatchet) fun x _ => ?_
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg <;> (simp only [pure_bind]; exact hFinUnch none _ _ x.2 _ _ rfl)
    · simp only [↓reduceIte]; cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [pure_bind]; exact hFinUnch none _ _ _ _ _ rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; cases sameSaltKey spqrSalt? s.spqrSalt?
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
          set effSalt := effectiveHkdfSaltBytes spqrSalt?
          have hSk := hR.keyInv.salt_map (s.sid, effSalt)
          cases hLk : muSt.saltKeys.lookup (s.sid, effSalt) with
          | some idx =>
            rw [hLk] at hSk; rcases hSk with ⟨hChalNone, ⟨r, mk⟩, hKeyEq, _⟩
            exact hTryForgeExisting idx r mk hKeyEq (by rw [hChalNone]; simp)
          | none =>
            have hFr := hR.keyInv.fresh_ge muSt.nextKey le_rfl
            have hDefR : defer st.keys.length := by change st.keys.length ≤ S.N_sess_tot - 1; have := hR.keys_budget; omega
            have hNeChal : st.chal.lookup muSt.nextKey ≠ some (p.ad, p.msg.aeadCt) := by rw [hFr.2]; simp
            have hTryRun : (simulateQ (pOuter P gen80 defer (fun _ _ => sampleBytes32))
                (tryForgeMuQ muSt.nextKey p.ad p.msg.aeadCt)).run st =
                sampleMessageKeys80 >>= fun mk =>
                  let st1 := { st with keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys }
                  pure (false, if pFresh st1.chal muSt.nextKey p.ad p.msg.aeadCt = true ∧ 24 ≤ p.msg.aeadCt.length then
                    { st1 with pending := (st.keys.length, aeadMacInput p.ad (etmBody p.msg.aeadCt), etmTag p.msg.aeadCt) :: st.pending }
                  else st1) := by
              unfold tryForgeMuQ
              simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                pOuter, StateT.run_mk, pStep, hNeChal, ↓reduceIte, pKey, hFr.1, gen80, pForgeRest, hDefR, bind_assoc, pure_bind]
              exact bind_congr fun _ => by split_ifs <;> rfl
            rw [hTryRun, bind_assoc]
            refine CplExp_left_const sampleMessageKeys80 fun mk _ => ?_
            simp only [pure_bind]
            have hFinNewKey : ∀ (pend' : List (ℕ × Bytes × Bytes)),
                pend'.length ≤ jSt.extra.cntA + 1 → (∀ e ∈ pend', e.1 < st.keys.length + 1) →
                let r := p.tag.finishPure false P (none, p.hstDec.base.roCache, p.hstDec.base.rootRoCache,
                  jSt.mst.idealRootCache, jSt.mst.mkSaltCache)
                CplExp (fun a b => a.1 = b.1 ∧ JointARel P E (D - 1) a.2.1 a.2.2 b.2)
                  (pure (r.1, ({
                    mst := stripMonAMst P r.2, sendKeys := muSt.sendKeys,
                    saltKeys := ((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys, nextKey := muSt.nextKey + 1 },
                    { keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys, chal := st.chal, pending := pend', bad := st.bad })))
                  (pure (r.1, { mst := r.2, nonB2RootKeys := jSt.nonB2RootKeys, extra := jointOnSameEphDiff jSt.extra })) := fun pend' hPLe' hPLt' =>
              hFinStep none _ _ _ (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys) (muSt.nextKey + 1)
                { keys := (muSt.nextKey, (st.keys.length, mk)) :: st.keys, chal := st.chal, pending := pend', bad := st.bad }
                jSt.nonB2RootKeys (jointOnSameEphDiff jSt.extra) hR.bad_false hPLe'
                (by simp only [List.length_cons]; have := hR.keys_budget; omega)
                (fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h => Nat.lt_succ_of_lt (hR.ranks_lt e h)))
                hPLt' (hR.keyInv.addSaltKey (hFlds.tagUsed _) (hFlds.tagIdeal _) (s.sid, effSalt) (st.keys.length, mk) _ trivial (fun _ _ _ _ => trivial))
            split_ifs
            · exact hFinNewKey _ (by simp only [List.length_cons]; have := hR.pend_le; omega)
                (fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h => Nat.lt_succ_of_lt (hR.pend_lt e h)))
            · exact hFinNewKey _ (by have := hR.pend_le; omega) (fun e he => Nat.lt_succ_of_lt (hR.pend_lt e he))
        · simp only [Bool.true_and, ↓reduceIte]
          by_cases hRep : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt) = true
          · simp only [hRep, ↓reduceIte]; exact hFinUnch (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)) _ _ _ _ _ rfl
          · simp only [Bool.eq_false_iff.mpr hRep, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨idx, ⟨r, mk⟩, hIdxS, hKeyEq, hChalEq, _⟩ := hR.keyInv.ideal_map s hsMem
            rw [hIdxS]; exact hTryForgeExisting idx r mk hKeyEq (by
              rw [hChalEq]; intro hEq; injection hEq with hPair; injection hPair with h1 h2; exact hRep (by simp [h1, h2]))
  | none =>
    simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine CplExp_same (AuthSubHops1to3.evalHkdfRoPure p.hstDec.base.roCache p.secrets) fun ⟨drKey, roCache'⟩ _ =>
      CplExp_same (AuthSubHops1to3.evalRootKdfRoPure p.hstDec.base.rootRoCache drKey.rootKey p.dhRatchet) fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ _ => ?_
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ rfl
      | some sp =>
        dsimp only; cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) sp.2) p.ad p.msg.aeadCt <;>
          (simp only [pure_bind]; exact hFinUnch _ roCache' rootRoCache' _ _ _ rfl)
    · simp only [↓reduceIte]; cases jSt.nonB2RootKeys.contains drKey.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg <;> (simp only [pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ rfl)
      · simp only [↓reduceIte, pure_bind]; exact hFinUnch none roCache' rootRoCache' _ _ _ rfl

private theorem gProb_last_monA_le_expect_cntA (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hSess : 0 < S.N_sess_tot) :
    gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A) ≤
      (probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.extra.cntA : ℝ≥0∞) * hdEps)).toReal := by
  set defer : ℕ → Prop := fun r => r ≤ S.N_sess_tot - 1
  set pOut := pOuter P gen80 defer (fun _ _ => sampleBytes32)
  rw [gProb_eq_pGame P false defer unifTag (fun _ _ _ => sampleBytes32)
    (fun k _ _ c => sim_prfFull_unif P false k sampleBytes32 c) (aeadMuIntReductionAuthM5_A S b A),
    OracleComp.evalDist_bind_const sampleBytes32]
  have hRhsNeTop : probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.extra.cntA : ℝ≥0∞) * hdEps) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.N_recv_tot) hdEps_ne_top)
      (probExpect_const_le_of_support _ _ _ fun jSt hjSt => by
        have hB := support_runAuthM5JointCounts_budget S P b A jSt hjSt
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : jSt.extra.cntA ≤ S.N_recv_tot)) zero_le)
  refine ENNReal.toReal_mono hRhsNeTop ?_
  unfold pGame aeadMuIntReductionAuthM5_A runAuthM5JointCounts; dsimp only
  rw [simulateQ_bind, StateT.run_bind, cImpl_unifMu_run P pOut (pOuter_inl P defer), bind_map_left, bind_assoc,
    evalDist_bind_true_eq_probExpect_m5, probExpect_bind]
  refine probExpect_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithMuStep_gen P pOut (pOuter_inl P defer), bind_map_left, bind_assoc]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hStep : ∀ (gq : AuthQuery S) (E D : Nat) (s1 : AuthM5MuAState S × PrfHmacMuState) (jSt : AuthM5JointState S),
      JointARel P E D s1.1 s1.2 jSt → (isAuthSendQuery (.inr gq) → 0 < E) → (isAuthRecvQuery (.inr gq) → 0 < D) →
      CplExp (fun p q => p.1 = q.1 ∧
          JointARel P (if isAuthSendQuery (.inr gq) then E - 1 else E)
            (if isAuthRecvQuery (.inr gq) then D - 1 else D) p.2.1 p.2.2 q.2)
        ((simulateQ pOut (stepAuthM5MuAPrim S gq s1.1)).run s1.2 >>= fun z => pure (z.1.1, (z.1.2, z.2)))
        (authM5JointStep S P gq jSt) := fun gq E D ⟨muSt, st⟩ jSt hR hSendPos hRecvPos => by
    have hOtherCase : ∀ (q : AuthQuery S) (nonB2' : List Bytes),
        ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) →
        CplExp (fun p q => p.1 = q.1 ∧ JointARel P E D p.2.1 p.2.2 q.2)
          ((simulateQ pOut (stepAuthM5MuAPrim S q muSt)).run st >>= fun z => pure (z.1.1, (z.1.2, z.2)))
          (authM5Step .g4_fn false S P q jSt.mst >>= fun (resp, mst') =>
            pure (resp, { jSt with mst := mst', nonB2RootKeys := nonB2' })) := fun q nonB2' hOth => by
      rw [simulateQ_stepAuthM5MuAPrim_other P pOut (pOuter_inl P defer) muSt st jSt.mst hR.mst_eq q hOth]
      refine CplExp_same _ fun x hx => ?_
      obtain ⟨hVx, _, hUsed, hId, _⟩ := authM5Step_other_support_spec .g4_fn false P q jSt.mst hOth x hx
      exact CplExp_pure ⟨rfl, { hR with
        mst_eq := rfl, valid := hVx hR.valid,
        keyInv := hR.keyInv.of_eq hUsed hId (fun _ _ _ => trivial) }⟩
    cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold stepAuthM5MuAPrim authM5JointStep bWrapStep
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]; have hE := hSendPos trivial; split
      · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact CplExp_pure ⟨rfl, { hR with keys_budget := by have := hR.keys_budget; dsimp only at this ⊢; omega }⟩
      · refine jointA_send_cpl P hSess E D hE muSt st jSt hR _ ?_ u bundle m0 m1; trivial
    | recvOPK k j ol msg | recvNoOPK k j ol msg =>
      unfold stepAuthM5MuAPrim authM5JointStep bWrapStep
      simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      rw [simulateQ_stepAuthM5MuAPrim_recv_aux P pOut (pOuter_inl P defer) muSt st _ _ (by
        first
        | rw [hR.mst_eq, simulateQ_prepareAuthM5RecvOPKPrim false S P k j ol msg (stripMonAMst P jSt.mst)
            (stripMonAMst_valid P jSt.mst hR.valid) (stripMonAMst_adv P jSt.mst), prepareAuthM5RecvOPKPure_strip]
        | rw [hR.mst_eq, simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j ol msg (stripMonAMst P jSt.mst)
            (stripMonAMst_valid P jSt.mst hR.valid) (stripMonAMst_adv P jSt.mst), prepareAuthM5RecvNoOPKPure_strip])]
      first
      | cases hP : prepareAuthM5RecvOPKPure false P k j ol msg jSt.mst
      | cases hP : prepareAuthM5RecvNoOPKPure false P k j ol msg jSt.mst
      · exact CplExp_pure ⟨rfl, { hR with keys_budget := by have := hR.keys_budget; dsimp only at this ⊢; omega }⟩
      · rename_i p
        have hSpec : p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec } ∧ PrepRecvFields P jSt.mst p := by
          first
          | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j ol msg jSt.mst hR.valid hP
                  ⟨hT, hVP, prepareAuthM5RecvOPKPure_fields_m5 false P k j ol msg jSt.mst hP⟩
          | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j ol msg jSt.mst hR.valid hP
                  ⟨hT, hVP, prepareAuthM5RecvNoOPKPure_fields_m5 false P k j ol msg jSt.mst hP⟩
        exact jointA_recv_cpl P hSess E D (hRecvPos trivial) muSt st jSt hR p hSpec.2.2
          fun res => authM5RecvTag_finishPure_preserves_valid false P p.tag res (hSpec.1 ▸ hSpec.2.1)
    | roRootQuery rk dh =>
      unfold authM5JointStep bWrapStep; simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      exact hOtherCase (.roRootQuery rk dh) (rk :: jSt.nonB2RootKeys) ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      unfold authM5JointStep bWrapStep; simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
      exact hOtherCase _ jSt.nonB2RootKeys ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
  have hCpl := CplExp_simulateQ_sendRecv
    (fun q => StateT.mk fun s : AuthM5MuAState S × PrfHmacMuState =>
      (simulateQ pOut (stepAuthM5MuAPrim S q s.1)).run s.2 >>= fun z => pure (z.1.1, (z.1.2, z.2)))
    (fun q => StateT.mk (authM5JointStep S P q))
    (fun E D s1 jSt => JointARel P E D s1.1 s1.2 jSt)
    hStep A.1.run S.N_send_tot S.N_recv_tot A.2.2.1 A.2.2.2.1
    (AuthM5MuAState.empty S secb, {}) { mst := AuthM5State.empty S secb, extra := {} }
    { mst_eq := rfl, valid := validAuthM5_empty S P secb, bad_false := rfl, pend_le := Nat.zero_le _,
      keys_budget := by change 0 + S.N_send_tot + S.N_recv_tot ≤ S.N_send_tot + S.N_recv_tot; omega,
      ranks_lt := by simp, pend_lt := by simp,
      keyInv := ⟨by simp [AuthM5MuAState.empty], by simp [AuthM5MuAState.empty], fun _ _ => ⟨rfl, rfl⟩,
        by simp [AuthM5State.empty, AuthHybridState.empty], fun _ => trivial⟩ }
  rw [evalDist_bind_true_eq_probExpect_m5, probExpect_bind]; simp only [probExpect_pure]
  refine hCpl
    (fun p => 𝒟[pFinish (fun _ _ => sampleBytes32) p.2.2.pending (pendPts p.2.2.pending) >>= fun hit => pure (p.2.2.bad || hit)] {true})
    (fun q => (q.2.extra.cntA : ℝ≥0∞) * hdEps) (fun p q ⟨_, _, _, hRel⟩ => ?_)
  rw [hRel.bad_false, pFinish_unif_eq_hdFin]
  simp only [Bool.false_or, bind_pure, evalDist_true_eq_probExpect_hdInd]
  refine (hd_fin_bound p.2.2.pending (pendPts p.2.2.pending)).trans ?_
  have hCntLe := hd_cnt_sum_le (pendPts p.2.2.pending) (List.nodup_dedup _) p.2.2.pending
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCntLe.trans hRel.pend_le) zero_le

/-- **Joint ideal-RF forgery tail bound:** Because Branch A and Branch B are pointwise disjoint on
    every receive of `G4_unifSend`, their combined ideal-RF guessing probabilities sum to at most
    `S.N_recv_tot / 2^64`. -/
private theorem joint_ideal_rf_tail_le (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hSess : 0 < S.N_sess_tot) :
    gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A) +
      ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal ≤
      (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
  have hA := gProb_last_monA_le_expect_cntA S P b A hSess
  have hNeTop : ∀ (f : AuthM5JointState S → ℝ≥0∞),
      (∀ jSt ∈ support (runAuthM5JointCounts S P A.1), f jSt ≤ (S.N_recv_tot : ℝ≥0∞) * hdEps) →
      probExpect (runAuthM5JointCounts S P A.1) f ≠ ⊤ := fun f hf =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top S.N_recv_tot) hdEps_ne_top)
      (probExpect_const_le_of_support _ _ _ hf)
  have hBTop := hNeTop (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot,
      ((jSt.extra.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps) fun jSt hjSt => by
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have hBud := support_runAuthM5JointCounts_budget S P b A jSt hjSt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : ∑ j_mk ∈ Finset.range S.N_recv_tot, jSt.extra.pendB.countP (fun e => e.1 == j_mk) ≤ S.N_recv_tot)) zero_le
  have hATop := hNeTop (fun jSt => (jSt.extra.cntA : ℝ≥0∞) * hdEps) fun jSt hjSt => by
    have hBud := support_runAuthM5JointCounts_budget S P b A jSt hjSt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : jSt.extra.cntA ≤ S.N_recv_tot)) zero_le
  have hB : ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal ≤
      (probExpect (runAuthM5JointCounts S P A.1)
        (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot, ((jSt.extra.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps)).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)]
    refine ENNReal.toReal_mono hBTop ?_
    rw [probExpect_finset_sum]
    exact Finset.sum_le_sum fun j_mk _ => prob_prfHmacBExp_false_le_expect_cntB S P A.1 j_mk
  have hReal : ((S.N_recv_tot : ℝ≥0∞) * hdEps).toReal = (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
    unfold hdEps
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]
  have hComb : (probExpect (runAuthM5JointCounts S P A.1) (fun jSt => (jSt.extra.cntA : ℝ≥0∞) * hdEps)).toReal +
      (probExpect (runAuthM5JointCounts S P A.1)
        (fun jSt => ∑ j_mk ∈ Finset.range S.N_recv_tot, ((jSt.extra.pendB.countP (fun e => e.1 == j_mk) : ℕ) : ℝ≥0∞) * hdEps)).toReal ≤
      (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64 := by
    rw [← ENNReal.toReal_add hATop hBTop, ← hReal]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hdEps_ne_top) ?_
    rw [← hd_probExpect_add]
    refine probExpect_const_le_of_support _ _ _ fun jSt hjSt => ?_
    rw [← Finset.sum_mul, ← add_mul, ← Nat.cast_sum, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_runAuthM5JointCounts_budget S P b A jSt hjSt) zero_le
  linarith

/-! ## Section 4: Joint `2 * S.N_sess_tot`-arm `prfHmacReductionAuthM5` and `G3.8_send → G4_fn` -/

/-- Joint `2 * S.N_sess_tot`-arm `PrfHmacAdv` multiplexing:
    - `idx < S.N_sess_tot`: Branch-A `prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)`
    - `S.N_sess_tot ≤ idx < S.N_sess_tot + S.N_send_tot`: ideal-send tag arm `prfHmacSendTagArm`
    - `S.N_sess_tot + S.N_send_tot ≤ idx < 2 * S.N_sess_tot`: Branch-B arm `prfHmacBArm`. -/
@[expose] def prfHmacReductionAuthM5 (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfHmacAdv where
  run :=
    prfHmacUnif (sampleIndexRange (2 * S.N_sess_tot)) >>= fun idx =>
      if idx < S.N_sess_tot then
        prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
      else if idx < S.N_sess_tot + S.N_send_tot then
        prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
      else if idx < 2 * S.N_sess_tot then
        prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
      else
        pure false
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

/-- **Hop `G3.8_send → G4_fn` (complete Audit M5 forgery elimination bound):**
    Assembles Case-A (`DH1`) `GapDhWithSign`, Case-B2 root-KDF RO collision, recv-side `PrfChainKey`
    and `PrfMsgKeys`, the joint `2 * S.N_sess_tot`-arm `PrfHmac` reduction `prfHmacReductionAuthM5`,
    and the joint `S.N_recv_tot / 2^64` ideal-RF guessing tail. -/
theorem authM5_hop_G3_8_G4_fn_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) +
      2 * ((S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal) +
      2 * ((S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal) +
      2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal +
        (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 64) := by
  have hMon := authM5_g3_8_to_monA_monB_le S b P hP A
  have hMonA := aeadMuIntCtxt_monA_le_sum_prfW S P hP b A
  have hSendTag := authM5_monB_to_unifSend_eq S P hP A.1
  have hSlot := authM5_monB_unifSend_le S P hP.toWellFormedPrimitivesδ b A
  have hSessEq : S.N_sess_tot = S.N_send_tot + S.N_recv_tot := rfl
  rcases Nat.eq_zero_or_pos S.N_sess_tot with hZero | hPos
  · have hS0 : S.N_send_tot = 0 := by omega
    have hR0 : S.N_recv_tot = 0 := by omega
    simp only [hZero, hS0, hR0, Finset.range_zero, Finset.sum_empty, lt_irrefl, ↓reduceIte,
      add_zero, Nat.cast_zero, zero_mul, zero_div] at hMon hMonA hSendTag hSlot ⊢
    have hPrfNN : 0 ≤ (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal := ENNReal.toReal_nonneg
    linarith
  · simp only [hPos, ↓reduceIte] at hMonA
    have hMkLe : ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal ≤
        ∑ j_mk ∈ Finset.range S.N_recv_tot,
          ((𝒟[prfHmacBExp true S P j_mk A.1] {true}).toReal - (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal) +
        ∑ j_mk ∈ Finset.range S.N_recv_tot, (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j_mk _ => by have := prob_mkBirth_le_prfHmacBExp_real S P hP.toWellFormedPrimitivesδ A.1 j_mk; linarith
    have hTail := joint_ideal_rf_tail_le S P b A hPos
    let armExp (bit : Bool) (idx : Nat) : ProbComp Bool :=
      if idx < S.N_sess_tot then prfW P bit (aeadMuIntReductionAuthM5_A S b A) idx
      else if idx < S.N_sess_tot + S.N_send_tot then prfHmacSendTagExp bit S P (idx - S.N_sess_tot) A.1
      else if idx < 2 * S.N_sess_tot then prfHmacBExp bit S P (idx - S.N_sess_tot - S.N_send_tot) A.1
      else pure false
    let fBranch (bit : Bool) : ProbComp Bool := sampleIndexRange (2 * S.N_sess_tot) >>= armExp bit
    have hPrfEq : (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal =
        |(𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal| := by
      unfold PrfHmac; rw [prfHmacExp_eq]
      let armComp (idx : Nat) : OracleComp PrfHmacSimSpec Bool :=
        if idx < S.N_sess_tot then prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
        else if idx < S.N_sess_tot + S.N_send_tot then prfHmacSendTagArm S (idx - S.N_sess_tot) A.1
        else if idx < 2 * S.N_sess_tot then prfHmacBArm S (idx - S.N_sess_tot - S.N_send_tot) A.1
        else pure false
      have hDist :
          𝒟[do let bit ← $ᵗ Bool; let k ← sampleBytes32
               let (b', _) ← (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run []
               return (b' == bit)] =
          𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)] := by
        refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun bit _ => ?_
        have hBranch : 𝒟[sampleBytes32 >>= fun k =>
            (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z => pure z.1] =
            𝒟[fBranch bit] := by
          unfold prfHmacReductionAuthM5 fBranch; dsimp only
          have hSwap : (sampleBytes32 >>= fun k =>
              (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange (2 * S.N_sess_tot)) >>= armComp)).run [] >>= fun z => pure z.1) =
              (sampleBytes32 >>= fun k => sampleIndexRange (2 * S.N_sess_tot) >>= fun idx =>
                (simulateQ (prfFullImpl P bit k) (armComp idx)).run [] >>= fun z => pure z.1) :=
            bind_congr fun k => by rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
          change 𝒟[sampleBytes32 >>= fun k =>
              (simulateQ (prfFullImpl P bit k) (prfHmacUnif (sampleIndexRange (2 * S.N_sess_tot)) >>= armComp)).run [] >>= fun z => pure z.1] = _
          rw [hSwap, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange (2 * S.N_sess_tot))]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun idx _ => ?_
          dsimp only [armComp, armExp]; split_ifs
          · rfl
          · rfl
          · rfl
          · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 (pure false)
        rw [show (sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z => pure (z.1 == bit)) =
            ((sampleBytes32 >>= fun k => (simulateQ (prfFullImpl P bit k) (prfHmacReductionAuthM5 S b A).run).run [] >>= fun z => pure z.1) >>= fun b' => pure (b' == bit))
          by simp only [bind_assoc, pure_bind], evalDist_bind_eq_of_evalDist_eq hBranch]
      rw [hDist, evalDist_bool_coin_eq_abs_sub fBranch]
    have h2Pos : 0 < 2 * S.N_sess_tot := by omega
    have h2RPos : (0 : ℝ) < (2 * S.N_sess_tot : ℝ) := by exact_mod_cast h2Pos
    have hSumEq : ∑ idx ∈ Finset.range (2 * S.N_sess_tot), ((𝒟[armExp true idx] {true}).toReal - (𝒟[armExp false idx] {true}).toReal) =
        (∑ r ∈ Finset.range S.N_sess_tot, ((𝒟[prfW P true (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal - (𝒟[prfW P false (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal)) +
        (∑ sIdx ∈ Finset.range S.N_send_tot, ((𝒟[prfHmacSendTagExp true S P sIdx A.1] {true}).toReal - (𝒟[prfHmacSendTagExp false S P sIdx A.1] {true}).toReal)) +
        (∑ j_mk ∈ Finset.range S.N_recv_tot, ((𝒟[prfHmacBExp true S P j_mk A.1] {true}).toReal - (𝒟[prfHmacBExp false S P j_mk A.1] {true}).toReal)) := by
      rw [show 2 * S.N_sess_tot = S.N_sess_tot + S.N_send_tot + S.N_recv_tot by omega, Finset.sum_range_add, Finset.sum_range_add]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun r hr => by simp only [armExp, Finset.mem_range.mp hr, ↓reduceIte]
        · exact Finset.sum_congr rfl fun sIdx hs => by
            have hLt := Finset.mem_range.mp hs
            simp only [armExp, show ¬ (S.N_sess_tot + sIdx < S.N_sess_tot) by omega,
              show S.N_sess_tot + sIdx < S.N_sess_tot + S.N_send_tot by omega,
              show S.N_sess_tot + sIdx - S.N_sess_tot = sIdx by omega, ↓reduceIte]
      · exact Finset.sum_congr rfl fun j_mk hj => by
          have hLt := Finset.mem_range.mp hj
          simp only [armExp, show ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot) by omega,
            show ¬ (S.N_sess_tot + S.N_send_tot + j_mk < S.N_sess_tot + S.N_send_tot) by omega,
            show S.N_sess_tot + S.N_send_tot + j_mk < 2 * S.N_sess_tot by omega,
            show S.N_sess_tot + S.N_send_tot + j_mk - S.N_sess_tot - S.N_send_tot = j_mk by omega, ↓reduceIte]
    have hDiff : (𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal =
        (∑ idx ∈ Finset.range (2 * S.N_sess_tot), ((𝒟[armExp true idx] {true}).toReal - (𝒟[armExp false idx] {true}).toReal)) /
          (2 * (S.N_sess_tot : ℝ)) := by
      dsimp only [fBranch]
      rw [evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos (armExp true),
        evalDist_sampleIndexRange_bind_true (2 * S.N_sess_tot) h2Pos (armExp false), ← sub_div, ← Finset.sum_sub_distrib]
      congr 1; push_cast; ring
    have hLeAbs := le_abs_self ((𝒟[fBranch true] {true}).toReal - (𝒟[fBranch false] {true}).toReal)
    rw [← hPrfEq] at hLeAbs; conv_lhs at hLeAbs => rw [hDiff]
    rw [div_le_iff₀ h2RPos, hSumEq] at hLeAbs
    linarith

end Proofs.SignalPqxdh.Security
