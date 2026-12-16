/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.WindowSpur -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RoundTrip -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Simulation coupling for `libsignal_refines`

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Couples the libsignal R1 session game with the Fig. 8 H1 game under `LibsignalSim.sim`, up to
ambiguous-receive, spurious-step, epoch-0 injection, and ratchet-key collision bad events.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ] [SampleableType PQC]

local macro "Bytes" : term => `(List (BitVec 8))
local macro "BV256" : term => `(BitVec 256)
local macro "EC" : term => `(Party → BitVec 256)
local notation "SSt" => SimState PQ Pt
local macro "fUpd" : term => `(Function.update)
local macro "inWin" : term => `(inReceiveOnlyEpoch)
local macro "unif256" : term => `(($ᵗ BitVec 256 : ProbComp (BitVec 256)))
local macro "unifB" : term => `(($ᵗ Bool : ProbComp Bool))
local macro "qUnif" u:term:max : term => `((liftM (OracleSpec.query (spec := unifSpec) $u) : ProbComp _))
local macro "samPQC" r:term:max : term =>
  `((match ($r) with
    | some rq => pure rq
    | none => ($ᵗ PQC : ProbComp PQC)))
local macro "CorrB0" s:term:max : term => `((.B, 0) ∈ ($s).mir.corrs → ∀ g' ∈ ($s).chains .A, g'.key.isNone = false)
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "GhostGS" pq:term:max l:term:max : term =>
  `(SM.GameState (GhostState $pq) (Plain $l) (List (BitVec 8)))
local macro "MirGS" l:term:max : term =>
  `(SM.GameState Unit (Plain $l) (List (BitVec 8)))
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)))
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)) $a)
local macro "Fig8Sch" k:term:max pt:term:max l:term:max : term =>
  `(SMScheme $k (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (BitVec 256) (Fig8C $pt))
local macro "unifLift" st:term:max : term =>
  `((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT $st ProbComp))
local macro "stGet" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, pure_bind])
local macro "oqSimp" : tactic =>
  `(tactic| simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq])
local macro "iteF" h:ident : tactic =>
  `(tactic| simp only [$h:ident, Bool.false_eq_true, ite_false])

section CloseBy
variable {n : ℕ} {d : ℝ≥0∞} {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 : ProbComp Bool}

/-- Coupling relation bounding `{true}` probability distance up to window, slack, and epoch-0 bad
events. -/
@[expose] def CloseByRefines (n : ℕ) (d : ℝ≥0∞)
    (cR cS : ProbComp Bool) (cWin : ℕ → ProbComp Bool) (cEps0 : ProbComp Bool) : Prop :=
  𝒟[cR] {true} ≤
      𝒟[cS] {true} + (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + d + 𝒟[cEps0] {true} ∧
    𝒟[cS] {true} ≤
      𝒟[cR] {true} + (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + d + 𝒟[cEps0] {true}

theorem boolDist_le_of_closeByRefines (h : CloseByRefines n d cR cS cWin cEps0) :
    (𝒟[cR]).boolDist (𝒟[cS]) ≤ (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + d + 𝒟[cEps0] {true} :=
  ENNReal.absDiff_le_iff.mpr
    ⟨h.1.trans (le_of_eq (by ac_rfl)), h.2.trans (le_of_eq (by ac_rfl))⟩

theorem closeByRefines_of_eq (n : ℕ) {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 : ProbComp Bool} (h : cR = cS) :
    CloseByRefines n d cR cS cWin cEps0 := by
  subst h
  exact ⟨le_self_add.trans le_self_add |>.trans le_self_add,
    le_self_add.trans le_self_add |>.trans le_self_add⟩

theorem closeByRefines_mono_d {n : ℕ} {d₁ d₂ : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 : ProbComp Bool}
    (hd : d₁ ≤ d₂) (h : CloseByRefines n d₁ cR cS cWin cEps0) : CloseByRefines n d₂ cR cS cWin cEps0 :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

theorem closeByRefines_of_win_eq_one
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.range n) (hone : 𝒟[cWin k₀] {true} = 1) :
    CloseByRefines n d cR cS cWin cEps0 := by
  have h1 : (1 : ℝ≥0∞) ≤ ∑ k ∈ Finset.range n, 𝒟[cWin k] {true} :=
    hone ▸ Finset.single_le_sum (f := fun k => 𝒟[cWin k] {true}) (fun _ _ => zero_le) hk₀
  have hle : ∀ x : ℝ≥0∞, (1 : ℝ≥0∞) ≤ x + (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + d + 𝒟[cEps0] {true} :=
    fun _ => h1.trans (le_add_self.trans le_self_add |>.trans le_self_add)
  exact ⟨prob_le_one.trans (hle _), prob_le_one.trans (hle _)⟩

theorem closeByRefines_of_eps0_eq_one (hone : 𝒟[cEps0] {true} = 1) :
    CloseByRefines n d cR cS cWin cEps0 :=
  ⟨prob_le_one.trans (hone.symm.le.trans le_add_self),
   prob_le_one.trans (hone.symm.le.trans le_add_self)⟩

theorem closeByRefines_of_both_win_eq_one (n : ℕ) (d : ℝ≥0∞)
    (cR cS : ProbComp Bool) (cWin : ℕ → ProbComp Bool) (cEps0 : ProbComp Bool)
    (h1 : 𝒟[cR] {true} = 1) (h2 : 𝒟[cS] {true} = 1) : CloseByRefines n d cR cS cWin cEps0 := by
  refine ⟨?_, ?_⟩ <;> (rw [h1, h2]; exact le_self_add.trans le_self_add |>.trans le_self_add)

theorem closeByRefines_bind_of_bad {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (n : ℕ) {d₁ d₂ : ℝ≥0∞} (oa : ProbComp α) (bad : α → Bool) (hbad : 𝒟[oa] {a | bad a = true} ≤ d₁)
    {fR fS : α → ProbComp Bool} {fWin : ℕ → α → ProbComp Bool} {fEps0 : α → ProbComp Bool}
    (h : ∀ a, bad a = false → CloseByRefines n d₂ (fR a) (fS a) (fun k => fWin k a) (fEps0 a)) :
    CloseByRefines n (d₁ + d₂) (oa >>= fR) (oa >>= fS) (fun k => oa >>= fWin k) (oa >>= fEps0) := by
  have h1 : ∀ g : α → ProbComp Bool, 𝒟[oa >>= g] {true} = ∫⁻ a, 𝒟[g a] {true} ∂𝒟[oa] := fun g => by
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  unfold CloseByRefines
  rw [h1 fR, h1 fS, h1 fEps0,
    show (∑ idx ∈ Finset.range n, 𝒟[oa >>= fWin idx] {true}) =
        ∫⁻ a, (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) ∂𝒟[oa] by
      rw [lintegral_finsetSum' _ (fun _ _ => Measurable.of_discrete.aemeasurable)]
      exact Finset.sum_congr rfl fun idx _ => h1 (fWin idx)]
  let ind : α → ℝ≥0∞ := Set.indicator {a | bad a = true} (fun _ => 1)
  have hind_int : ∫⁻ a, ind a ∂𝒟[oa] ≤ d₁ := by
    simpa [ind, lintegral_indicator MeasurableSet.of_discrete, Measure.restrict_apply_univ] using hbad
  have hd₂ : ∫⁻ _a, d₂ ∂𝒟[oa] ≤ d₂ := by
    rw [lintegral_const]; exact mul_le_of_le_one_right zero_le prob_le_one
  have hdir : ∀ {g1 g2 : α → ProbComp Bool},
      (∀ a, bad a = false →
        𝒟[g1 a] {true} ≤ 𝒟[g2 a] {true} + (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) + d₂ + 𝒟[fEps0 a] {true}) →
      ∫⁻ a, 𝒟[g1 a] {true} ∂𝒟[oa] ≤
        (∫⁻ a, 𝒟[g2 a] {true} ∂𝒟[oa]) + (∫⁻ a, (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) ∂𝒟[oa]) +
          (d₁ + d₂) + (∫⁻ a, 𝒟[fEps0 a] {true} ∂𝒟[oa]) := by
    intro g1 g2 hg
    have hpt : ∀ a, 𝒟[g1 a] {true} ≤
        𝒟[g2 a] {true} + (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) + ind a + d₂ + 𝒟[fEps0 a] {true} := by
      intro a
      by_cases hb : bad a = true
      · dsimp only [ind]; rw [Set.indicator_of_mem (s := {a | bad a = true}) hb]
        exact prob_le_one.trans (le_add_self.trans le_self_add |>.trans le_self_add)
      · dsimp only [ind]; rw [Set.indicator_of_notMem (s := {a | bad a = true}) hb, add_zero]
        exact hg a (Bool.eq_false_iff.mpr hb)
    calc ∫⁻ a, 𝒟[g1 a] {true} ∂𝒟[oa]
        ≤ ∫⁻ a, (𝒟[g2 a] {true} + (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) +
            ind a + d₂ + 𝒟[fEps0 a] {true}) ∂𝒟[oa] := lintegral_mono hpt
      _ = (∫⁻ a, 𝒟[g2 a] {true} ∂𝒟[oa]) + (∫⁻ a, (∑ idx ∈ Finset.range n, 𝒟[fWin idx a] {true}) ∂𝒟[oa]) +
          ((∫⁻ a, ind a ∂𝒟[oa]) + (∫⁻ _a, d₂ ∂𝒟[oa])) + (∫⁻ a, 𝒟[fEps0 a] {true} ∂𝒟[oa]) := by
          repeat rw [lintegral_add_left Measurable.of_discrete]
          ac_rfl
      _ ≤ _ := by gcongr
  exact ⟨hdir (fun a ha => (h a ha).1), hdir (fun a ha => (h a ha).2)⟩

theorem closeByRefines_bind {α : Type} (n : ℕ) (d : ℝ≥0∞) (oa : ProbComp α)
    {fR fS : α → ProbComp Bool} {fWin : ℕ → α → ProbComp Bool} {fEps0 : α → ProbComp Bool}
    (h : ∀ a, CloseByRefines n d (fR a) (fS a) (fun k => fWin k a) (fEps0 a)) :
    CloseByRefines n d (oa >>= fR) (oa >>= fS) (fun k => oa >>= fWin k) (oa >>= fEps0) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t k ih =>
    simp only [bind_assoc]
    simpa [zero_add] using closeByRefines_bind_of_bad n (d₁ := 0) (d₂ := d)
      (liftM (OracleSpec.query t) : ProbComp _) (fun _ => false) (by simp) (fun u _ => ih u)

theorem closeByRefines_congr_cWin {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin₁ cWin₂ : ℕ → ProbComp Bool} {cEps0 : ProbComp Bool}
    (hcongr : ∀ idx ∈ Finset.range n, 𝒟[cWin₁ idx] = 𝒟[cWin₂ idx])
    (h : CloseByRefines n d cR cS cWin₂ cEps0) : CloseByRefines n d cR cS cWin₁ cEps0 := by
  unfold CloseByRefines at h ⊢
  rwa [Finset.sum_congr rfl fun idx hidx => by rw [hcongr idx hidx]]

theorem closeByRefines_congr_all {n : ℕ} {d : ℝ≥0∞}
    {cR₁ cR₂ cS₁ cS₂ : ProbComp Bool} {cWin₁ cWin₂ : ℕ → ProbComp Bool} {cEps0₁ cEps0₂ : ProbComp Bool}
    (hR : 𝒟[cR₁] = 𝒟[cR₂]) (hS : 𝒟[cS₁] = 𝒟[cS₂])
    (hWin : ∀ idx ∈ Finset.range n, 𝒟[cWin₁ idx] = 𝒟[cWin₂ idx]) (hEps0 : 𝒟[cEps0₁] = 𝒟[cEps0₂])
    (h : CloseByRefines n d cR₂ cS₂ cWin₂ cEps0₂) : CloseByRefines n d cR₁ cS₁ cWin₁ cEps0₁ := by
  unfold CloseByRefines at h ⊢
  rwa [hR, hS, Finset.sum_congr rfl fun idx hidx => by rw [hWin idx hidx], hEps0]

end CloseBy

theorem healedBy_mono {tL : Option ℕ} {Δ t₁ t₂ : ℕ} (h : SM.healedBy tL Δ t₁ = true) (hle : t₁ ≤ t₂) :
    SM.healedBy tL Δ t₂ = true := by
  cases tL with
  | none => rfl
  | some l => simp only [SM.healedBy, decide_eq_true_eq] at h ⊢; omega

theorem trivial_false_of_safeInj {St Msg C : Type} {s : SM.GameState St Msg C} {Δ : ℕ} {pos : SM.Pos}
    (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL Δ p.epoch = false) (hsafe : s.safeInj Δ = true)
    (hle : min (s.epoch .A) (s.epoch .B) ≤ pos.epoch) : s.trivial Δ pos = false := by
  have hheal := healedBy_mono hsafe hle
  simp only [SM.GameState.trivial, hheal, Bool.not_true, Bool.and_false, Bool.or_false,
    List.contains_eq_mem, decide_eq_false_iff_not]
  intro hmem
  exact Bool.noConfusion (hheal ▸ hcomp pos hmem)

theorem accept_epoch_le {St Msg C : Type}
    (s : SM.GameState St Msg C) (P Q : Party) (st' : St) (pos : SM.Pos) :
    s.epoch Q ≤ (s.accept P st' pos).epoch Q := by
  unfold SM.GameState.accept SM.GameState.delete
  by_cases hQ : Q = P <;> simp [Function.update, hQ]

private theorem epMgmt_fields {St Msg C : Type}
    {s s₁ : SM.GameState St Msg C} {Δ qep : ℕ} {P Q : Party} {bad : Bool}
    (h : s.epMgmt Δ qep P bad = some s₁) :
    s.epoch Q ≤ s₁.epoch Q ∧ s₁.maxAcc = s.maxAcc ∧ s₁.corrs = s.corrs := by
  unfold SM.GameState.epMgmt at h
  split at h <;> split at h
  · cases h
  · injection h with h; subst h
    refine ⟨?_, by dsimp only; split <;> rfl, by dsimp only; split <;> rfl⟩
    have heq : (if bad && !s.safeCh Δ P then s.leak (s.epoch P + 1) else s).epoch = s.epoch := by split <;> rfl
    dsimp only; rw [heq]; by_cases hQ : Q = P <;> simp [Function.update, hQ]
  · cases h
  · injection h with h; subst h; exact ⟨le_rfl, rfl, rfl⟩

theorem epMgmt_epoch_le {St Msg C : Type}
    {s s₁ : SM.GameState St Msg C} {Δ qep : ℕ} {P Q : Party} {bad : Bool}
    (h : s.epMgmt Δ qep P bad = some s₁) : s.epoch Q ≤ s₁.epoch Q := (epMgmt_fields h).1

/-- Post-acceptance condition under which `eps0Event` is absorbed for the remainder of a run. -/
@[expose] def eps0BaseCond {St Msg C : Type} (s : SM.GameState St Msg C) : Prop :=
  0 < s.maxAcc .A 0 ∧ (.B, 0) ∉ s.corrs ∧ 0 < s.epoch .B

@[expose] def eps0Cond {St Msg C : Type} (s : SM.GameState St Msg C) : Prop :=
  eps0BaseCond s ∨ (s.win = true ∧ (.B, 0) ∉ s.corrs)

theorem simulateQ_run_preserve {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    (oimpl : QueryImpl tspec (StateT σ ProbComp)) (inv : σ → Prop)
    (hstep : ∀ q s, inv s → ∀ z ∈ support ((oimpl q).run s), inv z.2)
    (oa : OracleComp (unifSpec + tspec) α) (s : σ) (hs : inv s) : ∀ z ∈ support ((simulateQ (unifLift (σ) + oimpl) oa).run s), inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hs
  | query_bind t k ih =>
    intro z hz
    rw [simulateQ_query_bind] at hz
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨w, hw, hz⟩
    cases t with
    | inl u =>
      change w ∈ support ((qUnif u) >>= fun x => pure (x, s)) at hw
      rcases (MonadAttach.mem_support_bind ..).1 hw with ⟨x, _, hwx⟩
      simp only [support_pure, Set.mem_singleton_iff] at hwx
      exact ih w.1 w.2 (hwx ▸ hs) z hz
    | inr q => exact ih w.1 w.2 (hstep q s hs w hw) z hz

private theorem simulateQ_stateT_inl_bind {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    (oimpl : QueryImpl tspec (StateT σ ProbComp)) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → OracleComp (unifSpec + tspec) α) (s : σ) :
    let impl := unifLift (σ) + oimpl
    (simulateQ impl (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl u)) >>= cont)).run s =
      (qUnif u) >>= fun x =>
        (simulateQ impl (cont x)).run s := by
  intro impl
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
  change ((qUnif u) >>= fun x => pure (x, s)) >>= _ = _
  simp only [bind_assoc, pure_bind]

@[expose] def smRangeNone {St Msg Coins C : Type}
    (q : (SM.spec St Msg Coins C).Domain) : (SM.spec St Msg Coins C).Range q :=
  match q with
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

theorem evalDist_bind_true_le_of_support {α : Type} (M : ProbComp α) (f : α → ProbComp Bool)
    (c : ℝ≥0∞) (h : ∀ x ∈ support M, 𝒟[f x] {true} ≤ c) : 𝒟[M >>= f] {true} ≤ c := by
  induction M using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact h a (by simp)
  | query_bind t k ih =>
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, bind_assoc]
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    refine (lintegral_mono fun u => ih u fun x hx => h x ((MonadAttach.mem_support_bind ..).2 ⟨u, by simp, hx⟩)).trans ?_
    rw [lintegral_const]; exact mul_le_of_le_one_right zero_le prob_le_one

theorem evalDist_bind_const_of_support {α : Type} (M : ProbComp α) (f : α → ProbComp Bool)
    (c : ProbComp Bool) (h : ∀ x ∈ support M, 𝒟[f x] = 𝒟[c]) : 𝒟[M >>= f] = 𝒟[c] := by
  induction M using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact h a (by simp)
  | query_bind t k ih =>
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, bind_assoc]
    exact (evalDist_bind_congr _ _ (fun _ => c) fun u =>
      ih u fun x hx => h x ((MonadAttach.mem_support_bind ..).2 ⟨u, by simp, hx⟩)).trans
      (OracleComp.evalDist_bind_const _ _)

section PureOracles
variable {Key St Msg Coins C α : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
local notation "GS" => SM.GameState St Msg C
local notation "Sch" => SMScheme Key St Msg Coins C
local notation "Spec" => SM.spec St Msg Coins C
local notation "Adv" => SM.AdversaryComp St Msg Coins C
local macro "oImpl" sm:term:max d:term:max q:term:max c:term:max : term => `(unifLift GS + SM.oracleImpl $sm $d $q $c)

theorem scheme_send_coins_eq_of_not_sendsIn {KC Γ CCoins T I KR Sig K SS RS M E : Type} [Inhabited E]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (s : PartyState Γ T Sig SS RS) (m : M) (r₁ r₂ : CCoins)
    (h : s.id.sendsIn (s.tcur + 1) = false) :
    Construction.send cka prng fs s m r₁ = Construction.send cka prng fs s m r₂ := by
  simp [Construction.send, h]

@[expose] def deliverPure (sm : Sch) (cfg : SM.Config Msg) (P : Party) (c : C) (s : GS) :
    Option (SM.RecvResult Msg) × GS :=
  if s.win then (none, s)
  else match s.inTransit P.other c with
  | none => (none, s)
  | some r =>
    let must := cfg.deliverWin && s.mustBeCorrect sm.maxSkip P r
    match sm.receive (s.st P) c with
    | none =>
      (some .rejected, if must then { s with win := true } else s)
    | some (st', t', i', m') =>
      let s₁ := s.accept P st' r.pos
      (some (.accepted t' i' (if s.chall.contains r.pos then none else some m')),
       if must && !(decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))) then
         { s₁ with win := true }
       else s₁)

private theorem deliverImpl_run_eq (sm : Sch) (cfg : SM.Config Msg) (P : Party) (c : C) (s : GS) :
    (SM.deliverImpl sm cfg (P, c)).run s = pure (deliverPure sm cfg P c s) := by
  unfold SM.deliverImpl deliverPure
  stGet
  split
  · rfl
  · cases htr : s.inTransit P.other c with
    | none => simp [htr]
    | some r =>
      simp only [htr]
      cases hrcv : sm.receive (s.st P) c <;>
        (simp only [hrcv]; split <;> simp [StateT.run_bind, StateT.run_set])

@[expose] def injectPure (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg) (P : Party) (c : C) (s : GS) :
    Option (SM.RecvResult Msg) × GS :=
  if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then (none, s)
  else match sm.receive (s.st P) c with
  | none => (some .rejected, s)
  | some (st', t', i', m') =>
    if qep + 1 < t' then (some .rejected, s)
    else
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if s.trivial Δ pos then
        (some (.accepted t' i' (some m')), s.accept P st' pos)
      else
        (some .rejected, if cfg.injectFull t' then { s with win := true } else s)

private theorem injectImpl_run_eq (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (P : Party) (c : C) (s : GS) :
    (SM.injectImpl sm Δ qep cfg (P, c)).run s = pure (injectPure sm Δ qep cfg P c s) := by
  unfold SM.injectImpl injectPure
  stGet
  split
  · rfl
  · cases hrcv : sm.receive (s.st P) c with
    | none => simp [hrcv]
    | some v =>
      simp only [hrcv]
      split
      · rfl
      · split
        · simp [StateT.run_bind, StateT.run_set]
        · split <;> simp [StateT.run_bind, StateT.run_set]

@[expose] def corrPure (P : Party) (s : GS) : Option St × GS :=
  if s.win || !(s.corrAllowed P) then (none, s)
  else (some (s.st P), s.afterCorr P)

private theorem corrImpl_run_eq (P : Party) (s : GS) :
    (SM.corrImpl P).run s = (pure (corrPure P s) : ProbComp _) := by
  unfold SM.corrImpl corrPure; stGet
  split <;> simp [StateT.run_bind, StateT.run_set]

@[expose] def transmitPure (sm : Sch) (Δ qep : ℕ)
    (P : Party) (m : Msg) (coins : Coins) (bad : Bool) (s : GS) : Option C × GS :=
  match s.epMgmt Δ qep P bad with
  | none => (none, s)
  | some s₁ =>
    let out := sm.send (s₁.st P) m coins
    (some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)

theorem transmitImpl_run_eq (sm : Sch) (Δ qep : ℕ) (P : Party) (m : Msg) (r : Option Coins) (s : GS) :
    (SM.transmitImpl sm Δ qep (P, m, r)).run s = if s.win then pure (none, s)
    else SM.samIfNec r >>= fun cb => pure (transmitPure sm Δ qep P m cb.1 cb.2 s) := by
  unfold SM.transmitImpl transmitPure
  stGet
  split
  · rfl
  · rw [StateT.run_bind]; simp only [StateT.run_monadLift, MonadLift.monadLift, bind_assoc, pure_bind]
    congr 1; funext cb
    cases hep : s.epMgmt Δ qep P cb.2 <;> simp [hep, StateT.run_bind, StateT.run_set]

@[expose] def challPure (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (P : Party) (m₀ m₁ : Msg) (coins : Coins) (bad : Bool) (s : GS) : Option C × GS :=
  match s.epMgmt Δ qep P bad with
  | none => (none, s)
  | some s₁ =>
    if !(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P)) then (none, s)
    else
      let m := (cfg.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
      let out := sm.send (s₁.st P) m coins
      (some out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)

private theorem challImpl_run_eq (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (P : Party) (m₀ m₁ : Msg) (r : Option Coins) (s : GS) :
    (SM.challImpl sm Δ qep cfg (P, m₀, m₁, r)).run s = if s.win then pure (none, s)
    else SM.samIfNec r >>= fun cb => pure (challPure sm Δ qep cfg P m₀ m₁ cb.1 cb.2 s) := by
  unfold SM.challImpl challPure
  stGet
  split
  · rfl
  · rw [StateT.run_bind]; simp only [StateT.run_monadLift, MonadLift.monadLift, bind_assoc, pure_bind]
    congr 1; funext cb
    cases hep : s.epMgmt Δ qep P cb.2 with
    | none => simp [hep]
    | some s₁ => simp only [hep]; split <;> simp [StateT.run_bind, StateT.run_set]

private theorem simulateQ_sm_query_run (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg) (q : (Spec).Domain)
    (cont : (Spec).Range q → Adv α) (s : GS) :
    let impl := oImpl sm Δ qep cfg
    (simulateQ impl (liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr q)) >>= cont)).run s =
      (SM.oracleImpl sm Δ qep cfg q).run s >>= fun r => (simulateQ impl (cont r.1)).run r.2 := by
  intro impl
  rw [simulateQ_query_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

theorem simulateQ_deliverQuery_run (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg) (P : Party) (c : C)
    (cont : Option (SM.RecvResult Msg) → Adv α) (s : GS) :
    let impl := oImpl sm Δ qep cfg
    (simulateQ impl (SM.deliverQuery P c >>= cont)).run s =
      (simulateQ impl (cont (deliverPure sm cfg P c s).1)).run (deliverPure sm cfg P c s).2 := by
  intro impl
  rw [show SM.deliverQuery (St := St) (Coins := Coins) P c =
      liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr (.inl (.inl (.inr (P, c)))))) from rfl,
    simulateQ_sm_query_run]
  change (SM.deliverImpl sm cfg (P, c)).run s >>= _ = _
  rw [deliverImpl_run_eq, pure_bind]

theorem simulateQ_corrQuery_run (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg) (P : Party)
    (cont : Option St → Adv α) (s : GS) :
    let impl := oImpl sm Δ qep cfg
    (simulateQ impl (SM.corrQuery P >>= cont)).run s =
      (simulateQ impl (cont (corrPure P s).1)).run (corrPure P s).2 := by
  intro impl
  rw [show SM.corrQuery (St := St) (Msg := Msg) (Coins := Coins) (C := C) P =
      liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr (.inr P))) from rfl,
    simulateQ_sm_query_run]
  change (SM.corrImpl P).run s >>= _ = _
  rw [corrImpl_run_eq, pure_bind]

theorem simulateQ_transmitQuery_run (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (P : Party) (m : Msg) (r : Option Coins) (cont : Option C → Adv α) (s : GS) :
    let impl := oImpl sm Δ qep cfg
    (simulateQ impl (SM.transmitQuery P m r >>= cont)).run s =
      if s.win then (simulateQ impl (cont none)).run s
      else SM.samIfNec r >>= fun cb =>
        let z := transmitPure sm Δ qep P m cb.1 cb.2 s
        (simulateQ impl (cont z.1)).run z.2 := by
  intro impl
  rw [show SM.transmitQuery (St := St) (C := C) P m r =
      liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr (.inl (.inl (.inl (.inl (P, m, r))))))) from rfl,
    simulateQ_sm_query_run]
  change (SM.transmitImpl sm Δ qep (P, m, r)).run s >>= _ = _
  rw [transmitImpl_run_eq]; by_cases hw : s.win <;> simp only [hw, Bool.false_eq_true, ite_true, ite_false, bind_assoc, pure_bind, impl]

theorem simulateQ_challQuery_run (sm : Sch) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (P : Party) (m₀ m₁ : Msg) (r : Option Coins) (cont : Option C → Adv α) (s : GS) :
    let impl := oImpl sm Δ qep cfg
    (simulateQ impl (SM.challQuery P m₀ m₁ r >>= cont)).run s =
      if s.win then (simulateQ impl (cont none)).run s
      else SM.samIfNec r >>= fun cb =>
        let z := challPure sm Δ qep cfg P m₀ m₁ cb.1 cb.2 s
        (simulateQ impl (cont z.1)).run z.2 := by
  intro impl
  rw [show SM.challQuery (St := St) (C := C) P m₀ m₁ r =
      liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) from rfl,
    simulateQ_sm_query_run]
  change (SM.challImpl sm Δ qep cfg (P, m₀, m₁, r)).run s >>= _ = _
  rw [challImpl_run_eq]; by_cases hw : s.win <;> simp only [hw, Bool.false_eq_true, ite_true, ite_false, bind_assoc, pure_bind, impl]

@[expose] def fwdPure {Key : Type} {ℓ : ℕ} (sm : Fig8Sch Key Pt ℓ)
    (Δ qep : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (simSt : SSt ℓ) (Q : Party) (c : Fig8C Pt) (s : Fig8GS Pt ℓ) :
    Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Fig8GS Pt ℓ :=
  if simSt.honest.any (fun wc => decide (wc.2 = c) && (simSt.mir.inTransit Q.other wc.1).isSome) then
    deliverPure sm cfg Q c s
  else
    injectPure sm Δ qep cfg Q c s

theorem simulateQ_fwd_run {Key α : Type} {ℓ : ℕ} (sm : Fig8Sch Key Pt ℓ)
    (Δ qep : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (Q : Party) (c : Fig8C Pt)
    (cont : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ)) → StateT (SSt ℓ) (Fig8Comp Pt ℓ) α)
    (simSt : SSt ℓ) (s : Fig8GS Pt ℓ) :
    let impl := unifLift ((Fig8GS Pt ℓ)) +
      SM.oracleImpl sm Δ qep cfg
    (simulateQ impl ((fwd Q c >>= cont).run simSt)).run s =
      let z := fwdPure sm Δ qep cfg simSt Q c s
      (simulateQ impl ((cont z.1).run simSt)).run z.2 := by
  intro impl
  unfold fwd fwdPure
  stGet
  split <;> simp only [liftQ, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  · exact simulateQ_deliverQuery_run sm Δ qep cfg Q c (fun x => (cont x).run simSt) s
  · rw [show SM.injectQuery (St := Fig8St Pt) (Coins := BV256) Q c =
        liftM (OracleSpec.query (spec := unifSpec + SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BV256) (Fig8C Pt))
          (.inr (.inl (.inr (Q, c))))) from rfl, simulateQ_sm_query_run]
    change (SM.injectImpl sm Δ qep cfg (Q, c)).run s >>= _ = _
    rw [injectImpl_run_eq, pure_bind]

theorem simulateQ_coin_run {Key α β : Type} [SampleableType α] {ℓ : ℕ} (sm : Fig8Sch Key Pt ℓ)
    (Δ qep : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (cont : α → StateT (SSt ℓ) (Fig8Comp Pt ℓ) β) (simSt : SSt ℓ)
    (s : Fig8GS Pt ℓ) :
    let impl := unifLift ((Fig8GS Pt ℓ)) +
      SM.oracleImpl sm Δ qep cfg
    (simulateQ impl ((LibsignalSim.coin α >>= cont).run simSt)).run s =
      (($ᵗ α : ProbComp α) >>= fun x => (simulateQ impl ((cont x).run simSt)).run s) := by
  intro impl
  unfold LibsignalSim.coin liftQ
  simp only [StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply,
    bind_assoc, pure_bind, simulateQ_bind]
  rw [Construction.AuthL11.simulateQ_liftM_run]
  simp only [bind_assoc, pure_bind]

end PureOracles

section SchemeR
variable {Key St Msg Coins RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
  [SampleableType Coins] [SampleableType RCoins]
local notation "GS" => SM.GameState St Msg C
local notation "SchR" => SMSchemeR Key St Msg Coins RCoins C
local notation "Spec" => SM.spec St Msg Coins C
local notation "Adv" => SM.AdversaryComp St Msg Coins C

theorem oracleImpl_run_of_win_true (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (cfg : SM.Config Msg)
    (q : (Spec).Domain) (s : GS) (hwin : s.win = true) :
    ∀ z ∈ support ((SM.oracleImpl sm Δ qep cfg q).run s), z.2.win = true := by
  rcases q with (((q | q) | q) | q) | q <;>
    simp [SM.oracleImpl, SM.transmitImpl, SM.challImpl, SM.deliverImpl, SM.injectImpl,
      SM.corrImpl, hwin, StateT.run_bind, StateT.run_get]

private theorem oracleImplR_run_eq_of_win_true (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (q : (Spec).Domain) (s : GS) (hwin : s.win = true) :
    ∀ z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s), z.2 = s := by
  rcases q with (((q | q) | q) | q) | q
  · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.transmitR, StateT.run_bind, StateT.run_get, pure_bind]
    split <;> simp [SM.transmitImpl, hwin, StateT.run_bind, StateT.run_get]
  · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.challR, StateT.run_bind, StateT.run_get, pure_bind]
    split <;> simp [SM.challImpl, hwin, StateT.run_bind, StateT.run_get]
  · simp [SM.oracleImplR, SM.deliverR, hwin, StateT.run_bind, StateT.run_get]
  · simp [SM.oracleImplR, SM.injectR, hwin, StateT.run_bind, StateT.run_get]
  · simp [SM.oracleImplR, SM.corrR, hwin, StateT.run_bind, StateT.run_get]

theorem oracleImplR_run_of_win_true (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (q : (Spec).Domain) (s : GS) (hwin : s.win = true) :
    ∀ z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s), z.2.win = true :=
  fun z hz => oracleImplR_run_eq_of_win_true sm Δ qep cfg q s hwin z hz ▸ hwin

theorem oracleImplR_run_of_eps0 (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (q : (Spec).Domain) (s : GS) (hs : eps0Cond s) :
    ∀ z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s), eps0Cond z.2 := by
  rcases hs with hs | ⟨hwin, hcorr⟩
  · have hacc : ∀ (P : Party) (st' : St) (pos : SM.Pos), eps0BaseCond (s.accept P st' pos) := fun P st' pos =>
      ⟨lt_of_lt_of_le hs.1 (by unfold SM.GameState.accept SM.GameState.delete; dsimp only; split <;> [exact le_max_left _ _; exact le_rfl]),
       hs.2.1, lt_of_lt_of_le hs.2.2 (accept_epoch_le s P .B st' pos)⟩
    have hrec : ∀ {s₁ : GS} {P : Party} {bad : Bool}, s.epMgmt Δ qep P bad = some s₁ →
        ∀ st' r ic, eps0BaseCond (s₁.record Δ P st' r ic) := fun hep _ _ _ =>
      let ⟨he, hm, hc⟩ := epMgmt_fields (Q := .B) hep
      ⟨hm.symm ▸ hs.1, hc.symm ▸ hs.2.1, lt_of_lt_of_le hs.2.2 he⟩
    have hpure : ∀ {α : Type} {a : α} {z : α × GS},
        z ∈ support ((pure a : StateT (GS) ProbComp α).run s) → eps0Cond z.2 := fun hz => by
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; exact hz ▸ Or.inl hs
    have hset : ∀ {α : Type} {a : α} {s' : GS} {z : α × GS},
        z ∈ support (((set s' : StateT _ ProbComp _) >>= fun _ => pure a).run s) → eps0BaseCond s' → eps0Cond z.2 := fun hz h' => by
      simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ Or.inl h'
    have hlift : ∀ {α β : Type} {m : ProbComp α} {f : α → StateT (GS) ProbComp β} {z},
        z ∈ support ((monadLift m >>= f).run s) → ∃ x, z ∈ support ((f x).run s) := fun hz => by
      rw [StateT.run_bind] at hz
      simp only [StateT.run_monadLift, MonadLift.monadLift, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
      exact let ⟨x, _, hx⟩ := hz; ⟨x, hx⟩
    rcases q with (((q | q) | q) | q) | q <;> intro z hz
    · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.transmitR, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      simp only [SM.transmitImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      rcases hlift hz with ⟨cb, hz⟩
      cases hep : s.epMgmt Δ qep q.1 cb.2 with
      | none => simp only [hep] at hz; exact hpure hz
      | some s₁ => simp only [hep] at hz; exact hset hz (hrec hep _ _ _)
    · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.challR, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      simp only [SM.challImpl, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      rcases hlift hz with ⟨cb, hz⟩
      cases hep : s.epMgmt Δ qep q.1 cb.2 with
      | none => simp only [hep] at hz; exact hpure hz
      | some s₁ =>
        simp only [hep] at hz; split at hz
        · exact hpure hz
        · exact hset hz (hrec hep _ _ _)
    · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.deliverR, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      cases htr : s.inTransit q.1.other q.2 with
      | none => simp only [htr] at hz; exact hpure hz
      | some r =>
        simp only [htr] at hz; rcases hlift hz with ⟨rc, hz⟩
        cases hrcv : sm.receive (s.st q.1) q.2 rc with
        | none => simp only [hrcv] at hz; split at hz <;> exact hset hz hs
        | some v => rcases v with ⟨st', _, _, _⟩; simp only [hrcv] at hz; split at hz <;> exact hset hz (hacc q.1 st' r.pos)
    · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.injectR, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      rcases hlift hz with ⟨rc, hz⟩
      cases hrcv : sm.receive (s.st q.1) q.2 rc with
      | none => simp only [hrcv] at hz; exact hpure hz
      | some v =>
        rcases v with ⟨st', t', i', _⟩; simp only [hrcv] at hz
        split at hz; · exact hpure hz
        split at hz
        · exact hset hz (hacc q.1 st' ⟨q.1.other, t', i'⟩)
        · split at hz <;> exact hset hz hs
    · simp only [SM.oracleImplR, QueryImpl.add_apply, SM.corrR, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · exact hpure hz
      refine hset hz ⟨hs.1, ?_, hs.2.2⟩
      change (.B, 0) ∉ (q, s.epoch q) :: s.corrs
      rw [List.mem_cons, not_or]
      exact ⟨fun hEq => by injection hEq with hP he; subst hP; exact Nat.ne_of_gt hs.2.2 he.symm, hs.2.1⟩
  · exact fun z hz => oracleImplR_run_eq_of_win_true sm Δ qep cfg q s hwin z hz ▸ Or.inr ⟨hwin, hcorr⟩

@[expose] def stepR (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (q : (Spec).Domain) (s : GS) :
    ProbComp ((Spec).Range q × GS) :=
  (SM.oracleImplR sm Δ qep cfg q).run s

@[expose] def runRCont (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (oa : Adv α) (s : GS) :
    ProbComp (α × GS) :=
  let impl := unifLift ((GS)) + SM.oracleImplR sm Δ qep cfg
  (simulateQ impl oa).run s

theorem runRCont_pure (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (a : α) (s : GS) :
    runRCont sm Δ qep cfg (pure a) s = pure (a, s) := by simp [runRCont]

theorem runRCont_inl_bind (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → Adv α) (s : GS) :
    runRCont sm Δ qep cfg (liftM (OracleSpec.query (spec := unifSpec + Spec) (.inl u)) >>= cont) s =
      (qUnif u) >>= fun x =>
        runRCont sm Δ qep cfg (cont x) s :=
  simulateQ_stateT_inl_bind (SM.oracleImplR sm Δ qep cfg) u cont s

theorem runRCont_inr_bind (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (q : (Spec).Domain)
    (cont : (Spec).Range q → Adv α) (s : GS) :
    runRCont sm Δ qep cfg (liftM (OracleSpec.query (spec := unifSpec + Spec) (.inr q)) >>= cont) s =
      stepR sm Δ qep cfg q s >>= fun r => runRCont sm Δ qep cfg (cont r.1) r.2 := by
  simp only [runRCont, stepR, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]; rfl

theorem gameR_eq_runRCont [SampleableType Key] (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (A : SM.Adversary St Msg Coins C) : SM.gameR sm Δ qep cfg A = (unifB >>= fun b =>
    ($ᵗ Key : ProbComp Key) >>= fun k =>
    runRCont sm Δ qep cfg A (SM.initState sm.sendPart k b) >>= fun z =>
    pure (b == z.1 || z.2.win)) := by
  unfold SM.gameR SM.runR runRCont; simp only [bind_assoc]

theorem stepR_transmit_eq (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (m : Msg) (r : Option Coins) (s : GS) :
    stepR sm Δ qep cfg (.inl (.inl (.inl (.inl (P, m, r))))) s =
    if !(cfg.sendOK s P) || s.win then pure (none, s) else SM.samIfNec r >>= fun cb =>
    pure (transmitPure sm.sendPart Δ qep P m cb.1 cb.2 s) := by
  change (SM.transmitR sm Δ qep cfg (P, m, r)).run s = _
  unfold SM.transmitR; stGet
  cases !(cfg.sendOK s P)
  · simpa using transmitImpl_run_eq sm.sendPart Δ qep P m r s
  · simp

theorem stepR_chall_eq (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (m₀ m₁ : Msg) (r : Option Coins) (s : GS) :
    stepR sm Δ qep cfg (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) s =
    if !(cfg.sendOK s P) || s.win then pure (none, s) else SM.samIfNec r >>= fun cb =>
    pure (challPure sm.sendPart Δ qep cfg.base P m₀ m₁ cb.1 cb.2 s) := by
  change (SM.challR sm Δ qep cfg (P, m₀, m₁, r)).run s = _
  unfold SM.challR; stGet
  cases !(cfg.sendOK s P)
  · simpa using challImpl_run_eq sm.sendPart Δ qep cfg.base P m₀ m₁ r s
  · simp

omit [SampleableType Coins] [SampleableType RCoins] in
@[expose] def deliverRPure (sm : SchR) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (rc : RCoins) (s : GS) : Option (SM.RecvResult Msg) × GS :=
  if s.win then (none, s)
  else match s.inTransit P.other c with
  | none => (none, s)
  | some r =>
    let must := cfg.base.deliverWin && cfg.must s P r
    match sm.receive (s.st P) c rc with
    | none =>
      (some .rejected, if must then { s with win := true } else s)
    | some (st', t', i', m') =>
      let s₁ := s.accept P st' r.pos
      (some (.accepted t' i' (if s.chall.contains r.pos then none else some m')),
       if must && !(decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))) then
         { s₁ with win := true }
       else s₁)

theorem stepR_deliver_eq (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (s : GS) : stepR sm Δ qep cfg (.inl (.inl (.inr (P, c)))) s =
    if s.win || (s.inTransit P.other c).isNone then pure (none, s)
    else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (deliverRPure sm cfg P c rc s) := by
  change (SM.deliverR sm cfg (P, c)).run s = _
  unfold SM.deliverR deliverRPure; stGet
  by_cases hwin : s.win; · simp [hwin]
  simp only [hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases htr : s.inTransit P.other c with
  | none => simp [htr]
  | some r =>
    simp only [htr, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    rw [StateT.run_bind]; simp only [StateT.run_monadLift, MonadLift.monadLift, bind_assoc, pure_bind]
    congr 1; funext rc
    cases hrcv : sm.receive (s.st P) c rc <;>
      (simp only [hrcv]; split <;> simp [StateT.run_bind, StateT.run_set])

omit [SampleableType Coins] [SampleableType RCoins] in
@[expose] def injectRPure (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (rc : RCoins) (s : GS) : Option (SM.RecvResult Msg) × GS :=
  if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then (none, s)
  else match sm.receive (s.st P) c rc with
  | none => (some .rejected, s)
  | some (st', t', i', m') =>
    if qep + 1 < t' then (some .rejected, s)
    else
      let pos : SM.Pos := ⟨P.other, t', i'⟩
      if s.trivial Δ pos then
        (some (.accepted t' i' (some m')), s.accept P st' pos)
      else
        (some .rejected, if cfg.base.injectFull t' then { s with win := true } else s)

theorem stepR_inject_eq (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (P : Party) (c : C) (s : GS) : stepR sm Δ qep cfg (.inl (.inr (P, c))) s =
    if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then pure (none, s)
    else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (injectRPure sm Δ qep cfg P c rc s) := by
  change (SM.injectR sm Δ qep cfg (P, c)).run s = _
  unfold SM.injectR injectRPure; stGet
  split
  · rfl
  · rw [StateT.run_bind]; simp only [StateT.run_monadLift, MonadLift.monadLift, bind_assoc, pure_bind]
    congr 1; funext rc
    cases hrcv : sm.receive (s.st P) c rc with
    | none => simp [hrcv]
    | some v =>
      simp only [hrcv]; split
      · rfl
      · split
        · simp [StateT.run_bind, StateT.run_set]
        · split <;> simp [StateT.run_bind, StateT.run_set]

omit [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins] in
@[expose] def corrRPure (cfg : SM.ConfigR St Msg C) (P : Party) (s : GS) : Option St × GS :=
  if s.win || !(s.corrAllowed P) || (cfg.r1 && SM.inWindow s P) || !(cfg.corrOK s P) then
    (none, s)
  else (some (s.st P), s.afterCorr P)

theorem stepR_corr_eq (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (P : Party) (s : GS) :
    stepR sm Δ qep cfg (.inr P) s = pure (corrRPure cfg P s) := by
  change (SM.corrR cfg P).run s = _
  unfold SM.corrR corrRPure; stGet
  split <;> simp [StateT.run_bind, StateT.run_set]

theorem evalDist_runRCont_win_true (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (oa : Adv α)
    (s : GS) (hwin : s.win = true) (F : α × GS → ProbComp Bool)
    (hF : ∀ z, z.2.win = true → 𝒟[F z] {true} = 1) : 𝒟[runRCont sm Δ qep cfg oa s >>= F] {true} = 1 :=
  Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz =>
    hF z (simulateQ_run_preserve (SM.oracleImplR sm Δ qep cfg) (fun st => st.win = true)
      (fun q st hst => oracleImplR_run_of_win_true sm Δ qep cfg q st hst) oa s hwin z hz)

theorem evalDist_runRCont_eps0_true (sm : SchR) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C) (oa : Adv α)
    (s : GS) (hs : eps0Cond s) (F : α × GS → ProbComp Bool)
    (hF : ∀ z, eps0Cond z.2 → 𝒟[F z] {true} = 1) : 𝒟[runRCont sm Δ qep cfg oa s >>= F] {true} = 1 :=
  Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz =>
    hF z (simulateQ_run_preserve (SM.oracleImplR sm Δ qep cfg) eps0Cond
      (fun q st hst => oracleImplR_run_of_eps0 sm Δ qep cfg q st hst) oa s hs z hz)

end SchemeR

section ConfigD0
variable (P : Params PQ PQC) (ℓ : ℕ) (encPt : Pt → Bytes) (lam : Pt) (onImage : Bytes → Bool) (qep : ℕ)

theorem eps0Event_eq_runRCont (A : LibAdv PQ PQC ℓ) : eps0Event P ℓ encPt lam onImage qep A =
    (unifB >>= fun b => ($ᵗ (BV256 × BV256 × BV256 × BV256) : ProbComp _) >>= fun k =>
    runRCont (libsignalSessionScheme P ℓ encPt lam) 3 qep (LibsignalSim.configEpoch0Distinguisher onImage) A
    (SM.initState (libsignalSessionScheme P ℓ encPt lam).sendPart k b) >>= fun z =>
    pure ((decide (0 < z.2.maxAcc .A 0) || z.2.win) && !(z.2.corrs.contains (.B, 0)))) := by
  unfold eps0Event SM.runR runRCont; simp only [bind_assoc]

theorem stepR_inject_configD0_eq_configR1OnCurve (Q : Party) (w : Bytes) (s : GhostGS PQ ℓ)
    (h : (s.win || (s.inTransit Q.other w).isSome || !(s.safeInj 3) || !(onImage w)) = true ∨
    ∀ rc st' t' i' m', (libsignalSessionScheme P ℓ encPt lam).receive (s.st Q) w rc = some (st', t', i', m') →
    qep + 1 < t' ∨ s.trivial 3 ⟨Q.other, t', i'⟩ = true ∨ t' = 0) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher onImage) (.inl (.inr (Q, w))) s =
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImage) (.inl (.inr (Q, w))) s := by
  rw [stepR_inject_eq, stepR_inject_eq]
  change (if s.win || (s.inTransit Q.other w).isSome || !(s.safeInj 3) || !(onImage w) then _ else _) =
    (if s.win || (s.inTransit Q.other w).isSome || !(s.safeInj 3) || !(onImage w) then _ else _)
  split
  · rfl
  · rename_i hguard
    rcases h with hg | hrcv
    · exact False.elim (hguard hg)
    · congr 1; funext rc; congr 1
      unfold injectRPure
      change (if s.win || (s.inTransit Q.other w).isSome || !(s.safeInj 3) || !(onImage w) then _ else _) =
        (if s.win || (s.inTransit Q.other w).isSome || !(s.safeInj 3) || !(onImage w) then _ else _)
      rw [ite_eq_right hguard, ite_eq_right hguard]
      cases hrc : (libsignalSessionScheme P ℓ encPt lam).receive (s.st Q) w rc with
      | none => rfl
      | some v =>
        rcases v with ⟨st', t', i', m'⟩; dsimp only
        split
        · rfl
        · rename_i hgt; split
          · rfl
          · rename_i htriv
            rcases hrcv rc st' t' i' m' hrc with h1 | h2 | rfl
            · exact False.elim (hgt h1)
            · exact False.elim (htriv h2)
            · rfl

theorem stepR_configD0_eq_configR1Inj (q : (SMSpec PQ ℓ PQC).Domain) (s : GhostGS PQ ℓ)
    (hq : ∀ Qw, q ≠ .inl (.inr Qw))
    (hspk : 10 ≤ s.epoch .A → (s.st .A).chainEpochs.contains 0 = false) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher onImage) q s =
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImage) q s := by
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · rfl
  · exact False.elim (hq (Q, w) rfl)
  · rw [stepR_corr_eq, stepR_corr_eq]
    unfold corrRPure configEpoch0Distinguisher configR1OnCurve SM.configR1; dsimp only
    have hcorr : (SM.noAliceCorrWhileAliceBelowEpoch10 s Q && !(Q == Party.A && (s.st Party.A).chainEpochs.contains 0)) =
        SM.noAliceCorrWhileAliceBelowEpoch10 s Q := by
      cases Q with
      | B => simp [SM.noAliceCorrWhileAliceBelowEpoch10]
      | A =>
        by_cases h10 : s.epoch .A < 10
        · simp [SM.noAliceCorrWhileAliceBelowEpoch10, h10]
        · have hge0 := hspk (Nat.le_of_not_lt h10)
          rw [hge0]; simp [SM.noAliceCorrWhileAliceBelowEpoch10, h10]
    simp only [hcorr]

end ConfigD0

@[expose] def sampleWindowCoin (w : Bool) : ProbComp BV256 :=
  if w then unif256 else pure 0

@[expose] def withEagerCoins {α : Type} {ℓ : ℕ} (mir : MirGS ℓ)
    (f : (EC) → ProbComp α) : ProbComp α := do
  let cA ← sampleWindowCoin (inWin mir .A)
  let cB ← sampleWindowCoin (inWin mir .B)
  f (fun Q => match Q with | .A => cA | .B => cB)

@[expose] def updateEagerCoin (wasIn nowIn used : Bool) (old : BV256) : ProbComp BV256 :=
  if nowIn then
    if wasIn && !used then pure old
    else unif256
  else pure 0

private theorem evalDist_updateEagerCoin_unused (wasIn nowIn : Bool) (F : BV256 → ProbComp Bool) :
    𝒟[sampleWindowCoin wasIn >>= fun old => updateEagerCoin wasIn nowIn false old >>= F] =
    𝒟[sampleWindowCoin nowIn >>= F] := by
  cases wasIn <;> cases nowIn <;>
    simp [sampleWindowCoin, updateEagerCoin, OracleComp.evalDist_bind_const]

@[expose] def updateAllEagerCoins {ℓ : ℕ}
    (mir mir' : MirGS ℓ)
    (used : Party → Bool) (ec : EC) : ProbComp (EC) := do
  let cA' ← updateEagerCoin (inWin mir .A) (inWin mir' .A) (used .A) (ec .A)
  let cB' ← updateEagerCoin (inWin mir .B) (inWin mir' .B) (used .B) (ec .B)
  return fun P => match P with | .A => cA' | .B => cB'

local macro "uEC" : term => `(updateAllEagerCoins)

theorem evalDist_withEagerCoins_unused {ℓ : ℕ} (mir mir' : MirGS ℓ) (F : (EC) → ProbComp Bool) :
    𝒟[withEagerCoins mir (fun ec => uEC mir mir' (fun _ => false) ec >>= F)] =
    𝒟[withEagerCoins mir' F] := by
  unfold withEagerCoins updateAllEagerCoins; simp only [bind_assoc, pure_bind]
  refine (evalDist_bind_congr (sampleWindowCoin (inWin mir .A)) _
    (fun cA => updateEagerCoin (inWin mir .A) (inWin mir' .A) false cA >>= fun cA' =>
      sampleWindowCoin (inWin mir' .B) >>= fun cB' =>
        F (fun Q => match Q with | .A => cA' | .B => cB')) fun cA => ?_).trans
    (evalDist_updateEagerCoin_unused _ _ _)
  rw [OracleComp.evalDist_bind_bind_swap (sampleWindowCoin (inWin mir .B))
    (updateEagerCoin (inWin mir .A) (inWin mir' .A) false cA)]
  exact evalDist_bind_congr _ _ _ fun _ => evalDist_updateEagerCoin_unused _ _ _

private theorem evalDist_withEagerCoins_used {ℓ : ℕ} (Q : Party) (mir : MirGS ℓ)
    (mir' : BV256 → MirGS ℓ) (hQ : inWin mir Q = true) (G : BV256 → (EC) → ProbComp Bool) :
    𝒟[withEagerCoins mir (fun ec =>
    uEC mir (mir' (ec Q)) (· == Q) ec >>= fun ec' => G (ec Q) ec')] =
    𝒟[unif256 >>= fun c_cka => withEagerCoins (mir' c_cka) (fun ec' => G c_cka ec')] := by
  unfold withEagerCoins updateAllEagerCoins
  cases Q with
  | A =>
    rw [hQ]
    simp only [beq_self_eq_true, show (Party.B == Party.A) = false from rfl, bind_assoc, pure_bind]
    refine evalDist_bind_congr (sampleWindowCoin true) _ _ fun cA => ?_
    rw [OracleComp.evalDist_bind_bind_swap (sampleWindowCoin (inWin mir .B))
      (updateEagerCoin true (inWin (mir' cA) .A) true cA)]
    exact evalDist_bind_congr _ _ _ fun _ => evalDist_updateEagerCoin_unused _ _ _
  | B =>
    rw [hQ]
    simp only [beq_self_eq_true, show (Party.A == Party.B) = false from rfl, bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_bind_swap (sampleWindowCoin (inWin mir .A)) (sampleWindowCoin true)]
    refine evalDist_bind_congr (sampleWindowCoin true) _ _ fun cB => ?_
    exact evalDist_updateEagerCoin_unused _ _ _

theorem evalDist_withEagerCoins_bind_swap {γ : Type} {ℓ : ℕ} (mir : MirGS ℓ) (N : ProbComp γ)
    (H : γ → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec => N >>= fun x => H x ec)] =
    𝒟[N >>= fun x => withEagerCoins mir (fun ec => H x ec)] := by
  unfold withEagerCoins; dsimp only
  rw [evalDist_bind_congr (sampleWindowCoin (inWin mir .A)) _ _
    fun _ => OracleComp.evalDist_bind_bind_swap (sampleWindowCoin (inWin mir .B)) N _]
  exact OracleComp.evalDist_bind_bind_swap (sampleWindowCoin (inWin mir .A)) N _

theorem evalDist_withEagerCoins_step_unused {β : Type} {ℓ : ℕ} (mir : MirGS ℓ) (M : ProbComp β)
    (mir' : β → MirGS ℓ) (G : β → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec => M >>= fun r =>
    uEC mir (mir' r) (fun _ => false) ec >>= fun ec' => G r ec')] =
    𝒟[M >>= fun r => withEagerCoins (mir' r) (G r)] := by
  rw [evalDist_withEagerCoins_bind_swap mir M]
  exact evalDist_bind_congr M _ _ fun r => evalDist_withEagerCoins_unused mir (mir' r) (G r)

theorem evalDist_withEagerCoins_step_used {γ β : Type} {ℓ : ℕ} (Q : Party) (mir : MirGS ℓ)
    (hQ : inWin mir Q = true) (N : ProbComp γ) (f : γ → BV256 → β) (mir' : β → MirGS ℓ)
    (G : β → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec => N >>= fun x =>
        let r := f x (ec Q)
        uEC mir (mir' r) (· == Q) ec >>= fun ec' =>
        G r ec')] =
      𝒟[N >>= fun x =>
        unif256 >>= fun c_cka =>
        let r := f x c_cka
        withEagerCoins (mir' r) (G r)] := by
  rw [evalDist_withEagerCoins_bind_swap mir N]
  exact evalDist_bind_congr N _ _ fun x =>
    evalDist_withEagerCoins_used Q mir (fun c => mir' (f x c)) hQ (fun c ec' => G (f x c) ec')

theorem evalDist_withEagerCoins_unused_pair {α σ : Type} {ℓ : ℕ} (mir : MirGS ℓ)
    (M : ProbComp (α × (SSt ℓ × σ)))
    (G : α → (SSt ℓ × σ) → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec =>
    (M >>= fun res => uEC mir res.2.1.mir (fun _ => false) ec >>= fun ec' =>
    pure (res.1, (res.2, ec'))) >>= fun r => G r.1 r.2.1 r.2.2)] =
    𝒟[M >>= fun r => withEagerCoins r.2.1.mir (G r.1 r.2)] := by
  simp only [bind_assoc, pure_bind]
  exact evalDist_withEagerCoins_step_unused mir M (fun res => res.2.1.mir) (fun res => G res.1 res.2)

theorem evalDist_withEagerCoins_used_pair {γ α σ : Type} {ℓ : ℕ} (Q : Party) (mir : MirGS ℓ)
    (hQ : inWin mir Q = true) (N : ProbComp γ) (f : γ → BV256 → α × (SSt ℓ × σ))
    (G : α → (SSt ℓ × σ) → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec =>
    (N >>= fun x =>
          let res := f x (ec Q)
          uEC mir res.2.1.mir (· == Q) ec >>= fun ec' =>
          pure (res.1, (res.2, ec'))) >>= fun r =>
        G r.1 r.2.1 r.2.2)] =
      𝒟[(N >>= fun x =>
          unif256 >>= fun c_cka =>
          pure (f x c_cka)) >>= fun r =>
        withEagerCoins r.2.1.mir (G r.1 r.2)] := by
  simp only [bind_assoc, pure_bind]
  exact evalDist_withEagerCoins_step_used Q mir hQ N f (fun res => res.2.1.mir) (fun res => G res.1 res.2)

theorem evalDist_withEagerCoins_used_pair_pure {α σ : Type} {ℓ : ℕ} (Q : Party) (mir : MirGS ℓ)
    (hQ : inWin mir Q = true) (f : BV256 → α × (SSt ℓ × σ))
    (G : α → (SSt ℓ × σ) → (EC) → ProbComp Bool) : 𝒟[withEagerCoins mir (fun ec =>
    (let res := f (ec Q);
          uEC mir res.2.1.mir (· == Q) ec >>= fun ec' =>
          pure (res.1, (res.2, ec'))) >>= fun r =>
        G r.1 r.2.1 r.2.2)] =
      𝒟[(unif256 >>= fun c_cka =>
          pure (f c_cka)) >>= fun r =>
        withEagerCoins r.2.1.mir (G r.1 r.2)] := by
  simpa only [pure_bind] using
    evalDist_withEagerCoins_used_pair Q mir hQ (pure ()) (fun _ => f) G

theorem evalDist_withEagerCoins_const {ℓ : ℕ} (mir : MirGS ℓ) (M : ProbComp Bool) :
    𝒟[withEagerCoins mir (fun _ => M)] = 𝒟[M] := by
  unfold withEagerCoins; rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]

@[expose] def ValidEagerCoins {ℓ : ℕ} (mir : MirGS ℓ) (ec : EC) : Prop :=
  ∀ R, inWin mir R = false → ec R = 0

private theorem updateEagerCoin_self_unused (w : Bool) (old : BV256) (h : w = false → old = 0) :
    updateEagerCoin w w false old = pure old := by
  cases w <;> simp [updateEagerCoin, h]

theorem updateAllEagerCoins_self_unused {ℓ : ℕ} (mir : MirGS ℓ)
    (ec : EC) (hec : ValidEagerCoins mir ec) :
    uEC mir mir (fun _ => false) ec = pure ec := by
  unfold updateAllEagerCoins
  rw [updateEagerCoin_self_unused _ _ (hec .A), updateEagerCoin_self_unused _ _ (hec .B)]
  simp only [pure_bind]; congr 1; funext R; cases R <;> rfl

theorem validEagerCoins_of_mem_support_updateAllEagerCoins {ℓ : ℕ} (mir mir' : MirGS ℓ)
    (used : Party → Bool) (ec ec' : EC) (h : ec' ∈ support (uEC mir mir' used ec)) :
    ValidEagerCoins mir' ec' := by
  unfold updateAllEagerCoins at h
  rcases (MonadAttach.mem_support_bind ..).1 h with ⟨cA', hcA', h⟩
  rcases (MonadAttach.mem_support_bind ..).1 h with ⟨cB', hcB', h⟩
  simp only [support_pure, Set.mem_singleton_iff] at h; subst h
  intro R hR
  cases R <;> (dsimp only; unfold updateEagerCoin at hcA' hcB'; simp [hR] at hcA' hcB' ⊢; assumption)

theorem updateAllEagerCoins_same_inWin {ℓ : ℕ} (mir mir' : MirGS ℓ) (ec : EC)
    (hA : inWin mir' .A = inWin mir .A) (hB : inWin mir' .B = inWin mir .B)
    (hec : ValidEagerCoins mir ec) : uEC mir mir' (fun _ => false) ec = pure ec := by
  unfold updateAllEagerCoins
  rw [hA, hB, updateEagerCoin_self_unused _ _ (hec .A), updateEagerCoin_self_unused _ _ (hec .B)]
  simp only [pure_bind]; congr 1; funext R; cases R <;> rfl

theorem updateAllEagerCoins_send_inWin {ℓ : ℕ} (Q : Party) (mir mir' : MirGS ℓ) (ec : EC)
    (hQ : inWin mir Q = true) (hQ' : inWin mir' Q = false) (hO : inWin mir' Q.other = inWin mir Q.other)
    (hec : ValidEagerCoins mir ec) :
    uEC mir mir' (· == Q) ec = pure (fUpd ec Q 0) ∧
    ValidEagerCoins mir' (fUpd ec Q 0) := by
  refine ⟨?_, fun R hR => ?_⟩
  · unfold updateAllEagerCoins
    cases Q <;>
      (dsimp only [Party.other] at hO; rw [hQ, hQ', hO]
       simp only [beq_self_eq_true, show (Party.B == Party.A) = false from rfl, show (Party.A == Party.B) = false from rfl]
       rw [show updateEagerCoin true false true _ = pure 0 from rfl, updateEagerCoin_self_unused _ _ (hec _)]
       simp only [pure_bind]; congr 1; funext R; cases R <;> rfl)
  · by_cases hRQ : R = Q
    · subst hRQ; simp [Function.update_self]
    · have hRO : R = Q.other := by cases Q <;> cases R <;> first | contradiction | rfl
      subst hRO; rw [Function.update_of_ne hRQ]; exact hec Q.other (hO ▸ hR)

theorem updateAllEagerCoins_enter_inWin {ℓ : ℕ} (Q : Party) (mir mir' : MirGS ℓ) (ec : EC)
    (hQ : inWin mir Q = false) (hQ' : inWin mir' Q = true) (hO : inWin mir' Q.other = inWin mir Q.other)
    (hec : ValidEagerCoins mir ec) : uEC mir mir' (fun _ => false) ec =
    (unif256 >>= fun c_new => pure (fUpd ec Q c_new)) ∧
    ∀ c_new, ValidEagerCoins mir' (fUpd ec Q c_new) := by
  refine ⟨?_, fun c_new R hR => ?_⟩
  · unfold updateAllEagerCoins
    cases Q <;>
      (dsimp only [Party.other] at hO; rw [hQ, hQ', hO]
       rw [show updateEagerCoin false true false _ = unif256 from rfl,
         updateEagerCoin_self_unused _ _ (hec _)]
       simp only [bind_assoc, pure_bind]; congr 1; funext c_new; congr 1; funext R; cases R <;> rfl)
  · by_cases hRQ : R = Q
    · subst hRQ; rw [hQ'] at hR; cases hR
    · have hRO : R = Q.other := by cases Q <;> cases R <;> first | contradiction | rfl
      subst hRO; rw [Function.update_of_ne hRQ]; exact hec Q.other (hO ▸ hR)

@[expose] def simCorrPure (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (Q : Party) (st : SSt ℓ × Fig8GS Pt ℓ) : Option (GhostState PQ) ×
    (SSt ℓ × Fig8GS Pt ℓ) :=
  let s := st.1
  let s_fig8 := st.2
  if s.stopped then (none, st)
  else if s.mir.win || !(s.mir.corrAllowed Q) || inWin s.mir Q || !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q) then
    (none, st)
  else
    let z := corrPure Q s_fig8
    match z.1 with
    | none => (none, (s, z.2))
    | some figSt =>
      let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
          match figSt.γ with
          | .exp x => fUpd s.chains Party.A ((s.chains Party.A).map fun g =>
              if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => s.chains
        else s.chains
      (some (LibsignalSim.toGhost (P := P) { s with chains } Q figSt),
       ({ s with mir := s.mir.afterCorr Q, chains }, z.2))

section OnAccSec
variable {ℓ : ℕ} (qep : ℕ) (Q : Party) (w : Bytes) (isDel : Bool)

@[expose] def onAcceptPure (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (s : SSt ℓ) : Option (SM.RecvResult (Plain ℓ)) × SSt ℓ :=
  let cs := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => LibsignalSim.pushChain (s.chains Q) (LibsignalSim.GhostChain.accept ⟨some T, t, 0, []⟩ i)
  let s' := { s with chains := fUpd s.chains Q cs, pq := fUpd s.pq Q pq',
                     unackA := s.unackA && Q != Party.A }
  if isDel then
    match s.mir.inTransit Q.other w with
    | none => (none, s)
    | some r =>
      (some (.accepted t i (if s.mir.chall.contains r.pos then none else some m)),
       { s' with mir := s.mir.accept Q () r.pos })
  else
    if qep + 1 < t then (some .rejected, s)
    else
      let pos : SM.Pos := ⟨Q.other, t, i⟩
      if s.mir.trivial 3 pos then
        (some (.accepted t i (some m)), { s' with mir := s.mir.accept Q () pos })
      else
        (some .rejected, { s with mir := { s.mir with win := true } })

theorem onAccept_run_eq (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (s : SSt ℓ) : (onAccept (Pt := Pt) (qep := qep) Q w isDel t i m ci? T pq').run s =
      pure (onAcceptPure qep Q w isDel t i m ci? T pq' s) := by
  unfold onAccept onAcceptPure
  cases isDel with
  | true =>
    cases ci? <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, ite_true] <;>
      (cases htr : s.mir.inTransit Q.other w <;> simp [htr, putS, StateT.run_bind, StateT.run_set])
  | false =>
    cases ci? <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_eq_true, ite_false] <;>
      (by_cases hgt : qep + 1 < t
       · simp [hgt]
       · simp only [hgt, ite_false]
         by_cases htriv : s.mir.trivial 3 ⟨Q.other, t, i⟩ <;> simp [htriv, putS, StateT.run_bind, StateT.run_set])

@[expose] def onAnswerPure (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SSt ℓ) :
    Option (SM.RecvResult (Plain ℓ)) × SSt ℓ :=
  match res with
  | some (.accepted t i pm) =>
    onAcceptPure qep Q w isDel t i ((pm.map (·.2)).getD default) ci? T pq' s
  | _ => (some .rejected, s)

theorem onAnswer_run_eq (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SSt ℓ) :
    (onAnswer (Pt := Pt) (qep := qep) Q w isDel ci? T pq' res).run s =
      pure (onAnswerPure qep Q w isDel ci? T pq' res s) := by
  unfold onAnswer onAnswerPure
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · rfl
  · rfl
  · exact onAccept_run_eq qep Q w isDel t i ((pm.map (·.2)).getD default) ci? T pq' s

theorem onAnswerPure_stopped (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) (s : SSt ℓ) :
    (onAnswerPure qep Q w isDel ci? T pq' res s).2.stopped = s.stopped := by
  unfold onAnswerPure onAcceptPure
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · rfl
  · rfl
  · dsimp only; split
    · cases s.mir.inTransit Q.other w <;> rfl
    · split
      · rfl
      · split <;> rfl

end OnAccSec

section RecvCoinSec
variable (P : Params PQ PQC) {ℓ : ℕ} (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)

@[expose] def simRecvUsesCoin (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SSt ℓ × Fig8GS Pt ℓ) : Bool :=
  let s := st.1
  let s_fig8 := st.2
  if s.stopped then false
  else if s.mir.win then false
  else if isDel && (s.mir.inTransit Q.other w).isNone then false
  else if !isDel && ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3)
      || !(ratchetKeyAdmissible P.codec decT encT w)) then false
  else if w.length < 9 then false
  else
    let ser := w.take (w.length - 8)
    match (signalWireCodec P.codec).parse ser with
    | none => false
    | some (h, _) =>
      if !(addressCheckPasses h.addresses (P.expectedAddrs Q)) then false
      else match P.spqr.recv (s.pq Q) h.pqRatchet with
      | .error _ => false
      | .ok _ =>
        let honestC := (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
        let T? := decT h.senderRatchetKey
        let spkAmb := Q == Party.A && (s.chains Q).any (·.key.isNone)
        match (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
        | some _ => false
        | none =>
          if (honestC.map fun c => decide (c.1.1 ≠ s.mir.epoch Q + 1)) == some true then false
          else if T? == some 0 then false
          else
            let amb := inWin s.mir Q || spkAmb
            if amb && k == some s.amb then
              if !(inWin s.mir Q) then false else !s_fig8.win
            else false

local macro "usesC" k:term:max Q:term:max w:term:max isDel:term:max st:term:max : term =>
  `(simRecvUsesCoin P encT decT $k $Q $w $isDel $st)

theorem inWin_of_simRecvUsesCoin (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SSt ℓ × Fig8GS Pt ℓ) (h : usesC k Q w isDel st = true) :
    inWin st.1.mir Q = true := by
  by_contra hnot
  have hf : inWin st.1.mir Q = false := Bool.eq_false_iff.mpr hnot
  unfold simRecvUsesCoin at h; dsimp only at h; revert h
  repeat' (first | split | (intro h; simp [hf] at *))

theorem simRecvUsesCoin_of_win_true (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SSt ℓ × Fig8GS Pt ℓ) (hwin : st.2.win = true) : usesC k Q w isDel st = false := by
  by_contra hnot
  have ht := Bool.eq_true_of_not_eq_false hnot
  unfold simRecvUsesCoin at ht; dsimp only at ht; revert ht
  repeat' (first | split | (intro ht; simp [hwin] at *))

theorem simRecvUsesCoin_some_eq_none_of_not_div (idx : ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SSt ℓ × Fig8GS Pt ℓ) (hidx : idx ≠ st.1.amb) : usesC (some idx) Q w isDel st =
    usesC none Q w isDel st := by
  have hne : (some idx == some st.1.amb) = false := by simp [beq_eq_false_iff_ne, hidx]
  unfold simRecvUsesCoin; dsimp only
  simp only [hne, show ((none : Option ℕ) == some st.1.amb) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

end RecvCoinSec

@[expose] def spurPtStep (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (decT : PublicKey → Option Pt) {ℓ : ℕ}
    (Q : Party) (w : Bytes) (isDel : Bool) (c_cka : BV256)
    (st : SSt ℓ × Fig8GS Pt ℓ) : Bool :=
  if st.2.win || isDel || !inWin st.1.mir Q then false
  else match (st.2.st Q).γ with
  | .exp _ => false
  | .pub T_base =>
    if T_base = 0 then false
    else if w.length < 9 then false
    else match (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => false
    | some (h, _) =>
      match P.spqr.recv (st.1.pq Q) h.pqRatchet, decT h.senderRatchetKey with
      | .ok (_, salt), some T =>
        if T = 0 then false
        else spurBadSinglePt P encPt Dh Q (st.2.st Q).root T_base w salt T c_cka
      | _, _ => false

theorem spurPtStep_prob_le (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (decT : PublicKey → Option Pt) {ℓ : ℕ} (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SSt ℓ × Fig8GS Pt ℓ) : 𝒟[unif256 >>=
    fun c_cka => pure (spurPtStep P Dh encPt decT Q w isDel c_cka st)] {true} ≤
    spurUnitPt P.C.F encPt Dh := by
  have hbind : ∀ f : BV256 → Bool,
      𝒟[unif256] {x | f x = true} =
        𝒟[unif256 >>= fun x => pure (f x)] {true} := fun f => by
    rw [evalDist_bind_of_discrete, Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
      ← lintegral_indicator_one MeasurableSet.of_discrete]
    exact lintegral_congr fun x => by cases h : f x <;> simp [h]
  rw [← hbind]; unfold spurPtStep
  split
  · simp
  · cases (st.2.st Q).γ with
    | exp _ => simp
    | pub T_base =>
      dsimp only; split
      · simp
      · rename_i hT_base; split
        · simp
        · cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
          | none => simp
          | some hb =>
            rcases hb with ⟨h, _⟩; dsimp only
            cases P.spqr.recv (st.1.pq Q) h.pqRatchet with
            | error _ => simp
            | ok ps =>
              rcases ps with ⟨_, salt⟩
              cases decT h.senderRatchetKey with
              | none => simp
              | some T =>
                dsimp only; split
                · simp
                · rename_i hT
                  exact spurBadSinglePt_prob_le P encPt Dh Q (st.2.st Q).root T_base hT_base w salt T hT

section Sim9
variable {α γ : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ)

local notation "F8GS" => Fig8GS Pt ℓ
local notation "SPair" => SimState PQ Pt ℓ × F8GS
local notation "SPec" => SMSpec PQ ℓ PQC
local notation "SAdv" => SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes
local notation "f8sm" => lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
local notation "f8Impl" => unifLift F8GS + SM.oracleImpl f8sm 3 (qep + 1) SM.Config.h1
local macro "p9" f:term:max : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
local macro "usesC" k:term:max Q:term:max w:term:max isDel:term:max st:term:max : term =>
  `(simRecvUsesCoin P encT decT $k $Q $w $isDel $st)
local macro "qInl" u:term:max : term => `(liftM (OracleSpec.query (spec := unifSpec + SPec) (.inl $u)))
local macro "qInr" q:term:max : term => `(liftM (OracleSpec.query (spec := unifSpec + SPec) (.inr $q)))
local macro "wrapU" m:term:max st:term:max ec:term:max : term =>
  `($m >>= fun res => uEC ($st).1.mir res.2.1.mir (fun _ => false) $ec >>= fun ec' => pure (res.1, (res.2, ec')))
local macro "wrapQ" q:term:max res:term:max st:term:max ec:term:max : term =>
  `(uEC ($st).1.mir ($res).2.1.mir (· == $q) $ec >>= fun ec' => pure (($res).1, (($res).2, ec')))
local macro "sendCore" impl:term:max Q:term:max m0:term:max chal:term:max s1:term:max rq:term:max rc:term:max st:term:max : term =>
  `((simulateQ $impl ((match (mkPub (P := P) ($st).1 $Q $rq
      (if ($s1).epoch $Q ≠ ($st).1.mir.epoch $Q then BitVec.ofNat 32 (($st).1.mir.idx $Q - 1) else ($st).1.pn $Q)) with
    | none => pure none
    | some (pq', pub) => do
      let res ← match ($chal) with
        | none => liftQ (SM.transmitQuery (St := Fig8St Pt) $Q (pub, $m0) $rc)
        | some m₁ => liftQ (SM.challQuery (St := Fig8St Pt) $Q (pub, $m0) (pub, m₁) $rc)
      match res with
      | none => pure none
      | some c =>
        let w := toWire c
        let rec' : SM.Record (Plain ℓ) Bytes := ⟨⟨$Q, ($s1).epoch $Q, ($s1).idx $Q + 1⟩, $m0, w⟩
        putS { ($st).1 with
          mir := ($s1).record 3 $Q () rec' ($chal).isSome,
          pq := fUpd ($st).1.pq $Q pq',
          pn := fUpd ($st).1.pn $Q
            (if ($s1).epoch $Q ≠ ($st).1.mir.epoch $Q then BitVec.ofNat 32 (($st).1.mir.idx $Q - 1) else ($st).1.pn $Q),
          honest := (w, c) :: ($st).1.honest }
        pure (some w)).run ($st).1)).run ($st).2 >>= (fun x => pure (x.1.1, (x.1.2, x.2))))

@[expose] def stepSimNone (q : (SPec).Domain) (st : SPair) : ProbComp ((SPec).Range q × (SPair)) :=
  let sm := f8sm
  let impl := unifLift ((F8GS)) +
    SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
  (simulateQ impl ((simImpl P Dh encT decT qep none (.inr q)).run st.1)).run st.2 >>=
    fun r => pure (r.1.1, (r.1.2, r.2))

local notation "stepSN" => stepSimNone P ℓ Dh encPt encT decT idOf lam qep

private theorem stepSimNone_corr_eq (Q : Party) (st : SPair) : stepSN (.inr Q) st =
    pure (simCorrPure P Dh encT Q st) := by
  let sm := f8sm
  let impl := unifLift ((F8GS)) +
    SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
  change (simulateQ impl ((LibsignalSim.guard (simCorr (P := P) (Dh := Dh) (encT := encT) Q)).run st.1)).run st.2 >>=
    (fun r => pure (r.1.1, (r.1.2, r.2))) = pure (simCorrPure P Dh encT Q st)
  unfold LibsignalSim.guard simCorr simCorrPure
  stGet
  by_cases hstop : st.1.stopped
  · simp [hstop]
  · simp only [hstop, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : st.1.mir.win || !(st.1.mir.corrAllowed Q) || inWin st.1.mir Q || !(SM.noAliceCorrWhileAliceBelowEpoch10 st.1.mir Q)
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ite_false, liftQ,
        StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
      rw [simulateQ_corrQuery_run]
      cases h : (corrPure Q st.2).1 with
      | none => simp [h, sm]
      | some figSt => cases hγ : figSt.γ <;> simp [h, hγ, hstop, sm, putS, StateT.run_bind, StateT.run_set]

@[expose] def simSendStep (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : MirGS ℓ) (rq : PQC) (c_cka : BV256) (st : SPair) : Option Bytes × (SPair) :=
  let s := st.1
  let s_fig8 := st.2
  let sm := f8sm
  let pn := if s₁.epoch Q ≠ s.mir.epoch Q then BitVec.ofNat 32 (s.mir.idx Q - 1) else s.pn Q
  match mkPub (P := P) s Q rq pn with
  | none => (none, st)
  | some (pq', pub) =>
    let z := match chal with
      | none => transmitPure sm 3 (qep + 1) Q (pub, m₀) c_cka bad s_fig8
      | some m₁ => challPure sm 3 (qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) c_cka bad s_fig8
    match z.1 with
    | none => (none, (s, z.2))
    | some c =>
      let w := toWire c
      let rec' : SM.Record (Plain ℓ) (Bytes) := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩
      let mir' := s₁.record 3 Q () rec' chal.isSome
      (some w, ({ s with mir := mir', pq := fUpd s.pq Q pq',
                         pn := fUpd s.pn Q pn, honest := (w, c) :: s.honest }, z.2))

local notation "sendS" => simSendStep P ℓ Dh encPt encT idOf lam qep

private theorem stepSim_send_run_eq (hS : ∀ st r, (P.spqr.send st r).isSome)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) (st : SPair)
    (hwin : st.2.win = false) :
    let sm := f8sm
    let impl := unifLift ((F8GS)) +
      SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
    (simulateQ impl ((LibsignalSim.guard (simSend (P := P) (qep := qep) Q m₀ chal r)).run st.1)).run st.2 >>=
      (fun x => pure (x.1.1, (x.1.2, x.2))) =
    if st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q) then pure (none, st)
    else match st.1.mir.epMgmt 3 qep Q r.isSome with
    | none => pure (none, st)
    | some s₁ =>
      if chal.isSome && !(s₁.safeCh 3 Q) then pure (none, st)
      else
        (samPQC r) >>= fun rq =>
        unif256 >>= fun c_cka =>
        pure (sendS Q m₀ chal r.isSome s₁ rq c_cka st) := by
  intro sm impl
  unfold LibsignalSim.guard simSend
  stGet
  by_cases hstop : st.1.stopped
  · simp [hstop]
  · rw [ite_eq_right hstop]
    conv_rhs => rw [Bool.eq_false_iff.2 hstop]
    simp only [Bool.false_or, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hmir : st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q)
    · simp [hmir]
    · iteF hmir
      cases hep : st.1.mir.epMgmt 3 qep Q r.isSome with
      | none => simp [hep]
      | some s₁ =>
        simp only [hep]
        by_cases hch : chal.isSome && !(s₁.safeCh 3 Q)
        · simp [hch]
        · iteF hch
          have hcore : ∀ (rq : PQC) (r_c : Option BV256),
              sendCore impl Q m₀ chal s₁ rq r_c st =
              SM.samIfNec r_c >>= fun cb =>
                pure (sendS Q m₀ chal cb.2 s₁ rq cb.1 st) := by
            intro rq r_c
            have hmk : (mkPub (P := P) st.1 Q rq
                (if s₁.epoch Q ≠ st.1.mir.epoch Q then BitVec.ofNat 32 (st.1.mir.idx Q - 1) else st.1.pn Q)).isSome := by
              simp [mkPub, hS]
            rcases Option.isSome_iff_exists.mp hmk with ⟨⟨pq', pub⟩, hmk⟩
            unfold simSendStep; simp only [hmk]
            cases chal <;>
              (simp only [liftQ, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
                 Function.comp_apply, bind_assoc, pure_bind]
               first | rw [simulateQ_transmitQuery_run] | rw [simulateQ_challQuery_run]
               simp only [hwin, Bool.false_eq_true, ite_false, bind_assoc]
               congr 1; funext cb
               split <;> (rename_i hz; simp [hz, sm, putS, StateT.run_bind, StateT.run_set, Option.isSome]))
          cases r with
          | some rq =>
            simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc]
            rw [simulateQ_coin_run]; simp only [bind_assoc, pure_bind]
            congr 1; funext c_cka
            have hc := hcore rq (some c_cka)
            simp only [SM.samIfNec, pure_bind, Option.isSome] at hc ⊢; exact hc
          | none =>
            simp only [pure_bind, bind_assoc]
            rw [simulateQ_coin_run]; simp only [bind_assoc, pure_bind]
            congr 1; funext rq
            have hc := hcore rq none
            simp only [SM.samIfNec, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, Option.isSome] at hc ⊢
            exact hc

@[expose] def simRecvStep (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool) (c_cka : BV256)
    (st : SPair) : Option (SM.RecvResult (Plain ℓ)) × (SPair) :=
  let s := st.1
  let s_fig8 := st.2
  let sm := f8sm
  if s.stopped then (none, st)
  else if s.mir.win then (none, st)
  else if isDel && (s.mir.inTransit Q.other w).isNone then (none, st)
  else if !isDel && ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3)
      || !(ratchetKeyAdmissible P.codec decT encT w)) then (none, st)
  else if w.length < 9 then (some .rejected, st)
  else
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    match (signalWireCodec P.codec).parse ser with
    | none => (some .rejected, st)
    | some (h, _) =>
      if !(addressCheckPasses h.addresses (P.expectedAddrs Q)) then (some .rejected, st)
      else match P.spqr.recv (s.pq Q) h.pqRatchet with
      | .error _ => (some .rejected, st)
      | .ok (pq', salt) =>
        let i := h.counter.toNat + 1
        let honestC := (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
        let mkC (t : ℕ) (T : Option Pt) : Fig8C Pt :=
          match honestC with
          | some c =>
            if c.2.2.2 = effectiveHkdfSalt32 salt then c else ((t, T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
          | none => ((t, T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
        let T? := decT h.senderRatchetKey
        let spkAmb := Q == Party.A && (s.chains Q).any (·.key.isNone)
        match (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
        | some ci =>
          let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
          if g.rejects i then (some .rejected, st)
          else
            let z := fwdPure sm 3 (qep + 1) SM.Config.h1 s Q (mkC g.epoch T?) s_fig8
            let a := onAnswerPure qep Q w isDel (some ci) h.senderRatchetKey pq' z.1 s
            (a.1, (a.2, z.2))
        | none =>
          if (honestC.map fun c => decide (c.1.1 ≠ s.mir.epoch Q + 1)) == some true then
            (some .rejected, st)
          else if T? == some 0 then (some .rejected, st)
          else
            let amb := inWin s.mir Q || spkAmb
            let s₁ := if amb then { s with amb := s.amb + 1 } else s
            if amb && k == some s.amb then
              (none, ({ s₁ with stopped := true },
                { s_fig8 with win :=
                    if usesC k Q w isDel st then
                      spurPtStep P Dh encPt decT Q w isDel c_cka st
                    else false }))
            else
              if inWin s.mir Q || 25000 < i - 1 || 2 ^ 32 ≤ i then (some .rejected, (s₁, s_fig8))
              else match T? with
              | none => (some .rejected, (s₁, s_fig8))
              | some T =>
                let z := fwdPure sm 3 (qep + 1) SM.Config.h1 s₁ Q (mkC (s.mir.epoch Q + 1) (some T)) s_fig8
                let a := onAnswerPure qep Q w isDel none h.senderRatchetKey pq' z.1 s₁
                (a.1, (a.2, z.2))

local notation "recvS" => simRecvStep P ℓ Dh encPt encT decT idOf lam qep

private theorem stepSim_recv_run_eq_none (Q : Party) (w : Bytes) (isDel : Bool) (st : SPair) :
    let sm := f8sm
    let impl := unifLift ((F8GS)) +
      SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
    (simulateQ impl ((LibsignalSim.guard (simRecv (P := P) (encT := encT) (decT := decT) (qep := qep) (k := none) Q w isDel)).run st.1)).run st.2 >>=
      (fun x => pure (x.1.1, (x.1.2, x.2))) =
    if usesC none Q w isDel st then
      unif256 >>= fun c_cka =>
      pure (recvS none Q w isDel c_cka st)
    else
      pure (recvS none Q w isDel 0 st) := by
  intro sm impl
  rcases st with ⟨⟨mir, pq, pn, unackA, honest, chains, amb, stopped⟩, s_fig8⟩
  have hnone_beq : ((none : Option ℕ) == some amb) = false := rfl
  unfold LibsignalSim.guard simRecv simRecvUsesCoin simRecvStep
  dsimp only; stGet
  cases stopped
  · simp only [Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hmir : mir.win; · simp [hmir]
    iteF hmir
    by_cases hdel : isDel && (mir.inTransit Q.other w).isNone; · simp [hdel]
    iteF hdel
    by_cases hinj : !isDel && ((mir.inTransit Q.other w).isSome || !(mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w)); · simp [hinj]
    iteF hinj
    by_cases hlen : w.length < 9; · simp [hlen]
    simp only [hlen, ite_false]
    cases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => simp
    | some hp =>
      rcases hp with ⟨h, _⟩; dsimp only
      by_cases haddr : !(addressCheckPasses h.addresses (P.expectedAddrs Q)); · simp [haddr]
      iteF haddr
      cases hspqr : P.spqr.recv (pq Q) h.pqRatchet with
      | error _ => simp
      | ok ps =>
        rcases ps with ⟨pq', salt⟩; dsimp only
        cases hhon : honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;>
          simp only [Option.map_none, Option.map_some]
        all_goals
          cases hci : (chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
          | some ci =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hrej : ((chains Q)[ci]?.getD ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1)
            · simp [List.getD_eq_getElem?_getD, hrej]
            · simp only [List.getD_eq_getElem?_getD, hrej, Bool.false_eq_true, ite_false]
              rw [simulateQ_fwd_run]; simp only [onAnswer_run_eq, StateT.run_pure, simulateQ_pure, pure_bind, sm]
          | none =>
            dsimp only
            by_cases hev : (((honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                fun c => decide (c.1.1 ≠ mir.epoch Q + 1)) == some true
            · simp only [hhon, Option.map_none, Option.map_some] at hev
              simp only [hev, ite_true, StateT.run_pure, simulateQ_pure, pure_bind, Bool.false_eq_true, ite_false]
            · simp only [hhon, Option.map_none, Option.map_some] at hev; iteF hev
              by_cases hzero : decT h.senderRatchetKey == some 0; · simp [hzero]
              iteF hzero
              by_cases hamb : inWin mir Q || (Q == Party.A && (chains Q).any (·.key.isNone)) <;>
                (simp only [hamb, Bool.true_and, Bool.false_and, ite_true, putS, StateT.run_bind,
                   StateT.run_set, pure_bind, hnone_beq, Bool.false_eq_true, ite_false]
                 by_cases hcond : inWin mir Q || 25000 < h.counter.toNat + 1 - 1 || 2 ^ 32 ≤ h.counter.toNat + 1
                 · simp only [hcond, ite_true, StateT.run_pure, simulateQ_pure, pure_bind]
                 · iteF hcond
                   cases hT : decT h.senderRatchetKey with
                   | none => simp only [hT, StateT.run_pure, simulateQ_pure, pure_bind]
                   | some T =>
                     simp only [hT]; rw [simulateQ_fwd_run]
                     simp only [onAnswer_run_eq, StateT.run_pure, simulateQ_pure, pure_bind, sm])
  · simp

@[expose] def stepSim (k : Option ℕ) (q : (SPec).Domain) (st : SPair) : ProbComp ((SPec).Range q ×
    (SPair)) :=
  match k with
  | none => stepSN q st
  | some _ =>
    match q with
    | .inl (.inl (.inr (Q, w))) =>
      if usesC k Q w true st then
        unif256 >>= fun c_cka =>
        pure (recvS k Q w true c_cka st)
      else
        pure (recvS k Q w true 0 st)
    | .inl (.inr (Q, w)) =>
      if usesC k Q w false st then
        unif256 >>= fun c_cka =>
        pure (recvS k Q w false c_cka st)
      else
        pure (recvS k Q w false 0 st)
    | q' =>
      stepSN q' st

local notation "stepS" => stepSim P ℓ Dh encPt encT decT idOf lam qep

@[expose] def simStepImpl (k : Option ℕ) : QueryImpl (SPec) (StateT (SPair) ProbComp) :=
  fun q => StateT.mk fun st => stepS k q st

local notation "simStepI" => simStepImpl P ℓ Dh encPt encT decT idOf lam qep

@[expose] def runSim (k : Option ℕ) (oa : SAdv α) (st : SPair) : ProbComp (α × (SPair)) :=
  let impl := unifLift ((SPair)) +
    simStepI k
  (simulateQ impl oa).run st

local notation "runS" => runSim P ℓ Dh encPt encT decT idOf lam qep

private theorem runSim_inl_bind (k : Option ℕ) (u : unifSpec.Domain) (cont : unifSpec.Range u → SAdv α)
    (st : SPair) : runS k (qInl u >>= cont) st = (qUnif u) >>= fun x => runS k (cont x) st :=
  simulateQ_stateT_inl_bind (simStepI k) u cont st

private theorem runSim_inr_bind (k : Option ℕ) (q : (SPec).Domain) (cont : (SPec).Range q → SAdv α)
    (st : SPair) : runS k (qInr (q) >>= cont) st = stepS k q st >>= fun r => runS k (cont r.1) r.2 := by
  simp only [runSim, simStepImpl, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

private theorem runSim_none_eq (oa : SAdv α) (st : SPair) :
    let sm := f8sm
    let impl := unifLift ((F8GS)) +
      SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
    runS none oa st =
      (simulateQ impl ((simulateQ (simImpl P Dh encT decT qep none) oa).run st.1)).run st.2 >>=
        fun r => pure (r.1.1, (r.1.2, r.2)) := by
  intro sm impl
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [runSim]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      rw [runSim_inl_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
      have h1 : (liftM (simImpl (ℓ := ℓ) P Dh encT decT qep none (.inl u)) :
          StateT (SSt ℓ) (Fig8Comp Pt ℓ) (unifSpec.Range u)).run st.1 =
          ((liftM (OracleSpec.query (spec := unifSpec + SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BV256) (Fig8C Pt)) (.inl u)) :
            Fig8Comp Pt ℓ (unifSpec.Range u)) >>= fun x => pure (x, st.1)) := by
        simp [simImpl, liftQ, StateT.run_lift, map_eq_bind_pure_comp]
      rw [h1]; simp only [bind_assoc, pure_bind]
      rw [simulateQ_stateT_inl_bind (SM.oracleImpl sm 3 (qep + 1) SM.Config.h1) u _ st.2]
      simp only [bind_assoc]; congr 1; funext x; exact ih x st
    | inr q =>
      rw [runSim_inr_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind,
        simulateQ_bind, bind_assoc, pure_bind, stepSim, stepSimNone]
      congr 1; funext r; exact ih r.1.1 (r.1.2, r.2)

private theorem simRun_none_eq_runSim (A : LibAdv PQ PQC ℓ) (post : Bool → Bool × F8GS → Bool) :
    let sm := f8sm
    (unifB >>= fun b =>
      SM.run (f8sm) 3 (qep + 1) SM.Config.h1
        b (simRun P Dh encT decT qep none A) >>= fun z =>
        pure (post b z)) =
    (unifB >>= fun b =>
      ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
        ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
          runS none A
            (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), SM.initState sm k b) >>= fun z =>
            pure (post b (z.1, z.2.2))) := by
  intro sm
  simp only [runSim_none_eq]
  unfold SM.run simRun
  congr 1; funext b; simp only [bind_assoc]; congr 1; funext k
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  rw [Construction.AuthL11.simulateQ_liftM_run]
  simp only [bind_assoc, pure_bind]; rfl

theorem game_simRun_none_eq_runSim (A : LibAdv PQ PQC ℓ) :
    let sm := f8sm
    SM.game sm (2 + 1) (qep + 1) SM.Config.h1 (simRun P Dh encT decT qep none A) =
      (unifB >>= fun b =>
        ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k =>
          ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
            runS none A
              (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k b) >>= fun z =>
              pure (b == z.1 || z.2.2.win)) := by
  simpa [SM.game, bind_assoc] using
    (p9 simRun_none_eq_runSim) A (fun b z => b == z.1 || z.2.win)

theorem simNoneWinEvent_eq_runSim (A : LibAdv PQ PQC ℓ) :
    let sm := f8sm
    (p9 simNoneWinEvent) A =
      (unifB >>= fun b =>
        ($ᵗ (BV256 × BV256) : ProbComp _) >>= fun k_fig8 =>
          ($ᵗ BV256 : ProbComp _) >>= fun pqrKey =>
            runS none A
              (initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
               SM.initState sm k_fig8 b) >>= fun z =>
              pure z.2.2.win) := by
  simpa [simNoneWinEvent, bind_assoc] using
    (p9 simRun_none_eq_runSim) A (fun _ z => z.2.win)

theorem stepSim_corr_eq (k : Option ℕ) (Q : Party) (st : SPair) : stepS k (.inr Q) st =
    pure (simCorrPure P Dh encT Q st) := by
  cases k <;> exact (p9 stepSimNone_corr_eq) Q st

theorem stepSim_transmit_eq (k : Option ℕ)
    (hS : ∀ st r, (P.spqr.send st r).isSome)
    (Q : Party) (m₀ : Plain ℓ) (r : Option PQC)
    (st : SPair)
    (hwin : st.2.win = false) :
    stepS k (.inl (.inl (.inl (.inl (Q, m₀, r))))) st =
      if st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q) then pure (none, st)
      else match st.1.mir.epMgmt 3 qep Q r.isSome with
      | none => pure (none, st)
      | some s₁ =>
        (samPQC r) >>= fun rq =>
        unif256 >>= fun c_cka =>
        pure (sendS Q m₀ none r.isSome s₁ rq c_cka st) := by
  cases k <;>
    (have h := stepSim_send_run_eq P ℓ Dh encPt encT idOf lam qep hS Q m₀ none r st hwin
     simp only [Option.isSome, Bool.false_and, Bool.false_eq_true, ite_false] at h
     exact h)

theorem stepSim_chall_eq (k : Option ℕ)
    (hS : ∀ st r, (P.spqr.send st r).isSome)
    (Q : Party) (m₀ m₁ : Plain ℓ) (r : Option PQC)
    (st : SPair)
    (hwin : st.2.win = false) :
    stepS k (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) st =
      if st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q) then pure (none, st)
      else match st.1.mir.epMgmt 3 qep Q r.isSome with
      | none => pure (none, st)
      | some s₁ =>
        if !(s₁.safeCh 3 Q) then pure (none, st)
        else
          (samPQC r) >>= fun rq =>
          unif256 >>= fun c_cka =>
          pure (sendS Q m₀ (some m₁) r.isSome s₁ rq c_cka st) := by
  cases k <;>
    (have h := stepSim_send_run_eq P ℓ Dh encPt encT idOf lam qep hS Q m₀ (some m₁) r st hwin
     simp only [Option.isSome, Bool.true_and] at h
     exact h)

theorem stepSim_deliver_eq (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) :
    stepS k (.inl (.inl (.inr (Q, w)))) st = if usesC k Q w true st then unif256 >>= fun c_cka =>
    pure (recvS k Q w true c_cka st) else pure (recvS k Q w true 0 st) := by
  cases k with
  | none => exact (p9 stepSim_recv_run_eq_none) Q w true st
  | some _ => rfl

theorem stepSim_inject_eq (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) :
    stepS k (.inl (.inr (Q, w))) st = if usesC k Q w false st then unif256 >>= fun c_cka =>
    pure (recvS k Q w false c_cka st) else pure (recvS k Q w false 0 st) := by
  cases k with
  | none => exact (p9 stepSim_recv_run_eq_none) Q w false st
  | some _ => rfl

@[expose] def stepSimEagerTransmit (k : Option ℕ) (Q : Party) (m₀ : Plain ℓ) (r : Option PQC)
    (st : SPair) (ec : EC) : ProbComp (Option Bytes × ((SPair) × (EC))) :=
  if !st.2.win && inWin st.1.mir Q &&
      !(st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q)) then
    match st.1.mir.epMgmt 3 qep Q r.isSome with
    | some s₁ =>
      (samPQC r) >>= fun rq =>
      let res := sendS Q m₀ none r.isSome s₁ rq (ec Q) st
      wrapQ Q res st ec
    | none => wrapU (stepS k (.inl (.inl (.inl (.inl (Q, m₀, r))))) st) st ec
  else wrapU (stepS k (.inl (.inl (.inl (.inl (Q, m₀, r))))) st) st ec

@[expose] def stepSimEagerChall (k : Option ℕ) (Q : Party) (m₀ m₁ : Plain ℓ) (r : Option PQC)
    (st : SPair) (ec : EC) : ProbComp (Option Bytes × ((SPair) × (EC))) :=
  if !st.2.win && inWin st.1.mir Q &&
      !(st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q)) then
    match st.1.mir.epMgmt 3 qep Q r.isSome with
    | some s₁ =>
      if !(s₁.safeCh 3 Q) then wrapU (stepS k (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) st) st ec
      else
        (samPQC r) >>= fun rq =>
        let res := sendS Q m₀ (some m₁) r.isSome s₁ rq (ec Q) st
        wrapQ Q res st ec
    | none => wrapU (stepS k (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) st) st ec
  else wrapU (stepS k (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) st) st ec

@[expose] def stepSimEagerDeliver (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) (ec : EC) :
    ProbComp (Option (RecvResult (Plain ℓ)) × ((SPair) × (EC))) :=
  if usesC k Q w true st then
    let res := recvS k Q w true (ec Q) st
    wrapQ Q res st ec
  else wrapU (stepS k (.inl (.inl (.inr (Q, w)))) st) st ec

local notation "stepED" => stepSimEagerDeliver P ℓ Dh encPt encT decT idOf lam qep

@[expose] def stepSimEagerInject (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) (ec : EC) :
    ProbComp (Option (RecvResult (Plain ℓ)) × ((SPair) × (EC))) :=
  if usesC k Q w false st then
    let res := recvS k Q w false (ec Q) st
    wrapQ Q res st ec
  else wrapU (stepS k (.inl (.inr (Q, w))) st) st ec

local notation "stepEI" => stepSimEagerInject P ℓ Dh encPt encT decT idOf lam qep

@[expose] def stepSimEagerCorr (k : Option ℕ) (Q : Party) (st : SPair) (ec : EC) :
    ProbComp (Option (GhostState PQ) × ((SPair) × (EC))) :=
  wrapU (stepS k (.inr Q) st) st ec

@[expose] def stepSimEager (k : Option ℕ) (q : (SPec).Domain) (st : SPair) (ec : EC) :
    ProbComp ((SPec).Range q × ((SPair) × (EC))) :=
  match q with
  | .inl (.inl (.inl (.inl (Q, m₀, r)))) =>
    (p9 stepSimEagerTransmit) k Q m₀ r st ec
  | .inl (.inl (.inl (.inr (Q, m₀, m₁, r)))) =>
    (p9 stepSimEagerChall) k Q m₀ m₁ r st ec
  | .inl (.inl (.inr (Q, w))) =>
    stepED k Q w st ec
  | .inl (.inr (Q, w)) =>
    stepEI k Q w st ec
  | .inr Q =>
    (p9 stepSimEagerCorr) k Q st ec

local notation "stepE" => stepSimEager P ℓ Dh encPt encT decT idOf lam qep

private theorem evalDist_stepSimEager (k : Option ℕ)
    (hS : ∀ st r, (P.spqr.send st r).isSome) (q : (SPec).Domain) (st : SPair)
    (G : (SPec).Range q → (SPair) → EC → ProbComp Bool) :
    𝒟[withEagerCoins st.1.mir (fun ec => stepE k q st ec >>= fun r => G r.1 r.2.1 r.2.2)] =
    𝒟[stepS k q st >>= fun r => withEagerCoins r.2.1.mir (G r.1 r.2)] := by
  have hrecv : ∀ (Q : Party) (w : Bytes) (isDel : Bool)
      (stepC : ProbComp (Option (SM.RecvResult (Plain ℓ)) × SPair))
      (G' : Option (SM.RecvResult (Plain ℓ)) → SPair → EC → ProbComp Bool),
      stepC = (if usesC k Q w isDel st then unif256 >>= fun c => pure (recvS k Q w isDel c st)
        else pure (recvS k Q w isDel 0 st)) →
      𝒟[withEagerCoins st.1.mir (fun ec =>
          (if usesC k Q w isDel st then wrapQ Q (recvS k Q w isDel (ec Q) st) st ec
           else wrapU stepC st ec) >>= fun r => G' r.1 r.2.1 r.2.2)] =
        𝒟[stepC >>= fun r => withEagerCoins r.2.1.mir (G' r.1 r.2)] := by
    intro Q w isDel stepC G' hst
    cases huse : usesC k Q w isDel st
    · exact evalDist_withEagerCoins_unused_pair st.1.mir _ G'
    · refine (evalDist_withEagerCoins_used_pair_pure Q st.1.mir (inWin_of_simRecvUsesCoin P encT decT k Q w isDel st huse)
        (fun c => recvS k Q w isDel c st) G').trans ?_; rw [hst, huse]; rfl
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · dsimp only [stepSimEager]; unfold stepSimEagerTransmit
    cases hcond : !st.2.win && inWin st.1.mir Q && !(st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q))
    · exact evalDist_withEagerCoins_unused_pair st.1.mir _ G
    · cases hep : st.1.mir.epMgmt 3 qep Q r.isSome with
      | none => exact evalDist_withEagerCoins_unused_pair st.1.mir _ G
      | some s₁ =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; rcases hcond with ⟨⟨hwin, hinw⟩, hstop⟩
        refine (evalDist_withEagerCoins_used_pair Q st.1.mir hinw (samPQC r)
          (fun rq c_cka => sendS Q m₀ none r.isSome s₁ rq c_cka st) G).trans ?_
        rw [(p9 stepSim_transmit_eq) k hS Q m₀ r st hwin, hstop, hep]; rfl
  · dsimp only [stepSimEager]; unfold stepSimEagerChall
    cases hcond : !st.2.win && inWin st.1.mir Q && !(st.1.stopped || st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q))
    · exact evalDist_withEagerCoins_unused_pair st.1.mir _ G
    · cases hep : st.1.mir.epMgmt 3 qep Q r.isSome with
      | none => exact evalDist_withEagerCoins_unused_pair st.1.mir _ G
      | some s₁ =>
        dsimp only; cases hch : !(s₁.safeCh 3 Q)
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; rcases hcond with ⟨⟨hwin, hinw⟩, hstop⟩
          refine (evalDist_withEagerCoins_used_pair Q st.1.mir hinw (samPQC r)
            (fun rq c_cka => sendS Q m₀ (some m₁) r.isSome s₁ rq c_cka st) G).trans ?_
          rw [(p9 stepSim_chall_eq) k hS Q m₀ m₁ r st hwin, hstop, hep]; dsimp only; rw [hch]; rfl
        · exact evalDist_withEagerCoins_unused_pair st.1.mir _ G
  · exact hrecv Q w true _ G ((p9 stepSim_deliver_eq) k Q w st)
  · exact hrecv Q w false _ G ((p9 stepSim_inject_eq) k Q w st)
  · exact evalDist_withEagerCoins_unused_pair st.1.mir _ G

@[expose] def simEagerImpl (k : Option ℕ) : QueryImpl (SPec) (StateT ((SPair) × (EC)) ProbComp) :=
  fun q => StateT.mk fun ⟨st, ec⟩ => stepE k q st ec

local notation "simEagerI" => simEagerImpl P ℓ Dh encPt encT decT idOf lam qep

@[expose] def runSimEager (k : Option ℕ) (oa : SAdv α) (st : SPair) (ec : EC) : ProbComp (α × ((SPair) ×
    (EC))) :=
  let impl := unifLift (((SPair) ×
        (EC))) +
    simEagerI k
  (simulateQ impl oa).run (st, ec)

local notation "runE" => runSimEager P ℓ Dh encPt encT decT idOf lam qep

theorem runSimEager_pure (k : Option ℕ) (a : α) (st : SPair) (ec : EC) :
    runE k (pure a) st ec = pure (a, (st, ec)) := by
  simp [runSimEager]

theorem runSimEager_inl_bind (k : Option ℕ) (u : unifSpec.Domain) (cont : unifSpec.Range u → SAdv α)
    (st : SPair) (ec : EC) : runE k (qInl u >>= cont) st ec = (qUnif u) >>= fun x =>
    runE k (cont x) st ec :=
  simulateQ_stateT_inl_bind (simEagerI k) u cont (st, ec)

theorem runSimEager_inr_bind (k : Option ℕ) (q : (SPec).Domain) (cont : (SPec).Range q → SAdv α)
    (st : SPair) (ec : EC) : runE k (qInr (q) >>= cont) st ec = stepE k q st ec >>= fun r =>
    runE k (cont r.1) r.2.1 r.2.2 := by
  simp only [runSimEager, simEagerImpl, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

theorem evalDist_runSim_eq_withEagerCoins_runSimEager (k : Option ℕ)
    (hS : ∀ st r, (P.spqr.send st r).isSome) (oa : SAdv α) (st : SPair)
    (G : α → (SPair) → ProbComp Bool) : 𝒟[runS k oa st >>= fun r => G r.1 r.2] =
    𝒟[withEagerCoins st.1.mir (fun ec => runE k oa st ec >>= fun r => G r.1 r.2.1)] := by
  suffices hmain : ∀ (F : α → (SPair) → (EC) → ProbComp Bool),
      𝒟[withEagerCoins st.1.mir (fun ec => runE k oa st ec >>= fun r => F r.1 r.2.1 r.2.2)] =
      𝒟[runS k oa st >>= fun r => withEagerCoins r.2.1.mir (F r.1 r.2)] by
    rw [hmain (fun a s _ => G a s)]
    exact evalDist_bind_congr _ _ _ fun r => (evalDist_withEagerCoins_const r.2.1.mir (G r.1 r.2)).symm
  intro F
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp only [runSimEager_pure, runSim, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimEager_inl_bind, runSim_inl_bind, bind_assoc]
      rw [evalDist_withEagerCoins_bind_swap st.1.mir (qUnif u)]
      exact evalDist_bind_congr _ _ _ fun x => ih x st
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimEager_inr_bind, runSim_inr_bind, bind_assoc]
      rw [(p9 evalDist_stepSimEager) k hS q st
        (fun ans st' ec' => runE k (cont ans) st' ec' >>= fun r => F r.1 r.2.1 r.2.2)]
      exact evalDist_bind_congr _ _ _ fun r => ih r.1 r.2

theorem stepSim_preserve_win_true (k : Option ℕ) (q : (SPec).Domain) (st : SPair)
    (hwin : st.2.win = true) (hk : k = none := by rfl) :
    ∀ z ∈ support (stepS k q st), z.2.2.win = true := by
  subst hk; intro z hz
  unfold stepSim stepSimNone at hz
  rcases (MonadAttach.mem_support_bind ..).1 hz with ⟨w, hw, hz⟩
  simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  exact simulateQ_run_preserve
    (SM.oracleImpl (f8sm) 3 (qep + 1) SM.Config.h1)
    (fun s => s.win = true) (fun q' s hs => oracleImpl_run_of_win_true _ 3 (qep + 1) SM.Config.h1 q' s hs)
    ((simImpl P Dh encT decT qep none (.inr q)).run st.1) st.2 hwin w hw

theorem stepSimEager_preserve_win_true (k : Option ℕ) (q : (SPec).Domain) (st : SPair)
    (ec : EC) (hwin : st.2.win = true) (hk : k = none := by rfl) :
    ∀ z ∈ support (stepE k q st ec), z.2.1.2.win = true := by
  have hunused : ∀ {α : Type}
      (M : ProbComp (α × (SPair)))
      (_ : ∀ w ∈ support M, w.2.2.win = true) {z},
      z ∈ support (M >>= fun res => uEC st.1.mir res.2.1.mir (fun _ => false) ec >>= fun ec' =>
        pure (res.1, (res.2, ec'))) → z.2.1.2.win = true := by
    intro _ M hM z hz
    rcases (MonadAttach.mem_support_bind ..).1 hz with ⟨res, hres, hz⟩
    rcases (MonadAttach.mem_support_bind ..).1 hz with ⟨ec', _, hz⟩
    simp only [support_pure, Set.mem_singleton_iff] at hz; exact hz ▸ hM res hres
  have hst := stepSim_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep k q st hwin hk
  intro z hz
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · simp only [stepSimEager, stepSimEagerTransmit, hwin, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz
    exact hunused _ hst hz
  · simp only [stepSimEager, stepSimEagerChall, hwin, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz
    exact hunused _ hst hz
  · simp only [stepSimEager, stepSimEagerDeliver, simRecvUsesCoin_of_win_true P encT decT k Q w true st hwin,
      Bool.false_eq_true, ↓reduceIte] at hz
    exact hunused _ hst hz
  · simp only [stepSimEager, stepSimEagerInject, simRecvUsesCoin_of_win_true P encT decT k Q w false st hwin,
      Bool.false_eq_true, ↓reduceIte] at hz
    exact hunused _ hst hz
  · exact hunused _ hst hz

theorem evalDist_runSimEager_win_true (k : Option ℕ) (oa : SAdv α) (st : SPair)
    (ec : EC) (hwin : st.2.win = true) (F : α × ((SPair) × (EC)) → ProbComp Bool)
    (hF : ∀ z, z.2.1.2.win = true → 𝒟[F z] {true} = 1) (hk : k = none := by rfl) :
    𝒟[runE k oa st ec >>= F] {true} = 1 :=
  Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz =>
    hF z (simulateQ_run_preserve (simEagerI k)
      (fun s => s.1.2.win = true)
      (fun q s hs => stepSimEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep k q s.1 s.2 hs hk)
      oa (st, ec) hwin z hz)

theorem stepSim_of_stopped (k : Option ℕ) (q : (SPec).Domain) (st : SPair)
    (hstop : st.1.stopped = true) : stepS k q st = pure (smRangeNone q, st) := by
  cases k <;> rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
    simp [stepSim, stepSimNone, simRecvUsesCoin, simRecvStep, smRangeNone,
      simImpl, LibsignalSim.guard, hstop, StateT.run_bind, StateT.run_get]

private theorem evalDist_runSim_stopped_and_win (k : Option ℕ) (oa : SAdv α) (st : SPair)
    (hstop : st.1.stopped = true) : 𝒟[runS k oa st >>= fun r => pure (r.2.1.stopped && r.2.2.win)] =
    𝒟[(pure st.2.win : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runSim, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSim_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure st.2.win : ProbComp Bool)) ih).trans (OracleComp.evalDist_bind_const _ _)
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSim_inr_bind,
        (p9 stepSim_of_stopped) k q st hstop, pure_bind]
      exact ih (smRangeNone q)

local notation "runS_sw" => evalDist_runSim_stopped_and_win P ℓ Dh encPt encT decT idOf lam qep

theorem simRecvStep_stopped_iff_and_win (k : Option ℕ)
    (Q : Party) (w : Bytes) (isDel : Bool) (c_cka : BV256) (st : SPair) (hstop : st.1.stopped = false) :
    (usesC k Q w isDel st = true → (recvS k Q w isDel c_cka st).2.1.stopped = true) ∧
    ((recvS k Q w isDel c_cka st).2.1.stopped = true → (recvS k Q w isDel c_cka st).2.2.win =
    if usesC k Q w isDel st then spurPtStep P Dh encPt decT Q w isDel c_cka st else false) := by
  unfold simRecvStep simRecvUsesCoin; dsimp only
  iteF hstop
  by_cases h1 : st.1.mir.win; · simp [h1, hstop]
  iteF h1
  by_cases h2 : isDel && (st.1.mir.inTransit Q.other w).isNone; · simp [h2, hstop]
  iteF h2
  by_cases h3 : !isDel && ((st.1.mir.inTransit Q.other w).isSome || !(st.1.mir.safeInj 3) || !(ratchetKeyAdmissible P.codec decT encT w))
  · simp [h3, hstop]
  iteF h3
  by_cases h4 : w.length < 9; · simp [h4, hstop]
  simp only [h4, ite_false]
  cases h5 : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => simp [hstop]
  | some hp =>
    rcases hp with ⟨h, _⟩; dsimp only
    by_cases h6 : !(addressCheckPasses h.addresses (P.expectedAddrs Q)); · simp [h6, hstop]
    iteF h6
    cases h7 : P.spqr.recv (st.1.pq Q) h.pqRatchet with
    | error _ => simp [hstop]
    | ok ps =>
      cases h8 : (st.1.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci =>
        by_cases h9 : ((st.1.chains Q)[ci]?.getD ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) <;>
          simp [h9, hstop, onAnswerPure_stopped]
      | none =>
        by_cases h9 : (((st.1.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
            fun c => decide (c.1.1 ≠ st.1.mir.epoch Q + 1)) == some true
        · simp only [h9, ite_true, hstop, Bool.false_eq_true]; exact ⟨False.elim, False.elim⟩
        iteF h9
        by_cases h10 : decT h.senderRatchetKey == some 0
        · simp only [h10, ite_true, hstop, Bool.false_eq_true]; exact ⟨False.elim, False.elim⟩
        iteF h10
        by_cases h11 : (inWin st.1.mir Q || (Q == Party.A && (st.1.chains Q).any (·.key.isNone))) && (k == some st.1.amb)
        · simp only [Bool.and_eq_true] at h11
          simp only [h11.1, h11.2, Bool.true_and, ite_true, true_implies, and_self]; exact ⟨fun _ => trivial, trivial⟩
        · have h11f := Bool.eq_false_iff.2 h11
          simp only [h11f, Bool.false_eq_true, ite_false, Bool.and_eq_false_iff] at *
          by_cases h12 : inWin st.1.mir Q || (Q == Party.A && (st.1.chains Q).any (·.key.isNone)) <;>
            (simp only [h12, ite_true, ite_false, Bool.false_eq_true]
             by_cases h13 : inWin st.1.mir Q || 25000 < h.counter.toNat + 1 - 1 || 2 ^ 32 ≤ h.counter.toNat + 1
             · simp only [h13, ite_true, hstop, Bool.false_eq_true]; exact ⟨False.elim, False.elim⟩
             · iteF h13; cases decT h.senderRatchetKey <;> simp [hstop, onAnswerPure_stopped])

local notation "recvS_sw" => simRecvStep_stopped_iff_and_win P ℓ Dh encPt encT decT idOf lam qep

theorem stepSim_send_stopped (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (st : SPair) (z : Option Bytes × (SPair)) (hz : z ∈ support (
      let sm := f8sm
      let impl := unifLift ((F8GS)) +
        SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
      (simulateQ impl ((LibsignalSim.guard (simSend (P := P) (qep := qep) Q m₀ chal r)).run st.1)).run st.2 >>=
        (fun x => pure (x.1.1, (x.1.2, x.2))))) :
    z.2.1.stopped = st.1.stopped := by
  let sm := f8sm
  let impl := unifLift ((F8GS)) +
    SM.oracleImpl sm 3 (qep + 1) SM.Config.h1
  change z ∈ support ((simulateQ impl ((LibsignalSim.guard (simSend (P := P) (qep := qep) Q m₀ chal r)).run st.1)).run st.2 >>=
    (fun x => pure (x.1.1, (x.1.2, x.2)))) at hz
  unfold LibsignalSim.guard simSend at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hstop : st.1.stopped; · simp [hstop] at hz; subst hz; rfl
  rw [ite_eq_right hstop] at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hmir : st.1.mir.win || !(SM.noBobSendInEpoch0 st.1.mir Q); · simp [hmir] at hz; subst hz; rfl
  simp only [hmir, Bool.false_eq_true, ite_false] at hz
  cases hep : st.1.mir.epMgmt 3 qep Q r.isSome with
  | none => simp [hep] at hz; subst hz; rfl
  | some s₁ =>
    simp only [hep] at hz
    by_cases hch : chal.isSome && !(s₁.safeCh 3 Q); · simp [hch] at hz; subst hz; rfl
    simp only [hch, Bool.false_eq_true, ite_false] at hz
    have hcore : ∀ (rq : PQC) (r_c : Option BV256),
        z ∈ support (sendCore impl Q m₀ chal s₁ rq r_c st) →
        z.2.1.stopped = st.1.stopped := by
      intro rq r_c hzb
      cases hmk : mkPub (P := P) st.1 Q rq
          (if s₁.epoch Q ≠ st.1.mir.epoch Q then BitVec.ofNat 32 (st.1.mir.idx Q - 1) else st.1.pn Q) with
      | none => simp only [hmk] at hzb; simp at hzb; subst hzb; rfl
      | some pp =>
        rcases pp with ⟨pq', pub⟩; simp only [hmk] at hzb
        cases chal <;>
          (simp only [liftQ, StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
             Function.comp_apply, bind_assoc, pure_bind] at hzb
           first | rw [simulateQ_transmitQuery_run] at hzb | rw [simulateQ_challQuery_run] at hzb
           by_cases hw : st.2.win
           · simp [hw] at hzb; subst hzb; rfl
           · simp only [hw, Bool.false_eq_true, ite_false, bind_assoc] at hzb
             rcases (MonadAttach.mem_support_bind ..).1 hzb with ⟨cb, _, hzb⟩
             split at hzb <;> (simp [sm, putS, StateT.run_bind, StateT.run_set] at hzb; subst hzb; rfl))
    cases r with
    | some rq =>
      simp only [pure_bind, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc] at hz
      rw [simulateQ_coin_run] at hz; simp only [bind_assoc] at hz
      exact let ⟨c_cka, _, hzb⟩ := (MonadAttach.mem_support_bind ..).1 hz; hcore rq (some c_cka) hzb
    | none =>
      simp only [pure_bind, bind_assoc] at hz
      rw [simulateQ_coin_run] at hz; simp only [bind_assoc] at hz
      exact let ⟨rq, _, hzb⟩ := (MonadAttach.mem_support_bind ..).1 hz; hcore rq none hzb

theorem runSim_some_stopped_and_win_prob_le (j : ℕ) (oa : SAdv α) (st : SPair)
    (hstop : st.1.stopped = false) : 𝒟[runS (some j) oa st >>=
    fun r => pure (r.2.1.stopped && r.2.2.win)] {true} ≤ spurUnitPt P.C.F encPt Dh := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [runSim, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSim_inl_bind, bind_assoc]
      exact evalDist_bind_true_le_of_support _ _ _ fun x _ => ih x st hstop
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSim_inr_bind, bind_assoc]
      have hrecv : ∀ (Q : Party) (w : Bytes) (isDel : Bool)
          (cont' : Option (SM.RecvResult (Plain ℓ)) → SAdv α)
          (_ : ∀ u st, st.1.stopped = false →
            𝒟[runS (some j) (cont' u) st >>=
              fun r => pure (r.2.1.stopped && r.2.2.win)] {true} ≤ spurUnitPt P.C.F encPt Dh),
          𝒟[(if usesC (some j) Q w isDel st then
              unif256 >>= fun c_cka =>
                pure (recvS (some j) Q w isDel c_cka st)
            else pure (recvS (some j) Q w isDel 0 st)) >>= fun r =>
            runS (some j) (cont' r.1) r.2 >>=
              fun z => pure (z.2.1.stopped && z.2.2.win)] {true} ≤ spurUnitPt P.C.F encPt Dh := by
        intro Q w isDel cont' ih'
        by_cases huse : usesC (some j) Q w isDel st = true
        · simp only [huse, ↓reduceIte, bind_assoc, pure_bind]
          rw [evalDist_bind_congr _ _ (fun c_cka => pure (spurPtStep P Dh encPt decT Q w isDel c_cka st)) fun c_cka => by
            have hsw := recvS_sw (some j) Q w isDel c_cka st hstop
            rw [runS_sw (some j) (cont' _) _ (hsw.1 huse),
              hsw.2 (hsw.1 huse), huse]; rfl]
          exact spurPtStep_prob_le P Dh encPt decT Q w isDel st
        · have huse_f := Bool.eq_false_iff.mpr huse
          simp only [huse_f, Bool.false_eq_true, ↓reduceIte, pure_bind]
          set r₀ := recvS (some j) Q w isDel 0 st
          by_cases hst' : r₀.2.1.stopped = true
          · have hsw := recvS_sw (some j) Q w isDel 0 st hstop
            rw [runS_sw (some j) (cont' r₀.1) r₀.2 hst',
              hsw.2 hst', huse_f]; simp
          · exact ih' r₀.1 r₀.2 (Bool.eq_false_iff.mpr hst')
      rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · exact evalDist_bind_true_le_of_support _ _ _ fun z hz => ih z.1 z.2
          ((stepSim_send_stopped P ℓ Dh encPt encT idOf lam qep Q m₀ none r st z
            (by simpa [stepSim, stepSimNone, simImpl] using hz)).trans hstop)
      · exact evalDist_bind_true_le_of_support _ _ _ fun z hz => ih z.1 z.2
          ((stepSim_send_stopped P ℓ Dh encPt encT idOf lam qep Q m₀ (some m₁) r st z
            (by simpa [stepSim, stepSimNone, simImpl] using hz)).trans hstop)
      · rw [stepSim_deliver_eq]; exact hrecv Q w true cont ih
      · rw [stepSim_inject_eq]; exact hrecv Q w false cont ih
      · rw [stepSim_corr_eq, pure_bind]
        refine ih _ _ ?_
        unfold simCorrPure; dsimp only; split
        · exact hstop
        · split
          · exact hstop
          · cases (corrPure Q st.2).1 <;> exact hstop

theorem stepSimEager_of_stopped (k : Option ℕ) (q : (SPec).Domain) (st : SPair) (ec : EC)
    (hstop : st.1.stopped = true) (hec : ValidEagerCoins st.1.mir ec) :
    stepE k q st ec = pure (smRangeNone q, (st, ec)) := by
  have hsim := (p9 stepSim_of_stopped) k q st hstop
  have hupd := updateAllEagerCoins_self_unused st.1.mir ec hec
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
    simp [stepSimEager, stepSimEagerTransmit, stepSimEagerChall, stepSimEagerDeliver, stepSimEagerInject,
      stepSimEagerCorr, simRecvUsesCoin, hstop, hsim, hupd, smRangeNone]

theorem simRecvStep_some_eq_none_of_not_div (idx : ℕ)
    (Q : Party) (w : Bytes) (isDel : Bool) (c_cka : BV256) (st : SPair) (hidx : idx ≠ st.1.amb) :
    recvS (some idx) Q w isDel c_cka st = recvS none Q w isDel c_cka st := by
  have hne : (some idx == some st.1.amb) = false := by simp [beq_eq_false_iff_ne, hidx]
  unfold simRecvStep; dsimp only
  simp only [hne, show ((none : Option ℕ) == some st.1.amb) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

local notation "recvS_nd" => simRecvStep_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep

theorem stepSim_some_eq_none_of_not_div (idx : ℕ) (q : (SPec).Domain) (st : SPair)
    (hidx : idx ≠ st.1.amb) : stepS (some idx) q st = stepS none q st := by
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · rw [stepSim_deliver_eq, stepSim_deliver_eq, simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w true st hidx]
    simp only [recvS_nd idx Q w true _ st hidx]
  · rw [stepSim_inject_eq, stepSim_inject_eq, simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w false st hidx]
    simp only [recvS_nd idx Q w false _ st hidx]
  · rfl

theorem stepSimEager_some_eq_none_of_not_div (idx : ℕ) (q : (SPec).Domain) (st : SPair) (ec : EC)
    (hidx : idx ≠ st.1.amb) : stepE (some idx) q st ec = stepE none q st ec := by
  have hsim := (p9 stepSim_some_eq_none_of_not_div) idx q st hidx
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · dsimp only [stepSimEager]; unfold stepSimEagerDeliver
    rw [simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w true st hidx,
        recvS_nd idx Q w true (ec Q) st hidx, hsim]
  · dsimp only [stepSimEager]; unfold stepSimEagerInject
    rw [simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w false st hidx,
        recvS_nd idx Q w false (ec Q) st hidx, hsim]
  · rfl

local notation "stepE_nd" => stepSimEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep

private theorem evalDist_runSimEager_stopped_and_win (k : Option ℕ) (oa : SAdv α) (st : SPair) (ec : EC)
    (hstop : st.1.stopped = true) (hec : ValidEagerCoins st.1.mir ec) : 𝒟[runE k oa st ec >>=
    fun r => pure (r.2.1.1.stopped && r.2.1.2.win)] = 𝒟[(pure st.2.win : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runSimEager_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimEager_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure st.2.win : ProbComp Bool)) ih).trans (OracleComp.evalDist_bind_const _ _)
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimEager_inr_bind,
        (p9 stepSimEager_of_stopped) k q st ec hstop hec, pure_bind]
      exact ih (smRangeNone q)

local notation "runE_sw" => evalDist_runSimEager_stopped_and_win P ℓ Dh encPt encT decT idOf lam qep

@[expose] def runWinAt (oa : SAdv α) (st : SPair) (ec : EC)
    (winBefore : ℕ → Bool) (idx : ℕ) : ProbComp Bool :=
  match idx with
  | 0 =>
    runE none oa st ec >>=
      fun r => pure r.2.1.2.win
  | j + 1 =>
    if j < st.1.amb then
      pure (winBefore j)
    else
      runE (some j) oa st ec >>=
        fun r => pure (r.2.1.1.stopped && r.2.1.2.win)

local notation "winAt" => runWinAt P ℓ Dh encPt encT decT idOf lam qep

@[expose] def simRecvStepEager (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool) (st : SPair)
    (ec : EC) : Option (SM.RecvResult (Plain ℓ)) × (SPair) :=
  recvS k Q w isDel
    (if usesC k Q w isDel st then ec Q else 0) st

local notation "recvE" => simRecvStepEager P ℓ Dh encPt encT decT idOf lam qep

theorem stepSimEager_deliver_eq_eager (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) (ec : EC) :
    stepED k Q w st ec =
      let res := recvE k Q w true st ec
      let used := if usesC k Q w true st then (· == Q) else (fun _ => false)
      uEC st.1.mir res.2.1.mir used ec >>= fun ec' =>
        pure (res.1, (res.2, ec')) := by
  unfold stepSimEagerDeliver simRecvStepEager
  cases huse : usesC k Q w true st <;> simp [huse, stepSim_deliver_eq]

theorem stepSimEager_inject_eq_eager (k : Option ℕ) (Q : Party) (w : Bytes) (st : SPair) (ec : EC) :
    stepEI k Q w st ec =
      let res := recvE k Q w false st ec
      let used := if usesC k Q w false st then (· == Q) else (fun _ => false)
      uEC st.1.mir res.2.1.mir used ec >>= fun ec' =>
        pure (res.1, (res.2, ec')) := by
  unfold stepSimEagerInject simRecvStepEager
  cases huse : usesC k Q w false st <;> simp [huse, stepSim_inject_eq]

private theorem evalDist_stepSimEager_deliver_stopped (k : Option ℕ) (Q : Party) (w : Bytes)
    (cont : Option (SM.RecvResult (Plain ℓ)) → SAdv α) (st : SPair) (ec : EC)
    (hstop : (recvE k Q w true st ec).2.1.stopped = true) :
    𝒟[stepE k (.inl (.inl (.inr (Q, w)))) st ec >>= fun r => runE k (cont r.1) r.2.1 r.2.2 >>=
    fun z => pure (z.2.1.1.stopped && z.2.1.2.win)] =
    𝒟[(pure (recvE k Q w true st ec).2.2.win : ProbComp Bool)] := by
  change 𝒟[stepED k Q w st ec >>= _] = _
  rw [stepSimEager_deliver_eq_eager]; simp only [bind_assoc, pure_bind]
  exact evalDist_bind_const_of_support _ _ _ fun ec' hec' =>
    runE_sw k (cont _) _ ec' hstop
      (validEagerCoins_of_mem_support_updateAllEagerCoins st.1.mir _ _ ec ec' hec')

local notation "delStop" => evalDist_stepSimEager_deliver_stopped P ℓ Dh encPt encT decT idOf lam qep

theorem evalDist_stepSimEager_inject_stopped (k : Option ℕ) (Q : Party) (w : Bytes)
    (cont : Option (SM.RecvResult (Plain ℓ)) → SAdv α) (st : SPair) (ec : EC)
    (hstop : (recvE k Q w false st ec).2.1.stopped = true) :
    𝒟[stepE k (.inl (.inr (Q, w))) st ec >>= fun r => runE k (cont r.1) r.2.1 r.2.2 >>=
    fun z => pure (z.2.1.1.stopped && z.2.1.2.win)] =
    𝒟[(pure (recvE k Q w false st ec).2.2.win : ProbComp Bool)] := by
  change 𝒟[stepEI k Q w st ec >>= _] = _
  rw [stepSimEager_inject_eq_eager]; simp only [bind_assoc, pure_bind]
  exact evalDist_bind_const_of_support _ _ _ fun ec' hec' =>
    runE_sw k (cont _) _ ec' hstop
      (validEagerCoins_of_mem_support_updateAllEagerCoins st.1.mir _ _ ec ec' hec')

theorem evalDist_runWinAt_inl_bind (u : unifSpec.Domain) (cont : unifSpec.Range u → SAdv α) (st : SPair)
    (ec : EC) (winBefore : ℕ → Bool) (idx : ℕ) : 𝒟[winAt (qInl u >>= cont) st ec winBefore idx] =
    𝒟[(qUnif u) >>= fun x => winAt (cont x) st ec winBefore idx] := by
  unfold runWinAt
  cases idx with
  | zero => simp only [runSimEager_inl_bind, bind_assoc]
  | succ j =>
    dsimp only; split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · simp only [runSimEager_inl_bind, bind_assoc]

theorem evalDist_runWinAt_inr_same_amb_bind (q : (SPec).Domain) (cont : (SPec).Range q → SAdv α)
    (st : SPair) (ec : EC) (N : ProbComp γ) (f : γ → (SPec).Range q × ((SPair) × (EC)))
    (hamb : ∀ x, (f x).2.1.1.amb = st.1.amb) (hstep : ∀ idx, ¬ idx < st.1.amb →
    stepE (some idx) q st ec = N >>= fun x => pure (f x)) (winBefore : ℕ → Bool) (idx : ℕ) : 𝒟[winAt
    (qInr (q) >>= cont) st ec winBefore idx] = 𝒟[N >>= fun x =>
    winAt (cont (f x).1) (f x).2.1 (f x).2.2 winBefore idx] := by
  unfold runWinAt
  cases idx with
  | zero =>
    rw [runSimEager_inr_bind, ← stepE_nd
      (st.1.amb + 1) q st ec (by omega), hstep (st.1.amb + 1) (by omega)]
    simp only [bind_assoc, pure_bind]
  | succ j =>
    dsimp only; simp only [hamb]; split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · rename_i hnot; rw [runSimEager_inr_bind, hstep j hnot]; simp only [bind_assoc, pure_bind]

theorem evalDist_runWinAt_inr_same_amb_pure (q : (SPec).Domain) (cont : (SPec).Range q → SAdv α)
    (st : SPair) (ec : EC) (ans : (SPec).Range q) (st' : SPair) (ec' : EC) (hamb : st'.1.amb = st.1.amb)
    (hstep : ∀ idx, ¬ idx < st.1.amb → stepE (some idx) q st ec = pure (ans, (st', ec')))
    (winBefore : ℕ → Bool) (idx : ℕ) : 𝒟[winAt (qInr (q) >>= cont) st ec winBefore idx] =
    𝒟[winAt (cont ans) st' ec' winBefore idx] := by
  simpa only [pure_bind] using
    (p9 evalDist_runWinAt_inr_same_amb_bind) q cont st ec (pure ())
      (fun _ => (ans, (st', ec'))) (fun _ => hamb) (fun idx h => by simpa using hstep idx h) winBefore idx

private theorem evalDist_runWinAt_inr_amb_core (q : (SPec).Domain) (cont : (SPec).Range q → SAdv α)
    (st : SPair) (ec : EC) (w0 : Bool) (N : ProbComp γ) (f : γ → (SPec).Range q × ((SPair) × (EC)))
    (hamb : ∀ x, (f x).2.1.1.amb = st.1.amb + 1) (hstop : 𝒟[stepE (some st.1.amb) q st ec >>= fun r =>
    runE (some st.1.amb) (cont r.1) r.2.1 r.2.2 >>=
    fun z => pure (z.2.1.1.stopped && z.2.1.2.win)] = 𝒟[(pure w0 : ProbComp Bool)])
    (hnone : stepE none q st ec = N >>= fun x => pure (f x)) (winBefore : ℕ → Bool) (idx : ℕ) : 𝒟[winAt
    (qInr (q) >>= cont) st ec winBefore idx] = 𝒟[N >>= fun x => winAt (cont (f x).1)
    (f x).2.1 (f x).2.2 (fun j => if j = st.1.amb then w0 else winBefore j) idx] := by
  unfold runWinAt
  cases idx with
  | zero => rw [runSimEager_inr_bind, hnone]; simp only [bind_assoc, pure_bind]
  | succ j =>
    dsimp only; simp only [hamb]
    by_cases hlt : j < st.1.amb
    · simp only [hlt, show j < st.1.amb + 1 by omega, show j ≠ st.1.amb by omega, ↓reduceIte]
      exact (OracleComp.evalDist_bind_const _ _).symm
    · by_cases heq0 : j = st.1.amb
      · subst heq0
        simp only [hlt, show st.1.amb < st.1.amb + 1 by omega, Bool.false_eq_true, ↓reduceIte, runSimEager_inr_bind, bind_assoc]
        exact hstop.trans (OracleComp.evalDist_bind_const N (pure w0)).symm
      · simp only [hlt, show ¬ j < st.1.amb + 1 by omega, Bool.false_eq_true, ↓reduceIte, runSimEager_inr_bind]
        rw [stepE_nd j q st ec heq0, hnone]
        simp only [bind_assoc, pure_bind]

local notation "ambCore" => evalDist_runWinAt_inr_amb_core P ℓ Dh encPt encT decT idOf lam qep

theorem evalDist_runWinAt_inr_deliver_amb (Q : Party) (w : Bytes)
    (cont : Option (SM.RecvResult (Plain ℓ)) → SAdv α) (st : SPair) (ec : EC)
    (hstop0 : (recvE (some st.1.amb) Q w true st ec).2.1.stopped = true) (hnone : stepE none
    (.inl (.inl (.inr (Q, w)))) st ec =
    pure (some SM.RecvResult.rejected, (({ st.1 with amb := st.1.amb + 1 }, st.2), ec)))
    (winBefore : ℕ → Bool) (idx : ℕ) :
    let w0 := (recvE (some st.1.amb) Q w true st ec).2.2.win
    let winBefore' := fun j =>
      if j = st.1.amb then w0
      else winBefore j
    𝒟[winAt
        (qInr ((.inl (.inl (.inr (Q, w))))) >>= cont)
        st ec winBefore idx] =
      𝒟[winAt (cont (some SM.RecvResult.rejected))
        ({ st.1 with amb := st.1.amb + 1 }, st.2) ec winBefore' idx] := by
  simpa only [pure_bind] using ambCore
    (.inl (.inl (.inr (Q, w)))) cont st ec _ (pure ())
    (fun _ => (some SM.RecvResult.rejected, (({ st.1 with amb := st.1.amb + 1 }, st.2), ec)))
    (fun _ => rfl) (delStop (some st.1.amb) Q w cont st ec hstop0)
    (by simpa using hnone) winBefore idx

theorem evalDist_runWinAt_inr_inject_amb (Q : Party) (w : Bytes)
    (cont : Option (SM.RecvResult (Plain ℓ)) → SAdv α) (st : SPair) (ec : EC)
    (hstop0 : (recvE (some st.1.amb) Q w false st ec).2.1.stopped = true) (hnone : stepE none
    (.inl (.inr (Q, w))) st ec =
    pure (some SM.RecvResult.rejected, (({ st.1 with amb := st.1.amb + 1 }, st.2), ec)))
    (winBefore : ℕ → Bool) (idx : ℕ) :
    let w0 := (recvE (some st.1.amb) Q w false st ec).2.2.win
    let winBefore' := fun j =>
      if j = st.1.amb then w0
      else winBefore j
    𝒟[winAt
        (qInr ((.inl (.inr (Q, w)))) >>= cont)
        st ec winBefore idx] =
      𝒟[winAt (cont (some SM.RecvResult.rejected))
        ({ st.1 with amb := st.1.amb + 1 }, st.2) ec winBefore' idx] := by
  simpa only [pure_bind] using ambCore
    (.inl (.inr (Q, w))) cont st ec _ (pure ())
    (fun _ => (some SM.RecvResult.rejected, (({ st.1 with amb := st.1.amb + 1 }, st.2), ec)))
    (fun _ => rfl) ((p9 evalDist_stepSimEager_inject_stopped) (some st.1.amb) Q w cont st ec hstop0)
    (by simpa using hnone) winBefore idx

theorem evalDist_runWinAt_inr_deliver_amb_bind (Q : Party) (w : Bytes)
    (cont : Option (SM.RecvResult (Plain ℓ)) → SAdv α) (st : SPair) (ec : EC) (N : ProbComp γ)
    (f : γ → Option (SM.RecvResult (Plain ℓ)) × ((SPair) × (EC)))
    (hamb : ∀ x, (f x).2.1.1.amb = st.1.amb + 1)
    (hstop0 : (recvE (some st.1.amb) Q w true st ec).2.1.stopped = true) (hnone : stepE none
    (.inl (.inl (.inr (Q, w)))) st ec = N >>= fun x => pure (f x)) (winBefore : ℕ → Bool) (idx : ℕ) :
    let w0 := (recvE (some st.1.amb) Q w true st ec).2.2.win
    let winBefore' := fun j =>
      if j = st.1.amb then w0
      else winBefore j
    𝒟[winAt
        (qInr ((.inl (.inl (.inr (Q, w))))) >>= cont)
        st ec winBefore idx] =
      𝒟[N >>= fun x =>
        winAt (cont (f x).1)
          (f x).2.1 (f x).2.2 winBefore' idx] :=
  ambCore
    (.inl (.inl (.inr (Q, w)))) cont st ec _ N f hamb
    (delStop (some st.1.amb) Q w cont st ec hstop0)
    hnone winBefore idx

end Sim9

@[expose] def winCount {St Msg C : Type} (s : SM.GameState St Msg C) : ℕ :=
  s.epoch .A / 2 + (s.epoch .B + 1) / 2

@[expose] def remWin {St Msg C : Type} (qep : ℕ) (s : SM.GameState St Msg C) : ℕ :=
  qep - winCount s

theorem winCount_le_of_epoch_le {St Msg C : Type} {s : SM.GameState St Msg C} {qep : ℕ}
    (hA : s.epoch .A ≤ qep) (hB : s.epoch .B ≤ qep) : winCount s ≤ qep := by unfold winCount; omega

theorem winCount_record_eq {St Msg C : Type} (s : SM.GameState St Msg C)
    (Δ : ℕ) (P : Party) (st' : St) (r : SM.Record Msg C) (isChall : Bool) :
    winCount (s.record Δ P st' r isChall) = winCount s := rfl

theorem winCount_afterCorr_eq {St Msg C : Type} (s : SM.GameState St Msg C) (P : Party) :
    winCount (s.afterCorr P) = winCount s := rfl

theorem winCount_epMgmt_eq {St Msg C : Type} {s s₁ : SM.GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) :
    winCount s₁ = winCount s := by
  unfold SM.GameState.epMgmt at h
  by_cases hsends : P.sendsIn (s.epoch P + 1)
  · simp only [hsends, ↓reduceIte] at h; split at h
    · cases h
    · injection h with h; subst h
      have heq : (if bad && !s.safeCh Δ P then s.leak (s.epoch P + 1) else s).epoch = s.epoch := by split <;> rfl
      unfold winCount; dsimp only; rw [heq]
      cases P <;> simp only [Party.sendsIn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Function.update_self, Function.update_of_ne (by decide : Party.B ≠ Party.A),
        Function.update_of_ne (by decide : Party.A ≠ Party.B)] at hsends ⊢ <;> omega
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte] at h; split at h
    · cases h
    · injection h with h; subst h; rfl

theorem winCount_accept_of_le {St Msg C : Type} (s : SM.GameState St Msg C)
    (Q : Party) (st' : St) (pos : SM.Pos) (hle : pos.epoch ≤ s.epoch Q) :
    winCount (s.accept Q st' pos) = winCount s := by
  have heq : (s.accept Q st' pos).epoch = s.epoch := funext fun R => by
    unfold SM.GameState.accept SM.GameState.delete; dsimp only
    by_cases hR : R = Q
    · subst hR; simp [Function.update_self, Nat.max_eq_left hle]
    · simp [Function.update_of_ne hR]
  unfold winCount; rw [heq]

theorem winCount_accept_succ {St Msg C : Type} (s : SM.GameState St Msg C)
    (Q : Party) (st' : St) (pos : SM.Pos)
    (hnot_win : SM.inWindow s Q = false) (hep : pos.epoch = s.epoch Q + 1) :
    winCount (s.accept Q st' pos) = winCount s + 1 := by
  unfold winCount SM.GameState.accept SM.GameState.delete; dsimp only; rw [hep]
  cases Q <;>
    (unfold SM.inWindow Party.sendsIn at hnot_win
     simp only [Bool.not_eq_false', beq_iff_eq] at hnot_win
     simp only [Function.update_self, Function.update_of_ne (by decide : Party.B ≠ Party.A),
       Function.update_of_ne (by decide : Party.A ≠ Party.B)]
     omega)

@[expose] def SpqrOffCorrectLocal (S : Spqr PQ PQC) : Prop :=
  (∀ st r, (S.send st r).isSome) ∧
  (∀ st r st' salt msg, S.send st r = some (st', salt, msg) →
    ∀ st₂, ∃ st₂', S.recv st₂ msg = .ok (st₂', salt)) ∧
  (∀ st r, S.sendPanics st r = false) ∧ (∀ st msg, S.recvPanics st msg = false)

@[expose] def resolveSpkChains (spkKey : PublicKey) (cs : Party → List GhostChain) (Q : Party) :
    List GhostChain :=
  if Q == Party.A then
    (cs .A).map fun g => if g.key.isNone then { g with key := some spkKey } else g
  else
    cs Q

@[expose] def resolveSim {ℓ : ℕ} (spkKey : PublicKey) (s : SSt ℓ) : SSt ℓ :=
  { s with chains := resolveSpkChains spkKey s.chains }

/-- Expected `GhostState` of party `Q` in `s_R` from simulator state `s`, Fig. 8 state `st`, and eager coin `c_eager`. -/
@[expose] def expectedGhost (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (spkKey : PublicKey)
    (s : SSt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BV256) : GhostState PQ :=
  let s_res := resolveSim spkKey s
  if inWin s.mir Q then
    match st.γ with
    | .pub T_other =>
      let p := (rootPRNG P.C.F encPt).up st.root (Dh.dh c_eager T_other)
      let pn := BitVec.ofNat 32 (s.mir.idx Q - 1)
      withEager (toGhost P s_res Q st) p.1 (some ⟨KeyPair.generate P.C c_eager, ⟨p.2, 0⟩⟩) pn
    | .exp _ => toGhost P s_res Q st
  else
    toGhost P s_res Q st

@[local simp]

theorem resolveSpkChains_map_epoch (spkKey : PublicKey) (cs : Party → List GhostChain) (Q : Party) :
    (resolveSpkChains spkKey cs Q).map (·.epoch) = (cs Q).map (·.epoch) := by
  unfold resolveSpkChains; split
  · rename_i hQ; have hA := beq_iff_eq.1 hQ; subst hA
    rw [List.map_map]; exact List.map_congr_left fun g _ => by dsimp only [Function.comp_apply]; split <;> rfl
  · rfl

@[local simp]

theorem expectedGhost_chainEpochs (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (spkKey : PublicKey)
    (s : SSt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BV256) :
    (expectedGhost P Dh encPt spkKey s Q st c_eager).chainEpochs = (s.chains Q).map (·.epoch) := by
  unfold expectedGhost resolveSim; split
  · cases st.γ <;> simp [toGhost, withEager]
  · simp [toGhost]

section StepSlack
variable (P : Params PQ PQC) (encPt : Pt → Bytes) (Dh : DHFun BV256 Pt) (q qep : ℕ) (δ : ℝ≥0∞)

@[expose] noncomputable def stepSlack (r_win : ℕ) : ℝ≥0∞ :=
  (q * r_win : ℕ) * spurUnit P.C.F encPt Dh +
    (r_win : ℝ≥0∞) * ((q + qep + 2 : ℝ≥0∞) * δ)

theorem stepSlack_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    stepSlack P encPt Dh q qep δ r₁ ≤ stepSlack P encPt Dh q qep δ r₂ := by
  unfold stepSlack; gcongr

theorem stepSlack_step_le {L_len pts_len r_win : ℕ} (hL : L_len ≤ q) (hpts : pts_len ≤ q + qep + 2) :
    ((L_len : ℝ≥0∞) * spurUnit P.C.F encPt Dh + (pts_len : ℝ≥0∞) * δ) +
    stepSlack P encPt Dh q qep δ r_win ≤ stepSlack P encPt Dh q qep δ (r_win + 1) := by
  have hpts' : (pts_len : ℝ≥0∞) ≤ (q + qep + 2 : ℝ≥0∞) := by exact_mod_cast hpts
  calc ((L_len : ℝ≥0∞) * spurUnit P.C.F encPt Dh + (pts_len : ℝ≥0∞) * δ) + stepSlack P encPt Dh q qep δ r_win
      ≤ ((q : ℝ≥0∞) * spurUnit P.C.F encPt Dh + (q + qep + 2 : ℝ≥0∞) * δ) + stepSlack P encPt Dh q qep δ r_win := by gcongr
    _ = stepSlack P encPt Dh q qep δ (r_win + 1) := by unfold stepSlack; push_cast; ring

theorem stepSlack_init_le : 2 * ((q + qep + 2 : ℝ≥0∞) * δ) + stepSlack P encPt Dh q qep δ qep ≤
    spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ := by
  have hspur := (spurBound_eq_mul_spurUnit P.C.F encPt Dh q qep).symm.le
  unfold stepSlack
  calc 2 * ((q + qep + 2 : ℝ≥0∞) * δ) +
        (((q * qep : ℕ) : ℝ≥0∞) * spurUnit P.C.F encPt Dh + (qep : ℝ≥0∞) * ((q + qep + 2 : ℝ≥0∞) * δ))
      ≤ 2 * ((q + qep + 2 : ℝ≥0∞) * δ) +
        (spuriousStepTerm P.C.F encPt Dh q qep + (qep : ℝ≥0∞) * ((q + qep + 2 : ℝ≥0∞) * δ)) := by gcongr
    _ = spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ := by ring

end StepSlack

theorem healedBy_leak_false_of_false (tL : Option ℕ) (l Δ t : ℕ) (h : SM.healedBy tL Δ t = false) :
    SM.healedBy (some (SM.maxOpt tL l)) Δ t = false := by
  cases tL with
  | none => cases h
  | some l₀ => dsimp only [SM.healedBy, SM.maxOpt] at h ⊢; rw [decide_eq_false_iff_not] at h ⊢; omega

theorem comp_healedBy_false_epMgmt {St Msg C : Type} {s s₁ : SM.GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL Δ p.epoch = false)
    (h : s.epMgmt Δ qep P bad = some s₁) : ∀ p ∈ s₁.comp, SM.healedBy s₁.tL Δ p.epoch = false := by
  unfold SM.GameState.epMgmt at h
  split at h <;> split at h
  · cases h
  · injection h with h; subst h; intro p hp; dsimp only at hp ⊢
    by_cases hbad : (bad && !s.safeCh Δ P) = true
    · simp only [hbad, ↓reduceIte, SM.GameState.leak] at hp ⊢
      exact healedBy_leak_false_of_false s.tL (s.epoch P + 1) Δ p.epoch (hcomp p hp)
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hp ⊢; exact hcomp p hp
  · cases h
  · injection h with h; subst h; exact hcomp

theorem comp_healedBy_false_record {St Msg C : Type} (s : SM.GameState St Msg C)
    (Δ : ℕ) (P : Party) (st' : St) (r : SM.Record Msg C) (isChall : Bool) (hr : r.pos.epoch = s.epoch P)
    (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL Δ p.epoch = false) :
    ∀ p ∈ (s.record Δ P st' r isChall).comp,
    SM.healedBy (s.record Δ P st' r isChall).tL Δ p.epoch = false := by
  intro p hp; unfold SM.GameState.record at hp ⊢; dsimp only at hp ⊢
  by_cases hsafe : s.safeCh Δ P = true
  · simp only [hsafe, ↓reduceIte] at hp; exact hcomp p hp
  · have hsf := Bool.eq_false_iff.mpr hsafe
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hr.symm ▸ hsf
    · exact hcomp p hp

theorem comp_healedBy_false_accept {St Msg C : Type} (s : SM.GameState St Msg C)
    (Δ : ℕ) (P : Party) (st' : St) (pos : SM.Pos)
    (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL Δ p.epoch = false) : ∀ p ∈ (s.accept P st' pos).comp,
    SM.healedBy (s.accept P st' pos).tL Δ p.epoch = false :=
  fun p hp => hcomp p (List.mem_of_mem_filter hp)

theorem comp_healedBy_false_afterCorr {St Msg C : Type} (s : SM.GameState St Msg C) (Δ : ℕ) (P : Party)
    (hcorr : s.corrAllowed P = true) (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL Δ p.epoch = false) :
    ∀ p ∈ (s.afterCorr P).comp, SM.healedBy (s.afterCorr P).tL Δ p.epoch = false := by
  intro p hp; unfold SM.GameState.afterCorr SM.GameState.leak at hp ⊢; dsimp only at hp ⊢
  refine healedBy_leak_false_of_false s.tL (max (s.epoch .A) (s.epoch .B)) Δ p.epoch (hcomp p ?_)
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_map.1 hp with ⟨r, hr, rfl⟩
    rcases List.mem_filter.1 hr with ⟨hr1, hr2⟩
    unfold SM.GameState.corrAllowed at hcorr
    simp only [Bool.and_eq_true] at hcorr; have hcr2 := hcorr.2
    rw [Bool.not_eq_true', List.any_eq_false] at hcr2
    have hcr := hcr2 r hr1; rw [hr2, Bool.true_and] at hcr; simpa using hcr
  · exact hp

private theorem drop_append_singleton_drop {α : Type} (L : List α) (x : α) :
    List.drop ((List.drop (L.length - 5) L).length + 1 - 5) (List.drop (L.length - 5) L ++ [x]) =
    List.drop (L.length + 1 - 5) (L ++ [x]) := by
  by_cases h5 : L.length ≤ 5
  · rw [Nat.sub_eq_zero_of_le h5, List.drop_zero]
  · have hlen : (List.drop (L.length - 5) L).length = 5 := by rw [List.length_drop]; omega
    rw [show (List.drop (L.length - 5) L).length + 1 - 5 = 1 by omega,
      List.drop_append_of_le_length (by omega), List.drop_drop, List.drop_append_of_le_length (by omega)]
    congr 2; omega

@[expose] def rawEpListA (n : ℕ) : List ℕ := (List.range (n + 1)).map (2 * ·)

@[expose] def rawEpListB (n : ℕ) : List ℕ := (List.range n).map (2 * · + 1)

@[expose] def epListA (n : ℕ) : List ℕ := (rawEpListA n).drop (n + 1 - 5)

@[expose] def epListB (n : ℕ) : List ℕ := (rawEpListB n).drop (n - 5)

private theorem pushChain_map_epoch (cs : List GhostChain) (g : GhostChain) :
    (pushChain cs g).map (·.epoch) =
    List.drop ((cs.map (·.epoch)).length + 1 - 5) (cs.map (·.epoch) ++ [g.epoch]) := by
  rw [pushChain_eq_drop_append, List.map_append, List.map_singleton, List.map_drop, List.length_map,
    List.drop_append_of_le_length (by rw [List.length_map]; omega)]

theorem pushChain_map_epoch_epListA (cs : List GhostChain) (g : GhostChain) (n : ℕ)
    (hcs : cs.map (·.epoch) = epListA n) (hg : g.epoch = 2 * (n + 1)) :
    (pushChain cs g).map (·.epoch) = epListA (n + 1) := by
  rw [pushChain_map_epoch, hcs, hg]; unfold epListA
  have h := drop_append_singleton_drop (rawEpListA n) (2 * (n + 1))
  rw [show (rawEpListA n).length = n + 1 by simp [rawEpListA]] at h
  rw [h]; simp [rawEpListA, List.range_succ]

theorem pushChain_map_epoch_epListB (cs : List GhostChain) (g : GhostChain) (n : ℕ)
    (hcs : cs.map (·.epoch) = epListB n) (hg : g.epoch = 2 * n + 1) :
    (pushChain cs g).map (·.epoch) = epListB (n + 1) := by
  rw [pushChain_map_epoch, hcs, hg]; unfold epListB
  have h := drop_append_singleton_drop (rawEpListB n) (2 * n + 1)
  rw [show (rawEpListB n).length = n by simp [rawEpListB]] at h
  rw [h]; simp [rawEpListB, List.range_succ]

theorem epListA_nodup (n : ℕ) : (epListA n).Nodup :=
  (List.drop_sublist _ _).nodup (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)

theorem epListB_nodup (n : ℕ) : (epListB n).Nodup :=
  (List.drop_sublist _ _).nodup (List.Nodup.map (fun _ _ h => by omega) List.nodup_range)

@[expose] def maxActiveEp {ℓ : ℕ} (mir : MirGS ℓ) (R : Party) : ℕ :=
  mir.epoch R + if inWin mir R then 1 else 0

structure SameMeta {ℓ : ℕ} (s_R : GhostGS PQ ℓ) (s : SSt ℓ)
    (s_fig8 : Fig8GS Pt ℓ) : Prop where
  hb : s_R.b = s_fig8.b
  hwin_R : s_R.win = false
  hwin_mir : s.mir.win = false
  hwin_fig8 : s_fig8.win = false
  hstop : s.stopped = false
  hepoch_R : s_R.epoch = s.mir.epoch
  hepoch_fig8 : s_fig8.epoch = s.mir.epoch
  hidx_R : s_R.idx = s.mir.idx
  hidx_fig8 : s_fig8.idx = s.mir.idx
  htL_R : s_R.tL = s.mir.tL
  htL_fig8 : s_fig8.tL = s.mir.tL
  hchall_R : s_R.chall = s.mir.chall
  hchall_fig8 : s_fig8.chall = s.mir.chall
  hcomp_R : s_R.comp = s.mir.comp
  hcomp_fig8 : s_fig8.comp = s.mir.comp
  hcorrs_R : s_R.corrs = s.mir.corrs
  hcorrs_fig8 : s_fig8.corrs = s.mir.corrs
  hmaxAcc_R : s_R.maxAcc = s.mir.maxAcc
  hmaxAcc_fig8 : s_fig8.maxAcc = s.mir.maxAcc
  htrans_R : s_R.trans.map (fun r => (r.pos, r.ct)) = s.mir.trans.map (fun r => (r.pos, r.ct))
  htrans_fig8 : s.mir.trans.map (fun r => (r.pos, r.ct)) =
    s_fig8.trans.map (fun r => (r.pos, toWire r.ct))

section GhostL
variable {ℓ : ℕ}

namespace SameMeta

variable {ℓ : ℕ}
  {s_R : GhostGS PQ ℓ}
  {s : SimState PQ Pt ℓ}
  {s_fig8 : Fig8GS Pt ℓ}

theorem noBobEpoch0_R (h : SameMeta s_R s s_fig8) (Q : Party) :
    SM.noBobSendInEpoch0 s_R Q = SM.noBobSendInEpoch0 s.mir Q := by
  simp [SM.noBobSendInEpoch0, h.hepoch_R]
theorem noSpkCorr_R (h : SameMeta s_R s s_fig8) (Q : Party) :
    SM.noAliceCorrWhileAliceBelowEpoch10 s_R Q = SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q := by
  simp [SM.noAliceCorrWhileAliceBelowEpoch10, h.hepoch_R]
theorem inWindow_R (h : SameMeta s_R s s_fig8) (Q : Party) : SM.inWindow s_R Q = inWin s.mir Q := by
  simp [SM.inWindow, inReceiveOnlyEpoch, h.hepoch_R]
theorem safeCh_R (h : SameMeta s_R s s_fig8) (Δ : ℕ) (Q : Party) :
    s_R.safeCh Δ Q = s.mir.safeCh Δ Q := by
  simp [SM.GameState.safeCh, h.htL_R, h.hepoch_R]
theorem safeCh_fig8 (h : SameMeta s_R s s_fig8) (Δ : ℕ) (Q : Party) :
    s_fig8.safeCh Δ Q = s.mir.safeCh Δ Q := by
  simp [SM.GameState.safeCh, h.htL_fig8, h.hepoch_fig8]
theorem safeInj_R (h : SameMeta s_R s s_fig8) (Δ : ℕ) : s_R.safeInj Δ = s.mir.safeInj Δ := by
  simp [SM.GameState.safeInj, h.htL_R, h.hepoch_R]
theorem safeInj_fig8 (h : SameMeta s_R s s_fig8) (Δ : ℕ) : s_fig8.safeInj Δ = s.mir.safeInj Δ := by
  simp [SM.GameState.safeInj, h.htL_fig8, h.hepoch_fig8]
private theorem find_pos_ct_eq {M₁ M₂ C : Type} [DecidableEq C]
    {L₁ : List (SM.Record M₁ C)} {L₂ : List (SM.Record M₂ C)}
    (hmap : L₁.map (fun r => (r.pos, r.ct)) = L₂.map (fun r => (r.pos, r.ct))) (Q : Party) (w : C) :
    (L₁.find? fun r => r.pos.sender == Q && decide (r.ct = w)).map (fun r => (r.pos, r.ct)) =
    (L₂.find? fun r => r.pos.sender == Q && decide (r.ct = w)).map (fun r => (r.pos, r.ct)) := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> [rfl; cases hmap]
  | cons r₁ L₁ ih =>
    cases L₂ with
    | nil => cases hmap
    | cons r₂ L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hp : r₁.pos = r₂.pos := congrArg Prod.fst hmap.1
      have hc : r₁.ct = r₂.ct := congrArg Prod.snd hmap.1
      simp only [List.find?_cons, hp, hc]; split
      · simp [hp, hc]
      · exact ih hmap.2
theorem inTransit_R_map (h : SameMeta s_R s s_fig8) (Q : Party) (w : Bytes) :
    (s_R.inTransit Q w).map (fun r => (r.pos, r.ct)) =
    (s.mir.inTransit Q w).map (fun r => (r.pos, r.ct)) :=
  find_pos_ct_eq h.htrans_R Q w
theorem inTransit_R_isSome (h : SameMeta s_R s s_fig8) (Q : Party) (w : Bytes) :
    (s_R.inTransit Q w).isSome = (s.mir.inTransit Q w).isSome := by
  simpa using congrArg Option.isSome (h.inTransit_R_map Q w)
theorem inTransit_R_isNone (h : SameMeta s_R s s_fig8) (Q : Party) (w : Bytes) :
    (s_R.inTransit Q w).isNone = (s.mir.inTransit Q w).isNone := by
  simpa using congrArg Option.isNone (h.inTransit_R_map Q w)
private theorem map_pos_eq_of_map {M₁ M₂ C₁ C₂ : Type}
    {L₁ : List (SM.Record M₁ C₁)} {L₂ : List (SM.Record M₂ C₂)} {f : C₂ → C₁}
    (hmap : L₁.map (fun r => (r.pos, r.ct)) = L₂.map (fun r => (r.pos, f r.ct))) :
    L₁.map (·.pos) = L₂.map (·.pos) := by
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hmap
private theorem any_pos_eq_of_map {M₁ M₂ C₁ C₂ : Type}
    {L₁ : List (SM.Record M₁ C₁)} {L₂ : List (SM.Record M₂ C₂)} {f : C₂ → C₁}
    (hmap : L₁.map (fun r => (r.pos, r.ct)) = L₂.map (fun r => (r.pos, f r.ct))) (p : SM.Pos → Bool) :
    L₁.any (fun r => p r.pos) = L₂.any (fun r => p r.pos) := by
  have h := congrArg (List.any · p) (map_pos_eq_of_map hmap)
  simpa [List.any_map, Function.comp_def] using h
theorem trivial_R (h : SameMeta s_R s s_fig8) (Δ : ℕ) (pos : SM.Pos) :
    s_R.trivial Δ pos = s.mir.trivial Δ pos := by
  unfold SM.GameState.trivial
  rw [h.hcomp_R, h.htL_R, any_pos_eq_of_map (f := id) h.htrans_R (fun q => q == pos)]
theorem trivial_fig8 (h : SameMeta s_R s s_fig8) (Δ : ℕ) (pos : SM.Pos) :
    s_fig8.trivial Δ pos = s.mir.trivial Δ pos := by
  unfold SM.GameState.trivial
  rw [h.hcomp_fig8, h.htL_fig8, ← any_pos_eq_of_map h.htrans_fig8 (fun q => q == pos)]
theorem corrAllowed_R (h : SameMeta s_R s s_fig8) (Q : Party) :
    s_R.corrAllowed Q = s.mir.corrAllowed Q := by
  unfold SM.GameState.corrAllowed
  rw [h.hchall_R, h.hcomp_R, any_pos_eq_of_map (f := id) h.htrans_R (fun pos => pos.sender == Q.other && !(s.mir.comp.contains pos))]
theorem corrAllowed_fig8 (h : SameMeta s_R s s_fig8) (Q : Party) :
    s_fig8.corrAllowed Q = s.mir.corrAllowed Q := by
  unfold SM.GameState.corrAllowed
  rw [h.hchall_fig8, h.hcomp_fig8, ← any_pos_eq_of_map h.htrans_fig8 (fun pos => pos.sender == Q.other && !(s.mir.comp.contains pos))]
theorem afterCorr_preserves (h : SameMeta s_R s s_fig8) (Q : Party) (chains' : Party → List GhostChain) :
    SameMeta (s_R.afterCorr Q) { s with mir := s.mir.afterCorr Q, chains := chains' } (s_fig8.afterCorr Q) := by
  have hf : ∀ {M C : Type} (L : List (SM.Record M C)),
      (L.filter (fun r => r.pos.sender == Q.other)).map (·.pos) = (L.map (·.pos)).filter (fun pos => pos.sender == Q.other) :=
    fun L => by rw [List.filter_map]; rfl
  exact ⟨h.hb, h.hwin_R, h.hwin_mir, h.hwin_fig8, h.hstop, h.hepoch_R, h.hepoch_fig8, h.hidx_R, h.hidx_fig8,
    by simp [SM.GameState.afterCorr, SM.GameState.leak, h.htL_R, h.hepoch_R],
    by simp [SM.GameState.afterCorr, SM.GameState.leak, h.htL_fig8, h.hepoch_fig8],
    h.hchall_R, h.hchall_fig8,
    by simp only [SM.GameState.afterCorr, SM.GameState.leak, h.hcomp_R, hf, map_pos_eq_of_map (f := id) h.htrans_R],
    by simp only [SM.GameState.afterCorr, SM.GameState.leak, h.hcomp_fig8, hf, map_pos_eq_of_map h.htrans_fig8],
    by simp [SM.GameState.afterCorr, SM.GameState.leak, h.hcorrs_R, h.hepoch_R],
    by simp [SM.GameState.afterCorr, SM.GameState.leak, h.hcorrs_fig8, h.hepoch_fig8],
    h.hmaxAcc_R, h.hmaxAcc_fig8, h.htrans_R, h.htrans_fig8⟩
theorem epMgmt_none (h : SameMeta s_R s s_fig8) (Q : Party) (qep : ℕ) (bad : Bool)
    (hnone : s.mir.epMgmt 3 qep Q bad = none) : s_R.epMgmt 3 qep Q bad = none := by
  unfold SM.GameState.epMgmt at hnone ⊢; rw [h.hepoch_R]
  by_cases hs : Q.sendsIn (s.mir.epoch Q + 1) <;>
    (simp only [hs, ↓reduceIte, Bool.false_eq_true] at hnone ⊢; split at hnone <;> [rename_i hlt; cases hnone]; simp [hlt])
theorem epMgmt_some (h : SameMeta s_R s s_fig8) (Q : Party) (qep : ℕ) (bad : Bool) {mir₁ : MirGS ℓ}
    (hsome : s.mir.epMgmt 3 qep Q bad = some mir₁) : ∃ s_R₁ s_fig8₁,
    s_R.epMgmt 3 qep Q bad = some s_R₁ ∧ s_fig8.epMgmt 3 (qep + 1) Q bad = some s_fig8₁ ∧
    s_R₁.st = s_R.st ∧ s_fig8₁.st = s_fig8.st ∧ SameMeta s_R₁ { s with mir := mir₁ } s_fig8₁ := by
  have hsafe_R := h.safeCh_R 3 Q
  have hsafe_fig8 := h.safeCh_fig8 3 Q
  unfold SM.GameState.epMgmt at hsome ⊢
  by_cases hs : Q.sendsIn (s.mir.epoch Q + 1)
  · simp only [hs, ↓reduceIte] at hsome; split at hsome
    · cases hsome
    · rename_i hnot_lt; injection hsome with hmir₁; subst hmir₁
      let s_R_next := if bad && !s_R.safeCh 3 Q then s_R.leak (s_R.epoch Q + 1) else s_R
      let s_fig8_next := if bad && !s_fig8.safeCh 3 Q then s_fig8.leak (s_fig8.epoch Q + 1) else s_fig8
      refine ⟨{ s_R_next with epoch := fUpd s_R_next.epoch Q (s_R_next.epoch Q + 1), idx := fUpd s_R_next.idx Q 0 },
        { s_fig8_next with epoch := fUpd s_fig8_next.epoch Q (s_fig8_next.epoch Q + 1), idx := fUpd s_fig8_next.idx Q 0 },
        by simp [s_R_next, h.hepoch_R, hs, hnot_lt],
        by simp [s_fig8_next, h.hepoch_fig8, hs, show ¬ qep + 1 < s.mir.epoch Q + 1 by omega],
        by dsimp only [s_R_next]; split <;> rfl,
        by dsimp only [s_fig8_next]; split <;> rfl, ?_⟩
      dsimp only [s_R_next, s_fig8_next]; rw [hsafe_R, hsafe_fig8]
      by_cases hcond : (bad && !s.mir.safeCh 3 Q) = true <;>
        (simp only [hcond, ↓reduceIte, Bool.false_eq_true]
         refine ⟨?_, ?_, ?_, ?_, h.hstop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
           simp [SM.GameState.leak, h.hb, h.hwin_R, h.hwin_mir, h.hwin_fig8,
             h.hepoch_R, h.hepoch_fig8, h.hidx_R, h.hidx_fig8, h.htL_R, h.htL_fig8,
             h.hchall_R, h.hchall_fig8, h.hcomp_R, h.hcomp_fig8, h.hcorrs_R, h.hcorrs_fig8,
             h.hmaxAcc_R, h.hmaxAcc_fig8, h.htrans_R, h.htrans_fig8])
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hsome; split at hsome
    · cases hsome
    · rename_i hnot_lt; injection hsome with hmir₁; subst hmir₁
      exact ⟨s_R, s_fig8, by simp [h.hepoch_R, hs, hnot_lt],
        by simp [h.hepoch_fig8, hs, show ¬ qep + 1 < s.mir.epoch Q by omega], rfl, rfl, h⟩
theorem record_preserves (h : SameMeta s_R s s_fig8) (Q : Party)
    (st_R' : GhostState PQ) (st_fig8' : Fig8St Pt)
    (m_R m₀ : Plain ℓ) (m_fig8 : LibsignalMsgPublicPart × Plain ℓ) (c : Fig8C Pt) (isChall : Bool)
    (pq' : Party → PQ) (pn' : Party → BitVec 32) (unackA' : Bool)
    (honest' : List (Bytes × Fig8C Pt)) (chains' : Party → List GhostChain) (amb' : ℕ) :
    let w := toWire c
    let rec_R : SM.Record (Plain ℓ) (Bytes) :=
      ⟨⟨Q, s_R.epoch Q, s_R.idx Q + 1⟩, m_R, w⟩
    let rec_mir : SM.Record (Plain ℓ) (Bytes) :=
      ⟨⟨Q, s.mir.epoch Q, s.mir.idx Q + 1⟩, m₀, w⟩
    let rec_fig8 : SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
      ⟨⟨Q, s_fig8.epoch Q, s_fig8.idx Q + 1⟩, m_fig8, c⟩
    SameMeta (s_R.record 3 Q st_R' rec_R isChall)
      { mir := s.mir.record 3 Q () rec_mir isChall,
        pq := pq', pn := pn', unackA := unackA',
        honest := honest', chains := chains', amb := amb', stopped := false }
      (s_fig8.record 3 Q st_fig8' rec_fig8 isChall) := by
  intro w rec_R rec_mir rec_fig8
  have hsafe_R := h.safeCh_R 3 Q
  have hsafe_fig8 := h.safeCh_fig8 3 Q
  have hpos_R : rec_R.pos = rec_mir.pos := by simp [rec_R, rec_mir, h.hepoch_R, h.hidx_R]
  have hpos_fig8 : rec_fig8.pos = rec_mir.pos := by simp [rec_fig8, rec_mir, h.hepoch_fig8, h.hidx_fig8]
  refine ⟨h.hb, h.hwin_R, h.hwin_mir, h.hwin_fig8, rfl, h.hepoch_R, h.hepoch_fig8,
    ?_, ?_, h.htL_R, h.htL_fig8, ?_, ?_, ?_, ?_, h.hcorrs_R, h.hcorrs_fig8, h.hmaxAcc_R, h.hmaxAcc_fig8, ?_, ?_⟩ <;>
    simp [SM.GameState.record, h.hidx_R, h.hidx_fig8, hpos_R, hpos_fig8, h.hchall_R, h.hchall_fig8,
      hsafe_R, hsafe_fig8, h.hcomp_R, h.hcomp_fig8, rec_R, rec_mir, rec_fig8, w, h.hepoch_R, h.hepoch_fig8,
      h.htrans_R, h.htrans_fig8]
private theorem filter_pos_map_eq {M₁ M₂ C₁ C₂ : Type}
    {L₁ : List (SM.Record M₁ C₁)} {L₂ : List (SM.Record M₂ C₂)} {f₁ : C₁ → Bytes} {f₂ : C₂ → Bytes}
    (hmap : L₁.map (fun r => (r.pos, f₁ r.ct)) = L₂.map (fun r => (r.pos, f₂ r.ct)))
    (p : SM.Pos → Bool) : (L₁.filter (fun r => p r.pos)).map (fun r => (r.pos, f₁ r.ct)) =
    (L₂.filter (fun r => p r.pos)).map (fun r => (r.pos, f₂ r.ct)) := by
  have h := congrArg (List.filter fun x => p x.1) hmap
  simpa [List.filter_map, Function.comp_def] using h
theorem accept_preserves (h : SameMeta s_R s s_fig8) (Q : Party) (st_R' : GhostState PQ) (st_fig8' : Fig8St Pt)
    (pos : SM.Pos) (pq' : Party → PQ) (pn' : Party → BitVec 32) (unackA' : Bool)
    (honest' : List (Bytes × Fig8C Pt)) (chains' : Party → List GhostChain) (amb' : ℕ) :
    SameMeta (s_R.accept Q st_R' pos)
    { mir := s.mir.accept Q () pos, pq := pq', pn := pn', unackA := unackA',
        honest := honest', chains := chains', amb := amb', stopped := false }
      (s_fig8.accept Q st_fig8' pos) := by
  refine ⟨h.hb, h.hwin_R, h.hwin_mir, h.hwin_fig8, rfl, ?_, ?_, h.hidx_R, h.hidx_fig8, h.htL_R, h.htL_fig8,
    ?_, ?_, ?_, ?_, h.hcorrs_R, h.hcorrs_fig8, funext fun R => funext fun t => ?_, funext fun R => funext fun t => ?_,
    filter_pos_map_eq (f₁ := id) (f₂ := id) h.htrans_R (fun q => q != pos),
    filter_pos_map_eq (f₁ := id) (f₂ := toWire) h.htrans_fig8 (fun q => q != pos)⟩ <;>
    simp [SM.GameState.accept, SM.GameState.delete, h.hepoch_R, h.hepoch_fig8, h.hchall_R, h.hchall_fig8,
      h.hcomp_R, h.hcomp_fig8, h.hmaxAcc_R, h.hmaxAcc_fig8]

end SameMeta

@[local simp] theorem resolveSim_mir (spkKey : PublicKey) (s : SSt ℓ) : (resolveSim spkKey s).mir = s.mir := rfl

@[local simp] theorem resolveSim_pq (spkKey : PublicKey) (s : SSt ℓ) : (resolveSim spkKey s).pq = s.pq := rfl

@[local simp] theorem resolveSim_pn (spkKey : PublicKey) (s : SSt ℓ) : (resolveSim spkKey s).pn = s.pn := rfl

@[local simp] theorem resolveSim_unackA (spkKey : PublicKey) (s : SSt ℓ) : (resolveSim spkKey s).unackA = s.unackA := rfl

theorem resolveSim_eq_self_of_B (P : Params PQ PQC) (spkKey : PublicKey) (s : SSt ℓ)
    (st : Fig8St Pt) : toGhost P (resolveSim spkKey s) .B st = toGhost P s .B st := rfl

theorem resolveSim_eq_self_of_no_none (P : Params PQ PQC) (spkKey : PublicKey) (s : SSt ℓ)
    (Q : Party) (st : Fig8St Pt) (hnone : ∀ g ∈ s.chains Q, g.key.isNone = false) :
    toGhost P (resolveSim spkKey s) Q st = toGhost P s Q st := by
  cases Q with
  | B => rfl
  | A =>
    have hchains : resolveSpkChains spkKey s.chains .A = s.chains .A := by
      unfold resolveSpkChains; simp only [beq_self_eq_true, ↓reduceIte]
      conv_rhs => rw [← List.map_id (s.chains .A)]
      exact List.map_congr_left fun g hg => by rw [hnone g hg]; rfl
    unfold toGhost resolveSim; dsimp only; rw [hchains]

theorem resolveSim_afterCorr_B_epoch0 (Dh : DHFun BV256 Pt) (encT : Pt → PublicKey)
    (spkKey : PublicKey) (s : SSt ℓ) (Q : Party) (figSt : Fig8St Pt) (x₀ : BV256)
    (hspk : spkKey = encT (Dh.dh x₀ Dh.base)) (hB0 : Q = .B → s.mir.epoch .B = 0 → figSt.γ = .exp x₀) :
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => fUpd s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    resolveSim spkKey { s with mir := s.mir.afterCorr Q, chains } =
      { resolveSim spkKey s with mir := s.mir.afterCorr Q } := by
  intro chains
  by_cases hcond : (Q == Party.B && s.mir.epoch Party.B == 0) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, hep0⟩
    have hchains : chains = fUpd s.chains Party.A ((s.chains Party.A).map fun g =>
        if g.key.isNone then { g with key := some spkKey } else g) := by
      simp [chains, hep0, hB0 rfl hep0, hspk]
    rw [hchains]; unfold resolveSim resolveSpkChains; dsimp only; congr 1; funext R
    cases R with
    | B => simp [Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    | A =>
      simp only [Function.update_self, ↓reduceIte, List.map_map]
      exact List.map_congr_left fun g _ => by dsimp only [Function.comp_def]; cases hk : g.key <;> simp [hk]
  · simp [chains, hcond]; rfl

/-- Invariant on every `(w, c) ∈ s.honest` recorded by `simSendStep`. -/
@[expose] def HonestEntryInv (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (epExp : ℕ → BV256) (wc : Bytes × Fig8C Pt) : Prop :=
  let w := wc.1
  let c := wc.2
  let ser := w.take (w.length - 8)
  let tag := bytesToWord64LE (w.drop (w.length - 8))
  w = toWire c ∧
  ¬ w.length < 9 ∧
  1 ≤ c.1.1 ∧
  c.2.2.1 = (ser, tag) ∧
  1 ≤ c.2.1 ∧ c.2.1 < 2 ^ 32 ∧
  c.1.2 = some (Dh.dh (epExp c.1.1) Dh.base) ∧
  ∃ h body,
    (signalWireCodec P.codec).parse ser = some (h, body) ∧
    h.messageVersion = currentVersion ∧
    h.senderRatchetKey = encT (Dh.dh (epExp c.1.1) Dh.base) ∧
    h.counter.toNat + 1 = c.2.1 ∧
    addressCheckPasses h.addresses (P.expectedAddrs (Party.senderOf c.1.1).other) = true ∧
    (∀ pq_st, ∃ pq' salt, P.spqr.recv pq_st h.pqRatchet = .ok (pq', salt) ∧
      effectiveHkdfSalt32 salt = c.2.2.2) ∧
    w.length < 2 ^ 32

theorem toWire_raw_eq (w : Bytes) (hw : ¬ w.length < 9)
    (t : ℕ) (T? : Option Pt) (i : ℕ) (salt : Salt32) :
    toWire ((t, T?), (i, ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), salt))) = w := by
  unfold toWire; dsimp only
  rw [tagBytes_tag8 (by rw [List.length_drop]; omega), List.take_append_drop]

theorem pn_new_eq_ofNat_sub_one (idx : ℕ) (hidx : idx < 2 ^ 32) :
    (if BitVec.ofNat 32 idx = 0 then 0 else BitVec.ofNat 32 idx - 1) = BitVec.ofNat 32 (idx - 1) := by
  have hlt : idx < 4294967296 := hidx
  by_cases h0 : idx = 0
  · subst h0; rfl
  · have hne : BitVec.ofNat 32 idx ≠ 0 := fun heq => by
      have hval := congrArg BitVec.toNat heq; have h0bv : (0 : BitVec 32).toNat = 0 := rfl
      simp only [BitVec.toNat_ofNat, h0bv] at hval; omega
    simp only [hne, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 32 idx - BitVec.ofNat 32 1).toNat = (BitVec.ofNat 32 (idx - 1)).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem expectedGhost_of_inWin_false (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (spkKey : PublicKey)
    (s : SSt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BV256) (h : inWin s.mir Q = false) :
    expectedGhost P Dh encPt spkKey s Q st c_eager = toGhost P (resolveSim spkKey s) Q st := by
  simp [expectedGhost, h]

theorem expectedGhost_of_inWin_true (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (spkKey : PublicKey)
    (s : SSt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BV256)
    (T_other : Pt) (h : inWin s.mir Q = true) (hγ : st.γ = .pub T_other) :
    expectedGhost P Dh encPt spkKey s Q st c_eager =
      let p := (rootPRNG P.C.F encPt).up st.root (Dh.dh c_eager T_other)
      let pn := BitVec.ofNat 32 (s.mir.idx Q - 1)
      withEager (toGhost P (resolveSim spkKey s) Q st) p.1
        (some ⟨KeyPair.generate P.C c_eager, ⟨p.2, 0⟩⟩) pn := by
  simp [expectedGhost, h, hγ]

/-- Invariant on Alice's ghost receiver chains tracking eviction of epoch 0 by epoch 10. -/
@[expose] def ChainsEpochInvA (epA : ℕ) (cs : List GhostChain) : Prop :=
  (∀ g ∈ cs, g.key.isNone = true → g.epoch = 0) ∧
  ((10 ≤ epA ∧ ∀ e ∈ cs.map (·.epoch), 0 < e) ∨
   (epA < 10 ∧ cs.length = epA / 2 + 1 ∧ ∀ e ∈ (cs.map (·.epoch)).drop 1, 0 < e))

section ChainsASec
variable {epA : ℕ} {cs : List GhostChain} (h : ChainsEpochInvA epA cs)
include h

theorem chainsEpochInvA_contains_zero_false (h10 : 10 ≤ epA) :
    (cs.map (·.epoch)).contains 0 = false := by
  rcases h.2 with ⟨_, hpos⟩ | ⟨hlt, _⟩
  · rw [List.contains_eq_mem, decide_eq_false_iff_not]; exact fun h0 => Nat.lt_irrefl 0 (hpos 0 h0)
  · omega

theorem chainsEpochInvA_no_none (h10 : 10 ≤ epA) : ∀ g ∈ cs, g.key.isNone = false := by
  rcases h.2 with ⟨_, hpos⟩ | ⟨hlt, _⟩
  · intro g hg; rw [Bool.eq_false_iff]; intro hnone
    have := h.1 g hg hnone; have := hpos g.epoch (List.mem_map_of_mem hg); omega
  · omega

theorem chainsEpochInvA_send_step (hsends : Party.A.sendsIn (epA + 1) = true) :
    ChainsEpochInvA (epA + 1) cs := by
  have hmod : (epA + 1) % 2 = 1 := by simpa [Party.sendsIn] using hsends
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨h10, hpos⟩ | ⟨hlt, hlen, hdrop⟩
  · exact Or.inl ⟨by omega, hpos⟩
  · exact Or.inr ⟨by omega, by rw [hlen]; omega, hdrop⟩

theorem chainsEpochInvA_set_accept (ci : ℕ) (g : GhostChain) (i : ℕ) (hg : cs[ci]? = some g) :
    ChainsEpochInvA epA (cs.set ci (g.accept i)) := by
  have hmap := map_epoch_set_accept cs ci g i hg
  refine ⟨fun g' hg' hnone => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hg' with hg' | rfl
    · exact h.1 g' hg' hnone
    · rw [show (g.accept i).epoch = g.epoch by unfold GhostChain.accept; split <;> rfl]
      exact h.1 g (List.mem_of_getElem? hg) (by simpa [accept_key] using hnone)
  · rcases h.2 with ⟨h10, hpos⟩ | ⟨hlt, hlen, hpos⟩
    · rw [hmap]; exact Or.inl ⟨h10, hpos⟩
    · rw [List.length_set, hmap]; exact Or.inr ⟨hlt, hlen, hpos⟩

theorem chainsEpochInvA_pushChain (hrecv : Party.A.sendsIn (epA + 1) = false)
    (g_new : GhostChain) (hg_ep : g_new.epoch = epA + 1) (hg_key : g_new.key.isNone = false) :
    ChainsEpochInvA (epA + 1) (pushChain cs g_new) := by
  have hmod : (epA + 1) % 2 = 0 := by
    change decide ((epA + 1) % 2 = 1) = false at hrecv; rw [decide_eq_false_iff_not] at hrecv; omega
  refine ⟨fun g hg hnone => ?_, ?_⟩
  · rw [pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact h.1 g (List.mem_of_mem_drop hg) hnone
    · rw [hg_key] at hnone; cases hnone
  · rcases h.2 with ⟨h10, hpos⟩ | ⟨hlt, hlen, hdrop⟩
    · refine Or.inl ⟨by omega, fun e he => ?_⟩
      rw [pushChain_eq_drop_append, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · rw [List.map_drop] at he; exact hpos e (List.mem_of_mem_drop he)
      · omega
    · by_cases h9 : epA = 9
      · subst h9; refine Or.inl ⟨by omega, fun e he => ?_⟩
        rw [pushChain_eq_drop_append, show (cs.length + 1) - 5 = 1 by omega,
          List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · rw [List.map_drop] at he; exact hdrop e he
        · omega
      · rw [pushChain_eq_drop_append, show (cs.length + 1) - 5 = 0 by omega, List.drop_zero]
        refine Or.inr ⟨by omega, by simp [hlen]; omega, fun e he => ?_⟩
        rw [List.map_append, List.map_singleton, List.drop_append_of_le_length (by simp [hlen]),
          List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hdrop e he
        · omega

theorem chainsEpochInvA_resolve (k : PublicKey) :
    ChainsEpochInvA epA (cs.map fun g => if g.key.isNone then { g with key := some k } else g) := by
  have hmap_ep : (cs.map fun g => if g.key.isNone then { g with key := some k } else g).map (·.epoch) = cs.map (·.epoch) := by
    rw [List.map_map]; exact List.map_congr_left fun g _ => by dsimp only [Function.comp_apply]; split <;> rfl
  refine ⟨fun g hg hnone => ?_, ?_⟩
  · rcases List.mem_map.1 hg with ⟨g₀, _, rfl⟩
    by_cases hn : g₀.key.isNone = true <;> simp [hn] at hnone
  · rcases h.2 with ⟨h10, hpos⟩ | ⟨hlt, hlen, hdrop⟩
    · rw [hmap_ep]; exact Or.inl ⟨h10, hpos⟩
    · rw [List.length_map, hmap_ep]; exact Or.inr ⟨hlt, hlen, hdrop⟩

end ChainsASec

theorem nodup_distinct_epoch {cs : List GhostChain} (hnodup : (cs.map (·.epoch)).Nodup)
    {ci : ℕ} {g : GhostChain} (hg : cs[ci]? = some g) :
    ∀ j < cs.length, j ≠ ci → ∀ g_j, cs[j]? = some g_j → g_j.epoch ≠ g.epoch := by
  intro j hj hne g_j hgj heq
  have hci := (List.getElem?_eq_some_iff.mp hg).1
  have h1 : (cs.map (·.epoch))[j]'(by simp [hj]) = g_j.epoch := by
    rw [List.getElem_map, Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hgj)]
  have h2 : (cs.map (·.epoch))[ci]'(by simp [hci]) = g.epoch := by
    rw [List.getElem_map, Option.some.inj ((List.getElem?_eq_getElem hci).symm.trans hg)]
  have hinj_fn := List.nodup_iff_injective_getElem.mp hnodup
  exact hne (Fin.ext_iff.mp (@hinj_fn ⟨j, by simp [hj]⟩ ⟨ci, by simp [hci]⟩ (by dsimp only; rw [h1, h2, heq])))

section HonestSec
variable (P : Params PQ PQC) (Dh : DHFun BV256 Pt) (encT : Pt → PublicKey)

theorem honestEntryInv_len_lt (epExp : ℕ → BV256) {w : Bytes} {c : Fig8C Pt}
    (hinv : HonestEntryInv P Dh encT epExp (w, c)) : w.length < 2 ^ 32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hinv; exact h

theorem honestEntryInv_eq_raw (epExp : ℕ → BV256) {w : Bytes} {c : Fig8C Pt}
    (hinv : HonestEntryInv P Dh encT epExp (w, c)) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    {pq_st pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv pq_st h.pqRatchet = .ok (pq', salt)) :
    h.messageVersion = currentVersion ∧ h.senderRatchetKey = encT (Dh.dh (epExp c.1.1) Dh.base) ∧
    h.counter.toNat + 1 = c.2.1 ∧ effectiveHkdfSalt32 salt = c.2.2.2 ∧
    c = ((c.1.1, some (Dh.dh (epExp c.1.1) Dh.base)), (h.counter.toNat + 1,
    ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt))) := by
  rcases hinv with ⟨_, _, _, hraw, _, _, hT, h₀, body₀, hparse₀, hver, hsrk, hctr, _, hspqr₀, _⟩
  rcases Prod.mk.inj (Option.some.inj (hparse.symm.trans hparse₀)) with ⟨rfl, rfl⟩
  rcases hspqr₀ pq_st with ⟨pq₀', salt₀, hspqr₀', hsalt₀⟩
  have hsalt : effectiveHkdfSalt32 salt = c.2.2.2 := by
    have : salt = salt₀ := congrArg Prod.snd (Except.ok.inj (hspqr.symm.trans hspqr₀'))
    rw [this]; exact hsalt₀
  refine ⟨hver, hsrk, hctr, hsalt, ?_⟩
  rcases c with ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩; dsimp only at hT hctr hraw hsalt; rw [hT, ← hctr, hraw, hsalt]

theorem honestEntryInv_unique (hinj : Function.Injective encT) (epExp : ℕ → BV256)
    {w : Bytes} {c₁ c₂ : Fig8C Pt} (h₁ : HonestEntryInv P Dh encT epExp (w, c₁))
    (h₂ : HonestEntryInv P Dh encT epExp (w, c₂))
    (hcoll : Dh.dh (epExp c₁.1.1) Dh.base = Dh.dh (epExp c₂.1.1) Dh.base → c₁.1.1 = c₂.1.1) :
    c₁ = c₂ := by
  have h₁' := h₁
  rcases h₁' with ⟨_, _, _, _, _, _, _, h, body, hparse, _, _, _, _, hspqr₁, _⟩
  rcases hspqr₁ default with ⟨pq', _, hspqr, _⟩
  rcases honestEntryInv_eq_raw P Dh encT epExp h₁ hparse hspqr with ⟨_, hsrk₁, _, _, heq₁⟩
  rcases honestEntryInv_eq_raw P Dh encT epExp h₂ hparse hspqr with ⟨_, hsrk₂, _, _, heq₂⟩
  rw [heq₁, heq₂, hcoll (hinj (hsrk₁.symm.trans hsrk₂))]

end HonestSec

theorem fwdPure_of_inTransit_false {Key : Type} {ℓ : ℕ} (sm : Fig8Sch Key Pt ℓ)
    (Δ qep : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (s : SSt ℓ) (Q : Party) (w : Bytes) (c_out : Fig8C Pt) (s_fig8 : Fig8GS Pt ℓ)
    (hhon : ∀ wc ∈ s.honest, wc.1 = toWire wc.2) (hw : toWire c_out = w)
    (htr : (s.mir.inTransit Q.other w).isSome = false) :
    fwdPure sm Δ qep cfg s Q c_out s_fig8 = injectPure sm Δ qep cfg Q c_out s_fig8 := by
  unfold fwdPure
  have hany : s.honest.any (fun wc => decide (wc.2 = c_out) && (s.mir.inTransit Q.other wc.1).isSome) = false := by
    rw [List.any_eq_false]; intro wc hwc; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro heq; rw [hhon wc hwc, heq, hw, htr]; exact Bool.false_ne_true
  rw [hany]; rfl

theorem inTransit_fig8_isSome_of_toWire {ℓ : ℕ} {s_R : GhostGS PQ ℓ} {s : SSt ℓ}
    {s_fig8 : Fig8GS Pt ℓ} (hmeta : SameMeta s_R s s_fig8) (Q : Party) (w : Bytes) (c_out : Fig8C Pt)
    (hw : toWire c_out = w) (htr : (s.mir.inTransit Q.other w).isSome = false) :
    (s_fig8.inTransit Q.other c_out).isSome = false := by
  rw [Bool.eq_false_iff]; intro hsome
  rcases Option.isSome_iff_exists.mp hsome with ⟨r_fig8, hr_fig8⟩
  have hpred := List.find?_some hr_fig8
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  have hmap_mem : (r_fig8.pos, w) ∈ s_fig8.trans.map (fun r => (r.pos, toWire r.ct)) :=
    hw ▸ hpred.2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hr_fig8)
  rw [← hmeta.htrans_fig8, List.mem_map] at hmap_mem
  rcases hmap_mem with ⟨r_mir, hr_mir, hpair⟩
  have hmir_some : (s.mir.inTransit Q.other w).isSome = true := by
    unfold SM.GameState.inTransit; rw [Option.isSome_iff_ne_none]; intro hnone
    have hpos : r_mir.pos = r_fig8.pos := congrArg Prod.fst hpair
    have hct : r_mir.ct = w := congrArg Prod.snd hpair
    exact List.find?_eq_none.mp hnone r_mir hr_mir (by simp [hpos, hpred.1, hct])
  rw [hmir_some] at htr; cases htr

theorem addrsOk_send_other (P : Params PQ PQC) (Q : Party) (unackA : Bool) :
    addressCheckPasses (if Q == Party.A && unackA then P.addrAB else none) (P.expectedAddrs Q.other) = true := by
  unfold addressCheckPasses Params.expectedAddrs Party.other
  cases Q <;> cases unackA <;> cases P.addrAB <;> simp

theorem length_signalWireCodec_encode_ge_one (codec : SignalMessageProtoCodec) (h : SignalHeader) (body : Bytes) :
    1 ≤ ((signalWireCodec codec).encode h body).length := by
  simp [signalWireCodec, serializeContent]

private theorem honestEntryInv_of_lAead_enc (P : Params PQ PQC) (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hrt : RoundTrip.RtHyp P ℓ) (hS : SpqrOffCorrectLocal P.spqr)
    (epExp : ℕ → BV256) (Q : Party) (t i : ℕ)
    (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true) (hi1 : 1 ≤ i) (hi32 : i < 2 ^ 32)
    (seed : BV256) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg))
    (hsalt : pub.salt = effectiveHkdfSalt32 salt) :
    let T := Dh.dh (epExp t) Dh.base
    let ct_aead := ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).enc
      seed (i, (t, some T)) (pub, m)
    let c : Fig8C Pt := ((t, some T), (i, ct_aead))
    HonestEntryInv P Dh encT epExp (toWire c, c) := by
  intro T ct_aead c
  have hsender : Party.senderOf t = Q := by cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends ⊢ <;> omega
  set h_hdr := lHeader encT i (t, some T) pub
  set mk := deriveMessageKeys P.C.F (some pub.salt) (keyToBytes32 seed)
  set body := ((cbcPkcs7EncryptOnly P.C.E ℓ).enc (mk.1.1, mk.1.2) m).toList.flatMap blockToBytesLE
  set ser := (signalWireCodec P.codec).encode h_hdr body
  set tag := (hmacScheme P.C.F).tag mk.2 ((lIds idOf t).toList ++ ser)
  set w := toWire c
  have hw_eq : w = ser ++ tagBytes tag := rfl
  have hser_ge1 := length_signalWireCodec_encode_ge_one P.codec h_hdr body
  have htag_len := length_tagBytes tag
  have hw_sub : w.length - 8 = ser.length := by rw [hw_eq, List.length_append, htag_len]; omega
  have htake : w.take (w.length - 8) = ser := by rw [hw_sub, hw_eq, List.take_left]
  have hdrop : bytesToWord64LE (w.drop (w.length - 8)) = tag := by rw [hw_sub, hw_eq, List.drop_left, tag8_tagBytes]
  have hsentA : RoundTrip.SentAddrs P pub.addrs := by
    rw [haddrs_pub]; cases Q <;> cases unackA <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  refine ⟨rfl, by rw [hw_eq, List.length_append, htag_len]; change ¬ (ser.length + 8 < 9); change 1 ≤ ser.length at hser_ge1; omega, ht_ge1, by rw [htake, hdrop]; rfl,
    hi1, hi32, rfl, h_hdr, body,
    by rw [htake]; exact RoundTrip.RtHyp.parse hrt h_hdr body rfl (Or.inr ⟨_, _, _, _, hspqr_send⟩) hsentA (RoundTrip.length_cbcBody _),
    rfl, rfl,
    by change (BitVec.ofNat 32 (i - 1)).toNat + 1 = i
       have hlt : i - 1 < 4294967296 := by omega
       rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
    by rw [hsender]; change addressCheckPasses pub.addrs (P.expectedAddrs Q.other) = true; rw [haddrs_pub]; exact addrsOk_send_other P Q unackA,
    fun pq_st₂ => let ⟨pq₂', hr⟩ := hS.2.1 pq_st rq pq' salt pub.pqmsg hspqr_send pq_st₂; ⟨pq₂', salt, hr, hsalt.symm⟩,
    by rw [hw_eq, List.length_append, htag_len]; exact RoundTrip.RtHyp.encode_length_lt hrt h_hdr body (Or.inr ⟨_, _, _, _, hspqr_send⟩) hsentA (RoundTrip.length_cbcBody _)⟩

section LFig8Send
variable (P : Params PQ PQC) (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (hrt : RoundTrip.RtHyp P ℓ) (hS : SpqrOffCorrectLocal P.spqr)
  (epExp : ℕ → BV256) (Q : Party) (st : Fig8St Pt) (t : ℕ)
include hrt hS

theorem lFig8_send_step_not_inWin
    (hst_id : st.id = Q) (htcur : st.tcur = t) (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true)
    (hγ : st.γ = .exp (epExp t)) (hTcur : st.curCkaMsg = some (Dh.dh (epExp t) Dh.base))
    (v : RatchetSenderState (BV256)) (hvS : st.vS = some v) (hv_lt : v.lastIndex + 1 < 2 ^ 32)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (c_cka : BV256) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg))
    (hsalt : pub.salt = effectiveHkdfSalt32 salt) :
    let res := (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send st (pub, m) c_cka
    let st' := res.1
    let c := res.2
    st'.id = Q ∧ st'.root = st.root ∧ st'.tcur = t ∧ st'.γ = .exp (epExp t) ∧
    st'.curCkaMsg = some (Dh.dh (epExp t) Dh.base) ∧ st'.vR = st.vR ∧
    (∃ v', st'.vS = some v' ∧ v'.lastIndex = v.lastIndex + 1) ∧
    c.1 = (t, some (Dh.dh (epExp t) Dh.base)) ∧ c.2.1 = v.lastIndex + 1 ∧
    HonestEntryInv P Dh encT epExp (toWire c, c) := by
  have hnot_succ : st.id.sendsIn (st.tcur + 1) = false := by rw [hst_id, htcur]; exact sendsIn_succ_of_sendsIn Q t hsends
  unfold lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG; dsimp only
  rw [hnot_succ, ite_eq_right Bool.false_ne_true, hvS, htcur, hTcur]
  exact ⟨hst_id, rfl, rfl, hγ, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    honestEntryInv_of_lAead_enc P Dh encT idOf hrt hS epExp Q t (v.lastIndex + 1)
      ht_ge1 hsends (by omega) hv_lt _ pub m unackA haddrs_pub hspqr_send hsalt⟩

theorem lFig8_send_step_inWin (T_other : Pt)
    (hst_id : st.id = Q) (htcur : st.tcur + 1 = t) (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true)
    (hγ : st.γ = .pub T_other)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (c_cka : BV256) (hc_cka : c_cka = epExp t) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg))
    (hsalt : pub.salt = effectiveHkdfSalt32 salt) :
    let res := (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).send st (pub, m) c_cka
    let st' := res.1
    let c := res.2
    st'.id = Q ∧
    st'.root = (rootKdf P.C.F st.root (encPt (Dh.dh (epExp t) T_other))).1 ∧
    st'.tcur = t ∧ st'.γ = .exp (epExp t) ∧
    st'.curCkaMsg = some (Dh.dh (epExp t) Dh.base) ∧ st'.vR = st.vR ∧
    (∃ v', st'.vS = some v' ∧ v'.lastIndex = 1) ∧
    c.1 = (t, some (Dh.dh (epExp t) Dh.base)) ∧ c.2.1 = 1 ∧
    HonestEntryInv P Dh encT epExp (toWire c, c) := by
  have hsends_succ : st.id.sendsIn (st.tcur + 1) = true := by rw [hst_id, htcur]; exact hsends
  unfold lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG dhScheme; dsimp only
  rw [hsends_succ, ite_eq_left rfl, hγ, hc_cka, htcur]; dsimp only; rw [Nat.zero_add]
  exact ⟨hst_id, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    honestEntryInv_of_lAead_enc P Dh encT idOf hrt hS epExp Q t 1
      ht_ge1 hsends (by decide) (by decide) _ pub m unackA haddrs_pub hspqr_send hsalt⟩

end LFig8Send

private theorem find_fig8_eq_of_map {ℓ : ℕ} {L_mir : List (SM.Record (Plain ℓ) (Bytes))}
    {L_fig8 : List (SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))}
    (hmap : L_mir.map (fun r => (r.pos, r.ct)) = L_fig8.map (fun r => (r.pos, toWire r.ct)))
    (Q : Party) (w : Bytes) (c : Fig8C Pt)
    (hiff : ∀ r ∈ L_fig8, decide (r.ct = c) = decide (toWire r.ct = w)) :
    (L_mir.find? fun r => r.pos.sender == Q && decide (r.ct = w)).map (fun r => (r.pos, r.ct)) =
    (L_fig8.find? fun r => r.pos.sender == Q && decide (r.ct = c)).map (fun r => (r.pos, toWire r.ct)) := by
  induction L_mir generalizing L_fig8 with
  | nil => cases L_fig8 <;> [rfl; cases hmap]
  | cons r₁ L₁ ih =>
    cases L_fig8 with
    | nil => cases hmap
    | cons r₂ L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have hp : r₁.pos = r₂.pos := congrArg Prod.fst hmap.1
      have hc : r₁.ct = toWire r₂.ct := congrArg Prod.snd hmap.1
      simp only [List.find?_cons, hp, hiff r₂ List.mem_cons_self, ← hc]; split
      · simp [hp, hc]
      · exact ih hmap.2 (fun r hr => hiff r (List.mem_cons_of_mem r₂ hr))

theorem deliver_inTransit_sync (P : Params PQ PQC) {ℓ : ℕ} (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (hinj : Function.Injective encT) (epExp : ℕ → BV256) (M : ℕ)
    {s_R : GhostGS PQ ℓ} {s : SSt ℓ} {s_fig8 : Fig8GS Pt ℓ} (hmeta : SameMeta s_R s s_fig8)
    (hhon : ∀ wc ∈ s.honest, HonestEntryInv P Dh encT epExp wc ∧ wc.2.1.1 ≤ M)
    (htrans_hon : ∀ r ∈ s_fig8.trans,
    (toWire r.ct, r.ct) ∈ s.honest ∧ r.pos.sender = Party.senderOf r.ct.1.1)
    (hcoll : ∀ t₁ t₂, t₁ ≤ M → t₂ ≤ M → Dh.dh (epExp t₁) Dh.base = Dh.dh (epExp t₂) Dh.base → t₁ = t₂)
    (Q : Party) (w : Bytes) {r_mir : SM.Record (Plain ℓ) (Bytes)}
    (htr_mir : s.mir.inTransit Q.other w = some r_mir) :
    (∃ r_R, s_R.inTransit Q.other w = some r_R ∧ r_R.pos = r_mir.pos) ∧ ∃ c r_fig8, (w, c) ∈ s.honest ∧
    Party.senderOf c.1.1 = Q.other ∧ s_fig8.inTransit Q.other c = some r_fig8 ∧ r_fig8.pos = r_mir.pos ∧
    (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c ∧
    ∀ {Key : Type} (sm : Fig8Sch Key Pt ℓ)
    (Δ qep : ℕ) (cfg : SM.Config (LibsignalMsgPublicPart × Plain ℓ)),
    fwdPure sm Δ qep cfg s Q c s_fig8 = deliverPure sm cfg Q c s_fig8 := by
  have hR_map := hmeta.inTransit_R_map Q.other w
  rw [htr_mir, Option.map_some] at hR_map
  rcases Option.map_eq_some_iff.mp hR_map with ⟨r_R, hr_R, hpair_R⟩
  have hmir_pred := List.find?_some htr_mir
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmir_pred
  have hmap_mem : (r_mir.pos, w) ∈ s_fig8.trans.map (fun r => (r.pos, toWire r.ct)) :=
    hmeta.htrans_fig8 ▸ hmir_pred.2 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some htr_mir)
  rcases List.mem_map.1 hmap_mem with ⟨r₀, hr₀, hpair₀⟩
  have hw₀ : toWire r₀.ct = w := congrArg Prod.snd hpair₀
  set c := r₀.ct
  have hc_mem : (w, c) ∈ s.honest := hw₀ ▸ (htrans_hon r₀ hr₀).1
  have hc_sender : Party.senderOf c.1.1 = Q.other := by
    have hpos₀ : r₀.pos = r_mir.pos := congrArg Prod.fst hpair₀
    rw [← (htrans_hon r₀ hr₀).2, hpos₀, hmir_pred.1]
  have hiff : ∀ r ∈ s_fig8.trans, decide (r.ct = c) = decide (toWire r.ct = w) := fun r hr => by
    by_cases hrc : r.ct = c
    · simp [hrc, hw₀]
    · have hne_w : toWire r.ct ≠ w := fun heq_w =>
        have hm : (w, r.ct) ∈ s.honest := heq_w ▸ (htrans_hon r hr).1
        hrc (honestEntryInv_unique P Dh encT hinj epExp (hhon _ hm).1 (hhon _ hc_mem).1
          (hcoll _ _ (hhon _ hm).2 (hhon _ hc_mem).2))
      simp [hrc, hne_w]
  have hfig8_map := (find_fig8_eq_of_map hmeta.htrans_fig8 Q.other w c hiff).symm
  change (s_fig8.inTransit Q.other c).map (fun r => (r.pos, toWire r.ct)) =
    (s.mir.inTransit Q.other w).map (fun r => (r.pos, r.ct)) at hfig8_map
  rw [htr_mir, Option.map_some] at hfig8_map
  rcases Option.map_eq_some_iff.mp hfig8_map with ⟨r_fig8, hr_fig8, hpair_fig8⟩
  refine ⟨⟨r_R, hr_R, congrArg Prod.fst hpair_R⟩, c, r_fig8, hc_mem, hc_sender, hr_fig8, congrArg Prod.fst hpair_fig8, ?_, ?_⟩
  · cases hfind : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
    | none => exfalso; have := List.find?_eq_none.mp hfind (w, c) hc_mem; simp [hc_sender] at this
    | some wc' =>
      dsimp only [Option.map]; congr 1
      have hpred' := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hpred'
      rcases wc' with ⟨w', c'⟩; dsimp only at hpred' ⊢; rcases hpred' with ⟨rfl, _⟩
      exact honestEntryInv_unique P Dh encT hinj epExp (hhon _ (List.mem_of_find?_eq_some hfind)).1 (hhon _ hc_mem).1
        (hcoll _ _ (hhon _ (List.mem_of_find?_eq_some hfind)).2 (hhon _ hc_mem).2)
  · intro _ sm Δ qep cfg; unfold fwdPure
    rw [List.any_eq_true.2 ⟨(w, c), hc_mem, by simp [htr_mir]⟩]; rfl

theorem mem_chains_epoch_of_adj (Q : Party) (epQ t : ℕ) (cs : List GhostChain)
    (hcsA : Q = .A → cs.map (·.epoch) = epListA (epQ / 2))
    (hcsB : Q = .B → cs.map (·.epoch) = epListB ((epQ + 1) / 2))
    (ht1 : 1 ≤ t) (ht_le : t ≤ epQ) (hep_le : epQ ≤ t + 1) (hrecv : Q.sendsIn t = false) :
    t ∈ cs.map (·.epoch) := by
  have hmem : ∀ {d m k : ℕ}, d ≤ k → k < m → k ∈ (List.range m).drop d := by
    intro d m k h1 h2; rw [List.mem_iff_getElem]
    exact ⟨k - d, by simp; omega, by simp; omega⟩
  cases Q with
  | A =>
    simp only [Party.sendsIn, beq_eq_false_iff_ne] at hrecv
    rw [hcsA rfl, show t = 2 * (epQ / 2) by omega]
    unfold epListA rawEpListA; rw [← List.map_drop, List.mem_map]
    exact ⟨epQ / 2, hmem (by omega) (by omega), rfl⟩
  | B =>
    simp only [Party.sendsIn, show t ≠ 0 by omega, not_false_eq_true, bne_iff_ne, Ne, decide_true,
      Bool.true_and, beq_eq_false_iff_ne] at hrecv
    rw [hcsB rfl, show t = 2 * ((epQ + 1) / 2 - 1) + 1 by omega]
    unfold epListB rawEpListB; rw [← List.map_drop, List.mem_map]
    exact ⟨(epQ + 1) / 2 - 1, hmem (by omega) (by omega), rfl⟩

end GhostL

/-- Full coupling invariant between `s_R`, `(s, s_fig8)`, `ec`, `winBefore`, and `epExp`. -/
structure SimInv (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q r : ℕ) (x₀ : BV256) (s_R : GhostGS PQ ℓ)
    (s : SSt ℓ) (s_fig8 : Fig8GS Pt ℓ) (ec : EC) (winBefore : ℕ → Bool)
    (epExp : ℕ → BV256) : Prop where
  hmeta : SameMeta s_R s s_fig8
  hcomp : ∀ p ∈ s.mir.comp, SM.healedBy s.mir.tL 3 p.epoch = false
  hec : ValidEagerCoins s.mir ec
  hwinBefore : ∀ j < s.amb, winBefore j = false
  hamb : s.amb + r ≤ q
  hamb_strict : (0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B) → s.amb + r < q
  hidx_le : ∀ Q, s.mir.idx Q + r ≤ q
  hhon_len : s.honest.length + r ≤ q
  hep_le : ∀ Q, s.mir.epoch Q ≤ qep
  hep_adj : ∀ Q, (inWin s.mir Q = true → s.mir.epoch Q ≤ s.mir.epoch Q.other) ∧
    s.mir.epoch Q ≤ s.mir.epoch Q.other + 1
  hst_R : ∀ Q, s_R.st Q = expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s Q (s_fig8.st Q) (ec Q)
  hst_id : ∀ Q, (s_fig8.st Q).id = Q
  htcur : ∀ Q, (s_fig8.st Q).tcur = s.mir.epoch Q
  hepExp0 : epExp 0 = x₀
  hspur : ∀ Q, ∃ rk_base T_base,
    (inWin s.mir Q = true →
      (s_fig8.st Q).root = rk_base ∧
      (s_fig8.st Q).γ = .pub T_base ∧
      T_base ≠ 0 ∧
      epExp (s.mir.epoch Q + 1) = ec Q) ∧
    (inWin s.mir Q = false →
      (s_fig8.st Q).γ = .exp (epExp (s.mir.epoch Q)) ∧
      (0 < s.mir.epoch Q →
        (s_fig8.st Q).root = (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (s.mir.epoch Q)) T_base))).1 ∧
        (s_fig8.st Q).curCkaMsg = some (Dh.dh (epExp (s.mir.epoch Q)) Dh.base)) ∧
      ∃ vS, (s_fig8.st Q).vS = some vS ∧ vS.lastIndex = s.mir.idx Q) ∧
    (∀ wc ∈ s.honest, Party.senderOf wc.2.1.1 = Q.other →
      wc.2.1.1 ≤ s.mir.epoch Q → wc.2.1.1 ∉ (s.chains Q).map (·.epoch) →
      0 < s.mir.epoch Q ∧
      spurBadSingle P encPt Dh Q rk_base T_base wc.1 wc.2.2.2.2 (epExp wc.2.1.1)
        (epExp (maxActiveEp s.mir Q)) = false)
  hchainsA : ChainsEpochInvA (s.mir.epoch .A) (s.chains .A)
  hchainsA_ep : (s.chains .A).map (·.epoch) = epListA (s.mir.epoch .A / 2)
  hchainsB_ep : (s.chains .B).map (·.epoch) = epListB ((s.mir.epoch .B + 1) / 2)
  hchainsB_none : ∀ g ∈ s.chains .B, g.key.isNone = false
  hcorrB0 : (.B, 0) ∈ s.mir.corrs → ∀ g ∈ s.chains .A, g.key.isNone = false
  hchains_sync : ∀ Q g, g ∈ s.chains Q →
    g.epoch ≤ s.mir.epoch Q ∧
    Q.sendsIn g.epoch = false ∧
    (if g.key.isNone then some (encT (Dh.dh x₀ Dh.base)) else g.key) =
      some (encT (Dh.dh (epExp g.epoch) Dh.base)) ∧
    ∃ v, (s_fig8.st Q).vR g.epoch = some v ∧ ChainSync g v
  hhon : ∀ wc ∈ s.honest,
    HonestEntryInv P Dh encT epExp wc ∧
    wc.2.1.1 ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) ∧
    (Party.senderOf wc.2.1.1).sendsIn wc.2.1.1 = true ∧
    wc.2.1.1 ≤ s.mir.epoch (Party.senderOf wc.2.1.1)
  htrans_hon : ∀ rec_f ∈ s_fig8.trans,
    (toWire rec_f.ct, rec_f.ct) ∈ s.honest ∧
    rec_f.pos.sender = Party.senderOf rec_f.ct.1.1 ∧
    rec_f.pos.epoch = rec_f.ct.1.1 ∧
    rec_f.pos.idx = rec_f.ct.2.1
  hcoll : ∀ t₁ t₂,
    t₁ ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) →
    t₂ ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) →
    Dh.dh (epExp t₁) Dh.base = Dh.dh (epExp t₂) Dh.base → t₁ = t₂

theorem simInv_init (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (b : Bool) (k_root x₀ eA₀ pqrKey : BV256)
    (hcoll0 : Dh.dh eA₀ Dh.base ≠ Dh.dh x₀ Dh.base) :
    let sm_R := libsignalSessionScheme P ℓ encPt lam
    let sm_fig8 := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    let s_R := SM.initState sm_R.sendPart (k_root, x₀, eA₀, pqrKey) b
    let s := initSim (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let s_fig8 := SM.initState sm_fig8 (k_root, x₀) b
    let ec : EC := fun Q => match Q with | .A => eA₀ | .B => 0
    let epExp : ℕ → BV256 := fun t => if t = 0 then x₀ else if t = 1 then eA₀ else 0
    SimInv P ℓ Dh encPt encT qep q q x₀ s_R s s_fig8 ec (fun _ => false) epExp := by
  intro sm_R sm_fig8 s_R s s_fig8 ec epExp
  letI : DecidableEq PQ := Classical.decEq PQ
  have hM := libX25519Rel_model hX
  have hT0 : Dh.dh x₀ Dh.base ≠ 0 := hM.dh_ne_zero x₀ Dh.base hM.base_ne_zero
  refine
    { hmeta := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hcomp := by intro _ h; cases h
      hec := fun R hR => by cases R <;> [cases hR; rfl]
      hwinBefore := fun _ _ => rfl
      hamb := by change 0 + q ≤ q; omega
      hamb_strict := by rintro (h | h) <;> cases h
      hidx_le := fun _ => by change 0 + q ≤ q; omega
      hhon_len := by change 0 + q ≤ q; omega
      hep_le := fun _ => Nat.zero_le qep
      hep_adj := fun _ => ⟨fun _ => le_rfl, Nat.le_succ 0⟩
      hst_R := fun Q => by
        cases Q with
        | A =>
          have hinitA := (libSessionR_initA_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf hX lam k_root x₀ eA₀ pqrKey).1
          have hres : resolveSim (encT (Dh.dh x₀ Dh.base)) s =
              { s with chains := fun Q => if Q == Party.A then [⟨some (encT (Dh.dh x₀ Dh.base)), 0, 0, []⟩] else [] } := by
            unfold resolveSim resolveSpkChains; dsimp only [s, initSim]; congr 1; funext R; cases R <;> rfl
          change sm_R.initA (k_root, x₀, eA₀, pqrKey) = _
          rw [hinitA]; unfold expectedGhost; rw [hres]; rfl
        | B =>
          change sm_R.initB (k_root, x₀, eA₀, pqrKey) = _
          rw [libSessionR_initB_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam k_root x₀ eA₀ pqrKey]; rfl
      hst_id := fun Q => by cases Q <;> rfl
      htcur := fun Q => by cases Q <;> rfl
      hepExp0 := rfl
      hspur := by
        intro Q
        cases Q with
        | A =>
          refine ⟨(rootKdf P.C.F k_root (encPt lam)).1, Dh.dh x₀ Dh.base,
            fun _ => ⟨rfl, rfl, hT0, rfl⟩, (fun h => by change true = false at h; cases h), (fun _ h => by cases h)⟩
        | B =>
          refine ⟨(rootKdf P.C.F k_root (encPt lam)).1, Dh.dh x₀ Dh.base,
            (fun h => by change false = true at h; cases h),
            (fun _ => ⟨rfl, fun h => by change 0 < 0 at h; omega, ⟨_, rfl, rfl⟩⟩), (fun _ h => by cases h)⟩
      hchainsA := by
        refine ⟨fun g hg _ => ?_, Or.inr ⟨by change 0 < 10; decide, by change 1 = 0 / 2 + 1; rfl, by change ∀ e ∈ ([0] : List ℕ).tail, 0 < e; simp⟩⟩
        change g ∈ [⟨none, 0, 0, []⟩] at hg; rw [List.mem_singleton] at hg; subst hg; rfl
      hchainsA_ep := by dsimp only [s, initSim]; simp [epListA, rawEpListA]
      hchainsB_ep := by dsimp only [s, initSim]; simp [epListB, rawEpListB]
      hchainsB_none := by intro _ h; cases h
      hcorrB0 := by intro h; cases h
      hchains_sync := fun Q g hg => by
        cases Q with
        | B => cases hg
        | A =>
          change g ∈ [⟨none, 0, 0, []⟩] at hg; rw [List.mem_singleton] at hg; subst hg
          exact ⟨le_rfl, rfl, rfl, ⟨_, rfl, ChainSync.init none 0 _⟩⟩
      hhon := by intro _ h; cases h
      htrans_hon := by intro _ h; cases h
      hcoll := by
        change ∀ t₁ t₂, t₁ ≤ 1 → t₂ ≤ 1 → Dh.dh (epExp t₁) Dh.base = Dh.dh (epExp t₂) Dh.base → t₁ = t₂
        intro t₁ t₂ ht₁ ht₂ hdh
        rcases (show t₁ = 0 ∨ t₁ = 1 by omega) with rfl | rfl <;>
          rcases (show t₂ = 0 ∨ t₂ = 1 by omega) with rfl | rfl
        · rfl
        · exact False.elim (hcoll0 hdh.symm)
        · exact False.elim (hcoll0 hdh)
        · rfl }

theorem hcorrB0_accept_set {ℓ : ℕ} {s : SSt ℓ} {Q : Party} {pos : SM.Pos}
    {ci : ℕ} {g : GhostChain} {i : ℕ} (hg : (s.chains Q)[ci]? = some g) (h : CorrB0 s) :
    (.B, 0) ∈ (s.mir.accept Q () pos).corrs →
    ∀ g' ∈ (fUpd s.chains Q ((s.chains Q).set ci (g.accept i))) .A,
    g'.key.isNone = false := by
  intro hcorr g' hg'
  cases Q with
  | B => rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)] at hg'; exact h hcorr g' hg'
  | A =>
    rw [Function.update_self] at hg'
    rcases List.mem_or_eq_of_mem_set hg' with hg' | rfl
    · exact h hcorr g' hg'
    · rw [accept_key]; exact h hcorr g (List.mem_of_getElem? hg)

private theorem key_isNone_of_mem_modify_accept (cs : List GhostChain) (ci i : ℕ)
    (h : ∀ g' ∈ cs, g'.key.isNone = false) :
    ∀ g' ∈ cs.modify ci (·.accept i), g'.key.isNone = false := by
  induction cs generalizing ci with
  | nil => intro g' hg'; rw [List.modify_nil] at hg'; cases hg'
  | cons x xs ih =>
    intro g' hg'
    cases ci with
    | zero =>
      rcases List.mem_cons.mp (show g' ∈ x.accept i :: xs from hg') with rfl | hg'
      · rw [accept_key]; exact h x List.mem_cons_self
      · exact h g' (List.mem_cons_of_mem x hg')
    | succ ci =>
      rcases List.mem_cons.mp (show g' ∈ x :: xs.modify ci (·.accept i) from hg') with rfl | hg'
      · exact h g' List.mem_cons_self
      · exact ih ci (fun y hy => h y (List.mem_cons_of_mem x hy)) g' hg'

theorem hcorrB0_accept_modify {ℓ : ℕ} {s : SSt ℓ} {Q : Party} {pos : SM.Pos} {ci i : ℕ}
    (h : CorrB0 s) : (.B, 0) ∈ (s.mir.accept Q () pos).corrs →
    ∀ g' ∈ (fUpd s.chains Q ((s.chains Q).modify ci (·.accept i))) .A,
    g'.key.isNone = false := by
  intro hcorr g' hg'
  cases Q with
  | B => rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)] at hg'; exact h hcorr g' hg'
  | A => rw [Function.update_self] at hg'; exact key_isNone_of_mem_modify_accept (s.chains .A) ci i (h hcorr) g' hg'

theorem hcorrB0_accept_pushChain {ℓ : ℕ} {s : SSt ℓ} {Q : Party} {pos : SM.Pos}
    {g_new : GhostChain} (hg_key : g_new.key.isNone = false) (h : CorrB0 s) :
    (.B, 0) ∈ (s.mir.accept Q () pos).corrs →
    ∀ g' ∈ (fUpd s.chains Q (pushChain (s.chains Q) g_new)) .A, g'.key.isNone = false := by
  intro hcorr g' hg'
  cases Q with
  | B => rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)] at hg'; exact h hcorr g' hg'
  | A =>
    rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · exact h hcorr g' (List.mem_of_mem_drop hg')
    · exact hg_key

theorem hcorrB0_epMgmt_record {ℓ : ℕ} {s : SSt ℓ} {s₁ : MirGS ℓ}
    {Q : Party} {qep : ℕ} {bad isChall : Bool} {rec_mir : SM.Record (Plain ℓ) (Bytes)}
    (hep : s.mir.epMgmt 3 qep Q bad = some s₁) (h : CorrB0 s) :
    (.B, 0) ∈ (s₁.record 3 Q () rec_mir isChall).corrs → ∀ g' ∈ s.chains .A, g'.key.isNone = false :=
  fun hcorr => h ((epMgmt_fields (Q := .A) hep).2.2 ▸ hcorr)

theorem hcorrB0_afterCorr {ℓ : ℕ} {s : SSt ℓ} {Q : Party}
    {figSt : Fig8St Pt} {encT : Pt → PublicKey} {Dh : DHFun BV256 Pt} {x₀ : BV256}
    (hB0 : Q = .B → s.mir.epoch .B = 0 → figSt.γ = .exp x₀) (h : CorrB0 s) :
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => fUpd s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    (.B, 0) ∈ (s.mir.afterCorr Q).corrs →
      ∀ g' ∈ chains .A, g'.key.isNone = false := by
  intro chains hcorr g' hg'
  by_cases hcond : (Q == Party.B && s.mir.epoch Party.B == 0) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hQB, hep0⟩
    simp only [chains, hQB, hep0, beq_self_eq_true, Bool.and_self, ↓reduceIte, hB0 hQB hep0,
      Function.update_self, List.mem_map] at hg'
    rcases hg' with ⟨g, _, rfl⟩; cases hk : g.key <;> simp [hk]
  · have hcond_f := Bool.eq_false_iff.mpr hcond
    rw [show chains = s.chains by simp [chains, hcond_f]] at hg'
    rcases List.mem_cons.1 hcorr with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, hep0⟩; simp [hep0] at hcond_f
    · exact h htail g' hg'

theorem lFig8_receive_epoch_idx_eq (Dh : DHFun BV256 Pt)
    (encPt : Pt → Bytes) (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (st : Fig8St Pt) (c : Fig8C Pt)
    {st' : Fig8St Pt} {t' i' : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (h : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive st c = some (st', t', i', pm)) :
    t' = c.1.1 ∧ i' = c.2.1 := by
  rcases c with ⟨⟨t, T?⟩, ⟨i, ct⟩⟩
  unfold lFig8 SM.Construction.scheme SM.Construction.receive at h; dsimp only at h ⊢
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i v' i₀ m' heq
    have hpair := Option.some.inj h
    have hi : i₀ = i := by
      unfold lFS FSAEAD.fromAEADPRG at heq; dsimp only at heq
      split at heq
      · rcases Option.map_eq_some_iff.1 heq with ⟨_, _, h1⟩; cases h1; rfl
      · split at heq
        · cases heq
        · rcases Option.map_eq_some_iff.1 heq with ⟨_, _, h1⟩; cases h1; rfl
    exact ⟨(congrArg (fun x => x.2.1) hpair).symm, (congrArg (fun x => x.2.2.1) hpair).symm.trans hi⟩

end CryptoGames.LibsignalSM.Proofs.Refinement
