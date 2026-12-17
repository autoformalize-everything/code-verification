/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Coupling combinators for the C side

Combinators for `CloseByRefinesH` and `CloseByStateC`, structural lemmas for the eager C run and
evicted stops, and monotonicity of the probe flag.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))
local macro "GhostGS" pq:term:max l:term:max : term =>
  `(SM.GameState (GhostState $pq) (Plain $l) Bytes)
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "Fig8Sch" pt:term:max l:term:max : term =>
  `(SMScheme (BV256 × BV256) (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) BV256 (Fig8C $pt))
local macro "FSSch" pt:term:max l:term:max : term =>
  `(FSAEADScheme BV256 (FSAEAD.RatchetSenderState BV256)
      (FSAEAD.RatchetReceiverState BV256 BV256) (Header $pt)
      (LibsignalMsgPublicPart × Plain $l) (ℕ × LibsignalCiphertextWithSalt32))
local macro "SimCSt" pq:term:max pt:term:max l:term:max : term =>
  `(LibsignalToModularSchemeSimState $pq $pt $l)
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc Bytes)
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc Bytes $a)
local macro "cfgD0" P:term:max decT:term:max encT:term:max : term =>
  `(configEpoch0Distinguisher (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "cfgR1" P:term:max decT:term:max encT:term:max : term =>
  `(configR1OnCurve (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "sessSch" P:term:max l:term:max encPt:term:max lam:term:max : term =>
  `(libsignalSessionScheme $P $l $encPt $lam)
set_option hygiene false in
local macro "p9" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
set_option hygiene false in
local macro "p12" f:ident : term => `($f P ℓ Dh encPt encT decT idOf lam qep q δ)

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-! ## `CloseByRefinesH` -/

private def cWinH (n : ℕ) (cWin : ℕ → ProbComp Bool) (cHid : ProbComp Bool)
    (k : ℕ) : ProbComp Bool :=
  if k = n then cHid else cWin k

private theorem sum_range_cWinH (n : ℕ) (cWin : ℕ → ProbComp Bool) (cHid : ProbComp Bool) :
    (∑ k ∈ Finset.range (n + 1), 𝒟[cWinH n cWin cHid k] {true}) =
      (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + 𝒟[cHid] {true} := by
  rw [Finset.sum_range_succ]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by simp [cWinH, (Finset.mem_range.mp hk).ne]
  · simp [cWinH]

private theorem closeByRefinesH_iff {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool} :
    CloseByRefinesH n d cR cS cWin cEps0 cHid ↔
      CloseByRefines (n + 1) d cR cS (cWinH n cWin cHid) cEps0 := by
  unfold CloseByRefinesH CloseByRefines
  rw [sum_range_cWinH]
  have e : ∀ a b c d' e' : ℝ≥0∞, a + b + c + d' + e' = a + (b + e') + c + d' := fun _ _ _ _ _ => by
    ring
  simp only [e]

theorem boolDist_le_of_closeByRefinesH {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    (h : CloseByRefinesH n d cR cS cWin cEps0 cHid) :
    (𝒟[cR]).boolDist (𝒟[cS]) ≤
      (∑ k ∈ Finset.range n, 𝒟[cWin k] {true}) + 𝒟[cHid] {true} + d + 𝒟[cEps0] {true} := by
  have h' := boolDist_le_of_closeByRefines (closeByRefinesH_iff.mp h)
  rwa [sum_range_cWinH] at h'

theorem closeByRefinesH_of_eq (n : ℕ) {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    (h : cR = cS) :
    CloseByRefinesH n d cR cS cWin cEps0 cHid :=
  closeByRefinesH_iff.mpr (closeByRefines_of_eq (n + 1) h)

theorem closeByRefinesH_mono_d {n : ℕ} {d₁ d₂ : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    (hd : d₁ ≤ d₂) (h : CloseByRefinesH n d₁ cR cS cWin cEps0 cHid) :
    CloseByRefinesH n d₂ cR cS cWin cEps0 cHid :=
  closeByRefinesH_iff.mpr (closeByRefines_mono_d hd (closeByRefinesH_iff.mp h))

private theorem closeByRefinesH_of_win_eq_one {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.range n) (hone : 𝒟[cWin k₀] {true} = 1) :
    CloseByRefinesH n d cR cS cWin cEps0 cHid :=
  closeByRefinesH_iff.mpr <| closeByRefines_of_win_eq_one (k₀ := k₀)
    (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk₀)))
    (by simpa [cWinH, (Finset.mem_range.mp hk₀).ne] using hone)

private theorem closeByRefinesH_of_eps0_eq_one {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    (hone : 𝒟[cEps0] {true} = 1) :
    CloseByRefinesH n d cR cS cWin cEps0 cHid :=
  closeByRefinesH_iff.mpr (closeByRefines_of_eps0_eq_one hone)

theorem closeByRefinesH_of_hid_eq_one {n : ℕ} {d : ℝ≥0∞}
    {cR cS : ProbComp Bool} {cWin : ℕ → ProbComp Bool} {cEps0 cHid : ProbComp Bool}
    (hone : 𝒟[cHid] {true} = 1) :
    CloseByRefinesH n d cR cS cWin cEps0 cHid :=
  closeByRefinesH_iff.mpr <|
    closeByRefines_of_win_eq_one (k₀ := n) (by simp) (by simpa [cWinH] using hone)

theorem closeByRefinesH_congr_all {n : ℕ} {d : ℝ≥0∞}
    {cR₁ cR₂ cS₁ cS₂ : ProbComp Bool} {cWin₁ cWin₂ : ℕ → ProbComp Bool}
    {cEps0₁ cEps0₂ cHid₁ cHid₂ : ProbComp Bool}
    (hR : 𝒟[cR₁] = 𝒟[cR₂]) (hS : 𝒟[cS₁] = 𝒟[cS₂])
    (hWin : ∀ idx ∈ Finset.range n, 𝒟[cWin₁ idx] = 𝒟[cWin₂ idx])
    (hEps0 : 𝒟[cEps0₁] = 𝒟[cEps0₂]) (hHid : 𝒟[cHid₁] = 𝒟[cHid₂])
    (h : CloseByRefinesH n d cR₂ cS₂ cWin₂ cEps0₂ cHid₂) :
    CloseByRefinesH n d cR₁ cS₁ cWin₁ cEps0₁ cHid₁ := by
  have hsum : (∑ idx ∈ Finset.range n, 𝒟[cWin₁ idx] {true}) =
      ∑ idx ∈ Finset.range n, 𝒟[cWin₂ idx] {true} :=
    Finset.sum_congr rfl fun idx hidx => by rw [hWin idx hidx]
  unfold CloseByRefinesH at h ⊢
  rw [hR, hS, hsum, hEps0, hHid]
  exact h

theorem closeByRefinesH_bind {α : Type} (n : ℕ) (d : ℝ≥0∞) (oa : ProbComp α)
    {fR fS : α → ProbComp Bool} {fWin : ℕ → α → ProbComp Bool} {fEps0 fHid : α → ProbComp Bool}
    (h : ∀ a, CloseByRefinesH n d (fR a) (fS a) (fun k => fWin k a) (fEps0 a) (fHid a)) :
    CloseByRefinesH n d (oa >>= fR) (oa >>= fS) (fun k => oa >>= fWin k) (oa >>= fEps0)
      (oa >>= fHid) := by
  refine closeByRefinesH_iff.mpr ?_
  have hb := closeByRefines_bind (n + 1) d oa
    (fWin := fun k a => cWinH n (fun k => fWin k a) (fHid a) k)
    (fun a => closeByRefinesH_iff.mp (h a))
  refine closeByRefines_congr_cWin (fun idx _ => ?_) hb
  by_cases hk : idx = n <;> simp [cWinH, hk]

theorem closeByRefinesH_bind_of_bad {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (n : ℕ) {d₁ d₂ : ℝ≥0∞} (oa : ProbComp α) (bad : α → Bool)
    (hbad : 𝒟[oa] {a | bad a = true} ≤ d₁)
    {fR fS : α → ProbComp Bool} {fWin : ℕ → α → ProbComp Bool} {fEps0 fHid : α → ProbComp Bool}
    (h : ∀ a, bad a = false →
      CloseByRefinesH n d₂ (fR a) (fS a) (fun k => fWin k a) (fEps0 a) (fHid a)) :
    CloseByRefinesH n (d₁ + d₂) (oa >>= fR) (oa >>= fS) (fun k => oa >>= fWin k) (oa >>= fEps0)
      (oa >>= fHid) := by
  refine closeByRefinesH_iff.mpr ?_
  have hb := closeByRefines_bind_of_bad (n + 1) oa bad hbad
    (fWin := fun k a => cWinH n (fun k => fWin k a) (fHid a) k)
    (fun a ha => closeByRefinesH_iff.mp (h a ha))
  refine closeByRefines_congr_cWin (fun idx _ => ?_) hb
  by_cases hk : idx = n <;> simp [cWinH, hk]

theorem evalDist_bind_congr_support {α : Type} (M : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ x ∈ support M, 𝒟[f x] = 𝒟[g x]) :
    𝒟[M >>= f] = 𝒟[M >>= g] := by
  induction M using OracleComp.inductionOn with
  | pure a => simp only [pure_bind]; exact h a (by simp)
  | query_bind t k ih =>
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, bind_assoc]
    exact evalDist_bind_congr _ _ _ fun u => ih u fun x hx =>
      h x (MonadAttach.mem_support_bind.mpr ⟨u, by simp, hx⟩)

theorem closeByRefinesH_bind_of_bad_support {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (n : ℕ) {d₁ d₂ : ℝ≥0∞} (oa : ProbComp α) (bad : α → Bool)
    (hbad : 𝒟[oa] {a | bad a = true} ≤ d₁)
    {fR fS : α → ProbComp Bool} {fWin : ℕ → α → ProbComp Bool} {fEps0 fHid : α → ProbComp Bool}
    (h : ∀ a ∈ support oa, bad a = false →
      CloseByRefinesH n d₂ (fR a) (fS a) (fun k => fWin k a) (fEps0 a) (fHid a)) :
    CloseByRefinesH n (d₁ + d₂) (oa >>= fR) (oa >>= fS) (fun k => oa >>= fWin k) (oa >>= fEps0)
      (oa >>= fHid) := by
  classical
  have h1 : ∀ f : α → ProbComp Bool,
      𝒟[oa >>= f] = 𝒟[oa >>= fun a => if a ∈ support oa then f a else pure false] := fun f =>
    evalDist_bind_congr_support oa f _ fun a ha => by simp [ha]
  refine closeByRefinesH_congr_all (h1 fR) (h1 fS) (fun idx _ => h1 (fWin idx)) (h1 fEps0) (h1 fHid)
    (closeByRefinesH_bind_of_bad n oa bad hbad fun a hba => ?_)
  by_cases ha : a ∈ support oa
  · simpa only [ha, ↓reduceIte] using h a ha hba
  · simpa only [ha, ↓reduceIte] using closeByRefinesH_of_eq n rfl

/-! ## Evicted-stop predicates (`Evict3` section) -/

section Evict3

variable (P : Params PQ PQC) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)

theorem evictStopsC_none (Q : Party) (w : Bytes) (isDel : Bool) (x : JointC PQ Pt ℓ) :
    evictStopsC P encT decT none Q w isDel x = false := by
  simp [evictStopsC]

theorem evictStopsC_of_not_case (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (h : evictCaseC P encT decT Q w isDel x.1.base = false) :
    evictStopsC P encT decT k Q w isDel x = false := by
  simp [evictStopsC, h]

theorem evictStopsC_of_stopped (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (hstop : x.1.base.stopped = true) :
    evictStopsC P encT decT k Q w isDel x = false := by
  simp [evictStopsC, evictCaseC, hstop]

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
private theorem inWin_of_evictCaseC {Q : Party} {w : Bytes} {isDel : Bool} {s : SimState PQ Pt ℓ}
    (h : evictCaseC P encT decT Q w isDel s = true) :
    inReceiveOnlyEpoch s.mir Q = true := by
  unfold evictCaseC at h; dsimp only at h
  repeat' (split at h)
  all_goals simp_all

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem simRecvUsesCoin_eq_false_of_evictCaseC (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) (h : evictCaseC P encT decT Q w isDel st.1 = true) :
    simRecvUsesCoin P encT decT k Q w isDel st = false := by
  unfold evictCaseC at h; unfold simRecvUsesCoin; dsimp only at h ⊢
  repeat' (split at h)
  all_goals (try contradiction)
  obtain ⟨hev, -⟩ := (Bool.and_eq_true _ _).mp h
  simp only [*, ↓reduceIte, Bool.false_eq_true]

theorem simRecvUsesCoin_eq_false_of_evictStopsC (k : Option ℕ) (Q : Party) (w : Bytes)
    (isDel : Bool) (x : JointC PQ Pt ℓ) (h : evictStopsC P encT decT k Q w isDel x = true) :
    simRecvUsesCoin P encT decT k Q w isDel x.sim = false :=
  simRecvUsesCoin_eq_false_of_evictCaseC P encT decT k Q w isDel x.sim
    ((Bool.and_eq_true _ _).mp h).1

theorem inWin_of_evictStopsC (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (h : evictStopsC P encT decT k Q w isDel x = true) :
    inReceiveOnlyEpoch x.1.base.mir Q = true :=
  inWin_of_evictCaseC P encT decT ((Bool.and_eq_true _ _).mp h).1

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem evictCaseC_of_inWin_false (Q : Party) (w : Bytes) (isDel : Bool)
    (s : SimState PQ Pt ℓ) (h : inReceiveOnlyEpoch s.mir Q = false) :
    evictCaseC P encT decT Q w isDel s = false := by
  cases hc : evictCaseC P encT decT Q w isDel s
  · rfl
  · rw [inWin_of_evictCaseC P encT decT hc] at h; exact absurd h (by decide)

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem evictCaseC_of_honestC_next (Q : Party) (w : Bytes) (isDel : Bool)
    (s : SimState PQ Pt ℓ) (c : Fig8C Pt)
    (hhonC : (s.honest.find? fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c)
    (hep : c.1.1 = s.mir.epoch Q + 1) :
    evictCaseC P encT decT Q w isDel s = false := by
  cases hc : evictCaseC P encT decT Q w isDel s
  · rfl
  · exfalso; unfold evictCaseC at hc; dsimp only at hc
    repeat' (split at hc)
    all_goals (try contradiction)
    obtain ⟨hev, -⟩ := (Bool.and_eq_true _ _).mp hc
    rw [hhonC] at hev; simp [hep] at hev

end Evict3

/-! ## Shared probe-monad support-preservation walk (`simRecvC`) -/

section ClusterSupport

/-- Support-preservation predicate for `StateT (SimCSt …) (ProbeM …)`. -/
abbrev SimProbePres (inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop) {α : Type}
    (m : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) α) : Prop :=
  ∀ sC gh, inv sC gh → ∀ r ∈ support ((m.run sC).run gh), inv r.1.2 r.2

private theorem sp_pure {inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop} {α : Type} (a : α) :
    SimProbePres inv (pure a) := fun _ _ h _ hr => by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact h

private theorem sp_bind {inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop} {α β : Type}
    {m : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) α}
    {k : α → StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) β}
    (hm : SimProbePres inv m) (hk : ∀ a, SimProbePres inv (k a)) :
    SimProbePres inv (m >>= k) := fun sC gh h r hr => by
  simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hr
  rcases hr with ⟨r₁, hr₁, hr⟩; exact hk r₁.1.1 r₁.1.2 r₁.2 (hm sC gh h r₁ hr₁) r hr

private theorem sp_ite {inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop} {α : Type}
    {P_cond : Prop} [Decidable P_cond] {t e : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) α}
    (ht : SimProbePres inv t) (he : SimProbePres inv e) :
    SimProbePres inv (if P_cond then t else e) := by
  by_cases h : P_cond <;> simp only [h, ↓reduceIte]
  · exact ht
  · exact he

private theorem sp_get_bind {inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop} {α : Type}
    {k : SimCSt PQ Pt ℓ → StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) α}
    (hk : ∀ sC gh, inv sC gh → ∀ r ∈ support (((k sC).run sC).run gh), inv r.1.2 r.2) :
    SimProbePres inv (get >>= k) := fun sC gh h r hr => by
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at hr
  exact hk sC gh h r hr

theorem simRecvC_support_preserve {P : Params PQ PQC} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {qep qepF : ℕ} {fig : Fig8Sch Pt ℓ} {fs : FSSch Pt ℓ}
    {Q : Party} {w : Bytes} {isDel : Bool}
    (inv : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop) (PqOk : PQ → Prop)
    (hmod : ∀ (sC : SimCSt PQ Pt ℓ) (f : SimCSt PQ Pt ℓ → SimCSt PQ Pt ℓ) gh,
      (f sC).base.stopped = sC.base.stopped → (f sC).base.pq = sC.base.pq →
      inv sC gh → inv (f sC) gh)
    (hlift : ∀ {α : Type} (y : Fig8Comp Pt ℓ α) sC gh, inv sC gh →
      ∀ p ∈ support ((simulateQ (fig8ImplH1 fig qepF) y).run gh.1), inv sC (p.2, gh.2))
    (hprobe : ∀ c' sC gh, inv sC gh →
      inv sC (gh.1, gh.2 || (fig.receive (gh.1.st Q) c').isSome))
    (hrecv : ∀ sC gh msg pq' salt, inv sC gh → P.spqr.recv (sC.base.pq Q) msg = .ok (pq', salt) →
      PqOk pq')
    (honAcc : ∀ t i m ci? T pq', PqOk pq' →
      SimProbePres inv (runOnBaseState (probeHook fig qepF)
        (LibsignalSim.onAccept (qep := qep) Q w true t i m ci? T pq')))
    (honAns : ∀ ci? T pq' res', PqOk pq' →
      SimProbePres inv (runOnBaseState (probeHook fig qepF)
        (LibsignalSim.onAnswer (qep := qep) Q w isDel ci? T pq' res'))) :
    SimProbePres inv (simRecvC P encT decT qep fig fs (probeHook fig qepF) Q w isDel) := by
  have hmodP : ∀ (f : SimCSt PQ Pt ℓ → SimCSt PQ Pt ℓ),
      (∀ sC, (f sC).base.stopped = sC.base.stopped ∧ (f sC).base.pq = sC.base.pq) →
      SimProbePres inv (modify f) := fun f hf sC gh h r hr => by
    simp only [StateT.run_modify, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hmod sC f gh (hf sC).1 (hf sC).2 h
  have hliftC : ∀ {α : Type} (y : Fig8Comp Pt ℓ α),
      SimProbePres inv (LibsignalSimC.liftC (probeHook fig qepF) y) := fun y sC gh h r hr => by
    change r ∈ support ((((simulateQ (fig8ImplH1 fig qepF) y).run gh.1 >>=
      fun p => pure (p.1, (p.2, gh.2))) >>= fun p => pure ((p.1, sC), p.2))) at hr
    simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨p, hp, rfl⟩; exact hlift y sC gh h p hp
  have hpr : ∀ c', SimProbePres inv
      (StateT.lift ((probeHook fig qepF).probe Q c') :
        StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) Unit) := fun c' sC gh h r hr => by
    change r ∈ support (pure (((), sC), (gh.1, gh.2 || (fig.receive (gh.1.st Q) c').isSome))) at hr
    simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hprobe c' sC gh h
  have hfwdZ : ∀ c', SimProbePres inv
      (runOnBaseState (probeHook fig qepF) (LibsignalSim.fwd Q c')) := fun c' sC gh h r hr => by
    rw [zoomB_probe_run] at hr
    simp only [LibsignalSim.fwd, LibsignalSim.liftQ, StateT.run_bind, StateT.run_get,
      pure_bind] at hr
    split at hr <;>
    · simp only [StateT.run_lift, map_eq_bind_pure_comp, simulateQ_bind, Function.comp_apply,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨p, hp, rfl⟩; exact hlift _ sC gh h p hp
  have hfwdAns : ∀ ci? T pq' c', PqOk pq' →
      SimProbePres inv (fwdAnswerC qep fig fs (probeHook fig qepF) Q w isDel ci? T pq' c') :=
    fun ci? T pq' c' hpq' => by
      unfold fwdAnswerC
      refine sp_bind (hfwdZ c') fun res => ?_
      cases res with
      | none => exact honAns ci? T pq' none hpq'
      | some rr =>
        cases rr with
        | accepted _ _ _ =>
          exact sp_bind (hmodP _ fun _ => ⟨rfl, rfl⟩) fun _ => honAns ci? T pq' _ hpq'
        | rejected => exact honAns ci? T pq' _ hpq'
  have hfwd : ∀ ci? T pq' honestC c', PqOk pq' →
      SimProbePres inv (fwdC P qep fig fs (probeHook fig qepF) Q w isDel ci? T pq' honestC c') :=
    fun ci? T pq' honestC c' hpq' => by
      unfold fwdC
      refine sp_get_bind fun sC gh h r hr => ?_
      cases honestC with
      | none => exact hfwdAns ci? T pq' c' hpq' sC gh h r hr
      | some c =>
        refine sp_ite ?_ (hfwdAns ci? T pq' c' hpq') sC gh h r hr
        cases predictReceiveWithSnapshots fig fs P sC Q w c c' with
        | none => exact sp_bind (hpr c') fun _ => sp_pure _
        | some rr =>
          unfold resyncC
          cases rr with
          | none => exact sp_pure _
          | some p =>
            rcases p with ⟨t, i, pm⟩
            refine sp_bind (hliftC _) fun res => ?_
            cases res with
            | none => exact sp_pure _
            | some r' =>
              cases r' with
              | accepted _ _ _ =>
                exact sp_bind (hmodP _ fun _ => ⟨rfl, rfl⟩) fun _ =>
                  honAcc t i pm.2 ci? T pq' hpq'
              | _ => exact sp_pure _
  unfold simRecvC
  generalize (2 ^ 32 : ℕ) = maxI; generalize (25000 : ℕ) = maxSkip
  refine sp_get_bind fun sC gh h r hr => ?_
  refine (?_ : SimProbePres inv _) sC gh h r hr
  refine sp_ite (sp_pure _) (sp_ite (sp_pure _) (sp_ite (sp_pure _) (sp_ite (sp_pure _) ?_)))
  dsimp only
  cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
  | none => exact sp_pure _
  | some hb =>
    rcases hb with ⟨hd, _⟩; dsimp only
    refine sp_ite (sp_pure _) (sp_ite (sp_pure _) ?_)
    cases hspqr : P.spqr.recv (sC.base.pq Q) hd.pqRatchet with
    | error _ => exact sp_pure _
    | ok ps =>
      rcases ps with ⟨pq', salt⟩
      have hpq' : PqOk pq' := hrecv sC gh hd.pqRatchet pq' salt h hspqr
      dsimp only
      cases List.findIdx? (fun g => g.key == some hd.senderRatchetKey) (sC.base.chains Q) with
      | some ci =>
        dsimp only
        exact sp_ite (sp_pure _) (hfwd (some ci) hd.senderRatchetKey pq' _ _ hpq')
      | none =>
        dsimp only
        refine sp_ite (sp_pure _) (sp_ite (sp_pure _) ?_)
        refine sp_ite (sp_bind (hmodP _ fun _ => ⟨rfl, rfl⟩) fun _ => ?_) ?_ <;>
        · refine sp_ite (sp_pure _) ?_
          cases decT hd.senderRatchetKey with
          | none => exact sp_pure _
          | some T =>
            refine sp_ite ?_ (hfwd none hd.senderRatchetKey pq' _ _ hpq')
            unfold fwdEvictC
            exact sp_get_bind fun sC1 gh1 h1 r1 hr1 =>
              sp_ite (sp_bind (hpr _) fun _ => sp_pure _)
                (hfwdAns none hd.senderRatchetKey pq' _ hpq') sC1 gh1 h1 r1 hr1

end ClusterSupport

/-! ## Structural lemmas for the eager C run (`Sim9` section) -/

section Sim9

variable (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
  (lam : Pt) (qep : ℕ)

theorem runSimCEager_pure {α : Type} (k : Option ℕ) (a : α) (x : JointC PQ Pt ℓ)
    (ec : Party → BV256) :
    (p9 runSimCEager) k (pure a) x ec = pure (a, (x, ec)) := by
  simp [runSimCEager]

theorem runSimCEager_inl_bind {α : Type} (k : Option ℕ) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) (ec : Party → BV256) :
    (p9 runSimCEager) k
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inl u)) >>= cont) x ec =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        (p9 runSimCEager) k (cont y) x ec := by
  simp only [runSimCEager, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]
  change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
    pure (y, (x, ec))) >>= _ = _
  simp only [bind_assoc, pure_bind]

theorem runSimCEager_inr_bind {α : Type} (k : Option ℕ) (q : (SMSpec PQ ℓ PQC).Domain)
    (cont : (SMSpec PQ ℓ PQC).Range q → SMAdv PQ ℓ PQC α)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) :
    (p9 runSimCEager) k
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q)) >>= cont) x ec =
      (p9 stepSimCEager) k q x ec >>= fun r => (p9 runSimCEager) k (cont r.1) r.2.1 r.2.2 := by
  simp only [runSimCEager, simEagerImplC, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]
  rfl

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem simRecvStepCGen_of_evictCaseC (c3a : Bool) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (h : evictCaseC P encT decT Q w isDel x.1.base = true) :
    (p9 simRecvStepCGen) c3a Q w isDel x =
      (some .rejected, ({ x.1 with base := { x.1.base with amb := x.1.base.amb + 1 } }, x.2)) := by
  unfold evictCaseC at h; unfold simRecvStepCGen; dsimp only at h ⊢
  repeat' (split at h)
  all_goals (try contradiction)
  obtain ⟨hev, hinw⟩ := (Bool.and_eq_true _ _).mp h
  simp only [hev, Bool.true_and] at *
  simp only [*, ↓reduceIte, Bool.false_eq_true, Bool.true_or]

theorem evictStopsC_of_res_amb (c3a : Bool) (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (x : JointC PQ Pt ℓ) (res : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ)
    (hres : (p9 simRecvStepCGen) c3a Q w isDel x = res) (hamb : res.2.1.base.amb = x.1.base.amb) :
    evictStopsC P encT decT k Q w isDel x = false := by
  apply evictStopsC_of_not_case
  cases h : evictCaseC P encT decT Q w isDel x.1.base
  · rfl
  · rw [simRecvStepCGen_of_evictCaseC P ℓ Dh encPt encT decT idOf lam qep c3a Q w isDel x h] at hres
    subst hres; simp at hamb

omit [SampleableType Pt] [Inhabited PQ] [SampleableType PQC] in
theorem simRecvStep_of_evictCaseC (k : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (c_cka : BV256) (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ)
    (h : evictCaseC P encT decT Q w isDel st.1 = true) :
    (p9 simRecvStep) k Q w isDel c_cka st = (some .rejected, st) := by
  unfold evictCaseC at h; unfold simRecvStep; dsimp only at h ⊢
  repeat' (split at h)
  all_goals (try contradiction)
  obtain ⟨hev, hinw⟩ := (Bool.and_eq_true _ _).mp h
  simp only [*, ↓reduceIte, Bool.false_eq_true]

theorem evictStopsC_of_simRecvStep_stopped (k k' : Option ℕ) (Q : Party) (w : Bytes) (isDel : Bool)
    (c_cka : BV256) (x : JointC PQ Pt ℓ)
    (h : ((p9 simRecvStep) k Q w isDel c_cka x.sim).2.1.stopped = true) :
    evictStopsC P encT decT k' Q w isDel x = false := by
  apply evictStopsC_of_not_case
  cases hc : evictCaseC P encT decT Q w isDel x.1.base
  · rfl
  · rw [simRecvStep_of_evictCaseC P ℓ Dh encPt encT decT idOf lam qep k Q w isDel c_cka x.sim hc]
      at h
    simp [evictCaseC, JointC.sim] at h hc; rw [hc.1] at h; cases h

/-- Discharges `evictStopsC … = false` obligations from context or structural `evictCaseC` facts. -/
macro "evict_stops_tac" : tactic => `(tactic| first
  | exact evictStopsC_none _ _ _ _ _ _ _
  | assumption
  | exact evictStopsC_of_not_case _ _ _ _ _ _ _ _ (by assumption)
  | exact evictStopsC_of_res_amb (k := _) (hres := by assumption) (hamb := by rfl)
  | exact evictStopsC_of_not_case _ _ _ _ _ _ _ _
      (evictCaseC_of_honestC_next _ _ _ _ _ _ _ _ (by assumption) (by assumption))
  | exact evictStopsC_of_not_case _ _ _ _ _ _ _ _
      (evictCaseC_of_findIdx_some _ _ _ _ _ _ _ _ _ _ (by assumption) (by assumption))
  | exact evictStopsC_of_not_case _ _ _ _ _ _ _ _
      (evictCaseC_of_inWin_false _ _ _ _ _ _ _ (by assumption)))

theorem stepSimCEager_some_eq_none_of_not_div (idx : ℕ) (q : (SMSpec PQ ℓ PQC).Domain)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (hidx : idx ≠ x.1.base.amb) :
    (p9 stepSimCEager) (some idx) q x ec = (p9 stepSimCEager) none q x ec := by
  have hC : (p9 stepSimC) (some idx) q x = (p9 stepSimC) none q x := by
    rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;> try rfl
    all_goals
      simp only [stepSimC, simRecvStops,
        simRecvStep_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx Q w _ 0 x.sim hidx,
        stepSim_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx _ x.sim hidx]; rfl
  have hE := fun q' => stepSimEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx
    q' x.sim ec hidx
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact congrArg (· >>= _) (hE (.inl (.inl (.inl (.inl (Q, m₀, r))))))
  · exact congrArg (· >>= _) (hE (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))))
  · dsimp only [stepSimCEager]; unfold stepSimCEagerDeliver
    rw [simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w true x.sim hidx,
      simRecvStep_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx Q w true (ec Q)
        x.sim hidx, hC]; simp [evictStopsC, hidx]
  · dsimp only [stepSimCEager]; unfold stepSimCEagerInject
    rw [simRecvUsesCoin_some_eq_none_of_not_div P encT decT idx Q w false x.sim hidx,
      simRecvStep_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep idx Q w false (ec Q)
        x.sim hidx, hC]; simp [evictStopsC, hidx]
  · exact congrArg (· >>= _) hC

/-! ## Stopped-step lemmas -/

theorem stepSimC_of_stopped (k : Option ℕ) (q : (SMSpec PQ ℓ PQC).Domain)
    (x : JointC PQ Pt ℓ) (hstop : x.1.base.stopped = true) :
    (p9 stepSimC) k q x = pure (smRangeNone q, x) := by
  have hnone : ∀ q', (p9 stepSimCNone) q' x = pure (smRangeNone q', x) := fun q' => by
    unfold stepSimCNone
    rcases q' with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
      (dsimp only [simImplC, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim]
       change ((((get : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) _) >>= fun s =>
         if s.base.stopped = true then pure none else _).run x.1).run x.2) >>= _ = _
       rw [StateT.run_bind]; simp [hstop, StateT.run_get, StateT.run_pure]
       rcases x with ⟨sC, s_fig8, fl⟩; rfl)
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
    try exact hnone _
  all_goals
    simp only [stepSimC, simRecvStops, JointC.sim, hstop, ↓reduceIte, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true]
    exact hnone _

/-- Once `x.1.base.stopped = true` under `ValidEagerCoins`, running any continuation under
`runSimCEager` preserves `stopped = true` and `s_fig8.win`. -/
theorem evalDist_runSimCEager_stopped_and_win {α : Type} (k : Option ℕ)
    (oa : SMAdv PQ ℓ PQC α) (x : JointC PQ Pt ℓ) (ec : Party → BV256)
    (hstop : x.1.base.stopped = true) (hec : ValidEagerCoins x.1.base.mir ec) :
    𝒟[(p9 runSimCEager) k oa x ec >>= fun r => pure (r.2.1.1.base.stopped && r.2.1.2.1.win)] =
      𝒟[(pure x.2.1.win : ProbComp Bool)] := by
  have hstep : ∀ q, (p9 stepSimCEager) k q x ec = pure (smRangeNone q, (x, ec)) := fun q => by
    have hE := fun q' => stepSimEager_of_stopped P ℓ Dh encPt encT decT idOf lam qep k q' x.sim ec
      hstop hec
    have hC := stepSimC_of_stopped P ℓ Dh encPt encT decT idOf lam qep k q x hstop
    rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · have hsim : (p9 stepSimEagerTransmit) k Q m₀ r x.sim ec = pure (none, (x.sim, ec)) :=
        hE (.inl (.inl (.inl (.inl (Q, m₀, r)))))
      dsimp only [stepSimCEager]; unfold stepSimCEagerTransmit
      rw [hsim]; rcases x with ⟨_, _, _⟩; rfl
    · have hsim : (p9 stepSimEagerChall) k Q m₀ m₁ r x.sim ec = pure (none, (x.sim, ec)) :=
        hE (.inl (.inl (.inl (.inr (Q, m₀, m₁, r)))))
      dsimp only [stepSimCEager]; unfold stepSimCEagerChall
      rw [hsim]; rcases x with ⟨_, _, _⟩; rfl
    · simp only [stepSimCEager, stepSimCEagerDeliver, simRecvUsesCoin, JointC.sim, hstop,
        ↓reduceIte, Bool.false_and, evictStopsC_of_stopped P encT decT k Q w true x hstop,
        Bool.false_eq_true]
      rw [hC, pure_bind, updateAllEagerCoins_self_unused x.1.base.mir ec hec, pure_bind]
    · simp only [stepSimCEager, stepSimCEagerInject, simRecvUsesCoin, JointC.sim, hstop,
        ↓reduceIte, Bool.false_and, evictStopsC_of_stopped P encT decT k Q w false x hstop,
        Bool.false_eq_true]
      rw [hC, pure_bind, updateAllEagerCoins_self_unused x.1.base.mir ec hec, pure_bind]
    · dsimp only [stepSimCEager]; unfold stepSimCEagerCorr
      rw [hC, pure_bind, updateAllEagerCoins_self_unused x.1.base.mir ec hec, pure_bind]
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runSimCEager_pure, hstop]
  | query_bind q' cont ih =>
    rcases q' with u | q
    · simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
        fun y => ih y).trans (OracleComp.evalDist_bind_const _ _)
    · simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
        runSimCEager_inr_bind, hstep q, pure_bind]
      exact ih (smRangeNone q)

/-! ## Probe flag & absorbing Fig. 8 win preservation -/

private theorem stepSimCNone_preserve_gh (inv : Fig8GS Pt ℓ × Bool → Prop)
    (hlift : ∀ {α : Type} (y : Fig8Comp Pt ℓ α) gh, inv gh →
      ∀ p ∈ support ((simulateQ (fig8ImplH1 (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (qep + 1)) y).run gh.1), inv (p.2, gh.2))
    (hprobe : ∀ Q c' gh, inv gh →
      inv (gh.1, gh.2 || ((lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive
        (gh.1.st Q) c').isSome))
    (q : (SMSpec PQ ℓ PQC).Domain) (x : JointC PQ Pt ℓ) (hinv : inv x.2) :
    ∀ z ∈ support ((p9 stepSimCNone) q x), inv z.2.2 := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  let inv' : SimCSt PQ Pt ℓ → Fig8GS Pt ℓ × Bool → Prop := fun _ gh => inv gh
  have hzoomB : ∀ {α : Type} (y : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α),
      SimProbePres inv' (runOnBaseState (probeHook fig (qep + 1)) y) := fun y sC gh h r hr => by
    rw [zoomB_probe_run] at hr
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨p, hp, rfl⟩; exact hlift (y.run sC.base) gh h p hp
  have hguard : ∀ {α : Type} {m : StateT (SimCSt PQ Pt ℓ) (ProbeM Pt ℓ) (Option α)},
      SimProbePres inv' m → SimProbePres inv' (guardC m) := fun hm =>
    sp_get_bind fun sC gh h r hr => sp_ite (sp_pure none) hm sC gh h r hr
  have hsend : ∀ Q m₀ chal r,
      SimProbePres inv' (simSendC P qep fig (probeHook fig (qep + 1)) Q m₀ chal r) := by
    intro Q m₀ chal r; unfold simSendC
    refine sp_bind (hzoomB _) fun res => ?_
    cases res with
    | none => exact sp_pure none
    | some w =>
      exact sp_get_bind fun sC gh h r0 hr0 => by
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hr0; subst hr0; exact h
  have hrecv : ∀ Q w isDel,
      SimProbePres inv' (simRecvC P encT decT qep fig fs (probeHook fig (qep + 1)) Q w isDel) :=
    fun Q w isDel => simRecvC_support_preserve inv' (fun _ => True)
      (fun _ _ _ _ _ h => h) (fun y _ gh h p hp => hlift y gh h p hp)
      (fun c' _ gh h => hprobe Q c' gh h) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => hzoomB _) (fun _ _ _ _ _ => hzoomB _)
  have himpl : SimProbePres inv'
      (simImplC P encT decT qep fig fs (probeHook fig (qep + 1)) Dh (.inr q)) := by
    rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact hguard (hsend Q m₀ none r')
    · exact hguard (hsend Q m₀ (some m₁) r')
    · exact hguard (hrecv Q w true)
    · exact hguard (hrecv Q w false)
    · refine hguard ?_; unfold simCorrC
      refine sp_get_bind fun sC gh h r0 hr0 => sp_ite (sp_pure _) (sp_bind ?_ fun res => ?_)
        sC gh h r0 hr0
      · intro sC1 gh1 h1 r1 hr1
        change r1 ∈ support ((((simulateQ (fig8ImplH1 fig (qep + 1)) _).run gh1.1 >>=
          fun p => pure (p.1, (p.2, gh1.2))) >>= fun p => pure ((p.1, sC1), p.2))) at hr1
        simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff] at hr1
        rcases hr1 with ⟨p, hp, rfl⟩; exact hlift _ gh1 h1 p hp
      · cases res with
        | none => exact sp_pure _
        | some _ =>
          intro _ _ h1 _ hr1
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hr1; subst hr1; exact h1
  intro z hz; unfold stepSimCNone at hz
  rw [MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨r, hr, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
  exact himpl x.1 x.2 hinv r hr

/-- Once set, the probe flag remains `true` across `stepSimCEager`. -/
theorem stepSimCEager_preserve_fl (k : Option ℕ) (q : (SMSpec PQ ℓ PQC).Domain)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (hfl : x.2.2 = true) :
    ∀ z ∈ support ((p9 stepSimCEager) k q x ec), z.2.1.2.2 = true := by
  have hC : ∀ q' z, z ∈ support ((p9 stepSimC) k q' x) → z.2.2.2 = true := fun q' z hz => by
    have hnone := stepSimCNone_preserve_gh P ℓ Dh encPt encT decT idOf lam qep (·.2 = true)
      (fun _ _ h _ _ => h) (fun _ _ _ h => by simp [h]) q' x hfl
    rcases q' with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
      try exact hnone z hz
    all_goals
      simp only [stepSimC] at hz; split at hz
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hfl
      · exact hnone z hz
  intro z hz
  rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
    simp only [stepSimCEager, stepSimCEagerTransmit, stepSimCEagerChall, stepSimCEagerDeliver,
      stepSimCEagerInject, stepSimCEagerCorr] at hz
  case inl.inl.inl.inl | inl.inl.inl.inr =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact hfl
  case inl.inl.inr | inl.inr =>
    split at hz
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hfl
    · split at hz
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; simpa [evictStopStepC] using hfl
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨res, hres, _, _, rfl⟩; exact hC _ res hres
  case inr =>
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, _, _, rfl⟩; exact hC _ res hres

theorem evalDist_runHidC_of_fl_true {α : Type} (oa : SMAdv PQ ℓ PQC α)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (hfl : x.2.2 = true) :
    𝒟[(p9 runHidC) oa x ec] {true} = 1 := by
  unfold runHidC runSimCEager
  refine Construction.AuthL11.evalDist_bind_eq_one _ _ fun z hz => ?_
  have h := simulateQ_run_preserve ((p9 simEagerImplC) none) (fun s => s.1.2.2 = true)
    (fun q s hs z hz => stepSimCEager_preserve_fl P ℓ Dh encPt encT decT idOf lam qep none q s.1
      s.2 hs z hz) oa (x, ec) hfl z hz
  simp [h]

theorem stepSimCEager_preserve_win_true (q : (SMSpec PQ ℓ PQC).Domain)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (hwin : x.2.1.win = true) :
    ∀ z ∈ support ((p9 stepSimCEager) none q x ec), z.2.1.2.1.win = true := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  have hC : ∀ q' z, z ∈ support ((p9 stepSimC) none q' x) → z.2.2.1.win = true := fun q' z hz => by
    have hnone := stepSimCNone_preserve_gh P ℓ Dh encPt encT decT idOf lam qep (·.1.win = true)
      (fun y gh hgh p hp => simulateQ_run_preserve (SM.oracleImpl fig (2 + 1) (qep + 1) SM.Config.h1)
        (fun s => s.win = true)
        (fun q'' s hs => oracleImpl_run_of_win_true fig (2 + 1) (qep + 1) SM.Config.h1 q'' s hs)
        y gh.1 hgh p hp)
      (fun _ _ _ hgh => hgh) q' x hwin
    rcases q' with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q) <;>
      try exact hnone z hz
    all_goals
      simp only [stepSimC] at hz; split at hz
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨r, hr, rfl⟩
        exact stepSim_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep none _ x.sim hwin rfl r hr
      · exact hnone z hz
  intro z hz
  rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · simp only [stepSimCEager, stepSimCEagerTransmit, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨res, hres, rfl⟩
    exact stepSimEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep none
      (.inl (.inl (.inl (.inl (Q, m₀, r'))))) x.sim ec hwin rfl res hres
  · simp only [stepSimCEager, stepSimCEagerChall, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz; rcases hz with ⟨res, hres, rfl⟩
    exact stepSimEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep none
      (.inl (.inl (.inl (.inr (Q, m₀, m₁, r'))))) x.sim ec hwin rfl res hres
  all_goals
    simp only [stepSimCEager, stepSimCEagerDeliver, stepSimCEagerInject, stepSimCEagerCorr,
      simRecvUsesCoin_of_win_true P encT decT none _ _ _ x.sim hwin, evictStopsC_none,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, _, _, rfl⟩; exact hC _ res hres

/-- Fig. 8 `win = true` is preserved across any `runSimCEager` execution at `k = none`. -/
theorem evalDist_runSimCEager_win_true {α : Type} (oa : SMAdv PQ ℓ PQC α)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (hwin : x.2.1.win = true)
    (F : α × (JointC PQ Pt ℓ × (Party → BV256)) → ProbComp Bool)
    (hF : ∀ z, z.2.1.2.1.win = true → 𝒟[F z] {true} = 1) :
    𝒟[(p9 runSimCEager) none oa x ec >>= F] {true} = 1 := by
  unfold runSimCEager
  refine Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz =>
    hF z (simulateQ_run_preserve ((p9 simEagerImplC) none) (fun s => s.1.2.1.win = true)
      (fun q s hs => stepSimCEager_preserve_win_true P ℓ Dh encPt encT decT idOf lam qep q s.1 s.2 hs)
      oa (x, ec) hwin z hz)

/-! ## `CloseByStateCK` combinators (parameterized by `StepEnvC`) -/

private theorem evalDist_contWin_inr_same_amb_bind {γ : Type}
    {q_sm : (SMSpec PQ ℓ PQC).Domain} (E : StepEnvC PQ Pt ℓ ((SMSpec PQ ℓ PQC).Range q_sm))
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (N : ProbComp γ)
    (f : γ → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256)))
    (hamb : ∀ y, (f y).2.1.1.base.amb = x.1.base.amb)
    (hstep : ∀ idx, ¬ idx < x.1.base.amb →
      (p9 stepSimCEager) (some idx) q_sm x ec = N >>= fun y => pure (f y))
    (winBefore : ℕ → Bool) (idx : ℕ) :
    𝒟[(match idx with
        | 0 => (p9 stepSimCEager) none q_sm x ec >>= fun r => E.contWin0 r.1 r.2.1 r.2.2
        | j + 1 => if j < x.1.base.amb then pure (winBefore j)
            else (p9 stepSimCEager) (some j) q_sm x ec >>= fun r => E.contWinS j r.1 r.2.1 r.2.2)] =
      𝒟[N >>= fun y => E.contWin (f y).1 (f y).2.1 (f y).2.2 winBefore idx] := by
  cases idx with
  | zero =>
    have hstep_none : (p9 stepSimCEager) none q_sm x ec = N >>= fun y => pure (f y) := by
      rw [← stepSimCEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep
            (x.1.base.amb + 1) q_sm x ec (by omega)]
      exact hstep (x.1.base.amb + 1) (by omega)
    rw [hstep_none]; simp only [StepEnvC.contWin, bind_assoc, pure_bind]
  | succ j =>
    dsimp only [StepEnvC.contWin]; simp only [hamb]
    split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · rename_i hnot; rw [hstep j hnot]; simp only [bind_assoc, pure_bind]

theorem evalDist_contWin_inr_amb_stopEq_bind {γ : Type} (q_sm : (SMSpec PQ ℓ PQC).Domain)
    (E : StepEnvC PQ Pt ℓ ((SMSpec PQ ℓ PQC).Range q_sm))
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (N : ProbComp γ)
    (f : γ → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256)))
    (hamb : ∀ y, (f y).2.1.1.base.amb = x.1.base.amb + 1)
    (hnone : (p9 stepSimCEager) none q_sm x ec = N >>= fun y => pure (f y))
    (w0 : Bool)
    (hw0 : 𝒟[(p9 stepSimCEager) (some x.1.base.amb) q_sm x ec >>=
        fun r => E.contWinS x.1.base.amb r.1 r.2.1 r.2.2] = 𝒟[(pure w0 : ProbComp Bool)])
    (winBefore : ℕ → Bool) (idx : ℕ) :
    𝒟[(match idx with
        | 0 => (p9 stepSimCEager) none q_sm x ec >>= fun r => E.contWin0 r.1 r.2.1 r.2.2
        | j + 1 => if j < x.1.base.amb then pure (winBefore j)
            else (p9 stepSimCEager) (some j) q_sm x ec >>= fun r => E.contWinS j r.1 r.2.1 r.2.2)] =
      𝒟[N >>= fun y => E.contWin (f y).1 (f y).2.1 (f y).2.2
        (fun j => if j = x.1.base.amb then w0 else winBefore j) idx] := by
  cases idx with
  | zero => rw [hnone]; simp only [StepEnvC.contWin, bind_assoc, pure_bind]
  | succ j =>
    dsimp only [StepEnvC.contWin]; simp only [hamb]
    by_cases hlt : j < x.1.base.amb
    · have hlt' : j < x.1.base.amb + 1 := by omega
      have hne0 : j ≠ x.1.base.amb := by omega
      simp only [hlt, hlt', ↓reduceIte, hne0]
      exact (OracleComp.evalDist_bind_const _ _).symm
    · by_cases heq0 : j = x.1.base.amb
      · subst heq0
        have hlt' : x.1.base.amb < x.1.base.amb + 1 := by omega
        simp only [hlt, Bool.false_eq_true, ↓reduceIte, hlt']
        exact hw0.trans (OracleComp.evalDist_bind_const N (pure w0)).symm
      · have hnot' : ¬ j < x.1.base.amb + 1 := by omega
        simp only [hlt, hnot', Bool.false_eq_true, ↓reduceIte]
        rw [stepSimCEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep j
              q_sm x ec heq0, hnone]
        simp only [bind_assoc, pure_bind]

section CK

variable (q : ℕ) (δ : ℝ≥0∞)

theorem closeByStateCK_inr_same_amb_badCoin (d₁ : ℝ≥0∞) (r_win' : ℕ)
    (q_sm : (SMSpec PQ ℓ PQC).Domain)
    (E : StepEnvC PQ Pt ℓ ((SMSpec PQ ℓ PQC).Range q_sm))
    (s_R : GhostGS PQ ℓ) (sC : SimCSt PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ) (fl : Bool)
    (ec : Party → BV256) (winBefore : ℕ → Bool) (bad : BV256 → Bool)
    (hbad : 𝒟[($ᵗ BV256 : ProbComp BV256)] {x | bad x = true} ≤ d₁)
    (hslack : d₁ + stepSlack P encPt Dh q qep δ r_win' ≤
      stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir))
    (fR : BV256 → (SMSpec PQ ℓ PQC).Range q_sm × GhostGS PQ ℓ)
    (fS : BV256 → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256)))
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      ($ᵗ BV256 : ProbComp BV256) >>= fun x => pure (fR x))
    (hstepSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      ($ᵗ BV256 : ProbComp BV256) >>= fun x => pure (fS x))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        ($ᵗ BV256 : ProbComp BV256) >>= fun x => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.base.amb = sC.base.amb)
    (hrem : ∀ x, bad x = false → remWin qep (fS x).2.1.1.base.mir ≤ r_win')
    (hcont : ∀ x, bad x = false → CloseByPostK P ℓ Dh encPt qep q δ E (fS x).1 (fR x).2
      (fS x).2.1.1 (fS x).2.1.2.1 (fS x).2.1.2.2 (fS x).2.2 winBefore) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro hpost
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_mono_d hslack
      (closeByRefinesH_bind_of_bad_support (q + 1) ($ᵗ BV256) bad hbad fun x hx hbx =>
        closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem x hbx))
          (hcont x hbx (hpost (fS x) (by
            rw [hstepSim, MonadAttach.mem_support_bind]; exact ⟨x, hx, by simp⟩)))))
  · simp only [hstepR, bind_assoc, pure_bind, hans]
  · simp only [hstepSim, bind_assoc, pure_bind]
  · intro idx _
    exact evalDist_contWin_inr_same_amb_bind P ℓ Dh encPt encT decT idOf lam qep E
      (sC, s_fig8, fl) ec ($ᵗ BV256) fS hamb hstepWin winBefore idx
  · simp only [hD0, hstepR, bind_assoc, pure_bind, hans]
  · simp only [hstepSim, bind_assoc, pure_bind]

section CKqE

variable (q_sm : (SMSpec PQ ℓ PQC).Domain)
  (E : StepEnvC PQ Pt ℓ ((SMSpec PQ ℓ PQC).Range q_sm))

private theorem closeByStateCK_inr_same_amb_constR {γ : Type}
    {s_R s_R' : GhostGS PQ ℓ} {sC sC' : SimCSt PQ Pt ℓ} {s_fig8 s_fig8' : Fig8GS Pt ℓ}
    {fl fl' : Bool} {ec ec' : Party → BV256} {winBefore : ℕ → Bool}
    {ans : (SMSpec PQ ℓ PQC).Range q_sm} (M : ProbComp γ)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      M >>= fun _ => pure (ans, s_R'))
    (hSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hSimK : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        pure (ans, ((sC', s_fig8', fl'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro hpost
  have hok : E.postOk sC' := hpost (ans, ((sC', s_fig8', fl'), ec')) (by rw [hSim]; simp)
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ hrem) (hcont hok))
  · rw [hR]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [hSim, pure_bind]
  · intro idx _
    exact (evalDist_contWin_inr_same_amb_bind P ℓ Dh encPt encT decT idOf lam qep E
      (sC, s_fig8, fl) ec (pure ()) (fun _ => (ans, ((sC', s_fig8', fl'), ec'))) (fun _ => hamb)
      (fun idx h => by rw [hSimK idx h]; simp) winBefore idx).trans (by simp)
  · rw [hD0, hR]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [hSim, pure_bind]

theorem closeByStateCK_inr_same_amb_pure (s_R s_R' : GhostGS PQ ℓ) (sC sC' : SimCSt PQ Pt ℓ)
    (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool) (ec ec' : Party → BV256)
    (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R = pure (ans, s_R'))
    (hstepSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        pure (ans, ((sC', s_fig8', fl'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore :=
  closeByStateCK_inr_same_amb_constR P ℓ Dh encPt encT decT idOf lam qep q δ q_sm E (pure ())
    hD0 (by rw [hstepR]; simp) hstepSim hstepWin hamb hrem hcont

theorem closeByStateCK_inr_of_fl_step (s_R : GhostGS PQ ℓ) (sC : SimCSt PQ Pt ℓ)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BV256) (winBefore : ℕ → Bool)
    (hset : ∀ z ∈ support ((p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec), z.2.1.2.2 = true) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := fun _ =>
  closeByRefinesH_of_hid_eq_one <|
    Construction.AuthL11.evalDist_bind_eq_one _ _ fun z hz => E.h_fl z.1 z.2.1 z.2.2 (hset z hz)

theorem closeByStateCK_inr_fig8_win (s_R : GhostGS PQ ℓ) (sC sC' : SimCSt PQ Pt ℓ)
    (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool) (ec ec' : Party → BV256)
    (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (hSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hwin_fig8 : s_fig8'.win = true) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro _
  refine closeByRefinesH_of_win_eq_one (k₀ := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ q)) ?_
  simp only [hSim, pure_bind]; exact E.h_win_win0 ans (sC', s_fig8', fl') ec' hwin_fig8

theorem closeByStateCK_inr_const_rc_same_amb (s_R s_R' : GhostGS PQ ℓ) (sC sC' : SimCSt PQ Pt ℓ)
    (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool) (ec ec' : Party → BV256)
    (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (ans, s_R')))
    (hSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hSimK : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        pure (ans, ((sC', s_fig8', fl'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore :=
  closeByStateCK_inr_same_amb_constR P ℓ Dh encPt encT decT idOf lam qep q δ q_sm E ($ᵗ BV256)
    hD0 hR hSim hSimK hamb hrem hcont

theorem closeByStateCK_inr_both_win_const_rc (s_R s_R' : GhostGS PQ ℓ) (sC sC' : SimCSt PQ Pt ℓ)
    (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool) (ec ec' : Party → BV256)
    (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (hR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (ans, s_R')))
    (hSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hwin_R : s_R'.win = true) (hwin_fig8 : s_fig8'.win = true) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro _
  refine closeByRefinesH_iff.mpr (closeByRefines_of_both_win_eq_one _ _ _ _ _ _ ?_ ?_)
  · rw [hR]; simp only [bind_assoc, pure_bind]
    rw [congrFun (congrArg DFunLike.coe (OracleComp.evalDist_bind_const ($ᵗ BV256) _)) {true}]
    exact E.h_win_R ans s_R' hwin_R
  · simp only [hSim, pure_bind]; exact E.h_win_sim ans (sC', s_fig8', fl') ec' hwin_fig8

theorem closeByStateCK_inr_eps0_const_rc (s_R s_R' : GhostGS PQ ℓ) (sC : SimCSt PQ Pt ℓ)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BV256) (winBefore : ℕ → Bool)
    (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (ans, s_R')))
    (heps0 : eps0Cond s_R') :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro _
  refine closeByRefinesH_of_eps0_eq_one ?_
  rw [hD0]; simp only [bind_assoc, pure_bind]
  rw [congrFun (congrArg DFunLike.coe (OracleComp.evalDist_bind_const ($ᵗ BV256) _)) {true}]
  exact E.h_eps0 ans s_R' heps0

theorem closeByStateCK_inr_amb_stopEq_win (s_R : GhostGS PQ ℓ) (sC : SimCSt PQ Pt ℓ)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BV256) (winBefore : ℕ → Bool)
    (hamb_lt : sC.base.amb < q)
    (hw0 : 𝒟[(p9 stepSimCEager) (some sC.base.amb) q_sm (sC, s_fig8, fl) ec >>=
        fun r => E.contWinS sC.base.amb r.1 r.2.1 r.2.2] = 𝒟[(pure true : ProbComp Bool)]) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro _
  refine closeByRefinesH_of_win_eq_one (k₀ := sC.base.amb + 1)
    (Finset.mem_range.mpr (by omega)) ?_
  have hnlt : ¬ sC.base.amb < sC.base.amb := Nat.lt_irrefl _
  simp only [hnlt, ↓reduceIte]; rw [hw0]; simp

theorem closeByStateCK_inr_amb_stopEq_false {γ : Type} (s_R : GhostGS PQ ℓ)
    (sC sC' : SimCSt PQ Pt ℓ) (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool)
    (ec ec' : Party → BV256) (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (N : ProbComp γ) (fR : γ → GhostGS PQ ℓ)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      N >>= fun y => pure (ans, fR y))
    (hnone : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hw0 : 𝒟[(p9 stepSimCEager) (some sC.base.amb) q_sm (sC, s_fig8, fl) ec >>=
        fun r => E.contWinS sC.base.amb r.1 r.2.1 r.2.2] = 𝒟[(pure false : ProbComp Bool)])
    (hamb : sC'.base.amb = sC.base.amb + 1)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : ∀ y, CloseByPostK P ℓ Dh encPt qep q δ E ans (fR y) sC' s_fig8' fl' ec'
      (fun j => if j = sC.base.amb then false else winBefore j)) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore := by
  intro hpost
  have hok : E.postOk sC' := hpost (ans, ((sC', s_fig8', fl'), ec')) (by rw [hnone]; simp)
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir)) N
      fun y => closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ hrem) (hcont y hok))
  · simp only [hstepR, bind_assoc, pure_bind]
  · rw [hnone, pure_bind]; exact (OracleComp.evalDist_bind_const _ _).symm
  · intro idx _
    have h := evalDist_contWin_inr_amb_stopEq_bind P ℓ Dh encPt encT decT idOf lam qep q_sm E
      (sC, s_fig8, fl) ec (pure ()) (fun _ => (ans, ((sC', s_fig8', fl'), ec')))
      (fun _ => hamb) (by rw [hnone]; simp) false hw0 winBefore idx
    exact h.trans (by simp only [pure_bind]; exact (OracleComp.evalDist_bind_const _ _).symm)
  · simp only [hD0, hstepR, bind_assoc, pure_bind]
  · rw [hnone, pure_bind]; exact (OracleComp.evalDist_bind_const _ _).symm

theorem closeByStateCK_inr_amb_noStop {γ : Type} (s_R : GhostGS PQ ℓ)
    (sC sC' : SimCSt PQ Pt ℓ) (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool)
    (ec ec' : Party → BV256) (winBefore : ℕ → Bool) (ans : (SMSpec PQ ℓ PQC).Range q_sm)
    (N : ProbComp γ) (fR : γ → GhostGS PQ ℓ)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      N >>= fun y => pure (ans, fR y))
    (hnone : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hsome : (p9 stepSimCEager) (some sC.base.amb) q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hamb : sC'.base.amb = sC.base.amb + 1) (hstop' : sC'.base.stopped = false)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : ∀ y, CloseByPostK P ℓ Dh encPt qep q δ E ans (fR y) sC' s_fig8' fl' ec'
      (fun j => if j = sC.base.amb then false else winBefore j)) :
    (p12 CloseByStateCK) q_sm E s_R sC s_fig8 fl ec winBefore :=
  closeByStateCK_inr_amb_stopEq_false P ℓ Dh encPt encT decT idOf lam qep q δ q_sm E
    s_R sC sC' s_fig8 s_fig8' fl fl' ec ec' winBefore ans N fR hD0 hstepR hnone
    (by rw [hsome, pure_bind]
        exact E.h_lt_amb sC.base.amb ans (sC', s_fig8', fl') ec' hstop' (by dsimp only; omega))
    hamb hrem hcont

end CKqE
end CK
end Sim9

/-! ## Cluster-internal `CloseByStateC` combinators -/

section ClusterC

variable {α γ : Type} {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q : ℕ} {δ : ℝ≥0∞} {post : α → Bool}

theorem evalDist_runWinAtC_inr_same_amb_bind (q_sm : (SMSpec PQ ℓ PQC).Domain)
    (cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α)
    (x : JointC PQ Pt ℓ) (ec : Party → BV256) (N : ProbComp γ)
    (f : γ → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256)))
    (hamb : ∀ y, (f y).2.1.1.base.amb = x.1.base.amb)
    (hstep : ∀ idx, ¬ idx < x.1.base.amb →
      (p9 stepSimCEager) (some idx) q_sm x ec = N >>= fun y => pure (f y))
    (winBefore : ℕ → Bool) (idx : ℕ) :
    𝒟[(p9 runWinAtC)
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
        x ec winBefore idx] =
      𝒟[N >>= fun y => (p9 runWinAtC) (cont (f y).1) (f y).2.1 (f y).2.2 winBefore idx] := by
  unfold runWinAtC
  cases idx with
  | zero =>
    have hstep_none : (p9 stepSimCEager) none q_sm x ec = N >>= fun y => pure (f y) := by
      rw [← stepSimCEager_some_eq_none_of_not_div P ℓ Dh encPt encT decT idOf lam qep
            (x.1.base.amb + 1) q_sm x ec (by omega)]
      exact hstep (x.1.base.amb + 1) (by omega)
    rw [runSimCEager_inr_bind, hstep_none]; simp only [bind_assoc, pure_bind]
  | succ j =>
    dsimp only; simp only [hamb]
    split
    · exact (OracleComp.evalDist_bind_const _ _).symm
    · rename_i hnot; rw [runSimCEager_inr_bind, hstep j hnot]; simp only [bind_assoc, pure_bind]

theorem closeByStateC_pure {a : α} {s_R : GhostGS PQ ℓ} {sC : SimCSt PQ Pt ℓ}
    {s_fig8 : Fig8GS Pt ℓ} {fl : Bool} {ec : Party → BV256} {winBefore : ℕ → Bool}
    (hwin_R : s_R.win = false) (hwin_fig8 : s_fig8.win = false) :
    (p12 CloseByStateC) post (pure a) s_R sC s_fig8 fl ec winBefore := by
  unfold CloseByStateC
  rw [runRCont_pure, runSimCEager_pure]
  simp only [pure_bind, hwin_R, hwin_fig8]
  exact closeByRefinesH_of_eq (q + 1) rfl

theorem closeByStateC_of_fl_true {oa : SMAdv PQ ℓ PQC α} {s_R : GhostGS PQ ℓ}
    {sC : SimCSt PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ} {ec : Party → BV256} {winBefore : ℕ → Bool} :
    (p12 CloseByStateC) post oa s_R sC s_fig8 true ec winBefore :=
  closeByRefinesH_of_hid_eq_one
    (evalDist_runHidC_of_fl_true P ℓ Dh encPt encT decT idOf lam qep oa _ ec rfl)

theorem closeByStateC_inl_bind {u : unifSpec.Domain}
    {cont : unifSpec.Range u → SMAdv PQ ℓ PQC α}
    {s_R : GhostGS PQ ℓ} {sC : SimCSt PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {fl : Bool} {ec : Party → BV256} {winBefore : ℕ → Bool}
    (h : ∀ y, (p12 CloseByStateC) post (cont y) s_R sC s_fig8 fl ec winBefore) :
    (p12 CloseByStateC) post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inl u)) >>= cont)
      s_R sC s_fig8 fl ec winBefore := by
  unfold CloseByStateC
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir))
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) h)
  · simp only [runRCont_inl_bind, bind_assoc]
  · simp only [runSimCEager_inl_bind, bind_assoc]
  · intro idx _; unfold runWinAtC
    cases idx with
    | zero => simp only [runSimCEager_inl_bind, bind_assoc]
    | succ j =>
      dsimp only; split
      · exact (OracleComp.evalDist_bind_const _ _).symm
      · simp only [runSimCEager_inl_bind, bind_assoc]
  · simp only [runRCont_inl_bind, bind_assoc]
  · simp only [runHidC, runSimCEager_inl_bind, bind_assoc]

theorem closeByStateC_inr_same_amb_bind {q_sm : (SMSpec PQ ℓ PQC).Domain}
    {cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α}
    {s_R : GhostGS PQ ℓ} {sC : SimCSt PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {fl : Bool} {ec : Party → BV256} {winBefore : ℕ → Bool}
    (N : ProbComp γ)
    (fR : γ → (SMSpec PQ ℓ PQC).Range q_sm × GhostGS PQ ℓ)
    (fS : γ → (SMSpec PQ ℓ PQC).Range q_sm × (JointC PQ Pt ℓ × (Party → BV256)))
    (hans : ∀ y, (fR y).1 = (fS y).1)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      N >>= fun y => pure (fR y))
    (hstepSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec = N >>= fun y => pure (fS y))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec = N >>= fun y => pure (fS y))
    (hamb : ∀ y, (fS y).2.1.1.base.amb = sC.base.amb)
    (hrem : ∀ y, remWin qep (fS y).2.1.1.base.mir ≤ remWin qep sC.base.mir)
    (hcont : ∀ y, (p12 CloseByStateC) post (cont (fS y).1) (fR y).2 (fS y).2.1.1
      (fS y).2.1.2.1 (fS y).2.1.2.2 (fS y).2.2 winBefore) :
    (p12 CloseByStateC) post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
      s_R sC s_fig8 fl ec winBefore := by
  unfold CloseByStateC
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep sC.base.mir)) N
      (fun y => closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem y)) (hcont y)))
  · simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runSimCEager_inr_bind, hstepSim, bind_assoc, pure_bind]
  · intro idx _
    exact evalDist_runWinAtC_inr_same_amb_bind q_sm cont (sC, s_fig8, fl) ec N fS hamb
      hstepWin winBefore idx
  · simp only [runRCont_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runHidC, runSimCEager_inr_bind, hstepSim, bind_assoc, pure_bind]

theorem closeByStateC_inr_same_amb_pure {q_sm : (SMSpec PQ ℓ PQC).Domain}
    {cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α}
    {s_R s_R' : GhostGS PQ ℓ} {sC sC' : SimCSt PQ Pt ℓ} {s_fig8 s_fig8' : Fig8GS Pt ℓ}
    {fl fl' : Bool} {ec ec' : Party → BV256} {winBefore : ℕ → Bool}
    {ans : (SMSpec PQ ℓ PQC).Range q_sm}
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R = pure (ans, s_R'))
    (hstepSim : (p9 stepSimCEager) none q_sm (sC, s_fig8, fl) ec =
      pure (ans, ((sC', s_fig8', fl'), ec')))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      (p9 stepSimCEager) (some idx) q_sm (sC, s_fig8, fl) ec =
        pure (ans, ((sC', s_fig8', fl'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin qep sC'.base.mir ≤ remWin qep sC.base.mir)
    (hcont : (p12 CloseByStateC) post (cont ans) s_R' sC' s_fig8' fl' ec' winBefore) :
    (p12 CloseByStateC) post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
      s_R sC s_fig8 fl ec winBefore :=
  closeByStateC_inr_same_amb_bind (pure ()) (fun _ => (ans, s_R'))
    (fun _ => (ans, ((sC', s_fig8', fl'), ec'))) (fun _ => rfl) hD0
    (by rw [hstepR]; simp) (by rw [hstepSim]; simp)
    (fun idx h => by rw [hstepWin idx h]; simp) (fun _ => hamb) (fun _ => hrem) (fun _ => hcont)

end ClusterC

end CryptoGames.LibsignalSM.Proofs.Refinement
