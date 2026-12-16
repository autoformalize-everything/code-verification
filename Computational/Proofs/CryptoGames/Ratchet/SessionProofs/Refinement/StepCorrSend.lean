/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepBase
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins

/-!
# Per-query `CloseByState` step lemmas for `corr`, `transmit`, and `chall`

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves `CloseByState` preservation across `corr`, `transmit`, and `chall` queries under `SimInv`.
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
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

local macro "GhostGS" pq:term:max l:term:max : term =>
  `(SM.GameState (GhostState $pq) (Plain $l) (List (BitVec 8)))
local macro "Fig8GS" pt:term:max l:term:max : term =>
  `(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "MirGS" l:term:max : term => `(SM.GameState Unit (Plain $l) (List (BitVec 8)))
local macro "SMSpec" pq:term:max l:term:max pqc:term:max : term =>
  `(SM.spec (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)))
local macro "SMAdv" pq:term:max l:term:max pqc:term:max a:term:max : term =>
  `(SM.AdversaryComp (GhostState $pq) (Plain $l) $pqc (List (BitVec 8)) $a)
local macro "cfgD0" P:term:max decT:term:max encT:term:max : term =>
  `(configEpoch0Distinguisher (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "cfgR1" P:term:max decT:term:max encT:term:max : term =>
  `(configR1OnCurve (ratchetKeyAdmissible ($P).codec $decT $encT))
local macro "sessSch" P:term:max l:term:max encPt:term:max lam:term:max : term =>
  `(libsignalSessionScheme $P $l $encPt $lam)
local macro "lFig8_25k" Dh:term:max encPt:term:max P:term:max l:term:max encT:term:max
    idOf:term:max lam:term:max : term =>
  `(lFig8 $Dh $encPt ($P).C ($P).codec $l $encT $idOf 25000 $lam)
local macro "unif256" : term => `(($ᵗ BitVec 256 : ProbComp (BitVec 256)))

private theorem eq_other_of_ne {Q R : Party} (h : R ≠ Q) : R = Q.other := by
  cases Q <;> cases R <;> first | exact absurd rfl h | rfl

private theorem party_cases {Q : Party} {P : Party → Prop} (hQ : P Q) (hO : P Q.other) (R : Party) : P R := by
  by_cases h : R = Q
  · exact h ▸ hQ
  · exact eq_other_of_ne h ▸ hO

private theorem sentAddrs_send (P : Params PQ PQC) (Q : Party) (unackA : Bool) :
    RoundTrip.SentAddrs P (if Q == Party.A && unackA then P.addrAB else none) := by
  cases Q <;> cases unackA
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

private theorem epMgmt_trans_eq {St Msg C : Type} {s s₁ : SM.GameState St Msg C}
    {Δ qep : ℕ} {Q : Party} {bad : Bool}
    (hep : s.epMgmt Δ qep Q bad = some s₁) : s₁.trans = s.trans := by
  unfold SM.GameState.epMgmt at hep
  split at hep <;> split at hep
  · cases hep
  · injection hep with h; subst h; dsimp only; split <;> rfl
  · cases hep
  · injection hep with h; subst h; rfl

theorem HonestEntryInv.toC {P : Params PQ PQC} {Inv : PQ → Prop} {Dh : DHFun (BitVec 256) Pt}
    {encT : Pt → PublicKey} {epExp : ℕ → BitVec 256} {wc : List (BitVec 8) × Fig8C Pt}
    (h : HonestEntryInv P Dh encT epExp wc) : HonestEntryInvC P Inv Dh encT epExp wc := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, hd, body, h8, h9, h10, h11, h12, _, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hd, body, h8, h9, h10, h11, h12, h13⟩

theorem SimInv.toC {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {qep q r : ℕ} {x₀ : BitVec 256}
    {s_R : GhostGS PQ ℓ} {s : SimState PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (h : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) :
    SimInvC P (fun _ => True) ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp :=
  { h with hhon := fun wc hwc => ⟨(h.hhon wc hwc).1.toC, (h.hhon wc hwc).2⟩, hpqInv := fun _ => trivial }

theorem SimInv.mono_r {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {qep q r r' : ℕ} {x₀ : BitVec 256}
    {s_R : GhostGS PQ ℓ} {s : SimState PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) (hle : r' ≤ r) :
    SimInv P ℓ Dh encPt encT qep q r' x₀ s_R s s_fig8 ec winBefore epExp :=
  { hinv with
    hamb := by have := hinv.hamb; omega
    hamb_strict := fun h => by have := hinv.hamb_strict h; omega
    hidx_le := fun Q => by have := hinv.hidx_le Q; omega
    hhon_len := by have := hinv.hhon_len; omega }

theorem stepR_D0_eq_of_simInvC (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q r : ℕ) (x₀ : BitVec 256)
    (q_sm : (SMSpec PQ ℓ PQC).Domain)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hq : ∀ Qw, q_sm ≠ .inl (.inr Qw)) :
    stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R := by
  refine stepR_configD0_eq_configR1Inj P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep q_sm s_R hq ?_
  intro h10; rw [hinv.hmeta.hepoch_R] at h10; rw [hinv.hst_R .A, expectedGhost_chainEpochs]
  exact chainsEpochInvA_contains_zero_false hinv.hchainsA h10

theorem toGhost_congr (P : Params PQ PQC) (s₁ s₂ : SimState PQ Pt ℓ)
    (R : Party) (st : Fig8St Pt)
    (hpn : s₁.pn R = s₂.pn R) (hchains : s₁.chains R = s₂.chains R)
    (hunack : R = .A → s₁.unackA = s₂.unackA) (hpq : s₁.pq R = s₂.pq R)
    (hep : s₁.mir.epoch R = s₂.mir.epoch R) :
    toGhost P s₁ R st = toGhost P s₂ R st := by
  unfold toGhost
  have hua : (R == Party.A && s₁.unackA) = (R == Party.A && s₂.unackA) := by
    cases R with | A => simp [hunack rfl] | B => rfl
  simp only [hpn, hchains, hua, hpq, hep]

theorem expectedGhost_congr (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey)
    (s₁ s₂ : SimState PQ Pt ℓ) (R : Party) (st : Fig8St Pt) (c_eager : BitVec 256)
    (hpn : s₁.pn R = s₂.pn R)
    (hchains : (resolveSim spkKey s₁).chains R = (resolveSim spkKey s₂).chains R)
    (hunack : R = .A → s₁.unackA = s₂.unackA) (hpq : s₁.pq R = s₂.pq R)
    (hep : s₁.mir.epoch R = s₂.mir.epoch R) (hidx : s₁.mir.idx R = s₂.mir.idx R) :
    expectedGhost P Dh encPt spkKey s₁ R st c_eager =
      expectedGhost P Dh encPt spkKey s₂ R st c_eager := by
  have hinw : inReceiveOnlyEpoch s₁.mir R = inReceiveOnlyEpoch s₂.mir R := by simp [inReceiveOnlyEpoch, hep]
  have htg := toGhost_congr P (resolveSim spkKey s₁) (resolveSim spkKey s₂) R st
    hpn hchains hunack hpq hep
  unfold expectedGhost; dsimp only; rw [hinw, htg, hidx]

theorem map_epoch_resolve_list (cs : List GhostChain) (k : PublicKey) :
    (cs.map fun g => if g.key.isNone then { g with key := some k } else g).map (·.epoch) =
      cs.map (·.epoch) := by
  rw [List.map_map]; refine List.map_congr_left fun g _ => ?_; dsimp only [Function.comp_apply]; split <;> rfl

theorem simCorr_preserves_simInvC (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (qep q r : ℕ)
    (Q : Party) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hcorr_mir : s.mir.corrAllowed Q = true)
    (hinw_mir : inReceiveOnlyEpoch s.mir Q = false)
    (hnospk_mir : SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q = true) :
    let figSt := s_fig8.st Q
    let chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    let s' : SimState PQ Pt ℓ := { s with mir := s.mir.afterCorr Q, chains := chains }
    s_R.st Q = toGhost (P := P) { s with chains := chains } Q figSt ∧
    SimInvC P Inv ℓ Dh encPt encT qep q (r - 1) x₀
      (s_R.afterCorr Q) s' (s_fig8.afterCorr Q) ec winBefore epExp := by
  intro figSt chains s'
  set k₀ := encT (Dh.dh x₀ Dh.base)
  have hB0 : Q = .B → s.mir.epoch .B = 0 → figSt.γ = .exp x₀ := by
    intro hQB hep0; subst hQB
    rcases hinv.hspur .B with ⟨_, _, _, hnot_inw, _⟩
    have hγ := (hnot_inw hinw_mir).1; rwa [hep0, hinv.hepExp0] at hγ
  have hres_eq : resolveSim k₀ s' = { resolveSim k₀ s with mir := s.mir.afterCorr Q } :=
    resolveSim_afterCorr_B_epoch0 Dh encT k₀ s Q figSt x₀ rfl hB0
  have hchains_B : chains .B = s.chains .B := by
    dsimp only [chains]; split
    · cases figSt.γ <;> simp [Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    · rfl
  have hans_eq : s_R.st Q = toGhost (P := P) { s with chains := chains } Q figSt := by
    rw [hinv.hst_R Q, expectedGhost_of_inWin_false _ _ _ _ _ _ _ _ hinw_mir]
    cases Q with
    | B =>
      rw [resolveSim_eq_self_of_B]
      exact (toGhost_congr P { s with chains := chains } s .B figSt rfl hchains_B
        (fun h => nomatch h) rfl rfl).symm
    | A =>
      have h10 : 10 ≤ s.mir.epoch .A := by simpa [SM.noAliceCorrWhileAliceBelowEpoch10] using hnospk_mir
      have hchains_A : chains = s.chains := by dsimp [chains]
      rw [hchains_A]; exact resolveSim_eq_self_of_no_none P _ s .A figSt (chainsEpochInvA_no_none hinv.hchainsA h10)
  have hchains_ep : ∀ R, (chains R).map (·.epoch) = (s.chains R).map (·.epoch) := by
    intro R; dsimp only [chains]; split
    · cases figSt.γ with
      | pub _ => rfl
      | exp x =>
        cases R with
        | A => dsimp only; rw [Function.update_self]; exact map_epoch_resolve_list _ _
        | B => dsimp only; rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)]
    · rfl
  refine ⟨hans_eq,
    { hinv with
      hmeta := hinv.hmeta.afterCorr_preserves Q chains
      hcomp := comp_healedBy_false_afterCorr s.mir 3 Q hcorr_mir hinv.hcomp
      hamb := by have := hinv.hamb; dsimp [s']; omega
      hamb_strict := fun h => by have := hinv.hamb_strict h; dsimp [s']; omega
      hidx_le := fun R => by change s.mir.idx R + (r - 1) ≤ q; have := hinv.hidx_le R; omega
      hhon_len := by have := hinv.hhon_len; dsimp [s']; omega
      hst_R := fun R => by
        change s_R.st R = expectedGhost P Dh encPt k₀ s' R (s_fig8.st R) (ec R)
        rw [hinv.hst_R R]
        exact expectedGhost_congr P Dh encPt k₀ s s' R (s_fig8.st R) (ec R)
          rfl (by rw [hres_eq]) (fun _ => rfl) rfl rfl rfl
      hspur := fun R => by
        rcases hinv.hspur R with ⟨rk_base, T_base, h1, h2, h3⟩
        exact ⟨rk_base, T_base, h1, h2, fun wc hwc hs hl hn => h3 wc hwc hs hl (by rwa [← hchains_ep R])⟩
      hchainsA := by
        dsimp only [s', chains]; split
        · cases figSt.γ with
          | pub _ => exact hinv.hchainsA
          | exp x => dsimp only; rw [Function.update_self]; exact chainsEpochInvA_resolve hinv.hchainsA _
        · exact hinv.hchainsA
      hchainsA_ep := by change (chains .A).map (·.epoch) = _; rw [hchains_ep .A]; exact hinv.hchainsA_ep
      hchainsB_ep := by change (chains .B).map (·.epoch) = _; rw [hchains_ep .B]; exact hinv.hchainsB_ep
      hchainsB_none := by dsimp only [s']; rw [hchains_B]; exact hinv.hchainsB_none
      hchains_sync := fun R g' hg' => by
        by_cases hcond : (Q == Party.B && s.mir.epoch Party.B == 0) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hchains_eq : chains = Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
              if g.key.isNone then { g with key := some k₀ } else g) := by
            simp [chains, hcond.1, hcond.2, hB0 hcond.1 hcond.2, k₀]
          cases R with
          | B =>
            change g' ∈ chains .B at hg'
            rw [hchains_eq, Function.update_of_ne (by decide : Party.B ≠ Party.A)] at hg'
            exact hinv.hchains_sync .B g' hg'
          | A =>
            change g' ∈ chains .A at hg'
            rw [hchains_eq, Function.update_self, List.mem_map] at hg'
            rcases hg' with ⟨g, hg, rfl⟩
            rcases hinv.hchains_sync .A g hg with ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
            cases hk : g.key with
            | some pk =>
              simp only [hk, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hgkey ⊢
              exact ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
            | none =>
              simp only [hk, Option.isNone_none, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hgkey ⊢
              exact ⟨hgep, hgsend, hgkey, v, hvR,
                ⟨hsync.1, hsync.2, hsync.3, hsync.4, hsync.5, hsync.6⟩⟩
        · have hchains_eq : chains = s.chains := by simp [chains, hcond]
          change g' ∈ chains R at hg'; rw [hchains_eq] at hg'; exact hinv.hchains_sync R g' hg'
      hcorrB0 := hcorrB0_afterCorr hB0 hinv.hcorrB0 }⟩

theorem stepR_corr_eq_of_simInvC {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {qep q r : ℕ} {Q : Party} {x₀ : BitVec 256}
    {s_R : GhostGS PQ ℓ} {s : SimState PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) :
    stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) (.inr Q) s_R =
      pure (if (!(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
          !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q)) = true
        then (none, s_R) else (some (s_R.st Q), s_R.afterCorr Q)) := by
  rw [stepR_corr_eq]
  change pure (if (s_R.win || !s_R.corrAllowed Q || (true && inWindow s_R Q) ||
      !noAliceCorrWhileAliceBelowEpoch10 s_R Q) = true
    then (none, s_R) else (some (s_R.st Q), s_R.afterCorr Q)) = _
  rw [hinv.hmeta.hwin_R, hinv.hmeta.corrAllowed_R Q, hinv.hmeta.inWindow_R Q,
      hinv.hmeta.noSpkCorr_R Q, Bool.false_or, Bool.true_and]

/-- One-step `CloseByState` reduction for `corr` queries. -/
theorem closeByState_corr_step {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (post : α → Bool) (Q : Party)
    (cont : Option (GhostState PQ) → SMAdv PQ ℓ PQC α)
    (x₀ : BitVec 256) (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
      SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
      CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore') :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr (.inr Q))) >>= cont)
      s_R s s_fig8 ec winBefore := by
  have hD0 := stepR_D0_eq_of_simInv P ℓ Dh encPt encT decT lam qep q r x₀ (.inr Q)
    s_R s s_fig8 ec winBefore epExp hinv (by rintro ⟨_, _⟩ ⟨⟩)
  have hstepR_base := stepR_corr_eq_of_simInvC (decT := decT) (lam := lam) (Q := Q) hinv.toC
  have hwin_mir := hinv.hmeta.hwin_mir; have hwin_fig8 := hinv.hmeta.hwin_fig8
  have hstop := hinv.hmeta.hstop; have hcorr_fig8 := hinv.hmeta.corrAllowed_fig8 Q
  by_cases hguard : (!(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
      !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q)) = true
  · have hstepSim : ∀ k, stepSimEager P ℓ Dh encPt encT decT idOf lam qep k (.inr Q) (s, s_fig8) ec =
        pure (none, ((s, s_fig8), ec)) := fun k => by
      change stepSimEagerCorr P ℓ Dh encPt encT decT idOf lam qep k Q (s, s_fig8) ec = _
      unfold stepSimEagerCorr; rw [stepSim_corr_eq]; unfold simCorrPure; dsimp only
      rw [hstop, ite_eq_right Bool.false_ne_true, hwin_mir, Bool.false_or, hguard, ite_eq_left rfl,
          pure_bind, updateAllEagerCoins_self_unused s.mir ec hinv.hec, pure_bind]
    exact closeByState_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ post
      (.inr Q) cont s_R s_R s s s_fig8 s_fig8 ec ec winBefore none hD0
      (by rw [hstepR_base, hguard, ite_eq_left rfl]) (hstepSim none) (fun idx _ => hstepSim (some idx))
      rfl le_rfl (ih none s_R s s_fig8 ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
  · have hguard_f : (!(s.mir.corrAllowed Q) || inReceiveOnlyEpoch s.mir Q ||
        !(SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q)) = false := Bool.eq_false_iff.mpr hguard
    have hcorr_mir : s.mir.corrAllowed Q = true := by revert hguard_f; cases s.mir.corrAllowed Q <;> simp
    have hinw_mir : inReceiveOnlyEpoch s.mir Q = false := by revert hguard_f; cases inReceiveOnlyEpoch s.mir Q <;> simp
    have hnospk_mir : SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q = true := by
      revert hguard_f; cases SM.noAliceCorrWhileAliceBelowEpoch10 s.mir Q <;> simp
    set figSt := s_fig8.st Q
    set chains := if Q == Party.B && s.mir.epoch Party.B == 0 then
        match figSt.γ with
        | .exp x => Function.update s.chains Party.A ((s.chains Party.A).map fun g =>
            if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => s.chains
      else s.chains
    set s' : SimState PQ Pt ℓ := { s with mir := s.mir.afterCorr Q, chains := chains }
    rcases simCorr_preserves_simInvC P (fun _ => True) ℓ Dh encPt encT qep q r Q x₀
      s_R s s_fig8 ec winBefore epExp hinv.toC hcorr_mir hinw_mir hnospk_mir with ⟨hans_eq, hsimC⟩
    have hstepSim : ∀ k, stepSimEager P ℓ Dh encPt encT decT idOf lam qep k (.inr Q) (s, s_fig8) ec =
        pure (some (s_R.st Q), ((s', s_fig8.afterCorr Q), ec)) := fun k => by
      change stepSimEagerCorr P ℓ Dh encPt encT decT idOf lam qep k Q (s, s_fig8) ec = _
      unfold stepSimEagerCorr; rw [stepSim_corr_eq]
      have hcorrP : corrPure Q s_fig8 = (some figSt, s_fig8.afterCorr Q) := by
        unfold corrPure; rw [hwin_fig8, hcorr_fig8, hcorr_mir]; rfl
      have hsimC' : simCorrPure P Dh encT Q (s, s_fig8) = (some (s_R.st Q), s', s_fig8.afterCorr Q) := by
        unfold simCorrPure; dsimp only
        rw [ite_eq_right (by rw [hstop]; decide), hwin_mir, Bool.false_or, hguard_f,
            ite_eq_right Bool.false_ne_true, hcorrP]; dsimp only; rw [hans_eq]; rfl
      rw [hsimC', pure_bind, updateAllEagerCoins_same_inWin s.mir (s.mir.afterCorr Q) ec rfl rfl hinv.hec, pure_bind]
    exact closeByState_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ post
      (.inr Q) cont s_R (s_R.afterCorr Q) s s' s_fig8 (s_fig8.afterCorr Q) ec ec winBefore (some (s_R.st Q))
      hD0 (by rw [hstepR_base, hguard_f, ite_eq_right Bool.false_ne_true]) (hstepSim none)
      (fun idx _ => hstepSim (some idx)) rfl (by simp [remWin, s', winCount_afterCorr_eq])
      (ih (some (s_R.st Q)) (s_R.afterCorr Q) s' (s_fig8.afterCorr Q) ec winBefore epExp
        { hsimC with hhon := hinv.hhon })

@[expose] def samCoin {Coins : Type} [SampleableType Coins] (r : Option Coins) : ProbComp Coins :=
  match r with | some rq => pure rq | none => ($ᵗ Coins : ProbComp Coins)

theorem samIfNec_bind_eq {Coins β : Type} [SampleableType Coins]
    (r : Option Coins) (f : Coins × Bool → ProbComp β) :
    SM.samIfNec r >>= f = samCoin r >>= fun rq => f (rq, r.isSome) := by
  cases r <;> simp [SM.samIfNec, samCoin, map_eq_bind_pure_comp]

theorem sendsIn_of_inWin_false {ℓ : ℕ} (mir : MirGS ℓ) (Q : Party)
    (hnoBob : SM.noBobSendInEpoch0 mir Q = true) (hinw : inReceiveOnlyEpoch mir Q = false) :
    Q.sendsIn (mir.epoch Q) = true ∧ 1 ≤ mir.epoch Q := by
  have hs : Q.sendsIn (mir.epoch Q) = true := by
    unfold inReceiveOnlyEpoch at hinw; revert hinw; cases Q.sendsIn (mir.epoch Q) <;> simp
  refine ⟨hs, ?_⟩
  cases h0 : mir.epoch Q with
  | zero =>
    unfold SM.noBobSendInEpoch0 at hnoBob
    cases Q with | A => rw [h0] at hs; revert hs; decide | B => simp [h0] at hnoBob
  | succ _ => omega

theorem sendsIn_succ_of_inWin_true {ℓ : ℕ} (mir : MirGS ℓ) (Q : Party)
    (hinw : inReceiveOnlyEpoch mir Q = true) :
    Q.sendsIn (mir.epoch Q) = false ∧ Q.sendsIn (mir.epoch Q + 1) = true := by
  have hs : Q.sendsIn (mir.epoch Q) = false := by
    unfold inReceiveOnlyEpoch at hinw; revert hinw; cases Q.sendsIn (mir.epoch Q) <;> simp
  exact ⟨hs, sendsIn_succ_of_not_sendsIn Q (mir.epoch Q) hs⟩

theorem maxActiveEp_eq_of_epoch_eq {ℓ : ℕ} (mir mir' : MirGS ℓ) (R : Party)
    (h : mir'.epoch R = mir.epoch R) : maxActiveEp mir' R = maxActiveEp mir R := by
  simp [maxActiveEp, inReceiveOnlyEpoch, h]

theorem maxActiveEp_send_inWin_eq {ℓ : ℕ} (mir mir' : MirGS ℓ) (Q R : Party)
    (hinw : inReceiveOnlyEpoch mir Q = true)
    (hep : mir'.epoch = Function.update mir.epoch Q (mir.epoch Q + 1)) :
    maxActiveEp mir' R = maxActiveEp mir R := by
  by_cases hRQ : R = Q
  · subst hRQ; have hs := (sendsIn_succ_of_inWin_true mir R hinw).2
    have hinw' : inReceiveOnlyEpoch mir' R = false := by simp [inReceiveOnlyEpoch, hep, Function.update_self, hs]
    simp [maxActiveEp, hinw, hinw', hep, Function.update_self]
  · simp [maxActiveEp, inReceiveOnlyEpoch, hep, Function.update_of_ne hRQ]

theorem epMgmt_of_sendsIn_succ_false {St Msg C : Type}
    (s : SM.GameState St Msg C) (Δ qep : ℕ) (Q : Party) (bad : Bool) {s₁ : SM.GameState St Msg C}
    (hs : Q.sendsIn (s.epoch Q + 1) = false) (hep : s.epMgmt Δ qep Q bad = some s₁) :
    s₁ = s ∧ s.epoch Q ≤ qep := by
  unfold SM.GameState.epMgmt at hep; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
  split at hep
  · cases hep
  · rename_i hnot_lt; injection hep with hs₁; exact ⟨hs₁.symm, Nat.le_of_not_lt hnot_lt⟩

theorem epMgmt_of_sendsIn_succ_true {St Msg C : Type}
    (s : SM.GameState St Msg C) (Δ qep : ℕ) (Q : Party) (bad : Bool) {s₁ : SM.GameState St Msg C}
    (hs : Q.sendsIn (s.epoch Q + 1) = true) (hep : s.epMgmt Δ qep Q bad = some s₁) :
    s₁.epoch = Function.update s.epoch Q (s.epoch Q + 1) ∧
    s₁.idx = Function.update s.idx Q 0 ∧
    s₁.st = s.st ∧ s₁.corrs = s.corrs ∧ s₁.maxAcc = s.maxAcc ∧
    s₁.trans = s.trans ∧ s.epoch Q + 1 ≤ qep := by
  unfold SM.GameState.epMgmt at hep; simp only [hs, ↓reduceIte] at hep
  split at hep
  · cases hep
  · rename_i hnot_lt; injection hep with hs₁; subst hs₁
    by_cases hcond : (bad && !s.safeCh Δ Q) = true <;>
      simp [hcond, SM.GameState.leak, Nat.le_of_not_lt hnot_lt]

private theorem senderOf_eq_of_sendsIn {Q : Party} {t : ℕ}
    (h1 : 1 ≤ t) (hs : Q.sendsIn t = true) : Party.senderOf t = Q := by
  cases Q <;> simp [Party.sendsIn, Party.senderOf] at hs ⊢ <;> omega

theorem sendsIn_other_false_of_sendsIn {Q : Party} {t : ℕ}
    (hs : Q.sendsIn t = true) : Q.other.sendsIn t = false := by
  cases Q <;> simp [Party.other, Party.sendsIn] at hs ⊢ <;> omega

theorem honestEntryInvC_of_lAead_enc (P : Params PQ PQC) (Inv : PQ → Prop)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hrt : RoundTrip.RtHyp P ℓ) (epExp : ℕ → BitVec 256) (Q : Party) (t i : ℕ)
    (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true) (hi1 : 1 ≤ i) (hi32 : i < 2 ^ 32)
    (seed : BitVec 256) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg)) :
    let T := Dh.dh (epExp t) Dh.base
    let ct_aead := ((lAead P.C P.codec ℓ encT idOf).movePubPartToAD (lPubOf P.codec)).enc
      seed (i, (t, some T)) (pub, m)
    let c : Fig8C Pt := ((t, some T), (i, ct_aead))
    HonestEntryInvC P Inv Dh encT epExp (LibsignalSim.toWire c, c) := by
  intro T ct_aead c
  set h_hdr := lHeader encT i (t, some T) pub
  set mk := deriveMessageKeys P.C.F (some pub.salt) (keyToBytes32 seed)
  set body := ((cbcPkcs7EncryptOnly P.C.E ℓ).enc (mk.1.1, mk.1.2) m).toList.flatMap blockToBytesLE
  set ser := (signalWireCodec P.codec).encode h_hdr body
  set tag := (hmacScheme P.C.F).tag mk.2 ((lIds idOf t).toList ++ ser)
  set w := LibsignalSim.toWire c
  have hw_eq : w = ser ++ tagBytes tag := rfl
  have hser_ge1 : 1 ≤ ser.length := length_signalWireCodec_encode_ge_one P.codec h_hdr body
  have htag_len : (tagBytes tag).length = 8 := length_tagBytes tag
  have hw_sub : w.length - 8 = ser.length := by rw [hw_eq, List.length_append, htag_len]; omega
  have htake : w.take (w.length - 8) = ser := by rw [hw_sub, hw_eq, List.take_left]
  have hdrop : bytesToWord64LE (w.drop (w.length - 8)) = tag := by
    rw [hw_sub, hw_eq, List.drop_left, tag8_tagBytes]
  have hsa : RoundTrip.SentAddrs P pub.addrs := haddrs_pub ▸ sentAddrs_send P Q unackA
  refine ⟨rfl, (by rw [hw_eq, List.length_append, htag_len]; omega), ht_ge1, (by rw [htake, hdrop]; rfl),
    hi1, hi32, rfl, h_hdr, body,
    (by
      rw [htake]
      exact RoundTrip.RtHyp.parse hrt h_hdr body rfl (Or.inr ⟨_, _, _, _, hspqr_send⟩)
        hsa (RoundTrip.length_cbcBody _)), rfl, rfl,
    (by
      change (BitVec.ofNat 32 (i - 1)).toNat + 1 = i
      have hlt : i - 1 < 4294967296 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
    (by
      rw [senderOf_eq_of_sendsIn ht_ge1 hsends]
      change addressCheckPasses pub.addrs (P.expectedAddrs Q.other) = true
      rw [haddrs_pub]; exact addrsOk_send_other P Q unackA),
    (by
      rw [hw_eq, List.length_append, htag_len]
      exact RoundTrip.RtHyp.encode_length_lt hrt h_hdr body (Or.inr ⟨_, _, _, _, hspqr_send⟩)
        hsa (RoundTrip.length_cbcBody _))⟩

theorem lFig8_send_step_not_inWinC (P : Params PQ PQC) (Inv : PQ → Prop)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hrt : RoundTrip.RtHyp P ℓ) (epExp : ℕ → BitVec 256) (Q : Party) (st : Fig8St Pt) (t : ℕ)
    (hst_id : st.id = Q) (htcur : st.tcur = t) (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true)
    (hγ : st.γ = .exp (epExp t)) (hTcur : st.curCkaMsg = some (Dh.dh (epExp t) Dh.base))
    (v : RatchetSenderState (BitVec 256)) (hvS : st.vS = some v) (hv_lt : v.lastIndex + 1 < 2 ^ 32)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (c_cka : BitVec 256) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg)) :
    let res := (lFig8_25k Dh encPt P ℓ encT idOf lam).send st (pub, m) c_cka
    let st' := res.1
    let c := res.2
    st'.id = Q ∧ st'.root = st.root ∧ st'.tcur = t ∧ st'.γ = .exp (epExp t) ∧
    st'.curCkaMsg = some (Dh.dh (epExp t) Dh.base) ∧ st'.vR = st.vR ∧
    (∃ v', st'.vS = some v' ∧ v'.lastIndex = v.lastIndex + 1) ∧
    c.1 = (t, some (Dh.dh (epExp t) Dh.base)) ∧ c.2.1 = v.lastIndex + 1 ∧
    HonestEntryInvC P Inv Dh encT epExp (LibsignalSim.toWire c, c) := by
  have hnot_succ : st.id.sendsIn (st.tcur + 1) = false := by
    rw [hst_id, htcur]; exact sendsIn_succ_of_sendsIn Q t hsends
  unfold lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG; dsimp only
  rw [hnot_succ, ite_eq_right Bool.false_ne_true, hvS, htcur, hTcur]
  exact ⟨hst_id, rfl, rfl, hγ, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    honestEntryInvC_of_lAead_enc P Inv Dh encT idOf hrt epExp Q t (v.lastIndex + 1)
      ht_ge1 hsends (by omega) hv_lt _ pub m unackA haddrs_pub hspqr_send⟩

theorem lFig8_send_step_inWinC (P : Params PQ PQC) (Inv : PQ → Prop)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (hrt : RoundTrip.RtHyp P ℓ) (epExp : ℕ → BitVec 256) (Q : Party) (st : Fig8St Pt) (t : ℕ) (T_other : Pt)
    (hst_id : st.id = Q) (htcur : st.tcur + 1 = t) (ht_ge1 : 1 ≤ t) (hsends : Q.sendsIn t = true)
    (hγ : st.γ = .pub T_other)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (c_cka : BitVec 256) (hc_cka : c_cka = epExp t) (unackA : Bool)
    (haddrs_pub : pub.addrs = if Q == Party.A && unackA then P.addrAB else none)
    {pq_st : PQ} {rq : PQC} {pq' : PQ} {salt : HKDF.Salt}
    (hspqr_send : P.spqr.send pq_st rq = some (pq', salt, pub.pqmsg)) :
    let res := (lFig8_25k Dh encPt P ℓ encT idOf lam).send st (pub, m) c_cka
    let st' := res.1
    let c := res.2
    st'.id = Q ∧
    st'.root = (rootKdf P.C.F st.root (encPt (Dh.dh (epExp t) T_other))).1 ∧
    st'.tcur = t ∧ st'.γ = .exp (epExp t) ∧
    st'.curCkaMsg = some (Dh.dh (epExp t) Dh.base) ∧ st'.vR = st.vR ∧
    (∃ v', st'.vS = some v' ∧ v'.lastIndex = 1) ∧
    c.1 = (t, some (Dh.dh (epExp t) Dh.base)) ∧ c.2.1 = 1 ∧
    HonestEntryInvC P Inv Dh encT epExp (LibsignalSim.toWire c, c) := by
  have hsends_succ : st.id.sendsIn (st.tcur + 1) = true := by rw [hst_id, htcur]; exact hsends
  unfold lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG dhScheme; dsimp only
  rw [hsends_succ, ite_eq_left rfl, hγ, hc_cka, htcur]; dsimp only; rw [Nat.zero_add]
  exact ⟨hst_id, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, rfl, rfl,
    honestEntryInvC_of_lAead_enc P Inv Dh encT idOf hrt epExp Q t 1
      ht_ge1 hsends (by decide) (by decide) _ pub m unackA haddrs_pub hspqr_send⟩

section PrivateSend
variable {P : Params PQ PQC} {Inv Inv' : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q r : ℕ}
  {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {bad : Bool}
  {s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))} {rq : PQC} {x₀ : BitVec 256}
  {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
  {s : SimState PQ Pt ℓ}
  {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}

private abbrev sPn (s : SimState PQ Pt ℓ) (s₁ : MirGS ℓ) (Q : Party) : BitVec 32 :=
  if s₁.epoch Q ≠ s.mir.epoch Q then BitVec.ofNat 32 (s.mir.idx Q - 1) else s.pn Q

private abbrev sPub (P : Params PQ PQC) (s : SimState PQ Pt ℓ) (s₁ : MirGS ℓ) (Q : Party)
    (salt : HKDF.Salt) (pqMsg : List (BitVec 8)) : LibsignalMsgPublicPart :=
  ⟨sPn s s₁ Q, pqMsg, effectiveHkdfSalt32 salt, if Q == Party.A && s.unackA then P.addrAB else none⟩

private abbrev sMEnc (s_R : GhostGS PQ ℓ) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) : Plain ℓ :=
  chal.elim m₀ (fun m₁ => if s_R.b then m₁ else m₀)

private abbrev sSimNext (s : SimState PQ Pt ℓ) (s₁ : MirGS ℓ) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (pq' : PQ) (c : Fig8C Pt) : SimState PQ Pt ℓ :=
  { s with
    mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, LibsignalSim.toWire c⟩ chal.isSome
    pq := Function.update s.pq Q pq'
    pn := Function.update s.pn Q (sPn s s₁ Q)
    honest := (LibsignalSim.toWire c, c) :: s.honest }

private abbrev sEcNext (s : SimState PQ Pt ℓ) (Q : Party) (ec : Party → BitVec 256) : Party → BitVec 256 :=
  if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec

private structure SendCoreOut (P : Params PQ PQC) (Inv' : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q r : ℕ) (Q : Party) (s₁ : MirGS ℓ)
    (x₀ : BitVec 256) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (epExp : ℕ → BitVec 256) (pub : LibsignalMsgPublicPart)
    (m_enc : Plain ℓ) (out_R : GhostState PQ × List (BitVec 8))
    (out_fig8 : Fig8St Pt × Fig8C Pt) (s' : SimState PQ Pt ℓ) : Prop where
  w_R_eq : out_R.2 = LibsignalSim.toWire out_fig8.2
  st_R'_eq : out_R.1 = toGhost P (resolveSim (encT (Dh.dh x₀ Dh.base)) s') Q out_fig8.1
  inw'_Q : inReceiveOnlyEpoch s'.mir Q = false
  inw'_other : inReceiveOnlyEpoch s'.mir Q.other = inReceiveOnlyEpoch s.mir Q.other
  maxActive : ∀ R, maxActiveEp s'.mir R = maxActiveEp s.mir R
  sends_s₁ : Q.sendsIn (s₁.epoch Q) = true
  t_ge1 : 1 ≤ s₁.epoch Q
  ep_le_qep : s₁.epoch Q ≤ qep
  s₁_ep_other : s₁.epoch Q.other = s.mir.epoch Q.other
  s₁_idx_other : s₁.idx Q.other = s.mir.idx Q.other
  s₁_cases : s₁.epoch Q = s.mir.epoch Q ∧ s₁.idx Q = s.mir.idx Q ∨
    s₁.epoch Q = s.mir.epoch Q + 1 ∧ s₁.idx Q = 0
  idx_Q_bound : s'.mir.idx Q + (r - 1) ≤ q
  ep_mono : ∀ R, s.mir.epoch R ≤ s'.mir.epoch R
  ep_adj' : ∀ R, (inReceiveOnlyEpoch s'.mir R = true → s'.mir.epoch R ≤ s'.mir.epoch R.other) ∧
    s'.mir.epoch R ≤ s'.mir.epoch R.other + 1
  id' : out_fig8.1.id = Q
  tcur' : out_fig8.1.tcur = s₁.epoch Q
  vR' : out_fig8.1.vR = (s_fig8.st Q).vR
  c1 : out_fig8.2.1 = (s₁.epoch Q, some (Dh.dh (epExp (s₁.epoch Q)) Dh.base))
  c2 : out_fig8.2.2.1 = s₁.idx Q + 1
  hon_wc : HonestEntryInvC P Inv' Dh encT epExp (LibsignalSim.toWire out_fig8.2, out_fig8.2)
  hon_wc_off : SpqrOffCorrectLocal P.spqr → HonestEntryInv P Dh encT epExp (LibsignalSim.toWire out_fig8.2, out_fig8.2)
  chainsA' : ChainsEpochInvA (s'.mir.epoch .A) (s.chains .A)
  chainsA_ep' : (s.chains .A).map (·.epoch) = epListA (s'.mir.epoch .A / 2)
  chainsB_ep' : (s.chains .B).map (·.epoch) = epListB ((s'.mir.epoch .B + 1) / 2)
  coins_eq : inReceiveOnlyEpoch s.mir Q = false → ∀ c_cka,
    (lFig8_25k Dh encPt P ℓ encT idOf lam).send (s_fig8.st Q) (pub, m_enc) c_cka = out_fig8
  spur'_Q : ∃ rk_base T_base,
    (inReceiveOnlyEpoch s'.mir Q = true →
      out_fig8.1.root = rk_base ∧ out_fig8.1.γ = .pub T_base ∧ T_base ≠ 0 ∧
      epExp (s'.mir.epoch Q + 1) = sEcNext s Q ec Q) ∧
    (inReceiveOnlyEpoch s'.mir Q = false →
      out_fig8.1.γ = .exp (epExp (s'.mir.epoch Q)) ∧
      (0 < s'.mir.epoch Q →
        out_fig8.1.root = (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (s'.mir.epoch Q)) T_base))).1 ∧
        out_fig8.1.curCkaMsg = some (Dh.dh (epExp (s'.mir.epoch Q)) Dh.base)) ∧
      ∃ vS, out_fig8.1.vS = some vS ∧ vS.lastIndex = s'.mir.idx Q) ∧
    (∀ wc ∈ (LibsignalSim.toWire out_fig8.2, out_fig8.2) :: s.honest, Party.senderOf wc.2.1.1 = Q.other →
      wc.2.1.1 ≤ s'.mir.epoch Q → wc.2.1.1 ∉ (s.chains Q).map (·.epoch) →
      0 < s'.mir.epoch Q ∧
      spurBadSingle P encPt Dh Q rk_base T_base wc.1 wc.2.2.2.2 (epExp wc.2.1.1)
        (epExp (maxActiveEp s'.mir Q)) = false)

private theorem sendCore_inWin_false {pq' : PQ} {salt : HKDF.Salt} {pqMsg : List (BitVec 8)}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hspqr : P.spqr.send (s.pq Q) rq = some (pq', salt, pqMsg))
    (hnp : P.spqr.sendPanics (s.pq Q) rq = false)
    (hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q = true)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hinw : inReceiveOnlyEpoch s.mir Q = false) :
    let pub := sPub P s s₁ Q salt pqMsg
    let m_enc := sMEnc s_R m₀ chal
    let out_fig8 := (lFig8_25k Dh encPt P ℓ encT idOf lam).send (s_fig8.st Q) (pub, m_enc) (ec Q)
    SendCoreOut P Inv' ℓ Dh encPt encT idOf lam qep q r Q s₁ x₀ s s_fig8 ec epExp pub m_enc
      (P.send (s_R.st Q) m_enc.toList rq) out_fig8 (sSimNext s s₁ Q m₀ chal pq' out_fig8.2) := by
  intro pub m_enc out_fig8
  letI : DecidableEq PQ := Classical.decEq PQ
  set s' := sSimNext s s₁ Q m₀ chal pq' out_fig8.2
  rcases sendsIn_of_inWin_false s.mir Q hnoBob_mir hinw with ⟨hsends, ht_ge1⟩
  have hsends_succ := sendsIn_succ_of_sendsIn Q (s.mir.epoch Q) hsends
  rcases epMgmt_of_sendsIn_succ_false s.mir 3 qep Q bad hsends_succ hep_mir with ⟨rfl, hep_le_qep⟩
  have hs'_ep : s'.mir.epoch = s.mir.epoch := rfl
  have hs'_idx_Q : s'.mir.idx Q = s.mir.idx Q + 1 := by
    change Function.update s.mir.idx Q (s.mir.idx Q + 1) Q = _; exact Function.update_self _ _ _
  have hpn_eq : sPn s s.mir Q = s.pn Q := ite_eq_right (not_not.mpr rfl)
  have hpn_upd : Function.update s.pn Q (sPn s s.mir Q) = s.pn := by
    rw [hpn_eq]; exact Function.update_eq_self Q s.pn
  rcases hinv.hspur Q with ⟨rk_base, T_base, _, hinw_f, hspur_hon⟩
  rcases hinw_f hinw with ⟨hγ, hpos_ep, v, hvS, hv_last⟩
  rcases hpos_ep (by omega) with ⟨hroot, hTcur⟩
  have hidx_Q := hinv.hidx_le Q; have hv_lt : v.lastIndex + 1 < 2 ^ 32 := by omega
  rcases lFig8_send_step_not_inWinC P Inv' Dh encPt encT idOf lam hrt epExp Q (s_fig8.st Q) (s.mir.epoch Q)
      (hinv.hst_id Q) (hinv.htcur Q) ht_ge1 hsends hγ hTcur v hvS hv_lt pub m_enc (ec Q) s.unackA rfl hspqr with
    ⟨hid', hroot', htcur', hγ', hTcur', hvR', ⟨v', hvS', hv'_last⟩, hc1, hc2, hhon_wc⟩
  have hhon_wc_off : SpqrOffCorrectLocal P.spqr → HonestEntryInv P Dh encT epExp _ :=
    fun hS_off => (lFig8_send_step_not_inWin P Dh encPt encT idOf lam hrt hS_off epExp Q (s_fig8.st Q)
      (s.mir.epoch Q) (hinv.hst_id Q) (hinv.htcur Q) ht_ge1 hsends hγ hTcur v hvS hv_lt pub m_enc (ec Q)
      s.unackA rfl hspqr rfl).2.2.2.2.2.2.2.2.2
  have hT_pub : ((s_fig8.st Q).curCkaMsg.map encT).getD dummyKey =
      (KeyPair.generate P.C (epExp (s.mir.epoch Q))).publicKey := by
    rw [hTcur, Option.map_some, Option.getD_some, keyPair_generate_publicKey hX]
  set spkKey := encT (Dh.dh x₀ Dh.base)
  have hsend_ghost := send_toGhost_eq P Dh encPt encT idOf lam hid
    (resolveSim spkKey s) Q (s_fig8.st Q) (hinv.hst_id Q) (hinv.htcur Q).symm
    (epExp (s.mir.epoch Q)) hγ v hvS (by omega) hT_pub (by rw [hinv.htcur Q]; exact hsends)
    m_enc rq pq' salt pqMsg hspqr hnp s'.mir (hinv.htcur Q).symm ((LibsignalSim.toWire out_fig8.2, out_fig8.2) :: s.honest) (ec Q)
  have hst_R_eq : s_R.st Q = toGhost P (resolveSim spkKey s) Q (s_fig8.st Q) := by
    rw [hinv.hst_R Q, expectedGhost_of_inWin_false _ _ _ _ _ _ _ _ hinw]
  have hpub_eq : (⟨(resolveSim spkKey s).pn Q, pqMsg, effectiveHkdfSalt32 salt,
      if Q == Party.A && (resolveSim spkKey s).unackA then P.addrAB else none⟩ : LibsignalMsgPublicPart) = pub := by
    simp [pub, sPub, hpn_eq, resolveSim_pn, resolveSim_unackA]
  have hres_s'_eq :
      { (resolveSim spkKey s) with
        mir := s'.mir
        pq := Function.update (resolveSim spkKey s).pq Q pq'
        honest := (LibsignalSim.toWire out_fig8.2, out_fig8.2) :: s.honest } = resolveSim spkKey s' := by
    simp [s', sSimNext, resolveSim, hpn_upd]
  rw [← hst_R_eq] at hsend_ghost; dsimp only at hsend_ghost; rw [hpub_eq, hres_s'_eq] at hsend_ghost
  have hinw'_eq : ∀ R, inReceiveOnlyEpoch s'.mir R = inReceiveOnlyEpoch s.mir R := fun R => by
    dsimp [inReceiveOnlyEpoch]; rw [hs'_ep]
  have hmaxActive : ∀ R, maxActiveEp s'.mir R = maxActiveEp s.mir R :=
    fun R => maxActiveEp_eq_of_epoch_eq s'.mir s.mir R (congrFun hs'_ep R)
  exact
    { w_R_eq := congrArg Prod.snd hsend_ghost
      st_R'_eq := congrArg Prod.fst hsend_ghost
      inw'_Q := by rw [hinw'_eq Q, hinw]
      inw'_other := hinw'_eq Q.other
      maxActive := hmaxActive
      sends_s₁ := hsends
      t_ge1 := ht_ge1
      ep_le_qep := hep_le_qep
      s₁_ep_other := rfl
      s₁_idx_other := rfl
      s₁_cases := Or.inl ⟨rfl, rfl⟩
      idx_Q_bound := by rw [hs'_idx_Q]; omega
      ep_mono := fun _ => le_rfl
      ep_adj' := hinv.hep_adj
      id' := hid'
      tcur' := htcur'
      vR' := hvR'
      c1 := hc1
      c2 := by rw [hc2, hv_last]
      hon_wc := hhon_wc
      hon_wc_off := hhon_wc_off
      chainsA' := hinv.hchainsA
      chainsA_ep' := hinv.hchainsA_ep
      chainsB_ep' := hinv.hchainsB_ep
      coins_eq := fun _ c_cka => scheme_send_coins_eq_of_not_sendsIn _ _ _ (s_fig8.st Q) (pub, m_enc)
        c_cka (ec Q) (by rw [hinv.hst_id Q, hinv.htcur Q]; exact hsends_succ)
      spur'_Q := ⟨rk_base, T_base,
        (fun h => by rw [hinw'_eq Q, hinw] at h; cases h),
        (fun _ => by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun _ => ⟨by rw [hroot', hroot], hTcur'⟩,
          v', hvS', by rw [hv'_last, hv_last]⟩),
        (fun wc hwc hsender hle hnot_mem => by
          rw [hs'_ep] at hle ⊢; rw [hmaxActive Q]
          rcases List.mem_cons.mp hwc with rfl | hwc
          · have hsq : Party.senderOf out_fig8.2.1.1 = Q := by
              rw [congrArg Prod.fst hc1]; exact senderOf_eq_of_sendsIn ht_ge1 hsends
            rw [hsq] at hsender; cases Q <;> cases hsender
          · exact hspur_hon wc hwc hsender hle hnot_mem)⟩ }

private theorem sendCore_inWin_true {pq' : PQ} {salt : HKDF.Salt} {pqMsg : List (BitVec 8)}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (hr : 0 < r)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hspqr : P.spqr.send (s.pq Q) rq = some (pq', salt, pqMsg))
    (hnp : P.spqr.sendPanics (s.pq Q) rq = false)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hinw : inReceiveOnlyEpoch s.mir Q = true) :
    let pub := sPub P s s₁ Q salt pqMsg
    let m_enc := sMEnc s_R m₀ chal
    let out_fig8 := (lFig8_25k Dh encPt P ℓ encT idOf lam).send (s_fig8.st Q) (pub, m_enc) (ec Q)
    SendCoreOut P Inv' ℓ Dh encPt encT idOf lam qep q r Q s₁ x₀ s s_fig8 ec epExp pub m_enc
      (P.send (s_R.st Q) m_enc.toList rq) out_fig8 (sSimNext s s₁ Q m₀ chal pq' out_fig8.2) := by
  intro pub m_enc out_fig8
  letI : DecidableEq PQ := Classical.decEq PQ
  set s' := sSimNext s s₁ Q m₀ chal pq' out_fig8.2
  rcases sendsIn_succ_of_inWin_true s.mir Q hinw with ⟨hrecv, hsends_succ⟩
  rcases epMgmt_of_sendsIn_succ_true s.mir 3 qep Q bad hsends_succ hep_mir with
    ⟨hs₁_ep, hs₁_idx, _, _, _, _, hep_le_qep⟩
  have hs'_ep : s'.mir.epoch = s₁.epoch := rfl
  have hs'_idx_Q : s'.mir.idx Q = s₁.idx Q + 1 := by
    change Function.update s₁.idx Q (s₁.idx Q + 1) Q = _; exact Function.update_self _ _ _
  have hs₁_ep_Q : s₁.epoch Q = s.mir.epoch Q + 1 := by rw [hs₁_ep, Function.update_self]
  have hs₁_ep_other : s₁.epoch Q.other = s.mir.epoch Q.other := by
    rw [hs₁_ep, Function.update_of_ne (Party.other_ne Q)]
  have hs₁_idx_Q : s₁.idx Q = 0 := by rw [hs₁_idx, Function.update_self]
  have hs₁_idx_other : s₁.idx Q.other = s.mir.idx Q.other := by
    rw [hs₁_idx, Function.update_of_ne (Party.other_ne Q)]
  have hpn_eq : sPn s s₁ Q = BitVec.ofNat 32 (s.mir.idx Q - 1) := ite_eq_left (by omega)
  rcases hinv.hspur Q with ⟨rk_base, T_base, hinw_t, _, hspur_hon⟩
  rcases hinw_t hinw with ⟨hroot, hγ, hT_ne0, hepExp_ec⟩
  have ht_ge1 : 1 ≤ s₁.epoch Q := by omega
  have hsends_s₁ : Q.sendsIn (s₁.epoch Q) = true := by rw [hs₁_ep_Q]; exact hsends_succ
  rcases lFig8_send_step_inWinC P Inv' Dh encPt encT idOf lam hrt epExp Q (s_fig8.st Q) (s₁.epoch Q) T_base
      (hinv.hst_id Q) (by rw [hinv.htcur Q, hs₁_ep_Q]) ht_ge1 hsends_s₁ hγ pub m_enc (ec Q)
      (by rw [hs₁_ep_Q, hepExp_ec]) s.unackA rfl hspqr with
    ⟨hid', hroot', htcur', hγ', hTcur', hvR', ⟨v', hvS', hv'_last⟩, hc1, hc2, hhon_wc⟩
  have hhon_wc_off : SpqrOffCorrectLocal P.spqr → HonestEntryInv P Dh encT epExp _ :=
    fun hS_off => (lFig8_send_step_inWin P Dh encPt encT idOf lam hrt hS_off epExp Q (s_fig8.st Q)
      (s₁.epoch Q) T_base (hinv.hst_id Q) (by rw [hinv.htcur Q, hs₁_ep_Q]) ht_ge1 hsends_s₁ hγ pub m_enc
      (ec Q) (by rw [hs₁_ep_Q, hepExp_ec]) s.unackA rfl hspqr rfl).2.2.2.2.2.2.2.2.2
  set spkKey := encT (Dh.dh x₀ Dh.base)
  have hsend_ghost := send_withEager_toGhost_eq P Dh encPt encT idOf lam hX hid
    (resolveSim spkKey s) Q (s_fig8.st Q) (hinv.hst_id Q) (hinv.htcur Q).symm
    T_base hγ (by rw [hinv.htcur Q]; exact hrecv) (sPn s s₁ Q) m_enc rq pq' salt pqMsg hspqr hnp
    s'.mir (by rw [hs'_ep, hs₁_ep_Q, hinv.htcur Q]) ((LibsignalSim.toWire out_fig8.2, out_fig8.2) :: s.honest) (ec Q)
  have hst_R_eq : s_R.st Q =
      withEager (toGhost P (resolveSim spkKey s) Q (s_fig8.st Q))
        ((rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (ec Q) T_base)).1
        (some ⟨KeyPair.generate P.C (ec Q),
          ⟨((rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (ec Q) T_base)).2, 0⟩⟩) (sPn s s₁ Q) := by
    rw [hinv.hst_R Q, expectedGhost_of_inWin_true _ _ _ _ _ _ _ _ T_base hinw hγ, hpn_eq]
  have hpub_eq : (⟨sPn s s₁ Q, pqMsg, effectiveHkdfSalt32 salt,
      if Q == Party.A && (resolveSim spkKey s).unackA then P.addrAB else none⟩ : LibsignalMsgPublicPart) = pub := by
    simp [pub, sPub, resolveSim_unackA]
  have hres_s'_eq :
      { (resolveSim spkKey s) with
        mir := s'.mir
        pq := Function.update (resolveSim spkKey s).pq Q pq'
        pn := Function.update (resolveSim spkKey s).pn Q (sPn s s₁ Q)
        honest := (LibsignalSim.toWire out_fig8.2, out_fig8.2) :: s.honest } = resolveSim spkKey s' := by
    simp [s', sSimNext, resolveSim]
  dsimp only at hsend_ghost; rw [← hst_R_eq, hpub_eq, hres_s'_eq] at hsend_ghost
  have hinw'_Q : inReceiveOnlyEpoch s'.mir Q = false := by dsimp [inReceiveOnlyEpoch]; rw [hs'_ep, hsends_s₁]; rfl
  have hinw'_other : inReceiveOnlyEpoch s'.mir Q.other = inReceiveOnlyEpoch s.mir Q.other := by
    dsimp [inReceiveOnlyEpoch]; rw [hs'_ep, hs₁_ep_other]
  have hmaxActive : ∀ R, maxActiveEp s'.mir R = maxActiveEp s.mir R :=
    fun R => maxActiveEp_send_inWin_eq s.mir s'.mir Q R hinw (by rw [hs'_ep, hs₁_ep])
  have hep_Q_le_other := (hinv.hep_adj Q).1 hinw
  exact
    { w_R_eq := congrArg Prod.snd hsend_ghost
      st_R'_eq := congrArg Prod.fst hsend_ghost
      inw'_Q := hinw'_Q
      inw'_other := hinw'_other
      maxActive := hmaxActive
      sends_s₁ := hsends_s₁
      t_ge1 := ht_ge1
      ep_le_qep := by rw [hs₁_ep_Q]; exact hep_le_qep
      s₁_ep_other := hs₁_ep_other
      s₁_idx_other := hs₁_idx_other
      s₁_cases := Or.inr ⟨hs₁_ep_Q, hs₁_idx_Q⟩
      idx_Q_bound := by rw [hs'_idx_Q, hs₁_idx_Q]; have := hinv.hidx_le Q; omega
      ep_mono := party_cases (by rw [hs'_ep, hs₁_ep_Q]; omega) (by rw [hs'_ep, hs₁_ep_other])
      ep_adj' := party_cases
        ⟨(fun h => by rw [hinw'_Q] at h; cases h), (by rw [hs'_ep, hs₁_ep_Q, hs₁_ep_other]; omega)⟩
        (by have hadj := (hinv.hep_adj Q.other).2; rw [Party.other_other] at hadj
            rw [hs'_ep, Party.other_other, hs₁_ep_other, hs₁_ep_Q]; exact ⟨fun _ => hadj, by omega⟩)
      id' := hid'
      tcur' := htcur'
      vR' := hvR'
      c1 := hc1
      c2 := by rw [hc2, hs₁_idx_Q]
      hon_wc := hhon_wc
      hon_wc_off := hhon_wc_off
      chainsA' := by
        rw [hs'_ep]; cases Q with
        | A => rw [hs₁_ep_Q]; exact chainsEpochInvA_send_step hinv.hchainsA hsends_succ
        | B => change s₁.epoch .A = s.mir.epoch .A at hs₁_ep_other; rw [hs₁_ep_other]; exact hinv.hchainsA
      chainsA_ep' := by
        rw [hs'_ep]; cases Q with
        | A =>
          have hmod : (s.mir.epoch .A + 1) % 2 = 1 := by simpa [Party.sendsIn] using hsends_succ
          rw [hs₁_ep_Q, show (s.mir.epoch .A + 1) / 2 = s.mir.epoch .A / 2 by omega]; exact hinv.hchainsA_ep
        | B => change s₁.epoch .A = s.mir.epoch .A at hs₁_ep_other; rw [hs₁_ep_other]; exact hinv.hchainsA_ep
      chainsB_ep' := by
        rw [hs'_ep]; cases Q with
        | A => change s₁.epoch .B = s.mir.epoch .B at hs₁_ep_other; rw [hs₁_ep_other]; exact hinv.hchainsB_ep
        | B =>
          have hmod : (s.mir.epoch .B + 1) % 2 = 0 := by simpa [Party.sendsIn] using hsends_succ
          rw [hs₁_ep_Q, show (s.mir.epoch .B + 1 + 1) / 2 = (s.mir.epoch .B + 1) / 2 by omega]
          exact hinv.hchainsB_ep
      coins_eq := fun h => by rw [hinw] at h; cases h
      spur'_Q := ⟨rk_base, T_base,
        (fun h => by rw [hinw'_Q] at h; cases h),
        (fun _ => by rw [hs'_ep, hs'_idx_Q]; exact ⟨hγ', fun _ => ⟨by rw [hroot', hroot], hTcur'⟩,
          v', hvS', by rw [hv'_last, hs₁_idx_Q]⟩),
        (fun wc hwc hsender hle hnot_mem => by
          rw [hs'_ep] at hle ⊢; rw [hmaxActive Q]
          rcases List.mem_cons.mp hwc with rfl | hwc
          · have hsq : Party.senderOf out_fig8.2.1.1 = Q := by
              rw [congrArg Prod.fst hc1]; exact senderOf_eq_of_sendsIn ht_ge1 hsends_s₁
            rw [hsq] at hsender; cases Q <;> cases hsender
          · have hwc_sends := (hinv.hhon wc hwc).2.2.1; rw [hsender] at hwc_sends
            have hne : wc.2.1.1 ≠ s₁.epoch Q := fun heq => by
              rw [heq, sendsIn_other_false_of_sendsIn hsends_s₁] at hwc_sends; cases hwc_sends
            rcases hspur_hon wc hwc hsender (by omega) hnot_mem with ⟨_, hbad⟩
            exact ⟨by omega, hbad⟩)⟩ }

private theorem send_build_simInvC_and_uniq
    {s_R₁ : GhostGS PQ ℓ} {s_fig8₁ : Fig8GS Pt ℓ}
    {pq' : PQ} {pub : LibsignalMsgPublicPart} {m_enc : Plain ℓ}
    {out_R : GhostState PQ × List (BitVec 8)} {out_fig8 : Fig8St Pt × Fig8C Pt}
    (hr : 0 < r)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hep_fig8 : s_fig8.epMgmt 3 (qep + 1) Q bad = some s_fig8₁)
    (hst_R₁ : s_R₁.st = s_R.st) (hst_fig8₁ : s_fig8₁.st = s_fig8.st)
    (hmeta₁ : SameMeta s_R₁ { s with mir := s₁ } s_fig8₁)
    (hpq'_inv : ∀ R, Inv' (Function.update s.pq Q pq' R))
    (hc : SendCoreOut P Inv' ℓ Dh encPt encT idOf lam qep q r Q s₁ x₀ s s_fig8 ec epExp pub m_enc
      out_R out_fig8 (sSimNext s s₁ Q m₀ chal pq' out_fig8.2)) :
    let s_R' := s_R₁.record 3 Q out_R.1 ⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, out_R.2⟩ chal.isSome
    let s_fig8' := s_fig8₁.record 3 Q out_fig8.1
      ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, m_enc), out_fig8.2⟩ chal.isSome
    let s' := sSimNext s s₁ Q m₀ chal pq' out_fig8.2
    SimInvC P Inv' ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' (sEcNext s Q ec) winBefore epExp ∧
    (PosUniq s → HonestIdxLe s → PosUniq s' ∧ HonestIdxLe s') := by
  intro s_R' s_fig8' s'
  set w := LibsignalSim.toWire out_fig8.2; set ec' := sEcNext s Q ec
  have hs'_ep : s'.mir.epoch = s₁.epoch := rfl
  have hs'_idx_Q : s'.mir.idx Q = s₁.idx Q + 1 := by
    change Function.update s₁.idx Q (s₁.idx Q + 1) Q = _; exact Function.update_self _ _ _
  have hc1_ep : out_fig8.2.1.1 = s₁.epoch Q := congrArg Prod.fst hc.c1
  have hsender_Q : Party.senderOf out_fig8.2.1.1 = Q := by
    rw [hc1_ep]; exact senderOf_eq_of_sendsIn hc.t_ge1 hc.sends_s₁
  have hst_R'_other : s_R'.st Q.other = s_R.st Q.other := by
    change Function.update s_R₁.st Q out_R.1 Q.other = _; rw [Function.update_of_ne (Party.other_ne Q), hst_R₁]
  have hst_f'_self : s_fig8'.st Q = out_fig8.1 := by
    change Function.update s_fig8₁.st Q out_fig8.1 Q = _; exact Function.update_self _ _ _
  have hst_f'_other : s_fig8'.st Q.other = s_fig8.st Q.other := by
    change Function.update s_fig8₁.st Q out_fig8.1 Q.other = _; rw [Function.update_of_ne (Party.other_ne Q), hst_fig8₁]
  have hec'_other : ec' Q.other = ec Q.other := by
    dsimp [ec', sEcNext]; split <;> simp [Function.update_of_ne (Party.other_ne Q)]
  have hidx'_other : s'.mir.idx Q.other = s.mir.idx Q.other := by
    change Function.update s₁.idx Q (s₁.idx Q + 1) Q.other = _; rw [Function.update_of_ne (Party.other_ne Q), hc.s₁_idx_other]
  have hmeta' : SameMeta s_R' s' s_fig8' := by
    have hrec_eq : (⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, out_R.2⟩ : SM.Record (Plain ℓ) (List (BitVec 8))) =
        ⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, w⟩ := by simp [hc.w_R_eq, w]
    have hs'_eq : s' = {
        mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩ chal.isSome
        pq := Function.update s.pq Q pq'
        pn := Function.update s.pn Q (sPn s s₁ Q)
        unackA := s.unackA
        honest := (w, out_fig8.2) :: s.honest
        chains := s.chains
        amb := s.amb
        stopped := false } := by simp [s', sSimNext, w, hinv.hmeta.hstop]
    change SameMeta (s_R₁.record 3 Q out_R.1 _ chal.isSome) s' (s_fig8₁.record 3 Q out_fig8.1 _ chal.isSome)
    rw [hrec_eq, hs'_eq]
    exact hmeta₁.record_preserves Q out_R.1 out_fig8.1 m_enc m₀ (pub, m_enc) out_fig8.2 chal.isSome
      (Function.update s.pq Q pq') (Function.update s.pn Q (sPn s s₁ Q)) s.unackA
      ((w, out_fig8.2) :: s.honest) s.chains s.amb
  have hec' : ValidEagerCoins s'.mir ec' := by
    dsimp only [ec', sEcNext]; cases hinw : inReceiveOnlyEpoch s.mir Q with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact party_cases
        (fun hR => by rw [hc.inw'_Q] at hR; exact hinv.hec Q (hinw ▸ hR))
        (fun hR => by rw [hc.inw'_other] at hR; exact hinv.hec Q.other hR)
    | true =>
      rw [ite_eq_left rfl]
      exact (updateAllEagerCoins_send_inWin Q s.mir s'.mir ec hinw hc.inw'_Q hc.inw'_other hinv.hec).2
  refine ⟨
    { hinv with
      hmeta := hmeta'
      hcomp := comp_healedBy_false_record s₁ 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩ chal.isSome rfl
        (comp_healedBy_false_epMgmt hinv.hcomp hep_mir)
      hec := hec'
      hamb := by have := hinv.hamb; dsimp [s', sSimNext]; omega
      hamb_strict := by
        rintro (hA | hB)
        · by_cases hpos : 0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B
          · have := hinv.hamb_strict hpos; dsimp [s', sSimNext]; omega
          · have := hinv.hamb; dsimp [s', sSimNext]; omega
        · have := hinv.hamb; dsimp [s', sSimNext]; omega
      hidx_le := party_cases hc.idx_Q_bound (by rw [hidx'_other]; have := hinv.hidx_le Q.other; omega)
      hhon_len := by change (s.honest.length + 1) + (r - 1) ≤ q; have := hinv.hhon_len; omega
      hep_le := party_cases hc.ep_le_qep
        (by change s₁.epoch Q.other ≤ qep; rw [hc.s₁_ep_other]; exact hinv.hep_le Q.other)
      hep_adj := hc.ep_adj'
      hst_R := party_cases
        (by have hself : s_R'.st Q = out_R.1 := by
              change Function.update s_R₁.st Q out_R.1 Q = _; exact Function.update_self _ _ _
            rw [hself, hst_f'_self, expectedGhost_of_inWin_false _ _ _ _ _ _ _ _ hc.inw'_Q, hc.st_R'_eq])
        (by rw [hst_R'_other, hst_f'_other, hec'_other, hinv.hst_R Q.other]
            exact (expectedGhost_congr P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' s Q.other (s_fig8.st Q.other)
              (ec Q.other) (Function.update_of_ne (Party.other_ne Q) _ s.pn) rfl (fun _ => rfl)
              (Function.update_of_ne (Party.other_ne Q) pq' s.pq) hc.s₁_ep_other hidx'_other).symm)
      hst_id := party_cases (by rw [hst_f'_self, hc.id']) (by rw [hst_f'_other]; exact hinv.hst_id Q.other)
      htcur := party_cases (by change (s_fig8'.st Q).tcur = s₁.epoch Q; rw [hst_f'_self, hc.tcur'])
        (by change (s_fig8'.st Q.other).tcur = s₁.epoch Q.other
            rw [hst_f'_other, hc.s₁_ep_other]; exact hinv.htcur Q.other)
      hspur := party_cases (by rw [hst_f'_self]; exact hc.spur'_Q)
        (by rcases hinv.hspur Q.other with ⟨rk_base, T_base, hinw_t, hinw_f, hspur_hon⟩
            refine ⟨rk_base, T_base, ?_, ?_, fun wc hwc hsender hle hnot_mem => ?_⟩
            · rw [hc.inw'_other, hst_f'_other, hs'_ep, hc.s₁_ep_other, hec'_other]; exact hinw_t
            · rw [hc.inw'_other, hst_f'_other, hs'_ep, hc.s₁_ep_other, hidx'_other]; exact hinw_f
            · rw [hs'_ep, hc.s₁_ep_other] at hle ⊢; rw [hc.maxActive Q.other]
              rcases List.mem_cons.mp hwc with rfl | hwc
              · exfalso; rw [hc1_ep] at hle hnot_mem
                have hadj_O := (hc.ep_adj' Q.other).2; rw [hs'_ep, Party.other_other, hc.s₁_ep_other] at hadj_O
                exact hnot_mem (mem_chains_epoch_of_adj Q.other (s.mir.epoch Q.other) (s₁.epoch Q)
                  (s.chains Q.other) (fun hA => by rw [hA]; exact hinv.hchainsA_ep)
                  (fun hB => by rw [hB]; exact hinv.hchainsB_ep)
                  hc.t_ge1 hle hadj_O (sendsIn_other_false_of_sendsIn hc.sends_s₁))
              · exact hspur_hon wc hwc hsender hle hnot_mem)
      hchainsA := hc.chainsA'
      hchainsA_ep := hc.chainsA_ep'
      hchainsB_ep := hc.chainsB_ep'
      hchains_sync := fun R g hg => by
        rcases hinv.hchains_sync R g hg with ⟨hgep, hgsend, hgkey, v, hvR, hsync⟩
        have hvR_eq : (s_fig8'.st R).vR = (s_fig8.st R).vR :=
          party_cases (P := fun R => (s_fig8'.st R).vR = (s_fig8.st R).vR)
            (by rw [hst_f'_self, hc.vR']) (by rw [hst_f'_other]) R
        exact ⟨Nat.le_trans hgep (hc.ep_mono R), hgsend, hgkey, v, hvR_eq ▸ hvR, hsync⟩
      hhon := fun wc hwc => by
        rw [hc.maxActive .A, hc.maxActive .B]
        rcases List.mem_cons.mp hwc with rfl | hwc
        · have hle_self : s₁.epoch Q ≤ maxActiveEp s.mir Q := by
            rw [← hc.maxActive Q]; dsimp [maxActiveEp, s', sSimNext, SM.GameState.record]; split <;> omega
          have hle_max : s₁.epoch Q ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) := by
            cases Q with
            | A => exact Nat.le_trans hle_self (Nat.le_max_left _ _)
            | B => exact Nat.le_trans hle_self (Nat.le_max_right _ _)
          exact ⟨hc.hon_wc, hc1_ep ▸ hle_max, by rw [hsender_Q, hc1_ep]; exact hc.sends_s₁,
            by rw [hsender_Q, hc1_ep]; exact le_rfl⟩
        · rcases hinv.hhon wc hwc with ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, h3, Nat.le_trans h4 (hc.ep_mono (Party.senderOf wc.2.1.1))⟩
      htrans_hon := fun rec_f hrec => by
        have htrans_eq : s_fig8'.trans =
            ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, m_enc), out_fig8.2⟩ :: s_fig8.trans := by
          change _ :: s_fig8₁.trans = _; rw [epMgmt_trans_eq hep_fig8]
        rw [htrans_eq] at hrec
        rcases List.mem_cons.mp hrec with rfl | hrec
        · exact ⟨List.mem_cons_self, hsender_Q.symm,
            by change s_fig8₁.epoch Q = out_fig8.2.1.1; rw [hmeta₁.hepoch_fig8, hc1_ep],
            by change s_fig8₁.idx Q + 1 = out_fig8.2.2.1; rw [hmeta₁.hidx_fig8, hc.c2]⟩
        · rcases hinv.htrans_hon rec_f hrec with ⟨h1, h2, h3, h4⟩
          exact ⟨List.mem_cons_of_mem _ h1, h2, h3, h4⟩
      hcoll := fun t₁ t₂ h₁ h₂ hdh => by
        rw [hc.maxActive .A, hc.maxActive .B] at h₁ h₂; exact hinv.hcoll t₁ t₂ h₁ h₂ hdh
      hcorrB0 := by dsimp only [s', sSimNext]; exact hcorrB0_epMgmt_record hep_mir hinv.hcorrB0
      hpqInv := hpq'_inv },
    fun huniq hidx => by
      have hold_bound : ∀ wc ∈ s.honest, wc.2.1.1 = s₁.epoch Q → wc.2.2.1 ≤ s₁.idx Q := fun wc hwc heq_ep => by
        have hle_old := (hinv.hhon wc hwc).2.2.2
        have hsend_wc : Party.senderOf wc.2.1.1 = Q := by rw [heq_ep, ← hc1_ep, hsender_Q]
        rw [hsend_wc, heq_ep] at hle_old
        rcases hc.s₁_cases with ⟨hep_eq, hidx_eq⟩ | ⟨hep_succ, _⟩
        · rw [hidx_eq]; have h := hidx wc hwc (by rw [hsend_wc, heq_ep, hep_eq]); rwa [hsend_wc] at h
        · omega
      refine ⟨fun wc₁ h₁ wc₂ h₂ ht hi => ?_, fun wc hwc ht => ?_⟩
      · rcases List.mem_cons.mp h₁ with rfl | h₁ <;> rcases List.mem_cons.mp h₂ with rfl | h₂
        · rfl
        · exfalso; have := hold_bound wc₂ h₂ (by rw [← ht, hc1_ep]); dsimp only at hi; rw [hc.c2] at hi; omega
        · exfalso; have := hold_bound wc₁ h₁ (by rw [ht, hc1_ep]); dsimp only at hi; rw [hc.c2] at hi; omega
        · exact huniq wc₁ h₁ wc₂ h₂ ht hi
      · rcases List.mem_cons.mp hwc with rfl | hwc
        · dsimp only; rw [hsender_Q, hs'_idx_Q, hc.c2]
        · by_cases hRQ : Party.senderOf wc.2.1.1 = Q
          · rw [hRQ] at ht ⊢; rw [hs'_ep] at ht; have := hold_bound wc hwc ht; rw [hs'_idx_Q]; omega
          · have hRO := eq_other_of_ne hRQ
            rw [hRO] at ht ⊢; rw [hs'_ep, hc.s₁_ep_other] at ht; rw [hidx'_other]
            have h := hidx wc hwc (by rwa [hRO]); rwa [hRO] at h⟩

end PrivateSend

theorem simSendStep_preserves_simInvC_core
    (P : Params PQ PQC) (Inv Inv' : PQ → Prop) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hrt : RoundTrip.RtHyp P ℓ)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : MirGS ℓ) (rq : PQC) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hspqr_tot : (P.spqr.send (s.pq Q) rq).isSome)
    (hnp : P.spqr.sendPanics (s.pq Q) rq = false)
    (hpq'_inv : ∀ pq' salt pqMsg, P.spqr.send (s.pq Q) rq = some (pq', salt, pqMsg) →
      ∀ R, Inv' (Function.update s.pq Q pq' R))
    (hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q = true)
    (hep_mir : s.mir.epMgmt 3 qep Q bad = some s₁)
    (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true) :
    let fR := chal.elim
      (transmitPure (sessSch P ℓ encPt lam).sendPart 3 qep Q m₀ rq bad s_R)
      (fun m₁ => challPure (sessSch P ℓ encPt lam).sendPart 3 qep SM.Config.h1 Q m₀ m₁ rq bad s_R)
    let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq (ec Q) (s, s_fig8)
    let ec' := if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec
    fR.1 = res.1 ∧
    res.2.1.amb = s.amb ∧
    remWin qep res.2.1.mir ≤ remWin qep s.mir ∧
    (inReceiveOnlyEpoch s.mir Q = true → updateAllEagerCoins s.mir res.2.1.mir (· == Q) ec = pure ec') ∧
    (inReceiveOnlyEpoch s.mir Q = false →
      updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec = pure ec' ∧
      ∀ (c_cka : BitVec 256), simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (s, s_fig8) = res) ∧
    SimInvC P Inv' ℓ Dh encPt encT qep q (r - 1) x₀ fR.2 res.2.1 res.2.2 ec' winBefore epExp ∧
    (PosUniq s → HonestIdxLe s → PosUniq res.2.1 ∧ HonestIdxLe res.2.1) ∧
    (SpqrOffCorrectLocal P.spqr →
      (∀ wc ∈ s.honest, HonestEntryInv P Dh encT epExp wc) →
      ∀ wc ∈ res.2.1.honest, HonestEntryInv P Dh encT epExp wc) ∧
    (∃ (pub : LibsignalMsgPublicPart) (m_enc : Plain ℓ) (w : List (BitVec 8)),
      let c := ((lFig8_25k Dh encPt P ℓ encT idOf lam).send (s_fig8.st Q) (pub, m_enc) (ec Q)).2
      res.1 = some w ∧
      res.2.1.honest = (w, c) :: s.honest ∧
      res.2.2.st = Function.update s_fig8.st Q
        ((lFig8_25k Dh encPt P ℓ encT idOf lam).send (s_fig8.st Q) (pub, m_enc) (ec Q)).1 ∧
      RoundTrip.SentPq P pub.pqmsg ∧
      RoundTrip.SentAddrs P pub.addrs) := by
  intro fR res ec'
  rcases hinv.hmeta.epMgmt_some Q qep bad hep_mir with
    ⟨s_R₁, s_fig8₁, hep_R, hep_fig8, hst_R₁, hst_fig8₁, hmeta₁⟩
  rcases Option.isSome_iff_exists.mp hspqr_tot with ⟨⟨pq', salt, pqMsg⟩, hspqr⟩
  set pub := sPub P s s₁ Q salt pqMsg
  have hmk : LibsignalSim.mkPub (P := P) s Q rq (sPn s s₁ Q) = some (pq', pub) := by
    simp [LibsignalSim.mkPub, hspqr, pub, sPub]
  set m_enc := sMEnc s_R m₀ chal
  set sm := lFig8_25k Dh encPt P ℓ encT idOf lam
  set out_fig8 := sm.send (s_fig8.st Q) (pub, m_enc) (ec Q)
  set w := LibsignalSim.toWire out_fig8.2
  set out_R := P.send (s_R.st Q) m_enc.toList rq
  set s_R' := s_R₁.record 3 Q out_R.1 ⟨⟨Q, s_R₁.epoch Q, s_R₁.idx Q + 1⟩, m_enc, out_R.2⟩ chal.isSome
  set s_fig8' := s_fig8₁.record 3 Q out_fig8.1
    ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, m_enc), out_fig8.2⟩ chal.isSome
  set s' := sSimNext s s₁ Q m₀ chal pq' out_fig8.2
  have hfR_eq : fR = (some out_R.2, s_R') := by
    dsimp only [fR, s_R', out_R, m_enc, sMEnc]
    cases hchal : chal with
    | none => unfold transmitPure; rw [hep_R]; dsimp only [Option.elim, Option.isSome]; rw [hst_R₁]; rfl
    | some m₁ =>
      have hcond_R : (!s_R₁.safeCh 3 Q || !(SM.Config.h1 (Msg := Plain ℓ)).challAllowedIn (s_R₁.epoch Q)) = false := by
        rw [hmeta₁.safeCh_R 3 Q, hsafeCh (by simp [hchal])]; rfl
      dsimp only [Option.elim, Option.isSome]; unfold challPure; rw [hep_R]; dsimp only
      rw [hcond_R, ite_eq_right Bool.false_ne_true, hst_R₁]; rfl
  have hres_c : ∀ c_cka,
      simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (s, s_fig8) =
      let out := sm.send (s_fig8.st Q) (pub, m_enc) c_cka
      (some (LibsignalSim.toWire out.2), (sSimNext s s₁ Q m₀ chal pq' out.2,
        s_fig8₁.record 3 Q out.1 ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, m_enc), out.2⟩ chal.isSome)) := by
    intro c_cka; unfold simSendStep; dsimp only
    change (match LibsignalSim.mkPub (P := P) s Q rq (sPn s s₁ Q) with | none => _ | some (pq', pub) => _) = _
    rw [hmk]; dsimp only [m_enc, sMEnc]
    cases hchal : chal with
    | none => unfold transmitPure; rw [hep_fig8]; dsimp only [Option.elim, Option.isSome, sSimNext]; rw [hst_fig8₁]
    | some m₁ =>
      have hcond_f : (!s_fig8₁.safeCh 3 Q ||
          !(SM.Config.h1 (Msg := LibsignalMsgPublicPart × Plain ℓ)).challAllowedIn (s_fig8₁.epoch Q)) = false := by
        rw [hmeta₁.safeCh_fig8 3 Q, hsafeCh (by simp [hchal])]; rfl
      have hmb : (if s_fig8.b = true then (pub, m₁) else (pub, m₀)) =
          (pub, if s_R.b = true then m₁ else m₀) := by rw [← hinv.hmeta.hb]; cases s_R.b <;> rfl
      have hz_eq : challPure sm 3 (qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) c_cka bad s_fig8 =
          let out := sm.send (s_fig8.st Q) (pub, if s_R.b = true then m₁ else m₀) c_cka
          (some out.2, s_fig8₁.record 3 Q out.1
            ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, (pub, if s_R.b = true then m₁ else m₀), out.2⟩ true) := by
        unfold challPure; rw [hep_fig8]; dsimp only
        rw [hcond_f, ite_eq_right Bool.false_ne_true, hst_fig8₁]
        change (let m := if s_fig8.b = true then (pub, m₁) else (pub, m₀);
          let out := sm.send (s_fig8.st Q) m c_cka;
          (some out.2, s_fig8₁.record 3 Q out.1 ⟨⟨Q, s_fig8₁.epoch Q, s_fig8₁.idx Q + 1⟩, m, out.2⟩ true)) = _
        rw [hmb]
      dsimp only [Option.elim, Option.isSome, sSimNext]; rw [hz_eq]
  have hres_eq : res = (some w, (s', s_fig8')) := hres_c (ec Q)
  have hc : SendCoreOut P Inv' ℓ Dh encPt encT idOf lam qep q r Q s₁ x₀ s s_fig8 ec epExp pub m_enc
      out_R out_fig8 s' := by
    cases hinw : inReceiveOnlyEpoch s.mir Q with
    | false => exact sendCore_inWin_false (chal := chal) hX hrt hid hq32 hr hinv hspqr hnp hnoBob_mir hep_mir hinw
    | true => exact sendCore_inWin_true (chal := chal) hX hrt hid hr hinv hspqr hnp hep_mir hinw
  have hrem : remWin qep s'.mir ≤ remWin qep s.mir := by
    dsimp [remWin, s', sSimNext]; rw [winCount_record_eq, winCount_epMgmt_eq hep_mir]
  have hupd_true : inReceiveOnlyEpoch s.mir Q = true →
      updateAllEagerCoins s.mir s'.mir (· == Q) ec = pure ec' := fun hinw => by
    dsimp only [ec']; rw [hinw, ite_eq_left rfl]
    exact (updateAllEagerCoins_send_inWin Q s.mir s'.mir ec hinw hc.inw'_Q hc.inw'_other hinv.hec).1
  have hupd_false : inReceiveOnlyEpoch s.mir Q = false →
      updateAllEagerCoins s.mir s'.mir (fun _ => false) ec = pure ec' ∧
      ∀ c_cka, simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal bad s₁ rq c_cka (s, s_fig8) = res := fun hinw => by
    dsimp only [ec']; rw [hinw, ite_eq_right Bool.false_ne_true]
    have hA : inReceiveOnlyEpoch s'.mir .A = inReceiveOnlyEpoch s.mir .A := by
      cases Q with | A => rw [hc.inw'_Q, hinw] | B => exact hc.inw'_other
    have hB : inReceiveOnlyEpoch s'.mir .B = inReceiveOnlyEpoch s.mir .B := by
      cases Q with | A => exact hc.inw'_other | B => rw [hc.inw'_Q, hinw]
    refine ⟨updateAllEagerCoins_same_inWin s.mir s'.mir ec hA hB hinv.hec, fun c_cka => ?_⟩
    rw [hres_c c_cka]; dsimp only; rw [hc.coins_eq hinw c_cka, hres_eq]
  have hres1 : res.1 = some w := congrArg Prod.fst hres_eq
  have hres21 : res.2.1 = s' := congrArg (fun x => x.2.1) hres_eq
  have hres22 : res.2.2 = s_fig8' := congrArg (fun x => x.2.2) hres_eq
  have hfR2 : fR.2 = s_R' := congrArg Prod.snd hfR_eq
  refine ⟨by rw [congrArg Prod.fst hfR_eq, hres1, hc.w_R_eq], by rw [hres21],
    by rw [hres21]; exact hrem, by rw [hres21]; exact hupd_true, by rw [hres21]; exact hupd_false, ?_⟩
  rw [hfR2, hres21, hres22]
  rcases send_build_simInvC_and_uniq (chal := chal) hr hinv hep_mir hep_fig8 hst_R₁ hst_fig8₁ hmeta₁
      (hpq'_inv pq' salt pqMsg hspqr) hc with ⟨hsimC, huniq⟩
  exact ⟨hsimC, huniq,
    fun hS_off hold wc hwc => by
      rcases List.mem_cons.mp hwc with rfl | hwc
      · exact hc.hon_wc_off hS_off
      · exact hold wc hwc,
    ⟨pub, m_enc, w, hres1, rfl, funext fun R => by
      change Function.update s_fig8₁.st Q out_fig8.1 R = Function.update s_fig8.st Q out_fig8.1 R
      by_cases hRQ : R = Q
      · subst hRQ; simp
      · simp [Function.update_of_ne hRQ, hst_fig8₁],
      Or.inr ⟨_, _, _, _, hspqr⟩, sentAddrs_send P Q s.unackA⟩⟩

abbrev sendPureR (P : Params PQ PQC) (ℓ : ℕ) (encPt : Pt → List (BitVec 8)) (lam : Pt)
    (qep : ℕ) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rq : PQC) (bad : Bool)
    (s_R : GhostGS PQ ℓ) : Option (List (BitVec 8)) × GhostGS PQ ℓ :=
  chal.elim (transmitPure (sessSch P ℓ encPt lam).sendPart 3 qep Q m₀ rq bad s_R)
    (fun m₁ => challPure (sessSch P ℓ encPt lam).sendPart 3 qep SM.Config.h1 Q m₀ m₁ rq bad s_R)

abbrev stepR_send (P : Params PQ PQC) (ℓ : ℕ) (encPt : Pt → List (BitVec 8)) (lam : Pt)
    (qep : ℕ) (cfg : ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option PQC)
    (s_R : GhostGS PQ ℓ) : ProbComp (Option (List (BitVec 8)) × GhostGS PQ ℓ) :=
  chal.elim (stepR (sessSch P ℓ encPt lam) 3 qep cfg (.inl (.inl (.inl (.inl (Q, m₀, rc))))) s_R)
    (fun m₁ => stepR (sessSch P ℓ encPt lam) 3 qep cfg (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) s_R)

abbrev stepSim_send (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option PQC)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) :
    ProbComp (Option (List (BitVec 8)) × (SimState PQ Pt ℓ × Fig8GS Pt ℓ)) :=
  chal.elim (stepSim P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inl (.inl (Q, m₀, rc))))) st)
    (fun m₁ => stepSim P ℓ Dh encPt encT decT idOf lam qep k (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) st)

abbrev stepSimEager_send (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option PQC)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) (ec : Party → BitVec 256) :
    ProbComp (Option (List (BitVec 8)) × ((SimState PQ Pt ℓ × Fig8GS Pt ℓ) × (Party → BitVec 256))) :=
  chal.elim (stepSimEagerTransmit P ℓ Dh encPt encT decT idOf lam qep k Q m₀ rc st ec)
    (fun m₁ => stepSimEagerChall P ℓ Dh encPt encT decT idOf lam qep k Q m₀ m₁ rc st ec)

theorem stepR_send_D0_eq
    {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {lam : Pt} {qep q r : ℕ} {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {rc : Option PQC}
    {x₀ : BitVec 256} {s_R : GhostGS PQ ℓ} {s : SimState PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp) :
    stepR_send P ℓ encPt lam qep (cfgD0 P decT encT) Q m₀ chal rc s_R =
      stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R := by
  cases chal with
  | none =>
    exact stepR_D0_eq_of_simInvC P Inv ℓ Dh encPt encT decT lam qep q r x₀
      (.inl (.inl (.inl (.inl (Q, m₀, rc))))) s_R s s_fig8 ec winBefore epExp hinv (by intro _ h; nomatch h)
  | some m₁ =>
    exact stepR_D0_eq_of_simInvC P Inv ℓ Dh encPt encT decT lam qep q r x₀
      (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) s_R s s_fig8 ec winBefore epExp hinv (by intro _ h; nomatch h)

theorem send_step_dispatch {Goal : Prop}
    {P : Params PQ PQC} {Inv : PQ → Prop} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {idOf : Party → IdentityKey} {lam : Pt} {qep q r : ℕ}
    {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {rc : Option PQC}
    {x₀ : BitVec 256} {s_R : GhostGS PQ ℓ} {s : SimState PQ Pt ℓ} {s_fig8 : Fig8GS Pt ℓ}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hstepSim_eq : ∀ k, stepSim_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) =
      if s.stopped || s.mir.win || !(SM.noBobSendInEpoch0 s.mir Q) then pure (none, (s, s_fig8))
      else match s.mir.epMgmt 3 qep Q rc.isSome with
      | none => pure (none, (s, s_fig8))
      | some s₁ =>
        if chal.isSome && !(s₁.safeCh 3 Q) then pure (none, (s, s_fig8))
        else samCoin rc >>= fun rq => unif256 >>= fun c_cka =>
          pure (simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq c_cka (s, s_fig8)))
    (hPure :
      stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R = pure (none, s_R) →
      (∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
        pure (none, ((s, s_fig8), ec))) → Goal)
    (hConstR :
      stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R =
        (samCoin rc >>= fun _ => pure (none, s_R)) →
      (∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
        pure (none, ((s, s_fig8), ec))) → Goal)
    (hRun : ∀ s₁,
      SM.noBobSendInEpoch0 s.mir Q = true →
      s.mir.epMgmt 3 qep Q rc.isSome = some s₁ →
      (chal.isSome = true → s₁.safeCh 3 Q = true) →
      stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R =
        (samCoin rc >>= fun rq => pure (sendPureR P ℓ encPt lam qep Q m₀ chal rq rc.isSome s_R)) →
      (inReceiveOnlyEpoch s.mir Q = true →
        (∀ rq, let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
          updateAllEagerCoins s.mir res.2.1.mir (· == Q) ec = pure (Function.update ec Q 0)) →
        ∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
          samCoin rc >>= fun rq =>
            let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
            pure (res.1, (res.2, Function.update ec Q 0))) →
      (inReceiveOnlyEpoch s.mir Q = false →
        (∀ rq, let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
          updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec = pure ec ∧
          ∀ c_cka, simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq c_cka (s, s_fig8) = res) →
        ∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
          samCoin rc >>= fun rq => unif256 >>= fun _ =>
            let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
            pure (res.1, (res.2, ec))) →
      Goal) : Goal := by
  have hwin_R := hinv.hmeta.hwin_R; have hwin_mir := hinv.hmeta.hwin_mir
  have hwin_fig8 := hinv.hmeta.hwin_fig8; have hstop := hinv.hmeta.hstop
  have hnoBob_R := hinv.hmeta.noBobEpoch0_R Q
  have hstepR_base : stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R =
      if (!(SM.noBobSendInEpoch0 s.mir Q)) = true then pure (none, s_R)
      else samCoin rc >>= fun rq => pure (sendPureR P ℓ encPt lam qep Q m₀ chal rq rc.isSome s_R) := by
    cases chal with
    | none =>
      change stepR _ 3 qep _ (.inl (.inl (.inl (.inl (Q, m₀, rc))))) s_R = _
      rw [stepR_transmit_eq]
      change (if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure (none, s_R) else _) = _
      rw [hnoBob_R, hwin_R, Bool.or_false, samIfNec_bind_eq]; rfl
    | some m₁ =>
      change stepR _ 3 qep _ (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) s_R = _
      rw [stepR_chall_eq]
      change (if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure (none, s_R) else _) = _
      rw [hnoBob_R, hwin_R, Bool.or_false, samIfNec_bind_eq]; rfl
  have heager_none : ∀ k,
      stepSim_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) = pure (none, (s, s_fig8)) →
      ((!(SM.noBobSendInEpoch0 s.mir Q)) = true ∨ s.mir.epMgmt 3 qep Q rc.isSome = none ∨
        ∃ m₁ s₁, chal = some m₁ ∧ s.mir.epMgmt 3 qep Q rc.isSome = some s₁ ∧ (!(s₁.safeCh 3 Q)) = true) →
      stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
        pure (none, ((s, s_fig8), ec)) := fun k hsim hexit => by
    have htail : stepSim_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) >>= (fun res =>
        updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec >>= fun ec' => pure (res.1, (res.2, ec'))) =
        pure (none, ((s, s_fig8), ec)) := by
      rw [hsim, pure_bind, updateAllEagerCoins_self_unused s.mir ec hinv.hec, pure_bind]
    cases chal with
    | none =>
      dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerTransmit; dsimp only
      rcases hexit with hg | hnone | ⟨_, _, h, _⟩
      · rw [hg, Bool.or_true, Bool.not_true, Bool.and_false, ite_eq_right Bool.false_ne_true]; exact htail
      · split
        · rw [hnone]; exact htail
        · exact htail
      · cases h
    | some m₁ =>
      dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerChall; dsimp only
      rcases hexit with hg | hnone | ⟨_, s₁, _, hep, hsafe⟩
      · rw [hg, Bool.or_true, Bool.not_true, Bool.and_false, ite_eq_right Bool.false_ne_true]; exact htail
      · split
        · rw [hnone]; exact htail
        · exact htail
      · split
        · rw [hep]; dsimp only; rw [hsafe, ite_eq_left rfl]; exact htail
        · exact htail
  by_cases hguard : (!(SM.noBobSendInEpoch0 s.mir Q)) = true
  · exact hPure (by rw [hstepR_base, hguard, ite_eq_left rfl]) fun k => heager_none k
      (by rw [hstepSim_eq, hstop, hwin_mir, hguard, Bool.false_or, Bool.false_or, ite_eq_left rfl]) (Or.inl hguard)
  · have hguard_f : (!(SM.noBobSendInEpoch0 s.mir Q)) = false := Bool.eq_false_iff.mpr hguard
    have hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q = true := by
      revert hguard_f; cases SM.noBobSendInEpoch0 s.mir Q <;> simp
    have hstepR_run : stepR_send P ℓ encPt lam qep (cfgR1 P decT encT) Q m₀ chal rc s_R =
        (samCoin rc >>= fun rq => pure (sendPureR P ℓ encPt lam qep Q m₀ chal rq rc.isSome s_R)) := by
      rw [hstepR_base, hguard_f, ite_eq_right Bool.false_ne_true]
    cases hep_mir : s.mir.epMgmt 3 qep Q rc.isSome with
    | none =>
      refine hConstR ?_ fun k => heager_none k
        (by rw [hstepSim_eq, hstop, hwin_mir, hguard_f, Bool.false_or, Bool.false_or,
                ite_eq_right Bool.false_ne_true, hep_mir]) (Or.inr (Or.inl hep_mir))
      rw [hstepR_run]; congr 1; funext rq
      cases chal <;> simp [sendPureR, transmitPure, challPure, hinv.hmeta.epMgmt_none Q qep rc.isSome hep_mir]
    | some s₁ =>
      by_cases hsafe_fail : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp only [Bool.and_eq_true] at hsafe_fail
        rcases Option.isSome_iff_exists.mp hsafe_fail.1 with ⟨m₁, rfl⟩
        rcases hinv.hmeta.epMgmt_some Q qep rc.isSome hep_mir with ⟨s_R₁, _, hep_R, _, _, _, hmeta₁⟩
        refine hConstR ?_ fun k => heager_none k
          (by rw [hstepSim_eq, hstop, hwin_mir, hguard_f, Bool.false_or, Bool.false_or,
                  ite_eq_right Bool.false_ne_true, hep_mir]; dsimp only
              rw [hsafe_fail.1, hsafe_fail.2, Bool.true_and, ite_eq_left rfl])
          (Or.inr (Or.inr ⟨m₁, s₁, rfl, hep_mir, hsafe_fail.2⟩))
        rw [hstepR_run]; congr 1; funext rq; dsimp only [sendPureR, Option.elim]; unfold challPure
        rw [hep_R]; dsimp only; rw [hmeta₁.safeCh_R 3 Q, hsafe_fail.2, Bool.true_or, ite_eq_left rfl]
      · have hsafe_f : chal.isSome = true → (!(s₁.safeCh 3 Q)) = false := fun hc => by
          rw [hc, Bool.true_and] at hsafe_fail; exact Bool.eq_false_iff.mpr hsafe_fail
        have hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true := fun hc => by
          have := hsafe_f hc; revert this; cases s₁.safeCh 3 Q <;> simp
        refine hRun s₁ hnoBob_mir hep_mir hsafeCh hstepR_run ?_ ?_
        · intro hinw hupd k
          cases chal with
          | none =>
            dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerTransmit; dsimp only
            rw [hwin_fig8, hinw, hstop, hwin_mir, hguard_f, Bool.not_false, Bool.true_and,
                Bool.false_or, Bool.false_or, Bool.not_false, Bool.and_true, ite_eq_left rfl, hep_mir]
            dsimp only; change (samCoin rc >>= _) = _; congr 1; funext rq; rw [hupd rq, pure_bind]
          | some m₁ =>
            dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerChall; dsimp only
            rw [hwin_fig8, hinw, hstop, hwin_mir, hguard_f, Bool.not_false, Bool.true_and,
                Bool.false_or, Bool.false_or, Bool.not_false, Bool.and_true, ite_eq_left rfl, hep_mir]
            dsimp only; rw [hsafe_f rfl, ite_eq_right Bool.false_ne_true]
            change (samCoin rc >>= _) = _; congr 1; funext rq; rw [hupd rq, pure_bind]
        · intro hinw hupd k
          have hsf : (chal.isSome && !(s₁.safeCh 3 Q)) = false := Bool.eq_false_iff.mpr hsafe_fail
          have hsim_run : stepSim_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) =
              samCoin rc >>= fun rq => unif256 >>= fun c_cka =>
                pure (simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq c_cka (s, s_fig8)) := by
            rw [hstepSim_eq, hstop, hwin_mir, hguard_f, Bool.false_or, Bool.false_or,
                ite_eq_right Bool.false_ne_true, hep_mir]; dsimp only; rw [hsf, ite_eq_right Bool.false_ne_true]
          have hbody : stepSim_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) >>= (fun res =>
              updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec >>= fun ec' => pure (res.1, (res.2, ec'))) =
              samCoin rc >>= fun rq => unif256 >>= fun _ =>
                let res := simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
                pure (res.1, (res.2, ec)) := by
            rw [hsim_run]; simp only [bind_assoc, pure_bind]
            congr 1; funext rq; congr 1; funext c_cka
            rcases hupd rq with ⟨hu, hc⟩; rw [hc c_cka, hu, pure_bind]
          cases chal with
          | none =>
            dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerTransmit; dsimp only
            rw [hinw, Bool.and_false, Bool.false_and, ite_eq_right Bool.false_ne_true]; exact hbody
          | some m₁ =>
            dsimp only [stepSimEager_send, Option.elim]; unfold stepSimEagerChall; dsimp only
            rw [hinw, Bool.and_false, Bool.false_and, ite_eq_right Bool.false_ne_true]; exact hbody

section PrivateClose
variable {α γ β : Type} {P : Params PQ PQC} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q r : ℕ} {δ : ℝ≥0∞} {post : α → Bool}
  {s_R s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
  {s s' : SimState PQ Pt ℓ}
  {s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec ec' : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256} {x₀ : BitVec 256}

private theorem closeByState_inr_same_amb_bind_const_R
    {q_sm : (SMSpec PQ ℓ PQC).Domain} {cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α}
    {N : ProbComp γ} {ans : (SMSpec PQ ℓ PQC).Range q_sm}
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R =
      N >>= fun _ => pure (ans, s_R'))
    (hstepSim : stepSimEager P ℓ Dh encPt encT decT idOf lam qep none q_sm (s, s_fig8) ec =
      pure (ans, ((s', s_fig8'), ec')))
    (hstepWin : ∀ idx, ¬ idx < s.amb →
      stepSimEager P ℓ Dh encPt encT decT idOf lam qep (some idx) q_sm (s, s_fig8) ec =
        pure (ans, ((s', s_fig8'), ec')))
    (hamb : s'.amb = s.amb) (hrem : remWin qep s'.mir ≤ remWin qep s.mir)
    (hcont : CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (cont ans) s_R' s' s_fig8' ec' winBefore) :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
      s_R s s_fig8 ec winBefore := by
  unfold CloseByState
  refine closeByRefines_congr_all ?_ ?_ ?_ ?_
    (closeByRefines_mono_d (stepSlack_mono P encPt Dh q qep δ hrem) hcont)
  · simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [runSimEager_inr_bind, hstepSim, pure_bind]
  · intro idx _
    exact evalDist_runWinAt_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep
      q_sm cont (s, s_fig8) ec ans (s', s_fig8') ec' hamb hstepWin winBefore idx
  · simp only [runRCont_inr_bind, hD0, hstepR, bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _

private theorem closeByState_inr_same_amb_bind_const_sim
    {q_sm : (SMSpec PQ ℓ PQC).Domain} {cont : (SMSpec PQ ℓ PQC).Range q_sm → SMAdv PQ ℓ PQC α}
    {N : ProbComp γ} {M : ProbComp β}
    {fR : γ → (SMSpec PQ ℓ PQC).Range q_sm × GhostGS PQ ℓ}
    {fS : γ → (SMSpec PQ ℓ PQC).Range q_sm × ((SimState PQ Pt ℓ × Fig8GS Pt ℓ) × (Party → BitVec 256))}
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hD0 : stepR (sessSch P ℓ encPt lam) 3 qep (cfgD0 P decT encT) q_sm s_R =
      stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R)
    (hstepR : stepR (sessSch P ℓ encPt lam) 3 qep (cfgR1 P decT encT) q_sm s_R = N >>= fun x => pure (fR x))
    (hstepSim : stepSimEager P ℓ Dh encPt encT decT idOf lam qep none q_sm (s, s_fig8) ec =
      N >>= fun x => M >>= fun _ => pure (fS x))
    (hstepWin : ∀ idx, ¬ idx < s.amb →
      stepSimEager P ℓ Dh encPt encT decT idOf lam qep (some idx) q_sm (s, s_fig8) ec =
        N >>= fun x => M >>= fun _ => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.amb = s.amb) (hrem : ∀ x, remWin qep (fS x).2.1.1.mir ≤ remWin qep s.mir)
    (hcont : ∀ x, CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (cont (fS x).1) (fR x).2 (fS x).2.1.1 (fS x).2.1.2 (fS x).2.2 winBefore) :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC) (.inr q_sm)) >>= cont)
      s_R s s_fig8 ec winBefore := by
  unfold CloseByState
  refine closeByRefines_congr_all ?_ ?_ ?_ ?_
    (closeByRefines_bind (q + 1) (stepSlack P encPt Dh q qep δ (remWin qep s.mir)) N
      (fun x => closeByRefines_mono_d (stepSlack_mono P encPt Dh q qep δ (hrem x)) (hcont x)))
  · simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runSimEager_inr_bind, hstepSim, bind_assoc, pure_bind]
    exact evalDist_bind_congr N _ _ fun _ => OracleComp.evalDist_bind_const _ _
  · intro idx _; unfold runWinAt
    cases idx with
    | zero =>
      rw [runSimEager_inr_bind, hstepSim]; simp only [bind_assoc, pure_bind]
      exact evalDist_bind_congr N _ _ fun _ => OracleComp.evalDist_bind_const _ _
    | succ j =>
      dsimp only; simp only [hamb]; split
      · exact (OracleComp.evalDist_bind_const _ _).symm
      · rename_i hnot; rw [runSimEager_inr_bind, hstepWin j hnot]; simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr N _ _ fun _ => OracleComp.evalDist_bind_const _ _
  · simp only [runRCont_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans]

private theorem closeByState_send_step
    {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {rc : Option PQC}
    {cont : Option (List (BitVec 8)) → SMAdv PQ ℓ PQC α}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hrt : RoundTrip.RtHyp P ℓ)
    (hS : SpqrOffCorrectLocal P.spqr) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hq32 : q < 2 ^ 32) (hr : 0 < r)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
      SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
      CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore') :
    match chal with
    | none => CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
          (.inr (.inl (.inl (.inl (.inl (Q, m₀, rc))))))) >>= cont) s_R s s_fig8 ec winBefore
    | some m₁ => CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
        (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
          (.inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))))) >>= cont) s_R s s_fig8 ec winBefore := by
  have hD0 := stepR_send_D0_eq (decT := decT) (lam := lam) (Q := Q) (m₀ := m₀) (chal := chal) (rc := rc) hinv.toC
  refine send_step_dispatch (decT := decT) (idOf := idOf) (lam := lam) (Q := Q) (m₀ := m₀) (chal := chal)
    (rc := rc) hinv.toC ?_ ?_ ?_ ?_
  · intro k; cases chal with
    | none =>
      dsimp only [stepSim_send, Option.elim, Option.isSome, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact stepSim_transmit_eq P ℓ Dh encPt encT decT idOf lam qep k hS.1 Q m₀ rc (s, s_fig8) hinv.hmeta.hwin_fig8
    | some m₁ =>
      dsimp only [stepSim_send, Option.elim, Option.isSome, Bool.true_and]
      exact stepSim_chall_eq P ℓ Dh encPt encT decT idOf lam qep k hS.1 Q m₀ m₁ rc (s, s_fig8) hinv.hmeta.hwin_fig8
  · intro hstepR hstepSim
    cases chal with
    | none =>
      exact closeByState_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ post
        (.inl (.inl (.inl (.inl (Q, m₀, rc))))) cont s_R s_R s s s_fig8 s_fig8 ec ec winBefore none
        hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl
        (ih none s_R s s_fig8 ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
    | some m₁ =>
      exact closeByState_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ post
        (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) cont s_R s_R s s s_fig8 s_fig8 ec ec winBefore none
        hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl
        (ih none s_R s s_fig8 ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
  · intro hstepR hstepSim
    cases chal with
    | none =>
      exact closeByState_inr_same_amb_bind_const_R (q_sm := .inl (.inl (.inl (.inl (Q, m₀, rc)))))
        hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl
        (ih none s_R s s_fig8 ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
    | some m₁ =>
      exact closeByState_inr_same_amb_bind_const_R (q_sm := .inl (.inl (.inl (.inr (Q, m₀, m₁, rc)))))
        hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl
        (ih none s_R s s_fig8 ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))
  · intro s₁ hnoBob_mir hep_mir hsafeCh hstepR hEagerT hEagerF
    let fR := fun rq => sendPureR P ℓ encPt lam qep Q m₀ chal rq rc.isSome s_R
    let res := fun rq => simSendStep P ℓ Dh encPt encT idOf lam qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
    let ec' := sEcNext s Q ec
    let fS := fun rq => ((res rq).1, ((res rq).2, ec'))
    have hpres := fun rq => simSendStep_preserves_simInvC_core P (fun _ => True) (fun _ => True) ℓ Dh
      encPt encT decT idOf hX hrt hid lam qep q r hq32 hr Q m₀ chal rc.isSome s₁ rq x₀
      s_R s s_fig8 ec winBefore epExp hinv.toC (hS.1 (s.pq Q) rq) (hS.2.2.1 (s.pq Q) rq)
      (fun _ _ _ _ _ => trivial) hnoBob_mir hep_mir hsafeCh
    have hinv' : ∀ rq, SimInv P ℓ Dh encPt encT qep q (r - 1) x₀
        (fR rq).2 (res rq).2.1 (res rq).2.2 ec' winBefore epExp := fun rq =>
      { (hpres rq).2.2.2.2.2.1 with
        hhon := fun wc hwc =>
          ⟨(hpres rq).2.2.2.2.2.2.2.1 hS (fun wc' hwc' => (hinv.hhon wc' hwc').1) wc hwc,
           ((hpres rq).2.2.2.2.2.1.hhon wc hwc).2⟩ }
    cases hinw : inReceiveOnlyEpoch s.mir Q with
    | true =>
      have hstepSim : ∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
          samCoin rc >>= fun rq => pure (fS rq) := fun k => by
        simpa only [fS, res, ec', sEcNext, hinw, ite_true] using
          hEagerT hinw (fun rq => by have h := (hpres rq).2.2.2.1 hinw; simpa only [hinw, ite_true] using h) k
      cases chal with
      | none =>
        exact closeByState_inr_same_amb_bind P ℓ Dh encPt encT decT idOf lam qep q δ post
          (.inl (.inl (.inl (.inl (Q, m₀, rc))))) cont s_R s s_fig8 ec winBefore (samCoin rc) fR fS
          (fun rq => (hpres rq).1) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => (hpres rq).2.1) (fun rq => (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (fS rq).2.1.1 (fS rq).2.1.2 (fS rq).2.2 winBefore epExp (hinv' rq))
      | some m₁ =>
        exact closeByState_inr_same_amb_bind P ℓ Dh encPt encT decT idOf lam qep q δ post
          (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) cont s_R s s_fig8 ec winBefore (samCoin rc) fR fS
          (fun rq => (hpres rq).1) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => (hpres rq).2.1) (fun rq => (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (fS rq).2.1.1 (fS rq).2.1.2 (fS rq).2.2 winBefore epExp (hinv' rq))
    | false =>
      have hstepSim : ∀ k, stepSimEager_send P ℓ Dh encPt encT decT idOf lam qep k Q m₀ chal rc (s, s_fig8) ec =
          samCoin rc >>= fun rq => unif256 >>= fun _ => pure (fS rq) := fun k => by
        simpa only [fS, res, ec', sEcNext, hinw, Bool.false_eq_true, ite_false] using
          hEagerF hinw (fun rq => by have h := (hpres rq).2.2.2.2.1 hinw
                                     simpa only [hinw, Bool.false_eq_true, ite_false] using h) k
      cases chal with
      | none =>
        exact closeByState_inr_same_amb_bind_const_sim (q_sm := .inl (.inl (.inl (.inl (Q, m₀, rc)))))
          (M := unif256) (fun rq => (hpres rq).1) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => (hpres rq).2.1) (fun rq => (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (fS rq).2.1.1 (fS rq).2.1.2 (fS rq).2.2 winBefore epExp (hinv' rq))
      | some m₁ =>
        exact closeByState_inr_same_amb_bind_const_sim (q_sm := .inl (.inl (.inl (.inr (Q, m₀, m₁, rc)))))
          (M := unif256) (fun rq => (hpres rq).1) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
          (fun rq => (hpres rq).2.1) (fun rq => (hpres rq).2.2.1)
          (fun rq => ih (fS rq).1 (fR rq).2 (fS rq).2.1.1 (fS rq).2.1.2 (fS rq).2.2 winBefore epExp (hinv' rq))

end PrivateClose

/-- One-step `CloseByState` reduction for `transmit` queries. -/
theorem closeByState_transmit_step {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (post : α → Bool) (Q : Party) (m : Plain ℓ) (rc : Option PQC)
    (cont : Option (List (BitVec 8)) → SMAdv PQ ℓ PQC α)
    (x₀ : BitVec 256) (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
      SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
      CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore') :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
        (.inr (.inl (.inl (.inl (.inl (Q, m, rc))))))) >>= cont)
      s_R s s_fig8 ec winBefore :=
  closeByState_send_step (chal := none) hX hrt hS hid hq32 hr hinv ih

/-- One-step `CloseByState` reduction for `chall` queries. -/
theorem closeByState_chall_step {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr) (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r) (post : α → Bool) (Q : Party) (m₀ m₁ : Plain ℓ) (rc : Option PQC)
    (cont : Option (List (BitVec 8)) → SMAdv PQ ℓ PQC α)
    (x₀ : BitVec 256) (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
      SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
      CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore') :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ PQC)
        (.inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))))) >>= cont)
      s_R s s_fig8 ec winBefore :=
  closeByState_send_step (chal := some m₁) hX hrt hS hid hq32 hr hinv ih

end CryptoGames.LibsignalSM.Proofs.Refinement
