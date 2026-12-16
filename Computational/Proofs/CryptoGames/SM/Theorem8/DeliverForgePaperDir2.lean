/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedPRNG3
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9

/-!
# Paper-Engine Healing-Epoch Boundary and Shifted Reductions

Reductions and Lemma 9 for the boundary cell of the paper `DeliverForge` engine at `Δ = 2`,
the Theorem 8 bounds for the shifted paper games, and `NoBadCoinsDF` for `challSimDF'Paper`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.LibsignalSM.Proofs.Refinement

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS KC Γ CCoins T I KR Sig K SS RS M E Γv Sv SSv RSv : Type}

section AuthL9ShiftedDir2PaperEnd

open CryptoGames.SM.Construction.AuthL9
open CryptoGames.SM.Construction.DeliverForge.AuthL9DF
open CryptoGames.SM.Construction.AuthL9DFDir2

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

private abbrev DoomedDir2Extra {St Msg C : Type} (l : ℕ) (s : GameState St Msg C) : Prop :=
  (Party.senderOf (l + 1), l + 1) ∈ s.corrs ∨ (s.win = true ∧ l - 1 ∉ s.leaks)

private abbrev DoomedAuthShiftedDir2Paper {St Msg C : Type} (l : ℕ) (s : GameState St Msg C) : Prop :=
  Doomed1 (some (l - 1)) (l + 1) s ∨ Doomed2 (l + 1) s ∨
    Doomed3 (some (l - 1)) (l + 1) s ∨ DoomedDir2Extra l s

private theorem doomedAuthShiftedDir2Paper_not_win {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (l : ℕ) (s : GameState St Msg C) (hd : DoomedAuthShiftedDir2Paper l s) :
    (s.win && authOKDir2 (some (l - 1)) (l + 1) s) = false := by
  have h123 : DoomedAuth (some (l - 1)) (l + 1) s → (s.win && authOKDir2 (some (l - 1)) (l + 1) s) = false := fun h => by
    unfold authOKDir2; rw [← Bool.and_assoc, doomedAuth_not_win 2 (some (l - 1)) (l + 1) s h, Bool.false_and]
  rcases hd with h1 | h2 | h3 | hk4 | ⟨_, hnl⟩
  · exact h123 (Or.inl h1)
  · exact h123 (Or.inr (Or.inl h2))
  · exact h123 (Or.inr (Or.inr (Or.inl h3)))
  · simp [authOKDir2, hk4]
  · have hcan : (canon (l + 1) s == some (l - 1)) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; exact hnl (List.mem_filter.mp (list_max?_mem hc)).1
    simp [authOKDir2, authLosingConditionsAvoided, hcan]

private structure Sync9ShiftedDir2 (cka : CKAScheme KC Γ CCoins T I) (l : ℕ)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (esS : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I))
    (sc : CKA.GameState Γ T) : Prop where
  hl : 1 ≤ l
  base : Sync9Dir2 cka (l - 1) s { g := esS.g, h := esS.h.base, abort := esS.abort } sc
  γPre_eq : ∀ P, esS.g.epoch P + 1 ≤ l → esS.h.γPre P = some (s.st P).γ

private theorem Sync9ShiftedDir2.toSync9Shifted {cka : CKAScheme KC Γ CCoins T I} {l : ℕ}
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {esS : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)}
    {sc : CKA.GameState Γ T} (hs : Sync9ShiftedDir2 cka l s esS sc) :
    Sync9Shifted cka l ((l - 1) + 3) s esS sc :=
  ⟨hs.hl, hs.base.base, hs.γPre_eq⟩

private theorem evalDist_runLDir2_true_eq_zero_of_doomed
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l : ℕ)
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E))
    (hdoom : DoomedAuthShiftedDir2Paper l s) :
    𝒟[runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) 2 l qep (l + 1) (trivB1 (l + 1)))
        (fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s) oa s] {true} = 0 := by
  apply AuthL9.evalDist_true_eq_zero_of_support
  rintro ⟨a, s'⟩ hmem
  refine doomedAuthShiftedDir2Paper_not_win l s'
    (doomed123_or_simulateQ_DFShiftedGen (scheme cka prng fs lam) 2 l qep (l + 1) (by omega)
      (trivB1 (l + 1)) (DoomedDir2Extra l)
      (fun _ _ h2 h => trivB1_of_trivial (doomed2_trivial_tStar (by omega) h2 _ h))
      (fun hw he hep => by
        unfold GameState.epMgmt at hep
        split_ifs at hep <;> (injection hep with hep; subst hep) <;>
          rcases he with hk4 | ⟨hw5, _⟩ <;> [exact Or.inl hk4; nomatch hw.symm.trans hw5;
            exact Or.inl hk4; nomatch hw.symm.trans hw5; exact Or.inl hk4; nomatch hw.symm.trans hw5])
      (fun he => he) (fun he => he)
      (fun hw he => he.elim (fun hk4 => Or.inl (by simp [afterCorrShifted, List.mem_cons, hk4]))
        fun ⟨hw5, _⟩ => nomatch hw.symm.trans hw5)
      (fun he => he.imp_right fun ⟨_, hnl⟩ => ⟨rfl, hnl⟩) oa hdoom hmem)

/-- Shifted-paper Lemma 9 at `Δ = 2`: `forgeGuessedAdvantageShiftedDir2Paper` at `(l, l + 1)`
(`1 ≤ l`) is bounded by the real-world CKA branch (`b = false`) of `redCKAAuthDFShiftedDir2Paper`
at `t_CKA = l + 1` and `Δcka = 1`. -/
theorem lemma9_df_shifted_dir2_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l : ℕ)
    (hc : cka.Correct) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) :
    forgeGuessedAdvantageShiftedDir2Paper (scheme cka prng fs lam) qep sameHdrScheme l (l + 1) A ≤
      𝒟[CKA.branch cka 1 (l + 1) false
        (redCKAAuthDFShiftedDir2Paper cka prng fs lam qep l (l + 1) A)] {true} := by
  unfold forgeGuessedAdvantageShiftedDir2Paper forgeGameGuessedShiftedDir2Paper runBaseDFShiftedDir2Paper
    redCKAAuthDFShiftedDir2Paper authSimDFShiftedDir2Paper engRunDFShiftedDir2Paper
  dsimp only
  rw [fullImplBaseDFShiftedDir2Paper_eq_gen, implEDFShiftedDir2Paper_eq_gen]
  refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
    (le_trans (lemma9_df_shifted_init_core cka prng fs lam l hl
      (fullImplBaseDFShiftedGen (scheme cka prng fs lam) 2 l qep (l + 1) (trivB1 (l + 1)))
      (fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s)
      (implEDFShiftedGen cka prng fs 2 l qep (l + 1) 0 (trivB1 (l + 1)))
      (authOut 2 ⟨true, some (l - 1), l + 1⟩) A fun kr kc => ?_)
      (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka 1 (l + 1) false adv] {true}) ?_)))
  · simp only [bind_assoc]
  swap
  · simp only [bind_assoc]; congr 1; funext ⟨vpOpt, h₁⟩
    rcases vpOpt with _ | ⟨vpA, vpB⟩
    · simp
    · simp only [pure_bind, bind_assoc]; rfl
  refine runLDFShiftedGen_le_runRDFShiftedGen
    (Δ := 2) (tStar := l + 1) (tStarHk := 0) (tStarSync := (l - 1) + 3)
    (triv := fun s => trivB1 (l + 1) s)
    (outL := fun s => s.win && authOKDir2 (some (l - 1)) (l + 1) s)
    (outR := authOut 2 ⟨true, some (l - 1), l + 1⟩)
    (Sync := Sync9ShiftedDir2 cka l)
    ⟨fun hs => hs.toSync9Shifted,
     fun {s es sc} hs ho => by
       have hab : es.abort = false := hs.base.base.no_abort
       have hwin : s.win = es.g.win := by rw [hs.base.base.s_eq]; rfl
       have hok : authLosingConditionsAvoided 2 (some (l - 1)) (l + 1) s =
           authLosingConditionsAvoided 2 (some (l - 1)) (l + 1) es.g := by rw [hs.base.base.s_eq]; rfl
       dsimp only [authOut, authOKDir2] at ho ⊢
       rw [hab, ← hwin, ← hok]
       simp only [Bool.and_eq_true, Bool.not_false, true_and] at ho ⊢; exact ⟨ho.1, ho.2.1⟩,
     fun hs pos => by rw [hs.base.base.s_eq]; rfl,
     fun {s es sc} hs P i' hsafe => by
       rw [trivB1_eq_trivial_of_new_epoch (l + 1) es.g P ⟨P.other, es.g.epoch P + 1, i'⟩ rfl]
       exact trivial_false_of_safeInj_dir2 hs.base (P := P) hsafe (by dsimp; omega),
     fun hs => ⟨hs.hl, hs.base.sync9_win true, hs.γPre_eq⟩,
     fun hs P vR' pos hpos => ⟨hs.hl, hs.base.sync9_accept_same (P := P) vR' (pos := pos) hpos,
       (sync9Shifted_accept_same hs.toSync9Shifted (P := P) vR' (pos := pos) hpos).γPre_eq⟩,
     fun {s es sc} hs P σ' vR' pos ht heq hns T_t hagr => ⟨hs.hl, by
       have hbase_eq :
           (if pos.epoch + 1 ≤ l then
               { es.h with γPre := Function.update es.h.γPre P (some (cka.receive (s.st P).γ T_t).1) }
            else es.h).base = es.h.base := by split_ifs <;> rfl
       dsimp only; rw [hbase_eq]; exact hs.base.sync9_accept_new (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr,
       (sync9Shifted_accept_new hs.toSync9Shifted (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr).γPre_eq⟩,
     fun hs P m hw => AuthL9DFDir2.transmitImpl_run_eq_dir2 cka prng fs lam qep hs.base hw,
     by omega,
     fun oa' s' h123 => evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l oa' s'
       (h123.imp_right (Or.imp_right Or.inl)),
     fun {s es sc} hs P hns vS' m e =>
       ⟨hs.hl, hs.base.sync9_send_same (P := P) hns vS' m e false, fun Q hQ => by
         by_cases hQP : Q = P
         · subst Q; simpa [GameState.record, Function.update] using hs.γPre_eq P hQ
         · simpa [GameState.record, Function.update_of_ne hQP] using hs.γPre_eq Q hQ⟩,
     fun {s es sc} hs P s₁ hsend hep coins m => by
       have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [GameState.epMgmt, hsend, hq] at hep
       have ⟨hs₁_epoch, hs₁_st⟩ :
           s₁.epoch = Function.update es.g.epoch P (es.g.epoch P + 1) ∧ s₁.st = es.g.st := by
         unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
         split_ifs at hep <;> (injection hep with hep; subst hep; exact ⟨rfl, rfl⟩)
       refine ⟨hs.hl, hs.base.sync9_send_new prng fs hsend hep coins m false, fun Q hQ => ?_⟩
       simp only [GameState.record, hs₁_epoch] at hQ ⊢
       by_cases hQP : Q = P
       · subst Q; simp only [Function.update_self] at hQ; simp [hQ, Function.update]
       · simp only [Function.update_of_ne hQP] at hQ
         simp only [Function.update_of_ne hQP, hs.base.base.s_eq, AuthL9.realGS, hs₁_st]
         split_ifs <;> simpa [Function.update_of_ne hQP, hs.base.base.s_eq, AuthL9.realGS] using hs.γPre_eq Q hQ,
     fun {s es sc} hs P => by
       refine ⟨hs.hl, ⟨(sync9Shifted_corr hs.toSync9Shifted P).baseSync, fun pos hpos => ?_⟩, hs.γPre_eq⟩
       simp only [afterCorrShifted, GameState.leak, List.mem_append, List.mem_map, List.mem_filter] at hpos
       have he_ge : max (es.g.epoch .A) (es.g.epoch .B) ≤
           (if max (es.g.epoch .A) (es.g.epoch .B) = l ∧ es.g.epoch P + 1 ≤ l
            then l - 1 else max (es.g.epoch .A) (es.g.epoch .B)) + 1 := by split_ifs <;> omega
       rcases hpos with ⟨r, ⟨hr, _⟩, rfl⟩ | hpos
       · have hinv := (hs.base.base.trans_inv r hr).2.2.1; dsimp only at hinv
         have hmax : es.g.epoch r.pos.sender ≤ max (es.g.epoch .A) (es.g.epoch .B) := by cases r.pos.sender <;> simp
         cases hstL : es.g.tL <;>
           simp only [afterCorrShifted, GameState.leak, hstL, maxOpt, healedBy, decide_eq_false_iff_not] <;> omega
       · have hun := hs.base.comp_unhealed2 pos hpos; dsimp only at hun
         cases hstL : es.g.tL with
         | none => simp [hstL, healedBy] at hun
         | some m₀ =>
           simp only [hstL, healedBy, decide_eq_false_iff_not] at hun
           simp only [afterCorrShifted, GameState.leak, hstL, maxOpt, healedBy, decide_eq_false_iff_not]; omega,
     fun {s es sc} hs P oa' _ hld hcd hloc => by
       by_cases hk4 : P = Party.senderOf (l + 1) ∧ es.g.epoch P = l + 1
       · right
         exact evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l oa' _
           (Or.inr (Or.inr (Or.inr (Or.inl (by
             rw [hs.base.base.s_eq]; rcases hk4 with ⟨rfl, hk4_ep⟩; simp [afterCorrShifted, AuthL9.realGS, hk4_ep])))))
       · left; by_contra hnot
         have hhl := hs.hl
         have hloc' : es.g.epoch P < (l - 1) + 2 + 1 := by simpa [AuthL9.isLocal] using hloc
         rw [afterCorrShifted_eq_afterCorr_of_not l es.g P (fun ⟨_, h⟩ => hnot h)] at hld
         have hP_ne_rcv : P ≠ Party.receiverOf (l + 1) := fun hrcv => by
           unfold Policy.corrDoom at hcd; rw [← hrcv] at hcd
           have hlt : l - 1 < es.g.epoch P := by omega
           simp [ltOpt, hlt] at hcd
         have hP_snd : P = Party.senderOf (l + 1) := by
           cases P <;> cases h : Party.senderOf (l + 1) <;> simp [Party.receiverOf, Party.other, h] at hP_ne_rcv ⊢
         have hepP : es.g.epoch P = l := by have : es.g.epoch P ≠ l + 1 := fun heq => hk4 ⟨hP_snd, heq⟩; omega
         have hle_other : es.g.epoch P.other ≤ es.g.epoch P + 1 := by
           have h := hs.base.base.epoch_le P.other; dsimp only at h; rwa [Party.other_other] at h
         have hne_other : es.g.epoch P.other ≠ l + 1 := fun heq_o => by
           have hsnd_o : P.other.sendsIn (l + 1) = true := by
             rw [← heq_o]; apply hs.base.base.epoch_step_sends P.other; rw [Party.other_other, hepP, heq_o]
           exact Party.other_ne P ((AuthL9.eq_senderOf_of_sendsIn hsnd_o).trans hP_snd.symm)
         have hmax_eq : max (es.g.epoch .A) (es.g.epoch .B) = l := by
           cases P <;> simp [Party.other] at hepP hle_other hne_other ⊢ <;> omega
         have hm'_eq : maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)) = l := by
           rw [hmax_eq]
           cases hstL : es.g.tL with
           | none => simp [maxOpt]
           | some m₀ =>
             have hm₀ := hs.base.base.leaks_ub m₀ (hs.base.base.tL_some m₀ hstL).1; dsimp only at hm₀
             simp only [maxOpt]; omega
         unfold Policy.leakDoom at hld; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hld
         have h1 := hld.1 (maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)))
           (by simp [GameState.afterCorr, GameState.leak])
         rw [hm'_eq] at h1
         have hlt1 : l - 1 < l := by omega
         have hlt2 : l < l + 1 := by omega
         simp [ltOpt, hlt1, hlt2] at h1,
     fun {s es sc} hs P c Tn k _ hsafe hnsend hstep hc2 hhon htriv_f ih => by
       have htriv_eq : ∀ pos, trivB1 (l + 1) s pos = trivB1 (l + 1) es.g pos := fun pos => by rw [hs.base.base.s_eq]; rfl
       have hrcvR := AuthL9.vRecv_new_dishonest_ne cka prng fs 1 (some (l - 1)) 0 (rec := none)
         hs.base.base hnsend hstep hc2 hhon (by omega)
       dsimp only at hrcvR; rw [StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
       simp only [pure_bind, StateT.run_pure, simulateQ_pure]
       cases hrcvL : receive cka prng fs (s.st P) c with
       | none => simp [ih (some .rejected) hs]
       | some res =>
         rcases res with ⟨st', t', i', m'⟩
         have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
         simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
         by_cases hqep : qep + 1 < c.1.1
         · simp [hqep, ih (some .rejected) hs]
         · simp only [hqep, ↓reduceIte]
           by_cases hfull : (c.1.1 == l + 1) = true
           · have heq_l1 : es.g.epoch P + 1 = l + 1 := by have h := beq_iff_eq.mp hfull; omega
             have hdoom : DoomedAuthShiftedDir2Paper l { s with win := true } := by
               refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
               dsimp only; rw [hs.base.base.s_eq]; dsimp only [AuthL9.realGS]; intro hl'
               cases hstL : es.g.tL with
               | none => rw [hs.base.base.tL_none hstL] at hl'; nomatch hl'
               | some m =>
                 have hle := (hs.base.base.tL_some m hstL).2 (l - 1) hl'
                 unfold GameState.safeInj at hsafe; simp only [hstL, healedBy, decide_eq_true_eq] at hsafe
                 have hmin : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by cases P <;> simp
                 omega
             simp only [hfull, ↓reduceIte, pure_bind]
             rw [evalDist_runLDir2_true_eq_zero_of_doomed cka prng fs lam qep l _ _ hdoom]
             exact zero_le
           · simp [hfull, ih (some .rejected) hs]⟩
    hnbc ⟨hl, Sync9Dir2.sync9_init prng fs lam hc kr kc, fun P _ => by cases P <;> rfl⟩

end AuthL9ShiftedDir2PaperEnd

private theorem adv_le_cka_prng_fs {adv fsSum : ℝ≥0∞} {cT cF pT pF : Measure Bool}
    (h9 : adv ≤ cF {true}) (h10 : cT {true} ≤ pF {true}) (h11 : pT {true} ≤ fsSum) :
    adv ≤ cT.boolDist cF + pT.boolDist pF + fsSum := by
  have hc' := Measure.boolDist_comm cT cF ▸ Measure.apply_true_le_add_boolDist cF cT
  have hp' := Measure.boolDist_comm pT pF ▸ Measure.apply_true_le_add_boolDist pF pT
  calc adv ≤ cF {true} := h9
    _ ≤ cT {true} + cT.boolDist cF := hc'
    _ ≤ (pT {true} + pT.boolDist pF) + cT.boolDist cF := add_le_add (h10.trans hp') le_rfl
    _ ≤ (fsSum + pT.boolDist pF) + cT.boolDist cF := add_le_add (add_le_add h11 le_rfl) le_rfl
    _ = _ := by ring

/-- Theorem-8 instance for the `Δ = 2` shifted paper game at `l = t - 1`. -/
theorem forgeGuessedAdvantageShiftedDir2Paper_le_reds
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep t q : ℕ)
    (hc : cka.Correct) (ht2 : 2 ≤ t)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) (hq : DeliverForge.MakesAtMostQueriesDF A q) :
    forgeGuessedAdvantageShiftedDir2Paper (scheme cka prng fs lam) qep
        DeliverForge.sameHdrScheme (t - 1) t A ≤
      CKA.advantage cka 1 (healEpoch (some (t - 2)))
        (redCKAAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A) +
      PRFPRNG.advantage prng
        (redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep (t - 1) t A) +
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs
          (redFSAuthDFShiftedDir2Paper cka prng fs lam qep j (t - 1) t A) := by
  rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  have hl1 : 1 ≤ t - 1 := by omega
  have ht_eq : (t - 1) + 1 = t := by omega
  have hheal : healEpoch (some (t - 2)) = (t - 1) + 1 := by simp only [healEpoch]; omega
  refine adv_le_cka_prng_fs ?_ ?_ (lemma11_df_shifted_dir2_paper cka prng fs lam qep (t - 1) t q A hq)
  · rw [hheal, ← ht_eq]; exact lemma9_df_shifted_dir2_paper cka prng fs lam qep (t - 1) hc hl1 A hnbc
  · rw [hheal]; exact lemma10_df_shifted_dir2_paper cka prng fs lam qep (t - 1) t hl1 A

/-- Theorem-8 instance for the `Δ = 2 + 1` shifted paper game at `l = t - 2`. -/
theorem forgeGuessedAdvantageShiftedPaper_le_reds
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep t q : ℕ)
    (hc : cka.Correct) (ht3 : 3 ≤ t)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A)
    (hq : DeliverForge.MakesAtMostQueriesDF A q) :
    forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep
        DeliverForge.sameHdrScheme (t - 2) t A ≤
      CKA.advantage cka 1 (healEpoch (some (t - 3)))
        (redCKAAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A) +
      PRFPRNG.advantage prng
        (redPRNGAuthDFShiftedPaper cka prng fs lam 1 qep (t - 2) t A) +
      ∑ j ∈ Finset.range q,
        FSAEAD.advantage fs
          (redFSAuthDFShiftedPaper cka prng fs lam 1 qep j (t - 2) t A) := by
  rw [CKA.advantage_eq_boolDist, PRFPRNG.advantage_eq_boolDist]
  have hl1 : 1 ≤ t - 2 := by omega
  have hheal : healEpoch (some (t - 3)) = (t - 2) + 1 := by simp only [healEpoch]; omega
  refine adv_le_cka_prng_fs ?_ ?_ (lemma11_df_shifted_paper cka prng fs lam 1 qep (t - 2) t q A hq)
  · rw [hheal]; exact lemma9_df_shifted_paper cka prng fs lam qep (t - 2) t hc hl1 A hnbc
  · rw [hheal]; exact lemma10_df_shifted_paper cka prng fs lam 1 qep (t - 2) t hl1 A

section NoBadCoinsSimDFPrimePaper

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Thm1 CryptoGames.SM.Thm1L17

variable {St Msg Coins C : Type}

local notation "CompDF" => AdversaryCompDF St Msg Coins C
local notation "RedMDF" => StateT (Mirror Msg C) (AdversaryCompDF St Msg Coins C)

private lemma nbc_lift {q : (unifSpec + specDF St Msg Coins C).Domain}
    (hq : ∀ P m r, q = Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r)))))) → r = none)
    (s : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((StateT.lift (query (spec := unifSpec + specDF St Msg Coins C) q : CompDF _) : RedMDF _).run s) :=
  AuthL9DFDir2.NoBadCoinsDF.query_bind q (fun a => pure (a, s)) hq fun a => .pure (a, s)

private lemma nbc_simOraclesDF'Paper [DecidableEq C] (Δ qep : ℕ)
    (o : (specDF St Msg Coins C).Domain) (s : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((simOraclesDF'Paper (St := St) (Coins := Coins) Δ qep o).run s) := by
  unfold simOraclesDF'Paper
  rcases o with (((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  all_goals simp only [QueryImpl.add_apply, simTransmitDF'Paper, simChallDF'Paper, simDeliverDF,
    simInjectDF, simCorrDFPaper, simDeliverForgeDF, transmitQueryDF, deliverQueryDF,
    injectQueryDF, corrQueryDF, deliverForgeQuery, StateT.run_bind, StateT.run_get, pure_bind]
  · refine (nbc_lift (fun _ _ _ hq => by cases hq; rfl) s).bind fun ⟨res, _⟩ => ?_
    rcases res with _ | c
    · exact .pure _
    · cases s.epMgmt Δ qep P false <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · cases s.epMgmt Δ qep P false with
    | none => exact .pure _
    | some _ =>
      dsimp only; split
      · exact .pure _
      · exact (nbc_lift (fun _ _ _ hq => by cases hq; rfl) s).bind fun ⟨res, _⟩ => by cases res <;> exact .pure _
  · refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, _⟩ => ?_
    rcases res with _ | (_ | ⟨_, _, _⟩)
    · exact .pure _
    · exact .pure _
    · cases s.inTransit P.other c <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, _⟩ => ?_
    rcases res with _ | (_ | ⟨_, _, _⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _
  · split
    · exact .pure _
    · refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨_, _⟩ => ?_
      dsimp only; split_ifs <;> (try simp only [StateT.bind, StateT.set, StateT.pure, pure_bind]) <;> exact .pure _
  · refine (nbc_lift (fun _ _ _ hq => by cases hq) s).bind fun ⟨res, _⟩ => ?_
    rcases res with _ | (_ | ⟨_, _, _⟩) <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;> exact .pure _

theorem noBadCoinsDF_simulateQ_simImplDF'Paper_run [DecidableEq C] (Δ qep : ℕ) {α : Type}
    (oa : AdversaryCompDF St Msg Coins C α) (m : Mirror Msg C) :
    AuthL9DFDir2.NoBadCoinsDF ((simulateQ (simImplDF'Paper Δ qep) oa).run m) := by
  induction oa using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact .pure _
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    refine AuthL9DFDir2.NoBadCoinsDF.bind ?_ fun p => ih p.1 p.2
    rcases t with n | o
    · unfold simImplDF'Paper; simp only [QueryImpl.add_apply]
      exact nbc_lift (fun _ _ _ hq => by cases hq) m
    · exact nbc_simOraclesDF'Paper Δ qep o m

/-- `challSimDF'Paper Δ qep A` always satisfies `AuthL9DFDir2.NoBadCoinsDF`. -/
theorem noBadCoinsDF_challSimDF'Paper [DecidableEq C] (Δ qep : ℕ)
    (A : AdversaryDF St Msg Coins C) :
    AuthL9DFDir2.NoBadCoinsDF (challSimDF'Paper Δ qep A) := by
  have hlift : ∀ {α} (oa : ProbComp α), AuthL9DFDir2.NoBadCoinsDF (liftM oa : CompDF α) := fun oa => by
    induction oa using OracleComp.inductionOn with
    | pure a => exact .pure a
    | query_bind t r ih =>
      exact .query_bind (.inl t) (fun u => liftM (r u)) (fun _ _ _ hq => nomatch hq) ih
  refine (hlift ($ᵗ Bool)).bind fun b => ?_
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact (noBadCoinsDF_simulateQ_simImplDF'Paper_run Δ qep A { st := fun _ => (), b }).bind fun p => .pure p.1

end NoBadCoinsSimDFPrimePaper

end CryptoGames.SM.Construction.DeliverForge
