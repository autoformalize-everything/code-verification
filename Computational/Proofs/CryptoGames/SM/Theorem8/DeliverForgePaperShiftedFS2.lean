/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import

/-!
# Shifted-Paper Lemma 11 at `Δ = 2`, Part 1

First half of `lemma11_df_shifted_dir2_paper`: couples `redPRNGAuthDFShiftedDir2Paper` (`b = true`)
with `localAuthDFShiftedDir2Paper`, indexes sessions over `j < q`, and sets up the fixed-key game.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM.Construction
open Engine
open SM

section AuthL11ShiftedDir2Paper

open AuthL11

variable {ι : Type} {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

local notation "DFDom" => OracleSpec.Domain (SMSpecDF Γ T Sig SS RS M CCoins E)
local notation "DFRng" => OracleSpec.Range (SMSpecDF Γ T Sig SS RS M CCoins E)
local notation "CompDF" => SMCompDF Γ T Sig SS RS M CCoins E
local notation "AdvDF" => SchemeAdversaryDF Γ T Sig SS RS M CCoins E
local notation "EstL" => EStateL Γ T Sig SS RS M E K I
local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR Sig I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E

abbrev moAuth (mo : Mode) : Mode := ⟨true, mo.tL, mo.tStar⟩

@[simp] theorem eraseSt_trivB1_l11 {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g₁ : SM.GameState St₁ Msg C} {g₂ : SM.GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) (tStar : ℕ) (pos : SM.Pos) :
    trivB1 tStar g₁ pos = trivB1 tStar g₂ pos := by
  simp [trivB1, eraseSt_trivial h, eraseSt_epoch h]

abbrev implEDFShiftedB1 {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
      (deliverE hk maxSkip cfg)) (injectEB1 hk qep tStar cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverForgeEB1 hk qep tStar cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

local notation "implB1" => fun l hk Δcka qep fs mo =>
  implEDFShiftedB1 l hk (2 + Δcka) qep (FSAEADScheme.maxSkip fs) (Mode.tStar mo)
    (Mode.cfg (moAuth mo)) (Mode.policy (moAuth mo))

omit [SampleableType CCoins] in
theorem implEDFShiftedB1_eq_gen {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy) :
    implEDFShiftedB1 l hk Δ qep maxSkip tStar cfg π =
      implDFGen (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q)
        (trivB1 tStar) hk Δ 2 qep maxSkip cfg π := by
  have hinj : injectEB1 hk qep tStar cfg = injectGen hk (trivB1 tStar) 2 qep cfg := by
    funext ⟨P, c⟩; apply StateT.ext; intro es; unfold injectEB1 injectGen
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl
  have hdf : deliverForgeEB1 hk qep tStar cfg = deliverForgeGen hk (trivB1 tStar) qep cfg := by
    funext ⟨P, c, c'⟩; apply StateT.ext; intro es; unfold deliverForgeEB1 deliverForgeGen
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · cases es.g.inTransit P.other c with
      | none => rfl
      | some r =>
        dsimp only; split_ifs
        · rfl
        · simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl
  unfold implEDFShiftedB1 implDFGen
  rw [hinj, hdf]; rfl

@[expose] def stepLDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (q : DFDom) (esL : EstL) : ProbComp (DFRng q × EstL) :=
  simulateQ lImpl ((implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo q).run esL)

@[expose] def runLocDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (oa : CompDF Bool) (esL : EstL) : ProbComp Bool := do
  let r ← simulateQ lImpl ((simulateQ (implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo) oa).run esL)
  pure (authOut (2 + Δcka) (moAuth mo).policy r.2)

@[expose] def runLocAtDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (oa : CompDF Bool) (esL : EstL) : ProbComp Bool := do
  let r ← simulateQ lImpl ((simulateQ (implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo) oa).run esL)
  pure (authOut (2 + Δcka) (moAuth mo).policy r.2 && (r.2.h.lastIdx == some j))

@[expose] def localAuthDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I)
    (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ) (A : AdvDF) : ProbComp Bool := do
  let mo : Mode := ⟨false, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocDFShiftedDir2Paper cka prng fs Δcka qep l mo A { g, h }

@[expose] def localAuthAtDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I)
    (Δcka qep j l : ℕ) (tL : Option ℕ) (t : ℕ) (A : AdvDF) : ProbComp Bool := do
  let mo : Mode := ⟨false, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtDFShiftedDir2Paper cka prng fs Δcka qep l mo j A { g, h }

@[expose] def stepLFixedDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K) (q : DFDom) (esL : EstL) :
    ProbComp (DFRng q × EstL) :=
  simulateQ lImpl ((implB1 l (hooksLocalFixed cka prng fs mo j k_fs) Δcka qep fs mo q).run esL)

@[expose] def runLocAtFixedDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K) (oa : CompDF Bool) (esL : EstL) : ProbComp Bool := do
  let r ← simulateQ lImpl ((simulateQ (implB1 l (hooksLocalFixed cka prng fs mo j k_fs) Δcka qep fs mo) oa).run esL)
  pure (authOut (2 + Δcka) (moAuth mo).policy r.2 && (r.2.h.lastIdx == some j))

@[expose] def localAuthAtFixedDFShiftedDir2Paper (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I)
    (Δcka qep j l : ℕ) (k_fs : K) (tL : Option ℕ) (t : ℕ) (A : AdvDF) : ProbComp Bool := do
  let mo : Mode := ⟨false, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocalFixed cka prng fs lam mo j k_fs).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs A { g, h }

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFShiftedDir2Paper_pure (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K) (b' : Bool) (esL : EstL) :
    runLocAtFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs (pure b') esL =
      pure (authOut (2 + Δcka) (moAuth mo).policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtFixedDFShiftedDir2Paper, map_eq_bind_pure_comp]

omit [SampleableType KR] [SampleableType KC] in
theorem runLocAtFixedDFShiftedDir2Paper_query_bind (cka : CKAS) (prng : PRNGS) (fs : FSS)
    (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K) (q : DFDom) (k : DFRng q → CompDF Bool) (esL : EstL) :
    runLocAtFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs (liftM (OracleSpec.query q) >>= k) esL =
      stepLFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs q esL >>= fun r =>
        runLocAtFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs (k r.1) r.2 := by
  simp [runLocAtFixedDFShiftedDir2Paper, stepLFixedDFShiftedDir2Paper, simulateQ_bind,
    StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem branch_redPRNGAuthDFShiftedDir2Paper_le_localAuthDFShiftedDir2Paper
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (qep l t : ℕ) (A : AdvDF) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep l t A)] {true} ≤
      𝒟[localAuthDFShiftedDir2Paper cka prng fs lam 0 qep l (some (l - 1)) t A] {true} := by
  let mo : Mode := ⟨false, some (l - 1), t⟩
  have hred : redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep l t A =
      prngAuthG cka prng fs lam 0 mo (implB1 l (hooksPRNG cka prng fs mo) 0 qep fs mo) (moAuth mo).policy A := by
    simp only [redPRNGAuthDFShiftedDir2Paper, authSimDFShiftedDir2Paper, engRunDFShiftedDir2Paper,
      implEDFShiftedDir2Paper, implEDFShiftedB1, prngAuthG, bind_assoc, Mode.policy, mo]
    congr 1; funext ⟨vp, h⟩
    cases vp with
    | none => simp
    | some vAB => rcases vAB with ⟨vA, vB⟩; simp only [pure_bind, bind_assoc]; congr 1
  rw [hred]
  change 𝒟[PRFPRNG.branch prng true
      (prngAuthG cka prng fs lam 0 mo (implB1 l (hooksPRNG cka prng fs mo) 0 qep fs mo) (moAuth mo).policy A)] {true} ≤
    𝒟[locAuthG cka prng fs lam 0 mo (implB1 l (hooksLocal cka prng fs mo) 0 qep fs mo) (moAuth mo).policy A] {true}
  simp only [implEDFShiftedB1_eq_gen]
  exact branch_initPRNG_le_localAuthDFGen cka prng fs lam 0 qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q)
    (corrGFactsShifted 0 l) (trivB1 mo.tStar) (trivB1 mo.tStar) 2
    (fun _ _ hg pos => eraseSt_trivB1_l11 hg mo.tStar pos)
    (fun esL P c i' hsafe hci heq htriv => by
      rw [trivB1_eq_trivial_of_new_epoch mo.tStar esL.g P _ heq, heq,
        trivial_false_of_safeInj esL.g 2 P i' hsafe hci] at htriv; cases htriv) A

theorem localAuthDFShiftedDir2Paper_le_sum_localAuthAtDFShiftedDir2Paper
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep l : ℕ) (tL : Option ℕ)
    (t q : ℕ) (A : AdvDF) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFShiftedDir2Paper cka prng fs lam Δcka qep l tL t A] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[localAuthAtDFShiftedDir2Paper cka prng fs lam Δcka qep j l tL t A] {true} := by
  let mo : Mode := ⟨false, tL, t⟩
  change 𝒟[locAuthG cka prng fs lam Δcka mo (implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo)
      (moAuth mo).policy A] {true} ≤
    ∑ j ∈ Finset.range q, 𝒟[locAuthAtG cka prng fs lam Δcka mo
      (implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo) (moAuth mo).policy j A] {true}
  simp only [implEDFShiftedB1_eq_gen]
  exact localAuthDFGen_le_sum_localAuthAtDFGen cka prng fs lam Δcka qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q)
    (corrGFactsShifted Δcka l) (trivB1 mo.tStar) 2 A hq

end AuthL11ShiftedDir2Paper

end CryptoGames.SM.Construction.DeliverForge
