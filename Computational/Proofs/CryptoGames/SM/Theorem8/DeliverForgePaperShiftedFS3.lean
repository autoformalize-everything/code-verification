/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS2 -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Shifted-Paper Lemma 11 at `Δ = 2`, Part 2

Completes `lemma11_df_shifted_dir2_paper`, coupling `localAuthAtFixedDFShiftedDir2Paper` with
`redFSAuthDFShiftedDir2Paper`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM
open CryptoGames.SM.Engine
open CryptoGames.SM.Construction
open CryptoGames.SM.Construction.AuthL11

section AuthL11ShiftedDir2Paper

variable {ι : Type} {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

local notation "CompDF" => SMCompDF Γ T Sig SS RS M CCoins E
local notation "AdvDF" => SchemeAdversaryDF Γ T Sig SS RS M CCoins E
local notation "PS_L" => PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)
local notation "PS_F" => PartyState Γ T Sig (Option SS) (Option RS)
local notation "EstL" => EStateL Γ T Sig SS RS M E K I
local notation "EstF" => EStateF Γ T Sig SS RS M E K I
local notation "FSSt" => FSGameState SS RS T M E
local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR Sig I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "Hk(" tspec ", " HS ", " Γv ", " Sv ", " SSv ", " RSv ")" =>
  Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "Est(" Γv ", " Sv ", " SSv ", " RSv ", " HS ")" =>
  EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "implB1" => fun l hk Δcka qep fs mo =>
  implEDFShiftedB1 l hk (2 + Δcka) qep (FSAEADScheme.maxSkip fs) (Mode.tStar mo)
    (Mode.cfg (moAuth mo)) (Mode.policy (moAuth mo))

theorem localAuthAtDFShiftedDir2Paper_le_localAuthAtFixedDFShiftedDir2Paper
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep j l : ℕ) (tL : Option ℕ)
    (t : ℕ) (A : AdvDF) :
    𝒟[localAuthAtDFShiftedDir2Paper cka prng fs lam Δcka qep j l tL t A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        localAuthAtFixedDFShiftedDir2Paper cka prng fs lam Δcka qep j l k_fs tL t A] {true} := by
  let mo : Mode := ⟨false, tL, t⟩
  change 𝒟[locAuthAtG cka prng fs lam Δcka mo (implB1 l (hooksLocal cka prng fs mo) Δcka qep fs mo)
      (moAuth mo).policy j A] {true} ≤
    𝒟[($ᵗ K : ProbComp K) >>= fun k_fs => locAuthAtFixedG cka prng fs lam Δcka mo
      (implB1 l (hooksLocalFixed cka prng fs mo j k_fs) Δcka qep fs mo) (moAuth mo).policy j k_fs A] {true}
  simp only [implEDFShiftedB1_eq_gen]
  exact localAuthAtDFGen_le_localAuthAtFixedDFGen cka prng fs lam Δcka qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q) (trivB1 mo.tStar) 2 j A

theorem evalDist_runLocAtFixedDFShiftedDir2Paper_eq_zero_of_dead
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka qep l : ℕ) (mo : Mode) (j : ℕ) (k_fs : K)
    (oa : CompDF Bool) (esL : EstL) (hdead : LHSDead Δcka (moAuth mo) j esL) :
    𝒟[runLocAtFixedDFShiftedDir2Paper cka prng fs Δcka qep l mo j k_fs oa esL] {true} = 0 := by
  unfold runLocAtFixedDFShiftedDir2Paper
  simp only [implEDFShiftedB1_eq_gen]
  exact evalDist_runLocAtFixedDFGen_eq_zero_of_dead cka prng fs Δcka qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q)
    (corrGFactsShifted Δcka l) (trivB1 mo.tStar) 2 j k_fs oa esL hdead

/-! ## `B1` tails and FS-AEAD coupling -/

@[expose] def injectTailB1 {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (qep : ℕ) (mo : Mode) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (P : Party) (c : Header T × E) (s₁ : VP Γv T Sv SSv RSv) (es : Est(Γv, Sv, SSv, RSv, HS)) :
    TComp tspec (Option (RecvResult M) × Est(Γv, Sv, SSv, RSv, HS)) :=
  (do
    let s := es.g
    match ← liftH (vRecvTail hk s P s₁ c none) with
    | none => abortE; return none
    | some none => return some RecvResult.rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' then return some RecvResult.rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if trivB1 mo.tStar s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₂ =>
          modify fun (es : Est(Γv, Sv, SSv, RSv, HS)) => { es with g := s₂ }
          return some (RecvResult.accepted t' i' (some m'))
      else
        if (mo.cfg (M := M)).injectFull t' then
          modify fun (es : Est(Γv, Sv, SSv, RSv, HS)) => { es with g := { es.g with win := true } }
        return some RecvResult.rejected).run es

@[expose] def deliverForgeTailB1 {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (qep : ℕ) (mo : Mode) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (P : Party) (c' : Header T × E) (r : Record M (Header T × E)) (s₁ : VP Γv T Sv SSv RSv)
    (es : Est(Γv, Sv, SSv, RSv, HS)) : TComp tspec (Option (RecvResult M) × Est(Γv, Sv, SSv, RSv, HS)) :=
  (do
    let s := es.g
    match ← liftH (vRecvTail hk s P s₁ c' none) with
    | none => abortE; return none
    | some none => return some RecvResult.rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' || t' != r.pos.epoch then return some RecvResult.rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if trivB1 mo.tStar s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₂ =>
          modify fun (es : Est(Γv, Sv, SSv, RSv, HS)) => { es with g := s₂ }
          return some (RecvResult.accepted t' i' (some m'))
      else
        if (mo.cfg (M := M)).injectFull t' then
          modify fun (es : Est(Γv, Sv, SSv, RSv, HS)) => { es with g := { es.g with win := true } }
        return some RecvResult.rejected).run es

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
theorem deliverForgeTailB1_eq_injectTailB1 {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv Sv SSv RSv HS : Type} (qep : ℕ) (mo : Mode) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (P : Party) (c' : Header T × E) (r : Record M (Header T × E)) (hr_ep : r.pos.epoch = c'.1.1)
    (s₁ : VP Γv T Sv SSv RSv) (es : Est(Γv, Sv, SSv, RSv, HS)) :
    deliverForgeTailB1 qep mo hk P c' r s₁ es = injectTailB1 qep mo hk P c' s₁ es := by
  dsimp only [deliverForgeTailB1, injectTailB1, vRecvTail]
  cases s₁.vR c'.1.1 with
  | none => rfl
  | some v =>
    simp only [StateT.run_bind, run_liftH, bind_assoc]; congr 1; funext ⟨res, h'⟩
    rcases res with _ | _ | ⟨v', i, m⟩
    · rfl
    · rfl
    · have hne_ep : (c'.1.1 != r.pos.epoch) = false := by simp [hr_ep]
      by_cases hqep : qep + 1 < c'.1.1 <;>
        simp only [StateT.run_pure, pure_bind, hne_ep, Bool.or_false, hqep, decide_true,
          decide_false, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType CCoins] in
private theorem injectTailB1_eq_injectTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (qep : ℕ) (mo : Mode) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (P : Party) (c' : Header T × E) (ht_star : c'.1.1 = mo.tStar) (s₁ : VP Γv T Sv SSv RSv)
    (es : Est(Γv, Sv, SSv, RSv, HS)) :
    injectTailB1 qep mo hk P c' s₁ es = injectTail 0 qep mo hk P c' s₁ es := by
  dsimp only [injectTailB1, injectTail, vRecvTail]
  cases s₁.vR c'.1.1 with
  | none => rfl
  | some v =>
    simp only [StateT.run_bind, run_liftH, bind_assoc]; congr 1; funext ⟨res, h'⟩
    rcases res with _ | _ | ⟨v', i, m⟩
    · rfl
    · rfl
    · have htriv := trivB1_self_epoch mo.tStar es.g ⟨P.other, c'.1.1, i⟩ ht_star
      by_cases hqep : qep + 1 < c'.1.1
      · simp only [StateT.run_pure, pure_bind, hqep, ↓reduceIte]
      · simp only [StateT.run_pure, pure_bind, hqep, ↓reduceIte, htriv]
        by_cases htr : es.g.trivial (2 + 0) ⟨P.other, c'.1.1, i⟩ = true
        · simp only [commitE, htr, ↓reduceIte, StateT.run_bind, run_liftH, bind_assoc]; rfl
        · simp only [htr, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType CCoins] in
private theorem injectTailB1_eq_recvPost {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (qep : ℕ) (mo : Mode) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (P : Party) (c : Header T × E) (s₁ : VP Γv T Sv SSv RSv) (es : Est(Γv, Sv, SSv, RSv, HS)) :
    injectTailB1 qep (moAuth mo) hk P c s₁ es =
      ((liftH (vRecvTail hk es.g P s₁ c none) >>=
        fun res_vr => recvPost hk (trivB1 mo.tStar) (moAuth mo).cfg P (fun t' => qep + 1 < t') es.g res_vr).run es) := by
  unfold injectTailB1; simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl

local macro "st_pure" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind,
    simulateQ_pure, Bool.false_eq_true, ↓reduceIte, $xs,*])

private theorem leComp_injectTailB1 (cka : CKAS) (prng : PRNGS) (fs : FSS) (qep : ℕ) (mo : Mode)
    (j : ℕ) (k_fs : K) (hauth : mo.auth = true) (P : Party) (c' : Header T × E)
    {esL : EstL} {esF : EstF} {st : FSSt} {s₁L : PS_L} {s₁F : PS_F}
    (ht : TailStateRel fs 0 qep mo j k_fs P c' esL esF st s₁L s₁F) :
    LeComp (StepRelFS fs 0 qep mo j k_fs)
      (simulateQ lImpl (injectTailB1 qep mo (hooksLocalFixed cka prng fs mo j k_fs) P c' s₁L esL))
      ((simulateQ (implFS fs) (injectTailB1 qep mo (hooksFS cka prng fs 0 mo j) P c' s₁F esF)).run st) := by
  have hs := ht.hs
  have hP_recv := party_receiverOf_of_sendsIn_false ht.hsends_f
  have hvRL_upd : ∀ v, Function.update s₁L.vR c'.1.1 v = Function.update (esL.g.st P).vR c'.1.1 v :=
    fun v => funext fun t' => by
      by_cases ht' : t' = c'.1.1
      · subst t'; simp
      · simp [Function.update_of_ne ht', (ht.hvR_other t' ht').1]
  have hvRF_upd : ∀ v, Function.update s₁F.vR c'.1.1 v = Function.update (esF.g.st P).vR c'.1.1 v :=
    fun v => funext fun t' => by
      by_cases ht' : t' = c'.1.1
      · subst t'; simp
      · simp [Function.update_of_ne ht', (ht.hvR_other t' ht').2]
  rcases ht.hvR_c with ⟨hnoneL, hnoneF⟩ | ⟨rs, idx?, hsomeL, hsomeF, hidx_ne⟩ | ⟨ht_star, hsomeL, hsomeF⟩
  · dsimp only [injectTailB1, vRecvTail]; st_pure [run_liftH, hnoneL, hnoneF]
    exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  · dsimp only [injectTailB1, vRecvTail, hooksLocalFixed, hooksFS]
    simp only [StateT.run_bind, pure_bind, run_liftH, hsomeL, hsomeF]
    cases hrcv : fs.receive rs c'.1 c'.2 with
    | none => st_pure [Option.map_none]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      have hs_book : SyncLFS fs 0 qep mo j k_fs { esL with h := { esL.h with lastIdx := idx? } } esF st :=
        syncLFS_with_book fs 0 qep mo j k_fs hs { esL.h with lastIdx := idx? } esF.h
          hs.hbs rfl (fun _ _ => rfl) rfl rfl rfl rfl
      by_cases hqep : qep + 1 < c'.1.1
      · st_pure [Option.map_some, hqep]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs_book⟩))
      · have htriv_eq : trivB1 mo.tStar esF.g ⟨P.other, c'.1.1, i'⟩ = trivB1 mo.tStar esL.g ⟨P.other, c'.1.1, i'⟩ := by
          unfold trivB1 GameState.trivial; rw [← hs.hcomp, ← hs.htrans, ← hs.htL, ← hs.hepoch]
        by_cases htriv : trivB1 mo.tStar esL.g ⟨P.other, c'.1.1, i'⟩ = true
        · have htrivF := htriv_eq.trans htriv
          dsimp only [commitE, hooksLocalFixed, hooksFS]
          st_pure [Option.map_some, run_liftH, accept_update_self, hqep, htriv, htrivF]
          by_cases ht_star : c'.1.1 = mo.tStar
          · refine LeComp.pure (Or.inl (Or.inr ⟨hs.habortL, hs.hwinL, ?_, ?_⟩))
            · intro Q; simp only [GameState.accept, GameState.delete]
              by_cases hQ : Q = P
              · subst Q; rw [Function.update_self]; exact ht.hidL
              · rw [Function.update_of_ne hQ]; exact hs.hidL Q
            · dsimp only [RWrongSession]
              have hP_tstar : P = Party.receiverOf mo.tStar := ht_star ▸ hP_recv
              simp only [GameState.accept, GameState.delete, ← hP_tstar, Function.update_self,
                ht.htcurL, ht_star, Nat.le_max_right, true_and]
              intro rs₀ hrs₀; injection hrs₀ with hpair; injection hpair with _ hidx_eq; exact hidx_ne hidx_eq
          · exact LeComp.pure (Or.inr (Or.inr ⟨rfl,
              syncLFS_accept_local fs 0 qep mo j k_fs P c'.1.1 i' rs' idx? hs ht.hsends_f ht.ht_le ht_star hidx_ne
                { s₁L with vR := Function.update s₁L.vR c'.1.1 (some (rs', idx?)) }
                { s₁F with vR := Function.update s₁F.vR c'.1.1 (some (some rs')) }
                ht.hidL ht.hidF ht.hγ ht.hroot ht.hTcurL ht.hTcurF ht.htcurL ht.htcurF ht.hvSL ht.hvSF
                (hvRL_upd _) (hvRF_upd _)⟩))
        · have htrivL_f : trivB1 mo.tStar esL.g ⟨P.other, c'.1.1, i'⟩ = false := by cond_solve
          have htrivF_f := htriv_eq.trans htrivL_f
          by_cases hinjFull : (mo.cfg (M := M)).injectFull c'.1.1 = true
          · st_pure [Option.map_some, hqep, htrivL_f, htrivF_f, hinjFull]
            exact LeComp.pure (Or.inl (LHSDead.of_win_ne 0 mo j rfl hidx_ne))
          · st_pure [Option.map_some, hqep, htrivL_f, htrivF_f, Bool.eq_false_iff.mpr hinjFull]
            exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs_book⟩))
  · rw [injectTailB1_eq_injectTail qep mo _ P c' ht_star, injectTailB1_eq_injectTail qep mo _ P c' ht_star]
    exact leComp_deliverForgeTail cka prng fs 0 qep mo j k_fs hauth P c' ht

end AuthL11ShiftedDir2Paper

/-- Shifted-paper Lemma 11 at `Δ = 2`: the PRF-PRNG branch of `redPRNGAuthDFShiftedDir2Paper` is
bounded by the sum over `j < q` of the FS-AEAD advantages of `redFSAuthDFShiftedDir2Paper j`. -/
theorem lemma11_df_shifted_dir2_paper {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E]
    [DecidableEq I] [Inhabited E] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l t q : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep l t A)] {true} ≤
      ∑ j ∈ Finset.range q, FSAEAD.advantage fs (redFSAuthDFShiftedDir2Paper cka prng fs lam qep j l t A) := by
  let mo : Mode := ⟨false, some (l - 1), t⟩
  refine le_trans (branch_redPRNGAuthDFShiftedDir2Paper_le_localAuthDFShiftedDir2Paper cka prng fs lam qep l t A) ?_
  have hfs : ∀ j, redFSAuthDFShiftedDir2Paper cka prng fs lam qep j l t A =
      (runFSG cka prng fs lam mo
        (implEDFShiftedB1 l (hooksFS cka prng fs 0 mo j) 2 qep fs.maxSkip t (moAuth mo).cfg (moAuth mo).policy)
        j A >>= fun _ => sampleT Bool) := fun j => by
    simp only [redFSAuthDFShiftedDir2Paper, engRunDFShiftedDir2Paper, implEDFShiftedDir2Paper,
      implEDFShiftedB1, runFSG, Mode.cfg, Mode.policy, mo]
    congr 1; congr 1; funext ⟨vp, h⟩
    cases vp with | none => rfl | some vAB => rcases vAB with ⟨vA, vB⟩; rfl
  simp_rw [hfs]
  change 𝒟[locAuthG cka prng fs lam 0 mo
      (implEDFShiftedB1 l (hooksLocal cka prng fs mo) 2 qep fs.maxSkip mo.tStar (moAuth mo).cfg (moAuth mo).policy)
      (moAuth mo).policy A] {true} ≤ _
  simp only [implEDFShiftedB1_eq_gen]
  exact localAuthDFGen_le_sum_fsWinDFGen cka prng fs lam 0 qep mo
    (fun s Q => s.corrAllowedPaper Q) (fun s Q => afterCorrShifted l s Q)
    (corrGFactsShifted 0 l) (corrGLFSFactsShifted fs 0 qep l) (trivB1 mo.tStar) (trivB1 mo.tStar) 2
    (fun j k_fs P c esL' esF' st' s₁L s₁F ht => by
      rw [vRecvTail_recvPost_congr (hk₁ := hooksLocalFixed cka prng fs mo j k_fs)
            (hk₂ := hooksLocalFixed cka prng fs (moAuth mo) j k_fs) rfl rfl,
          vRecvTail_recvPost_congr (hk₁ := hooksFS cka prng fs 0 mo j)
            (hk₂ := hooksFS cka prng fs 0 (moAuth mo) j) rfl rfl,
          ← injectTailB1_eq_recvPost qep mo _ P c s₁L esL',
          ← injectTailB1_eq_recvPost qep mo _ P c s₁F esF']
      exact leComp_injectTailB1 cka prng fs qep (moAuth mo) j k_fs rfl P c ht) A hq

end CryptoGames.SM.Construction.DeliverForge
