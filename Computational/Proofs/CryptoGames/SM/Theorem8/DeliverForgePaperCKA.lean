/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9
import VCVio.OracleComp.EvalDist.Measure

/-!
# `DeliverForgePaper` Lemma 9 and Stage-2 Bucket Game

Proves `lemma9_df_paper` and defines the Stage-2 `(tL, par)` bucket game & CKA hop under
`corrAllowedPaper`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge.AuthL9DF

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL9

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

/-- Bounds `forgeGuessedAdvantagePaper` at `(tL, t)` by the real-world CKA branch of
`redCKAAuthDFPaper`. -/
theorem lemma9_df_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGuessedAdvantagePaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFPaper cka prng fs lam Δcka qep tL t A)] {true} := by
  have hfull : fullImplBaseDFPaper (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth t) =
      fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth t)
        (fun s P => s.corrAllowedPaper P) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have himpl : implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Config.auth t) ⟨true, tL, t⟩ (fun s P => s.corrAllowedPaper P) =
      implEDFPaper (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
        (Config.auth t) ⟨true, tL, t⟩ := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have h := lemma9_dfG cka prng fs lam Δcka qep hc tL t (fun s P => s.corrAllowedPaper P) (fun _ _ _ => rfl)
    _ himpl A
  refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
    (le_trans h (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka Δcka (healEpoch tL) false adv] {true}) ?_)))
  · unfold forgeGameGuessedPaper runBaseDFPaper; rw [hfull]; simp only [bind_assoc]
  · unfold redCKAAuthDFPaper authSimDFPaper engRunDFPaper
    simp only [bind_assoc]; congr 1; funext ⟨vs, h⟩
    rcases vs with _ | ⟨vA, vB⟩
    · simp
    · simp only [pure_bind, bind_assoc]; rfl

end CryptoGames.SM.Construction.DeliverForge.AuthL9DF

/-! ## Stage-2 bucket game under `corrAllowedPaper` -/

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine

section BucketGamePaper

variable {Key St Msg Coins T E : Type} [DecidableEq Msg] [DecidableEq T] [DecidableEq E]

@[expose] def fullImplBaseDFPaperBucket (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Coins] (sameHdr : (Header T × E) → (Header T × E) → Bool)
    (tL : Option ℕ) (par : Bool) :
    QueryImpl (unifSpec + specDF St Msg Coins (Header T × E))
      (StateT (GameState St Msg (Header T × E) × Option ℕ) ProbComp) :=
  withWinEpDF (fun c => c.1.1) GameState.win
    (fullImplBaseDFPaper sm (2 + Δcka) qep sameHdr (bucketAuthCfg Δcka tL par))

/-- Single-win Stage-2 `(tL, par)` bucket authenticity game under `corrAllowedPaper`. -/
@[expose] def forgeGameBucketPaper (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ProbComp Bool := do
  let k ← $ᵗ Key
  let (_, (s, winEp)) ←
    (simulateQ (fullImplBaseDFPaperBucket sm Δcka qep sameHdr tL par) B).run (initState sm k false, none)
  return match winEp with
    | none => false
    | some tWin => s.win && authLosingConditionsAvoided (2 + Δcka) tL tWin s

@[expose] noncomputable def forgeBucketAdvantagePaper (sm : SMScheme Key St Msg Coins (Header T × E))
    (Δcka qep : ℕ) [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ℝ≥0∞ :=
  𝒟[forgeGameBucketPaper sm Δcka qep sameHdr tL par B] {true}

end BucketGamePaper

section BucketEnginePaper

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]

/-- Bucket engine `corr` oracle under `corrAllowedPaper`. -/
@[expose] def corrEPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(es.g.corrAllowedPaper P) then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

/-- Underlying 6-oracle `DeliverForgePaper` bucket engine implementation on `EState`. -/
@[expose] def implEDFPaperBucketRaw {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := transmitEBucket hk Δ qep
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := challEBucket
  let iSpec : QueryImpl (spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂)
      (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEPaperBucket hk)
  let iDf : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd iSpec iDf)

/-- Extended 6-oracle `DeliverForgePaper` bucket engine implementation on `EState × Option ℕ`. -/
@[expose] def implEDFPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ) (TComp tspec)) :=
  withWinEpDF (fun c => c.1.1) (fun es => es.g.win) (implEDFPaperBucketRaw hk Δ qep maxSkip cfg)

/-- Run an extended `AdversaryDF` in the paper bucket engine (`implEDFPaperBucket`). -/
@[expose] def engRunDFPaperBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (b : Bool) (A : AdversaryDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) :
    TComp tspec (Option (Bool × (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ))) := do
  let (vs, h) ← init.run h₀
  match vs with
  | none => return none
  | some (vA, vB) =>
    let g : Ctx Γv T Sv SSv RSv M E := { st := fun | .A => vA | .B => vB, b := b }
    let res ← (simulateQ (implEDFPaperBucket hk Δ qep maxSkip cfg) A).run ({ g, h }, none)
    return some res

/-- Paper bucket authenticity outcome: `authOutBucket Δ tL st`. -/
@[expose] def authOutBucketPaper {VPt Msg C HS : Type} [DecidableEq Msg] [DecidableEq C]
    (Δ : ℕ) (tL : Option ℕ) (st : EState VPt Msg C HS × Option ℕ) : Bool :=
  authOutBucket Δ tL st

/-- Stage-2 `(tL, par)` bucket CKA authenticity reduction `B_cka_u` under `corrAllowedPaper`. -/
@[expose] def redCKAAuthDFPaperBucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from do
  let r ← engRunDFPaperBucket (hooksCKABucket cka prng fs Δcka tL par)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
    (initCKA cka prng fs lam ⟨true, tL, 0⟩) {} false A
  return match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st

theorem lemma9_df_paper_bucket [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantagePaper (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} := by
  have hfull : fullImplBaseDFPaperBucket (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par =
      fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par
        (fun s P => s.corrAllowedPaper P) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have himpl : implEDFBucketG (hooksCKABucket cka prng fs Δcka tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) (fun s P => s.corrAllowedPaper P) =
      implEDFPaperBucket (hooksCKABucket cka prng fs Δcka tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have h := lemma9_df_bucket_gen cka prng fs lam Δcka qep hc hΔ tL par
    (fun s P => s.corrAllowedPaper P) (fun _ _ _ => rfl) _ himpl A
  refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
    (le_trans h (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka Δcka (healEpoch tL) false adv] {true}) ?_)))
  · unfold forgeGameBucketPaper; rw [hfull]; congr 1
  · unfold redCKAAuthDFPaperBucket engRunDFPaperBucket authOutBucketPaper
    simp only [bind_assoc]; congr 1; funext ⟨vs, h⟩
    rcases vs with _ | ⟨vA, vB⟩
    · simp
    · simp only [pure_bind, bind_assoc]; rfl

/-- Stage-2 `(tL, par)` bucket CKA hop (`lemma9_df_paper_bucket` + CKA triangle inequality). -/
theorem forgeBucketAdvantagePaper_le_cka_add_branch_true [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantagePaper (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      CKA.advantage cka Δcka (healEpoch tL)
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A) +
      𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} := by
  refine (lemma9_df_paper_bucket cka prng fs lam Δcka qep hc hΔ tL par A).trans ?_
  rw [CKA.advantage_eq_boolDist, add_comm, Measure.boolDist_comm]
  exact Measure.apply_true_le_add_boolDist _ _

end BucketEnginePaper

end CryptoGames.SM.Construction.DeliverForge
