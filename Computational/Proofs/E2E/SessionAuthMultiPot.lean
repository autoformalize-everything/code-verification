/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthHooksPot

/-!
# Per-Session Query Bounds for Multi-Session Stage-2 `DeliverForgePaper` Reductions

Establishes the `min (2 * q) (q + 2)` and `2 * q` per-session `FSMultiSpec` query bounds for
`redFSAuthDFShiftedPaperMultiGen`, `redFSAuthDFPaperMulti`, `redFSAuthDFPaperMultiBucket`,
and `redFSAuthDFPaperMultiBucketMode`. -/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiPot

public section

open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.FSAEAD (
  transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.SM (specDF)
open _root_.CryptoGames.SM.Engine (EState VP authOut TComp coinsE)
open _root_.CryptoGames.SM.Construction (PartyState Header Mode sampleT
  FSMultiSpec FSMultiState FSMultiBook hooksFSMulti rootFSMulti initFSMultiRaw
  liftFSMulti lookupMultiF regSessMulti regSessOptMulti
  FSMultiDFBucketState hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  rootFSMultiDFBucketPaper initFSMultiDFBucketPaper liftFSMultiDFBucket lookupMultiDFBucketF
  regSessMultiDFBucket regSessOptMultiDFBucket isHonestHdrFSMultiDFBucket
  bucketAuthCfgGen runFSMultiDFPaper
  redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen
  redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (SchemeAdversaryDF
  MakesAtMostQueriesDF implEDFPaper implEDFShiftedPaperGen engRunDFPaperBucket
  engRunDFPaperBucketMode authOutBucket implEDFPaperBucket implEDFPaperBucketMode
  implEDFPaperBucketRaw withWinEpDF withWinEpDFMode)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  runFSMultiDFShiftedPaper redFSAuthDFShiftedPaperMultiGen)
open Computational.Proofs.E2E.SessionAuthHooksPot (
  PotBound potBound_simulateQ_run isQueryBoundP_simulateQ_run_of_zero_inr
  ShallowHooksPot coinsE_pot implEDFShiftedPaperGen_inr_pot implEDFPaper_inr_pot
  implEDFPaperBucketRaw_inr_pot withWinEpDF_pot)

private theorem query_eq_liftM {ι : Type} {spec : OracleSpec.{0, 0} ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl

private theorem lift_inr_query_eq {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

private theorem sampleT_pot {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {P : (unifSpec + tspec).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] {f : α → ℕ} {b : ℕ} (hf : ∀ a, f a ≤ b) :
    PotBound P f (sampleT (tspec := tspec) α) b :=
  (PotBound.of_zero_queries hInl ($ᵗ α : ProbComp α) b).mono hf le_rfl

private theorem lift_sampleT_pot {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS : Type}
    (P : (unifSpec + tspec).Domain → Bool) (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] (f : HS → ℕ) (h : HS) :
    PotBound P (fun z => f z.2) ((StateT.lift (sampleT (tspec := tspec) α)).run h) (f h) := by
  rw [StateT.run_lift]
  exact (sampleT_pot hInl α (f := fun _ => f h) (fun _ => le_rfl)).bind fun _ _ hk =>
    PotBound.pure (by dsimp only; exact hk)

section PotHelpers

variable {SS RS T M E : Type}

private def sessPred (s : ℕ) : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool
  | .inl _ => false
  | .inr ⟨s', _⟩ => decide (s' = s)

private def potMulti {Sig K I : Type} (s : ℕ) (h : FSMultiState T Sig K I E) : ℕ :=
  if ((h.book s).getD {}).sCorr then 0 else 1

private def potBucket {Sig K I : Type} (s : ℕ) (h : FSMultiDFBucketState T Sig K I E) : ℕ :=
  if ((h.book s).getD {}).sCorr then 0 else 1

private theorem optCoins_pot {HS CCoins α : Type} [SampleableType CCoins]
    (s : ℕ) (f : HS → ℕ) (r : Option CCoins)
    (k : CCoins → StateT HS (TComp (FSMultiSpec SS RS T M E)) α) (h : HS)
    (hk : ∀ c h', PotBound (sessPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) s)
      (fun z => f z.2) ((k c).run h') (f h')) :
    PotBound (sessPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) s) (fun z => f z.2)
      ((match r with | some c => pure c >>= k | none => StateT.lift (sampleT CCoins) >>= k).run h)
      (f h) := by
  rcases r with _ | c
  · simp only [StateT.run_bind]
    exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) CCoins f h).bind fun ⟨c, h1⟩ _ hm =>
      (hk c h1).mono (fun _ => le_rfl) hm
  · simp only [pure_bind]; exact hk c h

private theorem liftFSMulti_run_q {Sig K I : Type} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiState T Sig K I E) :
    (liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx (liftM (OracleSpec.query q₀))).run h =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]; simp [liftFSMulti, StateT.run_lift]

private theorem liftFSMultiDFBucket_run_q {Sig K I : Type} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiDFBucketState T Sig K I E) :
    (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx (liftM (OracleSpec.query q₀))).run h =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]; simp [liftFSMultiDFBucket, StateT.run_lift]

private theorem liftQ_pot {HS : Type}
    (liftFn : ℕ → ∀ {α}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) α)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (pot : HS → ℕ) (s sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain) (h : HS) (b : ℕ) :
    PotBound (sessPred s) (fun z => b + pot z.2)
      ((liftFn sIdx (liftM (OracleSpec.query q₀))).run h)
      (b + (if sIdx = s then 1 else 0) + pot h) := by
  rw [hlift]
  by_cases hs : sIdx = s
  · subst hs; simp only [↓reduceIte]
    exact (PotBound.query_le_one (m := b + pot h) (by omega)).bind fun _ _ hk => PotBound.pure hk
  · simp only [hs, ↓reduceIte, Nat.add_zero]
    exact (PotBound.query_zero (b + pot h) (by simp [sessPred, hs])).bind fun _ _ hk => PotBound.pure hk

private theorem liftQ_eq {HS : Type}
    (liftFn : ℕ → ∀ {α}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) α)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (s : ℕ) (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain) (h : HS) (b : ℕ) :
    PotBound (sessPred s) (fun _ => b) ((liftFn s (liftM (OracleSpec.query q₀))).run h) (b + 1) := by
  rw [hlift]; exact (PotBound.query_le_one (m := b) (by omega)).bind fun _ _ hk => PotBound.pure hk

private theorem fsSendTail_pot {HS : Type}
    (liftFn : ℕ → ∀ {α}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) α)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (pot : HS → ℕ) (upd : E → HS → HS) (hupd : ∀ e h, pot (upd e h) = pot h)
    (s sIdx : ℕ) (hdr : Header T) (m : M) (pair : Option (M × M)) (h : HS) (rem : ℕ) :
    PotBound (sessPred s) (fun z : Option ((SS ⊕ ℕ) × E) × HS => rem + pot z.2)
      ((do
        let e? ← match pair with
          | some (m₀, m₁) => liftFn sIdx (challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
          | none => liftFn sIdx (transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
        match e? with
        | none => return (none : Option ((SS ⊕ ℕ) × E))
        | some e => modify (upd e); return some (.inr sIdx, e)).run h)
      (rem + (if sIdx = s then 1 else 0) + pot h) := by
  rcases pair with _ | ⟨m₀, m₁⟩ <;> ·
    simp only [StateT.run_bind, challengeQuery, transmitQuery, query_eq_liftM]
    refine (liftQ_pot liftFn hlift pot s sIdx _ h rem).bind fun ⟨e?, h2⟩ _ hm2 => ?_
    rcases e? with _ | e
    · simp only [StateT.run_pure]; exact PotBound.pure hm2
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact PotBound.pure (by dsimp only at hm2 ⊢; rw [hupd e h2]; exact hm2)

private theorem fsRecvTail_pot {HS : Type}
    (liftFn : ℕ → ∀ {α}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) α)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (pot : HS → ℕ) (cond : HS → ℕ → Bool) (updWin : HS → HS) (hwin : ∀ h, pot (updWin h) = pot h)
    (updDrop : ℕ → HS → HS) (hdrop : ∀ i h, pot (updDrop i h) = pot h)
    (s sIdx : ℕ) (isDel : Bool) (hdr : Header T) (e : E)
    (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E))) (h : HS) (rem : ℕ) :
    PotBound (sessPred s) (fun z : Option (Option ((RS ⊕ ℕ) × ℕ × M)) × HS => rem + pot z.2)
      ((do
        let res ← if isDel then
            liftFn sIdx (deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
          else
            liftFn sIdx (injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
        match res with
        | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
        | some .rejected => return some none
        | some (.accepted i mo') =>
          let s1 ← get
          if cond s1 i then modify updWin; return none
          else
            modify (updDrop i)
            match mo', rec with
            | some m, _ => return some (some (.inr sIdx, i, m))
            | none, some r => return some (some (.inr sIdx, i, r.msg))
            | none, none => return none).run h)
      (rem + (if sIdx = s then 1 else 0) + pot h) := by
  cases isDel <;> ·
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, deliverQuery, injectQuery, query_eq_liftM]
    refine (liftQ_pot liftFn hlift pot s sIdx _ h rem).bind fun ⟨res, h1⟩ _ hm1 => ?_
    rcases res with _ | (_ | ⟨i, mo'⟩)
    · simp only [StateT.run_pure]; exact PotBound.pure hm1
    · simp only [StateT.run_pure]; exact PotBound.pure hm1
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact PotBound.pure (by dsimp only at hm1 ⊢; rw [hwin h1]; exact hm1)
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        rcases mo' with _ | _ <;> rcases rec with _ | _ <;> simp only [StateT.run_pure] <;>
          exact PotBound.pure (by dsimp only at hm1 ⊢; rw [hdrop i h1]; exact hm1)

private theorem fsHookCorrGuard_pot {HS α : Type}
    (liftFn : ℕ → ∀ {β}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E β →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) β)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (pot : HS → ℕ) (hpot_le : ∀ h, pot h ≤ 1) (s sIdx : ℕ)
    (updCorr : HS → HS) (hcorr_eq : ∀ h, sIdx = s → pot (updCorr h) = 0)
    (hcorr_ne : ∀ h, sIdx ≠ s → pot (updCorr h) = pot h)
    (needCorr abortFlag : Bool) (h : HS) (rem : ℕ)
    (hneed_pot : needCorr = true → sIdx = s → pot h = 1)
    (tail : StateT HS (TComp (FSMultiSpec SS RS T M E)) (Option α))
    (htail : ∀ h', PotBound (sessPred s) (fun z => rem + pot z.2) (tail.run h')
      (rem + (if sIdx = s then 1 else 0) + pot h')) :
    PotBound (sessPred s) (fun z => rem + pot z.2)
      ((do
        let aborted ← if needCorr = true then
            if abortFlag = true then pure true
            else do
              match ← liftFn sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
                  (AssocData := Header T) (Message := M) (Ciphertext := E)) with
              | none => pure true
              | some _ => modify updCorr; pure false
          else pure false
        if !aborted = true then tail else pure none).run h)
      (rem + 1 + pot h) := by
  by_cases hneed : needCorr = true
  · simp only [hneed, ↓reduceIte]
    by_cases hab : abortFlag = true
    · simp only [hab, ↓reduceIte, pure_bind]; exact PotBound.pure (by dsimp only; omega)
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, corruptSenderQuery, query_eq_liftM]
      by_cases hs : sIdx = s
      · subst hs; have hp1 := hneed_pot hneed rfl
        refine ((liftQ_eq liftFn hlift sIdx _ h (rem + 1)).mono (fun _ => le_rfl) (by omega)).bind
          fun ⟨o, h1⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [pure_bind]
          have := hpot_le h1; exact PotBound.pure (by dsimp only at hm1 ⊢; omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          exact (htail (updCorr h1)).mono (fun _ => le_rfl) (by simp only [↓reduceIte, hcorr_eq h1 rfl]; omega)
      · refine ((liftQ_pot liftFn hlift pot s sIdx _ h (rem + 1)).mono (fun _ => le_rfl)
          (by simp only [hs, ↓reduceIte]; omega)).bind fun ⟨o, h1⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [pure_bind]
          exact PotBound.pure (by dsimp only at hm1 ⊢; omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          exact (htail (updCorr h1)).mono (fun _ => le_rfl)
            (by simp only [hs, ↓reduceIte, hcorr_ne h1 hs] at hm1 ⊢; omega)
  · simp only [hneed, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact (htail h).mono (fun _ => le_rfl) (by split_ifs <;> omega)

private theorem fsRevealCorr_pot {HS α : Type}
    (liftFn : ℕ → ∀ {β}, _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E β →
      StateT HS (TComp (FSMultiSpec SS RS T M E)) β)
    (hlift : ∀ sIdx q₀ h,
      (liftFn sIdx (liftM (OracleSpec.query q₀))).run h =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)))
    (pot : HS → ℕ) (updCorr : HS → HS) (hcorr_le : ∀ h, pot (updCorr h) ≤ pot h)
    (s sIdx : ℕ) (h : HS) (rem : ℕ) (onOk : SS → StateT HS (TComp (FSMultiSpec SS RS T M E)) (Option α))
    (hpost : ∀ ss h', PotBound (sessPred s) (fun z => rem + pot z.2) ((onOk ss).run h') (rem + pot h')) :
    PotBound (sessPred s) (fun z => rem + pot z.2)
      ((do
        match ← liftFn sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
            (AssocData := Header T) (Message := M) (Ciphertext := E)) with
        | none => pure none
        | some ss => modify updCorr; onOk ss).run h)
      (rem + 1 + pot h) := by
  simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM]
  refine ((liftQ_pot liftFn hlift pot s sIdx _ h rem).mono (fun _ => le_rfl) (by split_ifs <;> omega)).bind
    fun ⟨o, h1⟩ _ hm1 => ?_
  rcases o with _ | ss
  · simp only [StateT.run_pure]; exact PotBound.pure hm1
  · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
    exact (hpost ss (updCorr h1)).mono (fun _ => le_rfl) (by dsimp only at hm1 ⊢; have := hcorr_le h1; omega)

private theorem lookupMultiF_pot {Sig K I : Type} [DecidableEq I] [SampleableType K]
    (s : ℕ) (f : FSMultiState T Sig K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiState T Sig K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (Ik : I) (h : FSMultiState T Sig K I E) :
    PotBound (sessPred s) (fun z => f z.2) ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h) (f h) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some _ => simp only [StateT.run_pure]; exact PotBound.pure le_rfl
  | none =>
    simp only [StateT.run_bind]
    exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) K f h).bind fun ⟨_, h1⟩ _ hm => by
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]
      refine PotBound.pure ?_; dsimp only at hm ⊢; exact le_trans (le_of_eq (hf _ h1 rfl)) hm

private theorem regSessMulti_pot {Sig K I : Type} [DecidableEq I]
    (s : ℕ) (f : FSMultiState T Sig K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiState T Sig K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (Ik : I) (h : FSMultiState T Sig K I E) :
    PotBound (sessPred s) (fun z => f z.2) ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h) (f h) := by
  unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · simp only [StateT.run_pure]; exact PotBound.pure le_rfl
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    refine PotBound.pure ?_; dsimp only; exact le_of_eq (hf _ h rfl)

private theorem regSessOptMulti_pot {Sig K I : Type} [DecidableEq I]
    (s : ℕ) (f : FSMultiState T Sig K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiState T Sig K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (sid : Option I) (h : FSMultiState T Sig K I E) :
    PotBound (sessPred s) (fun z => f z.2) ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h) (f h) := by
  cases sid with
  | none => simp only [regSessOptMulti, StateT.run_pure]; exact PotBound.pure le_rfl
  | some Ik => simp only [regSessOptMulti, StateT.run_map]; exact (regSessMulti_pot s f hf Ik h).map fun _ => le_rfl

private theorem rootFSMulti_pot {KR RSt K I : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (t : ℕ) (Ik : I) (σ : RSt)
    (s : ℕ) (f : FSMultiState T RSt K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiState T RSt K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (h : FSMultiState T RSt K I E) :
    PotBound (sessPred s) (fun z => f z.2)
      ((rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo t Ik σ).run h) (f h) := by
  unfold rootFSMulti; split
  · simp only [StateT.run_pure]; exact PotBound.pure le_rfl
  · split
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) I f h).bind fun ⟨_, h1⟩ _ hm =>
          ((lift_sampleT_pot (sessPred s) (fun _ => rfl) K f h1).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 =>
            PotBound.pure hm2
      · simp only [StateT.run_bind]; exact (lookupMultiF_pot s f hf Ik h).bind fun _ _ hm => PotBound.pure hm
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) I f h).bind fun _ _ hm => PotBound.pure hm
      · simp only [StateT.run_pure]; exact PotBound.pure le_rfl

private theorem potMulti_update_nonCorr {Sig K I : Type} (s sIdx : ℕ) (h : FSMultiState T Sig K I E)
    (b' : FSMultiBook T E) (hb : b'.sCorr = ((h.book sIdx).getD {}).sCorr) :
    potMulti s { h with book := Function.update h.book sIdx (some b') } = potMulti s h := by
  by_cases hs : sIdx = s
  · subst hs; simp [potMulti, Function.update_self, hb]
  · simp [potMulti, Function.update_of_ne (Ne.symm hs)]

private theorem potBucket_update_nonCorr {Sig K I : Type} (s sIdx : ℕ) (h : FSMultiDFBucketState T Sig K I E)
    (b' : FSMultiBook T E) (hb : b'.sCorr = ((h.book sIdx).getD {}).sCorr) :
    potBucket s { h with book := Function.update h.book sIdx (some b') } = potBucket s h := by
  by_cases hs : sIdx = s
  · subst hs; simp [potBucket, Function.update_self, hb]
  · simp [potBucket, Function.update_of_ne (Ne.symm hs)]

private theorem hooksFSMulti_shallowHooksPot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (gMain la : Bool) (s : ℕ) :
    ShallowHooksPot (sessPred s) (potMulti s) (hooksFSMulti cka prng fs Δcka mo gMain la) where
  inl_false _ := rfl
  startSend_pot _ _ t γ σ r h rem := by
    dsimp only [hooksFSMulti]
    have hbk : ∀ h₁ h₂ : FSMultiState T RSt K I E, h₁.book = h₂.book → rem + potMulti s h₁ = rem + potMulti s h₂ :=
      fun _ _ hb => by simp [potMulti, hb]
    refine optCoins_pot s (fun x => rem + potMulti s x) r _ h fun coins h1 => ?_
    simp only [StateT.run_bind]
    refine (rootFSMulti_pot prng mo t (cka.send γ coins).2.2 σ s _ hbk h1).bind fun ⟨⟨_, _, sid⟩, h2⟩ _ hm2 => ?_
    refine ((regSessOptMulti_pot s _ hbk sid h2).mono (fun _ => le_rfl) hm2).bind fun _ _ hm3 => ?_
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    exact PotBound.pure (by dsimp only [potMulti] at hm3 ⊢; exact hm3)
  startRecv_pot _ _ t γ σ Tn h rem := by
    dsimp only [hooksFSMulti]
    have hbk : ∀ h₁ h₂ : FSMultiState T RSt K I E, h₁.book = h₂.book → rem + potMulti s h₁ = rem + potMulti s h₂ :=
      fun _ _ hb => by simp [potMulti, hb]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · exact PotBound.pure le_rfl
    · split
      · exact PotBound.pure le_rfl
      · split
        · split
          · exact PotBound.pure le_rfl
          · simp only [StateT.run_bind]
            exact (lookupMultiF_pot s _ hbk (cka.receive γ Tn).2 h).bind fun ⟨_, h1⟩ _ hm1 =>
              ((regSessMulti_pot s _ hbk (cka.receive γ Tn).2 h1).mono (fun _ => le_rfl) hm1).bind
                fun _ _ hm2 => PotBound.pure hm2
        · exact PotBound.pure le_rfl
  fsSend_pot _ _ _ ssv hdr m pair h rem := by
    let lf := fun sIdx {α} => liftFSMulti (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMulti]; rcases ssv with _ | sIdx
    · exact PotBound.pure (by dsimp only; omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsHookCorrGuard_pot lf liftFSMulti_run_q (potMulti s) (fun _ => by dsimp [potMulti]; split <;> omega) s sIdx
        (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
        (fun st hs => by subst hs; simp [potMulti, Function.update_self])
        (fun st hne => by simp [potMulti, Function.update_of_ne (Ne.symm hne)])
        _ la h rem (fun hneed hs => by rw [← hs]; cases hb : ((h.book sIdx).getD {}).sCorr <;> simp [potMulti, hb] at hneed ⊢) _ fun h' => by
        refine fsSendTail_pot lf liftFSMulti_run_q (potMulti s) _ ?_ s sIdx hdr m pair h' rem
        intro _ st; exact potMulti_update_nonCorr s sIdx st _ rfl
  fsRecv_pot _ _ _ rsv hdr e rec h rem := by
    let lf := fun sIdx {α} => liftFSMulti (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMulti]; rcases rsv with _ | sIdx
    · exact PotBound.pure (by dsimp only; omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsHookCorrGuard_pot lf liftFSMulti_run_q (potMulti s) (fun _ => by dsimp [potMulti]; split <;> omega) s sIdx
        (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
        (fun st hs => by subst hs; simp [potMulti, Function.update_self])
        (fun st hne => by simp [potMulti, Function.update_of_ne (Ne.symm hne)])
        _ la h rem (fun hneed hs => by rw [← hs]; cases hb : ((h.book sIdx).getD {}).sCorr <;> simp [potMulti, hb] at hneed ⊢) _ fun h' => by
        refine fsRecvTail_pot lf liftFSMulti_run_q (potMulti s) _ _ ?_ _ ?_ s sIdx _ hdr e rec h' rem
        · intro _; rfl
        · intro _ st; exact potMulti_update_nonCorr s sIdx st _ rfl
  commit_pot _ _ _ _ _ _ := PotBound.pure le_rfl
  reveal_pot _ _ vp h rem := by
    let lf := fun sIdx {α} => liftFSMulti (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMulti]; rcases vp.vS with _ | (_ | sIdx)
    · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by dsimp only; omega)
    · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by dsimp only; omega)
    · cases la
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine fsRevealCorr_pot lf liftFSMulti_run_q (potMulti s)
          (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
          (fun st => by by_cases hs : sIdx = s <;> [subst hs; skip] <;> simp [potMulti, Function.update_self, Function.update_of_ne, Ne.symm, *])
          s sIdx h rem _ fun _ _ => by split_ifs <;> exact PotBound.pure le_rfl
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact PotBound.pure (by dsimp only; omega)

private theorem regSessMultiDFBucket_book {RSt K I : Type} [DecidableEq I]
    (L : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : I) (s : FSMultiDFBucketState T RSt K I E) :
    (regSessMultiDFBucket L tL t0 ik s).2.book = s.book := by unfold regSessMultiDFBucket; dsimp only; split <;> rfl

private theorem regSessOptMultiDFBucket_book {RSt K I : Type} [DecidableEq I]
    (L : ℕ) (tL : Option ℕ) (t0 : ℕ) (sid : Option I) (s : FSMultiDFBucketState T RSt K I E) :
    (regSessOptMultiDFBucket L tL t0 sid s).2.book = s.book := by
  cases sid with | none => rfl | some ik => exact regSessMultiDFBucket_book L tL t0 ik s

private theorem lookupMultiDFBucketF_pot {RSt K I : Type} [DecidableEq I] [SampleableType K] (s : ℕ)
    (f : FSMultiDFBucketState T RSt K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiDFBucketState T RSt K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (t0 : ℕ) (ik : I) (h : FSMultiDFBucketState T RSt K I E) :
    PotBound (sessPred s) (fun z => f z.2)
      ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) (f h) := by
  unfold lookupMultiDFBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => simp only [StateT.run_pure]; exact PotBound.pure le_rfl
  | none =>
    simp only [StateT.run_bind]
    exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) K f h).bind fun ⟨_, h1⟩ _ hm => by
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]
      refine PotBound.pure ?_; dsimp only at hm ⊢; exact le_trans (le_of_eq (hf _ h1 rfl)) hm

private theorem rootFSMultiDFBucketPaper_pot {KR RSt K I : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) (s : ℕ)
    (f : FSMultiDFBucketState T RSt K I E → ℕ)
    (hf : ∀ h₁ h₂ : FSMultiDFBucketState T RSt K I E, h₁.book = h₂.book → f h₁ = f h₂)
    (h : FSMultiDFBucketState T RSt K I E) :
    PotBound (sessPred s) (fun z => f z.2)
      ((rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δbucket qep tL par t0 pl ik0 σ0).run h) (f h) := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · simp only [StateT.run_pure]; exact PotBound.pure le_rfl
  · split
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) I f h).bind fun ⟨_, h1⟩ _ hm =>
          ((lift_sampleT_pot (sessPred s) (fun _ => rfl) K f h1).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 =>
            PotBound.pure hm2
      · simp only [StateT.run_bind]
        exact (lookupMultiDFBucketF_pot s f hf t0 ik0 h).bind fun _ _ hm => PotBound.pure hm
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_pot (sessPred s) (fun _ => rfl) I f h).bind fun ⟨_, h1⟩ _ hm =>
          ((lift_sampleT_pot (sessPred s) (fun _ => rfl) K f h1).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 =>
            PotBound.pure hm2
      · simp only [StateT.run_pure]; exact PotBound.pure le_rfl

private theorem hooksFSMultiDFBucketPaper_shallowHooksPot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool) (s : ℕ) :
    ShallowHooksPot (sessPred s) (potBucket s)
      (hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la) where
  inl_false _ := rfl
  startSend_pot _ _ t0 γ0 σ0 r0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaper]
    have hbk : ∀ h₁ h₂ : FSMultiDFBucketState T RSt K I E,
        h₁.book = h₂.book → rem + potBucket s h₁ = rem + potBucket s h₂ :=
      fun _ _ hb => by simp [potBucket, hb]
    refine optCoins_pot s (fun x => rem + potBucket s x) r0 _ h fun coins h1 => ?_
    simp only [StateT.run_bind]
    refine (rootFSMultiDFBucketPaper_pot prng Δbucket qep tL par t0 _
      (cka.send γ0 coins).2.2 σ0 s _ hbk h1).bind fun _ _ hm2 => ?_
    simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
    exact PotBound.pure (by dsimp only [potBucket] at hm2 ⊢; rw [regSessOptMultiDFBucket_book]; exact hm2)
  startRecv_pot _ _ t0 γ0 σ0 tn0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaper]
    have hbk : ∀ h₁ h₂ : FSMultiDFBucketState T RSt K I E,
        h₁.book = h₂.book → rem + potBucket s h₁ = rem + potBucket s h₂ :=
      fun _ _ hb => by simp [potBucket, hb]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
    · exact PotBound.pure le_rfl
    · split
      · split
        · exact PotBound.pure le_rfl
        · split
          · exact PotBound.pure le_rfl
          · simp only [StateT.run_bind]
            refine (lookupMultiDFBucketF_pot s _ hbk t0 (cka.receive γ0 tn0).2 h).bind fun _ _ hm1 => ?_
            simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
            exact PotBound.pure (by dsimp only [potBucket] at hm1 ⊢; rw [regSessMultiDFBucket_book]; exact hm1)
      · exact PotBound.pure le_rfl
  fsSend_pot _ _ _ ssv hdr m pair h rem := by
    let lf := fun sIdx {α} => liftFSMultiDFBucket (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMultiDFBucketPaper]; rcases ssv with _ | sIdx
    · exact PotBound.pure (by dsimp only; omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsHookCorrGuard_pot lf liftFSMultiDFBucket_run_q (potBucket s) (fun _ => by dsimp [potBucket]; split <;> omega) s sIdx
        (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
        (fun st hs => by subst hs; simp [potBucket, Function.update_self])
        (fun st hne => by simp [potBucket, Function.update_of_ne (Ne.symm hne)])
        _ false h rem (fun hneed hs => by rw [← hs]; cases hb : ((h.book sIdx).getD {}).sCorr <;> simp [potBucket, hb] at hneed ⊢) _ fun h' => by
        refine fsSendTail_pot lf liftFSMultiDFBucket_run_q (potBucket s) _ ?_ s sIdx hdr m pair h' rem
        intro _ st; exact potBucket_update_nonCorr s sIdx st _ rfl
  fsRecv_pot _ _ _ rsv hdr e rec h rem := by
    let lf := fun sIdx {α} => liftFSMultiDFBucket (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMultiDFBucketPaper]; rcases rsv with _ | sIdx
    · exact PotBound.pure (by dsimp only; omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsHookCorrGuard_pot lf liftFSMultiDFBucket_run_q (potBucket s) (fun _ => by dsimp [potBucket]; split <;> omega) s sIdx
        (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
        (fun st hs => by subst hs; simp [potBucket, Function.update_self])
        (fun st hne => by simp [potBucket, Function.update_of_ne (Ne.symm hne)])
        _ false h rem (fun hneed hs => by rw [← hs]; cases hb : ((h.book sIdx).getD {}).sCorr <;> simp [potBucket, hb] at hneed ⊢) _ fun h' => by
        refine fsRecvTail_pot lf liftFSMultiDFBucket_run_q (potBucket s) _ _ ?_ _ ?_ s sIdx _ hdr e rec h' rem
        · intro _; rfl
        · intro _ st; exact potBucket_update_nonCorr s sIdx st _ rfl
  commit_pot _ _ _ _ _ _ := PotBound.pure le_rfl
  reveal_pot _ _ vp h rem := by
    let lf := fun sIdx {α} => liftFSMultiDFBucket (T := T) (Sig := RSt) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E) (α := α) sIdx
    dsimp only [hooksFSMultiDFBucketPaper]; rcases vp.vS with _ | (_ | sIdx)
    · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by dsimp only; omega)
    · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by dsimp only; omega)
    · refine fsRevealCorr_pot lf liftFSMultiDFBucket_run_q (potBucket s)
        (fun st => let b := (st.book sIdx).getD {}; { st with book := Function.update st.book sIdx (some { b with sCorr := true }) })
        (fun st => by by_cases hs : sIdx = s <;> [subst hs; skip] <;> simp [potBucket, Function.update_self, Function.update_of_ne, Ne.symm, *])
        s sIdx h rem _ fun _ _ => by split_ifs <;> exact PotBound.pure le_rfl

private theorem initFSMultiRaw_pot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (b : Bool) (s n : ℕ) :
    PotBound (sessPred s) (fun _ => n) (initFSMultiRaw cka prng fs lam mo b) n := by
  unfold initFSMultiRaw
  refine (sampleT_pot (fun _ => rfl) KR (f := fun _ => n) (fun _ => le_rfl)).bind fun kr _ hm1 => ?_
  refine ((sampleT_pot (fun _ => rfl) KC (f := fun _ => n) (fun _ => le_rfl)).mono (fun _ => le_rfl) hm1).bind fun _ _ hm2 => ?_
  refine ((rootFSMulti_pot (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo 0 lam
    (prng.init kr) s (fun _ => n) (fun _ _ _ => rfl) ({} : FSMultiState T RSt K I E)).mono
    (fun _ => le_rfl) hm2).bind fun ⟨⟨_, _, sid⟩, h1⟩ _ hm3 => ?_
  exact ((regSessOptMulti_pot (SS := SS) (RS := RS) (M := M) s (fun _ => n) (fun _ _ _ => rfl)
    sid h1).mono (fun _ => le_rfl) hm3).bind fun _ _ hm4 => PotBound.pure hm4

private theorem initFSMultiDFBucketPaper_pot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (s n : ℕ) :
    PotBound (sessPred s) (fun _ => n)
      ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run
        ({} : FSMultiDFBucketState T RSt K I E)) n := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  refine (lift_sampleT_pot (sessPred s) (fun _ => rfl) KR (fun _ => n) ({} : FSMultiDFBucketState T RSt K I E)).bind fun ⟨kr, h1⟩ _ hm1 => ?_
  refine ((lift_sampleT_pot (sessPred s) (fun _ => rfl) KC (fun _ => n) h1).mono (fun _ => le_rfl) hm1).bind fun ⟨_, h2⟩ _ hm2 => ?_
  refine ((rootFSMultiDFBucketPaper_pot (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
    prng Δbucket qep tL par 0 false lam (prng.init kr) s (fun _ => n) (fun _ _ _ => rfl) h2).mono
    (fun _ => le_rfl) hm2).bind fun _ _ hm3 => ?_
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; exact PotBound.pure hm3

private theorem hq_to_isInrQuery {Γ RSt CCoins : Type} {q : ℕ}
    {A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E} (hq : MakesAtMostQueriesDF A q) :
    A.IsQueryBoundP (fun x => x.isRight = true) q := by
  unfold MakesAtMostQueriesDF at hq; convert hq using 1; funext x; rcases x with _ | _ <;> rfl

private theorem sessPred_min_of_raw {Γ RSt CCoins St : Type}
    (s q : ℕ) (pot : St → ℕ) (hpot : ∀ st, pot st ≤ 1)
    (init : TComp (FSMultiSpec SS RS T M E) St)
    (hinit : ∀ n, PotBound (sessPred s) (fun _ => n) init n)
    (impl : QueryImpl (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (StateT St (TComp (FSMultiSpec SS RS T M E))))
    (hInl0 : ∀ u st, PotBound (sessPred s) (fun _ => 0) ((impl (.inl u)).run st) 0)
    (hInl : ∀ u st rem, PotBound (sessPred s) (fun z => rem + pot z.2) ((impl (.inl u)).run st) (rem + pot st))
    (hInr : ∀ qr st rem, PotBound (sessPred s) (fun z => rem + pot z.2) ((impl (.inr qr)).run st) (rem + 1 + pot st))
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q)
    (outFn : Bool × St → Bool) :
    (init >>= fun st => (simulateQ impl A).run st >>= fun z => pure (outFn z)).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  suffices h : (_ : TComp (FSMultiSpec SS RS T M E) Bool).IsQueryBoundP (fun x => sessPred s x = true) (min (2 * q) (q + 2)) by
    convert h using 1; funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  have hq' := hq_to_isInrQuery hq
  rcases q with _ | q'
  · refine (isQueryBoundP_bind (m := 0) (hinit 0).to_isQueryBoundP fun st _ =>
      isQueryBoundP_bind (isQueryBoundP_simulateQ_run_of_zero_inr (sessPred s) impl
        (fun u st => (hInl0 u st).to_isQueryBoundP) A hq' st) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  · refine ((hinit (q' + 2)).bind (post := fun _ => 0) fun st _ hm =>
      ((potBound_simulateQ_run (sessPred s) pot impl hInl hInr (q' + 1) A hq' st).mono
        (fun _ => Nat.zero_le _) (by have := hpot st; omega)).bind fun _ m2 _ =>
        PotBound.pure (Nat.zero_le m2)).to_isQueryBoundP.mono (by omega)

private theorem sessPred_min_of_bucket {Γ RSt CCoins HS St : Type}
    (s q : ℕ) (pot : St → ℕ) (hpot : ∀ st, pot st ≤ 1)
    (init : TComp (FSMultiSpec SS RS T M E) (Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) × HS))
    (hinit : ∀ n, PotBound (sessPred s) (fun _ => n) init n)
    (mkSt : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) → VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) → HS → St)
    (impl : QueryImpl (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (StateT St (TComp (FSMultiSpec SS RS T M E))))
    (hInl0 : ∀ u st, PotBound (sessPred s) (fun _ => 0) ((impl (.inl u)).run st) 0)
    (hInl : ∀ u st rem, PotBound (sessPred s) (fun z => rem + pot z.2) ((impl (.inl u)).run st) (rem + pot st))
    (hInr : ∀ qr st rem, PotBound (sessPred s) (fun z => rem + pot z.2) ((impl (.inr qr)).run st) (rem + 1 + pot st))
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q)
    (outFn : Bool × St → Bool) :
    (init >>= fun ⟨vs, h⟩ => match vs with
      | none => pure false
      | some (vA, vB) => (simulateQ impl A).run (mkSt vA vB h) >>= fun z => pure (outFn z)).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  suffices h : (_ : TComp (FSMultiSpec SS RS T M E) Bool).IsQueryBoundP (fun x => sessPred s x = true) (min (2 * q) (q + 2)) by
    convert h using 1; funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  have hq' := hq_to_isInrQuery hq
  rcases q with _ | q'
  · refine (isQueryBoundP_bind (m := 0) (hinit 0).to_isQueryBoundP fun ⟨vs, h⟩ _ => ?_).mono (by omega)
    rcases vs with _ | ⟨vA, vB⟩
    · exact isQueryBoundP_pure _ _ 0
    · exact isQueryBoundP_bind (isQueryBoundP_simulateQ_run_of_zero_inr (sessPred s) impl
        (fun u st => (hInl0 u st).to_isQueryBoundP) A hq' (mkSt vA vB h)) fun _ _ => isQueryBoundP_pure _ _ 0
  · refine ((hinit (q' + 2)).bind (post := fun _ => 0) fun ⟨vs, h⟩ m hm => ?_).to_isQueryBoundP.mono (by omega)
    rcases vs with _ | ⟨vA, vB⟩
    · exact PotBound.pure (Nat.zero_le m)
    · exact ((potBound_simulateQ_run (sessPred s) pot impl hInl hInr (q' + 1) A hq' (mkSt vA vB h)).mono
        (fun _ => Nat.zero_le _) (by have := hpot (mkSt vA vB h); omega)).bind fun _ m2 _ =>
        PotBound.pure (Nat.zero_le m2)

private theorem hooksFSMultiDFBucketPaperMode_shallowHooksPot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool) (s : ℕ) :
    ShallowHooksPot (sessPred s) (potBucket s)
      (hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la) where
  inl_false _ := rfl
  startSend_pot := (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).startSend_pot
  startRecv_pot ctx P t0 γ0 σ0 tn0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
    · exact (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).startRecv_pot
        ctx P t0 γ0 σ0 tn0 h rem
    · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]; split
      · exact PotBound.pure le_rfl
      · split <;> exact PotBound.pure le_rfl
  fsSend_pot := (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).fsSend_pot
  fsRecv_pot := (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).fsRecv_pot
  commit_pot := (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).commit_pot
  reveal_pot ctx P vp h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · exact PotBound.pure (by dsimp only; omega)
      · exact (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).reveal_pot
          ctx P vp h rem
    · exact (hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s).reveal_pot
        ctx P vp h rem

private theorem withWinEpDFMode_pot {St Msg Coins T' E' VPt HS ι : Type}
    {tspec : OracleSpec.{0, 0} ι} {P : (unifSpec + tspec).Domain → Bool} {pot : HS → ℕ}
    (gMain : Bool) (isHonestHdr : HS → Header T' → Bool) (epOf : VPt → ℕ)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins (Header T' × E'))
      (StateT (EState VPt Msg (Header T' × E') HS) (TComp tspec)))
    (t : (unifSpec + specDF St Msg Coins (Header T' × E')).Domain)
    (st : EState VPt Msg (Header T' × E') HS × Option ℕ) {rem b : ℕ}
    (h : PotBound P (fun z => rem + pot z.2.h) ((impl t).run st.1) b) :
    PotBound P (fun z => rem + pot z.2.1.h)
      ((withWinEpDFMode gMain isHonestHdr epOf impl t).run st) b := by
  cases gMain
  · unfold withWinEpDFMode; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [StateT.run_mk]
    exact h.bind fun ⟨_, _⟩ _ hk => PotBound.pure (by dsimp only at hk ⊢; exact hk)
  · unfold withWinEpDFMode; simp only [↓reduceIte]
    exact withWinEpDF_pot (pot := fun es => pot es.h) (rem := rem) _ _ impl t st h

end PotHelpers

section PublicBounds

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

/-- Per-session `min (2 * q) (q + 2)` query bound on `redFSAuthDFShiftedPaperMultiGen`. -/
theorem redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka qep l t : ℕ) (authH la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFShiftedPaperMultiGen cka prng fs lam Δcka qep l t authH la A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  have hkPot := hooksFSMulti_shallowHooksPot cka prng fs Δcka ⟨authH, some (l - 1), t⟩ false la s
  unfold redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper; rw [bind_assoc]
  convert sessPred_min_of_raw s q
    (fun es => potMulti s es.h) (fun _ => by dsimp [potMulti]; split <;> omega)
    (initFSMultiRaw cka prng fs lam ⟨authH, some (l - 1), t⟩ false)
    (fun n => initFSMultiRaw_pot cka prng fs lam _ false s n)
    (implEDFShiftedPaperGen (!authH) l _ (2 + Δcka) qep fs.maxSkip t
      (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy)
    (fun u st => coinsE_pot (pot := fun _ => 0) (fun _ => rfl) u st 0)
    (fun u st rem => coinsE_pot (fun _ => rfl) u st rem)
    (fun qr st rem => implEDFShiftedPaperGen_inr_pot hkPot (!authH) l (2 + Δcka) qep fs.maxSkip t _ _ qr st rem)
    A hq (fun (_, es) => if la then es.h.lfWin else authOut (2 + Δcka) (⟨true, some (l - 1), t⟩ : Mode).policy es) using 1
  funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

/-- Per-session `min (2 * q) (q + 2)` query bound on `redFSAuthDFPaperMulti`. -/
theorem redFSAuthDFPaperMulti_sess_isQueryBoundP_min
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMulti cka prng fs lam Δcka qep la tL t A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  have hkPot := hooksFSMulti_shallowHooksPot cka prng fs Δcka ⟨true, tL, t⟩ false la s
  unfold redFSAuthDFPaperMulti runFSMultiDFPaper; rw [bind_assoc]
  convert sessPred_min_of_raw s q
    (fun es => potMulti s es.h) (fun _ => by dsimp [potMulti]; split <;> omega)
    (initFSMultiRaw cka prng fs lam ⟨true, tL, t⟩ false)
    (fun n => initFSMultiRaw_pot cka prng fs lam _ false s n)
    (implEDFPaper _ (2 + Δcka) qep fs.maxSkip (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy)
    (fun u st => coinsE_pot (pot := fun _ => 0) (fun _ => rfl) u st 0)
    (fun u st rem => coinsE_pot (fun _ => rfl) u st rem)
    (fun qr st rem => implEDFPaper_inr_pot hkPot (2 + Δcka) qep fs.maxSkip _ _ qr st rem)
    A hq (fun (_, es) => if la then es.h.lfWin else authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy es) using 1
  funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

/-- Per-session `2 * q` query bound on `redFSAuthDFPaperMulti`. -/
theorem redFSAuthDFPaperMulti_sess_isQueryBoundP
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMulti cka prng fs lam Δcka qep la tL t A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (2 * q) :=
  (redFSAuthDFPaperMulti_sess_isQueryBoundP_min cka prng fs lam q Δcka qep tL t
    la A hq s).mono (Nat.min_le_left _ _)

/-- Per-session `min (2 * q) (q + 2)` query bound on `redFSAuthDFPaperMultiBucketGen`. -/
theorem redFSAuthDFPaperMultiBucket_sess_isQueryBoundP_min
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMultiBucket L cka prng fs lam Δcka Δbucket qep la tL par A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  let hk := hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la
  let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
  have hkPot := hooksFSMultiDFBucketPaper_shallowHooksPot L cka prng fs Δcka Δbucket qep tL par la s
  unfold redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketGen engRunDFPaperBucket implEDFPaperBucket
  rw [bind_assoc]
  have hrun := sessPred_min_of_bucket s q
    (fun st => potBucket s st.1.h) (fun _ => by dsimp [potBucket]; split <;> omega)
    ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run {})
    (fun n => initFSMultiDFBucketPaper_pot L cka prng fs lam Δbucket qep tL par s n)
    (fun vA vB h => (({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h } :
      EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E)), (none : Option ℕ)))
    (withWinEpDF (fun c => c.1.1) (fun es => es.g.win) rawImpl)
    (fun u st => withWinEpDF_pot (pot := fun _ => 0) (rem := 0) _ _ rawImpl (.inl u) st
      (coinsE_pot (pot := fun _ => 0) (fun _ => rfl) u st.1 0))
    (fun u st rem => withWinEpDF_pot (pot := fun es => potBucket s es.h) (rem := rem) _ _ rawImpl (.inl u) st
      (coinsE_pot (fun _ => rfl) u st.1 rem))
    (fun qr st rem => withWinEpDF_pot (pot := fun es => potBucket s es.h) (rem := rem) _ _ rawImpl (.inr qr) st
      (implEDFPaperBucketRaw_inr_pot hkPot (2 + Δcka) qep fs.maxSkip _ qr st.1 rem))
    A hq (fun (_, es, winEp) => if la then es.h.lfWin else authOutBucket (2 + Δcka) tL (es, winEp))
  convert hrun using 1
  · refine bind_congr fun ⟨vs, _⟩ => ?_; rcases vs with _ | ⟨_, _⟩ <;> [rfl; (simp [rawImpl, hk]; rfl)]
  · funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

/-- Per-session `min (2 * q) (q + 2)` query bound on `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_sess_isQueryBoundP_min_core
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (s : ℕ) :
    (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => (match x with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  let hk := hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la
  let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
  have hkPot := hooksFSMultiDFBucketPaperMode_shallowHooksPot L cka prng fs Δcka Δbucket qep gMain tL par la s
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode
  rw [bind_assoc]
  have hrun := sessPred_min_of_bucket s q
    (fun st => potBucket s st.1.h) (fun _ => by dsimp [potBucket]; split <;> omega)
    ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run {})
    (fun n => initFSMultiDFBucketPaper_pot L cka prng fs lam Δbucket qep tL par s n)
    (fun vA vB h => (({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h } :
      EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E)), (none : Option ℕ)))
    (withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur) rawImpl)
    (fun u st => withWinEpDFMode_pot (pot := fun _ => 0) (rem := 0) gMain _ _ rawImpl (.inl u) st
      (coinsE_pot (pot := fun _ => 0) (fun _ => rfl) u st.1 0))
    (fun u st rem => withWinEpDFMode_pot (pot := potBucket s) (rem := rem) gMain _ _ rawImpl (.inl u) st
      (coinsE_pot (fun _ => rfl) u st.1 rem))
    (fun qr st rem => withWinEpDFMode_pot (pot := potBucket s) (rem := rem) gMain _ _ rawImpl (.inr qr) st
      (implEDFPaperBucketRaw_inr_pot hkPot (2 + Δcka) qep fs.maxSkip _ qr st.1 rem))
    A hq (fun (_, es, winEp) => if la then es.h.lfWin else authOutBucket (2 + Δcka) tL (es, winEp))
  convert hrun using 1
  · refine bind_congr fun ⟨vs, _⟩ => ?_; rcases vs with _ | ⟨_, _⟩ <;> [rfl; (simp [rawImpl, hk]; rfl)]
  · funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

end PublicBounds

end

end Computational.Proofs.E2E.SessionAuthMultiPot
