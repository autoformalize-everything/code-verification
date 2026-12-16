/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthHooksPot

/-!
# Total Decryption-Query (`onAnySess fsInjQ ≤ q`) Bounds for Stage-2 Multi-Session Reductions

Proves `onAnySess fsInjQ ≤ q` for `redFSAuthDFShiftedPaperMultiGen` via `ShallowHooksPot`
(`SessionAuthHooksPot`). -/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiDec

public section

open OracleSpec OracleComp
open _root_.CryptoGames (CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.FSAEAD (
  transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.SM.Construction (Header Mode sampleT
  FSMultiSpec FSMultiState hooksFSMulti rootFSMulti initFSMultiRaw
  liftFSMulti lookupMultiF regSessMulti regSessOptMulti)
open _root_.CryptoGames.SM.Construction.DeliverForge (SchemeAdversaryDF MakesAtMostQueriesDF)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (onAnySess)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (fsInjQ)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  runFSMultiDFShiftedPaper redFSAuthDFShiftedPaperMultiGen)
open Computational.Proofs.E2E.SessionAuthHooksPot (
  PotBound potBound_simulateQ_run ShallowHooksPot coinsE_pot implEDFShiftedPaperGen_inr_pot)

private theorem lift_inr_query_eq {ι₁ ι₂ : Type}
    {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂} (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

private theorem query_eq_liftM {ι : Type} {spec : OracleSpec.{0, 0} ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl

private theorem hq_to_isRight {Γ T RSt SS RS M CCoins E : Type} {q : ℕ}
    {A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E} (hq : MakesAtMostQueriesDF A q) :
    A.IsQueryBoundP (fun x => x.isRight = true) q :=
  hq.of_imp fun x hx => by cases x <;> exact hx

section DecBound

variable {SS RS T M E : Type}

local notation "MSpec" => unifSpec + FSMultiSpec SS RS T M E

private def fsInjMultiPred : (MSpec).Domain → Bool
  | .inl _ => false
  | .inr ⟨_, .inr _⟩ => true
  | .inr ⟨_, .inl _⟩ => false

local notation "IPred" => fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)

private theorem fsInjMultiPred_inl (u : unifSpec.Domain) : IPred (.inl u) = false := rfl

private theorem sampleT_inj_pot (α : Type) [SampleableType α] (rem : ℕ) :
    PotBound IPred (fun _ => rem) (sampleT α) rem :=
  PotBound.of_zero_queries fsInjMultiPred_inl ($ᵗ α : ProbComp α) rem

private theorem lift_sampleT_inj_pot {HS : Type} (α : Type) [SampleableType α] (h : HS) (rem : ℕ) :
    PotBound IPred (fun _ => rem) ((StateT.lift (sampleT α)).run h) rem := by
  rw [StateT.run_lift]
  exact (sampleT_inj_pot α rem).bind fun _ _ hk => PotBound.pure hk

private theorem liftFSMulti_run_q {Sig K I : Type} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiState T Sig K I E) :
    (liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx
      (liftM (OracleSpec.query q₀))).run h =
      (query (spec := MSpec) (.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]
  simp [liftFSMulti, StateT.run_lift]

private theorem liftQuery_inj_zero {Sig K I : Type} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (hq₀ : IPred (.inr ⟨sIdx, q₀⟩) = false) (h : FSMultiState T Sig K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx
        (liftM (OracleSpec.query q₀))).run h) rem := by
  rw [liftFSMulti_run_q]
  exact (PotBound.query_zero rem hq₀).bind fun _ _ hk => PotBound.pure hk

private theorem liftQuery_inj_le_one {Sig K I : Type} (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiState T Sig K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx
        (liftM (OracleSpec.query q₀))).run h) (rem + 1) := by
  rw [liftFSMulti_run_q]
  exact (PotBound.query_le_one (m := rem) le_rfl).bind fun _ _ hk => PotBound.pure hk

private theorem fsCorrGuard_inj {Sig K I α : Type}
    (updCorr : FSMultiState T Sig K I E → FSMultiState T Sig K I E)
    (sIdx : ℕ) (needCorr abortFlag : Bool) (h : FSMultiState T Sig K I E) (rem : ℕ)
    (tail : StateT (FSMultiState T Sig K I E) (OracleComp MSpec) (Option α))
    (htail : ∀ h', PotBound IPred (fun _ => rem) (tail.run h') (rem + 1)) :
    PotBound IPred (fun _ => rem)
      ((do
        let aborted ← if needCorr = true then
            if abortFlag = true then pure true
            else do
              match ← liftFSMulti sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
                  (AssocData := Header T) (Message := M) (Ciphertext := E)) with
              | none => pure true
              | some _ => modify updCorr; pure false
          else pure false
        if !aborted = true then tail else pure none).run h) (rem + 1) := by
  by_cases hneed : needCorr = true
  · simp only [hneed, ↓reduceIte]
    by_cases hab : abortFlag = true
    · simp only [hab, ↓reduceIte, pure_bind]
      exact PotBound.pure (by omega)
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, corruptSenderQuery,
        query_eq_liftM]
      refine (liftQuery_inj_zero sIdx _ rfl h (rem + 1)).bind fun ⟨o, h1⟩ _ hm1 => ?_
      rcases o with _ | _
      · simp only [pure_bind]
        exact PotBound.pure (by omega)
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        exact (htail (updCorr h1)).mono (fun _ => le_rfl) (by omega)
  · simp only [hneed, Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact htail h

private theorem fsSendArm_inj {Sig K I : Type}
    (upd : E → FSMultiState T Sig K I E → FSMultiState T Sig K I E)
    (sIdx : ℕ) (q : OracleComp (unifSpec + _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E) (Option E))
    (h : FSMultiState T Sig K I E) (rem : ℕ)
    (hq : PotBound IPred (fun _ => rem)
      ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx q).run h) (rem + 1)) :
    PotBound IPred (fun _ => rem)
      ((do
        match ← liftFSMulti sIdx q with
        | none => return none
        | some e => modify (upd e); return some ((.inr sIdx : SS ⊕ ℕ), e)).run h) (rem + 1) := by
  simp only [StateT.run_bind]
  refine hq.bind fun ⟨o, _⟩ _ hm => ?_
  rcases o with _ | _ <;>
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
    exact PotBound.pure hm

private theorem fsRecvArm_inj {Sig K I : Type}
    (cond : FSMultiState T Sig K I E → ℕ → Bool)
    (updWin : FSMultiState T Sig K I E → FSMultiState T Sig K I E)
    (updDrop : ℕ → FSMultiState T Sig K I E → FSMultiState T Sig K I E)
    (sIdx : ℕ)
    (q : OracleComp (unifSpec + _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)
      (Option (_root_.CryptoGames.FSAEAD.ReceiveResult M)))
    (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E)))
    (h : FSMultiState T Sig K I E) (rem : ℕ)
    (hq : PotBound IPred (fun _ => rem)
      ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx q).run h) (rem + 1)) :
    PotBound IPred (fun _ => rem)
      ((do
        match ← liftFSMulti sIdx q with
        | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
        | some .rejected => return some none
        | some (.accepted i mo') =>
          let s1 ← get
          if cond s1 i then modify updWin; return none
          else
            modify (updDrop i)
            match mo', rec with
            | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
            | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
            | none, none => return none).run h) (rem + 1) := by
  simp only [StateT.run_bind]
  refine hq.bind fun ⟨res, _⟩ _ hm1 => ?_
  rcases res with _ | (_ | ⟨_, mo'⟩)
  · exact PotBound.pure hm1
  · exact PotBound.pure hm1
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact PotBound.pure hm1
    · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
      rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact PotBound.pure hm1

private theorem lookupMultiF_inj {Sig K I : Type} [DecidableEq I] [SampleableType K]
    (Ik : I) (h : FSMultiState T Sig K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h) rem := by
  unfold lookupMultiF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some _ => exact PotBound.pure le_rfl
  | none =>
    simp only [StateT.run_bind]
    exact (lift_sampleT_inj_pot K h rem).bind fun _ _ hk => by
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]
      exact PotBound.pure hk

private theorem regSessMulti_inj {Sig K I : Type} [DecidableEq I]
    (Ik : I) (h : FSMultiState T Sig K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h) rem := by
  unfold regSessMulti
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind] <;>
    exact PotBound.pure le_rfl

private theorem regSessOptMulti_inj {Sig K I : Type} [DecidableEq I]
    (sid : Option I) (h : FSMultiState T Sig K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h) rem := by
  cases sid with
  | none =>
    simp only [regSessOptMulti, StateT.run_pure]
    exact PotBound.pure le_rfl
  | some Ik =>
    simp only [regSessOptMulti, StateT.run_map]
    exact (regSessMulti_inj Ik h rem).map fun _ => le_rfl

private theorem rootFSMulti_inj {KR RSt K I : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (t : ℕ) (Ik : I) (σ : RSt)
    (h : FSMultiState T RSt K I E) (rem : ℕ) :
    PotBound IPred (fun _ => rem)
      ((rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo t Ik σ).run h) rem := by
  unfold rootFSMulti
  split
  · exact PotBound.pure le_rfl
  · split
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_inj_pot I h rem).bind fun ⟨_, h1⟩ _ hm =>
          ((lift_sampleT_inj_pot K h1 rem).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 =>
            PotBound.pure hm2
      · simp only [StateT.run_bind]
        exact (lookupMultiF_inj Ik h rem).bind fun _ _ hm => PotBound.pure hm
    · split
      · simp only [StateT.run_bind]
        exact (lift_sampleT_inj_pot I h rem).bind fun _ _ hm => PotBound.pure hm
      · exact PotBound.pure le_rfl

private theorem hooksFSMulti_inj_pot {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    ShallowHooksPot fsInjMultiPred (fun _ => 0) (hooksFSMulti cka prng fs Δcka mo gMain la) where
  inl_false := fsInjMultiPred_inl
  startSend_pot _ _ t γ σ r h rem := by
    have hcont : ∀ (coins : CCoins) (h1 : FSMultiState T RSt K I E), PotBound IPred (fun _ => rem)
        ((do
          let (γ', T', Ik) := cka.send γ coins
          let (σ', k, sid) ← rootFSMulti (SS := SS) (RS := RS) (M := M) (E := E) prng mo t Ik σ
          let optIdx ← regSessOptMulti sid
          modify fun s : FSMultiState T RSt K I E =>
            { s with cache := Function.update s.cache t (some (T', σ', k, optIdx)) }
          return some (γ', T', σ',
            match optIdx with | none => Sum.inl (fs.initSender k) | some sIdx => Sum.inr sIdx)).run h1)
        rem := fun coins h1 => by
      simp only [StateT.run_bind]
      refine (rootFSMulti_inj prng mo t (cka.send γ coins).2.2 σ h1 rem).bind
        fun ⟨⟨_, _, sid⟩, h2⟩ _ hm2 => ?_
      refine ((regSessOptMulti_inj sid h2 rem).mono (fun _ => le_rfl) hm2).bind fun _ _ hm3 => ?_
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]
      exact PotBound.pure hm3
    dsimp only [hooksFSMulti, Nat.add_zero]
    rcases r with _ | c
    · simp only [StateT.run_bind]
      exact (lift_sampleT_inj_pot CCoins h rem).bind fun ⟨coins, h1⟩ _ hm =>
        (hcont coins h1).mono (fun _ => le_rfl) hm
    · simp only [pure_bind]
      exact hcont c h
  startRecv_pot _ _ t γ σ Tn h rem := by
    dsimp only [hooksFSMulti, Nat.add_zero]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · exact PotBound.pure le_rfl
    · split
      · exact PotBound.pure le_rfl
      · split
        · split
          · exact PotBound.pure le_rfl
          · simp only [StateT.run_bind]
            refine (lookupMultiF_inj (cka.receive γ Tn).2 h rem).bind fun ⟨_, h1⟩ _ hm1 => ?_
            exact ((regSessMulti_inj (cka.receive γ Tn).2 h1 rem).mono (fun _ => le_rfl) hm1).bind
              fun _ _ hm2 => PotBound.pure hm2
        · exact PotBound.pure le_rfl
  fsSend_pot _ _ _ ssv hdr m pair h rem := by
    dsimp only [hooksFSMulti, Nat.add_zero]
    rcases ssv with _ | sIdx
    · exact PotBound.pure (by omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsCorrGuard_inj _ sIdx _ la h rem _ fun h' => ?_
      rcases pair with _ | ⟨m₀, m₁⟩
      · exact fsSendArm_inj _ sIdx _ h' rem (by
          simp only [transmitQuery, query_eq_liftM]
          rw [← lift_inr_query_eq]
          exact PotBound.mono
            (liftQuery_inj_zero sIdx (.inl (.inl (.inl (.inl (.inl (hdr, m)))))) rfl h' rem)
            (fun _ => le_rfl) (Nat.le_succ rem))
      · exact fsSendArm_inj _ sIdx _ h' rem (by
          simp only [challengeQuery, query_eq_liftM]
          rw [← lift_inr_query_eq]
          exact PotBound.mono
            (liftQuery_inj_zero sIdx (.inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))) rfl h' rem)
            (fun _ => le_rfl) (Nat.le_succ rem))
  fsRecv_pot _ _ _ rsv hdr e rec h rem := by
    dsimp only [hooksFSMulti, Nat.add_zero]
    rcases rsv with _ | sIdx
    · exact PotBound.pure (by omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      refine fsCorrGuard_inj _ sIdx _ la h rem _ fun h' => ?_
      cases (List.find? (fun x => x.2 == (hdr, e)) ((h.book sIdx).getD {}).fsTrans).isSome
      · exact fsRecvArm_inj _ _ _ sIdx _ rec h' rem (by
          simp only [injectQuery, query_eq_liftM]
          rw [← lift_inr_query_eq]
          exact liftQuery_inj_le_one sIdx (.inr (hdr, e)) h' rem)
      · exact fsRecvArm_inj _ _ _ sIdx _ rec h' rem (by
          simp only [deliverQuery, query_eq_liftM]
          rw [← lift_inr_query_eq]
          exact liftQuery_inj_le_one sIdx (.inl (.inr (hdr, e))) h' rem)
  commit_pot _ _ _ _ _ rem := PotBound.pure le_rfl
  reveal_pot _ _ vp h rem := by
    dsimp only [hooksFSMulti, Nat.add_zero]
    rcases vp.vS with _ | (_ | sIdx)
    · simp only [pure_bind]
      split_ifs <;> exact PotBound.pure (by omega)
    · simp only [pure_bind]
      split_ifs <;> exact PotBound.pure (by omega)
    · cases la
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, corruptSenderQuery,
          query_eq_liftM]
        refine (liftQuery_inj_zero sIdx _ rfl h (rem + 1)).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [StateT.run_pure, pure_bind]
          exact PotBound.pure (by omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          split_ifs <;> exact PotBound.pure (by omega)
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        exact PotBound.pure (by omega)

private theorem initFSMultiRaw_inj {KC Γ CCoins I KR RSt K : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (mo : Mode) (b : Bool) (rem : ℕ) :
    PotBound fsInjMultiPred (fun _ => rem) (initFSMultiRaw cka prng fs lam mo b) rem := by
  unfold initFSMultiRaw
  refine (sampleT_inj_pot KR rem).bind fun kr _ hm1 => ?_
  refine ((sampleT_inj_pot KC rem).mono (fun _ => le_rfl) hm1).bind fun _ _ hm2 => ?_
  refine ((rootFSMulti_inj (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo 0 lam
    (prng.init kr) ({} : FSMultiState T RSt K I E) rem).mono (fun _ => le_rfl) hm2).bind
    fun ⟨⟨_, _, sid⟩, h1⟩ _ hm3 => ?_
  exact ((regSessOptMulti_inj (SS := SS) (RS := RS) (M := M) sid h1 rem).mono
    (fun _ => le_rfl) hm3).bind fun _ _ hm4 => PotBound.pure hm4

end DecBound

section PublicDec

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

/-- Total decryption-query bound (`onAnySess fsInjQ ≤ q`) on `redFSAuthDFShiftedPaperMultiGen`. -/
theorem redFSAuthDFShiftedPaperMultiGen_dec_onAnySess
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka qep l t : ℕ) (authH la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFShiftedPaperMultiGen cka prng fs lam Δcka qep l t authH la A).IsQueryBoundP
      (fun x => onAnySess fsInjQ x = true) q := by
  unfold redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper
  rw [bind_assoc]
  refine ((initFSMultiRaw_inj cka prng fs lam ⟨authH, some (l - 1), t⟩ false q).bind
    (post := fun _ => 0) fun es₀ m hm =>
      ((potBound_simulateQ_run fsInjMultiPred (fun _ => 0) _
        (fun u st rem => coinsE_pot (pot := fun _ => 0) fsInjMultiPred_inl u st rem)
        (fun qr st rem => implEDFShiftedPaperGen_inr_pot
          (hooksFSMulti_inj_pot cka prng fs Δcka ⟨authH, some (l - 1), t⟩ false la)
          (!authH) l (2 + Δcka) qep fs.maxSkip t _ _ qr st rem)
        q A (hq_to_isRight hq) es₀).mono (fun _ => Nat.zero_le _) (by omega)).bind
        fun _ m2 _ => PotBound.pure (Nat.zero_le m2)).to_isQueryBoundP.of_imp ?_
  intro x hx
  rcases x with _ | ⟨_, _ | _⟩ <;> exact hx

end PublicDec

end

end Computational.Proofs.E2E.SessionAuthMultiDec
