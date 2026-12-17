/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthLazy -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucketInactive -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthHooksPot
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.FSAEADRed
import ProofLib.Solvers

/-!
# Stage-2 Multi-Session Paper `DeliverForge` Hop-3 (`FSMultiSpec`) Bucket Bridges (`[B7]` × `[B8]`)

Establishes `TwoModeMultiSessBounds` and uniform single-AD-class bounds for
`redFSAuthDFPaperMultiBucketMode`, plus the shared `twoModeMultiSessBounds_of_badQuery` builder.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM.Engine (EState)
open _root_.CryptoGames.SM.Construction (Header PartyState sampleT healEpoch bucketAuthCfgGen
  FSMultiSpec FSMultiDFBucketState liftFSMultiDFBucket lookupMultiDFBucketF
  rootFSMultiDFBucketPaper hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  isHonestHdrFSMultiDFBucket initFSMultiDFBucketPaper redFSAuthDFPaperMultiBucketMode
  redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF engRunDFPaperBucketMode implEDFPaperBucketMode implEDFPaperBucketRaw
  withWinEpDFMode)
open _root_.CryptoGames.FSAEAD (encBadMsg queryADOutsideClass transmitQuery challengeQuery
  corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS
  LibsignalCiphertextWithSalt32 fsRespShort fsInjectLong)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalEncodeFits32_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF SendMsgsOkDF
  GuardedSMDFShort smDFRespShort)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessOffRange onSess onAnySess)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (fsInjQ)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (GuardedMultiInjectShort
  fsOutsideClass onAnySess_fsOutsideClass_inr_spec)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange
  multiSessPubToAD_decBound multiSessPubToAD_shortAD multiSessPubToAD_oneADClass
  multiSessPubToAD_guardedShort)
open Computational.Proofs.E2E.SessionAuthBridge (MultiSessPubFsAdv multiSessPubToAD
  TwoModeMultiSessBounds)

local macro "st_simp" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte])
local macro "st_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte, $xs,*])

local notation "SS0" => _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
local notation "RS0" => _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "E₀" => ℕ × LibsignalCiphertextWithSalt32

/-! ## 1. Shared `TwoModeMultiSessBounds` Builder from Combined Bad-Query Bound -/

/-- Combined bad-query predicate (`offRange || encBadMsg || queryADOutsideClass (kOf sIdx)`). -/
@[expose] def combinedBadQuery {SS RS T M E : Type} (M_cap : ℕ) (kOf : ℕ → ℕ) (okM : M → Bool) :
    (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool
  | .inl _ => false
  | .inr ⟨sIdx, q₀⟩ =>
    decide (M_cap ≤ sIdx) ||
    encBadMsg (SS := SS) (RS := RS) okM (.inr q₀) ||
    queryADOutsideClass (SS := SS) (RS := RS) (fun h : Header T => h.1) (kOf sIdx) (.inr q₀)

private theorem oneADClass_of_combinedBadQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (M : ℕ) (kOf : ℕ → ℕ) (j : ℕ) (Adv : MultiSessPubFsAdv Pt ℓ)
    (hComb : Adv.IsQueryBoundP (fun x => combinedBadQuery (SS := SS0) (RS := RS0)
      (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := E₀) M kOf (fun m => m.1.shortB) x = true) 0) :
    (multiSessPubToAD protoSignalCodec Adv).IsQueryBoundP
      (fun t => onSess (fsOutsideClass (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) (kOf j)) j t = true) 0 :=
  multiSessPubToAD_oneADClass protoSignalCodec Adv j (kOf j) (hComb.of_imp fun x hx => by
    rcases x with _ | ⟨sIdx, q₀⟩
    · simp [onSess] at hx
    · simp only [onSess, Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨rfl, hout⟩
      have hany : onAnySess (fsOutsideClass (fun h : Header Pt => h.1) (kOf sIdx)) (.inr ⟨sIdx, q₀⟩) = true := hout
      rw [onAnySess_fsOutsideClass_inr_spec (SS := SS0) (RS := RS0)] at hany
      simp [combinedBadQuery, hany])

/-- Builds `TwoModeMultiSessBounds` for `multiSessPubToAD protoSignalCodec ∘ Adv` from a single
combined bad-query zero bound (`offRange || encBadMsg || queryADOutsideClass (kOf sIdx)`),
per-session inject/deliver bound, and guarded short-inject safety. -/
theorem twoModeMultiSessBounds_of_badQuery {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (M q : ℕ) (kOf : ℕ → ℕ) (Adv : Bool → MultiSessPubFsAdv Pt ℓ)
    (hComb : ∀ la, (Adv la).IsQueryBoundP
      (fun x => combinedBadQuery (SS := SS0) (RS := RS0)
        (T := Pt) (M := LibsignalMsgPublicPart × Plain ℓ) (E := E₀)
        M kOf (fun m => m.1.shortB) x = true) 0)
    (hDec : ∀ la, (Adv la).IsQueryBoundP (fun x => onAnySess fsInjQ x = true) q)
    (hShort : ∀ la, GuardedMultiInjectShort (Adv la)) :
    TwoModeMultiSessBounds maxForwardJumps (2 * q) M q
      (fun la (_ : Unit) => multiSessPubToAD protoSignalCodec (Adv la)) where
  offRange la _ := multiSessPubToAD_offRange protoSignalCodec (Adv la) M
    ((hComb la).of_imp fun x hx => by
      rcases x with _ | ⟨sIdx, q₀⟩
      · simp [sessOffRange] at hx
      · simp only [sessOffRange] at hx; simp [combinedBadQuery, hx])
  decBound la _ := multiSessPubToAD_decBound protoSignalCodec (Adv la) q (hDec la)
  shortAD la _ := multiSessPubToAD_shortAD protoSignalCodec (Adv la)
    ((hComb la).of_imp fun x hx => by
      rcases x with _ | ⟨sIdx, q₀⟩
      · simp [onAnySess] at hx
      · have hbad : encBadMsg (SS := SS0) (RS := RS0) (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB)
            (.inr q₀) = true := by
          rcases q₀ with (((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _) <;> exact hx
        simp [combinedBadQuery, hbad])
  guardedShort la _ := multiSessPubToAD_guardedShort protoSignalCodec (Adv la) (hShort la)
  oneADClass la j _ := ⟨kOf j, oneADClass_of_combinedBadQuery M kOf j (Adv la) (hComb la)⟩

/-! ## 2. Bucket-Mode Combined Bad-Query Bound -/

private abbrev badBucketQuery {SS RS T M E : Type} (q qep : ℕ) (tL : Option ℕ)
    (okM : M → Bool) : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool :=
  combinedBadQuery (((qep + 2) - healEpoch tL) * q) (fun sIdx => healEpoch tL + sIdx / q) okM

private theorem redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {okB okM : M → Bool} (hok : ∀ m, okB m = true → okM m = true)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okB A) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam Δcka Δbucket qep gMain la tL par
      A).IsQueryBoundP (fun x => badBucketQuery q qep tL okM x = true) 0 :=
  bucketZeroPost_gen (some gMain) cka prng fs lam
    (Bad := badSendMsgDF (St := PartyState Γ T RSt SS RS) (Coins := CCoins) (C := Header T × E) okB)
    (fun _ m _ hnb => hok m (by simpa [badSendMsgDF] using hnb))
    { inl_ok := fun _ => by simp [badBucketQuery, combinedBadQuery]
      corrupt_ok := fun _ _ hS => by
        simp [badBucketQuery, combinedBadQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass]
      transmit_ok := fun _ _ _ hS hm => by
        dsimp only [pairOk] at hm
        simp [badBucketQuery, combinedBadQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hm, hS.2.1]
      transmit_resp := fun _ _ _ _ _ => trivial
      challenge_ok := fun _ _ _ _ _ hS hm => by
        dsimp only [pairOk] at hm
        simp [badBucketQuery, combinedBadQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hm.1, hm.2, hS.2.1]
      challenge_resp := fun _ _ _ _ _ _ => trivial
      deliver_ok := fun _ _ _ hS _ => by
        simp [badBucketQuery, combinedBadQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hS.2.1]
      inject_ok := fun _ _ _ hS _ => by
        simp [badBucketQuery, combinedBadQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hS.2.1] }
    hΔb A hq hsh

/-! ## 3. Bucket-Mode Per-Session Inject/Deliver Potential Bound -/

section ModeDecHelpers

open Computational.Proofs.E2E.SessionAuthHooksPot (PotBound potBound_simulateQ_run
  ShallowHooksPot coinsE_pot implEDFPaperBucketRaw_inr_pot withWinEpDF_pot)

private theorem query_eq_liftM_local {ι : Type} {spec : OracleSpec.{0, 0} ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl

private def fsInjMultiPred {SS RS T M E : Type} : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool
  | .inl _ => false
  | .inr ⟨_, .inr _⟩ => true
  | .inr ⟨_, .inl _⟩ => false

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "FSP" => fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
local notation "BSt" => FSMultiDFBucketState T RSt K I E

private theorem lift_sampleT_inj_pot {HS : Type} (α : Type) [SampleableType α] (h : HS) (rem : ℕ) :
    PotBound FSP (fun _ => rem) ((StateT.lift (sampleT α)).run h) rem := by
  rw [StateT.run_lift]
  exact (PotBound.of_zero_queries (fun _ => rfl) ($ᵗ α : ProbComp α) rem).bind fun _ _ hk => .pure hk

private theorem liftFSMultiDFBucket_inj (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain) (h : BSt) (rem d : ℕ)
    (hq : d = 0 → FSP (.inr ⟨sIdx, q₀⟩) = false) :
    PotBound FSP (fun _ => rem)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) (rem + d) := by
  have hstep :
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) =
        (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun r => Pure.pure (r, h)) := by
    rw [lift_inr_query_eq]; simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hstep]; rcases d with _ | _
  · exact (PotBound.query_zero rem (hq rfl)).bind fun _ _ hk => .pure hk
  · exact (PotBound.query_le_one (m := rem) (by bound_solve)).bind fun _ _ hk => .pure hk

private theorem lookupMultiDFBucketF_inj [DecidableEq I] [SampleableType K] (t0 : ℕ) (ik : I)
    (h : BSt) (rem : ℕ) :
    PotBound FSP (fun _ => rem) ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) rem := by
  unfold lookupMultiDFBucketF; st_simp
  cases (h.fTable t0).lookup ik with
  | some _ => exact .pure le_rfl
  | none =>
    simp only [StateT.run_bind]
    exact (lift_sampleT_inj_pot K h rem).bind fun _ _ hk => by st_simp; exact .pure hk

private theorem rootFSMultiDFBucketPaper_inj [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) (h : BSt) (rem : ℕ) :
    PotBound FSP (fun _ => rem)
      ((rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δbucket qep tL par t0 pl ik0 σ0).run h) rem := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · exact .pure le_rfl
  · split <;> split
    on_goal 2 =>
      simp only [StateT.run_bind]
      exact (lookupMultiDFBucketF_inj t0 ik0 h rem).bind fun _ _ hm => .pure hm
    on_goal 3 => exact .pure le_rfl
    all_goals
      simp only [StateT.run_bind]
      exact (lift_sampleT_inj_pot I h rem).bind fun ⟨_, h1⟩ _ hm =>
        ((lift_sampleT_inj_pot K h1 rem).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 => .pure hm2

private theorem hooksFSMultiDFBucketPaperMode_inj_pot [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    ShallowHooksPot FSP (fun _ => 0)
      (hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la) where
  inl_false _ := rfl
  startSend_pot _ _ t0 γ0 σ0 r0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]
    rcases r0 with _ | c
    on_goal 1 =>
      simp only [StateT.run_bind]
      refine (lift_sampleT_inj_pot CCoins h rem).bind fun ⟨_, h1⟩ _ hm1 => ?_
      refine ((rootFSMultiDFBucketPaper_inj prng Δbucket qep tL par t0 _ _ σ0 h1 rem).mono
        (fun _ => le_rfl) hm1).bind fun _ _ hm2 => ?_
    on_goal 2 =>
      simp only [StateT.run_bind, pure_bind]
      refine (rootFSMultiDFBucketPaper_inj prng Δbucket qep tL par t0 _ _ σ0 h rem).bind
        fun _ _ hm2 => ?_
    all_goals st_simp; exact .pure hm2
  startRecv_pot _ _ t0 γ0 σ0 tn0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]; cases gMain
    · st_simp; split
      · exact .pure le_rfl
      · split
        · split
          · exact .pure le_rfl
          · split
            · exact .pure le_rfl
            · simp only [StateT.run_bind]
              exact (lookupMultiDFBucketF_inj t0 (cka.receive γ0 tn0).2 h rem).bind fun _ _ hm1 => by
                st_simp; exact .pure hm1
        · exact .pure le_rfl
    · st_simp; rcases h.cache t0 with _ | ⟨tCached, _, _, _⟩
      · dsimp only; split_ifs <;> exact .pure le_rfl
      · dsimp only; by_cases ht : tCached = tn0 <;> simp only [ht, ↓reduceIte]
        · st_simp; exact .pure le_rfl
        · split_ifs <;> exact .pure le_rfl
  fsSend_pot _ _ _ ssv hdr m pair h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]
    rcases ssv with _ | sIdx
    · exact .pure (by bound_solve)
    · st_simp; split
      on_goal 1 =>
        simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_local]
        refine (liftFSMultiDFBucket_inj sIdx _ h (rem + 1) 0 fun _ => rfl).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · st_simp [Bool.not_false]; exact .pure (by bound_solve)
        st_simp [Bool.not_true]
      on_goal 2 => st_simp [Bool.not_true]
      all_goals
        rcases pair with _ | ⟨m₀, m₁⟩ <;>
          (simp only [StateT.run_bind, transmitQuery, challengeQuery, query_eq_liftM_local]
           refine ((liftFSMultiDFBucket_inj sIdx _ _ rem 0 fun _ => rfl).mono (fun _ => le_rfl)
             (by bound_solve)).bind fun ⟨o, _⟩ _ hm => ?_
           rcases o with _ | _ <;> st_simp <;> exact .pure hm)
  fsRecv_pot _ _ _ rsv hdr e rec h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]
    rcases rsv with _ | sIdx
    · exact .pure (by bound_solve)
    · st_simp; split
      on_goal 1 =>
        simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_local]
        refine (liftFSMultiDFBucket_inj sIdx _ h (rem + 1) 0 fun _ => rfl).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · st_simp [Bool.not_false]; exact .pure (by bound_solve)
        st_simp [Bool.not_true]
      on_goal 2 => st_simp [Bool.not_true]
      all_goals
        split_ifs <;>
          (simp only [StateT.run_bind, deliverQuery, injectQuery, query_eq_liftM_local]
           refine ((liftFSMultiDFBucket_inj sIdx _ _ rem 1 fun h0 => by cases h0).mono (fun _ => le_rfl)
             (by bound_solve)).bind fun ⟨res, _⟩ _ hm1 => ?_
           rcases res with _ | (_ | ⟨_, mo'⟩)
           · exact .pure hm1
           · exact .pure hm1
           · st_simp; split_ifs
             · st_simp; exact .pure hm1
             · st_simp; rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact .pure hm1)
  commit_pot _ _ _ _ _ _ := .pure le_rfl
  reveal_pot ctx P vp h rem := by
    have hRev : PotBound FSP (fun _ => rem)
        (((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).reveal ctx P vp).run h)
        (rem + 1) := by
      dsimp only [hooksFSMultiDFBucketPaper]; rcases vp.vS with _ | (_ | sIdx)
      · simp only [pure_bind]; split_ifs <;> exact .pure (by bound_solve)
      · simp only [pure_bind]; split_ifs <;> exact .pure (by bound_solve)
      · simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_local]
        refine (liftFSMultiDFBucket_inj sIdx _ h (rem + 1) 0 fun _ => rfl).bind fun ⟨o, _⟩ _ _ => ?_
        rcases o with _ | _ <;> st_simp
        · exact .pure (by bound_solve)
        · split_ifs <;> exact .pure (by bound_solve)
    dsimp only [hooksFSMultiDFBucketPaperMode, Nat.add_zero]; cases gMain
    · st_simp; split_ifs
      · exact .pure (by bound_solve)
      · exact hRev
    · exact hRev

private theorem redFSAuthDFPaperMultiBucketMode_dec_onAnySess
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (q Δcka Δbucket qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par
      A).IsQueryBoundP (fun x => onAnySess fsInjQ x = true) q := by
  suffices hPub : (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par
      A).IsQueryBoundP (fun x => FSP x = true) q from
    hPub.of_imp fun x hx => by rcases x with _ | ⟨_, _ | _⟩ <;> exact hx
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := hq.of_imp fun x hx => by cases x <;> exact hx
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode
  rw [bind_assoc]
  let hk := hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la
  let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
  let impl := withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur) rawImpl
  have hkPot := hooksFSMultiDFBucketPaperMode_inj_pot L cka prng fs Δcka Δbucket qep gMain tL par la
  have hInit : PotBound FSP (fun _ => q)
      ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run ({} : BSt)) q := by
    unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
    refine (lift_sampleT_inj_pot KR ({} : BSt) q).bind fun ⟨kr, h1⟩ _ hm1 =>
      ((lift_sampleT_inj_pot KC h1 q).mono (fun _ => le_rfl) hm1).bind fun ⟨_, h2⟩ _ hm2 =>
        ((rootFSMultiDFBucketPaper_inj (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
          prng Δbucket qep tL par 0 false lam (prng.init kr) h2 q).mono (fun _ => le_rfl) hm2).bind
          fun _ _ hm3 => by st_simp; exact .pure hm3
  have hWrap : ∀ t st rem b, PotBound FSP (fun z => rem + 0) ((rawImpl t).run st.1) b →
      PotBound FSP (fun z => rem + 0) ((impl t).run st) b := fun t st _ _ h => by
    unfold impl withWinEpDFMode; split
    · exact withWinEpDF_pot (pot := fun _ => 0) _ _ rawImpl t st h
    · exact h.bind fun ⟨_, _⟩ _ hk => .pure hk
  refine (hInit.bind (post := fun _ => 0) fun ⟨vs, h⟩ m _ => ?_).to_isQueryBoundP
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind]; exact .pure (Nat.zero_le m)
  · simp only [bind_assoc]
    exact ((potBound_simulateQ_run FSP (fun _ => 0) impl
      (fun u st rem => hWrap (.inl u) st rem rem (coinsE_pot (pot := fun _ => 0) (fun _ => rfl) u st.1 rem))
      (fun qr st rem => hWrap (.inr qr) st rem (rem + 1)
        (implEDFPaperBucketRaw_inr_pot hkPot (2 + Δcka) qep fs.maxSkip _ qr st.1 rem))
      q A hq' ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }, none)).mono
      (fun _ => Nat.zero_le _) (by bound_solve)).bind fun _ m2 _ => .pure (Nat.zero_le m2)

end ModeDecHelpers

/-! ## 4. Bucket-Mode Guarded Short-Inject Safety (via Shared `EngineSafeHooks`) -/

section ModeShortHelpers

open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed (lFS_fsSendShort)

private def multiRespShortRaw {SS RS AD Msg : Type} :
    (t : (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Domain) →
    (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Range t → Prop
  | .inr ⟨_, o⟩, r => fsRespShort (SS := SS) (RS := RS) (AD := AD) (Msg := Msg) (.inr o) r
  | .inl _, _ => True

private def multiInjectLongRaw {SS RS AD Msg : Type} :
    (t : (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Domain) → Prop
  | .inr ⟨_, o⟩ => fsInjectLong (SS := SS) (RS := RS) (AD := AD) (Msg := Msg) (.inr o)
  | .inl _ => False

private theorem redFSAuthDFPaperMultiBucketMode_guardedMultiInjectShort
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (L : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hg : GuardedSMDFShort A) :
    GuardedMultiInjectShort
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain la tL par A) := by
  suffices hRaw : GuardedSafePost multiRespShortRaw multiInjectLongRaw (fun _ => True)
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain la tL par A) by
    generalize redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain la tL par A = oa at hRaw ⊢
    induction hRaw with
    | pure _ => exact .pure trivial
    | @query_bind q _ hnb _ ih =>
      rcases q with _ | ⟨_, ((((_ | _) | _) | _) | _) | ⟨_, _, _⟩⟩ <;>
        exact .query_bind hnb fun r hr => ih r hr
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  let hk := hooksFSMultiDFBucketPaperMode L (dhScheme Dh) (rootPRNG C.F encPt) fs Δcka Δbucket qep gMain tL par la
  have hHooks := paper_safeHooks (L := L) (Δcka := Δcka) (Δbucket := Δbucket) (qep := qep)
    (tL := tL) (par := par) (la := la)
    (HInv := fun _ _ => True) (SlotOK := fun _ _ => True)
    (mPre := fun (m : LibsignalMsgPublicPart × Plain ℓ) pair => atomicShortPubB m.1 = true ∧ pair = none)
    (eIn := fun e : E₀ => e.2.1.1.length < 2 ^ 32)
    (eOut := fun e : E₀ => e.2.1.1.length + 8 < 2 ^ 32)
    (RespOk := multiRespShortRaw) (Q := multiInjectLongRaw) (some gMain)
    { mono := fun _ _ => trivial, cache_slot := fun _ _ _ => trivial,
      set_table := fun _ _ _ => trivial, set_cache := fun _ _ => trivial,
      reg_step := fun _ _ _ _ => ⟨trivial, trivial⟩ }
    { inl_ok := fun _ => not_false, corrupt_ok := fun _ _ _ => not_false,
      transmit_ok := fun _ _ _ _ _ => not_false,
      transmit_resp := fun _ _ _ e h => (by simpa [multiRespShortRaw, fsRespShort] using h e rfl),
      challenge_ok := fun _ _ _ _ _ _ hm => (by cases hm.2),
      challenge_resp := fun _ _ _ _ e h => (by simpa [multiRespShortRaw, fsRespShort] using h e rfl),
      deliver_ok := fun _ _ _ _ _ => not_false,
      inject_ok := fun _ _ _ _ he hl => hl he }
    (dhScheme Dh) (rootPRNG C.F encPt) fs
    (fun ss hdr m _ hm => lFS_fsSendShort C protoSignalCodec signalEncodeFits32_proto ℓ (by bound_solve)
      encT idOf maxForwardJumps ss hdr m (atomicShortPubB_imp_shortB hm.1))
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode
  rw [bind_assoc]
  refine (initFSMultiDFBucketPaper_safe_any (RespOk := multiRespShortRaw) (Q := multiInjectLongRaw)
    (fun _ => not_false) L (dhScheme Dh) (rootPRNG C.F encPt) fs lam Δbucket qep tL par).bind
    fun ⟨vs, h⟩ _ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind]; exact .pure trivial
  · simp only [bind_assoc]
    let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
    let es₀ : EState _ (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × E₀)
        (FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt E₀) :=
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }
    refine (GuardedSafePost.simulateQ_run (I := fun _ => True) (hg.and_isQueryBoundP hsh) ?_
      (s := (es₀, none)) trivial).bind fun _ _ => .pure trivial
    intro qt hpt ⟨s, _⟩ _
    have hstep : GuardedSafePost multiRespShortRaw multiInjectLongRaw
        (fun r => smDFRespShort qt r.1 ∧ True) ((rawImpl qt).run s) := by
      rcases qt with u | qr
      · exact (GuardedSafePost.query not_false).bind fun _ _ => .pure ⟨trivial, trivial⟩
      · have hpre : dfQueryPre (St := Fig8St Pt)
            (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
            (fun e : E₀ => e.2.1.1.length < 2 ^ 32) qr := by
          rcases qr with ((((⟨P, m, r⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | _) | ⟨P, c, c'⟩ <;>
            dsimp only [dfQueryPre]
          · have hnb : ¬ badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
                (.inr (.inl (.inl (.inl (.inl (.inl (P, m, r))))))) = true := fun hb => hpt (Or.inr hb)
            simpa [badSendMsgDF] using hnb
          all_goals first | trivial | exact Decidable.of_not_not fun hnl => hpt (Or.inl hnl)
        have hES : SlotESInv (fun _ _ => True) (fun _ _ _ => True) 1 s :=
          ⟨fun _ => ⟨fun _ _ => ⟨⟨0, trivial⟩, fun _ => trivial⟩, fun _ _ _ => trivial⟩, trivial⟩
        exact (implEDFPaperBucketRaw_inr_safe (okM := fun m => atomicShortPubB m.1) hHooks
          (by decide) (fun _ hm => ⟨hm, rfl⟩) (2 + Δcka) qep fs.maxSkip _ qr s hpre hES).mono
          fun z hz => by rcases qr with ((((⟨_, _, _⟩ | _) | _) | _) | _) | _ <;> exact ⟨hz.1, trivial⟩
    unfold withWinEpDFMode; cases gMain <;>
      exact hstep.bind fun ⟨_, _⟩ hr => .pure ⟨hr.1, trivial⟩

end ModeShortHelpers

/-! ## 5. Public Bucket-Mode Bounds -/

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

local notation "AdvDF" =>
  AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "okPub" => fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB (Prod.fst m)
local notation "lFS₀" => fun encT idOf => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps

/-- `TwoModeMultiSessBounds` (`M = ((qep + 2) - healEpoch tL) * q`) for `multiSessPubToAD` on
each `gMain : Bool` branch of `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega)
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdvDF) (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okPub A) (hg : GuardedSMDFShort A) :
    TwoModeMultiSessBounds maxForwardJumps (2 * q) (((qep + 2) - healEpoch tL) * q) q
      (fun la (_ : Unit) => multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (lFS₀ encT idOf)
          lam Δcka Δbucket qep gMain la tL par A)) :=
  twoModeMultiSessBounds_of_badQuery (((qep + 2) - healEpoch tL) * q) q
    (fun sIdx => healEpoch tL + sIdx / q) _
    (fun la => redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS₀ encT idOf) lam (fun _ hm => atomicShortPubB_imp_shortB hm) q Δcka Δbucket qep hΔb gMain tL par la A hq hsh)
    (fun la => redFSAuthDFPaperMultiBucketMode_dec_onAnySess (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS₀ encT idOf) lam q Δcka Δbucket qep gMain tL par la A hq)
    (fun la => redFSAuthDFPaperMultiBucketMode_guardedMultiInjectShort (q + 1) C Dh encPt encT
      idOf lam hℓ Δcka Δbucket qep gMain tL par la A hsh hg)

/-- Uniform epoch-class (`k₀ := healEpoch tL + j / q`, independent of `gMain : Bool`) single-AD-class
query bound on `multiSessPubToAD` of `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_oneADClass_uniform
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega) (tL : Option ℕ) (par : Bool)
    (A : AdvDF) (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okPub A) (la : Bool) (j : ℕ) :
    ∃ k₀ : ℕ, ∀ gMain : Bool,
      (multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) (lFS₀ encT idOf)
          lam Δcka Δbucket qep gMain la tL par A)).IsQueryBoundP
        (fun t => onSess (fsOutsideClass
          (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) k₀) j t = true) 0 :=
  ⟨healEpoch tL + j / q, fun gMain =>
    oneADClass_of_combinedBadQuery (((qep + 2) - healEpoch tL) * q)
      (fun sIdx => healEpoch tL + sIdx / q) j _
      (redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS₀ encT idOf) lam (fun _ hm => atomicShortPubB_imp_shortB hm) q Δcka Δbucket qep hΔb gMain tL par la A hq hsh)⟩

end LibsignalBridges

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
