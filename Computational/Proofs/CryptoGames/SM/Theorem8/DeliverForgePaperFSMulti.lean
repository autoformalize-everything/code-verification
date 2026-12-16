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
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucket -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiReal
import Computational.Proofs.E2E.SessionAuthMultiEnd
import Computational.Proofs.E2E.SessionAuthMultiDec
import Computational.Proofs.E2E.SessionAuthMultiShort
import Computational.Proofs.GameHop.Rnd
import ProofLib.Solvers

/-!
# Stage-2 Multi-Session Paper `DeliverForge` Hop-3 (`FSMultiSpec`) Bridges

Couples the post-PRNG local games (`localAuthDFShifted{Dir2,}Paper`, `localAuthDFPaperBucket{Main,ForgedHdr}`)
to two-mode `multiSessRealWinProb`, `TwoModeMultiSessBounds`, `sampleT Bool` averaging, and `fsAuthCompBoundWith`. -/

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
open _root_.CryptoGames.SM.Engine (abortE injectEGen deliverForgeEGen)
open _root_.CryptoGames.SM.Construction (Header Mode PartyState sampleT mkParties healEpoch
  FSMultiSpec FSMultiState liftFSMulti lookupMultiF regSessMulti regSessOptMulti
  rootFSMulti hooksFSMulti initFSMultiRaw)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF localAuthDFPaperBucketMain localAuthDFPaperBucketForgedHdr
  localAuthDFShiftedDir2Paper localAuthDFShiftedPaper afterCorrShifted corrEShiftedPaper
  injectEB1 deliverForgeEB1 implEDFShiftedPaperGen trivB1)
open _root_.CryptoGames.FSAEAD (encBadMsg queryADOutsideClass MakesAtMostQueries EncMsgsOk)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS
  LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF SendMsgsOkDF
  GuardedSMDFShort)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsAuthCompBoundWith fsCostedRedsInst
  macForgeryTerm)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift multiSessSpec sessOffRange
  onSess onAnySess)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (isQueryBoundP_bind_zero_left)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (GuardedMultiInjectShort
  fsOutsideClass)
open Computational.Proofs.E2E.SessionAuthBridge (MultiSessFsAdv MultiSessPubFsAdv
  multiSessPubToAD TwoModeMultiSessBounds RouterAdvCompat
  sessionHybrid_two_modes_le_sum_fsAuthCompBoundWith)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb multiSessEndWinProb
  multiSess_two_modes_le_sum_fsAuthCompBoundWith_min sum_range_mul_mod_div)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  runFSMultiDFShiftedPaper redFSAuthDFShiftedPaperMultiGen redFSAuthDFShiftedPaperMulti
  redFSAuthDFShiftedDir2PaperMulti)

local macro "st_simp" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte])
local macro "st_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    StateT.run_modify, pure_bind, Bool.false_eq_true, ↓reduceIte, $xs,*])

/-! ## 1. Shifted Multi-Session `EngineSafeHooks` Instantiation -/

section ShiftedZeroInst

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

private abbrev badMultiQuery {SS RS T M E : Type} (M_cap tStar : ℕ) (okM : M → Bool) :
    (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool :=
  combinedBadQuery M_cap (fun _ => tStar) okM

local notation "MSt" => FSMultiState T RSt K I E
local notation "BMQ" => fun M_cap tStar okM x =>
  badMultiQuery (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_cap tStar okM x = true
local notation "GSP" => fun M_cap tStar okM =>
  GuardedSafePost (fun _ _ => True) (BMQ M_cap tStar okM)

local macro "bmq_close" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [badMultiQuery, combinedBadQuery, encBadMsg, queryADOutsideClass, $xs,*])
local macro "ret_ok" h:term : tactic =>
  `(tactic| exact .pure ⟨$h, le_rfl, by intros; simp_all; try (cases ‹_ ∧ _›; subst_vars; simp_all)⟩)

private def ShiftedHInv (M_cap tStar rem : ℕ) (h : MSt) : Prop :=
  h.sessions.length + rem ≤ M_cap ∧
  (∀ t' e sIdx, h.cache t' = some e → e.2.2.2 = some sIdx → sIdx < h.sessions.length ∧ t' = tStar)

private def ShiftedSlotOK (tStar : ℕ) (h : MSt) (t' sIdx : ℕ) : Prop :=
  sIdx < h.sessions.length ∧ t' = tStar

private theorem liftFSMulti_query_safe (M_cap tStar : ℕ) (okM : M → Bool) (sIdx : ℕ)
    (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (hq₀ : ¬ BMQ M_cap tStar okM (.inr ⟨sIdx, q₀⟩)) (h : MSt) :
    GSP M_cap tStar okM (fun z => z.2 = h)
      ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) := by
  have hq : ((liftFSMulti (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>=
        fun a => Pure.pure (a, h)) := by
    rw [lift_inr_query_eq]; simp [liftFSMulti, StateT.run_lift]
  rw [hq]; exact (GuardedSafePost.query (Q := BMQ M_cap tStar okM) hq₀).bind fun _ _ => .pure rfl

private theorem lookupMultiF_safe [DecidableEq I] [SampleableType K]
    (M_cap tStar : ℕ) (okM : M → Bool) (Ik : I) (h : MSt) :
    GSP M_cap tStar okM (fun z => z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h) := by
  unfold lookupMultiF; st_simp
  cases h.table.lookup Ik with
  | some _ => exact .pure ⟨rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind]
    refine (lift_sampleT_safe (fun _ => by simp [badMultiQuery, combinedBadQuery]) K h).bind
      fun ⟨_, h1⟩ hh1 => ?_
    dsimp only at hh1; subst hh1; st_simp; exact .pure ⟨rfl, rfl⟩

private theorem regSessMulti_safe [DecidableEq I] (M_cap tStar : ℕ) (okM : M → Bool)
    (Ik : I) (h : MSt) :
    GSP M_cap tStar okM
      (fun z => z.1 < z.2.sessions.length ∧ h.sessions.length ≤ z.2.sessions.length ∧
        z.2.sessions.length ≤ h.sessions.length + 1 ∧ z.2.cache = h.cache)
      ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h) := by
  unfold regSessMulti; st_simp; split_ifs with hmem
  · st_simp; exact .pure ⟨List.idxOf_lt_length_of_mem hmem, le_rfl, Nat.le_succ _, rfl⟩
  · st_simp; exact .pure ⟨by list_solve, by list_solve, by list_solve, rfl⟩

private theorem rootFSMulti_safe [DecidableEq I] [SampleableType I] [SampleableType K]
    (M_cap : ℕ) (okM : M → Bool) (prng : PRFPRNG KR RSt I K) (mo : Mode) (t' : ℕ) (Ik : I)
    (σ : RSt) (h : MSt) :
    GSP M_cap mo.tStar okM
      (fun z => (z.1.2.2.isSome = true → t' = mo.tStar) ∧
        z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      ((rootFSMulti (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng mo t' Ik σ).run h) := by
  have hInl : ∀ u, ¬ BMQ M_cap mo.tStar okM (.inl u) := fun _ => by simp [badMultiQuery, combinedBadQuery]
  unfold rootFSMulti; split_ifs with hlt heq hheal hheal2
  · st_simp; exact .pure ⟨fun hs => by simp at hs, rfl, rfl⟩
  · simp only [StateT.run_bind]
    refine (lift_sampleT_safe hInl I h).bind fun ⟨_, h1⟩ hh1 => ?_
    dsimp only at hh1; subst h1
    refine (lift_sampleT_safe hInl K h).bind fun ⟨_, h2⟩ hh2 => ?_
    dsimp only at hh2; subst h2; st_simp; exact .pure ⟨fun _ => heq, rfl, rfl⟩
  · simp only [StateT.run_bind]
    exact (lookupMultiF_safe M_cap mo.tStar okM Ik h).bind fun ⟨_, _⟩ ⟨hse, hca⟩ => by
      st_simp; exact .pure ⟨fun _ => heq, hse, hca⟩
  · simp only [StateT.run_bind]
    refine (lift_sampleT_safe hInl I h).bind fun ⟨_, h1⟩ hh1 => ?_
    dsimp only at hh1; subst h1; st_simp; exact .pure ⟨fun hs => by simp at hs, rfl, rfl⟩
  · st_simp; exact .pure ⟨fun hs => by simp at hs, rfl, rfl⟩

private theorem shifted_safeHooks [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (M_cap : ℕ) (okM : M → Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool) :
    EngineSafeHooks (fun _ _ => True) (BMQ M_cap mo.tStar okM)
      (ShiftedHInv (T := T) (RSt := RSt) (K := K) (I := I) (E := E) M_cap mo.tStar)
      (fun h₁ h₂ => h₁.sessions.length ≤ h₂.sessions.length)
      (ShiftedSlotOK mo.tStar) (pairOk okM) (fun _ => True) (fun _ => True)
      (hooksFSMulti cka prng fs Δcka mo false la) where
  hInv_mono hle hH := ⟨by have := hH.1; bound_solve, hH.2⟩
  hLe_refl _ := le_rfl
  hLe_trans := Nat.le_trans
  slot_mono hle hs := ⟨Nat.lt_of_lt_of_le hs.1 hle, hs.2⟩
  startSend_ok := fun {t0 _} _ _ _ γ0 σ0 r0 h hH => by
    dsimp only [hooksFSMulti]; rcases r0 with _ | c
    on_goal 1 =>
      rw [StateT.run_bind]
      refine (lift_sampleT_safe (fun _ => by simp [badMultiQuery, combinedBadQuery]) CCoins h).bind
        fun ⟨coins, h0⟩ hh0 => ?_
      dsimp only at hh0; subst h0; simp only [StateT.run_bind]
    on_goal 2 => simp only [StateT.run_bind, pure_bind]
    all_goals
      refine (rootFSMulti_safe M_cap okM prng mo t0 _ σ0 h).bind
        fun ⟨⟨σ', k0, sid⟩, h1⟩ ⟨hsid, hse1, hca1⟩ => ?_
      dsimp only at hsid hse1 hca1 ⊢
      have hReg : GSP M_cap mo.tStar okM
          (fun z => (∀ sIdx, z.1 = some sIdx → sIdx < z.2.sessions.length ∧ sid.isSome = true) ∧
            h1.sessions.length ≤ z.2.sessions.length ∧
            z.2.sessions.length ≤ h1.sessions.length + 1 ∧ z.2.cache = h1.cache)
          ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h1) := by
        cases sid with
        | none =>
          simp only [regSessOptMulti, StateT.run_pure]
          exact .pure ⟨fun _ hs => (by cases hs), le_rfl, Nat.le_succ _, rfl⟩
        | some Ik =>
          simp only [regSessOptMulti, StateT.run_map]
          exact (regSessMulti_safe M_cap mo.tStar okM Ik h1).map _ fun z ⟨hlt, hge, hle, hca⟩ =>
            ⟨fun sIdx hs => by injection hs with h'; subst h'; exact ⟨hlt, rfl⟩, hge, hle, hca⟩
      refine hReg.bind fun ⟨optIdx, h2⟩ ⟨hopt, hge2, hle2, hca2⟩ => ?_
      dsimp only at hopt hge2 hle2 hca2 ⊢; st_simp
      refine .pure ⟨⟨by dsimp only; have := hH.1; rw [← hse1] at this; bound_solve, fun t'' e sIdx he hs => ?_⟩,
        hse1 ▸ hge2, fun out hout sIdx hssv => ?_⟩
      · by_cases ht : t'' = t0
        · subst ht; simp only [Function.update_self, Option.some.injEq] at he; subst he
          obtain ⟨hlt, hsm⟩ := hopt sIdx hs; exact ⟨hlt, hsid hsm⟩
        · simp only [Function.update_of_ne ht, hca2, hca1] at he
          obtain ⟨hlt, heq⟩ := hH.2 t'' e sIdx he hs; exact ⟨Nat.lt_of_lt_of_le hlt (hse1 ▸ hge2), heq⟩
      · simp only [Option.some.injEq] at hout; subst hout
        cases optIdx with
        | none => simp at hssv
        | some idx0 =>
          simp only [Sum.inr.injEq] at hssv; subst hssv
          obtain ⟨hlt, hsm⟩ := hopt idx0 rfl; exact ⟨hlt, hsid hsm⟩
  startRecv_ok := fun {t0 rem} _ _ _ γ0 σ0 tn0 h hH => by
    have hH' : ShiftedHInv M_cap mo.tStar rem h := ⟨by have := hH.1; bound_solve, hH.2⟩
    dsimp only [hooksFSMulti]; st_simp
    rcases hca : h.cache t0 with _ | ⟨Tc, σc, k0, optIdx⟩
    on_goal 2 =>
      by_cases hTc : Tc = tn0
      · simp only [hTc, ↓reduceIte, StateT.run_pure]
        refine .pure ⟨hH', le_rfl, fun out hout idx' hrsv => ?_⟩
        simp only [Option.some.injEq] at hout; subst hout
        cases optIdx with
        | none => simp at hrsv
        | some idx0 => exact (Sum.inr.inj hrsv) ▸ hH.2 t0 (Tc, σc, k0, some idx0) idx0 hca rfl
      simp only [hTc, ↓reduceIte]
    all_goals
      split_ifs with hauth hheal
      · st_simp; exact .pure ⟨hH', le_rfl, fun _ hs => by cases hs⟩
      · simp only [StateT.run_bind]
        have ht_eq : t0 = mo.tStar := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hauth; exact hauth.2
        refine (lookupMultiF_safe M_cap mo.tStar okM (cka.receive γ0 tn0).2 h).bind
          fun ⟨_, h1⟩ ⟨hse1, hca1⟩ => ?_
        dsimp only at hse1 hca1 ⊢
        refine (regSessMulti_safe M_cap mo.tStar okM (cka.receive γ0 tn0).2 h1).bind
          fun ⟨sIdx, h2⟩ ⟨hlt2, hge2, hle2, hca2⟩ => ?_
        dsimp only at hlt2 hge2 hle2 hca2 ⊢; st_simp
        refine .pure ⟨⟨by dsimp only; have := hH.1; rw [← hse1] at this; bound_solve, fun t'' e idx' he hidx => ?_⟩,
          hse1 ▸ hge2, fun out hout idx' hrsv => ?_⟩
        · rw [hca2, hca1] at he
          obtain ⟨hlt0, heq0⟩ := hH.2 t'' e idx' he hidx
          exact ⟨Nat.lt_of_lt_of_le hlt0 (hse1 ▸ hge2), heq0⟩
        · simp only [Option.some.injEq] at hout; subst hout
          exact (Sum.inr.inj hrsv) ▸ ⟨hlt2, ht_eq⟩
      · st_simp; exact .pure ⟨hH', le_rfl, fun _ hs => by cases hs⟩
  fsSend_ok ctx P t' ssv hdr m pair h hH hssv hm := by
    dsimp only [hooksFSMulti]; cases ssv with
    | inl ss => st_simp; ret_ok hH
    | inr sIdx =>
      rcases hssv sIdx rfl with ⟨hsIdx_lt, hhdr_eq⟩
      have hsIdx_cap : ¬ M_cap ≤ sIdx := by have := hH.1; bound_solve
      st_simp; split
      on_goal 1 =>
        cases la
        on_goal 2 => st_simp [Bool.not_false]; ret_ok hH
        st_simp
        refine (liftFSMulti_query_safe M_cap mo.tStar okM sIdx _ (by bmq_close [hsIdx_cap]) h).bind
          fun ⟨res, h1⟩ hh1 => ?_
        dsimp only at hh1; subst h1; cases res
        · st_simp [Bool.not_false]; ret_ok hH
        st_simp [Bool.not_true]
      on_goal 2 => st_simp [Bool.not_true]
      all_goals
        rcases pair with _ | ⟨m₀, m₁⟩ <;> simp only [StateT.run_bind] <;>
          (dsimp only [pairOk] at hm
           refine (liftFSMulti_query_safe M_cap mo.tStar okM sIdx _
              (by first | bmq_close [hsIdx_cap, hm.1, hm.2, hhdr_eq]
                        | bmq_close [hsIdx_cap, hm, hhdr_eq]) _).bind
              fun ⟨e?, h2⟩ hh2 => ?_;
           dsimp only at hh2; subst h2; rcases e? with _ | e <;> (st_simp; ret_ok hH))
  fsRecv_ok ctx P t' rsv hdr e rec h hH hrsv _ := by
    dsimp only [hooksFSMulti]; cases rsv with
    | inl rs =>
      st_simp; exact .pure ⟨hH, le_rfl, fun _ _ _ hs _ hv => by
        cases hfr : fs.receive rs hdr e <;> simp_all⟩
    | inr sIdx =>
      rcases hrsv sIdx rfl with ⟨hsIdx_lt, hhdr_eq⟩
      have hsIdx_cap : ¬ M_cap ≤ sIdx := by have := hH.1; bound_solve
      st_simp; split
      on_goal 1 =>
        cases la
        on_goal 2 => st_simp [Bool.not_false]; ret_ok hH
        st_simp
        refine (liftFSMulti_query_safe M_cap mo.tStar okM sIdx _ (by bmq_close [hsIdx_cap]) h).bind
          fun ⟨res0, h1⟩ hh1 => ?_
        dsimp only at hh1; subst h1; cases res0
        · st_simp [Bool.not_false]; ret_ok hH
        st_simp [Bool.not_true]
      on_goal 2 => st_simp [Bool.not_true]
      all_goals
        split <;> simp only [StateT.run_bind] <;>
          (refine (liftFSMulti_query_safe M_cap mo.tStar okM sIdx _
              (by bmq_close [hsIdx_cap, hhdr_eq]) _).bind fun ⟨res, h2⟩ hh2 => ?_;
           dsimp only at hh2; subst h2; rcases res with _ | (_ | ⟨i, mo'⟩)
           · ret_ok hH
           · ret_ok hH
           · st_simp; split_ifs
             · st_simp; ret_ok hH
             · st_simp; rcases mo' with _ | m
               · rcases rec with _ | rec0 <;> ret_ok hH
               · ret_ok hH)
  reveal_ok ctx P vp h hH hvp := by
    dsimp only [hooksFSMulti]; rcases hvs_eq : vp.vS with _ | (ss | sIdx)
    · dsimp only; split_ifs <;> exact .pure ⟨hH, le_rfl⟩
    · dsimp only; split_ifs <;> exact .pure ⟨hH, le_rfl⟩
    · obtain ⟨_, hsIdx_lt, _⟩ := (hvp.1 sIdx hvs_eq).1
      have hsIdx_cap : ¬ M_cap ≤ sIdx := by have := hH.1; bound_solve
      dsimp only; cases la
      · st_simp
        refine (liftFSMulti_query_safe M_cap mo.tStar okM sIdx _ (by bmq_close [hsIdx_cap]) h).bind
          fun ⟨res, h1⟩ hh1 => ?_
        dsimp only at hh1; subst hh1; cases res
        · exact .pure ⟨hH, le_rfl⟩
        · dsimp only; split_ifs <;> exact .pure ⟨hH, le_rfl⟩
      · exact .pure ⟨hH, le_rfl⟩
  commit_ok _ _ _ _ _ := by dsimp only [hooksFSMulti]; st_simp; exact .pure ⟨rfl, rfl⟩

private theorem redFSAuthDFShiftedPaperMultiGen_badMultiQuery_zero
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {okB okM : M → Bool} (hok : ∀ m, okB m = true → okM m = true)
    (q Δcka qep l t : ℕ) (ht0 : 0 < t) (authH la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okB A) :
    (redFSAuthDFShiftedPaperMultiGen cka prng fs lam Δcka qep l t authH la A).IsQueryBoundP
      (BMQ q t okM) 0 := by
  have hInl : ∀ u, ¬ BMQ q t okM (.inl u) := fun _ => by simp [badMultiQuery, combinedBadQuery]
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun x hx => by cases x <;> exact hx
  let mo : Mode := ⟨authH, some (l - 1), t⟩
  let mo' : Mode := ⟨true, some (l - 1), t⟩
  let hk := hooksFSMulti cka prng fs Δcka mo false la
  let impl := implEDFShiftedPaperGen (!authH) l hk (2 + Δcka) qep fs.maxSkip t mo'.cfg mo'.policy
  have hzh := shifted_safeHooks (M := M) (E := E) q okM cka prng fs Δcka mo la
  unfold redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper; rw [bind_assoc]
  apply guardedSafePost_to_isQueryBoundP (post := fun _ => True)
  have hInit : GSP q t okM (fun es₀ => SlotESInv (ShiftedHInv q t) (ShiftedSlotOK t) q es₀)
      (initFSMultiRaw cka prng fs lam mo false) := by
    unfold initFSMultiRaw
    refine (GuardedSafePost.liftComp_unif hInl ($ᵗ KR : ProbComp KR)).bind fun kr _ =>
      (GuardedSafePost.liftComp_unif hInl ($ᵗ KC : ProbComp KC)).bind fun kc _ =>
        (rootFSMulti_safe q okM prng mo 0 lam (prng.init kr) {}).bind
          fun ⟨⟨σ, k0, sid⟩, h1⟩ ⟨hsid, hse1, hca1⟩ => ?_
    dsimp only at hsid hse1 hca1 ⊢
    have hsid_none : sid = none := by
      cases h : sid with
      | none => rfl
      | some _ => exfalso; have := hsid (by simp [h]); dsimp only [mo] at this; bound_solve
    subst hsid_none; simp only [regSessOptMulti, StateT.run_pure, pure_bind]
    refine .pure ⟨fun P => ?_, by simp [ShiftedHInv, hse1, hca1]⟩
    cases P <;> refine ⟨fun _ hs => by simp [mkParties] at hs, fun _ _ hr => by simp [mkParties] at hr⟩
  refine hInit.bind fun es₀ hes₀ => ?_
  refine (safe_simulateQ_run_fuel_bad
    (badSendMsgDF (St := PartyState Γ T RSt SS RS) (Coins := CCoins) (C := Header T × E) okB)
    (BMQ q t okM) (SlotESInv (ShiftedHInv q t) (ShiftedSlotOK t)) impl
    (fun u _ st hst => coinsE_safe hInl u st hst)
    (fun qr rem es hnb hes => by
      have hStp := hes.mono_of hzh (Nat.le_succ rem)
      dsimp only [impl, implEDFShiftedPaperGen]
      rcases qr with ((((q1 | q2) | q3) | q4) | q5) | q6
      · exact (transmitE_safe hzh trivial (2 + Δcka) qep mo'.policy q1 es
          (hok _ (by simpa [badSendMsgDF] using hnb)) hes).mono fun _ h => h.2
      · have hm01 : okB q2.2.1 = true ∧ okB q2.2.2.1 = true := by
          simpa [badSendMsgDF, Bool.or_eq_false_iff] using hnb
        exact (challE_safe hzh trivial (2 + Δcka) qep mo'.cfg mo'.policy q2 es
          (fun _ => ⟨hok _ hm01.1, hok _ hm01.2⟩) hes).mono fun _ h => h.2
      · exact deliverE_safe hzh fs.maxSkip mo'.cfg q3 es trivial hes
      · change GSP q t okM _ ((injectEGen (!authH) hk (2 + Δcka) qep t mo'.cfg q4).run es)
        cases authH
        · rcases q4 with ⟨Pt, c⟩
          unfold injectEGen injectEB1; st_simp [Bool.not_false]; split
          · exact .pure hStp
          · exact vRecv_injForge_safe hzh Pt c es trivial hes (fun t' => qep + 1 < t')
              (fun pos => trivB1 t es.g pos) mo'.cfg rfl rfl (fun _ _ _ => rfl)
              (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        · unfold injectEGen; st_simp [Bool.not_true]
          exact injectE_safe hzh (2 + Δcka) qep mo'.cfg q4 es trivial hes
      · change GSP q t okM _ ((corrEShiftedPaper l hk mo'.policy q5).run es)
        unfold corrEShiftedPaper; st_simp; split
        · exact .pure hStp
        · split
          · st_simp [abortE]; exact .pure hStp
          · exact corrE_reveal_safe hzh q5 (fun g => afterCorrShifted l g q5) (fun _ => rfl) es hes
      · change GSP q t okM _ ((deliverForgeEGen (!authH) hk (2 + Δcka) qep t mo'.cfg q6).run es)
        cases authH
        · rcases q6 with ⟨Pt, c, c'⟩
          unfold deliverForgeEGen deliverForgeEB1; st_simp [Bool.not_false]; split
          · exact .pure hStp
          · cases es.g.inTransit Pt.other c with
            | none => exact .pure hStp
            | some r =>
              dsimp only; split
              · exact .pure hStp
              · exact vRecv_injForge_safe hzh Pt c' es trivial hes
                  (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true)
                  (fun pos => trivB1 t es.g pos) mo'.cfg rfl rfl (fun _ _ _ => rfl)
                  (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        · unfold deliverForgeEGen; st_simp [Bool.not_true]
          exact deliverForgeE_safe hzh (2 + Δcka) qep mo'.cfg q6 es trivial hes)
    q A hq' hsh es₀ hes₀).bind fun _ _ => .pure trivial

end ShiftedZeroInst

/-! ## 2. `sampleT Bool` Coin-Averaging Helpers -/

private theorem two_mul_evalDist_unif_bool_bind (f : Bool → ProbComp Bool) :
    2 * 𝒟[($ᵗ Bool : ProbComp Bool) >>= f] {true} = 𝒟[f true] {true} + 𝒟[f false] {true} := by
  have hfg : (($ᵗ Bool : ProbComp Bool) >>= f) =
      (do let sel ← ($ᵗ Bool : ProbComp Bool); if sel then f true else f false) := by
    congr 1; ext b; cases b <;> rfl
  rw [hfg, Computational.Proofs.GameHop.Rnd.evalDist_uniformBool_ite_true]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

private theorem simulateQ_sampleT_run_eq {κ ι σ : Type} {G : OracleSpec.{0, 0} κ}
    {T : OracleSpec.{0, 0} ι} (f : QueryImpl unifSpec (OracleComp T))
    (impl : QueryImpl (unifSpec + G) (StateT σ (OracleComp T)))
    (hInl : ∀ n s, (impl (.inl n)).run s = (f n >>= fun u => pure (u, s)))
    {α : Type} [SampleableType α] (s : σ) :
    (simulateQ impl (sampleT (tspec := G) α)).run s =
      (simulateQ f ($ᵗ α : ProbComp α) >>= fun a => pure (a, s)) := by
  unfold sampleT
  induction ($ᵗ α : ProbComp α) using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind n k ih =>
    change (simulateQ impl ((query (spec := unifSpec + G) (.inl n)) >>= fun u =>
        liftComp (k u) (unifSpec + G))).run s =
      ((f n >>= fun u => simulateQ f (k u)) >>= fun a => pure (a, s))
    rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query, hInl n s]
    simp only [bind_assoc, pure_bind]
    exact congrArg (f n >>= ·) (funext fun u => ih u s)

private theorem sampleT_bind_isQueryBoundP {ι : Type} {G : OracleSpec.{0, 0} ι}
    {α β : Type} [SampleableType α]
    (Pbad : (unifSpec + G).Domain → Prop) [DecidablePred Pbad]
    (hInl : ∀ n, ¬ Pbad (.inl n)) {k : ℕ} (f : α → OracleComp (unifSpec + G) β)
    (hf : ∀ a, (f a).IsQueryBoundP Pbad k) :
    (sampleT (tspec := G) α >>= f).IsQueryBoundP Pbad k := by
  refine isQueryBoundP_bind_zero_left ?_ hf; unfold sampleT
  exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
    (fun n => ⟨False.elim, fun h => hInl n h⟩)
    (Computational.Proofs.GameHop.StateSim.isQueryBoundP_false ($ᵗ α : ProbComp α) 0)

theorem multiSessPubToAD_sampleT_bind {Pt : Type} (codec : SignalMessageProtoCodec) {ℓ : ℕ}
    {α : Type} [SampleableType α] (RBr : α → MultiSessPubFsAdv Pt ℓ) :
    multiSessPubToAD codec (sampleT α >>= RBr) =
      (sampleT α >>= fun a => multiSessPubToAD codec (RBr a)) := by
  let S := multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
  unfold multiSessPubToAD; dsimp only
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_sampleT_run_eq (T := unifSpec + S)
      (fun n => (query (spec := unifSpec + S) (Sum.inl n) : OracleComp (unifSpec + S) _)) _
      (fun _ _ => by simp [StateT.run_lift])]
  simp only [StateT.run'_eq, sampleT, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

theorem twoModeMultiSessBounds_sampleT_bool
    {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {α : Type} {B qR M qd : ℕ}
    (Adv : Bool → Bool → α → MultiSessFsAdv Pt ℓ)
    (hTrue : TwoModeMultiSessBounds B qR M qd (Adv true))
    (hFalse : TwoModeMultiSessBounds B qR M qd (Adv false))
    (honeAD : ∀ la j o, ∃ k₀ : ℕ, ∀ gMain,
      (Adv gMain la o).IsQueryBoundP
        (fun t => onSess (fsOutsideClass
          (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) k₀) j t = true) 0) :
    TwoModeMultiSessBounds B qR M qd
      (fun la o => sampleT Bool >>= fun gMain => Adv gMain la o) where
  offRange la o := sampleT_bind_isQueryBoundP _ (fun _ => by simp [sessOffRange]) _
    (Bool.rec (hFalse.offRange la o) (hTrue.offRange la o))
  decBound la o := sampleT_bind_isQueryBoundP _ (fun _ => by simp [onAnySess]) _
    (Bool.rec (hFalse.decBound la o) (hTrue.decBound la o))
  shortAD la o := sampleT_bind_isQueryBoundP _ (fun _ => by simp [onAnySess]) _
    (Bool.rec (hFalse.shortAD la o) (hTrue.shortAD la o))
  guardedShort la o := by
    unfold GuardedMultiInjectShort sampleT
    exact (GuardedSafePost.liftComp_unif
      (tspec := multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32))
      (fun _ => False.elim) ($ᵗ Bool : ProbComp Bool)).bind fun gMain _ =>
        Bool.rec (hFalse.guardedShort la o) (hTrue.guardedShort la o) gMain
  oneADClass la j o := by
    obtain ⟨k₀, hk₀⟩ := honeAD la j o
    exact ⟨k₀, sampleT_bind_isQueryBoundP _ (fun _ => by simp [onSess]) _ (hk₀ ·)⟩

private theorem two_mul_sessLift_sampleT_bool {ι σ : Type} {G : OracleSpec.{0, 0} ι}
    (sub : QueryImpl G (StateT σ ProbComp)) (st : ℕ → σ)
    (Adv : Bool → OracleComp (unifSpec + multiSessSpec G) Bool) :
    2 * 𝒟[(simulateQ (sessLift sub) (sampleT Bool >>= Adv)).run' st] {true} =
      𝒟[(simulateQ (sessLift sub) (Adv true)).run' st] {true} +
      𝒟[(simulateQ (sessLift sub) (Adv false)).run' st] {true} := by
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_sampleT_run_eq (QueryImpl.id' unifSpec) (sessLift sub) (fun _ _ => by simp [sessLift]),
    simulateQ_id', map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact two_mul_evalDist_unif_bool_bind fun gMain =>
    (simulateQ (sessLift sub) (Adv gMain)).run st >>= fun x => pure x.1

theorem multiSessRealWinProb_add_eq_two_mul_sampleT_bool
    {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Adv : Bool → Bool → MultiSessFsAdv Pt ℓ) (la : Bool) :
    multiSessRealWinProb C ℓ encT idOf (Adv true) la +
      multiSessRealWinProb C ℓ encT idOf (Adv false) la =
    2 * multiSessRealWinProb C ℓ encT idOf
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la :=
  (two_mul_sessLift_sampleT_bool _ _ (fun gMain => Adv gMain la)).symm

theorem multiSessEndWinProb_sampleT_bool_eq_zero
    {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ)
    (Adv : Bool → Bool → MultiSessFsAdv Pt ℓ) (la : Bool)
    (hTrue : multiSessEndWinProb C ℓ encT idOf qR (Adv true) la = 0)
    (hFalse : multiSessEndWinProb C ℓ encT idOf qR (Adv false) la = 0) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la = 0 := by
  have h2 : 2 * multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la = 0 := by
    unfold multiSessEndWinProb at *; dsimp only at *
    simp only [← StateT.run'_eq] at hTrue hFalse ⊢
    rw [two_mul_sessLift_sampleT_bool _ _ (fun gMain => Adv gMain la), hTrue, hFalse, add_zero]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## 3. Public Libsignal Multi-Session Bridges -/

section LibsignalBridges

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

local notation "AdvDF" =>
  AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "pubAD" => multiSessPubToAD protoSignalCodec
local notation "okPub" => fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB (Prod.fst m)
local notation "okAt" => fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB (Prod.fst m)
local notation "dh" => dhScheme Dh
local notation "rPRNG" => rootPRNG C.F
local notation "lFS₀" => fun encT idOf => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "rWin" => multiSessRealWinProb C ℓ
local notation "rTwo" => fun encT idOf f => rWin encT idOf f false + rWin encT idOf f true
local notation "eWin" => multiSessEndWinProb C ℓ
local notation "fsBnd" => fun encT idOf qR =>
  fsAuthCompBoundWith C protoSignalCodec ℓ qR (fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR)
local notation "bMain" => fun encPt encT idOf => localAuthDFPaperBucketMain dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "bForg" => fun encPt encT idOf => localAuthDFPaperBucketForgedHdr dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "bSess" => fun q qep tL => ((qep + 2) - healEpoch tL) * q
local notation "bIco" => fun qep tL => Finset.Ico (healEpoch tL) (qep + 2)
local notation "qMin" => fun q => min (2 * q) (q + 2)
local notation "TMB" => TwoModeMultiSessBounds maxForwardJumps
local notation "RAC" => fun encT idOf => RouterAdvCompat C protoSignalCodec ℓ encT (pure ()) (fun _ => idOf) maxForwardJumps
local notation "adOut" => fun k₀ j t =>
  onSess (fsOutsideClass (fun ap : Header Pt × LibsignalMsgPublicPart => Prod.fst (Prod.fst ap)) k₀) j t = true
local notation "bCompat" => fun encT idOf q qR qep tL RBr F =>
  RAC encT idOf qR (bSess q qep tL)
    (fun la (_ : Unit) => pubAD (sampleT Bool >>= fun gMain => RBr gMain la))
    (fun stage la idx _ => F stage la (idx % q) (healEpoch tL + idx / q))
local notation "bSum" => fun encT idOf q qR qep tL F =>
  (∑ t ∈ bIco qep tL, ∑ j ∈ Finset.range q, fsBnd encT idOf qR (fun stage la => F stage la j t)) +
    4 * macForgeryTerm C q
local notation "shGen" => fun encPt encT idOf => redFSAuthDFShiftedPaperMultiGen dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "shD2" => fun encPt encT idOf => redFSAuthDFShiftedDir2PaperMulti dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "shPap" => fun encPt encT idOf => redFSAuthDFShiftedPaperMulti dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "locD2" => fun encPt encT idOf => localAuthDFShiftedDir2Paper dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "locPap" => fun encPt encT idOf => localAuthDFShiftedPaper dh (rPRNG encPt) (lFS₀ encT idOf)
local notation "shSum" => fun encT idOf q F =>
  (∑ j ∈ Finset.range q, fsBnd encT idOf (qMin q) (fun stage la => F stage la j)) + 4 * macForgeryTerm C q
local notation "shCompat" => fun encT idOf q R F =>
  RAC encT idOf (qMin q) q (fun la (_ : Unit) => pubAD (R la)) (fun stage la j _ => F stage la j)
local notation "MQ" => MakesAtMostQueries
local notation "EMOk" => EncMsgsOk okAt
local notation "MQDF" => MakesAtMostQueriesDF
local notation "SMOk" => SendMsgsOkDF okPub

/-- `TwoModeMultiSessBounds` (`M = q`) for `multiSessPubToAD` on `redFSAuthDFShiftedPaperMultiGen`. -/
theorem redFSAuthDFShiftedPaperMultiGen_twoModeMultiSessBounds
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka qep l t : ℕ) (ht0 : 0 < t) (authH : Bool)
    (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) (hg : GuardedSMDFShort A) :
    TMB (2 * q) q q (fun la (_ : Unit) => pubAD (shGen encPt encT idOf lam Δcka qep l t authH la A)) :=
  twoModeMultiSessBounds_of_badQuery q q (fun _ => t) _
    (fun la => redFSAuthDFShiftedPaperMultiGen_badMultiQuery_zero dh (rPRNG encPt) (lFS₀ encT idOf) lam
      (fun _ hm => atomicShortPubB_imp_shortB hm) q Δcka qep l t ht0 authH la A hq hsh)
    (fun la => Computational.Proofs.E2E.SessionAuthMultiDec.redFSAuthDFShiftedPaperMultiGen_dec_onAnySess
      dh (rPRNG encPt) (lFS₀ encT idOf) lam q Δcka qep l t authH la A hq)
    (fun la => Computational.Proofs.E2E.SessionAuthMultiShort.redFSAuthDFShiftedPaperMultiGen_guardedMultiInjectShort
      C Dh encPt encT idOf lam hℓ Δcka qep l t authH la A hsh hg)

theorem localAuthDFShiftedDir2Paper_le_multiSessRealWinProb
    (hD : ∀ k x, C.D k (C.E k x) = x) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep l t : ℕ) (ht2 : 2 ≤ t) (hl : l = t - 1)
    (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) :
    let Adv := fun la => pubAD (shD2 encPt encT idOf lam qep l t la A)
    𝒟[locD2 encPt encT idOf lam 0 qep l (some (l - 1)) t A] {true} ≤ rTwo encT idOf Adv :=
  Computational.Proofs.E2E.SessionAuthMultiReal.localAuthDFShiftedDir2Paper_le_multiSessRealWinProb
    ℓ Pt C Dh hD encPt encT hinj hdum idOf lam hℓ q qep l t ht2 hl A hq hsh

theorem localAuthDFShiftedPaper_le_multiSessRealWinProb
    (hD : ∀ k x, C.D k (C.E k x) = x) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka qep l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) :
    let Adv := fun la => pubAD (shPap encPt encT idOf lam Δcka qep l t la A)
    𝒟[locPap encPt encT idOf lam Δcka qep l (some (l - 1)) t A] {true} ≤ rTwo encT idOf Adv :=
  Computational.Proofs.E2E.SessionAuthMultiReal.localAuthDFShiftedPaper_le_multiSessRealWinProb
    ℓ Pt C Dh hD encPt encT hinj hdum idOf lam hℓ q Δcka qep l t ht3 hl A hq hsh

theorem multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep l t : ℕ) (authH la : Bool)
    (A : AdvDF) (hq : MQDF A q) (hqR : qMin q ≤ qR) :
    eWin encT idOf qR (fun la' => pubAD (shGen encPt encT idOf lam Δcka qep l t authH la' A)) la = 0 :=
  Computational.Proofs.E2E.SessionAuthMultiEnd.multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min
    ℓ Pt C Dh encPt encT idOf lam q qR Δcka qep l t authH la A hq hqR

private theorem shifted_le_fsAuthCompBoundWith_min_aux
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka qep l t : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht0 : 0 < t) (authH : Bool) (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) (hg : GuardedSMDFShort A)
    (F : Bool → Bool → ℕ → FsAdv Pt ℓ)
    (hcompat : shCompat encT idOf q (fun la => shGen encPt encT idOf lam Δcka qep l t authH la A) F)
    (hF_q : ∀ j < q, ∀ stage la, MQ (F stage la j) (qMin q))
    (hF_sh : ∀ j < q, ∀ stage la, EMOk (F stage la j)) {lhs : ℝ≥0∞}
    (hReal : lhs ≤ rTwo encT idOf (fun la => pubAD (shGen encPt encT idOf lam Δcka qep l t authH la A))) :
    lhs ≤ shSum encT idOf q F := by
  have hbds0 := redFSAuthDFShiftedPaperMultiGen_twoModeMultiSessBounds ℓ Pt C Dh encPt encT idOf
    lam hℓ q Δcka qep l t ht0 authH A hq hsh hg
  have h12 : ∀ x : ℝ≥0∞, x ≤ 2 * x := fun x => by
    calc x = 1 * x := (one_mul x).symm
      _ ≤ 2 * x := by gcongr; norm_num
  refine hReal.trans ((h12 _).trans ?_)
  exact multiSess_two_modes_le_sum_fsAuthCompBoundWith_min C ℓ encT idOf q q hq32 _ F hℓ hinj hdum
    ⟨hbds0.offRange, hbds0.decBound, hbds0.shortAD, hbds0.guardedShort, hbds0.oneADClass⟩
    hcompat hF_q hF_sh
    (multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min ℓ Pt C Dh encPt encT idOf lam q
      (qMin q) Δcka qep l t authH false A hq le_rfl)
    (multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min ℓ Pt C Dh encPt encT idOf lam q
      (qMin q) Δcka qep l t authH true A hq le_rfl)

theorem localAuthDFShiftedDir2Paper_le_fsAuthCompBoundWith_min
    (hD : ∀ k x, C.D k (C.E k x) = x) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep l t : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht2 : 2 ≤ t) (hl : l = t - 1) (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) (hg : GuardedSMDFShort A)
    (F : Bool → Bool → ℕ → FsAdv Pt ℓ)
    (hcompat : shCompat encT idOf q (fun la => shD2 encPt encT idOf lam qep l t la A) F)
    (hF_q : ∀ j < q, ∀ stage la, MQ (F stage la j) (qMin q))
    (hF_sh : ∀ j < q, ∀ stage la, EMOk (F stage la j)) :
    𝒟[locD2 encPt encT idOf lam 0 qep l (some (l - 1)) t A] {true} ≤ shSum encT idOf q F :=
  shifted_le_fsAuthCompBoundWith_min_aux ℓ Pt C Dh encPt encT hinj hdum idOf lam hℓ q 0 qep l t
    hq32 (by bound_solve) false A hq hsh hg F hcompat hF_q hF_sh
    (localAuthDFShiftedDir2Paper_le_multiSessRealWinProb ℓ Pt C Dh hD encPt encT hinj hdum idOf lam
      hℓ q qep l t ht2 hl A hq hsh)

theorem localAuthDFShiftedPaper_le_fsAuthCompBoundWith_min
    (hD : ∀ k x, C.D k (C.E k x) = x) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q Δcka qep l t : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    (A : AdvDF) (hq : MQDF A q) (hsh : SMOk A) (hg : GuardedSMDFShort A)
    (F : Bool → Bool → ℕ → FsAdv Pt ℓ)
    (hcompat : shCompat encT idOf q (fun la => shPap encPt encT idOf lam Δcka qep l t la A) F)
    (hF_q : ∀ j < q, ∀ stage la, MQ (F stage la j) (qMin q))
    (hF_sh : ∀ j < q, ∀ stage la, EMOk (F stage la j)) :
    𝒟[locPap encPt encT idOf lam Δcka qep l (some (l - 1)) t A] {true} ≤ shSum encT idOf q F :=
  shifted_le_fsAuthCompBoundWith_min_aux ℓ Pt C Dh encPt encT hinj hdum idOf lam hℓ q Δcka qep l t
    hq32 (by bound_solve) true A hq hsh hg F hcompat hF_q hF_sh
    (localAuthDFShiftedPaper_le_multiSessRealWinProb ℓ Pt C Dh hD encPt encT hinj hdum idOf lam hℓ
      q Δcka qep l t ht3 hl A hq hsh)

private theorem bucket_of_branches_gen
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qR qep : ℕ) (hcut : qR + (maxForwardJumps + 1) ≤ 2 ^ 32)
    (tL : Option ℕ) (par : Bool) (A : AdvDF) (RBr : Bool → Bool → MultiSessPubFsAdv Pt ℓ)
    (F : Bool → Bool → ℕ → ℕ → FsAdv Pt ℓ)
    (hRealMain : 𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr true la)))
    (hRealForged : 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr false la)))
    (hbdsMain : TMB qR (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr true la)))
    (hbdsForged : TMB qR (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr false la)))
    (honeAD : ∀ la j, ∃ k₀ : ℕ, ∀ gMain, (pubAD (RBr gMain la)).IsQueryBoundP (adOut k₀ j) 0)
    (hcompat : bCompat encT idOf q qR qep tL RBr F)
    (hF_q : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, MQ (F stage la j t) qR)
    (hF_sh : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, EMOk (F stage la j t))
    (hend : ∀ gMain la : Bool, eWin encT idOf qR (fun la' => pubAD (RBr gMain la')) la = 0) :
    𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} + 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤
      bSum encT idOf q qR qep tL F := by
  let Adv : Bool → Bool → MultiSessFsAdv Pt ℓ := fun gMain la => pubAD (RBr gMain la)
  let AdvCoin : Bool → MultiSessFsAdv Pt ℓ := fun la => pubAD (sampleT Bool >>= fun gMain => RBr gMain la)
  have hFunEq : AdvCoin = (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') := by
    funext la'; exact multiSessPubToAD_sampleT_bind protoSignalCodec (fun gMain => RBr gMain la')
  have hbdsCoin : TMB qR (bSess q qep tL) q (fun la (_ : Unit) => AdvCoin la) := by
    rw [show (fun la (_ : Unit) => AdvCoin la) =
        (fun la (_ : Unit) => sampleT Bool >>= fun gMain => Adv gMain la) from by
      funext la _; exact congrFun hFunEq la]
    exact twoModeMultiSessBounds_sampleT_bool (fun gMain la _ => Adv gMain la) hbdsMain hbdsForged (fun la j _ => honeAD la j)
  have hSum : 𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} + 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤
      2 * rTwo encT idOf AdvCoin := by
    refine (add_le_add hRealMain hRealForged).trans (le_of_eq ?_)
    have h1 : rTwo encT idOf (Adv true) + rTwo encT idOf (Adv false) =
        (rWin encT idOf (Adv true) false + rWin encT idOf (Adv false) false) +
        (rWin encT idOf (Adv true) true + rWin encT idOf (Adv false) true) := by dsimp only; ac_rfl
    rw [h1, multiSessRealWinProb_add_eq_two_mul_sampleT_bool C ℓ encT idOf Adv false,
      multiSessRealWinProb_add_eq_two_mul_sampleT_bool C ℓ encT idOf Adv true, ← mul_add, ← hFunEq]
  have hIdx (idx : ℕ) (hidx : idx < bSess q qep tL) :
      idx % q < q ∧ healEpoch tL + idx / q ∈ bIco qep tL := by
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hidx
    have hdiv : idx / q < (qep + 2) - healEpoch tL := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨Nat.mod_lt idx hq0, ?_⟩
    rw [Finset.mem_Ico]; generalize idx / q = d at hdiv ⊢; bound_solve
  have hendC : ∀ la, eWin encT idOf qR AdvCoin la = 0 := fun la => by
    rw [hFunEq]; exact multiSessEndWinProb_sampleT_bool_eq_zero C ℓ encT idOf qR Adv la (hend true la) (hend false la)
  refine hSum.trans ((sessionHybrid_two_modes_le_sum_fsAuthCompBoundWith C ℓ encT idOf qR (bSess q qep tL) q AdvCoin
    (fun stage la idx => F stage la (idx % q) (healEpoch tL + idx / q)) hℓ hinj hdum hcut hbdsCoin hcompat
    (fun idx hidx stage la => hF_q _ (hIdx idx hidx).1 _ (hIdx idx hidx).2 stage la)
    (fun idx hidx stage la => hF_sh _ (hIdx idx hidx).1 _ (hIdx idx hidx).2 stage la)
    (hendC false) (hendC true)).trans (add_le_add ?_ le_rfl))
  by_cases hle : healEpoch tL ≤ qep + 2
  · rw [sum_range_mul_mod_div ((qep + 2) - healEpoch tL) q
      (fun j d => fsBnd encT idOf qR (fun stage la => F stage la j (healEpoch tL + d))),
      Finset.sum_Ico_eq_sum_range]
  · simp [Nat.sub_eq_zero_of_le (by bound_solve : qep + 2 ≤ healEpoch tL),
      Finset.Ico_eq_empty (by bound_solve : ¬ healEpoch tL < qep + 2)]

theorem localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (par : Bool) (A : AdvDF) (RBr : Bool → Bool → MultiSessPubFsAdv Pt ℓ)
    (F : Bool → Bool → ℕ → ℕ → FsAdv Pt ℓ)
    (hRealMain : 𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr true la)))
    (hRealForged : 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr false la)))
    (hbdsMain : TMB (2 * q) (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr true la)))
    (hbdsForged : TMB (2 * q) (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr false la)))
    (honeAD : ∀ la j, ∃ k₀ : ℕ, ∀ gMain, (pubAD (RBr gMain la)).IsQueryBoundP (adOut k₀ j) 0)
    (hcompat : bCompat encT idOf q (2 * q) qep tL RBr F)
    (hF_q : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, MQ (F stage la j t) (2 * q))
    (hF_sh : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, EMOk (F stage la j t))
    (hend : ∀ gMain la : Bool, eWin encT idOf (2 * q) (fun la' => pubAD (RBr gMain la')) la = 0) :
    𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} + 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤
      bSum encT idOf q (2 * q) qep tL F :=
  bucket_of_branches_gen ℓ Pt C Dh encPt encT hinj hdum idOf lam hℓ q (2 * q) qep
    (by change 2 * q + (25000 + 1) ≤ 2 ^ 32; bound_solve) tL par A RBr F hRealMain hRealForged
    hbdsMain hbdsForged honeAD hcompat hF_q hF_sh hend

theorem localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches_min
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (hq32 : 2 * q + 25002 < 2 ^ 32)
    (tL : Option ℕ) (par : Bool) (A : AdvDF) (RBr : Bool → Bool → MultiSessPubFsAdv Pt ℓ)
    (F : Bool → Bool → ℕ → ℕ → FsAdv Pt ℓ)
    (hRealMain : 𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr true la)))
    (hRealForged : 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤ rTwo encT idOf (fun la => pubAD (RBr false la)))
    (hbdsMain : TMB (qMin q) (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr true la)))
    (hbdsForged : TMB (qMin q) (bSess q qep tL) q (fun la (_ : Unit) => pubAD (RBr false la)))
    (honeAD : ∀ la j, ∃ k₀ : ℕ, ∀ gMain, (pubAD (RBr gMain la)).IsQueryBoundP (adOut k₀ j) 0)
    (hcompat : bCompat encT idOf q (qMin q) qep tL RBr F)
    (hF_q : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, MQ (F stage la j t) (qMin q))
    (hF_sh : ∀ j < q, ∀ t ∈ bIco qep tL, ∀ stage la, EMOk (F stage la j t))
    (hend : ∀ gMain la : Bool, eWin encT idOf (qMin q) (fun la' => pubAD (RBr gMain la')) la = 0) :
    𝒟[bMain encPt encT idOf lam 1 qep tL par A] {true} + 𝒟[bForg encPt encT idOf lam 1 qep tL par A] {true} ≤
      bSum encT idOf q (qMin q) qep tL F :=
  bucket_of_branches_gen ℓ Pt C Dh encPt encT hinj hdum idOf lam hℓ q (qMin q) qep
    (by change min (2 * q) (q + 2) + (25000 + 1) ≤ 2 ^ 32; bound_solve) tL par A RBr F hRealMain
    hRealForged hbdsMain hbdsForged honeAD hcompat hF_q hF_sh hend

end LibsignalBridges

end

end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
