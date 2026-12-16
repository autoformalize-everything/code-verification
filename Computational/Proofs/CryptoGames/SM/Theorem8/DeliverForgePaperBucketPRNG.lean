/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aSplit
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bMain
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGPotOK
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGHop2Base
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGHop2TopHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGInactive
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEval
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Stage-2 `(tL, par)` Bucket Ascending `t`-Hybrid PRF-PRNG Reduction (`[B7]` × `[B8]`, Piece `(B)`)

Re-exports `DeliverForgeBucketPRNGDefs` and assembles the parity-slot bijection, shallow Hop-2a
`Main + ForgedHdr` split, `Main`/`ForgedHdr` ascending telescopes, and costed query/advantage
bridges for `redPRNGAuthDF{,Paper}Bucket{Hybrid,Split,Packed}Prog`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

public section

open scoped ENNReal
open OracleSpec OracleComp MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aSplit
  (isHonestHdrCache UnsplitInvGen Split2aHooksSpec Split2aStepSame Split2aStepDisj
   Split2aEngineSpec healEpoch_lt_of_admissible_ne deliverE_eq_and_unsplitInv_gen
   postVRecvCont vRecv_post_not_newForged_gen injectE_eq_of_isNewForged_false_gen
   injectE_isNewForged_true_gen transmitRawSplit transmitRaw_support_unsplitInv_gen
   split2a_le_main_add_forged support_rootHybridGen_props split2a_step_pure_same)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
  (BucketStOps resolveCorrRootGen resolveCorrRootGen_of_none isHonestHdrGen_eq_of_relCacheStepOpt
   spPinStepGen RelStepRootOpt
   leComp_rootInitGen_step HooksForgedSpec SyncStepGen DoomedForgedGen StepRelRawGen
   syncStepGen_set_win syncStepGen_of_vRecv_accept run_commitE_prngBucket inTransit_mem transmitRawGen
   leComp_vRecv_cached_gen leComp_transmitRaw_gen leComp_deliverE_gen
   leComp_injectE_gen leComp_corrRaw_gen doomed_transmitRaw_gen doomed_deliverE_gen
   doomed_vRecv_inj_gen doomed_injectE_gen doomed_corrRaw_gen authOut_eq_false_of_doomedGen)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bMain
  (party_eq_other_of_ne_main ltOpt_of_ge_healEpoch SyncStepMainGen startRecvMainGen
   HooksMainSpec leComp_deliverE_main_gen postVRecvMainCont leComp_vRecv_injPost_main_gen
   leComp_injectE_main_gen leComp_transmitRaw_main_gen revealMainGen corrRawMainGen
   leComp_corrRaw_main_gen)

namespace CryptoGames.SM.Construction.DeliverForge

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

/-! ## 1. `Finset` Parity-Slot Bijection (`ForgedHdr` `t0 ↦ t0`, `Main` `t0 ↦ t0 + 1`) -/

section ParitySlotBijection

@[expose] def slotDispatchGen (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (f_forged f_main : ℕ → ℝ≥0∞) (t : ℕ) : ℝ≥0∞ :=
  if isActiveBucketEpoch Δbucket tL par t then
    f_forged t
  else if healEpoch tL < t && isActiveBucketEpoch Δbucket tL par (t - 1) then
    f_main (t - 1)
  else
    0

abbrev slotDispatch (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (f_forged f_main : ℕ → ℝ≥0∞) (t : ℕ) : ℝ≥0∞ :=
  slotDispatchGen (3 + Δcka) tL par f_forged f_main t

theorem partyPar_senderOf_succ (t0 : ℕ) :
    partyPar (Party.senderOf (t0 + 1)) = !partyPar (Party.senderOf t0) := by
  unfold Party.senderOf partyPar
  by_cases h0 : t0 % 2 = 1
  · simp [h0, show (t0 + 1) % 2 ≠ 1 by bound_solve]
  · simp [h0, show (t0 + 1) % 2 = 1 by bound_solve]

theorem isActiveBucketEpoch_succ_eq_false
    {Δbucket : ℕ} (hΔ : 4 ≤ Δbucket) {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hAct : isActiveBucketEpoch Δbucket tL par t0 = true) :
    isActiveBucketEpoch Δbucket tL par (t0 + 1) = false := by
  unfold isActiveBucketEpoch inStage2BucketGen at hAct ⊢
  cases tL with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_or,
      lastLeakGuessAdmissible, healedBy, Bool.true_and, beq_iff_eq] at hAct ⊢
    rw [partyPar_senderOf_succ, hAct]; cases par <;> simp
  | some l =>
    simp only [Option.isSome_some, Bool.true_and, healEpoch, lastLeakGuessAdmissible, healedBy,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAct
    rcases hAct with hEq | ⟨hle, hpar⟩
    · have hEq' : t0 = l + 2 := of_decide_eq_true hEq; subst hEq'
      simp [healEpoch, lastLeakGuessAdmissible, healedBy]; bound_solve
    · rw [partyPar_senderOf_succ, hpar]; cases par <;> simp [healEpoch] <;> bound_solve

theorem sum_ico_forged_add_main_eq_slotDispatchGen
    {Δbucket : ℕ} (hΔ : 4 ≤ Δbucket) (tL : Option ℕ) (par : Bool) (N : ℕ)
    (f_forged f_main : ℕ → ℝ≥0∞)
    (hf : ∀ t0 ∈ Finset.Ico (healEpoch tL) (N + 2),
      isActiveBucketEpoch Δbucket tL par t0 = false → f_forged t0 = 0)
    (hm : ∀ t0 ∈ Finset.Ico (healEpoch tL) (N + 1),
      isActiveBucketEpoch Δbucket tL par t0 = false → f_main t0 = 0) :
    (∑ t0 ∈ Finset.Ico (healEpoch tL) (N + 2), f_forged t0) +
      (∑ t0 ∈ Finset.Ico (healEpoch tL) (N + 1), f_main t0) =
      ∑ t ∈ Finset.Ico (healEpoch tL) (N + 2),
        slotDispatchGen Δbucket tL par f_forged f_main t := by
  let tH := healEpoch tL; let p := isActiveBucketEpoch Δbucket tL par
  have hSplit : ∀ t ∈ Finset.Ico tH (N + 2),
      slotDispatchGen Δbucket tL par f_forged f_main t =
        (if p t then f_forged t else 0) + (if tH < t && p (t - 1) then f_main (t - 1) else 0) := fun t _ => by
    unfold slotDispatchGen
    by_cases hpt : p t = true
    · have hnot : ¬ (tH < t && p (t - 1)) = true := fun h2 => by
        rw [Bool.and_eq_true, decide_eq_true_eq] at h2
        have hfalse := isActiveBucketEpoch_succ_eq_false hΔ h2.2
        rw [show t - 1 + 1 = t by bound_solve] at hfalse; change p t = false at hfalse
        rw [hpt] at hfalse; cases hfalse
      simp [p, tH, hpt, hnot]
    · simp [p, tH, Bool.eq_false_iff.mpr hpt]
  rw [Finset.sum_congr rfl hSplit, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun t0 ht0 => by
      cases hp0 : p t0 <;> [simp [hf t0 ht0 hp0]; simp]
  · by_cases hLe : tH ≤ N + 1
    · have hIco : Finset.Ico tH (N + 2) = insert tH (Finset.Ico (tH + 1) (N + 2)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; bound_solve
      rw [hIco, Finset.sum_insert (by simp), ite_eq_right_iff.mpr (by simp), zero_add]
      refine Finset.sum_bij (fun t0 _ => t0 + 1)
        (fun t0 ht0 => by simp only [Finset.mem_Ico] at ht0 ⊢; bound_solve) (fun _ _ _ _ h => by bound_solve)
        (fun t ht => by simp only [Finset.mem_Ico] at ht; exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by bound_solve, by bound_solve⟩, by bound_solve⟩)
        fun t0 ht0 => by
          have hlt : tH < t0 + 1 := by simp only [Finset.mem_Ico] at ht0; bound_solve
          simp only [Nat.add_sub_cancel, decide_eq_true hlt, Bool.true_and]
          cases hp0 : p t0 <;> [simp [hm t0 ht0 hp0]; simp]
    · rw [Finset.Ico_eq_empty (by dsimp [tH] at hLe; bound_solve), Finset.Ico_eq_empty (by bound_solve)]; simp

theorem sum_ico_forged_add_main_eq_bucketSlotPacked
    {Δbucket : ℕ} (hΔ : 4 ≤ Δbucket) (tL : Option ℕ) (par : Bool) (N : ℕ)
    (f_forged f_main : ℕ → ℝ≥0∞)
    (hf : ∀ t0 ∈ Finset.Ico (healEpoch tL) (N + 2),
      isActiveBucketEpoch Δbucket tL par t0 = false → f_forged t0 = 0)
    (hm : ∀ t0 ∈ Finset.Ico (healEpoch tL) (N + 1),
      isActiveBucketEpoch Δbucket tL par t0 = false → f_main t0 = 0) :
    (∑ t0 ∈ Finset.Ico (healEpoch tL) (N + 2), f_forged t0) +
      (∑ t0 ∈ Finset.Ico (healEpoch tL) (N + 1), f_main t0) =
      ∑ t ∈ Finset.Ico (healEpoch tL) (N + 2),
        if bucketSlotIsMain Δbucket tL par t then
          f_main (bucketSlotEpoch Δbucket tL par t)
        else
          f_forged (bucketSlotEpoch Δbucket tL par t) := by
  rw [sum_ico_forged_add_main_eq_slotDispatchGen hΔ tL par N f_forged f_main hf hm]
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold slotDispatchGen bucketSlotEpoch bucketSlotIsMain
  cases hAct : isActiveBucketEpoch Δbucket tL par t
  · cases hPrev : (decide (healEpoch tL < t) && isActiveBucketEpoch Δbucket tL par (t - 1)) <;>
      simp [hPrev, hf t ht hAct]
  · simp

end ParitySlotBijection

/-! ## 2. Shallow Split `Main` / `ForgedHdr` & Parity-Packed `(tL, par)` Bucket Theorems -/

section ShallowBucketPRNG

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

private abbrev BSt (Γ T Sig SS RS M E I K : Type) := EsP Γ T Sig SS RS M E I K × Option ℕ

open _root_.CryptoGames.SM.Construction.AuthL11
  (LeComp pImpl lImpl run_liftH eraseSt eraseSt_win eraseSt_epoch eraseSt_inTransit
   eraseSt_comp eraseSt_trivial eraseSt_corrAllowedPaper eraseSt_afterCorr eraseSt_authOK
   epMgmt_sync epoch_eq_other_of_sendsIn_succ comp_inv_afterCorr evalDist_bind_mono
   evalDist_bind_congr_true simulateQ_pImpl_run_lift_sampleT simulateQ_lImpl_run_lift_sampleT
   simulateQ_pImpl_corrQuery run_corrImpl)

local notation "EsP'" => EsP Γ T Sig SS RS M E I K
local notation "EsL'" => EsL Γ T Sig SS RS M E I K
local notation "BSt'" => BSt Γ T Sig SS RS M E I K
local notation "PBSt" => PRNGBucketState T Sig K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "VP'" => VP Γ T (Option Sig) SS RS
local notation "Ctx'" => Ctx Γ T (Option Sig) SS RS M E
local notation "SMSpDF" => AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E

/-! ### Shared `dfStOps` & Support Helpers for `rootPRNGBucketHybrid` / `startSend` -/

private def dfStOps : BucketStOps (PRNGBucketState T Sig K I) T Sig K I where
  Extra := Option ℕ
  cache := PRNGBucketState.cache; fTable := PRNGBucketState.fTable
  corrRoot := PRNGBucketState.corrRoot; extra := PRNGBucketState.lc
  updCache h e v := { h with cache := Function.update h.cache e v }
  updFTable h e v := { h with fTable := Function.update h.fTable e v }
  updCorrRoot h v := { h with corrRoot := v }
  cache_updCache _ _ _ := rfl; fTable_updCache _ _ _ := rfl; corrRoot_updCache _ _ _ := rfl
  extra_updCache _ _ _ := rfl; cache_updFTable _ _ _ := rfl; fTable_updFTable _ _ _ := rfl
  corrRoot_updFTable _ _ _ := rfl; extra_updFTable _ _ _ := rfl

local notation "opsDF" => dfStOps (T := T)

private theorem support_rootPRNGBucketHybrid_props [DecidableEq I] [SampleableType KR]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t t0 : ℕ) (pl : Bool) (ik0 : I) (σv0 : Option Sig) (h0 : PBSt) (sp0 : PRNGGs)
    {r : (Option (Option Sig × K) × PBSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng)
      ((rootPRNGBucketHybrid prng Δbucket tL par t t0 pl ik0 σv0).run h0)).run sp0)) :
    r.1.2.cache = h0.cache ∧ r.1.2.lc = h0.lc ∧
      (t = healEpoch tL → ∀ σ' kVal, r.1.1 = some (σ', kVal) → σ'.isSome = true) :=
  support_rootHybridGen_props (dfStOps (T := T)) (fun _ _ => rfl) (fun _ _ => rfl)
    (inStage2BucketGen Δbucket tL par) prng tL t t0 pl ik0 σv0 h0 sp0 hr

private def stepLcSend (tL : Option ℕ) (pl : Bool) (t0 : ℕ) (h0 : PBSt) : PBSt :=
  if pl && h0.lc.isNone && decide (healEpoch tL < t0) then { h0 with lc := some (t0 - 1) } else h0

private theorem stepLcSend_cache (tL : Option ℕ) (pl : Bool) (t0 : ℕ) (h0 : PBSt) :
    (stepLcSend tL pl t0 h0).cache = h0.cache := by unfold stepLcSend; split_ifs <;> rfl

private theorem stepLcSend_corrRoot (tL : Option ℕ) (pl : Bool) (t0 : ℕ) (h0 : PBSt) :
    (stepLcSend tL pl t0 h0).corrRoot = h0.corrRoot := by unfold stepLcSend; split_ifs <;> rfl

private theorem stepLcSend_lc_eq (tL : Option ℕ) (pl : Bool) (t0 : ℕ) {hL hR : PBSt}
    (hlc : hL.lc = hR.lc) : (stepLcSend tL pl t0 hL).lc = (stepLcSend tL pl t0 hR).lc := by
  unfold stepLcSend; have : hL.lc.isNone = hR.lc.isNone := by rw [hlc]
  rw [this]; split_ifs <;> first | rfl | exact hlc

private theorem support_startSend_hybrid_props [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (ctx : Ctx') (P : Party) (m : ℕ) (γ : Γ) (σv : Option Sig) (r0 : Option CCoins)
    (h0 : PBSt) (sp : PRNGGs) {out : (Option (Γ × T × Option Sig × SS) × PBSt) × PRNGGs}
    (hout : out ∈ support ((simulateQ (pImpl prng)
      (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t).startSend ctx P m γ σv r0).run h0)).run sp)) :
    out.1.2.lc = (stepLcSend tL (postLeak tL ctx) m h0).lc ∧
    (t = healEpoch tL → out.1.1 = none ∨ ∃ coins σ' kVal,
      out.1.1 = some ((cka.send γ coins).1, (cka.send γ coins).2.1, σ', fs.initSender kVal) ∧
      σ'.isSome = true ∧
      out.1.2.cache = Function.update h0.cache m (some ((cka.send γ coins).2.1, σ', kVal))) := by
  let h_lc := stepLcSend tL (postLeak tL ctx) m h0
  unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen at hout; dsimp only at hout
  have hlc_rw : ∀ (body : HM (PRFPRNG.spec Sig I K) PBSt (Option (Γ × T × Option Sig × SS))),
      ((do if postLeak tL ctx && (← (get : HM (PRFPRNG.spec Sig I K) PBSt PBSt)).lc.isNone && decide (healEpoch tL < m) then
             modify fun s : PBSt => { s with lc := some (m - 1) }
           body).run h0) = body.run h_lc := fun body => by
    dsimp only [h_lc, stepLcSend]
    by_cases hc : (postLeak tL ctx && h0.lc.isNone && decide (healEpoch tL < m)) = true <;> run_simp [hc]
  rw [hlc_rw] at hout
  obtain ⟨coins, hm⟩ : ∃ coins, out ∈ support ((simulateQ (pImpl prng) ((do
      let c := cka.send γ coins
      match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par t m (postLeak tL ctx) c.2.2 σv with
      | none => return none
      | some (σ', kVal) =>
        modify fun s : PBSt => { s with cache := Function.update s.cache m (some (c.2.1, σ', kVal)) }
        return some (c.1, c.2.1, σ', fs.initSender kVal)).run h_lc)).run sp) := by
    rcases r0 with _ | coins
    · rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_pImpl_run_lift_sampleT,
        bind_assoc, mem_support_bind_iff] at hout
      rcases hout with ⟨coins, _, hm⟩; exact ⟨coins, hm⟩
    · exact ⟨coins, hout⟩
  supp_simp at hm; rcases hm with ⟨⟨⟨rootAns, h1⟩, sp1⟩, hroot_mem, hm2⟩
  obtain ⟨hcache1, hlc1, hsome1⟩ := support_rootPRNGBucketHybrid_props prng (3 + Δcka) tL par t m
    (postLeak tL ctx) (cka.send γ coins).2.2 σv h_lc sp hroot_mem
  rcases rootAns with _ | ⟨σ', kVal⟩ <;> (supp_simp at hm2; subst hm2; dsimp only at hcache1 hlc1)
  · exact ⟨hlc1, fun _ => Or.inl rfl⟩
  · exact ⟨hlc1, fun ht => Or.inr ⟨coins, σ', kVal, rfl, hsome1 ht σ' kVal rfl, by rw [hcache1, stepLcSend_cache]⟩⟩

private theorem isHonestHdrPRNGBucket_eq_cache [DecidableEq T] (h : PBSt) (hdr : Header T) :
    isHonestHdrPRNGBucket h hdr = isHonestHdrCache PRNGBucketState.cache h hdr := by
  unfold isHonestHdrPRNGBucket isHonestHdrCache; cases h.cache hdr.1 <;> cases hdr.2 <;> rfl

private theorem leComp_implEDFPaperBucketMode_of_win
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {HSig HSt : Type}
    (hkL hkR : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ HSig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (isMain : Bool) (isHonest : HSt → Header T → Bool)
    (q : (SMSpDF).Domain)
    {esL esR : EState (VP Γ T HSig SS RS) M (Header T × E) HSt} {wL wR : Option ℕ} {spL spR : PRNGGs}
    {R : ((SMSpDF).Range q × (EState (VP Γ T HSig SS RS) M (Header T × E) HSt × Option ℕ)) × PRNGGs →
         ((SMSpDF).Range q × (EState (VP Γ T HSig SS RS) M (Header T × E) HSt × Option ℕ)) × PRNGGs → Prop}
    (hwinL : esL.g.win = true) (hwinR : esR.g.win = true)
    (hrefl : ∀ u, R ((u, (esL, wL)), spL) ((u, (esR, wR)), spR)) :
    LeComp R
      ((simulateQ (pImpl prng) ((implEDFPaperBucketMode hkL Δ qep maxSkip cfg isMain isHonest q).run (esL, wL))).run spL)
      ((simulateQ (pImpl prng) ((implEDFPaperBucketMode hkR Δ qep maxSkip cfg isMain isHonest q).run (esR, wR))).run spR) := by
  cases isMain <;>
  · run_simp [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, StateT.run_mk, hwinL, hwinR, Bool.not_true, Bool.false_and]
    rcases q with n | (((((⟨P, m, rc⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · simp [implEDFPaperBucketRaw, coinsE, pImpl, StateT.run_lift, simulateQ_bind,
        simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
      exact LeComp.sample_bind _ fun u _ => LeComp.pure (hrefl u)
    all_goals
      simp [implEDFPaperBucketRaw, transmitEBucket, challEBucket, deliverE, injectE,
        corrEPaperBucket, deliverForgeE, hwinL, hwinR]
      exact LeComp.pure (hrefl _)

private theorem transmitEBucket_eq_raw [Inhabited E]
    (hk : Hooks (PRFPRNG.spec Sig I K) PBSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (Δcka qep : ℕ) (arg : Party × M × Option CCoins) (es : EsP') :
    (transmitEBucket hk (2 + Δcka) qep arg).run es = (transmitRawGen Δcka qep hk arg).run es := by
  rcases arg with ⟨P, m0, rc⟩
  simp only [transmitEBucket, transmitRawGen, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h : (es.abort || es.g.win) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases es.g.epMgmt (2 + Δcka) qep P rc.isSome with
    | none => rfl
    | some _ => simp only [StateT.run_bind]; congr 1; funext ⟨res, _⟩; cases res <;> rfl

/-! ### 2a. Shallow Split `Main + ForgedHdr` at `t = healEpoch tL` -/

section Split2aDefs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
variable [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
variable (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)

private abbrev hkH2a := hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL)
private abbrev hkM2a := hooksPRNGBucketMain cka prng fs Δcka qep tL par (healEpoch tL)
private abbrev hkF2a := hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (healEpoch tL)
private abbrev implH2a := implEDFPaperBucketMode (hkH2a cka prng fs Δcka qep tL par)
  (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) true isHonestHdrPRNGBucket
private abbrev implM2a := implEDFPaperBucketMode (hkM2a cka prng fs Δcka qep tL par)
  (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) true isHonestHdrPRNGBucket
private abbrev implF2a := implEDFPaperBucketMode (hkF2a cka prng fs Δcka qep tL par)
  (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrPRNGBucket

private def postPBucketDF (useAt : Bool) (st : BSt') : Bool :=
  if useAt then authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) st
  else authOutBucketPaper (2 + Δcka) tL st

end Split2aDefs

section Split2a

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
variable [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
variable {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
variable {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {par : Bool}

local notation "DFHk" =>
  Hooks (PRFPRNG.spec Sig I K) (PBSt) Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS
local notation "DFSpec" => specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "hH2" => hkH2a cka prng fs Δcka qep tL par
local notation "hM2" => hkM2a cka prng fs Δcka qep tL par
local notation "hF2" => hkF2a cka prng fs Δcka qep tL par
local notation "iH2" => implH2a cka prng fs Δcka qep tL par
local notation "iM2" => implM2a cka prng fs Δcka qep tL par
local notation "iF2" => implF2a cka prng fs Δcka qep tL par
local notation "dfCfg" => bucketAuthCfg Δcka tL par
local notation "UInvD" => UnsplitInvGen PRNGBucketState.cache Δcka qep
local notation "S2aDisj" => Split2aStepDisj PRNGBucketState.cache prng Δcka qep tL iH2 iM2 iF2

local macro "df_mode_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [implH2a, implM2a, implF2a, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
    implEDFPaperBucketRaw, QueryImpl.add_apply, $xs,*])

private def frozenInrOutDF (q : (DFSpec).Domain) : (DFSpec).Range q :=
  match q with
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem dfSplit2aHooksSpec :
    Split2aHooksSpec (M := M) (E := E) PRNGBucketState.cache cka prng fs Δcka qep tL
      (inStage2Bucket Δcka tL par) hH2 hM2 where
  hkH_fsSend _ _ _ _ _ _ _ := rfl; hkH_fsRecv _ _ _ _ _ _ _ := rfl; hkM_fsRecv _ _ _ _ _ _ _ := rfl
  hkH_commit _ _ _ _ := rfl; hkM_commit _ _ _ _ := rfl
  startRecv_honest _ _ _ _ _ _ _ _ _ hc := by
    constructor <;> simp [hkH2a, hkM2a, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen,
      hooksPRNGBucketMain, hooksPRNGBucketMainGen, hc, resolveCorrRoot, StateT.run_bind, StateT.run_get, StateT.run_pure]
  startRecv_miss_out _ _ t0 _ _ Tn h0 hc hout := by
    have hout' : (lastLeakGuessAdmissible (3 + Δcka) tL t0 && (partyPar (Party.senderOf t0) == par)) = false := hout
    have houtG : inStage2BucketGen (3 + Δcka) tL par t0 = false := hout
    have houtP : ¬(t0 ≤ qep + 1 ∧ lastLeakGuessAdmissible (3 + Δcka) tL t0 = true ∧ partyPar (Party.senderOf t0) = par) := by
      intro ⟨_, h1, h2⟩; simp [h1, h2] at hout'
    rcases hcm : h0.cache t0 with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      (constructor <;> simp [hkH2a, hkM2a, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen,
        hooksPRNGBucketMain, hooksPRNGBucketMainGen, StateT.run_bind, StateT.run_get, StateT.run_pure, *])
  startRecv_miss_tH _ _ t0 _ _ Tn h0 hc hle hin htH := by
    have ⟨hadm, hpar⟩ : lastLeakGuessAdmissible (3 + Δcka) tL t0 = true ∧ partyPar (Party.senderOf t0) = par := by
      simpa [inStage2Bucket, inStage2BucketGen] using hin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htH; rcases htH with ⟨htL_some, rfl⟩
    rcases hcm : h0.cache (healEpoch tL) with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      simp [hkH2a, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, StateT.run_bind, StateT.run_get, StateT.run_pure, *]
  startRecv_miss_gt _ _ t0 _ _ Tn h0 hc h1 hle hin htH := by
    have ⟨hadm, hpar⟩ : lastLeakGuessAdmissible (3 + Δcka) tL t0 = true ∧ partyPar (Party.senderOf t0) = par := by
      simpa [inStage2Bucket, inStage2BucketGen] using hin
    have hlt := healEpoch_lt_of_admissible_ne (3 + Δcka) tL t0 (by bound_solve) h1 hadm htH
    have hne_tH : t0 ≠ healEpoch tL := by bound_solve
    rcases hcm : h0.cache t0 with _ | ⟨Tc, σc, kVal⟩ <;>
      (try have hne : Tc ≠ Tn := fun h => hc σc kVal (h ▸ hcm)) <;>
      exact ⟨by simp [hkH2a, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, resolveCorrRoot, StateT.run_bind, StateT.run_get, StateT.run_pure, *],
        by simp [hkM2a, hooksPRNGBucketMain, hooksPRNGBucketMainGen, StateT.run_bind, StateT.run_get, StateT.run_pure, *]⟩
  startSend_support ctx P m γ σv r0 h0 sp out hout :=
    (support_startSend_hybrid_props cka prng fs Δcka qep tL par (healEpoch tL) ctx P m γ σv r0 h0 sp hout).2 rfl

local notation "dfSpec2a" =>
  dfSplit2aHooksSpec (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL) (par := par)

private theorem df_split2a_frozen_inr (hk : DFHk) (gMain : Bool) (q : (DFSpec).Domain)
    (es : EsP') (winEp : Option ℕ) (hfr : es.abort = true ∨ es.g.win = true) :
    (implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip dfCfg gMain
      isHonestHdrPRNGBucket (.inr q)).run (es, winEp) = pure (frozenInrOutDF q, (es, winEp)) := by
  cases gMain <;> rcases q with ((((⟨P, m_msg, r0⟩ | x) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  all_goals first
    | (df_mode_simp [challEBucket, frozenInrOutDF]; done)
    | (rcases hfr with h | h <;>
        df_mode_simp [transmitEBucket, deliverE, injectE, corrEPaperBucket, deliverForgeE, frozenInrOutDF, h])

private theorem df_split2a_transmit_eq (P : Party) (m_msg : M) (r0 : Option CCoins)
    (es : EsP') (sp : PRNGGs) (hI : UInvD es) :
    Split2aStepSame PRNGBucketState.cache prng Δcka qep tL iH2 iM2 iF2
      (.inl (.inl (.inl (.inl (.inl (P, m_msg, r0)))))) es sp := by
  have hvM : vSend hM2 = vSend hH2 := rfl; have hvF : vSend hF2 = vSend hH2 := rfl
  refine ⟨by df_mode_simp [transmitEBucket, hvM],
    by df_mode_simp [dfQueryTargetEpoch, transmitEBucket, hvF], fun r hr => ?_⟩
  unfold implH2a implEDFPaperBucketMode withWinEpDFMode withWinEpDF implEDFPaperBucketRaw at hr
  supp_simp [StateT.run_mk, QueryImpl.add_apply, dfQueryTargetEpoch] at hr
  rcases hr with ⟨⟨⟨u, es'⟩, sp'⟩, hr0, rfl⟩
  have htr_eq : (transmitEBucket hH2 (2 + Δcka) qep (P, m_msg, r0)).run es =
      (transmitRawSplit hH2 (2 + Δcka) qep (P, m_msg, r0)).run es := by
    unfold transmitEBucket transmitRawSplit; run_simp; split_ifs
    · rfl
    · cases es.g.epMgmt (2 + Δcka) qep P r0.isSome
      · rfl
      · dsimp only; rw [StateT.run_bind, StateT.run_bind]; congr 1; funext x; cases x.1 <;> rfl
  rcases transmitRaw_support_unsplitInv_gen dfSpec2a P m_msg r0 hI (by rw [← htr_eq]; exact hr0) with hab | ⟨hI', hPL'⟩
  · exact Or.inl hab
  · exact Or.inr ⟨es', by simp, hI', hPL'⟩

private theorem df_split2a_of_raw_win {q : (DFSpec).Domain} {es es' : EsP'} {sp : PRNGGs}
    (out : (DFSpec).Range q) {ep : ℕ}
    (hH : (iH2 (.inr q)).run (es, none) = pure (out, (es', if es'.g.win then some ep else none)))
    (hM : (iM2 (.inr q)).run (es, none) = pure (out, (es', if es'.g.win then some ep else none)))
    (hF_nw : es'.g.win = false → (iF2 (.inr q)).run (es, none) = pure (out, (es', none)))
    (hpost : es'.g.win = false → UInvD es' ∧ es'.g.tL = es.g.tL ∧ es'.g.leaks = es.g.leaks) :
    S2aDisj q es sp := by
  by_cases hwin' : es'.g.win = true
  · exact Or.inr (Or.inl ⟨out, es', ep, hwin', by simpa [hwin'] using hH, by simpa [hwin'] using hM⟩)
  · have hwin'_f := Bool.eq_false_iff.mpr hwin'
    obtain ⟨hI', htL', hleaks'⟩ := hpost hwin'_f
    exact Or.inl (split2a_step_pure_same (out := out) (by simpa [hwin'_f] using hH)
      (by simpa [hwin'_f] using hM) (hF_nw hwin'_f) hI' fun hPL => hPL.of_eq htL' hleaks')

private theorem df_split2a_inject_step (P : Party) (c : Header T × E) (es : EsP') (sp : PRNGGs) (hI : UInvD es) :
    S2aDisj (.inl (.inl (.inr (P, c)))) es sp := by
  have hwin0 := hI.win_false; have htcurP := hI.tcur_eq P
  by_cases hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache PRNGBucketState.cache es.h c.1) = true
  · rcases injectE_isNewForged_true_gen dfSpec2a dfCfg (fun _ h => h) P c hI hnf with
        ⟨out, hiH, hiM⟩ | hiAbort | ⟨hsafe0, hnew_ep, hhon_f, hiH⟩
    · exact Or.inl (split2a_step_pure_same (out := out) (by df_mode_simp [hiH, hwin0])
        (by df_mode_simp [hiM, hwin0])
        (by df_mode_simp [(show ((injectE hF2 (2 + Δcka) qep dfCfg) (P, c)).run es = pure (out, es) from hiH), hwin0]) hI id)
    · exact Or.inr (Or.inr (Or.inl ⟨none, { es with abort := true }, rfl, by df_mode_simp [hiAbort, hwin0]⟩))
    · have hiF : ((injectE hF2 (2 + Δcka) qep dfCfg) (P, c)).run es = pure (some .rejected, { es with g := { es.g with win := true } }) := hiH
      have hhon_pb : isHonestHdrPRNGBucket es.h c.1 = false := (isHonestHdrPRNGBucket_eq_cache es.h c.1).trans hhon_f
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, some .rejected, hsafe0,
        by df_mode_simp [dfQueryTargetEpoch, hiH, hwin0, hnew_ep],
        by df_mode_simp [hiF, hwin0, hnew_ep, htcurP, hhon_pb]⟩)))
  · rcases injectE_eq_of_isNewForged_false_gen dfSpec2a dfCfg P c hI (Bool.eq_false_iff.mpr hnf) with
        ⟨out, es', hiH, hiM, hpost⟩
    have hiF : ((injectE hF2 (2 + Δcka) qep dfCfg) (P, c)).run es = pure (out, es') := hiH
    exact df_split2a_of_raw_win (ep := c.1.1) out (by df_mode_simp [dfQueryTargetEpoch, hiH, hwin0])
      (by df_mode_simp [dfQueryTargetEpoch, hiM, hwin0]) (fun hw => by df_mode_simp [hiF, hwin0, hw]) hpost

private theorem df_split2a_deliverForge_step (P : Party) (c c' : Header T × E)
    (es : EsP') (sp : PRNGGs) (hI : UInvD es) : S2aDisj (.inr (P, c, c')) es sp := by
  have hab0 := hI.abort_false; have hwin0 := hI.win_false
  have hraw : ∃ out es',
      ((deliverForgeE hH2 (2 + Δcka) qep dfCfg) (P, c, c')).run es = pure (out, es') ∧
      ((deliverForgeE hM2 (2 + Δcka) qep dfCfg) (P, c, c')).run es = pure (out, es') ∧
      (es'.g.win = false → UInvD es' ∧ es'.g.tL = es.g.tL ∧ es'.g.leaks = es.g.leaks) := by
    cases hr : es.g.inTransit P.other c with
    | none => refine ⟨none, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;> run_simp [deliverForgeE, hab0, hwin0, Bool.or_self, hr]
    | some r =>
      by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || (c.1 != c'.1)) = true
      · refine ⟨none, es, ?_, ?_, fun _ => ⟨hI, rfl, rfl⟩⟩ <;> run_simp [deliverForgeE, hab0, hwin0, Bool.or_self, hr, hguard]
      · simp only [Bool.not_eq_true] at hguard
        have hc_hdr : c.1 = c'.1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard; exact hguard.2
        obtain ⟨hmem, hsender, hct⟩ := AuthL10.inTransit_some_props hr
        obtain ⟨ht1, hle_other, hhon_r⟩ := hI.trans_inv r hmem
        rw [hct, hc_hdr] at ht1 hhon_r; rw [hsender] at hle_other
        have hnf : (decide (c'.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrCache PRNGBucketState.cache es.h c'.1) = false := by
          by_cases h1 : c'.1.1 = (es.g.st P).tcur + 1 <;> [simp [h1, hhon_r (by bound_solve)]; simp [h1]]
        have hrun (hk : DFHk) : ((deliverForgeE hk (2 + Δcka) qep dfCfg) (P, c, c')).run es =
            (liftH (vRecv hk es.g P (es.g.st P) c' none) >>= fun
              | none => do abortE; pure none
              | some none => pure (some .rejected)
              | some (some (vp', t', i', m')) =>
                postVRecvCont hk Δcka dfCfg P (fun t' => (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true) es vp' t' i' m').run es := by
          unfold deliverForgeE; rw [StateT.run_bind, StateT.run_get, pure_bind]
          simp only [hab0, hwin0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hr, hguard, StateT.run_bind]
          congr 1; funext ⟨o, es1⟩; rcases o with _ | (_ | ⟨vp', t', i', m'⟩)
          · rfl
          · rfl
          · dsimp [postVRecvCont]; split_ifs <;>
              first | rfl | (rw [StateT.run_bind, StateT.run_bind]; congr 1; funext ⟨x, _⟩; cases x <;> rfl)
        exact vRecv_post_not_newForged_gen dfSpec2a dfCfg P c'
          (fun t' => (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true)
          hI hnf (hrun hH2) (hrun hM2) rfl rfl (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ => by bound_solve
  rcases hraw with ⟨out, es', hdH, hdM, hpost⟩
  have hdF : ((deliverForgeE hF2 (2 + Δcka) qep dfCfg) (P, c, c')).run es = pure (out, es') := hdH
  exact df_split2a_of_raw_win (ep := c'.1.1) out (by df_mode_simp [dfQueryTargetEpoch, hdH, hwin0])
    (by df_mode_simp [dfQueryTargetEpoch, hdM, hwin0]) (fun _ => by df_mode_simp [hdF]) hpost

private theorem df_split2a_corr_step (P : Party) (es : EsP') (sp : PRNGGs) (hI : UInvD es) :
    S2aDisj (.inl (.inr P)) es sp := by
  have hab0 := hI.abort_false; have hwin0 := hI.win_false; have htcurP := hI.tcur_eq P
  cases hcorr : es.g.corrAllowedPaper P
  · exact Or.inl (split2a_step_pure_same (out := none)
      (by df_mode_simp [corrEPaperBucket, hab0, hwin0, hcorr])
      (by df_mode_simp [corrEPaperBucket, hab0, hwin0, hcorr])
      (by df_mode_simp [corrEPaperBucket, hab0, hwin0, hcorr]) hI id)
  · rcases hroot_eq : (es.g.st P).root with _ | σ
    · have := hI.root_some P; simp [hroot_eq] at this
    · let stOut := realParty (es.g.st P) (es.g.st P).γ σ (es.g.st P).vS (es.g.st P).vR
      let cond1 := !decide ((es.g.st P).tcur < healEpoch tL) && es.h.corrRoot.isNone
      let h1 : PBSt := if cond1 then { es.h with corrRoot := some ((es.g.st P).tcur, σ) } else es.h
      let cond2 := !postLeak tL es.g && es.h.lc.isNone && !decide ((es.g.st P).tcur < healEpoch tL)
      let h' : PBSt := if cond2 then { h1 with lc := some (es.g.st P).tcur } else h1
      have hcache' : h'.cache = es.h.cache := by dsimp only [h', h1]; split <;> split <;> rfl
      have hrevH : ((hH2).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, h') := by
        dsimp only [hkH2a, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, h', h1, cond1, cond2, stOut]
        run_simp [hroot_eq, resolveCorrRoot]; split <;> split <;> simp [StateT.run_bind, StateT.run_modify, StateT.run_pure]
      have hrevM : ((hM2).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, h') := hrevH
      have hwin_after : (es.g.afterCorr P).win = false := hwin0
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨P, some stOut, h', hI.afterCorr P h' hcache',
        by df_mode_simp [corrEPaperBucket, hab0, hwin0, hwin_after, hcorr, hrevH],
        by df_mode_simp [corrEPaperBucket, hab0, hwin0, hwin_after, hcorr, hrevM], fun hlt_max => ?_⟩)))
      have hep_le : es.g.epoch P ≤ max (es.g.epoch .A) (es.g.epoch .B) := by cases P <;> simp
      have htcur_lt : (es.g.st P).tcur < healEpoch tL := by bound_solve
      have hrevF : ((hF2).reveal es.g P (es.g.st P)).run es.h = pure (some stOut, es.h) := by
        simp [hkF2a, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, not_le_of_gt htcur_lt,
          not_le_of_gt ((Nat.le_max_left _ _).trans_lt hlt_max), not_le_of_gt ((Nat.le_max_right _ _).trans_lt hlt_max), hroot_eq, stOut]
      exact ⟨by dsimp only [h', h1, cond1, cond2]; simp [htcur_lt],
        by df_mode_simp [corrEPaperBucket, hab0, hwin0, hcorr, hrevF]⟩

private def df_split2a_engine :
    Split2aEngineSpec PRNGBucketState.cache prng Δcka qep tL iH2 iM2 iF2
      (postPBucketDF Δcka tL true) (postPBucketDF Δcka tL false) where
  frozenOut := frozenInrOutDF
  frozen_inl impl h n st sp := by
    have hf (hk : DFHk) (gM : Bool) :
        (simulateQ (pImpl prng) ((implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip dfCfg gM
          isHonestHdrPRNGBucket (.inl n)).run st)).run sp = (query (spec := unifSpec) n >>= fun u => pure ((u, st), sp)) := by
      rcases st with ⟨es, w⟩; cases gM <;>
        df_mode_simp [coinsE, pImpl, StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    rcases h with rfl | rfl | rfl <;> exact hf _ _
  frozen_inr impl h q es winEp hfr := by
    rcases h with rfl | rfl | rfl <;> exact df_split2a_frozen_inr _ _ q es winEp hfr
  postH_le_postF st h := by
    unfold postPBucketDF authOutBucketPaperAt at h ⊢; simp only [↓reduceIte, Bool.and_eq_true] at h ⊢; exact h.1
  postH_none es := by simp [postPBucketDF, authOutBucketPaperAt, authOutBucketPaper, authOutBucket]
  postH_abort st hab := by
    rcases st with ⟨es, w⟩; dsimp only at hab
    cases w <;> simp [postPBucketDF, authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, hab]
  postH_false_of_authOK_false es tWin h := by
    simp [postPBucketDF, authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, h]
  step_inr q es sp hI := by
    rcases q with ((((⟨P, m_msg, r0⟩ | x) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    · exact Or.inl (df_split2a_transmit_eq P m_msg r0 es sp hI)
    · exact Or.inl (split2a_step_pure_same (out := none) (by df_mode_simp [challEBucket])
        (by df_mode_simp [challEBucket]) (by df_mode_simp [challEBucket]) hI id)
    · obtain ⟨out, es', hdH, hdM, hI', htL', hleaks'⟩ :=
        deliverE_eq_and_unsplitInv_gen dfSpec2a dfCfg rfl P c hI
      exact Or.inl (split2a_step_pure_same (out := out) (by df_mode_simp [hdH, hI.win_false, hI'.win_false])
        (by df_mode_simp [hdM, hI.win_false, hI'.win_false])
        (by df_mode_simp [(show ((deliverE hF2 fs.maxSkip dfCfg) (P, c)).run es = pure (out, es') from hdH)])
        hI' fun hPL => hPL.of_eq htL' hleaks')
    · exact df_split2a_inject_step P c es sp hI
    · exact df_split2a_corr_step P es sp hI
    · exact df_split2a_deliverForge_step P c c' es sp hI

private theorem unsplit_prng_false_le_main_add_forgedHdr_df [SampleableType KC] (lam : I)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} +
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PRNGGs) ProbComp) +
      PRFPRNG.oracleImpl prng = pImpl prng := rfl
  unfold PRFPRNG.branch redPRNGAuthDFPaperBucketHybrid redPRNGAuthDFPaperBucketHybridAt
    redPRNGAuthDFPaperBucketMain redPRNGAuthDFPaperBucketForgedHdr engRunDFPaperBucket engRunDFPaperBucketMode
  run_simp [StateT.run'_eq, hpImpl, map_eq_bind_pure_comp, Function.comp_apply]
  refine evalDist_bind_le_add_of_support _ _ _ _ fun kr _ => evalDist_bind_le_add_of_support _ _ _ _ fun out hout => ?_
  rcases out with ⟨⟨vs, h⟩, sp1⟩
  cases vs with
  | none => simp [StateT.run_pure, simulateQ_pure]
  | some vp =>
    rcases vp with ⟨vA, vB⟩
    unfold initPRNGBucketHybrid at hout; supp_simp [StateT.run_lift] at hout
    rcases hout with ⟨kc, _, ⟨⟨rootAns, h₁⟩, sp₁⟩, hroot_mem, hout2⟩
    obtain ⟨hcache1, _, hsome1⟩ := support_rootPRNGBucketHybrid_props prng (3 + Δcka) tL par (healEpoch tL) 0
      false lam none {} kc.2 hroot_mem
    cases rootAns with
    | none => supp_simp at hout2; cases hout2
    | some pOut =>
      rcases pOut with ⟨σ0, k0⟩; supp_simp [Prod.mk.injEq, Option.some.injEq] at hout2
      rcases hout2 with ⟨⟨hv, rfl⟩, rfl⟩
      have hvA : vA = (mkParties (cka.initA kc.1) (cka.initB kc.1) σ0 (fs.initSender k0) (fs.initReceiver k0)).1 := congrArg Prod.fst hv
      have hvB : vB = (mkParties (cka.initA kc.1) (cka.initB kc.1) σ0 (fs.initSender k0) (fs.initReceiver k0)).2 := congrArg Prod.snd hv
      subst hvA hvB; run_simp
      exact split2a_le_main_add_forged df_split2a_engine A
        { g := { st := fun P => match P with | .A => _ | .B => _, b := false }, h := h } sp1
        (UnsplitInvGen.of_init (fun P => by cases P <;> rfl) (fun P => by cases P <;> rfl)
          (fun P => by cases P <;> exact hsome1 rfl σ0 k0 rfl) (fun _ => by rw [hcache1]))

end Split2a

/-- Hop-2a split (`t = healEpoch tL`, paper engine): ideal CKA (`b = true`) on
`redCKAAuthDFPaperBucket` splits into real PRF-PRNG (`b = false`) on `Main` (`gMain = true`) plus
`ForgedHdr` (`gMain = false`) at `t = healEpoch tL`. -/
theorem cka_branch_true_redCKAAuthDFPaperBucket_le_main_add_forgedHdr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
          (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} +
      𝒟[PRFPRNG.branch prng false
          (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} :=
  let _ := hc
  (cka_branch_true_redCKAAuthDFPaperBucket_le_prng_false_impl cka prng fs lam Δcka qep tL par A).trans
    (unsplit_prng_false_le_main_add_forgedHdr_df lam A)

/-! ### 2b. `Main` Top / `lc`-Slice & Step Helpers (`section T1Main`) -/

section T1MainDefs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)

private abbrev hkMain (t : ℕ) := hooksPRNGBucketMain cka prng fs Δcka qep tL par t
private abbrev hkLMain := hooksLocalBucketMain cka prng fs Δcka qep tL par
private abbrev rawPMain (t : ℕ) :=
  implEDFPaperBucketRaw (hkMain cka prng fs Δcka qep tL par t) (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
private abbrev rawLMain :=
  implEDFPaperBucketRaw (hkLMain cka prng fs Δcka qep tL par) (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
private abbrev implPMain (t : ℕ) :=
  implEDFPaperBucket (hkMain cka prng fs Δcka qep tL par t) (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
private abbrev implLMain :=
  withWinEpDF (fun c : Header T × E => c.1.1) (fun es => es.g.win) (rawLMain cka prng fs Δcka qep tL par)

private def redMainOut (lam : I) (t0 : ℕ) (out : BSt' → Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from do
    let r ← engRunDFPaperBucket (hkMain cka prng fs Δcka qep tL par t0) (2 + Δcka) qep fs.maxSkip
      (bucketAuthCfg Δcka tL par) (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t0) {} false A
    return match r with | none => false | some (_, st) => out st

private def RawMainStep (q : (SMSpDF).Domain) (es es' : EsP') : Prop :=
  es' = es ∨ es'.abort = true ∨
  (∃ P m, ∃ r0_c : Option CCoins, ∃ s₁ vp' ct h1,
    es.g.epMgmt (2 + Δcka) qep P r0_c.isSome = some s₁ ∧
    es' = { es with g := s₁.record (2 + Δcka) P vp' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false, h := h1 } ∧
    h1.lc = (if (es.g.st P).id.sendsIn ((es.g.st P).tcur + 1) = true then
      (if (postLeak tL s₁ && es.h.lc.isNone && decide (healEpoch tL < (es.g.st P).tcur + 1)) = true
        then some (es.g.st P).tcur else es.h.lc) else es.h.lc) ∧
    vp'.id = (es.g.st P).id ∧
    vp'.tcur = (if (es.g.st P).id.sendsIn ((es.g.st P).tcur + 1) = true then (es.g.st P).tcur + 1 else (es.g.st P).tcur) ∧
    ct.1.1 = vp'.tcur) ∨
  (∃ P vp' pos ep_c,
    es' = { es with g := es.g.accept P vp' pos } ∧
    vp'.id = (es.g.st P).id ∧ vp'.tcur = max (es.g.st P).tcur ep_c ∧
    (pos.epoch = ep_c ∨ ∃ rec c, es.g.inTransit P.other c = some rec ∧ pos = rec.pos ∧ ep_c = c.1.1)) ∨
  (∃ tWin, es' = { es with g := { es.g with win := true } } ∧
    dfQueryTargetEpoch (fun c : Header T × E => c.1.1) q = some tWin ∧
    (bucketAuthCfg Δcka tL par : Config M).injectFull tWin = true) ∨
  (∃ P h1, es' = { es with g := es.g.afterCorr P, h := h1 } ∧
    h1.lc = (if ((!postLeak tL es.g && es.h.lc.isNone) && !(decide ((es.g.st P).tcur < healEpoch tL))) = true
      then some (es.g.st P).tcur else es.h.lc))

private def DoomedLcEqMain (t : ℕ) (st : BSt') : Prop :=
  let es := st.1
  es.abort = true ∨
  (es.g.win = true ∧ (es.h.lc ≠ some t ∨ authOutBucketPaper (2 + Δcka) tL st = false)) ∨
  (es.g.win = false ∧ es.h.lc.isSome = true ∧ es.h.lc ≠ some t) ∨
  (es.g.win = false ∧ (Party.receiverOf (t + 1), t) ∈ es.g.corrs ∧ partyPar (Party.senderOf (t + 1)) = par) ∨
  (es.g.win = false ∧ es.h.lc = none ∧
    (∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q) ∧
    (∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch) ∧
    ((∀ Q, t + 1 ≤ es.g.epoch Q) ∨
      (partyPar (Party.senderOf (t + 1)) = par ∧
        t + 1 ≤ es.g.epoch (Party.senderOf (t + 1)) ∧ t ≤ es.g.epoch (Party.receiverOf (t + 1)))))

private def WinEpInv (st : BSt') : Prop :=
  (st.1.g.win = false ∧ st.2 = none) ∨
  (st.1.g.win = true ∧ ∃ tWin, st.2 = some tWin ∧ lastLeakGuessAdmissible (3 + Δcka) tL tWin = true)

private def DoomedMainDF (t : ℕ) (st : BSt') : Prop :=
  st.1.abort = true ∨ (∃ e0, st.1.h.lc = some e0 ∧ e0 < t + 1) ∨
  (∀ P : Party, ∃ e, (P, e) ∈ st.1.g.corrs ∧ ltOpt tL e = true) ∨
  (WinEpInv Δcka tL st ∧ ∃ l ∈ st.1.g.leaks, ltOpt tL l = true ∧
    ∀ tWin, lastLeakGuessAdmissible (3 + Δcka) tL tWin = true → l < tWin)

private abbrev SSDF (t : ℕ) (esL : EsP') (spL : PRNGGs) (esR : EsP') (spR : PRNGGs) :=
  SyncStepMainGen opsDF (inStage2BucketGen (3 + Δcka) tL par) (fun h => h.lc = none) false Δcka tL t esL spL esR spR

private structure SyncMainDF (t : ℕ) (stL : BSt') (spL : PRNGGs) (stR : BSt') (spR : PRNGGs) : Prop where
  winEp_eq : stL.2 = stR.2
  winEp_inv : WinEpInv Δcka tL stL
  raw : SSDF Δcka tL par t stL.1 spL stR.1 spR

private def StepRelMainDF (t : ℕ) {α : Type} (rL rR : (α × BSt') × PRNGGs) : Prop :=
  DoomedMainDF Δcka tL t rL.1.2 ∨ (rL.1.1 = rR.1.1 ∧ SyncMainDF Δcka tL par t rL.1.2 rL.2 rR.1.2 rR.2)

end T1MainDefs

section T1MainProofs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {par : Bool}

local notation "hkM" => hkMain cka prng fs Δcka qep tL par
local notation "hkLM" => hkLMain cka prng fs Δcka qep tL par
local notation "iPM" => implPMain cka prng fs Δcka qep tL par
local notation "iLM" => implLMain cka prng fs Δcka qep tL par
local notation "rPM" => rawPMain cka prng fs Δcka qep tL par
local notation "rLM" => rawLMain cka prng fs Δcka qep tL par
local notation "pIm" => pImpl prng
local notation "dfCfg" => bucketAuthCfg Δcka tL par
local notation "inBD" => inStage2BucketGen (3 + Δcka) tL par
local notation "aOut" => authOutBucketPaper (2 + Δcka) tL
local notation "aOutAt" => authOutBucketPaperAt (2 + Δcka) tL
local notation "DLM" => DoomedLcEqMain Δcka tL par
local notation "DMDF" => DoomedMainDF Δcka tL
local notation "SMDF" => SyncMainDF Δcka tL par
local notation "STop" => SyncTopRaw prng Δcka qep tL

private theorem T1_branch_out_le_add [SampleableType KC] (lam : I) (t0 : ℕ) (b : Bool)
    (f g₁ g₂ : BSt' → Bool) (hfg : ∀ st, f st = true → g₁ st = true ∨ g₂ st = true)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng b (redMainOut cka prng fs Δcka qep tL par lam t0 f A)] {true} ≤
      𝒟[PRFPRNG.branch prng b (redMainOut cka prng fs Δcka qep tL par lam t0 g₁ A)] {true} +
      𝒟[PRFPRNG.branch prng b (redMainOut cka prng fs Δcka qep tL par lam t0 g₂ A)] {true} := by
  unfold PRFPRNG.branch redMainOut
  run_simp [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply]
  refine evalDist_bind_le_add_of_support _ _ _ _ fun kr _ =>
    evalDist_bind_le_add_of_support _ _ _ _ fun out _ => ?_
  cases hout : out.1 with
  | none => simp
  | some p =>
    rcases p with ⟨_, st⟩; have hfg_st := hfg st
    cases hf : f st <;> cases hg1 : g₁ st <;> cases hg2 : g₂ st <;> simp_all

private theorem T1_gate_split (Δ : ℕ) (t : ℕ) (st : BSt') :
    authOutBucketPaperAt Δ tL t st =
      ((authOutBucketPaper Δ tL st && decide (st.1.h.lc = some t)) || authOutBucketPaperAt Δ tL (t + 1) st) := by
  simp only [authOutBucketPaperAt]
  cases authOutBucketPaper Δ tL st with
  | false => simp
  | true =>
    cases st.1.h.lc with
    | none => simp
    | some e =>
      simp only [Bool.true_and]
      by_cases he : e = t
      · subst he; simp
      · have hne : decide (some e = some t) = false := decide_eq_false (by simp [he])
        rw [hne, Bool.false_or]
        by_cases hle : t ≤ e <;> simp [hle, show (t + 1 ≤ e) ↔ t ≤ e by bound_solve]

private theorem receiverOf_eq_of_partyPar_senderOf_eq {e1 e2 : ℕ}
    (h : partyPar (Party.senderOf e1) = partyPar (Party.senderOf e2)) :
    Party.receiverOf e1 = Party.receiverOf e2 := by
  unfold Party.senderOf at h; unfold Party.receiverOf Party.senderOf Party.other
  split_ifs at h ⊢ <;> simp_all [partyPar]

private theorem receiverOf_sendsIn_false (n : ℕ) : (Party.receiverOf n).sendsIn n = false := by
  dsimp only [Party.receiverOf, Party.senderOf, Party.other, Party.sendsIn]
  by_cases h : n % 2 = 1 <;> [simp [h]; simp [show n % 2 = 0 by bound_solve]]

private theorem senderOf_of_sendsIn_true_n2 {P : Party} {n : ℕ} (h : P.sendsIn n = true) : P = Party.senderOf n := by
  unfold Party.sendsIn at h; unfold Party.senderOf
  cases P <;> by_cases hodd : (n % 2 == 1) = true <;> simp_all [beq_iff_eq]

private theorem other_senderOf_eq_receiverOf_n2 (n : ℕ) : (Party.senderOf n).other = Party.receiverOf n := by
  simp [Party.senderOf, Party.receiverOf, Party.other]

/-! #### Pure `vRecv` and Support Helpers for `hooksPRNGBucketMain` -/

private theorem stepMain_state_eq_of_abort_or_win (t : ℕ) (q : (SMSpDF).Domain)
    (stP : BSt') (sp : PRNGGs) (habw : stP.1.abort = true ∨ stP.1.g.win = true) :
    ∀ r ∈ support ((simulateQ pIm ((iPM t q).run stP)).run sp), r.1.2 = stP :=
  implEDFPaperBucketMode_state_eq_of_abort_or_win prng _ _ _ _ _ true (fun _ _ => false) q stP sp habw

private theorem vRecv_main_run (t : ℕ) (ctx : Ctx') (P : Party)
    (vp : VP') (c : Header T × E) (rec : Option (Record M (Header T × E))) (h0 : PBSt) :
    ∃ ans : Option (Option (VP' × ℕ × ℕ × M)),
      (vRecv (hkM t) ctx P vp c rec).run h0 = pure (ans, h0) ∧
      (∀ vp' t' i' m', ans = some (some (vp', t', i', m')) →
        t' = c.1.1 ∧ vp.id.sendsIn c.1.1 = false ∧ c.1.1 ≤ vp.tcur + 1 ∧
        vp'.id = vp.id ∧ vp'.tcur = max vp.tcur c.1.1) := by
  unfold vRecv; dsimp only
  have h_fs : ∀ ctx' P' t' rs hdr e ic, (hkM t).fsRecv ctx' P' t' rs hdr e ic = pure (some (fs.receive rs hdr e)) :=
    fun _ _ _ _ _ _ _ => rfl
  by_cases hg : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · exact ⟨some none, by run_simp [hg], fun _ _ _ _ h => nomatch h⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hg
    have hsends_f := Bool.eq_false_iff.mpr hg.1; have hle1 := Nat.le_of_not_lt hg.2
    have hgf : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = false := by simp [hsends_f, hg.2]
    by_cases hn : c.1.1 = vp.tcur + 1
    · rcases htn : c.1.2 with _ | tn0
      · exact ⟨some none, by rw [hgf]; run_simp [hn], fun _ _ _ _ h => nomatch h⟩
      · have hsr : ∃ sr, ((hkM t).startRecv ctx P c.1.1 vp.γ vp.root tn0).run h0 = pure (sr, h0) := by
          unfold hkMain hooksPRNGBucketMain hooksPRNGBucketMainGen; run_simp
          rcases h0.cache c.1.1 with _ | ⟨_, _, _⟩ <;> (dsimp only; split_ifs <;> exact ⟨_, rfl⟩)
        rcases hsr with ⟨sr, hsr_eq⟩; rw [hn] at hsr_eq
        rcases sr with _ | (_ | ⟨γ', σ', rs⟩)
        · exact ⟨none, by rw [hgf]; run_simp [hn, hsr_eq], fun _ _ _ _ h => nomatch h⟩
        · exact ⟨some none, by rw [hgf]; run_simp [hn, hsr_eq], fun _ _ _ _ h => nomatch h⟩
        · rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨rs', i', m'⟩
          · exact ⟨some none, by rw [hgf]; run_simp [hn, hsr_eq, Function.update_self, h_fs, hfs], fun _ _ _ _ h => nomatch h⟩
          · let vp' : VP' :=
              { vp with
                γ := γ', root := σ', tcur := c.1.1,
                vR := Function.update (Function.update vp.vR c.1.1 (some rs)) c.1.1 (some rs') }
            refine ⟨some (some (vp', c.1.1, i', m')), by rw [hgf]; run_simp [hn, hsr_eq, Function.update_self, h_fs, hfs, vp'], ?_⟩
            rintro _ _ _ _ heq; rcases Option.some.inj (Option.some.inj heq) with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨rfl, hsends_f, hle1, rfl, by dsimp [vp']; bound_solve⟩
    · rcases hvr : vp.vR c.1.1 with _ | rs
      · exact ⟨some none, by run_simp [hgf, hn, hvr], fun _ _ _ _ h => nomatch h⟩
      · rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨rs', i', m'⟩
        · exact ⟨some none, by run_simp [hgf, hn, hvr, h_fs, hfs], fun _ _ _ _ h => nomatch h⟩
        · refine ⟨some (some ({ vp with vR := Function.update vp.vR c.1.1 (some rs') }, c.1.1, i', m')),
            by run_simp [hgf, hn, hvr, h_fs, hfs], ?_⟩
          rintro _ _ _ _ heq; rcases Option.some.inj (Option.some.inj heq) with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨rfl, hsends_f, hle1, rfl, by dsimp; bound_solve⟩

private theorem support_vSend_main_props (t : ℕ) (ctx : Ctx')
    (P : Party) (vp : VP') (m : M) (r0 : Option CCoins) (h0 : PBSt) (sp : PRNGGs)
    {r : (Option (VP' × (Header T × E)) × PBSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ pIm ((vSend (hkM t) ctx P vp m none r0).run h0)).run sp)) :
    (r.1.2.lc = if vp.id.sendsIn (vp.tcur + 1) = true then
        (if (postLeak tL ctx && h0.lc.isNone && decide (healEpoch tL < vp.tcur + 1)) = true then some vp.tcur else h0.lc)
      else h0.lc) ∧
    (∀ vp' ct, r.1.1 = some (vp', ct) →
      vp'.id = vp.id ∧
      vp'.tcur = (if vp.id.sendsIn (vp.tcur + 1) = true then vp.tcur + 1 else vp.tcur) ∧
      ct.1.1 = (if vp.id.sendsIn (vp.tcur + 1) = true then vp.tcur + 1 else vp.tcur)) := by
  have h_fs : ∀ ctx' P' t' ss hdr msg ic, (hkM t).fsSend ctx' P' t' ss hdr msg ic = pure (some (fs.send ss hdr msg)) :=
    fun _ _ _ _ _ _ _ => rfl
  unfold vSend at hr
  by_cases hs : vp.id.sendsIn (vp.tcur + 1) = true
  · run_simp [hs] at hr ⊢; rw [mem_support_bind_iff] at hr
    rcases hr with ⟨⟨⟨ans1, h1⟩, sp1⟩, hrs1, hrs2⟩
    have hss_lc := (support_startSend_hybrid_props cka prng fs Δcka qep tL par t ctx P (vp.tcur + 1) vp.γ vp.root r0 h0 sp hrs1).1
    dsimp only [stepLcSend] at hss_lc; rw [show vp.tcur + 1 - 1 = vp.tcur by bound_solve] at hss_lc
    have hss_lc' : h1.lc = if (postLeak tL ctx && h0.lc.isNone && decide (healEpoch tL < vp.tcur + 1)) = true then some vp.tcur else h0.lc := by
      rw [hss_lc]; split_ifs <;> rfl
    rcases ans1 with _ | ⟨γ', T', σ', ss'⟩
    · subst hrs2; exact ⟨hss_lc', fun _ _ h => nomatch h⟩
    · supp_simp [h_fs] at hrs2; subst hrs2
      exact ⟨hss_lc', fun _ _ heq => by rcases Option.some.inj heq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩
  · have hs_f := Bool.eq_false_iff.mpr hs; run_simp [hs_f] at hr ⊢
    rcases hvS : vp.vS with _ | ss <;> (rw [hvS] at hr; supp_simp [h_fs] at hr; subst hr) <;>
      exact ⟨rfl, fun _ _ heq => by rcases Option.some.inj heq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩

private theorem support_reveal_main_lc (t : ℕ) (ctx : Ctx')
    (P : Party) (vp : VP') (h0 : PBSt) (sp : PRNGGs)
    {r : (Option (PartyState Γ T Sig SS RS) × PBSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ pIm (((hkM t).reveal ctx P vp).run h0)).run sp)) :
    r.1.1 = none ∨
    r.1.2.lc = (if ((!postLeak tL ctx && h0.lc.isNone) && !(decide (vp.tcur < healEpoch tL))) = true
      then some vp.tcur else h0.lc) := by
  unfold hkMain hooksPRNGBucketMain hooksPRNGBucketMainGen hooksPRNGBucketHybridGen at hr; run_simp at hr
  cases hres : resolveCorrRoot h0 vp.tcur vp.root with
  | some σ =>
    simp only [hres] at hr
    by_cases hc1 : (!(decide (vp.tcur < healEpoch tL)) && h0.corrRoot.isNone) = true <;>
      by_cases hc2 : ((!postLeak tL ctx && h0.lc.isNone) && !(decide (vp.tcur < healEpoch tL))) = true <;>
      (supp_simp [hc1, hc2] at hr ⊢; subst hr; exact Or.inr rfl)
  | none =>
    simp only [hres] at hr
    by_cases hcond : (((!postLeak tL ctx && h0.corrRoot.isNone) && !(decide (vp.tcur < healEpoch tL))) &&
        (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) = true
    · supp_simp [hcond, simulateQ_pImpl_liftPBucket] at hr; rcases hr with ⟨⟨o, sp1⟩, _, hm2⟩
      cases o with
      | none => supp_simp at hm2; subst hm2; exact Or.inl rfl
      | some σOut =>
        simp only [Bool.and_eq_true] at hcond
        simp only [hcond.1.1.1, hcond.1.2, Bool.true_and, Bool.and_true]; run_simp at hm2
        by_cases hlc0 : h0.lc.isNone = true <;> (supp_simp [hlc0] at hm2 ⊢; subst hm2; exact Or.inr rfl)
    · supp_simp [hcond] at hr; subst hr; exact Or.inl rfl

private theorem stepMain_raw_cases (t : ℕ) (q : (SMSpDF).Domain) (es : EsP') (sp : PRNGGs)
    (hab : es.abort = false) (hwin : es.g.win = false) {r0 : ((SMSpDF).Range q × EsP') × PRNGGs}
    (hr0 : r0 ∈ support ((simulateQ pIm ((rPM t q).run es)).run sp)) :
    RawMainStep Δcka qep tL par q es r0.1.2 := by
  have habw : (es.abort || es.g.win) = false := by simp [hab, hwin]
  have hvr := vRecv_main_run (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL) (par := par) t es.g
  have hvRecv_inj : ∀ (P : Party) (c : Header T × E) (badEp : ℕ → Prop) [DecidablePred badEp]
      {k : Option (Option (VP' × ℕ × ℕ × M)) →
        EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E (PBSt) (Option (RecvResult M))}
      {r1 : (Option (RecvResult M) × EsP') × PRNGGs},
      dfQueryTargetEpoch (fun c0 : Header T × E => c0.1.1) q = some c.1.1 →
      k none = (do abortE; pure none) → k (some none) = pure (some .rejected) →
      (∀ vp' t' i' m', k (some (some (vp', t', i', m'))) = postVRecvCont (hkM t) Δcka dfCfg P badEp es vp' t' i' m') →
      r1 ∈ support ((simulateQ pIm ((liftH (vRecv (hkM t) es.g P (es.g.st P) c none) >>= k).run es)).run sp) →
      RawMainStep Δcka qep tL par q es r1.1.2 := by
    intro P c badEp _ k r1 htg hk_none hk_rej hk_some hmem
    obtain ⟨ansv, hv_run, hv_props⟩ := hvr P (es.g.st P) c none es.h
    run_simp [run_liftH, hv_run] at hmem
    rcases ansv with _ | (_ | ⟨vp', t', i', m'⟩)
    · supp_simp [hk_none, abortE] at hmem; subst hmem; exact Or.inr (Or.inl rfl)
    · supp_simp [hk_rej] at hmem; subst hmem; exact Or.inl (by cases es; rfl)
    · obtain ⟨rfl, _, _, hid', htcur'⟩ := hv_props vp' t' i' m' rfl
      rw [hk_some] at hmem; unfold postVRecvCont at hmem
      by_cases hbad : badEp c.1.1
      · supp_simp [hbad] at hmem; subst hmem; exact Or.inl (by cases es; rfl)
      · simp only [hbad, ↓reduceIte] at hmem
        by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
        · have hcom := run_commitE_PRNGBucketMain cka prng fs Δcka qep tL par t es.g P (es.g.st P) vp' ⟨P.other, c.1.1, i'⟩ { es with h := es.h }
          supp_simp [htriv, hcom] at hmem; subst hmem
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, vp', ⟨P.other, c.1.1, i'⟩, c.1.1, by cases es; rfl, hid', htcur', Or.inl rfl⟩)))
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hmem
          by_cases hinj : (dfCfg : Config M).injectFull c.1.1 = true
          · supp_simp [hinj] at hmem; subst hmem; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c.1.1, by cases es; rfl, htg, hinj⟩))))
          · supp_simp [hinj] at hmem; subst hmem; exact Or.inl (by cases es; rfl)
  unfold rawPMain implEDFPaperBucketRaw at hr0
  rcases q with n | (((((⟨P, m_msg, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · simp [coinsE, pImpl, StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr0
    rcases hr0 with ⟨_, _, rfl⟩; exact Or.inl rfl
  · run_simp [QueryImpl.add_apply, transmitEBucket, habw] at hr0
    cases hep : es.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
    | none => supp_simp [hep] at hr0; subst hr0; exact Or.inl rfl
    | some s₁ =>
      have hs1_st : s₁.st = es.g.st := (epMgmt_win_st_trans_epoch hep).2.1
      supp_simp [hep, hs1_st, run_liftH] at hr0; rcases hr0 with ⟨⟨⟨vout, h1⟩, sp1⟩, hr1, hr2⟩
      obtain ⟨hlc1, hvp1⟩ := support_vSend_main_props t s₁ P (es.g.st P) m_msg r_coins es.h sp hr1
      rcases vout with _ | ⟨vp', ct⟩
      · supp_simp [abortE] at hr2; subst hr2; exact Or.inr (Or.inl rfl)
      · obtain ⟨hid', htcur', hct'⟩ := hvp1 vp' ct rfl; supp_simp at hr2; subst hr2
        exact Or.inr (Or.inr (Or.inl ⟨P, m_msg, r_coins, s₁, vp', ct, h1, hep, rfl, hlc1, hid', htcur', hct'.trans htcur'.symm⟩))
  · supp_simp [QueryImpl.add_apply, challEBucket] at hr0; subst hr0; exact Or.inl rfl
  · run_simp [QueryImpl.add_apply, deliverE, habw] at hr0
    cases htr : es.g.inTransit P.other c with
    | none => supp_simp [htr] at hr0; subst hr0; exact Or.inl rfl
    | some rec =>
      obtain ⟨ansv, hv_run, hv_props⟩ := hvr P (es.g.st P) c (some rec) es.h
      run_simp [htr, run_liftH, hv_run] at hr0
      rcases ansv with _ | (_ | ⟨vp', t', i', m'⟩)
      · supp_simp [abortE] at hr0; subst hr0; exact Or.inr (Or.inl rfl)
      · supp_simp [bucketAuthCfg, Bool.false_and] at hr0; subst hr0; exact Or.inl (by cases es; rfl)
      · obtain ⟨rfl, _, _, hid', htcur'⟩ := hv_props vp' t' i' m' rfl
        have hcom := run_commitE_PRNGBucketMain cka prng fs Δcka qep tL par t es.g P (es.g.st P) vp' rec.pos { es with h := es.h }
        supp_simp [bucketAuthCfg, Bool.false_and, hcom] at hr0; subst hr0
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, vp', rec.pos, c.1.1, by cases es; rfl, hid', htcur', Or.inr ⟨rec, c, htr, rfl, rfl⟩⟩)))
  · simp only [QueryImpl.add_apply, injectE] at hr0; rw [StateT.run_bind, StateT.run_get, pure_bind] at hr0
    by_cases hg : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = true
    · supp_simp [hg] at hr0; subst hr0; exact Or.inl rfl
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hr0
      exact hvRecv_inj P c (fun t' => qep + 1 < t') rfl rfl rfl (fun _ _ _ _ => by dsimp [postVRecvCont]; split_ifs <;> rfl) hr0
  · run_simp [QueryImpl.add_apply, corrEPaperBucket] at hr0
    by_cases hcr : (es.abort || es.g.win || !es.g.corrAllowedPaper P) = true
    · supp_simp [hcr] at hr0; subst hr0; exact Or.inl rfl
    · supp_simp [hcr, run_liftH] at hr0; rcases hr0 with ⟨⟨⟨o, h1⟩, sp1⟩, hr1, hr2⟩
      have hrev := support_reveal_main_lc t es.g P (es.g.st P) es.h sp hr1
      cases o with
      | none => supp_simp [abortE] at hr2; subst hr2; exact Or.inr (Or.inl rfl)
      | some _ =>
        rcases hrev with hnone | hlc1
        · cases hnone
        · supp_simp at hr2; subst hr2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨P, h1, rfl, hlc1⟩))))
  · simp only [QueryImpl.add_apply, deliverForgeE] at hr0
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hr0; simp only [habw, Bool.false_eq_true, ↓reduceIte] at hr0
    cases htr : es.g.inTransit P.other c with
    | none => supp_simp [htr] at hr0; subst hr0; exact Or.inl rfl
    | some rec =>
      by_cases hrej : ((es.g.inTransit P.other c').isSome || es.g.comp.contains rec.pos || (c.1 != c'.1)) = true
      · supp_simp [htr, hrej] at hr0; subst hr0; exact Or.inl rfl
      · simp only [htr, hrej, Bool.false_eq_true, ↓reduceIte] at hr0
        exact hvRecv_inj P c' (fun t' => (decide (qep + 1 < t') || (t' != rec.pos.epoch)) = true)
          rfl rfl rfl (fun _ _ _ _ => by dsimp [postVRecvCont]; split_ifs <;> rfl) hr0

/-! #### `DoomedLcEqMain` & `SyncTopRaw` Coupling (`T1_lcSlice_le_local`, `T1_top`) -/

private theorem outLcEqMain_eq_false_of_doomed {t : ℕ} {st : BSt'} (hd : DLM t st) :
    (aOut st && decide (st.1.h.lc = some t)) = false := by
  rcases st with ⟨es, winEp⟩
  rcases hd with hab | ⟨_, hlc | hout⟩ | ⟨hwin, _⟩ | ⟨hwin, _⟩ | ⟨hwin, _⟩
  · dsimp only at hab; cases winEp <;> simp [authOutBucketPaper, authOutBucket, authOut, hab]
  · simp [hlc]
  · simp [hout]
  all_goals dsimp only at hwin; cases winEp <;> simp [authOutBucketPaper, authOutBucket, authOut, hwin]

private theorem stepPBucketLcEqMain_doomed (t : ℕ) (htH : healEpoch tL ≤ t)
    (q : (SMSpDF).Domain) (stP : BSt') (sp : PRNGGs) (hd : DLM t stP) :
    ∀ r ∈ support ((simulateQ pIm ((iPM t q).run stP)).run sp), DLM t r.1.2 := by
  intro r hr
  by_cases habw : stP.1.abort = true ∨ stP.1.g.win = true
  · rw [stepMain_state_eq_of_abort_or_win t q stP sp habw r hr]; exact hd
  · push Not at habw; rcases stP with ⟨es, winEp⟩; dsimp only at habw
    have hab := Bool.eq_false_iff.mpr habw.1; have hwin := Bool.eq_false_iff.mpr habw.2
    unfold implPMain implEDFPaperBucket withWinEpDF at hr
    supp_simp [StateT.run_mk, hwin, Bool.not_false, Bool.true_and] at hr
    rcases hr with ⟨⟨⟨_, es'⟩, _⟩, hr0, hr_end⟩; supp_simp at hr_end; subst hr_end
    have hcases := stepMain_raw_cases t q es sp hab hwin hr0
    rcases hd with hab' | ⟨hwin', _⟩ | ⟨_, hlc_isSome, hlc_ne_t⟩ | ⟨_, hcorr_mem, hpar_eq⟩ |
        ⟨_, hlc_none, hvp_inv, htr_inv, hep_inv⟩
    · exact absurd hab' habw.1
    · exact absurd hwin' habw.2
    · have hlc_isNone_f : es.h.lc.isNone = false := by cases h : es.h.lc <;> [simp [h] at hlc_isSome; rfl]
      have hpres3 (es1 : EsP') w' (heq : es1.h.lc = es.h.lc) : DLM t (es1, w') := by
        by_cases hw' : es1.g.win = true
        · exact Or.inr (Or.inl ⟨hw', Or.inl (heq ▸ hlc_ne_t)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Bool.eq_false_iff.mpr hw', heq ▸ hlc_isSome, heq ▸ hlc_ne_t⟩))
      rcases hcases with rfl | hab' | ⟨_, _, _, _, _, _, _, _, rfl, hlc1, _, _, _⟩ |
          ⟨_, _, _, _, rfl, _, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, _, rfl, hlc1⟩
      · exact hpres3 _ _ rfl
      · exact Or.inl hab'
      · exact hpres3 _ _ (by simp [hlc1, hlc_isNone_f])
      · exact hpres3 _ _ rfl
      · exact hpres3 _ _ rfl
      · exact hpres3 _ _ (by simp [hlc1, hlc_isNone_f])
    · have hkeep4 (es1 : EsP') w' (hw : es1.g.win = false) (hm : (Party.receiverOf (t + 1), t) ∈ es1.g.corrs) :
          DLM t (es1, w') := Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hm, hpar_eq⟩)))
      rcases hcases with rfl | hab' | ⟨_, _, _, s₁, _, _, _, hep, rfl, _, _, _, _⟩ |
          ⟨_, _, _, _, rfl, _, _, _⟩ | ⟨tWin, rfl, htarget, hinj⟩ | ⟨_, _, rfl, _⟩
      · exact hkeep4 _ _ hwin hcorr_mem
      · exact Or.inl hab'
      · have hs1_c : s₁.corrs = es.g.corrs := by rcases epMgmt_some_cases hep with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;> rfl
        exact hkeep4 _ _ (by simp [GameState.record, (epMgmt_win_st_trans_epoch hep).1, hwin]) (by simp [GameState.record, hs1_c, hcorr_mem])
      · exact hkeep4 _ _ hwin hcorr_mem
      · simp only [↓reduceIte, htarget]
        have hin : inStage2Bucket Δcka tL par tWin = true := hinj
        simp only [inStage2Bucket, Bool.and_eq_true, beq_iff_eq] at hin
        have hrec := receiverOf_eq_of_partyPar_senderOf_eq (hin.2.trans hpar_eq.symm)
        have hall : es.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false :=
          List.all_eq_false.mpr ⟨(Party.receiverOf (t + 1), t), hcorr_mem, by simp [hrec, ltOpt_of_ge_healEpoch htH]⟩
        exact Or.inr (Or.inl ⟨rfl, Or.inr (by simp only [authOutBucketPaper, authOutBucket, authOut,
          authLosingConditionsAvoided, hall, Bool.and_false])⟩)
      · exact hkeep4 _ _ hwin (List.mem_cons_of_mem _ hcorr_mem)
    · dsimp only at hwin hlc_none hvp_inv htr_inv hep_inv
      have hep_mono {g' : Ctx'} (hmono : ∀ Q, es.g.epoch Q ≤ g'.epoch Q) :
          (∀ Q, t + 1 ≤ g'.epoch Q) ∨ (partyPar (Party.senderOf (t + 1)) = par ∧
            t + 1 ≤ g'.epoch (Party.senderOf (t + 1)) ∧ t ≤ g'.epoch (Party.receiverOf (t + 1))) :=
        hep_inv.elim (fun hall => Or.inl fun Q => (hall Q).trans (hmono Q))
          fun ⟨hpar, hs_ge, hr_ge⟩ => Or.inr ⟨hpar, hs_ge.trans (hmono _), hr_ge.trans (hmono _)⟩
      have hrec_of_ne_s (P : Party) (hPs : P ≠ Party.senderOf (t + 1)) : P = Party.receiverOf (t + 1) := by
        cases P <;> cases hS : Party.senderOf (t + 1) <;> simp [Party.receiverOf, hS, Party.other] at hPs ⊢
      have hacc5 P vp' pos w' (hid1 : vp'.id = P) (htcur1 : vp'.tcur = max (es.g.epoch P) pos.epoch) :
          DLM t ({ es with g := es.g.accept P vp' pos }, w') :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨hwin, hlc_none,
          fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hid1, htcur1, hvp_inv Q],
          fun r' hr' => htr_inv r' (List.mem_filter.mp hr').1,
          hep_mono fun Q => by dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ]⟩)))
      rcases hcases with rfl | hab' | ⟨P, m_msg, _, s₁, vp', ct, h1, hep, rfl, hlc1, hid', htcur', hct'⟩ |
          ⟨P, vp', pos, ep_c, rfl, hid', htcur', hep_c⟩ | ⟨_, rfl, _, _⟩ | ⟨P, h1, rfl, hlc1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwin, hlc_none, hvp_inv, htr_inv, hep_inv⟩)))
      · exact Or.inl hab'
      · rw [(hvp_inv P).1] at hid' hlc1 htcur'; rw [(hvp_inv P).2] at hlc1 htcur'
        obtain ⟨hs1_w, hs1_st, hs1_tr, hs1_ep0⟩ := epMgmt_win_st_trans_epoch hep
        have hrec_inv (hlc1' : h1.lc = none)
            (hep' : s₁.epoch P = vp'.tcur) (hmon : ∀ Q, es.g.epoch Q ≤ s₁.epoch Q)
            (hs1_q : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q) (w' : Option ℕ) :
            DLM t ({ es with g := s₁.record (2 + Δcka) P vp' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m_msg, ct⟩ false, h := h1 }, w') :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [GameState.record, hs1_w, hwin], hlc1',
            fun Q => by dsimp only [GameState.record]; rw [hs1_st]; by_cases hQ : Q = P <;> simp [hQ, hid', hep', hs1_q, hvp_inv Q],
            fun r' hr' => by rcases List.mem_cons.mp hr' with rfl | hr'' <;> [exact hct'.trans hep'.symm; exact htr_inv r' (hs1_tr ▸ hr'')],
            hep_mono hmon⟩)))
        by_cases hs : P.sendsIn (es.g.epoch P + 1) = true
        · simp only [hs, ↓reduceIte] at hlc1 htcur' hs1_ep0
          have hP_ge : t + 1 ≤ es.g.epoch P := by
            rcases hep_inv with hall | ⟨_, hs_ge, hr_ge⟩
            · exact hall P
            · by_cases hPs : P = Party.senderOf (t + 1)
              · rw [hPs]; exact hs_ge
              · rw [hrec_of_ne_s P hPs] at hs ⊢
                have : es.g.epoch (Party.receiverOf (t + 1)) ≠ t := fun h => by rw [h, receiverOf_sendsIn_false] at hs; cases hs
                bound_solve
          by_cases hcond_lc : (postLeak tL s₁ && es.h.lc.isNone && decide (healEpoch tL < es.g.epoch P + 1)) = true
          · simp only [hcond_lc, ↓reduceIte] at hlc1
            exact Or.inr (Or.inr (Or.inl ⟨by simp [GameState.record, hs1_w, hwin], by simp [hlc1], by rw [hlc1]; simp; bound_solve⟩))
          · simp only [hcond_lc, Bool.false_eq_true, ↓reduceIte] at hlc1; rw [hlc_none] at hlc1
            exact hrec_inv hlc1 (by rw [hs1_ep0, Function.update_self, htcur'])
              (fun Q => by rw [hs1_ep0]; by_cases hQ : Q = P <;> simp [hQ])
              (fun Q hQ => by rw [hs1_ep0, Function.update_of_ne hQ]) _
        · have hns := Bool.eq_false_iff.mpr hs; have hs1_eq := epMgmt_eq_of_sendsIn_false hns hep; subst hs1_eq
          simp only [hns, Bool.false_eq_true, ↓reduceIte, hlc_none] at hlc1 htcur'
          exact hrec_inv hlc1 htcur'.symm (fun _ => le_rfl) (fun _ _ => rfl) _
      · rw [(hvp_inv P).1] at hid'; rw [(hvp_inv P).2] at htcur'
        rcases hep_c with heq | ⟨rec, c, htr, rfl, rfl⟩
        · exact hacc5 P vp' pos _ hid' (heq ▸ htcur')
        · obtain ⟨hmem, _, hct⟩ := AuthL10.inTransit_some_props htr
          exact hacc5 P vp' rec.pos _ hid' ((by have := htr_inv rec hmem; rw [hct] at this; exact this : c.1.1 = rec.pos.epoch) ▸ htcur')
      · exact Or.inr (Or.inl ⟨rfl, Or.inl (by rw [hlc_none]; simp)⟩)
      · rw [(hvp_inv P).2] at hlc1
        by_cases hP_ge : t + 1 ≤ es.g.epoch P
        · by_cases hc_lc : ((!postLeak tL es.g && es.h.lc.isNone) && !(decide (es.g.epoch P < healEpoch tL))) = true
          · simp only [hc_lc, ↓reduceIte] at hlc1
            exact Or.inr (Or.inr (Or.inl ⟨hwin, by simp [hlc1], by rw [hlc1]; simp; bound_solve⟩))
          · simp only [hc_lc, Bool.false_eq_true, ↓reduceIte] at hlc1; rw [hlc_none] at hlc1
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hwin, hlc1, hvp_inv, htr_inv, hep_inv⟩)))
        · rcases hep_inv with hall | ⟨hpar, hs_ge, hr_ge⟩
          · exact absurd (hall P) hP_ge
          · have hP_rec := hrec_of_ne_s P fun hPs => hP_ge (hPs ▸ hs_ge); subst hP_rec
            have hep_eq : es.g.epoch (Party.receiverOf (t + 1)) = t := by bound_solve
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hwin, by dsimp only [GameState.afterCorr, GameState.leak]; rw [hep_eq]; exact List.mem_cons_self, hpar⟩)))

private theorem leComp_corrEPaperBucketMain_lcEq (t : ℕ) (P : Party)
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'} (hsync : STop t esP sp esL) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ pIm ((corrEPaperBucket (hkM t) P).run esP)).run sp)
      (simulateQ lImpl ((corrEPaperBucket (hkLM) P).run esL)) := by
  change LeComp (StepRelTopRaw prng Δcka qep tL t)
    ((simulateQ pIm ((corrEPaperBucket (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) P).run esP)).run sp)
    (simulateQ lImpl ((corrEPaperBucket (hooksLocalBucket cka prng fs Δcka qep tL par) P).run esL))
  unfold corrEPaperBucket; run_simp
  rw [hsync.abortP, hsync.abortL, eraseSt_win hsync.g_eq, eraseSt_corrAllowedPaper hsync.g_eq P]
  by_cases hguard : (false || esL.g.win || !esL.g.corrAllowedPaper P) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rcases sp with ⟨σ_sp, b_sp, corr_sp, prng_sp, prf_sp, table_sp⟩
    have hb_eq : b_sp = true := hsync.sp_b; subst hb_eq
    set eMax := max (esL.g.epoch .A) (esL.g.epoch .B)
    have hac_er := eraseSt_afterCorr hsync.g_eq P; have hvp := hsync.vp_rel P
    have hep_eq : esP.g.epoch = esL.g.epoch := eraseSt_epoch hsync.g_eq
    have hpl_eq : postLeak tL esP.g = postLeak tL esL.g := eraseSt_postLeak hsync.g_eq
    have hps_eq : realParty (esP.g.st P) (esP.g.st P).γ (esL.g.st P).root (esP.g.st P).vS (esP.g.st P).vR =
        realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR := by
      dsimp only [realParty]
      rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq, funext hvp.vR_eq]
    have hcomp_ac := comp_inv_afterCorr esL.g (2 + Δcka) (by bound_solve) P
      (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv
    have hpl_back : postLeak tL (esL.g.afterCorr P) = false → postLeak tL esL.g = false :=
      fun hpl => Bool.eq_false_iff.mpr fun ht => by rw [postLeak_afterCorr_mono ht] at hpl; cases hpl
    have hcr_rel_P : ∀ eC σC, some (esL.g.epoch P, (esL.g.st P).root) = some (eC, σC) →
        eC ≤ max ((esL.g.afterCorr P).epoch .A) ((esL.g.afterCorr P).epoch .B) ∧
        (∀ Q, esL.g.epoch Q = eC → σC = (esL.g.st Q).root) ∧
        (∀ Tc σl k, esL.h.cache eC = some (Tc, σl, k) → σC = σl) := by
      rintro _ _ hcr; rcases Prod.mk.inj (Option.some.inj hcr) with ⟨rfl, rfl⟩
      exact ⟨by dsimp only [GameState.afterCorr, GameState.leak]; cases P <;> bound_solve,
        fun Q hQ => hsync.same_epoch_rootL P Q hQ.symm, fun Tc σl k hc => (hsync.cache_rootL P Tc σl k hc).symm⟩
    have mkSync_ac (crP : Option (ℕ × Sig)) (lcP lcL : Option ℕ) (corr' : Bool)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 :
        STop t { esP with g := esP.g.afterCorr P, h := { esP.h with corrRoot := crP, lc := lcP } }
          { σ := σ_sp, b := true, corr := corr', prng := prng_sp, prf := prf_sp, table := table_sp }
          { esL with g := esL.g.afterCorr P, h := { esL.h with lc := lcL } } :=
      ⟨hsync.abortP, hsync.abortL, hac_er, hsync.vp_rel, hsync.cache_rel, hsync.fTable_ne, hsync.table_t, rfl,
        hsync.epoch_le_qep, hcomp_ac, hsync.trans_epoch, hsync.vp_curCka, hsync.trans_cache, hsync.epoch_le,
        hsync.epoch_sends, hsync.same_epoch_rootL, hsync.cache_rootL, h1, h2, h3, hsync.root_ge_t,
        hsync.cache_ge_t, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have mkSync_pl (crP : Option (ℕ × Sig)) (lcP lcL : Option ℕ) (corr' : Bool)
        (hpl_ac : postLeak tL (esL.g.afterCorr P) = true) h1 h2 h3 h4 h5 h6 h7 :=
      mkSync_ac crP lcP lcL corr' h1 (fun _ => hpl_ac) h2 (fun _ _ _ _ => hpl_ac) h3 h4 h5
        (fun _ hpl => by rw [hpl_ac] at hpl; cases hpl) h6 (fun hpl => by rw [hpl_ac] at hpl; cases hpl) h7
    have mkSync_set (lcP lcL : Option ℕ) (corr' : Bool) (hge : healEpoch tL ≤ esL.g.epoch P) h4 h5 h6 h7 :=
      mkSync_pl (some (esL.g.epoch P, (esL.g.st P).root)) lcP lcL corr'
        (postLeak_afterCorr_of_ge_healEpoch hge) (fun h => nomatch h) hcr_rel_P (fun h => nomatch h) h4 h5 h6 h7
    run_simp [run_liftH, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hooksLocalBucket]
    rw [hvp.tcur_P, hvp.tcur_L, hep_eq, hpl_eq]
    cases hres : resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root with
    | some σ =>
      have hσ_eq := resolveCorrRoot_eq_of_syncTopRaw hsync P σ hres; subst hσ_eq; simp only [hsync.lc_eq]
      by_cases hcond : (!(decide (esL.g.epoch P < healEpoch tL)) && esP.h.corrRoot.isNone) = true
      · have ⟨hge, hcr_none⟩ : healEpoch tL ≤ esL.g.epoch P ∧ esP.h.corrRoot = none := by
          simpa [Bool.and_eq_true, Option.isNone_iff_eq_none] using hcond
        have his : ((esP.g.st P).root).isSome = true := by cases hr : (esP.g.st P).root <;> simp [resolveCorrRoot, hr, hcr_none] at hres ⊢
        obtain ⟨hm1, hm2⟩ := hsync.some_mono_max hcr_none P hge his
        run_simp [hcond]
        by_cases hlc_c : ((!postLeak tL esL.g && esL.h.lc.isNone) && !(decide (esL.g.epoch P < healEpoch tL))) = true <;>
          (run_simp [hlc_c]
           exact LeComp.pure (Or.inr ⟨congrArg some hps_eq,
             mkSync_set _ _ corr_sp hge (fun Q hQ => Or.inl (hm1 Q hQ)) (fun Tc σc k hc => Or.inl (hm2 Tc σc k hc))
               (by first | rfl | exact hsync.lc_eq)
               (by first | (intro e he; cases he; exact hsync.epoch_le_qep P) | exact hsync.lc_le_qep)⟩))
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        by_cases hlc_c : ((!postLeak tL esL.g && esL.h.lc.isNone) && !(decide (esL.g.epoch P < healEpoch tL))) = true
        · have hge : healEpoch tL ≤ esL.g.epoch P := by simpa [Bool.and_eq_true] using (Bool.and_eq_true _ _).mp hlc_c |>.2
          run_simp [hlc_c]
          exact LeComp.pure (Or.inr ⟨congrArg some hps_eq,
            mkSync_pl _ _ _ corr_sp (postLeak_afterCorr_of_ge_healEpoch hge) hsync.cache_rootP_none
              hsync.corrRoot_rel hsync.some_mono_max hsync.root_max hsync.cache_max rfl
              (fun e he => by cases he; exact hsync.epoch_le_qep P)⟩)
        · run_simp [hlc_c]
          exact LeComp.pure (Or.inr ⟨congrArg some hps_eq,
            mkSync_ac _ _ _ corr_sp hsync.cache_rootP_none (fun hcr => postLeak_afterCorr_mono (hsync.corrRoot_pl hcr))
              hsync.corrRoot_rel (fun Q hge' hlt' his => postLeak_afterCorr_mono (hsync.root_ge_tH_lt_t_pl Q hge' hlt' his))
              hsync.some_mono_max hsync.root_max hsync.cache_max (fun hlt hpl => hsync.pl_false_max_lt_t hlt (hpl_back hpl))
              hsync.lc_eq (fun hpl => hsync.pl_false_lc_none (hpl_back hpl)) hsync.lc_le_qep⟩)
    | none =>
      simp only [hsync.lc_eq]
      by_cases hcond : ((!postLeak tL esL.g && esP.h.corrRoot.isNone && !(decide (esL.g.epoch P < healEpoch tL))) &&
          (esL.g.epoch P == max (esL.g.epoch .A) (esL.g.epoch .B))) = true
      · obtain ⟨⟨⟨hpl0, hcr_none⟩, hge⟩, he_max⟩ :
            ((postLeak tL esL.g = false ∧ esP.h.corrRoot = none) ∧ healEpoch tL ≤ esL.g.epoch P) ∧ esL.g.epoch P = eMax := by
          simpa [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] using hcond
        have hlt_t_P : esL.g.epoch P < t := by
          by_contra hge_t; simp [hsync.root_ge_t P (Nat.le_of_not_lt hge_t), resolveCorrRoot] at hres
        have hge_dec := decide_eq_false (not_lt.mpr hge)
        run_simp [hcond, simulateQ_pImpl_liftPBucket, simulateQ_pImpl_corrQuery, run_corrImpl]
        cases prf_sp
        · have hσ_eq : σ_sp = (esL.g.st P).root := ((hsync.pl_false_max_lt_t (by change eMax < t; rw [← he_max]; exact hlt_t_P) hpl0).1 P he_max).symm
          subst hσ_eq
          cases hlc_n : esL.h.lc.isNone <;>
            (run_simp [hpl0, hge_dec, Bool.not_false, Bool.true_and, Bool.and_true]
             exact LeComp.pure (Or.inr ⟨congrArg some hps_eq,
               mkSync_set _ _ true hge
                 (fun Q hQ => Or.inr (Or.inl (by dsimp only [GameState.afterCorr, GameState.leak] at hQ ⊢; rw [he_max, hsync.same_epoch_rootL P Q (he_max.trans hQ.symm)])))
                 (fun Tc σc k hc => Or.inr (Or.inl (by dsimp only [GameState.afterCorr, GameState.leak] at hc ⊢; rw [he_max, (hsync.cache_rootL P Tc σc k (he_max.symm ▸ hc)).symm])))
                 (by first | rfl | exact hsync.lc_eq)
                 (by first | (intro e he; cases he; exact hsync.epoch_le_qep P) | exact hsync.lc_le_qep)⟩))
        · run_simp [abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · run_simp [hcond, abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl

private theorem leComp_rawMain_top (t : ℕ) (htH : healEpoch tL ≤ t) (q : (SMSpDF).Domain)
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'} (hsync : STop t esP sp esL)
    (htr_cond : ∀ P m r_coins, q = .inr (.inl (.inl (.inl (.inl (.inl (P, m, r_coins)))))) →
      P.sendsIn (esL.g.epoch P + 1) = true → t ≤ esL.g.epoch P →
      ∀ s₁L, esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome = some s₁L →
      postLeak tL s₁L = true ∨ (esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false)) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ pIm ((rPM t q).run esP)).run sp) (simulateQ lImpl ((rLM q).run esL)) := by
  have hvRecv : ∀ P c rec, LeComp (VRecvRelBucketGen t (esL.g.epoch P) P c (esP.g.st P) (esL.g.st P) esP.h sp esL.h)
      ((simulateQ pIm ((vRecv (hkM t) esP.g P (esP.g.st P) c rec).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv (hkLM) esL.g P (esL.g.st P) c rec).run esL.h)) :=
    fun P c rec => leComp_vRecvBucketMain cka prng fs Δcka qep tL par t (hsync.vp_rel P) hsync.cache_rel
      hsync.fTable_ne hsync.table_t hsync.sp_b (fun eC σC hcr => (hsync.corrRoot_rel eC σC hcr).2.2)
  rcases q with n | (((((⟨P, m, r_coins⟩ | arg) | arg) | arg) | P) | df)
  · simp [rawPMain, rawLMain, implEDFPaperBucketRaw, coinsE, pImpl, lImpl,
      StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_transmitEBucket_topGen cka prng fs Δcka qep tL par t htH P m r_coins hsync (htr_cond P m r_coins rfl)
  · simp [rawPMain, rawLMain, implEDFPaperBucketRaw, challEBucket]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_deliverE_topGen prng fs Δcka qep tL par t arg hsync
      (run_commitE_PRNGBucketMain cka prng fs Δcka qep tL par t) (run_commitE_LocalBucketMain cka prng fs Δcka qep tL par)
      (fun r => hvRecv arg.1 arg.2 (some r))
  · exact leComp_injectE_topGen prng Δcka qep tL par t arg hsync
      (run_commitE_PRNGBucketMain cka prng fs Δcka qep tL par t) (run_commitE_LocalBucketMain cka prng fs Δcka qep tL par)
      (hvRecv arg.1 arg.2 none)
  · exact leComp_corrEPaperBucketMain_lcEq t P hsync
  · exact leComp_deliverForgeE_topGen prng Δcka qep tL par t df hsync
      (run_commitE_PRNGBucketMain cka prng fs Δcka qep tL par t) (run_commitE_LocalBucketMain cka prng fs Δcka qep tL par)
      (hvRecv df.1 df.2.2 none)

private theorem T1_main_init_syncTop [SampleableType KC] (lam : I) (t : ℕ) (htH : healEpoch tL ≤ t)
    (outP : BSt' → Bool) (outL : EsL' × Option ℕ → Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hrun : ∀ (stP : BSt') (sp : PRNGGs) (stL : EsL' × Option ℕ),
      stP.2 = stL.2 → STop t stP.1 sp stL.1 →
      𝒟[(simulateQ pIm ((simulateQ (iPM t) A).run stP)).run sp >>= fun r => pure (outP r.1.2)] {true} ≤
      𝒟[simulateQ lImpl ((simulateQ (iLM) A).run stL) >>= fun r => pure (outL r.2)] {true}) :
    𝒟[PRFPRNG.branch prng true (redMainOut cka prng fs Δcka qep tL par lam t outP A)] {true} ≤
      𝒟[simulateQ lImpl (engRunDFPaperBucket (hkLM)
          (2 + Δcka) qep fs.maxSkip dfCfg (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) >>=
        fun r => pure (match r with | none => false | some (_, st) => outL st)] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRNGGs ProbComp) + prng.oracleImpl = pIm := rfl
  unfold PRFPRNG.branch redMainOut engRunDFPaperBucket initPRNGBucketHybrid initLocalBucket
  run_simp [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  refine (leComp_rootBucketGen (T := T) prng (3 + Δcka) qep tL par t 0 false lam none (prng.init kr)
    ({} : PBSt) { σ := prng.init kr, b := true } ({} : LocalBucketState T Sig K I)
    (by bound_solve) htH (Nat.zero_lt_succ qep) rfl (fun _ _ => rfl) rfl (by simp)
    (fun _ h => by simp [resolveCorrRoot] at h) (fun hlt => by bound_solve) (fun hlt => by bound_solve)
    (fun _ _ => ⟨rfl, rfl⟩)) _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL⟩, hL0⟩
    (hnone | ⟨σP, σL', k', hres_eq, hL_eq, hσ_rel, hge_some, hpl_f, _, hb0, hcP0, hlcP0, hcL0, hlcL0, hft0, htab0⟩)
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hres_eq hL_eq; injection hL_eq with hσL_eq hk_eq; subst hres_eq hσL_eq hk_eq
    obtain ⟨hcr0, hlt_props⟩ := hpl_f rfl
    run_simp [Function.comp_apply]
    exact hrun _ sp0 _ rfl (syncTopRaw_init (M := M) (E := E) prng Δcka qep tL t (cka.initA kc) (cka.initB kc)
      (fs.initSender kL) (fs.initReceiver kL) σP σL hP0 sp0 hL0 hσ_rel hge_some hlt_props hcr0 hb0 hcP0 hlcP0 hcL0 hlcL0 hft0 htab0)

private theorem authOutBucketPaper_eq_of_eraseSt {HS1 HS2 HSt1 HSt2 : Type}
    {es1 : EState (VP Γ T HS1 SS RS) M (Header T × E) HSt1}
    {es2 : EState (VP Γ T HS2 SS RS) M (Header T × E) HSt2}
    (hab : es1.abort = es2.abort) (hg : eraseSt es1.g = eraseSt es2.g) (w : Option ℕ) :
    aOut (es1, w) = aOut (es2, w) := by
  cases w with
  | none => rfl
  | some tWin => simp only [authOutBucketPaper, authOutBucket, authOut]; rw [hab, eraseSt_win hg, eraseSt_authOK hg (2 + Δcka) tL tWin]

private theorem leComp_stepMain_top (t : ℕ) (htH : healEpoch tL ≤ t)
    (Doom : BSt' → Prop) (hDoom_ab : ∀ st, st.1.abort = true → Doom st)
    (q : (SMSpDF).Domain) (esP : EsP') (wP : Option ℕ) (sp : PRNGGs) (esL : EsL') (hs : STop t esP sp esL)
    (hcond : ∀ P m r_coins, q = .inr (.inl (.inl (.inl (.inl (.inl (P, m, r_coins)))))) →
      P.sendsIn (esL.g.epoch P + 1) = true → t ≤ esL.g.epoch P →
      ∀ s₁L, esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome = some s₁L →
      postLeak tL s₁L = true ∨ (esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false)) :
    LeComp (fun rP rL => Doom rP.1.2 ∨ (rP.1.1 = rL.1 ∧ rP.1.2.2 = rL.2.2 ∧ STop t rP.1.2.1 rP.2 rL.2.1))
      ((simulateQ pIm ((iPM t q).run (esP, wP))).run sp) (simulateQ lImpl ((iLM q).run (esL, wP))) := by
  unfold implPMain implLMain implEDFPaperBucket withWinEpDF; run_simp [StateT.run_mk]
  refine (leComp_rawMain_top t htH q hs hcond).bind ?_
  rintro ⟨⟨uP, esP'⟩, sp'⟩ ⟨uL, esL'⟩ (hab | ⟨hu, hs'⟩)
  · exact LeComp.pure (Or.inl (hDoom_ab _ hab))
  · dsimp only at hu; subst hu; rw [eraseSt_win hs.g_eq, eraseSt_win hs'.g_eq]; exact LeComp.pure (Or.inr ⟨rfl, rfl, hs'⟩)

private theorem T1_lcSlice_le_local [SampleableType KC] (lam : I) (t : ℕ) (htH : healEpoch tL ≤ t) (_ht : t < qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redMainOut cka prng fs Δcka qep tL par lam t
        (fun st => aOut st && decide (st.1.h.lc = some t)) A)] {true} ≤
      𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par (some t) A] {true} := by
  refine T1_main_init_syncTop lam t htH _ _ A fun stP sp stL hwinEp hsync => ?_
  refine simulateQ_pImpl_le_lImpl prng (iPM t) iLM (DLM t) (fun stP sp stL => stP.2 = stL.2 ∧ STop t stP.1 sp stL.1)
    (fun st => aOut st && decide (st.1.h.lc = some t)) (fun st => aOut st && decide (st.1.h.lc = some t))
    (fun _ hd => outLcEqMain_eq_false_of_doomed hd) (stepPBucketLcEqMain_doomed t htH)
    (fun ⟨esP, wP⟩ _ ⟨esL, wL⟩ ⟨hw, hs⟩ => by
      dsimp only at hw hs; subst hw; rw [authOutBucketPaper_eq_of_eraseSt (hs.abortP.trans hs.abortL.symm) hs.g_eq wP, hs.lc_eq])
    ?_ A stP sp stL ⟨hwinEp, hsync⟩
  intro q ⟨esP, wP⟩ sp ⟨esL, wL⟩ ⟨hw, hs⟩; dsimp only at hw hs; subst hw
  have hlift := leComp_stepMain_top (cka := cka) (fs := fs) (par := par) t htH (DLM t) (fun _ h => Or.inl h) q esP wP sp esL hs
  rcases q with n | (((((⟨P, m, r_coins⟩ | arg) | arg) | arg) | P) | df)
  · exact hlift (by intro _ _ _ h; cases h)
  · by_cases hwinL : esL.g.win = true
    · have hwinP : esP.g.win = true := (eraseSt_win hs.g_eq).trans hwinL
      simp [implPMain, implLMain, implEDFPaperBucket, withWinEpDF, rawLMain,
        implEDFPaperBucketRaw, transmitEBucket, hs.abortP, hs.abortL, hwinP, hwinL]
      exact LeComp.pure (Or.inr ⟨rfl, rfl, hs⟩)
    · have hwinL_f := Bool.eq_false_iff.mpr hwinL
      rcases epMgmt_sync hs.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ | ⟨s₁P, s₁L, h1, h2, hs₁_er, _, _, _, _, _⟩
      · exact hlift fun _ _ _ h _ _ _ hs1 => by cases h; rw [h2] at hs1; cases hs1
      · by_cases hdoom : P.sendsIn (esL.g.epoch P + 1) = true ∧ t ≤ esL.g.epoch P ∧ postLeak tL s₁L = false ∧
            ¬ (esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false)
        · rcases hdoom with ⟨hsends, ht_le, hpl_f, hnot_mode⟩
          refine leComp_of_support_left _ _ fun rP hrP _ _ => Or.inl ?_
          have hwinP : esP.g.win = false := (eraseSt_win hs.g_eq).trans hwinL_f
          obtain ⟨hs₁P_win, hs₁P_st, hs₁P_tr, hs₁P_ep0⟩ := epMgmt_win_st_trans_epoch h1
          have hepP_eq : esP.g.epoch = esL.g.epoch := eraseSt_epoch hs.g_eq
          have htrP_eq : esP.g.trans = esL.g.trans := congrArg GameState.trans hs.g_eq
          have hheq := epoch_eq_other_of_sendsIn_succ hs.epoch_le hs.epoch_sends hsends
          have hpl_s1P : postLeak tL s₁P = false := (eraseSt_postLeak hs₁_er).trans hpl_f
          have hlc0 : esP.h.lc = none := hs.pl_false_lc_none (Bool.eq_false_iff.mpr fun ht => by rw [postLeak_epMgmt ht h2] at hpl_f; cases hpl_f)
          unfold implPMain implEDFPaperBucket withWinEpDF implEDFPaperBucketRaw at hrP
          supp_simp [QueryImpl.add_apply, transmitEBucket, StateT.run_mk, hs.abortP, hwinP, Bool.false_or, Bool.not_false, Bool.true_and, h1, hs₁P_st, run_liftH] at hrP
          rcases hrP with ⟨⟨⟨res_vs, hP1⟩, sp1⟩, hr_vs, hr_rest⟩
          obtain ⟨hlc_vs, hsome_vs⟩ := support_vSend_main_props t s₁P P (esP.g.st P) m r_coins esP.h sp hr_vs
          rcases res_vs with _ | ⟨vpP', ct⟩
          · simp [abortE, StateT.run_modify, StateT.run_pure, simulateQ_pure] at hr_rest; subst hr_rest; exact Or.inl rfl
          · have hwin_rec : (s₁P.record (2 + Δcka) P vpP' ⟨⟨P, s₁P.epoch P, s₁P.idx P + 1⟩, m, ct⟩ false).win = false := hs₁P_win.trans hwinP
            supp_simp [exists_eq_left] at hr_rest; subst hr_rest
            obtain ⟨hvp'_id, hvp'_tcur, hct_ep⟩ := hsome_vs vpP' ct rfl
            rw [(hs.vp_rel P).id_P] at hvp'_id; rw [(hs.vp_rel P).id_P, (hs.vp_rel P).tcur_P] at hlc_vs hvp'_tcur hct_ep
            simp only [hsends, ↓reduceIte, hpl_s1P, Bool.false_and, hlc0] at hlc_vs hvp'_tcur hct_ep
            have hs₁P_ep : s₁P.epoch = Function.update esP.g.epoch P (esP.g.epoch P + 1) := by simpa [hepP_eq, hsends] using hs₁P_ep0
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hwin_rec, hlc_vs, fun Q => ?_, fun rec0 hrec0 => ?_, ?_⟩)))
            · dsimp only [GameState.record]; rw [hs₁P_ep]
              by_cases hQ : Q = P
              · subst Q; simp [hvp'_id, hvp'_tcur, hepP_eq]
              · simp [Function.update_of_ne hQ, hs₁P_st, hepP_eq, (hs.vp_rel Q).id_P, (hs.vp_rel Q).tcur_P]
            · rcases List.mem_cons.mp hrec0 with rfl | hr_old
              · dsimp only; rw [hct_ep, hs₁P_ep, Function.update_self, hepP_eq]
              · exact (hs.trans_epoch rec0 (htrP_eq ▸ hs₁P_tr ▸ hr_old)).2
            · dsimp only [GameState.record]; rw [hs₁P_ep]
              by_cases ht_lt : t + 1 ≤ esL.g.epoch P
              · refine Or.inl fun Q => ?_
                by_cases hQ : Q = P
                · subst Q; simp [hepP_eq]; bound_solve
                · rw [Function.update_of_ne hQ, hepP_eq, party_eq_other_of_ne_main hQ, ← hheq]; bound_solve
              · have he_eq_t : esL.g.epoch P = t := by bound_solve
                have hpar_t : partyPar (Party.senderOf (t + 1)) = par := by
                  cases hb : (partyPar (Party.senderOf (t + 1)) == par)
                  · exact absurd ⟨he_eq_t, hb⟩ hnot_mode
                  · exact beq_iff_eq.mp hb
                have hP_send := senderOf_of_sendsIn_true_n2 (he_eq_t ▸ hsends)
                have hPo_recv : P.other = Party.receiverOf (t + 1) := by rw [hP_send, other_senderOf_eq_receiverOf_n2]
                refine Or.inr ⟨hpar_t, by rw [← hP_send, Function.update_self, hepP_eq, he_eq_t], ?_⟩
                rw [← hPo_recv, Function.update_of_ne (Party.other_ne P), hepP_eq, ← hheq, he_eq_t]
        · exact hlift fun _ _ _ h hsends ht_le s₁L' hs1' => by
            cases h; rw [h2] at hs1'; cases hs1'
            cases hp : postLeak tL s₁L
            · by_cases hm : esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false
              · exact Or.inr hm
              · exact absurd ⟨hsends, ht_le, hp, hm⟩ hdoom
            · exact Or.inl rfl
  all_goals exact hlift (by intro _ _ _ h; cases h)

/-! #### `T1_gatedSucc_le` (Ideal-at-`t` vs Real-at-`t + 1` Main Step Coupling) -/

private theorem authOutBucketPaperAt_eq_false_of_doomedMainDF {t : ℕ} {st : BSt'} (hd : DMDF t st) :
    aOutAt (t + 1) st = false := by
  rcases st with ⟨es, winEp⟩
  rcases hd with hab | ⟨e0, hlc, hlt_e0⟩ | hcorrs | ⟨hwinInv, l_bad, hmem_l, hlt_l, hgt_l⟩
  · dsimp only at hab; cases winEp <;> simp [authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, hab]
  · dsimp only at hlc; simp only [authOutBucketPaperAt, hlc, decide_eq_false (show ¬(t + 1 ≤ e0) by bound_solve), Bool.and_false]
  · cases winEp with
    | none => simp [authOutBucketPaperAt, authOutBucketPaper, authOutBucket]
    | some tWin =>
      obtain ⟨e, hmem, hlt⟩ := hcorrs (Party.receiverOf tWin)
      have hall : es.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false :=
        List.all_eq_false.mpr ⟨(Party.receiverOf tWin, e), hmem, by simp [hlt]⟩
      simp only [authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and]
  · rcases hwinInv with ⟨_, hnone⟩ | ⟨_, tWin, hsome, hadm3⟩
    · dsimp only at hnone; subst hnone; simp [authOutBucketPaperAt, authOutBucketPaper, authOutBucket]
    · dsimp only at hsome hmem_l; subst hsome
      have hleaks : es.g.leaks.all (fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
        List.all_eq_false.mpr ⟨l_bad, hmem_l, by simp [hlt_l, hgt_l tWin hadm3]⟩
      simp only [authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, authLosingConditionsAvoided, hleaks, Bool.and_false, Bool.false_and]

private theorem dfHooksMainSpec :
    HooksMainSpec opsDF cka prng fs qep tL inBD inBD (fun h => h.lc = none) (stepLcSend tL) hkM where
  cache_updCorrRoot _ _ := rfl; corrRoot_updCorrRoot _ _ := rfl; extra_updCorrRoot _ _ := rfl
  preSend_false _ _ := rfl; preSend_cache := stepLcSend_cache tL; preSend_corrRoot := stepLcSend_corrRoot tL
  preSend_extra_eq pl t0 _ _ hlc := stepLcSend_lc_eq tL pl t0 hlc
  extraPre_updCache _ _ _ h := h; extraPre_of_extra_eq _ _ h1 h2 := h1.trans h2
  startSend_eq m ctx P t0 γ0 σv0 r0 h0 := by
    unfold stepLcSend; dsimp only [hkMain, hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen]
    have hpl : Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL ctx = postLeak tL ctx := rfl
    rw [hpl]; run_simp; by_cases hc : (postLeak tL ctx && h0.lc.isNone && decide (healEpoch tL < t0)) = true <;> (run_simp [hc]; rfl)
  startRecv_eq _ _ _ t0 _ _ tn0 h0 := by
    dsimp only [hkMain, hooksPRNGBucketMain, hooksPRNGBucketMainGen, startRecvMainGen, dfStOps]; run_simp
    rcases h0.cache t0 with _ | ⟨tC, σc, _⟩
    · rfl
    · by_cases hEq : tC = tn0
      · simp only [hEq, ↓reduceIte, StateT.run_pure]; cases σc <;> [cases h0.corrRoot <;> rfl; rfl]
      · simp only [hEq, ↓reduceIte]
  fsSend_eq _ _ _ _ _ _ _ _ := rfl; fsRecv_eq _ _ _ _ _ _ _ _ := rfl; commit_eq _ _ _ _ _ := rfl

local notation "dfHSpec" =>
  dfHooksMainSpec (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL) (par := par)

private theorem leComp_deliverForgeE_main_df (t : ℕ) (arg : Party × (Header T × E) × (Header T × E))
    {esL esR : EsP'} {spL spR : PRNGGs} (hsync : SSDF Δcka tL par t esL spL esR spR) :
    LeComp (fun rL rR => rL.1.2.abort = true ∨
        (rL.1.1 = rR.1.1 ∧ SSDF Δcka tL par t rL.1.2 rL.2 rR.1.2 rR.2 ∧
          (esR.g.win = false → rR.1.2.g.win = true → (dfCfg : Config M).injectFull arg.2.2.1.1 = true)))
      ((simulateQ pIm ((deliverForgeE (hkM t) (2 + Δcka) qep dfCfg arg).run esL)).run spL)
      ((simulateQ pIm ((deliverForgeE (hkM (t + 1)) (2 + Δcka) qep dfCfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c, c'⟩; unfold deliverForgeE; dsimp only
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq, eraseSt_comp hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun h0 h1 => by rw [h0] at h1; cases h1⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esR.g.inTransit P.other c with
    | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun h0 h1 => by rw [h0] at h1; cases h1⟩)
    | some r =>
      rw [eraseSt_inTransit hsync.g_eq]
      by_cases hrej : ((esR.g.inTransit P.other c').isSome || esR.g.comp.contains r.pos || (c.1 != c'.1)) = true
      · run_simp [hrej]; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun h0 h1 => by rw [h0] at h1; cases h1⟩)
      · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
        exact leComp_vRecv_injPost_main_gen dfHSpec dfCfg P c'
          (fun t' => (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true) hsync rfl ⟨rfl, rfl⟩ fun _ _ _ _ _ =>
            ⟨by dsimp [postVRecvMainCont]; split_ifs <;> rfl, by dsimp [postVRecvMainCont]; split_ifs <;> rfl⟩

private theorem leComp_corrEPaperBucket_main_df (t : ℕ) (htLo : healEpoch tL ≤ t) (P : Party)
    {esL esR : EsP'} {spL spR : PRNGGs} (hsync : SSDF Δcka tL par t esL spL esR spR) :
    LeComp (fun rL rR => DMDF t (rL.1.2, none) ∨
        (rL.1.1 = rR.1.1 ∧ SSDF Δcka tL par t rL.1.2 rL.2 rR.1.2 rR.2 ∧ (esR.g.win = false → rR.1.2.g.win = false)))
      ((simulateQ pIm ((corrEPaperBucket (hkM t) P).run esL)).run spL)
      ((simulateQ pIm ((corrEPaperBucket (hkM (t + 1)) P).run esR)).run spR) := by
  let setLc (s : PBSt) (e : ℕ) : PBSt := if s.lc.isNone then { s with lc := some e } else s
  have hrev_eq (m : ℕ) (ctx : Ctx') (vp : VP') (h : PBSt) :
      ((hkM m).reveal ctx P vp).run h = (revealMainGen opsDF setLc tL ctx vp).run h := by
    have hres : resolveCorrRoot h vp.tcur vp.root = resolveCorrRootGen opsDF h vp.tcur vp.root := by
      cases vp.root <;> [cases h.corrRoot <;> rfl; rfl]
    have hpl : Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL ctx = postLeak tL ctx := rfl
    dsimp only [hkMain, hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen, revealMainGen]
    run_simp; rw [← hres, hpl]
    cases resolveCorrRoot h vp.tcur vp.root with
    | some σ =>
      dsimp only [dfStOps, setLc]; rcases h with ⟨hc, hft, hcr, hlc⟩
      cases hcr <;> cases hlc <;>
        by_cases hpl0 : postLeak tL ctx = true <;> by_cases hlt : vp.tcur < healEpoch tL <;>
        simp [hpl0, hlt, StateT.run_bind, StateT.run_modify, StateT.run_pure, map_eq_bind_pure_comp]
    | none =>
      dsimp only [dfStOps, setLc]
      by_cases hc : (!postLeak tL ctx && h.corrRoot.isNone && !decide (vp.tcur < healEpoch tL) &&
          (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) = true
      · simp only [hc, ↓reduceIte, liftPBucket, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc]
        congr 1; funext o; cases o
        · rfl
        · rcases h with ⟨_, _, _, hlc⟩; cases hlc <;> simp [StateT.run_bind, StateT.run_modify]
      · simp [hc]
  have hcorr_eq (m : ℕ) (es : EsP') :
      (corrEPaperBucket (hkM m) P).run es = (corrRawMainGen opsDF setLc GameState.corrAllowedPaper tL P).run es := by
    unfold corrEPaperBucket corrRawMainGen; run_simp; split_ifs
    · rfl
    · simp only [StateT.run_bind, run_liftH, hrev_eq, pure_bind, bind_assoc]
      congr 1; funext ⟨o, _⟩; cases o <;> simp [abortE, StateT.run_modify]
  rw [hcorr_eq t esL, hcorr_eq (t + 1) esR]
  refine leComp_corrRaw_main_gen opsDF setLc
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h e => by dsimp only [setLc, dfStOps]; split_ifs <;> rfl)
    (fun h e => by dsimp only [setLc, dfStOps]; split_ifs <;> rfl)
    (fun hL hR e hlc => by dsimp only [setLc, dfStOps] at hlc ⊢; rw [show hL.lc.isNone = hR.lc.isNone by rw [hlc]]; split_ifs <;> [rfl; exact hlc])
    inBD (fun h => h.lc = none) false GameState.corrAllowedPaper
    (fun hg Q => eraseSt_corrAllowedPaper hg Q) prng Δcka t tL htLo (fun es => DMDF t (es, none))
    (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inr (Or.inl h))) P hsync ?_ ?_
  · intro l htL_l _ hwinR0 hm hlt_l2 hlt_max; subst htL_l
    have hwinL0 : esL.g.win = false := (eraseSt_win hsync.g_eq).trans hwinR0
    have hmax_le_l2 : max (esR.g.epoch .A) (esR.g.epoch .B) ≤ l + 2 := by
      have ho := hsync.epoch_le P.other; rw [Party.other_other] at ho
      cases P <;> simp [Party.other] at hlt_l2 ho ⊢ <;> bound_solve
    refine Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨hwinL0, rfl⟩, max (esR.g.epoch .A) (esR.g.epoch .B), ?_,
      by simp [ltOpt]; bound_solve, fun tWin hadm => by simp [lastLeakGuessAdmissible, healedBy] at hadm; bound_solve⟩))
    dsimp only [GameState.afterCorr, GameState.leak]
    have hpl0 : postLeak (some l) esL.g = false := (eraseSt_postLeak (tL := some l) hsync.g_eq).trans hm.pl_false
    unfold postLeak at hpl0; rw [eraseSt_epoch hsync.g_eq]
    cases hcur : esL.g.tL with
    | none => simp [maxOpt]
    | some cur =>
      rw [hcur] at hpl0; simp [ltOpt] at hpl0
      simp [maxOpt, show max cur (max (esR.g.epoch .A) (esR.g.epoch .B)) = max (esR.g.epoch .A) (esR.g.epoch .B) by bound_solve]
  · intro hallow hwinR0 hm hge_tH hlt_other
    have hle_o1 := hsync.epoch_le P.other; rw [Party.other_other] at hle_o1
    have heq_other : esR.g.epoch P.other = esR.g.epoch P + 1 := by bound_solve
    have heMax_eq : max (esR.g.epoch .A) (esR.g.epoch .B) = esR.g.epoch P + 1 := by
      cases P <;> simp [Party.other] at heq_other ⊢ <;> bound_solve
    have hne_max : (esR.g.epoch P == max (esR.g.epoch .A) (esR.g.epoch .B)) = false := by
      rw [heMax_eq]; simp only [beq_eq_false_iff_ne, ne_eq]; bound_solve
    have hvp := hsync.vp_base P
    have hplL_f := (eraseSt_postLeak (tL := tL) hsync.g_eq).trans hm.pl_false
    have hlt_f := decide_eq_false (Nat.not_lt.mpr hge_tH)
    have hlcL_none : esL.h.lc = none := hm.extra_pre
    have hlcR_none : esR.h.lc = none := hsync.extra_eq.symm.trans hm.extra_pre
    unfold corrRawMainGen revealMainGen
    run_simp [hsync.abortL, hsync.abortR, (eraseSt_win hsync.g_eq).trans hwinR0, hwinR0,
      (eraseSt_corrAllowedPaper hsync.g_eq P).trans hallow, hallow,
      Bool.false_or, Bool.not_true, Bool.or_self, run_liftH, hvp.tcur_L, hvp.tcur_R, eraseSt_epoch hsync.g_eq,
      show Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL esL.g = false from hplL_f,
      show Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL esR.g = false from hm.pl_false,
      resolveCorrRootGen_of_none _ hm.corrRootL, resolveCorrRootGen_of_none _ hm.corrRootR,
      hm.corrRootL, hm.corrRootR, Option.isNone_none, hlt_f, Bool.not_false, Bool.and_self]
    rcases hm.vp_root P with ⟨_, _⟩ | ⟨_, _, hrL, _⟩ | ⟨_, ⟨_, hrL, _⟩, _⟩ | ⟨_, σ, hrL, hrR⟩
    · bound_solve
    · run_simp [hrL, hne_max, Bool.and_false, abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
    · run_simp [hrL, dfStOps, setLc, hlcL_none, Option.isNone_none, map_eq_bind_pure_comp, Function.comp_apply]
      exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inr (Or.inl ⟨esR.g.epoch P, rfl, by bound_solve⟩))
    · obtain ⟨σO, hrOL, hrOR⟩ : ∃ σO, (esL.g.st P.other).root = some σO ∧ (esR.g.st P.other).root = some σO := by
        rcases hm.vp_root P.other with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, h1⟩ <;> first | exact h1 | bound_solve
      have hpl_ac := postLeak_afterCorr_of_ge_healEpoch (P := P) hge_tH
      have hreal_eq : realParty (esL.g.st P) (esL.g.st P).γ σ (esL.g.st P).vS (esL.g.st P).vR =
          realParty (esR.g.st P) (esR.g.st P).γ σ (esR.g.st P).vS (esR.g.st P).vR := by
        dsimp only [realParty]; rw [hvp.id_L, hvp.id_R, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_L, hvp.tcur_R, hvp.vS_eq, funext hvp.vR_eq]
      run_simp [hrL, hrR, dfStOps, setLc, hlcL_none, hlcR_none, Option.isNone_none, hsync.abortL, hsync.abortR,
        map_eq_bind_pure_comp, Function.comp_apply]
      refine LeComp.pure (Or.inr ⟨congrArg some hreal_eq,
        hsync.mk_afterCorr P rfl rfl rfl hpl_ac (.allResolved ⟨hpl_ac, fun Q => ?_, fun e' he' => ?_⟩), fun _ => hwinR0⟩)
      · dsimp only [GameState.afterCorr, GameState.leak]
        by_cases hQ : Q = P
        · subst Q; exact ⟨σ, by simp [resolveCorrRootGen, hrL], by simp [resolveCorrRootGen, hrR]⟩
        · rw [party_eq_other_of_ne_main hQ]; exact ⟨σO, by simp [resolveCorrRootGen, hrOL], by simp [resolveCorrRootGen, hrOR]⟩
      · dsimp only [GameState.afterCorr, GameState.leak] at he' ⊢
        have hm_e : min (esR.g.epoch .A) (esR.g.epoch .B) = esR.g.epoch P := by
          cases P <;> simp [Party.other] at heq_other ⊢ <;> bound_solve
        rw [hm_e] at he'
        rcases hm.cache_rel e' with hnone | ⟨Tc, rLc, rRc, k, hcL, hcR, hrc⟩
        · exact Or.inl hnone
        · rcases hrc with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, σc, h1, h2⟩ <;>
            first | bound_solve | exact Or.inr ⟨Tc, rLc, rRc, k, σc, hcL, hcR, by simp [resolveCorrRootGen, h1], by simp [resolveCorrRootGen, h2]⟩

private theorem leComp_stepPMainDF (t : ℕ) (htLo : healEpoch tL ≤ t) (q : (SMSpDF).Domain)
    {stL stR : BSt'} {spL spR : PRNGGs} (hsf : SMDF t stL spL stR spR) :
    LeComp (StepRelMainDF Δcka tL par t)
      ((simulateQ pIm ((iPM t q).run stL)).run spL) ((simulateQ pIm ((iPM (t + 1) q).run stR)).run spR) := by
  rcases stL with ⟨esL, winEpL⟩; rcases stR with ⟨esR, winEpR⟩
  rcases hsf with ⟨hwinEp_eq, hwin_inv, hsync⟩; dsimp only at hwinEp_eq hsync; subst hwinEp_eq
  have hwas_eq := eraseSt_win hsync.g_eq
  by_cases hwin0 : esR.g.win = true
  · exact leComp_implEDFPaperBucketMode_of_win prng _ _ _ _ _ _ true (fun _ _ => false) q (hwas_eq.trans hwin0) hwin0
      fun _ => Or.inr ⟨rfl, rfl, hwin_inv, hsync⟩
  · have hwinR0 := Bool.eq_false_iff.mpr hwin0; have hwinL0 : esL.g.win = false := hwas_eq.trans hwinR0
    have hnone0 : winEpL = none :=
      hwin_inv.elim (fun ⟨_, hn⟩ => hn) (fun ⟨hw, _⟩ => by dsimp only at hw; rw [hwinL0] at hw; cases hw)
    subst hnone0
    have hsf_f : SMDF t (esL, none) spL (esR, none) spR := ⟨rfl, Or.inl ⟨hwinL0, rfl⟩, hsync⟩
    have hlift : ∀ {α : Type} {cL cR : ProbComp ((α × EsP') × PRNGGs)} {f : Option ℕ}
        {P : (α × EsP') × PRNGGs → (α × EsP') × PRNGGs → Prop},
        (∀ rL rR, P rL rR → DMDF t (rL.1.2, none) ∨
          (rL.1.1 = rR.1.1 ∧ SSDF Δcka tL par t rL.1.2 rL.2 rR.1.2 rR.2 ∧
            (rR.1.2.g.win = true → ∃ tWin, f = some tWin ∧ lastLeakGuessAdmissible (3 + Δcka) tL tWin = true))) →
        LeComp P cL cR →
        LeComp (StepRelMainDF Δcka tL par t)
          (cL >>= fun r => pure ((r.1.1, r.1.2, if r.1.2.g.win then f else none), r.2))
          (cR >>= fun r => pure ((r.1.1, r.1.2, if r.1.2.g.win then f else none), r.2)) := fun himp h =>
      h.bind fun ⟨⟨_, esL'⟩, _⟩ ⟨⟨_, esR'⟩, _⟩ hrel => by
        rcases himp _ _ hrel with hdoom | ⟨hres, hsync', hwa⟩
        · refine LeComp.pure (Or.inl ?_)
          rcases hdoom with h1 | h2 | h3 | ⟨⟨hw', _⟩ | ⟨_, _, hne, _⟩, hle4⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · dsimp only at hw'; exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨hw', by simp [hw']⟩, hle4⟩))
          · cases hne
        · dsimp only at hres hsync' hwa; have hwe := eraseSt_win hsync'.g_eq
          by_cases hwR' : esR'.g.win = true
          · obtain ⟨tWin, rfl, hadm⟩ := hwa hwR'; have hwL' := hwe.trans hwR'
            dsimp only; simp only [hwL', hwR', ↓reduceIte]
            exact LeComp.pure (Or.inr ⟨hres, rfl, Or.inr ⟨hwL', tWin, rfl, hadm⟩, hsync'⟩)
          · have hwR'_f := Bool.eq_false_iff.mpr hwR'; have hwL'_f := hwe.trans hwR'_f
            dsimp only; simp only [hwL'_f, hwR'_f, Bool.false_eq_true, ↓reduceIte]
            exact LeComp.pure (Or.inr ⟨hres, rfl, Or.inl ⟨hwL'_f, rfl⟩, hsync'⟩)
    unfold implPMain implEDFPaperBucket withWinEpDF
    run_simp [StateT.run_mk, hwinL0, hwinR0, Bool.not_false, Bool.true_and]
    rcases q with s | (((((arg | arg) | arg) | arg) | P) | df)
    · simp [implEDFPaperBucketRaw, coinsE, pImpl, StateT.run_lift, simulateQ_bind,
        simulateQ_query, map_eq_bind_pure_comp, bind_assoc, hwinL0, hwinR0]
      exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsf_f⟩)
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply]; rw [transmitEBucket_eq_raw, transmitEBucket_eq_raw]
      exact hlift (fun _ _ h => h.imp Or.inl fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hw => by rw [h3 hwinR0] at hw; cases hw⟩)
        (leComp_transmitRaw_main_gen dfHSpec htLo arg hsync)
    · run_simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket, hwinL0, hwinR0]
      exact LeComp.pure (Or.inr ⟨rfl, hsf_f⟩)
    · exact hlift (fun _ _ h => h.imp Or.inl fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hw => by rw [h3 rfl hwinR0] at hw; cases hw⟩)
        (leComp_deliverE_main_gen dfHSpec dfCfg arg hsync)
    · exact hlift (fun _ _ h => h.imp Or.inl fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hw => ⟨_, rfl, ((Bool.and_eq_true _ _).mp (h3 hwinR0 hw)).1⟩⟩)
        (leComp_injectE_main_gen dfHSpec dfCfg arg hsync)
    · exact hlift (fun _ _ h => h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hw => by rw [h3 hwinR0] at hw; cases hw⟩)
        (leComp_corrEPaperBucket_main_df t htLo P hsync)
    · exact hlift (fun _ _ h => h.imp Or.inl fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hw => ⟨_, rfl, ((Bool.and_eq_true _ _).mp (h3 hwinR0 hw)).1⟩⟩)
        (leComp_deliverForgeE_main_df t df hsync)

private theorem stepPMainDF_doomed (m t : ℕ) (q : (SMSpDF).Domain)
    (st : BSt') (sp : PRNGGs) (hd : DMDF t st) :
    ∀ r ∈ support ((simulateQ pIm ((iPM m q).run st)).run sp), DMDF t r.1.2 := by
  intro r hr; rcases st with ⟨es, winEp⟩
  by_cases haw : es.abort = true ∨ es.g.win = true
  · rw [stepMain_state_eq_of_abort_or_win m q (es, winEp) sp haw r hr]; exact hd
  · have hab_f : es.abort = false := by cases h : es.abort <;> simp_all
    have hwin_f : es.g.win = false := by cases h : es.g.win <;> simp_all
    unfold implPMain implEDFPaperBucket withWinEpDF at hr
    supp_simp [StateT.run_mk, hwin_f, Bool.not_false, Bool.true_and] at hr
    rcases hr with ⟨⟨⟨_, es'⟩, _⟩, hr0, hr_end⟩; supp_simp at hr_end; subst hr_end
    have hpres (hwin_ok : es'.g.win = false ∨ ∃ tWin,
          dfQueryTargetEpoch (fun c : Header T × E => c.1.1) q = some tWin ∧ lastLeakGuessAdmissible (3 + Δcka) tL tWin = true)
        (hsub_c : es.g.corrs ⊆ es'.g.corrs) (hsub_l : es.g.leaks ⊆ es'.g.leaks)
        (hlc_p : ∀ e0, es.h.lc = some e0 → es'.h.lc = some e0) :
        DMDF t (es', if es'.g.win then dfQueryTargetEpoch (fun c => c.1.1) q else winEp) := by
      rcases hd with hab0 | ⟨e0, hlc0, hlt0⟩ | hcorrs0 | ⟨hwinInv0, l, hl_mem, hlt, hlt_win⟩
      · dsimp only at hab0; rw [hab_f] at hab0; cases hab0
      · exact Or.inr (Or.inl ⟨e0, hlc_p e0 hlc0, hlt0⟩)
      · exact Or.inr (Or.inr (Or.inl fun P => let ⟨e, hm, hl⟩ := hcorrs0 P; ⟨e, hsub_c hm, hl⟩))
      · have hwn : winEp = none := hwinInv0.elim (fun ⟨_, hn⟩ => hn) (fun ⟨ht, _⟩ => by dsimp only at ht; rw [hwin_f] at ht; cases ht)
        subst hwn; refine Or.inr (Or.inr (Or.inr ⟨?_, l, hsub_l hl_mem, hlt, hlt_win⟩))
        by_cases hw' : es'.g.win = true
        · rcases hwin_ok with hwf | ⟨tWin, htg, hadm3⟩
          · rw [hw'] at hwf; cases hwf
          · simp only [hw', ↓reduceIte]; exact Or.inr ⟨hw', tWin, htg, hadm3⟩
        · have hwf := Bool.eq_false_iff.mpr hw'; simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact Or.inl ⟨hwf, rfl⟩
    let hrc := List.Subset.refl es.g.corrs; let hrl := List.Subset.refl es.g.leaks
    rcases stepMain_raw_cases m q es sp hab_f hwin_f hr0 with
      heq | hab' | ⟨_, _, _, s₁, _, _, _, hep, heq, hlc1, _, _, _⟩ |
      ⟨_, _, _, _, heq, _, _, _⟩ | ⟨tWin, heq, htg, hinj⟩ | ⟨_, _, heq, hlc1⟩
    · dsimp only at heq; subst heq; exact hpres (Or.inl hwin_f) hrc hrl fun _ h => h
    · exact Or.inl hab'
    · dsimp only at heq; subst heq
      have hsub : es.g.corrs ⊆ s₁.corrs ∧ es.g.leaks ⊆ s₁.leaks := by
        rcases epMgmt_some_cases hep with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩ <;>
          first | exact ⟨hrc, hrl⟩ | exact ⟨hrc, List.subset_cons_of_subset _ hrl⟩
      exact hpres (Or.inl (by dsimp [GameState.record]; rw [(epMgmt_win_st_trans_epoch hep).1, hwin_f]))
        hsub.1 hsub.2 (fun e0 hlc0 => by rw [hlc1, hlc0]; simp)
    · dsimp only at heq; subst heq
      exact hpres (Or.inl (by dsimp [GameState.accept, GameState.delete]; exact hwin_f)) hrc hrl fun _ h => h
    · dsimp only at heq; subst heq
      exact hpres (Or.inr ⟨tWin, htg, ((Bool.and_eq_true _ _).mp (show inStage2Bucket Δcka tL par tWin = true from hinj)).1⟩) hrc hrl fun _ h => h
    · dsimp only at heq; subst heq
      exact hpres (Or.inl (by dsimp [GameState.afterCorr, GameState.leak]; exact hwin_f))
        (List.subset_cons_of_subset _ hrc) (List.subset_cons_of_subset _ hrl) (fun e0 hlc0 => by rw [hlc1, hlc0]; simp)

private theorem leComp_with_support {α β : Type} {R : α → β → Prop}
    {m1 : ProbComp α} {m2 : ProbComp β} (h : LeComp R m1 m2) :
    LeComp (fun a b => a ∈ support m1 ∧ b ∈ support m2 ∧ R a b) m1 m2 := by
  classical
  intro F₁ F₂ hF
  let F₁' : α → ProbComp Bool := fun a => if a ∈ support m1 then F₁ a else pure false
  let F₂' : β → ProbComp Bool := fun b => if b ∈ support m2 then F₂ b else pure true
  rw [evalDist_bind_congr_true m1 F₁ F₁' (fun a ha => by simp only [F₁', ha, ↓reduceIte]),
      evalDist_bind_congr_true m2 F₂ F₂' (fun b hb => by simp only [F₂', hb, ↓reduceIte])]
  refine h F₁' F₂' fun a b hr => ?_; dsimp only [F₁', F₂']
  by_cases ha : a ∈ support m1
  · by_cases hb : b ∈ support m2
    · simp only [ha, hb, ↓reduceIte]; exact hF a b ⟨ha, hb, hr⟩
    · simp only [ha, hb, ↓reduceIte]; simp [MeasureTheory.prob_le_one]
  · simp [ha]

private theorem df_prng_step_init_le [SampleableType KC] (lam : I) (t : ℕ) (htLo : healEpoch tL ≤ t)
    (hk : ℕ → Hooks (PRFPRNG.spec Sig I K) PBSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (isMain : Bool) (isHon : PBSt → Header T → Bool) (outL outR : BSt' → Bool)
    (Doom : BSt' → Prop) (Sync : BSt' → PRNGGs → BSt' → PRNGGs → Prop)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hDoom_out : ∀ st, Doom st → outL st = false)
    (hDoom_step : ∀ q st sp, Doom st → ∀ r ∈ support ((simulateQ pIm ((implEDFPaperBucketMode (hk t) (2 + Δcka) qep fs.maxSkip dfCfg isMain isHon q).run st)).run sp), Doom r.1.2)
    (hSync_out : ∀ stL spL stR spR, Sync stL spL stR spR → outL stL = outR stR)
    (hStep : ∀ q stL spL stR spR, Sync stL spL stR spR →
      LeComp (fun rL rR => Doom rL.1.2 ∨ (rL.1.1 = rR.1.1 ∧ Sync rL.1.2 rL.2 rR.1.2 rR.2))
        ((simulateQ pIm ((implEDFPaperBucketMode (hk t) (2 + Δcka) qep fs.maxSkip dfCfg isMain isHon q).run stL)).run spL)
        ((simulateQ pIm ((implEDFPaperBucketMode (hk (t + 1)) (2 + Δcka) qep fs.maxSkip dfCfg isMain isHon q).run stR)).run spR))
    (hInit : ∀ {kc : KC} {rL0 rR0 : Option Sig} {kVal : K} {hL0 hR0 : PBSt} {spL0 spR0 : PRNGGs},
      hL0.lc = none → hR0.lc = none →
      RelStepRootOpt (healEpoch tL) t (spPinStepGen inBD t 0 spR0.σ) 0 rL0 rR0 →
      hL0.cache = (fun _ => none) → hR0.cache = (fun _ => none) → hL0.corrRoot = none → hR0.corrRoot = none →
      (∀ t0, t0 ≠ t → hL0.fTable t0 = hR0.fTable t0) → spL0.table = hR0.fTable t →
      spL0.b = true → spR0.b = false → (0 < t → spL0.σ = spR0.σ) → spR0.prf = false → spR0.prng = false →
      (healEpoch tL ≤ 0 → spR0.corr = false) →
      let mkS (r0 : Option Sig) (h0 : PBSt) : BSt' :=
        ({ g := { st := fun P => match P with
            | .A => (mkParties (cka.initA kc) (cka.initB kc) r0 (fs.initSender kVal) (fs.initReceiver kVal)).1
            | .B => (mkParties (cka.initA kc) (cka.initB kc) r0 (fs.initSender kVal) (fs.initReceiver kVal)).2, b := false }, h := h0 }, none)
      Sync (mkS rL0 hL0) spL0 (mkS rR0 hR0) spR0) :
    𝒟[PRFPRNG.branch prng true (show PRFPRNG.AdversaryComp Sig I K Bool from do
        let r ← engRunDFPaperBucketMode (hk t) (2 + Δcka) qep fs.maxSkip dfCfg isMain isHon
          (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t) {} false A
        return match r with | none => false | some (_, st) => outL st)] {true} ≤
      𝒟[PRFPRNG.branch prng false (show PRFPRNG.AdversaryComp Sig I K Bool from do
        let r ← engRunDFPaperBucketMode (hk (t + 1)) (2 + Δcka) qep fs.maxSkip dfCfg isMain isHon
          (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par (t + 1)) {} false A
        return match r with | none => false | some (_, st) => outR st)] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRNGGs ProbComp) + prng.oracleImpl = pIm := rfl
  unfold PRFPRNG.branch engRunDFPaperBucketMode initPRNGBucketHybrid
  run_simp [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, simulateQ_pImpl_run_lift_sampleT]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  refine (leComp_with_support (leComp_rootInitGen_step opsDF inBD prng tL t lam (prng.init kr) {} rfl rfl rfl htLo)) _ _ ?_
  rintro ⟨⟨resL, hL0⟩, spL0⟩ ⟨⟨resR, hR0⟩, spR0⟩ ⟨hmemL, hmemR, hrel0⟩
  have hlcL0 := (support_rootPRNGBucketHybrid_props prng (3 + Δcka) tL par t 0 false lam none {} { σ := prng.init kr, b := true } hmemL).2.1
  have hlcR0 := (support_rootPRNGBucketHybrid_props prng (3 + Δcka) tL par (t + 1) 0 false lam none {} { σ := prng.init kr, b := false } hmemR).2.1
  rcases hrel0 with hnone | ⟨rL0, rR0, kVal, hresL, hresR, hr0, hcL0, hcR0, hcrL0, hcrR0,
      hft0, htab0, hbL0, hbR0, hσ0, _, hprfR0, hprng0, hcorr0⟩
  · dsimp only at hnone; subst hnone; simp
  · dsimp only [dfStOps] at hresL hresR hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0 hbL0 hbR0 hσ0 hprfR0 hprng0 hcorr0
    subst hresL hresR; run_simp [Function.comp_apply]
    refine twoLayer_sync_le pIm _ pIm _ (fun st _ => Doom st) Sync
      (fun q st sp hd r hr => hDoom_step q st sp hd r hr)
      (fun q stL spL stR spR contL contR hS hD hC =>
        hStep q stL spL stR spR hS _ _ fun rL rR hr => by
          rcases hr with hd | ⟨hu, hS'⟩
          · rw [hD rL.1.1 rL.1.2 rL.2 hd]; simp
          · rw [hu]; exact hC rR.1.1 rL.1.2 rL.2 rR.1.2 rR.2 hS')
      A (fun _ st _ => pure (outL st)) (fun _ st _ => pure (outR st))
      (fun _ stL _ hd => by simp [hDoom_out stL hd])
      (fun _ stL spL stR spR hS => by rw [hSync_out stL spL stR spR hS])
      (hInit hlcL0 hlcR0 hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0 hbL0 hbR0 hσ0 hprfR0 hprng0 hcorr0)

private theorem T1_gatedSucc_le [SampleableType KC] (lam : I) (t : ℕ) (htH : healEpoch tL ≤ t) (_ht : t < qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redMainOut cka prng fs Δcka qep tL par lam t (aOutAt (t + 1)) A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (t + 1) A)] {true} :=
  df_prng_step_init_le lam t htH hkM true isHonestHdrPRNGBucket (aOutAt (t + 1)) (aOutAt (t + 1))
    (DMDF t) (SMDF t) A (fun _ hd => authOutBucketPaperAt_eq_false_of_doomedMainDF hd) (stepPMainDF_doomed t t)
    (fun ⟨esL, wL⟩ _ ⟨esR, wR⟩ _ hS => by
      have hw := hS.winEp_eq; dsimp only at hw; subst hw; unfold authOutBucketPaperAt
      rw [show esL.h.lc = esR.h.lc from hS.raw.extra_eq,
        authOutBucketPaper_eq_of_eraseSt (hS.raw.abortL.trans hS.raw.abortR.symm) hS.raw.g_eq wL])
    (fun q _ _ _ _ hS => leComp_stepPMainDF t htH q hS)
    fun hlcL0 hlcR0 hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0 hbL0 hbR0 hσ0 hprfR0 hprng0 hcorr0 =>
      ⟨rfl, Or.inl ⟨rfl, rfl⟩,
        ⟨rfl, rfl, rfl, hlcL0.trans hlcR0.symm,
          fun P => (by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩),
          fun _ _ => (by dsimp only [dfStOps]; rw [hcL0, hcR0]; exact ⟨rfl, rfl⟩),
          fun _ => (by simp), fun _ h => (by simp at h), fun _ h => (by cases h),
          (fun h => by cases h), (fun h => by cases h),
          .pre ⟨rfl, hcrL0, hcrR0, hlcL0, fun P => (by cases P <;> exact hr0),
            fun _ => (by dsimp only [dfStOps]; rw [hcL0, hcR0]; exact Or.inl ⟨rfl, rfl⟩),
            hft0, htab0, hbL0, hbR0, by simpa using hσ0, fun _ => hprfR0, hprng0, fun hle _ => hcorr0 (by simpa using hle)⟩⟩⟩

end T1MainProofs

/-! ### 2c. `ForgedHdr` Adjacent-Epoch Step (`b = true` at `t` ≤ `b = false` at `t + 1`) -/

section ForgedHdrDefs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)

private abbrev implForgedHdr (m : ℕ) :=
  implEDFPaperBucketMode (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par m)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrPRNGBucket

private def SyncForgedHdrDF (stL : BSt') (spL : PRNGGs) (stR : BSt') (spR : PRNGGs) : Prop :=
  SyncStepGen opsDF (inStage2BucketGen (3 + Δcka) tL par) Δcka tL t stL.1 spL stR.1 spR ∧
    stL.2 = stR.2 ∧ (stR.1.g.win = false → stR.2 = none)

end ForgedHdrDefs

section ForgedHdrProofs

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {par : Bool} {t : ℕ}

local notation "hkF" => hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par
local notation "inBD" => inStage2BucketGen (3 + Δcka) tL par
local notation "dfCfg" => bucketAuthCfg Δcka tL par
local notation "pIm" => pImpl prng
local notation "iFH" => implForgedHdr cka prng fs Δcka qep tL par

private theorem dfHooksForgedSpec : HooksForgedSpec opsDF cka prng fs qep tL inBD inBD hkF where
  hinRecv t0 h := ⟨by cases tL with
    | none => simp [healEpoch]
    | some l => simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true, decide_eq_true_eq, healEpoch] at h ⊢; bound_solve, h⟩
  startSend_pl_false _ ctx _ _ _ _ _ _ hpl := by
    have hpl' : postLeak tL ctx = false := hpl
    simp only [hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen,
      hpl', Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]; rfl
  startRecv_eq _ _ _ _ _ _ _ _ := rfl; fsSend_eq _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ := rfl; commit_eq _ _ _ _ _ := rfl; reveal_eq _ _ _ _ := rfl

local notation "dfFSpec" =>
  dfHooksForgedSpec (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL) (par := par)

private theorem leComp_deliverForgeE_step (arg : Party × (Header T × E) × (Header T × E))
    {esL esR : EsP'} {spL spR : PRNGGs} (hsync : SyncStepGen opsDF inBD Δcka tL t esL spL esR spR) :
    LeComp (StepRelRawGen opsDF inBD Δcka tL t)
      ((simulateQ pIm ((deliverForgeE (hkF t) (2 + Δcka) qep dfCfg arg).run esL)).run spL)
      ((simulateQ pIm ((deliverForgeE (hkF (t + 1)) (2 + Δcka) qep dfCfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c, c'⟩; unfold deliverForgeE; run_simp
  have hstay : ∀ u : Option (RecvResult M), LeComp (StepRelRawGen opsDF inBD Δcka tL t)
      (pure ((u, esL), spL)) (pure ((u, esR), spR)) := fun _ => LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq, eraseSt_comp hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact hstay _
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esR.g.inTransit P.other c with
    | none => run_simp; exact hstay _
    | some r =>
      rw [eraseSt_inTransit hsync.g_eq]
      by_cases hrej : ((esR.g.inTransit P.other c').isSome || esR.g.comp.contains r.pos || (c.1 != c'.1)) = true
      · run_simp [hrej]; exact hstay _
      · run_simp [hrej, run_liftH]
        have hhdr_eq : c.1 = c'.1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hrej; exact hrej.2
        have hr_mem := inTransit_mem htr; have hr_ep := hsync.trans_epoch r hr_mem.1
        have hc'_ep_eq : c'.1.1 = r.pos.epoch := by rw [← hhdr_eq, ← hr_mem.2.2, hr_ep.2]
        have hc_hit : c'.1.1 = esR.g.epoch P + 1 → ∀ tn0, c'.1.2 = some tn0 →
            ∃ rR kc, esR.h.cache (esR.g.epoch P + 1) = some (tn0, rR, kc) := fun hnew tn0 htn0 => by
          rw [← hnew, hc'_ep_eq]; exact hsync.trans_cache r hr_mem.1 (by bound_solve) tn0 (by rw [hr_mem.2.2, hhdr_eq]; exact htn0)
        refine (leComp_vRecv_cached_gen opsDF cka prng fs qep tL inBD inBD hkF dfFSpec
          (hsync.vp_rel P) hsync.cache_rel hsync.corrRoot_L hsync.corrRoot_R hc_hit).bind ?_
        rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
          (⟨hL_n, hR_n, hhL1, hhR1, hspL1, hspR1⟩ |
            ⟨vpL', vpR', i', m', hL_s, hR_s, htle, hns, hvp', hhL1, hhR1, hspL1, hspR1, hcur_le⟩)
        · dsimp only at hL_n hR_n hhL1 hhR1 hspL1 hspR1; subst hL_n hR_n hhL1 hhR1 hspL1 hspR1; run_simp; exact hstay _
        · dsimp only at hL_s hR_s hhL1 hhR1 hspL1 hspR1; subst hL_s hR_s hhL1 hhR1 hspL1 hspR1; run_simp
          by_cases hbad_ep : (decide (qep + 1 < c'.1.1) || (c'.1.1 != r.pos.epoch)) = true
          · run_simp [hbad_ep]; exact hstay _
          · simp only [hbad_ep, Bool.false_eq_true, ↓reduceIte]; rw [eraseSt_trivial hsync.g_eq]
            by_cases htriv : esR.g.trivial (2 + Δcka) ⟨P.other, c'.1.1, i'⟩ = true
            · run_simp [htriv, run_commitE_prngBucket (hkF t) (fun _ _ _ _ => rfl), run_commitE_prngBucket (hkF (t + 1)) (fun _ _ _ _ => rfl)]
              exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_of_vRecv_accept hsync rfl htle hns hvp' hcur_le
                (fun _ => by rw [hc'_ep_eq, ← hr_mem.2.1]; exact hr_ep.1)⟩)
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
              by_cases hfull : (dfCfg : Config M).injectFull c'.1.1 = true
              · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_set_win hsync⟩)
              · run_simp [hfull]; exact hstay _

private theorem leComp_stepForgedHdr (htH : healEpoch tL ≤ t) (q : (SMSpDF).Domain)
    {stL stR : BSt'} {spL spR : PRNGGs} (hsf : SyncForgedHdrDF Δcka tL par t stL spL stR spR) :
    LeComp (fun rL rR => DoomedForgedGen tL rL.1.2 ∨ (rL.1.1 = rR.1.1 ∧ SyncForgedHdrDF Δcka tL par t rL.1.2 rL.2 rR.1.2 rR.2))
      ((simulateQ pIm ((iFH t q).run stL)).run spL) ((simulateQ pIm ((iFH (t + 1) q).run stR)).run spR) := by
  rcases stL with ⟨esL, winEpL⟩; rcases stR with ⟨esR, winEpR⟩
  rcases hsf with ⟨hsync, hwinEp_eq, hwin_imp⟩; dsimp only at hsync hwinEp_eq hwin_imp; subst hwinEp_eq
  have hwas_eq : esL.g.win = esR.g.win := eraseSt_win hsync.g_eq
  by_cases hwin0 : esR.g.win = true
  · exact leComp_implEDFPaperBucketMode_of_win prng _ _ _ _ _ _ _ _ q (hwas_eq.trans hwin0) hwin0
      fun _ => Or.inr ⟨rfl, hsync, rfl, fun hf => by dsimp only at hf; rw [hf] at hwin0; cases hwin0⟩
  · have hwinR0 := Bool.eq_false_iff.mpr hwin0; have hwinL0 : esL.g.win = false := hwas_eq.trans hwinR0
    have hnone0 : winEpL = none := hwin_imp hwinR0; subst hnone0
    have hraw : LeComp (StepRelRawGen opsDF inBD Δcka tL t)
        ((simulateQ pIm ((implEDFPaperBucketRaw (hkF t) (2 + Δcka) qep fs.maxSkip dfCfg q).run esL)).run spL)
        ((simulateQ pIm ((implEDFPaperBucketRaw (hkF (t + 1)) (2 + Δcka) qep fs.maxSkip dfCfg q).run esR)).run spR) := by
      rcases q with s | (((((⟨P, m, rc⟩ | arg) | arg) | arg) | P) | df)
      · simp [implEDFPaperBucketRaw, coinsE, pImpl, StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
        exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply]; rw [transmitEBucket_eq_raw, transmitEBucket_eq_raw]
        exact leComp_transmitRaw_gen opsDF cka prng fs Δcka qep tL inBD inBD hkF dfFSpec t htH (P, m, rc) hsync
      · run_simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · exact leComp_deliverE_gen opsDF cka prng fs Δcka qep tL inBD inBD hkF dfFSpec t _ rfl arg hsync
      · exact leComp_injectE_gen opsDF cka prng fs Δcka qep tL inBD inBD hkF dfFSpec t _ arg hsync
      · exact leComp_corrRaw_gen opsDF cka prng fs Δcka qep tL inBD inBD hkF dfFSpec
          GameState.corrAllowedPaper (fun _ _ Q h => eraseSt_corrAllowedPaper h Q) t htH P hsync
      · exact leComp_deliverForgeE_step df hsync
    unfold implForgedHdr implEDFPaperBucketMode withWinEpDFMode
    run_simp [StateT.run_mk, hwinL0, hwinR0, Bool.not_false, Bool.true_and]
    refine hraw.bind fun ⟨⟨resL, esL'⟩, spL'⟩ ⟨⟨resR, esR'⟩, spR'⟩ h => ?_
    rcases h with (hab | ⟨hwin'_f, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩) | ⟨hres, hsync'⟩
    · exact LeComp.pure (Or.inl (Or.inl hab))
    · dsimp only at hwin'_f hvp_inv htr_inv hcur hmem; simp only [hwin'_f, Bool.false_eq_true, ↓reduceIte]
      exact LeComp.pure (Or.inl (Or.inr (Or.inr (Or.inr ⟨hwin'_f, rfl, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩))))
    · dsimp only at hres hsync'
      refine LeComp.pure (Or.inr ⟨hres, hsync', ?_, fun hf => by dsimp only at hf ⊢; simp [hf]⟩)
      dsimp only; rw [eraseSt_win hsync'.g_eq]
      by_cases hw' : esR'.g.win = true
      · simp only [hw', ↓reduceIte]
        rcases q with s | (((((arg | arg) | arg) | ⟨P, c⟩) | P) | df) <;> try rfl
        dsimp only
        have htcur_eq := (hsync.vp_rel P).tcur_L.trans (hsync.vp_rel P).tcur_R.symm
        have hhon_eq : isHonestHdrPRNGBucket esL.h c.1 = isHonestHdrPRNGBucket esR.h c.1 :=
          isHonestHdrGen_eq_of_relCacheStepOpt opsDF c.1 (hsync.cache_rel c.1.1)
        simp only [htcur_eq, hhon_eq]
      · simp [hw']

private theorem stepForgedHdr_doomed (q : (SMSpDF).Domain) (st : BSt') (sp : PRNGGs) (hd : DoomedForgedGen tL st) :
    ∀ r ∈ support ((simulateQ pIm ((iFH t q).run st)).run sp), DoomedForgedGen tL r.1.2 := by
  intro r hr; rcases st with ⟨es, winEp⟩
  have hstay : es.abort = true ∨ es.g.win = true → r.1.2 = (es, winEp) := fun h =>
    implEDFPaperBucketMode_state_eq_of_abort_or_win prng _ _ _ _ _ _ _ q (es, winEp) sp h r hr
  rcases hd with hab | ⟨hwin, hnone⟩ | ⟨hwin, tWin, cur, hsome, hmem, hlt, hcur_lt⟩ | ⟨hwin, hnone, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩
  · rw [hstay (Or.inl hab)]; exact Or.inl hab
  · rw [hstay (Or.inr hwin)]; exact Or.inr (Or.inl ⟨hwin, hnone⟩)
  · rw [hstay (Or.inr hwin)]; exact Or.inr (Or.inr (Or.inl ⟨hwin, tWin, cur, hsome, hmem, hlt, hcur_lt⟩))
  · dsimp only at hwin hnone hvp_inv htr_inv hcur hmem; subst hnone
    by_cases hab : es.abort = true
    · rw [hstay (Or.inl hab)]; exact Or.inl hab
    · have hab_f := Bool.eq_false_iff.mpr hab
      have hsame : ∀ es1 : EsP', ∀ {w' : Option ℕ}, es1.g = es.g → DoomedForgedGen tL (es1, if es1.g.win = true then w' else none) :=
        fun es1 _ hg1 => by
          rw [hg1]; simp only [hwin, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inr ⟨by rwa [hg1], rfl, by rwa [hg1], by rwa [hg1], cur, by rwa [hg1], by rwa [hg1], hlt⟩))
      unfold implForgedHdr implEDFPaperBucketMode withWinEpDFMode at hr
      supp_simp [StateT.run_mk, hwin, Bool.not_false, Bool.true_and] at hr
      rcases hr with ⟨r0, hr0, hr_end⟩; subst hr_end
      rcases q with s | (((((⟨P, m, rc⟩ | arg) | arg) | arg) | P) | ⟨P, c, c'⟩)
      · simp [implEDFPaperBucketRaw, coinsE, pImpl, StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr0
        rcases hr0 with ⟨_, _, rfl⟩; exact hsame es rfl
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply] at hr0; rw [transmitEBucket_eq_raw] at hr0
        simpa only [ite_self] using doomed_transmitRaw_gen prng Δcka qep tL (hkF t) (P, m, rc) hab_f hwin hvp_inv htr_inv hcur hmem hlt hr0
      · supp_simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket] at hr0; subst hr0; exact hsame es rfl
      · simpa only [ite_self] using doomed_deliverE_gen prng fs tL (hkF t) (fun _ _ _ _ => rfl) dfCfg rfl arg hab_f hwin hvp_inv htr_inv hcur hmem hlt hr0
      · exact doomed_injectE_gen prng Δcka qep tL (hkF t) (fun _ _ _ _ => rfl) dfCfg isHonestHdrPRNGBucket arg hab_f hwin hvp_inv htr_inv hcur hmem hlt hr0
      · simpa only [ite_self] using doomed_corrRaw_gen prng tL GameState.corrAllowedPaper (hkF t) P hwin hvp_inv htr_inv hcur hmem hlt hr0
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, deliverForgeE] at hr0
        rw [StateT.run_bind, StateT.run_get, pure_bind] at hr0; simp only [hab_f, hwin, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hr0
        cases htr : es.g.inTransit P.other c with
        | none => supp_simp [htr] at hr0; subst hr0; exact hsame es rfl
        | some rec =>
          simp only [htr] at hr0
          by_cases hrej : ((es.g.inTransit P.other c').isSome || es.g.comp.contains rec.pos || (c.1 != c'.1)) = true
          · supp_simp [hrej] at hr0; subst hr0; exact hsame es rfl
          · simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hr0
            exact doomed_vRecv_inj_gen prng Δcka tL (hkF t) (fun _ _ _ _ => rfl) dfCfg P c'
              (fun t' => (decide (qep + 1 < t') || (t' != rec.pos.epoch)) = true) none
              hwin hvp_inv htr_inv hcur hmem hlt rfl rfl (fun _ _ _ _ => by dsimp; split_ifs <;> rfl)
              (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)) hr0

end ForgedHdrProofs

theorem T1_telescope [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (B : ℕ → PRFPRNG.Adversary Sig I K) (L : ℕ → ℝ≥0∞) (a k : ℕ)
    (hStep : ∀ t, a ≤ t → t < a + k →
      𝒟[PRFPRNG.branch prng true (B t)] {true} ≤ L t + 𝒟[PRFPRNG.branch prng false (B (t + 1))] {true}) :
    𝒟[PRFPRNG.branch prng false (B a)] {true} ≤
      (∑ t ∈ Finset.Ico a (a + k + 1), PRFPRNG.advantage prng (B t)) +
      (∑ t ∈ Finset.Ico a (a + k), L t) +
      𝒟[PRFPRNG.branch prng true (B (a + k))] {true} := by
  have hOne : ∀ t, 𝒟[PRFPRNG.branch prng false (B t)] {true} ≤
      PRFPRNG.advantage prng (B t) + 𝒟[PRFPRNG.branch prng true (B t)] {true} := fun t => by
    rw [PRFPRNG.advantage_eq_boolDist, Measure.boolDist_comm, add_comm (Measure.boolDist _ _)]
    exact Measure.apply_true_le_add_boolDist _ _
  induction k with
  | zero => simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.sum_Ico_succ_top (le_refl a), zero_add]; exact hOne a
  | succ k ih =>
    have hS1 := Finset.sum_Ico_succ_top (f := fun t => PRFPRNG.advantage prng (B t)) (by bound_solve : a ≤ a + k + 1)
    have hS2 := Finset.sum_Ico_succ_top (f := L) (by bound_solve : a ≤ a + k)
    rw [show a + (k + 1) = a + k + 1 by bound_solve, hS1, hS2]
    calc 𝒟[PRFPRNG.branch prng false (B a)] {true}
        ≤ _ := ih fun t h1 h2 => hStep t h1 (by bound_solve)
      _ ≤ _ := add_le_add le_rfl ((hStep (a + k) (by bound_solve) (by bound_solve)).trans (add_le_add le_rfl (hOne (a + k + 1))))
      _ = _ := by ac_rfl

section PublicDFTheorems

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
variable [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
variable (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

theorem T1_step (tL : Option ℕ) (par : Bool) (t : ℕ) (htH : healEpoch tL ≤ t) (ht : t < qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par t A)] {true} ≤
      𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par (some t) A] {true} +
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (t + 1) A)] {true} := by
  refine (T1_branch_out_le_add lam t true _
    (fun st => authOutBucketPaper (2 + Δcka) tL st && decide (st.1.h.lc = some t))
    (authOutBucketPaperAt (2 + Δcka) tL (t + 1)) (fun st h => ?_) A).trans
    (add_le_add (T1_lcSlice_le_local lam t htH ht A) (T1_gatedSucc_le lam t htH ht A))
  rw [T1_gate_split] at h; simpa [Bool.or_eq_true] using h

theorem T1_sum_lcEq_add_none_le (tL : Option ℕ) (par : Bool) (a b : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    (∑ t ∈ Finset.Ico a b, 𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par (some t) A] {true}) +
    𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par none A] {true} ≤
      𝒟[localAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par A] {true} := by
  have hBind : ∀ {α : Type} (p : ProbComp α) (s : Finset ℕ) (G : ℕ → α → ProbComp Bool) (G₀ F : α → ProbComp Bool),
      (∀ a ∈ support p, (∑ t ∈ s, 𝒟[G t a] {true}) + 𝒟[G₀ a] {true} ≤ 𝒟[F a] {true}) →
      (∑ t ∈ s, 𝒟[p >>= G t] {true}) + 𝒟[p >>= G₀] {true} ≤ 𝒟[p >>= F] {true} := by
    intro α p s G G₀ F h
    induction p using OracleComp.inductionOn with
    | pure a => simpa only [pure_bind] using h a (by simp)
    | query_bind t r ih =>
      simp only [bind_assoc, evalDist_bind_of_discrete,
        Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
      rw [← lintegral_finsetSum _ fun _ _ => Measurable.of_discrete,
        ← lintegral_add_left (Finset.measurable_sum _ fun _ _ => Measurable.of_discrete)]
      exact lintegral_mono fun u => ih u fun a ha => h a (by rw [MonadAttach.mem_support_bind]; exact ⟨u, by simp, ha⟩)
  dsimp only [localAuthDFPaperBucketMainLcEq, localAuthDFPaperBucketMain]
  refine hBind _ (Finset.Ico a b) _ _ _ fun r _ => ?_
  rcases r with _ | ⟨_, st⟩
  · simp
  · cases hw : authOutBucketPaper (2 + Δcka) tL st with
    | false => simp [hw]
    | true =>
      cases hlc : st.1.h.lc with
      | none => simp [hw, hlc]
      | some e =>
        by_cases he : e ∈ Finset.Ico a b
        · rw [Finset.sum_eq_single e (fun t _ hne => by simp [hw, hlc, Ne.symm hne]) (fun hnot => False.elim (hnot he))]
          simp [hw, hlc]
        · rw [Finset.sum_eq_zero fun t ht => by simp [hw, hlc, show e ≠ t from fun h => he (h ▸ ht)]]; simp [hw, hlc]

theorem T1_top (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (qep + 1) A)] {true} ≤
      𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par (some (qep + 1)) A] {true} +
      𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par none A] {true} := by
  refine le_trans ?_ le_add_self
  refine T1_main_init_syncTop lam (qep + 1) htH _ _ A fun stP sp stL hwinEp hsync => ?_
  refine simulateQ_pImpl_le_lImpl prng (implPMain cka prng fs Δcka qep tL par (qep + 1))
    (implLMain cka prng fs Δcka qep tL par) (fun st => st.1.abort = true)
    (fun stP sp stL => stP.2 = stL.2 ∧ SyncTopRaw prng Δcka qep tL (qep + 1) stP.1 sp stL.1)
    (authOutBucketPaperAt (2 + Δcka) tL (qep + 1))
    (fun st => authOutBucketPaper (2 + Δcka) tL st && decide (st.1.h.lc = none))
    (fun ⟨esP, wP⟩ hab => by dsimp only at hab; cases wP <;> simp [authOutBucketPaperAt, authOutBucketPaper, authOutBucket, authOut, hab])
    (fun q st sp hab r hr => by rw [stepMain_state_eq_of_abort_or_win (qep + 1) q st sp (Or.inl hab) r hr]; exact hab)
    (fun ⟨esP, wP⟩ _ ⟨esL, wL⟩ ⟨hw, hs⟩ => by
      dsimp only at hw hs; subst hw; unfold authOutBucketPaperAt
      rw [authOutBucketPaper_eq_of_eraseSt (hs.abortP.trans hs.abortL.symm) hs.g_eq wP, hs.lc_eq]
      cases hlc : esL.h.lc with
      | none => simp
      | some e => simp [Nat.not_le.mpr (Nat.lt_succ_of_le (hs.lc_le_qep e hlc))])
    (fun q ⟨esP, wP⟩ sp ⟨esL, wL⟩ ⟨hw, hs⟩ => by
      dsimp only at hw hs; subst hw
      exact leComp_stepMain_top (cka := cka) (fs := fs) (par := par) (qep + 1) htH (fun st => st.1.abort = true) (fun _ h => h) q esP wP sp esL hs
        fun P _ _ _ _ hle => absurd (hs.epoch_le_qep P) (by bound_solve))
    A stP sp stL ⟨hwinEp, hsync⟩

theorem prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) (hInact : isActiveBucketEpoch (3 + Δcka) tL par t0 = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par t0 A) = 0 :=
  prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive_impl cka prng fs lam Δcka qep tL par t0 hInact A

theorem prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero
    (tL : Option ℕ) (par : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (qep + 1) A) = 0 :=
  prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero_impl cka prng fs lam Δcka qep tL par A

theorem prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) (hInact : isActiveBucketEpoch (3 + Δcka) tL par t0 = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par t0 A) = 0 :=
  prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive_impl cka prng fs lam Δcka qep tL par t0 hInact A

theorem prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_le_succ_false
    (tL : Option ℕ) (par : Bool) (t : ℕ) (htLo : healEpoch tL ≤ t) (_htHi : t < qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (t + 1) A)] {true} :=
  df_prng_step_init_le lam t htLo (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par) false isHonestHdrPRNGBucket
    (authOutBucketPaper (2 + Δcka) tL) (authOutBucketPaper (2 + Δcka) tL)
    (DoomedForgedGen tL) (SyncForgedHdrDF Δcka tL par t) A
    (fun _ hD => by unfold authOutBucketPaper authOutBucket authOut; dsimp only; exact authOut_eq_false_of_doomedGen hD)
    stepForgedHdr_doomed
    (fun ⟨esL, wL⟩ _ ⟨esR, wR⟩ _ ⟨hsync, hw, _⟩ => by
      dsimp only at hsync hw; subst hw
      exact authOutBucketPaper_eq_of_eraseSt (hsync.abortL.trans hsync.abortR.symm) hsync.g_eq wL)
    (fun q _ _ _ _ hS => leComp_stepForgedHdr htLo q hS)
    fun _ _ hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0 hbL0 hbR0 hσ0 hprf0 hprng0 hcorr0 =>
      ⟨⟨rfl, rfl, rfl, (fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hr0⟩),
        (fun _ => by dsimp only [dfStOps]; rw [hcL0, hcR0]; exact Or.inl ⟨rfl, rfl⟩),
        (fun _ _ => by dsimp only [dfStOps]; rw [hcL0, hcR0]; exact ⟨rfl, rfl⟩),
        hft0, htab0, hbL0, hbR0, (by simpa using hσ0), (fun _ => hprf0), hprng0, (fun hle _ => hcorr0 (by simpa using hle)),
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => by simp at h),
        (fun _ h => nomatch h), (fun _ => by simp), (fun _ h => by simp at h), hcrL0, hcrR0, rfl⟩, rfl, fun _ => rfl⟩

theorem prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local
    (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (qep + 1) A)] {true} ≤
      𝒟[localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A] {true} :=
  prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local_impl cka prng fs lam Δcka qep tL par htH A

theorem cka_branch_true_redCKAAuthDFPaperBucket_le_sum_prng_add_local
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
        PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketPacked cka prng fs lam Δcka qep tL par t A)) +
      (𝒟[localAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par A] {true} +
        𝒟[localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A] {true}) := by
  set a := healEpoch tL; set k := (qep + 1) - a
  have hak : a + k = qep + 1 := Nat.add_sub_of_le htH
  have hak1 : a + k + 1 = qep + 2 := by bound_solve
  let redM := fun t => redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par t A
  let redF := fun t => redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par t A
  let locEq := fun o => 𝒟[localAuthDFPaperBucketMainLcEq cka prng fs lam Δcka qep tL par o A] {true}
  have hMain : 𝒟[PRFPRNG.branch prng false (redM a)] {true} ≤
      (∑ t ∈ Finset.Ico a (qep + 1), PRFPRNG.advantage prng (redM t)) +
      𝒟[localAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par A] {true} := by
    have hTel := T1_telescope prng redM (fun t => locEq (some t)) a k
      (fun t ht1 ht2 => T1_step cka prng fs lam Δcka qep tL par t ht1 (by bound_solve) A)
    rw [hak1, hak, show qep + 2 = (qep + 1) + 1 by bound_solve, Finset.sum_Ico_succ_top htH,
      prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero, add_zero] at hTel
    have hSumLc : (∑ t ∈ Finset.Ico a (qep + 1), locEq (some t)) + (locEq (some (qep + 1)) + locEq none) ≤
        𝒟[localAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par A] {true} := by
      rw [← add_assoc, ← Finset.sum_Ico_succ_top htH]
      exact T1_sum_lcEq_add_none_le cka prng fs lam Δcka qep tL par a (qep + 2) A
    exact (hTel.trans (add_le_add le_rfl (T1_top cka prng fs lam Δcka qep tL par htH A))).trans
      ((add_assoc _ _ _).le.trans (add_le_add le_rfl hSumLc))
  have hForged : 𝒟[PRFPRNG.branch prng false (redF a)] {true} ≤
      (∑ t ∈ Finset.Ico a (qep + 2), PRFPRNG.advantage prng (redF t)) +
      𝒟[localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A] {true} := by
    have hTel := prng_ico_telescope prng redF a k
      (fun t ht1 ht2 => prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_le_succ_false cka prng fs lam Δcka qep tL par t ht1 (by bound_solve) A)
    rw [hak1, hak] at hTel
    exact hTel.trans (add_le_add le_rfl (prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local cka prng fs lam Δcka qep tL par htH A))
  have hPack := sum_ico_forged_add_main_eq_bucketSlotPacked (by bound_solve : 4 ≤ 3 + Δcka) tL par qep
    (fun t0 => PRFPRNG.advantage prng (redF t0)) (fun t0 => PRFPRNG.advantage prng (redM t0))
    (fun t0 _ hI => prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive cka prng fs lam Δcka qep tL par t0 hI A)
    (fun t0 _ hI => prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive cka prng fs lam Δcka qep tL par t0 hI A)
  have hEq : (∑ t ∈ Finset.Ico a (qep + 2), PRFPRNG.advantage prng (redF t)) +
      (∑ t ∈ Finset.Ico a (qep + 1), PRFPRNG.advantage prng (redM t)) =
      ∑ t ∈ Finset.Ico a (qep + 2), PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketPacked cka prng fs lam Δcka qep tL par t A) :=
    hPack.trans (Finset.sum_congr rfl fun t _ => by unfold redPRNGAuthDFPaperBucketPacked redPRNGAuthDFPaperBucketSplit; split_ifs <;> rfl)
  rw [← hEq]
  calc _ ≤ _ := cka_branch_true_redCKAAuthDFPaperBucket_le_main_add_forgedHdr cka prng fs lam Δcka qep hc tL par A
    _ ≤ _ := add_le_add hMain hForged
    _ = _ := by ac_rfl

end PublicDFTheorems

end ShallowBucketPRNG

end CryptoGames.SM.Construction.DeliverForge

namespace CryptoGames.SM.Construction

open ReductionDsl
open CryptoGames.SM.Engine

section HooksPRNGBucketCDF

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

theorem redPRNGAuthDFBucketHybridProg_makesAtMostQueries
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) (t q : ℕ)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hA : DeliverForge.MakesAtMostQueriesDF A q) :
    (((redPRNGAuthDFBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK)
        L B Δcka qep maxSkip tL par t).eval (fun _ => A) ())).IsQueryBoundP
      (· matches .inr _) (min (2 + 2 * q) (q + 3)) :=
  redPRNGAuthDFBucketHybridProg_makesAtMostQueries_impl L B Δcka qep maxSkip tL par t q A hA

theorem redPRNGAuthDFPaperBucketSplitProg_advantage_vr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (DeliverForge.hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t0))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : DeliverForge.SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((redPRNGAuthDFPaperBucketSplitProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
          (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
          (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
          (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
          (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
          (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
          (sampI := sampI) (sampK := sampK)
          L B Δcka qep fs.maxSkip tL par gMain t0).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng
        (DeliverForge.redPRNGAuthDFPaperBucketSplit cka prng fs lam Δcka qep tL par gMain t0 A) :=
  redPRNGAuthDFPaperBucketSplitProg_advantage_vr_impl
    (prngInit := prngInit) (lam := lam) (sampKR := sampKR) (sampI := sampI)
    cka prng fs L B B_q Δcka qep tL par gMain t0
    hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampK
    hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB

end HooksPRNGBucketCDF

end CryptoGames.SM.Construction
