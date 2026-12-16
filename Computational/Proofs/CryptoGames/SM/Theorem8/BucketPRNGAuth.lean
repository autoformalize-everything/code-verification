/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.GameProofDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aStep
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aSplit
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bMain
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bForgedHdr
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2c
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthEval
import Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK
import Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
import Computational.Proofs.ReductionDsl.Notation
import VCVio.OracleComp.EvalDist.Measure

/-!
# Stage-2 `canon`-Bucket Multi-Epoch PRNG Hybrid and Bucket-Wide FS-AEAD Split (`Critic S2`)

Telescopes the ascending `t`-hybrid PRNG reduction (`t ∈ Finset.Ico (healEpoch tL) (qep + 2)`)
for standard `SM` (`redCKAAuthBucket` → `redPRNGAuthBucketHybrid` → `localAuthBucket{Main,ForgedHdr}Par`)
and proves query/potential (`PotOK`) bounds and the `HooksVRInv` evaluation bridge for
`redPRNGAuthBucketHybridProg` and `redFSAuthMultiBucketProg`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface Env Expr Comp CostedReduction)
open scoped _root_.Computational.Proofs.ReductionDsl.Notation
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme SMScheme)
open _root_.CryptoGames.CKA (CKASamp CKAOp ckaHdrTy ckaHdrCtTy ckaPsTy)
open _root_.CryptoGames.PRFPRNG
  (PRNGTag FSHdrTag prngSig prngOps prngIface fsaeadHeaderAdIface fsHdrRrEnc prngSamplers
   prngSMCodec)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   MakesAtMostQueries admissibleLastLeakGuesses authLosingConditionsAvoided
   healedBy lastLeakGuessAdmissible ltOpt ltOptE maxN orE isSomeE pGet senderOfE validGuessE
   spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks HooksC HooksVRInv ConfigEC Policy
   mkPartiesE realPartyE
   vpTblTy cRecTy cRecMsg hdrCtEqE cSafeChE cGsTy esTy esG esH esAbort esMk esSetG
   cGsSt cGsEpoch cGsIdx cGsTL cGsWin cGsSetWin cGsInitE
   cEpMgmtE cRecordE cCorrAllowedE cAfterCorrE cAuthOKE optNatLit
   vpΓ vpRoot vpVS vpVR vpTcurNat
   vSend vSendC deliverE deliverEC injectE injectEC
   eval_ret)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT
   SchemeAdversary CKAState hooksCKA initCKA scheme
   prngHsTy prngVpTy abortedPartiesE bucketAuthCfgEC)

export Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak hooksCKABucket bucketAuthCfg CKABucketEState implCKABucket
   runCKAAuthBucket PRNGBucketAuthState resolveCorrRoot liftPBucketAuth lookupPRNGBucketAuthF
   rootPRNGBucketAuthHybrid hooksPRNGBucketAuthHybrid initPRNGBucketAuthHybrid
   PRNGBucketAuthEState isHonestHdrPRNGBucket hooksPRNGBucketAuthMain
   hooksPRNGBucketAuthForgedHdr implPRNGBucketAuthGen implPRNGBucketAuth
   runPRNGAuthBucketHybridGen runPRNGAuthBucketHybrid redPRNGAuthBucketHybridMain
   redPRNGAuthBucketHybridForgedHdr redPRNGAuthBucketHybrid LocalBucketAuthState
   lookupLocalBucketAuthF rootLocalBucketAuth hooksLocalBucketAuth hooksLocalBucketAuthMain
   hooksLocalBucketAuthForgedHdr initLocalBucketAuth LocalBucketAuthEState
   isHonestHdrLocalBucket implLocalBucketAuthGen localAuthBucket localAuthBucketMain
   localAuthBucketForgedHdr localAuthBucketPar localAuthBucketMainPar
   localAuthBucketForgedHdrPar pbaTableEntryTy prngBucketAuthHsTy prngBucketAuthEsTy
   prngBucketAuthRedEsTy prngBucketAuthStage2RedEsTy fsaeadMultiBucketIface
   fsMultiBucketCacheEntryTy fsMultiBucketTransEntryTy fsMultiBucketSessBookTy
   fsMultiBucketHsTy fsMultiBucketVpTy fsMultiBucketRedEsTy prngBucketAuthHsEnc
   postLeakBucketE pbaHsCache pbaHsFTbl pbaHsCorrRoot pbaHsEmptyE pbaHsSetCache
   pbaHsSetFTblAt pbaHsSetCorrRoot resolveCorrRootE pbaTableLookupE lookupPRNGBucketAuthFC
   rootPRNGBucketAuthHybridC prngBucketAuthStartSendC prngBucketAuthStartRecvC
   prngBucketAuthFsSendC prngBucketAuthFsRecvC prngBucketAuthCommitC prngBucketAuthRevealC
   hooksPRNGBucketAuthC isHonestHdrPRNGBucketE prngBucketAuthMainStartRecvC
   prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthMainC hooksPRNGBucketAuthForgedHdrC
   initPRNGBucketAuthEStateC redPRNGAuthBucketHybridProg mbHsCache mbHsTableTbl
   mbHsSessionsTbl mbHsBook mbHsLfWin mbHsMk mbHsSetCache mbHsSetTableAt mbHsSetSessionsAt
   mbHsSetBookAt mbHsGetBookAt mbHsSetLfWin mbHsEmptyE lookupMultiBucketFC
   sessionsMemBucketE sessionsIdxOfBucketE sessionsLenBucketE sessionsAppendOneBucketE
   regSessMultiBucketE regSessOptMultiBucketE validGuessBucketParAuthE
   rootFSMultiBucketAuthC fsMultiBucketAuthStartSendC isHonestHdrMultiBucketE
   fsMultiBucketAuthStartRecvC fsTransFindBucketE fsTransFilterBucketE
   fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC fsMultiBucketAuthCommitC
   rangeListBucketC isExtMultiBucketEntryE anyExtMultiBucketVRE unliftMultiBucketEntryE
   unliftMultiBucketVRE fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC
   initFSMultiBucketAuthEStateC redFSAuthMultiBucketProg)

/-! ## 1. Shallow `canon`-Bucket CKA Reduction and Mixture PRNG Telescope -/

section ShallowBucketAuth

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

/-- Stage-2 `canon`-bucket CKA authenticity reduction `redCKAAuthBucket`. -/
@[expose] def redCKAAuthBucket [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    _root_.CryptoGames.CKA.Adversary Γ CCoins T I :=
  show _root_.CryptoGames.CKA.AdversaryComp Γ CCoins T I Bool from do
    match ← runCKAAuthBucket cka prng fs lam Δcka qep tL A with
    | none => return false
    | some (_, es, winEp) =>
      match winEp with
      | none => return false
      | some tWin =>
        return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g)

private theorem prng_mix_ico_telescope
    (μT μF : ℕ → MeasureTheory.Measure Bool) (a k : ℕ)
    (hStep : ∀ t, a ≤ t → t < a + k → μT t {true} ≤ μF (t + 1) {true}) :
    μF a {true} ≤
      (∑ t ∈ Finset.Ico a (a + k + 1), (μT t).boolDist (μF t)) + μT (a + k) {true} := by
  have hOne : ∀ t, μF t {true} ≤ (μT t).boolDist (μF t) + μT t {true} := fun t => by
    rw [MeasureTheory.Measure.boolDist_comm, add_comm (MeasureTheory.Measure.boolDist _ _)]
    exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _
  induction k with
  | zero =>
    rw [Nat.add_zero, Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty,
      zero_add]
    exact hOne a
  | succ k ih =>
    have hNext := (hStep (a + k) (by omega) (by omega)).trans (hOne (a + k + 1))
    have hSum : ∑ t ∈ Finset.Ico a (a + (k + 1) + 1), (μT t).boolDist (μF t) =
        (∑ t ∈ Finset.Ico a (a + k + 1), (μT t).boolDist (μF t)) +
        (μT (a + k + 1)).boolDist (μF (a + k + 1)) := by
      rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    rw [hSum, add_assoc]
    exact (ih fun t ht1 ht2 => hStep t ht1 (by omega)).trans (add_le_add le_rfl hNext)

open _root_.CryptoGames.SM.Construction.AuthL11 (simulateQ_liftM_run) in
private theorem simulateQ_sampleT_run_bucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT St ProbComp)) (st : St) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl)
      (sampleT α)).run st =
    (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  simulateQ_liftM_run impl ($ᵗ α) st

private theorem evalDist_bind_le_add {α : Type} (p : ProbComp α)
    (F G₁ G₂ : α → ProbComp Bool)
    (h : ∀ a, 𝒟[F a] {true} ≤ 𝒟[G₁ a] {true} + 𝒟[G₂ a] {true}) :
    𝒟[p >>= F] {true} ≤ 𝒟[p >>= G₁] {true} + 𝒟[p >>= G₂] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
        Measurable.of_discrete.aemeasurable]
    exact (MeasureTheory.lintegral_mono ih).trans_eq
      (MeasureTheory.lintegral_add_left Measurable.of_discrete _)

private theorem evalDist_bind_two_mul_eq_add {α : Type} (p : ProbComp α)
    (F G₁ G₂ : α → ProbComp Bool)
    (h : ∀ a, 2 * 𝒟[F a] {true} = 𝒟[G₁ a] {true} + 𝒟[G₂ a] {true}) :
    2 * 𝒟[p >>= F] {true} = 𝒟[p >>= G₁] {true} + 𝒟[p >>= G₂] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
        Measurable.of_discrete.aemeasurable]
    rw [← MeasureTheory.lintegral_const_mul 2 Measurable.of_discrete]
    simp_rw [ih]
    exact MeasureTheory.lintegral_add_left Measurable.of_discrete _

private theorem two_mul_branch_redPRNGAuthBucketHybrid
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (b : Bool) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    2 * 𝒟[PRFPRNG.branch prng b
        (redPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL t A)] {true} =
      𝒟[PRFPRNG.branch prng b
          (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL t A)] {true} +
        𝒟[PRFPRNG.branch prng b
          (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL t A)] {true} := by
  have hEq :
      𝒟[PRFPRNG.branch prng b (redPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL t A)] =
        𝒟[($ᵗ Bool : ProbComp Bool) >>= fun fm =>
          if fm then
            PRFPRNG.branch prng b (redPRNGAuthBucketHybridForgedHdr cka prng fs lam Δcka qep tL t A)
          else
            PRFPRNG.branch prng b (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL t A)] := by
    unfold PRFPRNG.branch redPRNGAuthBucketHybrid
    simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind,
      simulateQ_sampleT_run_bucket, map_bind, bind_assoc, pure_bind]
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ Bool)]
    exact evalDist_bind_congr ($ᵗ Bool) _ _ fun fm => by cases fm <;> rfl
  rw [hEq, evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_fintype]
  have hfalse : 𝒟[($ᵗ Bool : ProbComp Bool)] {false} = 1 / 2 := by simp
  have htrue : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp
  rw [Fintype.sum_bool, htrue, hfalse]
  simp only [ite_true, Bool.false_eq_true, ite_false, one_div]
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm 2 (𝒟[_] {true}), mul_assoc,
    mul_comm 2 (𝒟[_] {true}), mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one, mul_one, add_comm]

private theorem localAuthBucketGen_le_par
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hk : Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (onlyNewForged : Bool) :
    let runWith (p : ℕ → EState (VP Γ T Sig SS RS) M (Header T × E)
        (LocalBucketAuthState T Sig K I) → Bool) :=
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl do
        let (vs, h) ← (initLocalBucketAuth cka prng fs lam qep tL).run {}
        match vs with
        | none => return false
        | some (vA, vB) =>
          let g : Ctx Γ T Sig SS RS M E := { st := fun | .A => vA | .B => vB, b := false }
          let (_, es, winEp) ←
            (simulateQ (implLocalBucketAuthGen hk Δcka qep fs.maxSkip tL onlyNewForged) A).run
              ({ g, h }, none)
          match winEp with
          | none => return false
          | some tWin => return p tWin es
    let base : ℕ → EState (VP Γ T Sig SS RS) M (Header T × E)
        (LocalBucketAuthState T Sig K I) → Bool := fun tWin es =>
      !es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g
    𝒟[runWith base] {true} ≤
      𝒟[runWith fun tWin es => base tWin es && (decide (Party.senderOf tWin == .A) == false)] {true} +
      𝒟[runWith fun tWin es => base tWin es && (decide (Party.senderOf tWin == .A) == true)] {true} := by
  intro runWith base
  simp only [runWith, simulateQ_bind]
  refine evalDist_bind_le_add _ _ _ _ fun ⟨vs, h⟩ => ?_
  cases vs with
  | none => simp [simulateQ_pure]
  | some vp =>
    rcases vp with ⟨vA, vB⟩; simp only [simulateQ_bind]
    refine evalDist_bind_le_add _ _ _ _ fun ⟨_, es, winEp⟩ => ?_
    cases winEp with
    | none => simp [simulateQ_pure]
    | some tWin =>
      simp only [simulateQ_pure, base]
      cases (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g) <;>
        cases decide (Party.senderOf tWin == .A) <;> simp

/-- Mixture (`oa : ProbComp α`) telescoped Hop 2 + `(gMain, par)` split: bounds the mixture
`CKA.branch true (redCKAAuthBucket)` win probability by the `Finset.Ico (healEpoch tL) (qep + 2)`
sum of `2 *` mixture `PRFPRNG` `boolDist`s on `redPRNGAuthBucketHybrid` plus the 4 mixture win
probabilities `localAuthBucket{Main,ForgedHdr}Par ... {false,true}`. -/
theorem cka_branch_true_redCKAAuthBucket_mix_le_sum_two_mul_prng_add_par
    {α : Type} [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (oa : ProbComp α)
    (fsFam : α → FSAEADScheme K SS RS (Header T) M E)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + Δcka) (qep + 1))
    (A : α → SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[oa >>= fun o => _root_.CryptoGames.CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthBucket cka prng (fsFam o) lam Δcka qep tL (A o))] {true} ≤
      (∑ t ∈ Finset.Ico (healEpoch tL) (qep + 2),
        2 * (𝒟[oa >>= fun o => PRFPRNG.branch prng true
              (redPRNGAuthBucketHybrid cka prng (fsFam o) lam Δcka qep tL t (A o))].boolDist
          𝒟[oa >>= fun o => PRFPRNG.branch prng false
              (redPRNGAuthBucketHybrid cka prng (fsFam o) lam Δcka qep tL t (A o))])) +
      𝒟[oa >>= fun o => localAuthBucketMainPar cka prng (fsFam o) lam Δcka qep tL false (A o)] {true} +
      𝒟[oa >>= fun o => localAuthBucketMainPar cka prng (fsFam o) lam Δcka qep tL true (A o)] {true} +
      𝒟[oa >>= fun o => localAuthBucketForgedHdrPar cka prng (fsFam o) lam Δcka qep tL false (A o)] {true} +
      𝒟[oa >>= fun o => localAuthBucketForgedHdrPar cka prng (fsFam o) lam Δcka qep tL true (A o)] {true} := by
  let _ := hc
  have htH : healEpoch tL ≤ qep + 1 := by
    rcases tL with _ | l
    · simp [healEpoch]
    · simp only [admissibleLastLeakGuesses, Finset.mem_insert, reduceCtorEq, Finset.mem_image,
        Finset.mem_range, Option.some.injEq, exists_eq_right, false_or] at htL
      simp only [healEpoch]; omega
  let br (b : Bool) (t : ℕ) :=
    𝒟[oa >>= fun o => PRFPRNG.branch prng b
      (redPRNGAuthBucketHybrid cka prng (fsFam o) lam Δcka qep tL t (A o))]
  have hBase :
      𝒟[oa >>= fun o => _root_.CryptoGames.CKA.branch cka Δcka (healEpoch tL) true
          (redCKAAuthBucket cka prng (fsFam o) lam Δcka qep tL (A o))] {true} ≤
        2 * br false (healEpoch tL) {true} := by
    rw [evalDist_bind_two_mul_eq_add oa _ _ _ fun o =>
      two_mul_branch_redPRNGAuthBucketHybrid cka prng (fsFam o) lam Δcka qep false tL
        (healEpoch tL) (A o)]
    exact evalDist_bind_le_add oa _ _ _ fun o =>
      (BucketPRNGAuthHop2aStep.cka_branch_true_redCKAAuthBucket_le_unsplit
          cka prng (fsFam o) lam Δcka qep tL (A o)).trans
        (BucketPRNGAuthHop2aSplit.unsplit_prng_false_le_main_add_forgedHdr
          cka prng (fsFam o) lam Δcka qep tL (A o))
  set k := qep + 1 - healEpoch tL
  have hTel := prng_mix_ico_telescope (br true) (br false) (healEpoch tL) k fun t ht1 ht2 =>
    _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_mono oa _ _ fun o _ => by
      rw [← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        two_mul_branch_redPRNGAuthBucketHybrid, two_mul_branch_redPRNGAuthBucketHybrid]
      exact add_le_add
        (BucketPRNGAuthHop2bMain.prng_branch_true_redPRNGAuthBucketHybridMain_le_succ_false_impl
          cka prng (fsFam o) lam Δcka qep tL t ht1 (by omega) (A o))
        (BucketPRNGAuthHop2bForgedHdr.prng_branch_true_redPRNGAuthBucketHybridForgedHdr_le_succ_false_impl
          cka prng (fsFam o) lam Δcka qep tL t ht1 (by omega) (A o))
  rw [show healEpoch tL + k + 1 = qep + 2 by omega,
    show healEpoch tL + k = qep + 1 by omega] at hTel
  have hTel2 :
      2 * br false (healEpoch tL) {true} ≤
        (∑ t ∈ Finset.Ico (healEpoch tL) (qep + 2), 2 * (br true t).boolDist (br false t)) +
        2 * br true (qep + 1) {true} := by
    calc 2 * br false (healEpoch tL) {true}
        ≤ 2 * ((∑ t ∈ Finset.Ico (healEpoch tL) (qep + 2), (br true t).boolDist (br false t)) +
            br true (qep + 1) {true}) := mul_le_mul_of_nonneg_left hTel zero_le
      _ = _ := by rw [mul_add, Finset.mul_sum]
  have hTopSplit :
      2 * br true (qep + 1) {true} ≤
        (𝒟[oa >>= fun o => localAuthBucketMainPar cka prng (fsFam o) lam Δcka qep tL false (A o)] {true} +
          𝒟[oa >>= fun o => localAuthBucketMainPar cka prng (fsFam o) lam Δcka qep tL true (A o)] {true}) +
        (𝒟[oa >>= fun o => localAuthBucketForgedHdrPar cka prng (fsFam o) lam Δcka qep tL false (A o)] {true} +
          𝒟[oa >>= fun o => localAuthBucketForgedHdrPar cka prng (fsFam o) lam Δcka qep tL true (A o)] {true}) := by
    rw [evalDist_bind_two_mul_eq_add oa _ _ _ fun o =>
      two_mul_branch_redPRNGAuthBucketHybrid cka prng (fsFam o) lam Δcka qep true tL (qep + 1) (A o)]
    exact add_le_add
      (evalDist_bind_le_add oa _ _ _ fun o =>
        (BucketPRNGAuthHop2c.prng_branch_true_redPRNGAuthBucketHybridMain_top_le_local_impl
          cka prng (fsFam o) lam Δcka qep tL htH (A o)).trans
          (localAuthBucketGen_le_par cka prng (fsFam o) lam Δcka qep tL (A o)
            (hooksLocalBucketAuthMain cka prng (fsFam o) Δcka qep tL) false))
      (evalDist_bind_le_add oa _ _ _ fun o =>
        (BucketPRNGAuthHop2c.prng_branch_true_redPRNGAuthBucketHybridForgedHdr_top_le_local_impl
          cka prng (fsFam o) lam Δcka qep tL htH (A o)).trans
          (localAuthBucketGen_le_par cka prng (fsFam o) lam Δcka qep tL (A o)
            (hooksLocalBucketAuthForgedHdr cka prng (fsFam o) Δcka qep tL) true))
  simpa only [add_assoc] using hBase.trans (hTel2.trans (add_le_add le_rfl hTopSplit))

end ShallowBucketAuth

/-! ## 2. Costed `ReductionDsl` Programs: Query Counts, `PotOK`, and Evaluation Bridge -/

section CostedBucketAuth

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S" => prngSig KC Γ CCoins T I KR RSt K SS RS M E

variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "pbaHsTy" => @prngBucketAuthHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaVpTy" => @prngVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaEsTy" => @prngBucketAuthEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbaStage2RedEsTy" => @prngBucketAuthStage2RedEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => @fsMultiBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => @fsMultiBucketVpTy KC Γ CCoins T I KR RSt K SS RS M E

local notation "pbaProg" =>
  redPRNGAuthBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

local notation "fsMBProg" =>
  redFSAuthMultiBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

/-- Syntactic target-query count `2 + q * 2` for `redPRNGAuthBucketHybridProg`. -/
@[simp] theorem redPRNGAuthBucketHybridProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t : ℕ) (q : ℕ) :
    (pbaProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
  simp [CostedReduction.totalQueries, redPRNGAuthBucketHybridProg,
    deliverEC, injectEC, vSendC,
    _root_.CryptoGames.SM.Engine.vSendStep1C, _root_.CryptoGames.SM.Engine.vRecvC,
    _root_.CryptoGames.SM.Engine.vRecvStep1C, _root_.CryptoGames.SM.Engine.commitEC,
    hooksPRNGBucketAuthC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
    lookupPRNGBucketAuthFC, rootPRNGBucketAuthHybridC, prngBucketAuthStartSendC,
    prngBucketAuthStartRecvC, prngBucketAuthRevealC, prngBucketAuthMainStartRecvC,
    prngBucketAuthForgedHdrRevealC, initPRNGBucketAuthEStateC,
    prngBucketAuthFsSendC, prngBucketAuthFsRecvC, prngBucketAuthCommitC, Comp.queries]

section PbaPotOK

open _root_.ReductionDsl (isGameQuery)
open _root_.Computational.Proofs.ReductionDsl.SM.RedPRNGPotOK
  (PotOKSPrng potSPrng_ret potSPrng_ite potSPrng_caseOpt potSPrng_caseSum potSPrng_comp_const
   prngVpReady prngReady prngReady_le_one prngOtherPot prngOtherPot_add_pGet prngPot_pSet_eq
   pGet_eval_st_prng cEpMgmtE_some_st_prng cRecordE_st_prng cAfterCorrE_st_prng
   costedReduction_makesAtMostQueries_prng)
open _root_.CryptoGames.SM (partyDec_partyEnc orE_eval)
open _root_.CryptoGames.SM.Engine (cGsMk vpMk eval_bind eval_bind_ret)
open _root_.CryptoGames.SM.Construction (Mode)
open Computational.Proofs.CryptoGames.SM.Theorem8.EnginePotOK
  (esPot HooksPotOK vSendPost vSendC_potOKS deliverEC_potOKS injectEC_potOKS)

local notation "P_prng" => isGameQuery (G := _root_.CryptoGames.PRFPRNG.spec RSt I K)

private abbrev pbaPot (mo : Mode) (es : (Ty.denote pbaEsTy)) : ℕ :=
  esPot (hsTy := pbaHsTy) mo es

private def hooksPRNGBucketAuthModeC (fm : Bool) (L B Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    HooksC OO II (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) pbaHsTy :=
  if fm then
    hooksPRNGBucketAuthForgedHdrC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep tL t
  else
    hooksPRNGBucketAuthMainC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep tL t

local notation "hkModeC" =>
  hooksPRNGBucketAuthModeC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK)

private theorem rootPRNGBucketAuthHybridC_potOKS (L : ℕ) (tL : Option ℕ) (t : ℕ)
    {Γ' : List (Ty S)} (hE : Expr OO Γ' pbaHsTy) (tE : Expr OO Γ' .nat) (plE : Expr OO Γ' .bool)
    (ikE : Expr OO Γ' (.base .i)) (σvE : Expr OO Γ' (.opt (.base .sig))) (ρ : Env Γ') (r : ℕ) :
    PotOKSPrng P_prng (fun _ => r)
      ((rootPRNGBucketAuthHybridC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L tL t hE tE plE ikE σvE).eval ρ)
      ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r) := by
  unfold rootPRNGBucketAuthHybridC; rw [eval_bind_ret]
  refine potSPrng_ite (fun _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries]))
    fun hFalse => ?_
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hFalse
  have hle : decide (tE.eval ρ ≤ t) = true :=
    decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false hFalse))
  exact potSPrng_comp_const _ _ r _ (fun _ => le_rfl)
    (by simp [lookupPRNGBucketAuthFC, Comp.queries, hle])

private theorem hooksPRNGBucketAuthModeC_potOK (fm : Bool) (L B Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    HooksPotOK (Mode.mk true tL t) (hkModeC fm L B Δcka qep tL t) where
  startSend_pot hE ctxE pE tE γE σvE rE ρ r := by
    have hEq : (hkModeC fm L B Δcka qep tL t).startSend hE ctxE pE tE γE σvE rE =
      prngBucketAuthStartSendC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L tL t hE ctxE pE tE γE σvE rE := by cases fm <;> rfl
    rw [hEq]; unfold prngBucketAuthStartSendC; rw [eval_bind_ret, eval_bind]
    refine PotOKSPrng.bindPot
      (potSPrng_comp_const _ _ ((if decide (tE.eval ρ ≤ t) then 2 else 0) + r) _
        (fun _ => le_rfl) (by simp [Comp.queries])) fun coins => ?_
    rw [eval_bind]
    have hRoot := rootPRNGBucketAuthHybridC_potOKS (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L tL t
      (.fst (Expr.v1 (O := OO))) (.fst (.snd (.snd .v1)))
      (postLeakBucketE tL (.fst (.snd .v1)))
      (.snd (.snd (Expr.op (O := OO) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
      (.fst (.snd (.snd (.snd (.snd .v1)))))
      (.cons coins (.cons (hE.eval ρ, ctxE.eval ρ, tE.eval ρ, γE.eval ρ, σvE.eval ρ, rE.eval ρ) ρ)) r
    simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRoot
    exact PotOKSPrng.bindPot hRoot fun _ =>
      potSPrng_caseOpt (fun _ => potSPrng_ret le_rfl) (fun _ _ => potSPrng_ret le_rfl)
  startRecv_pot hE ctxE pE tE γE σvE tnE ρ r := by
    cases fm
    · exact potSPrng_comp_const _ _ r _ (fun _ => le_rfl)
        (by simp [hooksPRNGBucketAuthModeC, hooksPRNGBucketAuthMainC,
          prngBucketAuthMainStartRecvC, Comp.queries])
    · simp only [hooksPRNGBucketAuthModeC, ↓reduceIte, hooksPRNGBucketAuthForgedHdrC,
        hooksPRNGBucketAuthC]
      unfold prngBucketAuthStartRecvC; rw [eval_bind_ret]
      refine potSPrng_caseOpt (fun _ => ?_)
        (fun _ _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries]))
      refine potSPrng_ite (fun _ => ?_)
        (fun _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries]))
      refine potSPrng_ite
        (fun _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
      refine potSPrng_ite
        (fun _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
      refine potSPrng_ite (fun hEq => ?_)
        (fun _ => potSPrng_comp_const _ _ r _ (fun _ => le_rfl)
          (by simp [lookupPRNGBucketAuthFC, Comp.queries]))
      have hEq' : decide (tE.eval ρ = t) = true := by
        simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hEq
      exact potSPrng_comp_const _ _ r _ (fun _ => le_rfl) (by simp [Comp.queries, hEq'])
  fsSend_pot _ _ _ _ _ _ _ _ _ r := by
    cases fm <;> exact potSPrng_comp_const _ _ r r (fun _ => le_rfl)
      (by simp [hooksPRNGBucketAuthModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
        hooksPRNGBucketAuthC, prngBucketAuthFsSendC, Comp.queries])
  fsRecv_pot _ _ _ _ _ _ _ _ _ r := by
    cases fm <;> exact potSPrng_comp_const _ _ r r (fun _ => le_rfl)
      (by simp [hooksPRNGBucketAuthModeC, hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthForgedHdrC,
        hooksPRNGBucketAuthC, prngBucketAuthFsRecvC, Comp.queries])
  commit_pot _ _ _ _ _ _ _ := by
    cases fm <;> exact potSPrng_ret (by simp [Expr.eval])

private theorem initPRNGBucketAuthEStateC_potOKS (L : ℕ) (tL : Option ℕ) (t : ℕ)
    {Γ' : List (Ty S)} (bE : Expr OO Γ' .bool) (ρ : Env Γ') (m : ℕ) :
    PotOKSPrng P_prng (fun es => m + pbaPot (Mode.mk true tL t) es)
      ((initPRNGBucketAuthEStateC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L tL t bE).eval ρ) (m + 3) := by
  unfold initPRNGBucketAuthEStateC; rw [eval_bind_ret, eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ (m + 3) (m + 3) (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
  rw [eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ (m + 1) (m + 3) (fun _ => le_rfl)
      (by simp [rootPRNGBucketAuthHybridC, lookupPRNGBucketAuthFC, Comp.queries]; omega)) fun _ => ?_
  refine potSPrng_caseOpt (fun _ => potSPrng_ret (by simp [pbaPot, esPot, esMk, Expr.eval]))
    fun _ _ => potSPrng_ret ?_
  simp only [pbaPot, esPot, esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, Expr.eval,
    Bool.false_eq_true, ↓reduceIte]
  have hB : prngReady (Mode.mk true tL t) Party.B 0 = 0 := by simp [prngReady, Party.sendsIn]
  simp only [prngVpReady, partyDec_partyEnc, hB, Nat.add_zero]
  exact Nat.add_le_add_left (prngReady_le_one (Mode.mk true tL t) _ _) m

private theorem pba_handle_potOKS (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t m : ℕ)
    (qv : (prngSMCodec KC Γ CCoins T I KR RSt K SS RS M E).Q.denote)
    (sv : (Ty.denote pbaStage2RedEsTy)) :
    PotOKSPrng P_prng (fun x => m + pbaPot (Mode.mk true tL t) x.2.1.1)
      ((pbaProg L B Δcka qep maxSkip tL t).handle.eval (.cons sv (.cons qv .nil)))
      (1 + m + pbaPot (Mode.mk true tL t) sv.1.1) := by
  dsimp only [redPRNGAuthBucketHybridProg]; rw [eval_bind_ret]
  have hHk (fm : Bool) := hooksPRNGBucketAuthModeC_potOK (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) fm L B Δcka qep tL t
  have hHkT := hHk true; have hHkF := hHk false
  dsimp only [hooksPRNGBucketAuthModeC] at hHkT hHkF
  refine potSPrng_ite (fun _ => ?_) (fun _ => ?_) <;>
    (refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_);
     · refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
       · refine potSPrng_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
         · refine potSPrng_caseSum (fun x _ => ?_)
             (fun _ _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v4]))
           rw [eval_bind_ret]
           refine potSPrng_ite
             (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v5]))
             fun hNotAbWin => ?_
           have hab : sv.1.1.2.2 = false := by
             simp [orE_eval, esAbort, Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hNotAbWin
             exact hNotAbWin.1
           refine potSPrng_caseOpt
             (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1, Expr.v5]))
             fun s1 hs1 => ?_
           rw [eval_bind]
           have hs1_st : s1.1 = sv.1.1.1.1 := by
             simpa [esG, Expr.eval, Expr.v0, Expr.v1, Expr.v5,
               Env.get_cons_zero, Env.get_cons_succ]
               using cEpMgmtE_some_st_prng _ _ _ _ _ _ hs1
           set p0 := x.1; set m_other := prngOtherPot (Mode.mk true tL t) s1.1 p0
           have hSum : m_other + prngVpReady (Mode.mk true tL t) (if p0 then s1.1.2 else s1.1.1) =
               pbaPot (Mode.mk true tL t) sv.1.1 := by
             rw [prngOtherPot_add_pGet, hs1_st]; simp [pbaPot, esPot, hab]
           refine ⟨fun {_} k hk' =>
             (PotOKSPrng.bindPot
               (vSendC_potOKS (by first | exact hHkT | exact hHkF) _ _ _ _ _ _ _ _ m m_other)
               fun _ => ?_).run k hk' |>.mono ?_⟩
           · refine potSPrng_caseOpt (fun hNone => ?_) fun stCt hSome => ?_
             · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
               exact potSPrng_ret (by simp [vSendPost, hNone, pbaPot, esPot, esMk, Expr.eval])
             · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
               refine potSPrng_ret ?_
               simp only [vSendPost, hSome, pbaPot, esPot, esMk, esAbort, cRecordE_st_prng,
                 Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                 Env.get_cons_zero, Env.get_cons_succ, hab, Bool.false_eq_true, ↓reduceIte]
               have hEq := prngPot_pSet_eq (Mode.mk true tL t) s1.1 p0 stCt.1; dsimp only at hEq
               change m + (let st' := if p0 then (s1.1.1, stCt.1) else (stCt.1, s1.1.2);
                   prngVpReady (Mode.mk true tL t) st'.1 + prngVpReady (Mode.mk true tL t) st'.2) ≤
                 m + m_other + prngVpReady (Mode.mk true tL t) stCt.1
               rw [hEq]; omega
           · simp only [pGet_eval_st_prng, cGsSt, Expr.eval, Expr.v0, Expr.v1,
               Env.get_cons_zero, Env.get_cons_succ]
             change 1 + m + m_other +
                 prngVpReady (Mode.mk true tL t) (if p0 then s1.1.2 else s1.1.1) ≤
               1 + m + pbaPot (Mode.mk true tL t) sv.1.1
             omega
         · rw [eval_bind]
           exact PotOKSPrng.bindPot
             (deliverEC_potOKS (by first | exact hHkT | exact hHkF)
               L maxSkip _ (.fst (Expr.v3 (O := OO))) .v0 _ m)
             fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1])
       · rw [eval_bind]
         exact PotOKSPrng.bindPot
           (injectEC_potOKS (by first | exact hHkT | exact hHkF)
             L (2 + Δcka) qep _ (.fst (Expr.v2 (O := OO))) .v0 _ m)
           fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1])
     · refine potSPrng_ite (fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0, Expr.v1])) fun _ => ?_
       rw [eval_bind]
       refine PotOKSPrng.bindPot
         (potSPrng_comp_const _ _ (m + pbaPot (Mode.mk true tL t) sv.1.1)
           (1 + m + pbaPot (Mode.mk true tL t) sv.1.1) (fun _ => le_rfl)
           (by simp [prngBucketAuthForgedHdrRevealC, prngBucketAuthRevealC, Comp.queries]; try omega))
         fun _ => potSPrng_caseOpt
           (fun _ => potSPrng_ret (by simp [pbaPot, esPot, esMk, Expr.eval]))
           fun _ _ => potSPrng_ret (by
             simp [pbaPot, esPot, esMk, esAbort, esG, cAfterCorrE_st_prng,
               Expr.eval, Expr.v0, Expr.v1, Expr.v3]))

/-- **Potential-based `min (2 + 2 * q) (q + 3)` PRF-PRNG query bound (`PotOK`)** for
`redPRNGAuthBucketHybridProg`. -/
theorem redPRNGAuthBucketHybridProg_makesAtMostQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t q : ℕ)
    (A : _root_.CryptoGames.SM.Adversary (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
    (hq : MakesAtMostQueries A q) :
    (((pbaProg L B Δcka qep maxSkip tL t).eval (fun _ => A) ()) :
      PRFPRNG.Adversary RSt I K).IsQueryBoundP (· matches .inr _) (min (2 + 2 * q) (q + 3)) := by
  refine costedReduction_makesAtMostQueries_prng
    _ (fun st : (Ty.denote pbaStage2RedEsTy) => pbaPot (Mode.mk true tL t) st.1.1) q A
    (hq.of_imp fun x hx => by cases x <;> [cases hx; rfl])
    (redPRNGAuthBucketHybridProg_totalQueries L B Δcka qep maxSkip tL t q)
    ?_ (fun m qv sv => pba_handle_potOKS L B Δcka qep maxSkip tL t m qv sv)
    (by simp [redPRNGAuthBucketHybridProg, Comp.queries])
  dsimp only [redPRNGAuthBucketHybridProg]; rw [eval_bind]
  refine PotOKSPrng.bindPot
    (potSPrng_comp_const _ _ (q + 3) (q + 3) (fun _ => le_rfl) (by simp [Comp.queries])) fun _ => ?_
  rw [eval_bind]
  exact PotOKSPrng.bindPot (initPRNGBucketAuthEStateC_potOKS L tL t (.bool false) _ q)
    fun _ => potSPrng_ret (by simp [Expr.eval, Expr.v0])

end PbaPotOK

/-- Evaluation bridge (`HooksVRInv` / `fromAEADPRG`) for `redPRNGAuthBucketHybridProg`: under
`MakesAtMostQueries A qAdv` and `qAdv ≤ B_q`, the costed program's `PRFPRNG.branch b_prng`
computation equals shallow `redPRNGAuthBucketHybrid`. -/
theorem redPRNGAuthBucketHybridProg_branch_eval_vr
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive)
    (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·))
    (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampI : sampI = ($ᵗ I : ProbComp I))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueries A qAdv) (hqB : qAdv ≤ B_q) (b_prng : Bool) :
    PRFPRNG.branch prng b_prng
      ((pbaProg L B Δcka qep fs.maxSkip tL t).eval (fun _ => A) ()) =
      PRFPRNG.branch prng b_prng (redPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL t A) :=
  BucketPRNGAuthEval.redPRNGAuthBucketHybridProg_branch_eval_vr_impl
    cka prng fs L B B_q Δcka qep tL t
    hInitA hInitB hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv
    heqT heqI heqM heqE hDefaultE hSampKC hSampCCoins hSampI hSampK
    hVRHk hInitR hFsB hB1 hBB A qAdv hA hqB b_prng

/-- Syntactic total multi-session `FSAEAD` query bound `≤ 2 * q` for `redFSAuthMultiBucketProg`. -/
theorem redFSAuthMultiBucketProg_totalQueries (L B Δcka qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) (q : ℕ) :
    (fsMBProg L B Δcka qep maxSkip gMain la tL par).totalQueries (fun _ => 1) (fun _ => 0) q ≤
      2 * q := by
  have hInit : (initFSMultiBucketAuthEStateC (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      (Γ' := [.unit]) L Δcka qep gMain tL par (Expr.bool (O := OO) false)).queries
        (fun _ => 1) (fun _ => 0) = 0 := by
    cases gMain <;> simp [initFSMultiBucketAuthEStateC, rootFSMultiBucketAuthC,
      lookupMultiBucketFC, Comp.queries]
  simp only [CostedReduction.totalQueries, redFSAuthMultiBucketProg, hInit,
    Comp.queries, zero_add, max_self, add_zero]
  rw [Nat.mul_comm 2 q]; apply Nat.mul_le_mul_left q
  cases gMain <;> simp [deliverEC, injectEC, vSendC,
    _root_.CryptoGames.SM.Engine.vSendStep1C, _root_.CryptoGames.SM.Engine.vRecvC,
    _root_.CryptoGames.SM.Engine.vRecvStep1C, _root_.CryptoGames.SM.Engine.commitEC,
    hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC, fsMultiBucketAuthStartRecvC,
    rootFSMultiBucketAuthC, lookupMultiBucketFC, fsMultiBucketAuthFsSendC,
    fsMultiBucketAuthFsRecvC, fsMultiBucketAuthCommitC, fsMultiBucketAuthRevealC,
    rangeListBucketC, Comp.queries]

end CostedBucketAuth

end -- public section

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth
