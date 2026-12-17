/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.SessionCostedFig8.TopAssembly
import Computational.Proofs.E2E.SessionAuthLazy
import Computational.Proofs.E2E.SessionAuthFS
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucketInactive
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.SignalWireRoundTrip
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# R64/R69 Split for `SessionAuthMultiRealBucket` (`W7`)

Splits `localAuthDFPaperBucketRaw_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
and `localAuthDFPaperBucketMode_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
into independent sub-lemmas with `0`-sorry glue theorems:
- `localAuthBucketOpt_le_sampleVec`: lazy-to-eager slot key pre-sampling (`hH1`) for unified
  `mode : Option Bool` (`none` = `Raw`, `some true` = `Main`, `some false` = `ForgedHdr`) (`0` sorry).
- `redFSAuthDFPaperMultiBucketMode_offRange`: off-range `0`-query bound (`hH3`) for `Mode` (`0` sorry).
- `localSlotBucketRaw_leAdd_pubFs`: per-`(ks, bs)` `LeAdd` simulation coupling (`hK`) for `Raw`.
- `localSlotBucketMode_leAdd_pubFs`: per-`(ks, bs)` `LeAdd` simulation coupling (`hK`) for `Mode`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD.Thm5 (hInit hp)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult Config healedBy ltOpt maxOpt
  canon lastLeakGuessAdmissible authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Engine (VP EState Hooks HM Ctx vSend vRecv commitE
  deliverE injectE abortE coinsE liftH TComp authOut)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open _root_.CryptoGames.SM.Construction (PartyState Header healEpoch realParty mkParties sampleT
  FSMultiBook FSMultiDFBucketState hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  initFSMultiDFBucketPaper redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket
  redFSAuthDFPaperMultiBucketMode isHonestHdrFSMultiDFBucket regSessMultiDFBucket
  regSessOptMultiDFBucket lookupMultiDFBucketF rootFSMultiDFBucketPaper postLeakDFBucket
  inStage2BucketGen FSMultiSpec liftFSMultiDFBucket)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF partyPar
  MakesAtMostQueriesDF bucketAuthCfg engRunDFPaperBucket engRunDFPaperBucketMode
  implEDFPaperBucket implEDFPaperBucketMode implEDFPaperBucketRaw withWinEpDF withWinEpDFMode
  transmitEBucket challEBucket corrEPaperBucket deliverForgeE authOutBucket authOutBucketPaper
  inStage2Bucket LocalBucketState hooksLocalBucket hooksLocalBucketMain hooksLocalBucketForgedHdr
  isHonestHdrLocalBucket initLocalBucket rootLocalBucket lookupLocalBucketF postLeak
  localAuthDFPaperBucketMode localAuthDFPaperBucketMain localAuthDFPaperBucketForgedHdr
  localAuthDFPaperBucketSplit specDF dfQueryTargetEpoch)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  dummyKey lFS lAead lAeadR lIdeal lPubOf lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit sessLift multiSessSpec sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl fsSpec)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.E2E.SessionAuthMultiReal (localAuthDFPaperBucketRaw)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd leAdd_bind leAdd_bind_dummy_loc sampleVec multiFsEager_le_real
  isQueryBoundP_sessOffRange_of_ge_zero pubFsMultiImpl
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl
  keySlotSpec keySlotImpl keySlot_lazy_eq_eager)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (SessHSt)
open Computational.Proofs.E2E.SessionAuthMultiRealCore hiding CompUnhealed idxOf_append_singleton_of_not_mem
open Computational.Proofs.E2E.SessionAuthMultiReal (le_multiSessRealWinProb_of_perKey)

private def bucketRawOut {VP M C HS : Type} (Δ : ℕ) (tL : Option ℕ) :
    Option (Bool × (EState VP M C HS × Option ℕ)) → Bool
  | none => false
  | some (_, st) =>
    match st.2 with
    | none => false
    | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided Δ tL tWin st.1.g

private theorem localAuthDFPaperBucketRaw_eq_map {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A = bucketRawOut (2 + Δcka) tL <$>
        simulateQ lImpl (engRunDFPaperBucket (hooksLocalBucket cka prng fs Δcka qep tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) := by
  unfold localAuthDFPaperBucketRaw bucketRawOut
  rw [map_eq_bind_pure_comp]
  congr 1; funext r; rcases r with _ | ⟨_, _⟩ <;> rfl

section BucketPureHelpers

private theorem ltOpt_of_inStage2BucketGen_le {tL : Option ℕ} {par : Bool} {t0 e : ℕ}
    (h0 : inStage2BucketGen 4 tL par t0 = true) (hle : t0 ≤ e) :
    ltOpt tL e = true := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at h0
  cases tL with
  | none => rfl
  | some l =>
    simp only [decide_eq_true_eq] at h0
    simp only [ltOpt, decide_eq_true_eq]
    omega

private theorem bucketSlot_lt_mSess {q qep : ℕ} {tL : Option ℕ} {par : Bool} {t0 idx : ℕ}
    (hcap : !(qep + 1 < t0) = true)
    (hbk : inStage2BucketGen 4 tL par t0 = true)
    (hidx : idx < q) :
    q * (t0 - healEpoch tL) + idx < ((qep + 2) - healEpoch tL) * q := by
  have hcap' : t0 ≤ qep + 1 := by simpa using hcap
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  have htH : healEpoch tL ≤ t0 := by
    cases tL with
    | none => simp [healEpoch]
    | some l =>
      simp only [decide_eq_true_eq] at hbk
      simp only [healEpoch]; omega
  generalize healEpoch tL = h at htH ⊢
  have hsub : t0 - h + 1 ≤ (qep + 2) - h := by omega
  calc
    q * (t0 - h) + idx < q * (t0 - h) + q := by omega
    _ = q * (t0 - h + 1) := by ring
    _ ≤ q * ((qep + 2) - h) := Nat.mul_le_mul_left q hsub
    _ = ((qep + 2) - h) * q := Nat.mul_comm _ _

private theorem bucketSlot_inj {q : ℕ} {tL : Option ℕ} {t1 t2 i1 i2 : ℕ}
    (ht1 : healEpoch tL ≤ t1) (ht2 : healEpoch tL ≤ t2)
    (hi1 : i1 < q) (hi2 : i2 < q)
    (heq : q * (t1 - healEpoch tL) + i1 = q * (t2 - healEpoch tL) + i2) :
    t1 = t2 ∧ i1 = i2 := by
  have hq : 0 < q := by omega
  have hdiv : (q * (t1 - healEpoch tL) + i1) / q = (q * (t2 - healEpoch tL) + i2) / q :=
    congrArg (· / q) heq
  rw [Nat.mul_add_div hq, Nat.mul_add_div hq,
      Nat.div_eq_zero_iff.mpr (Or.inr hi1), Nat.div_eq_zero_iff.mpr (Or.inr hi2)] at hdiv
  simp only [add_zero] at hdiv
  have ht1' := Nat.sub_add_cancel ht1
  have ht2' := Nat.sub_add_cancel ht2
  have ht12 : t1 = t2 := by rw [← ht1', ← ht2', hdiv]
  subst ht12
  exact ⟨rfl, Nat.add_left_cancel heq⟩

private theorem not_tH_of_inStage2BucketGen_some {l : ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 (some l) par t0 = true) :
    t0 ≠ healEpoch (some l) := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true,
    decide_eq_true_eq, healEpoch] at hbk ⊢
  omega

end BucketPureHelpers


section ModeDispatchedDefs

private def localAuthDFPaperBucketOpt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool :=
  match mode with
  | none => localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A
  | some gMain => localAuthDFPaperBucketMode cka prng fs lam Δcka qep gMain tL par A

private def hooksLocalBucketOpt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) :
    Hooks nilSpec (LocalBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS :=
  match mode with
  | none => hooksLocalBucket cka prng fs Δcka qep tL par
  | some true => hooksLocalBucketMain cka prng fs Δcka qep tL par
  | some false => hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par

private def redFSAuthDFPaperMultiBucketOpt {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka Δbucket qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    TComp (FSMultiSpec SS RS T M E) Bool :=
  match mode with
  | none => redFSAuthDFPaperMultiBucket L cka prng fs lam Δcka Δbucket qep la tL par A
  | some gMain => redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A

end ModeDispatchedDefs

section ZeroQueriesBase

private theorem simulateQ_implEDFPaperBucketMode_zero_winEp {Γ CCoins T Sig SS RS M E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonest : HS → Header T → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (h0 : oa.IsQueryBoundP (· matches .inr _) 0)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS) :
    ∀ z ∈ support (simulateQ lImpl
      ((simulateQ (implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) oa).run (es, none))),
      z.2.2 = none := by
  induction oa using OracleComp.inductionOn generalizing es with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases t with n | qdf
    · have hcont : ∀ u, (r u).IsQueryBoundP (· matches .inr _) 0 :=
        fun u => by simpa using h0.2 u
      intro z hz
      cases gMain
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, implEDFPaperBucketMode, withWinEpDFMode,
          Bool.false_eq_true, ↓reduceIte, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        have hnot : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hzu
        exact ih u (hcont u) es z hzu
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte,
          withWinEpDF, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        have hnot : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hzu
        exact ih u (hcont u) es z hzu
    · exfalso
      exact Nat.not_lt_zero _ (h0.1.resolve_left (by simp))


private theorem localAuthDFPaperBucketOpt_eq_zero_of_q_zero
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq0 : MakesAtMostQueriesDF A 0) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam Δcka qep tL par A] {true} = 0 := by
  unfold MakesAtMostQueriesDF at hq0
  have hraw : ∀ (hk : Hooks nilSpec
        (LocalBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
      (gMain : Bool)
      (outFn : Option (Bool × (EState (VP Γ T Sig SS RS) M (Header T × E)
        (LocalBucketState T Sig K I) × Option ℕ)) → Bool),
      outFn none = false →
      (∀ b es, outFn (some (b, (es, none))) = false) →
      𝒟[simulateQ lImpl
          (engRunDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
            gMain isHonestHdrLocalBucket
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) >>=
        fun r => pure (outFn r)] {true} = 0 := by
    intro hk gMain outFn hNone hSomeNone
    apply evalDist_singleton_true_eq_zero_of_support
    intro b hb
    rw [mem_support_bind_iff] at hb
    obtain ⟨r, hr, hbr⟩ := hb
    simp only [support_pure, Set.mem_singleton_iff] at hbr
    unfold engRunDFPaperBucketMode at hr
    simp only [simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨vs, h0⟩, _, hr2⟩ := hr
    rcases vs with _ | ⟨vA, vB⟩
    · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2
      subst hr2; simpa [hNone] using hbr
    · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr2
      obtain ⟨z, hz, rfl⟩ := hr2
      have hnone := simulateQ_implEDFPaperBucketMode_zero_winEp hk (2 + Δcka) qep fs.maxSkip
        (bucketAuthCfg Δcka tL par) gMain isHonestHdrLocalBucket A
        (by convert hq0 using 1; funext x; rcases x with _ | _ <;> rfl)
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 } z hz
      rcases z with ⟨bOut, esOut, winEpOut⟩
      dsimp only at hnone; subst hnone
      simpa [hSomeNone] using hbr
  rcases mode with _ | gMain
  · dsimp only [localAuthDFPaperBucketOpt]
    rw [localAuthDFPaperBucketRaw_eq_map, map_eq_bind_pure_comp]
    exact hraw (hooksLocalBucket cka prng fs Δcka qep tL par) true
      (bucketRawOut (2 + Δcka) tL) rfl (fun _ _ => rfl)
  · cases gMain
    · simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode,
        localAuthDFPaperBucketSplit, Bool.false_eq_true, ↓reduceIte, localAuthDFPaperBucketForgedHdr]
      exact hraw (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par) false
        (fun r => match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st)
        rfl (fun _ _ => rfl)
    · simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode,
        localAuthDFPaperBucketSplit, ↓reduceIte, localAuthDFPaperBucketMain]
      exact hraw (hooksLocalBucketMain cka prng fs Δcka qep tL par) true
        (fun r => match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st)
        rfl (fun _ _ => rfl)

end ZeroQueriesBase

section OffRangeBound

open _root_.CryptoGames.FSAEAD (transmitQuery challengeQuery deliverQuery injectQuery corruptSenderQuery)

private structure InRangeH {T RSt K I E : Type} (q qep rem : ℕ) (tL : Option ℕ) (par : Bool)
    (h : FSMultiDFBucketState T RSt K I E) : Prop where
  zero_le : (h.sessions 0).length ≤ q
  pos_bound : ∀ t0, 1 ≤ t0 → (h.sessions t0).length + rem ≤ q
  cache_lt : ∀ t0 Tc σc kVal sIdx,
    h.cache t0 = some (Tc, σc, kVal, some sIdx) → sIdx < ((qep + 2) - healEpoch tL) * q

private theorem InRangeH.mono {T RSt K I E : Type} {q qep rem₁ rem₂ : ℕ} {tL : Option ℕ} {par : Bool}
    {h : FSMultiDFBucketState T RSt K I E} (hle : rem₁ ≤ rem₂)
    (hH : InRangeH q qep rem₂ tL par h) : InRangeH q qep rem₁ tL par h :=
  ⟨hH.zero_le, fun t0 ht0 => le_trans (Nat.add_le_add_left hle _) (hH.pos_bound t0 ht0), hH.cache_lt⟩

private theorem regSessMultiDFBucket_pos_lt {T RSt K I E : Type} [DecidableEq I]
    (q qep rem : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (ik : I) (h : FSMultiDFBucketState T RSt K I E)
    (hcap : !(qep + 1 < t0) = true) (hbk : inStage2BucketGen 4 tL par t0 = true)
    (ht0 : 1 ≤ t0) (hH : InRangeH q qep (rem + 1) tL par h) :
    let r := regSessMultiDFBucket (q + 1) tL t0 ik h
    r.1 < ((qep + 2) - healEpoch tL) * q ∧ InRangeH q qep rem tL par r.2 := by
  dsimp only [regSessMultiDFBucket]
  have hlen := hH.pos_bound t0 ht0
  split_ifs with hmem
  · exact ⟨bucketSlot_lt_mSess hcap hbk (lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (by omega)),
      hH.mono (Nat.le_succ rem)⟩
  · refine ⟨bucketSlot_lt_mSess hcap hbk (by omega),
      ⟨by dsimp only; rw [Function.update_of_ne (by omega)]; exact hH.zero_le, fun τ hτ => ?_, hH.cache_lt⟩⟩
    dsimp only
    by_cases hτ0 : τ = t0
    · subst hτ0; simp only [Function.update_self, List.length_append, List.length_singleton]; omega
    · rw [Function.update_of_ne hτ0]; exact le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hH.pos_bound τ hτ)

private theorem off_liftFSMultiDFBucket_lt {SS RS T M E RSt K I : Type}
    {M_sess sIdx : ℕ} (hs : sIdx < M_sess)
    (q_fs : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiDFBucketState T RSt K I E)
    (P : FSMultiDFBucketState T RSt K I E → Prop) (hP : P h) :
    OffZeroBound (fun u => sessOffRange M_sess u) (fun z => P z.2)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx
        (query (spec := _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E) q_fs)).run h) := by
  have hfalse : sessOffRange M_sess (.inr ⟨sIdx, q_fs⟩) = false := by
    simp [sessOffRange, Nat.not_le.mpr hs]
  unfold liftFSMultiDFBucket
  simp only [StateT.run_lift]
  change OffZeroBound (fun u => sessOffRange M_sess u) (fun z => P z.2)
    ((query (spec := unifSpec + FSMultiSpec SS RS T M E)
      (.inr ⟨sIdx, q_fs⟩)) >>= fun y => pure (y, h))
  exact (OffZeroBound.query_false hfalse).bind fun _ _ => OffZeroBound.pure hP

private theorem lookupMultiDFBucketF_inRange {SS RS T M E RSt K I : Type}
    [DecidableEq I] [SampleableType K]
    (q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (ik : I)
    (h : FSMultiDFBucketState T RSt K I E) (hH : InRangeH q qep rem tL par h) :
    OffZeroBound (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u)
      (fun z => InRangeH q qep rem tL par z.2)
      ((lookupMultiDFBucketF (SS := SS) (RS := RS) (T := T) (M := M) (E := E) t0 ik).run h) := by
  have hInl : ∀ u : unifSpec.Domain, sessOffRange (((qep + 2) - healEpoch tL) * q)
        (.inl u : (unifSpec + FSMultiSpec SS RS T M E).Domain) = false :=
    fun _ => rfl
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some k => exact OffZeroBound.pure hH
  | none =>
    dsimp only
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    exact (off_sampleT hInl K).bind fun k _ =>
      OffZeroBound.pure ⟨hH.zero_le, hH.pos_bound, hH.cache_lt⟩

private theorem hooksFSMultiDFBucketPaperMode_inRange
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (q qep : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (tL : Option ℕ) (par gMain la : Bool) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    HooksInRange (fun u => sessOffRange M_sess u) (fun rem h => InRangeH q qep rem tL par h)
      (fun ssv => ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
      (fun rsv => ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess)
      (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la) := by
  intro M_sess
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange M_sess (.inl u : (unifSpec + FSMultiSpec SS RS T M E).Domain) = false :=
    fun _ => rfl
  refine ⟨hInl, fun hle hH => hH.mono hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rem ctx Q t0 γ0 σ0 r0 h ht0 hH
    have hroot : ∀ pl ik0 σ0, OffZeroBound (fun u => sessOffRange M_sess u)
        (fun z => InRangeH q qep (rem + 1) tL par z.2 ∧
          (z.1.2.2.isSome = true → !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true))
        ((rootFSMultiDFBucketPaper (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
          prng 4 qep tL par t0 pl ik0 σ0).run h) := by
      intro pl ik0 σ0; unfold rootFSMultiDFBucketPaper; dsimp only
      by_cases h1 : (pl || decide (qep + 1 < t0)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure ⟨hH, by simp⟩
      · have hcap : !(qep + 1 < t0) = true := by
          simp only [Bool.or_eq_true, not_or] at h1; simp [h1.2]
        simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (tL.isSome && (t0 == healEpoch tL)) = true
        · simp only [h3, ↓reduceIte]
          cases h2 : inStage2BucketGen 4 tL par t0
          · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, pure_bind, bind_assoc]
            exact (off_sampleT hInl I).bind fun _ _ => (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure ⟨hH, by simp⟩
          · simp only [↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, pure_bind, bind_assoc]
            exact (off_sampleT hInl I).bind fun _ _ => (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure ⟨hH, fun _ => ⟨hcap, trivial⟩⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : inStage2BucketGen 4 tL par t0 = true
          · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_pure]
            exact (lookupMultiDFBucketF_inRange q qep (rem + 1) tL par t0 ik0 h hH).bind fun _ hz =>
              OffZeroBound.pure ⟨hz, fun _ => ⟨hcap, trivial⟩⟩
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
            exact OffZeroBound.pure ⟨hH, by simp⟩
    have hstep (coins : CCoins) : OffZeroBound (fun u => sessOffRange M_sess u)
        (fun z => InRangeH q qep rem tL par z.2 ∧
          ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
        (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).startSend
          ctx Q t0 γ0 σ0 (some coins)).run h) := by
      simp only [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
      refine (hroot (postLeakDFBucket tL ctx) (cka.send γ0 coins).2.2 σ0).bind fun ⟨⟨σ', kVal, optIk⟩, h1⟩ ⟨hH1, hopt⟩ => ?_
      dsimp only at hH1 hopt
      rcases optIk with _ | ik
      · refine OffZeroBound.pure ⟨⟨hH1.zero_le, (hH1.mono (Nat.le_succ rem)).pos_bound, fun τ Tc σc kv sIdx hc => ?_⟩, ?_⟩
        · dsimp only [regSessOptMultiDFBucket] at hc
          rcases eq_or_ne τ t0 with rfl | hτ
          · simp at hc
          · rw [Function.update_of_ne hτ] at hc; exact hH1.cache_lt τ Tc σc kv sIdx hc
        · rintro _ _ _ _ h1' _ hs; simp only [regSessOptMultiDFBucket, Option.some.injEq, Prod.mk.injEq] at h1'
          rcases h1' with ⟨_, _, _, rfl⟩; cases hs
      · obtain ⟨hcap, hbk⟩ := hopt rfl
        obtain ⟨hlt, hH2⟩ := regSessMultiDFBucket_pos_lt q qep rem tL par t0 ik h1 hcap hbk ht0 hH1
        refine OffZeroBound.pure ⟨⟨hH2.zero_le, hH2.pos_bound, fun τ Tc σc kv sIdx hc => ?_⟩, ?_⟩
        · dsimp only [regSessOptMultiDFBucket] at hc
          rcases eq_or_ne τ t0 with rfl | hτ
          · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨_, _, _, hEq⟩; cases hEq; exact hlt
          · rw [Function.update_of_ne hτ] at hc; exact hH2.cache_lt τ Tc σc kv sIdx hc
        · rintro _ _ _ _ h1' sIdx hs; simp only [regSessOptMultiDFBucket, Option.some.injEq, Prod.mk.injEq] at h1'
          rcases h1' with ⟨_, _, _, rfl⟩; cases hs; exact hlt
    cases gMain <;> (
      simp only [hooksFSMultiDFBucketPaperMode, Bool.false_eq_true, ↓reduceIte]
      rcases r0 with _ | coins
      · simp only [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_lift, pure_bind, bind_assoc]
        exact (off_sampleT hInl CCoins).bind fun c _ => by
          simpa only [hooksFSMultiDFBucketPaper, StateT.run_bind, pure_bind, bind_assoc] using hstep c
      · exact hstep coins)
  · intro rem ctx Q t0 γ0 σ0 tn0 h ht0 hH
    have hcache_hit : ∀ Tc σc kVal optIdx, h.cache t0 = some (Tc, σc, kVal, optIdx) →
        OffZeroBound (fun u => sessOffRange M_sess u) (fun z => InRangeH q qep rem tL par z.2 ∧
            ∀ γ' σ' (rsv : RS ⊕ ℕ), z.1 = some (some (γ', σ', rsv)) → ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess)
          (pure (some (some ((cka.receive γ0 tn0).1, σc,
            match optIdx with | none => Sum.inl (fs.initReceiver kVal) | some sIdx => Sum.inr sIdx)), h) :
            TComp (FSMultiSpec SS RS T M E) _) := by
      intro Tc σc kVal optIdx hc; rcases optIdx with _ | sIdx
      · exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 s h2 => by cases h1; cases h2⟩
      · exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 s h2 => by
          cases h1; cases h2; exact hH.cache_lt t0 Tc σc kVal _ hc⟩
    cases gMain
    · simp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Bool.false_eq_true,
        ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      have hmiss : OffZeroBound (fun u => sessOffRange M_sess u)
          (fun z => InRangeH q qep rem tL par z.2 ∧
            ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess)
          ((if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 then
              if tL.isSome && (t0 == healEpoch tL) then return none
              else if postLeakDFBucket tL ctx then
                let kk := cka.receive γ0 tn0; let p := prng.up σ0 kk.2
                return some (some (kk.1, p.1, Sum.inl (fs.initReceiver p.2)))
              else do
                let kk := cka.receive γ0 tn0
                let _ ← lookupMultiDFBucketF (SS := SS) (RS := RS) (T := T) (M := M) (E := E) t0 kk.2
                let (sIdx, h1) := regSessMultiDFBucket (q + 1) tL t0 kk.2 (← get)
                set h1; return some (some (kk.1, (prng.up σ0 kk.2).1, Sum.inr sIdx))
            else return some none : HM _ _ _).run h) := by
        by_cases hbg : (!(qep + 1 < t0) && inStage2BucketGen 4 tL par t0) = true
        · simp only [hbg, ↓reduceIte]; obtain ⟨hcap, hbk⟩ := Bool.and_eq_true_iff.mp hbg
          by_cases htH : (tL.isSome && (t0 == healEpoch tL)) = true
          · simp only [htH, ↓reduceIte]; exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 => by cases h1⟩
          · by_cases hpl : postLeakDFBucket tL ctx = true
            · simp only [htH, hpl, Bool.false_eq_true, ↓reduceIte]
              exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 s h2 => by cases h1; cases h2⟩
            · simp only [htH, hpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
              refine (lookupMultiDFBucketF_inRange q qep (rem + 1) tL par t0 (cka.receive γ0 tn0).2 h hH).bind fun z hz => ?_
              obtain ⟨hlt, hH2⟩ := regSessMultiDFBucket_pos_lt q qep rem tL par t0 (cka.receive γ0 tn0).2 z.2 hcap hbk ht0 hz
              exact OffZeroBound.pure ⟨hH2, fun _ _ _ h1 s h2 => by cases h1; cases h2; exact hlt⟩
        · simp only [hbg, Bool.false_eq_true, ↓reduceIte]
          exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 => by cases h1⟩
      cases hc : h.cache t0 with
      | none => exact hmiss
      | some val =>
        rcases val with ⟨Tc, σc, kVal, optIdx⟩; by_cases hT : Tc = tn0
        · simp only [hT, ↓reduceIte]; exact hcache_hit Tc σc kVal optIdx hc
        · simp only [hT, ↓reduceIte]; exact hmiss
    · simp only [hooksFSMultiDFBucketPaperMode, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      cases hc : h.cache t0 with
      | none => split_ifs <;> exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 => by cases h1⟩
      | some val =>
        rcases val with ⟨Tc, σc, kVal, optIdx⟩; by_cases hT : Tc = tn0
        · simp only [hT, ↓reduceIte]; exact hcache_hit Tc σc kVal optIdx hc
        · simp only [hT, ↓reduceIte]; split_ifs <;> exact OffZeroBound.pure ⟨hH.mono (Nat.le_succ rem), fun _ _ _ h1 => by cases h1⟩
  · intro rem ctx Q t0 ssv hdr m pair h hss hH
    have hbody : OffZeroBound (fun u => sessOffRange M_sess u)
        (fun z => InRangeH q qep rem tL par z.2 ∧ ∀ ssv' e, z.1 = some (ssv', e) → ∀ sIdx, ssv' = .inr sIdx → sIdx < M_sess)
        (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).fsSend
          ctx Q t0 ssv hdr m pair).run h) := by
      dsimp only [hooksFSMultiDFBucketPaper]
      rcases ssv with ss | sIdx
      · exact OffZeroBound.pure ⟨hH, fun _ _ h1 _ h2 => by cases h1; cases h2⟩
      · have hs : sIdx < M_sess := hss sIdx rfl
        have hstep_run (h0 : FSMultiDFBucketState T RSt K I E) (hH0 : InRangeH q qep rem tL par h0)
            (hnchk : (!(ctx.safeCh 3 Q) && !((h0.book sIdx).getD {}).sCorr) = false) :
            OffZeroBound (fun u => sessOffRange M_sess u)
              (fun z => InRangeH q qep rem tL par z.2 ∧ ∀ ssv' e, z.1 = some (ssv', e) → ∀ sIdx', ssv' = .inr sIdx' → sIdx' < M_sess)
              (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).fsSend
                ctx Q t0 (.inr sIdx) hdr m pair).run h0) := by
          simp only [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hnchk, Bool.false_eq_true, ↓reduceIte]
          rcases pair with _ | ⟨m₀, m₁⟩ <;> simp only [challengeQuery, transmitQuery] <;>
            (refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hs _ h0 (InRangeH q qep rem tL par) hH0).bind fun ⟨e?, h1⟩ hH1 => ?_;
             rcases e? with _ | e
             · exact OffZeroBound.pure ⟨hH1, fun _ _ h1 => by cases h1⟩
             · exact OffZeroBound.pure ⟨⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩, fun _ _ h1 _ h2 => by cases h1; cases h2; exact hs⟩)
        by_cases hchk : (!(ctx.safeCh 3 Q) && !((h.book sIdx).getD {}).sCorr) = true
        · simp only [StateT.run_bind, StateT.run_get, pure_bind, hchk, ↓reduceIte, corruptSenderQuery]
          refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hs _ h (InRangeH q qep rem tL par) hH).bind fun ⟨o, h1⟩ hH1 => ?_
          rcases o with _ | _
          · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]
            exact OffZeroBound.pure ⟨hH1, fun _ _ h1 => by cases h1⟩
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1' := hstep_run { h1 with book := Function.update h1.book sIdx (some { (h1.book sIdx).getD {} with sCorr := true }) }
              ⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩ (by simp)
            simpa only [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind,
              Function.update_self, Option.getD_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using h1'
        · exact hstep_run h hH (Bool.eq_false_iff.mpr hchk)
    cases gMain <;> exact hbody
  · intro rem ctx Q t0 rsv hdr e rec h hrs hH
    have hbody : OffZeroBound (fun u => sessOffRange M_sess u)
        (fun z => InRangeH q qep rem tL par z.2 ∧ ∀ rsv' i m, z.1 = some (some (rsv', i, m)) → ∀ sIdx, rsv' = .inr sIdx → sIdx < M_sess)
        (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).fsRecv
          ctx Q t0 rsv hdr e rec).run h) := by
      dsimp only [hooksFSMultiDFBucketPaper]
      rcases rsv with rs | sIdx
      · refine OffZeroBound.pure ⟨hH, fun rsv' i m h1 _ h2 => ?_⟩
        rcases hr : fs.receive rs hdr e with _ | o
        · simp [hr] at h1
        · simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _, _⟩; cases h2
      · have hs : sIdx < M_sess := hrs sIdx rfl
        have hstep_q (matched : Option (ℕ × Header T × E)) (h0 : FSMultiDFBucketState T RSt K I E) (hH0 : InRangeH q qep rem tL par h0) :
            OffZeroBound (fun u => sessOffRange M_sess u)
              (fun z => InRangeH q qep rem tL par z.2 ∧ ∀ rsv' i m, z.1 = some (some (rsv', i, m)) → ∀ sIdx', rsv' = .inr sIdx' → sIdx' < M_sess)
              ((do
                let res ← if matched.isSome then liftFSMultiDFBucket (SS := SS) (RS := RS) (M := M) sIdx (deliverQuery hdr e)
                  else liftFSMultiDFBucket (SS := SS) (RS := RS) (M := M) sIdx (injectQuery hdr e)
                match res with
                | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
                | some .rejected => return some none
                | some (.accepted i mo') =>
                  let s1 ← get
                  if la && matched.isNone && !((s1.book sIdx).getD {}).sCorr && ((s1.book sIdx).getD {}).fsCount < i then
                    modify fun (st : FSMultiDFBucketState T RSt K I E) => { st with lfWin := true }; return none
                  else
                    let drop := (matched.map Prod.fst).getD i
                    modify fun (st : FSMultiDFBucketState T RSt K I E) =>
                      { st with book := Function.update st.book sIdx (some { (st.book sIdx).getD {} with fsTrans := ((st.book sIdx).getD {}).fsTrans.filter (·.1 != drop) }) }
                    match mo', rec with
                    | some m, _ => return some (some (.inr sIdx, i, m))
                    | none, some r => return some (some (.inr sIdx, i, r.msg))
                    | none, none => return none).run h0) := by
          split_ifs <;> simp only [StateT.run_bind, deliverQuery, injectQuery] <;>
            (refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hs _ h0 (InRangeH q qep rem tL par) hH0).bind fun ⟨res, h1⟩ hH1 => ?_;
             rcases res with _ | (_ | ⟨i, mo'⟩)
             · exact OffZeroBound.pure ⟨hH1, fun _ _ _ h1 => by cases h1⟩
             · exact OffZeroBound.pure ⟨hH1, fun _ _ _ h1 => by cases h1⟩
             · simp only [StateT.run_bind, StateT.run_get, pure_bind]
               split_ifs
               · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
                 exact OffZeroBound.pure ⟨⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩, fun _ _ _ h1 => by cases h1⟩
               · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
                 rcases mo' with _ | m
                 · rcases rec with _ | r
                   · exact OffZeroBound.pure ⟨⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩, fun _ _ _ h1 => by cases h1⟩
                   · exact OffZeroBound.pure ⟨⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩, fun _ _ _ h1 _ h2 => by cases h1; cases h2; exact hs⟩
                 · exact OffZeroBound.pure ⟨⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩, fun _ _ _ h1 _ h2 => by cases h1; cases h2; exact hs⟩)
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split
        · simp only [StateT.run_bind, corruptSenderQuery]
          refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hs _ h (InRangeH q qep rem tL par) hH).bind fun ⟨o, h1⟩ hH1 => ?_
          rcases o with _ | _
          · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact OffZeroBound.pure ⟨hH1, fun _ _ _ h1 => by cases h1⟩
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hstep_q _ _ ⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hstep_q _ h hH
    cases gMain <;> exact hbody
  · intro rem ctx Q old new h hs hr hH
    cases gMain <;> exact OffZeroBound.pure ⟨hH, fun _ h1 => by cases h1; exact ⟨hs, hr⟩⟩
  · intro rem ctx Q vp h hvs hvr hH
    have hbody : OffZeroBound (fun u => sessOffRange M_sess u) (fun z => InRangeH q qep rem tL par z.2)
        (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).reveal ctx Q vp).run h) := by
      have hH' := hH.mono (Nat.le_succ rem)
      dsimp only [hooksFSMultiDFBucketPaper]
      rcases hv : vp.vS with _ | (_ | sIdx)
      · simp only [pure_bind]; split_ifs <;> exact OffZeroBound.pure hH'
      · simp only [pure_bind]; split_ifs <;> exact OffZeroBound.pure hH'
      · have hs : sIdx < M_sess := hvs (.inr sIdx) hv sIdx rfl
        simp only [StateT.run_bind, corruptSenderQuery]
        refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hs _ h (InRangeH q qep rem tL par) hH').bind
          fun ⟨o, h1⟩ hH1 => ?_
        rcases o with _ | ss
        · simp only [StateT.run_pure, pure_bind]; exact OffZeroBound.pure hH1
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          split_ifs <;> exact OffZeroBound.pure ⟨hH1.zero_le, hH1.pos_bound, hH1.cache_lt⟩
    cases gMain
    · simp only [hooksFSMultiDFBucketPaperMode, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact OffZeroBound.pure (hH.mono (Nat.le_succ rem))
      · exact hbody
    · exact hbody

private theorem redFSAuthDFPaperMultiBucketMode_sessOffRange_zero_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hq_pos : 0 < q)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam 1 4 qep gMain la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 := by
  let M_sess := ((qep + 2) - healEpoch tL) * q
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange M_sess (.inl u : (unifSpec + FSMultiSpec SS RS T M E).Domain) = false :=
    fun _ => rfl
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  unfold redFSAuthDFPaperMultiBucketMode _root_.CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeGen
    engRunDFPaperBucketMode initFSMultiDFBucketPaper
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
  refine (off_sampleT hInl KR).bind fun kr _ => (off_sampleT hInl KC).bind fun kc _ => ?_
  have hH0 : InRangeH q qep q tL par ({} : FSMultiDFBucketState T RSt K I E) :=
    ⟨by simp, fun _ _ => by simp, fun _ _ _ _ _ hc => by cases hc⟩
  have hH_hooks := hooksFSMultiDFBucketPaperMode_inRange (M := M) (E := E) q qep cka prng fs tL par gMain la
  have hA_cont : ∀ (vA vB : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (h0 : FSMultiDFBucketState T RSt K I E),
      VPInv (fun ssv => ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
            (fun rsv => ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess) vA →
      VPInv (fun ssv => ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
            (fun rsv => ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess) vB →
      InRangeH q qep q tL par h0 →
      OffZeroBound (fun u => sessOffRange M_sess u) (fun _ => True)
        (((simulateQ (implEDFPaperBucketMode
          (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la)
          (2 + 1) qep fs.maxSkip (bucketAuthCfg 1 tL par) gMain isHonestHdrFSMultiDFBucket) A).run
          ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 }, none)) >>=
          fun z => Pure.pure (some z) >>= fun r =>
            Pure.pure (match r with | none => false | some (_, st) => if la then st.1.h.lfWin else authOutBucketPaper (2 + 1) tL st)) := by
    intro vA vB h0 hvA hvB hH1
    have hes : ESInv (M := M) (E := E) (fun rem h => InRangeH q qep rem tL par h)
        (fun ssv => ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
        (fun rsv => ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess) q
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 } :=
      ⟨fun P => by cases P <;> assumption, hH1⟩
    have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := by
      unfold MakesAtMostQueriesDF at hq; convert hq using 1; funext x; rcases x with _ | _ <;> rfl
    exact (hH_hooks.implEDFPaperBucketMode_ok (2 + 1) qep fs.maxSkip (bucketAuthCfg 1 tL par) gMain
      isHonestHdrFSMultiDFBucket q A hq' _ none hes).bind fun _ _ => OffZeroBound.pure trivial
  have h0_lt : ∀ (hbk : inStage2BucketGen 4 tL par 0 = true), 0 < M_sess := fun hbk =>
    lt_of_le_of_lt (Nat.zero_le _) (bucketSlot_lt_mSess (q := q) (qep := qep) (by simp) hbk hq_pos)
  unfold rootFSMultiDFBucketPaper; dsimp only
  have h1f : (false || decide (qep + 1 < 0)) = false := by simp
  have h3f : (tL.isSome && (0 == healEpoch tL)) = false := by cases tL <;> simp [healEpoch]
  simp only [h1f, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : inStage2BucketGen 4 tL par 0 = true
  · simp only [h2, ↓reduceIte, h3f, Bool.false_eq_true, lookupMultiDFBucketF, StateT.run_bind, StateT.run_get,
      pure_bind, List.lookup]
    simp only [StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    refine (off_sampleT hInl K).bind fun k _ => ?_
    have hlt0 : 0 < M_sess := h0_lt h2
    have hnot : lam ∉ ({} : FSMultiDFBucketState T RSt K I E).sessions 0 := by intro hm; cases hm
    have hreg1 : (regSessMultiDFBucket (q + 1) tL 0 lam
        { ({} : FSMultiDFBucketState T RSt K I E) with fTable := Function.update ({} : FSMultiDFBucketState T RSt K I E).fTable 0 [(lam, k)] }).1 = 0 := by
      simp [regSessMultiDFBucket, hnot, healEpoch]
    have hH1 : InRangeH q qep q tL par (regSessMultiDFBucket (q + 1) tL 0 lam
          { ({} : FSMultiDFBucketState T RSt K I E) with fTable := Function.update ({} : FSMultiDFBucketState T RSt K I E).fTable 0 [(lam, k)] }).2 := by
      refine ⟨?_, ?_, fun _ _ _ _ _ hc => by simp [regSessMultiDFBucket, hnot] at hc⟩
      · simp [regSessMultiDFBucket, hnot]; omega
      · intro τ hτ; simp [regSessMultiDFBucket, hnot, Function.update_of_ne (by omega : τ ≠ 0)]
    refine hA_cont _ _ _ ?_ ?_ hH1
    · refine ⟨fun _ h => (by simp [mkParties] at h), fun u r hr sIdx heq => ?_⟩
      simp only [mkParties, regSessOptMultiDFBucket, hreg1] at hr
      split_ifs at hr with hu; cases hr; cases heq; exact hlt0
    · refine ⟨fun s hs sIdx heq => ?_, fun _ _ h => (by simp [mkParties] at h)⟩
      simp only [mkParties, regSessOptMultiDFBucket, hreg1] at hs; cases hs; cases heq; exact hlt0
  · simp only [h2, h3f, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, regSessOptMultiDFBucket]
    refine hA_cont _ _ _ ?_ ?_ hH0
    · refine ⟨fun _ h => (by simp [mkParties] at h), fun u r hr sIdx heq => ?_⟩
      simp only [mkParties] at hr; split_ifs at hr; cases hr; cases heq
    · refine ⟨fun s hs sIdx heq => ?_, fun _ _ h => (by simp [mkParties] at h)⟩
      simp only [mkParties] at hs; cases hs; cases heq

end OffRangeBound


section SeedAlignment

private structure LocalSlotBucketState (T Sig K I : Type) where
  cache : ℕ → Option (T × Sig × K) := fun _ => none
  fTable : ℕ → List (I × K) := fun _ => []
  sessions : ℕ → List I := fun _ => []
  lc : Option ℕ := none

private def toLocalBucketState {T Sig K I : Type}
    (s : LocalSlotBucketState T Sig K I) : LocalBucketState T Sig K I :=
  { cache := s.cache, fTable := s.fTable, lc := s.lc }

private def isHonestHdrSlotBucket {T Sig K I : Type} [DecidableEq T]
    (h : LocalSlotBucketState T Sig K I) (hdr : Header T) : Bool :=
  isHonestHdrLocalBucket (toLocalBucketState h) hdr

private def lookupSlotBucketGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {T Sig K I : Type}
    [DecidableEq I] [SampleableType K] (q m : ℕ)
    (getKey : ℕ → HM tspec (LocalSlotBucketState T Sig K I) K)
    (tL : Option ℕ) (t0 : ℕ) (ik : I) :
    HM tspec (LocalSlotBucketState T Sig K I) K := do
  let st ← get
  match (st.fTable t0).lookup ik with
  | some k => return k
  | none =>
    let sIdx := q * (t0 - healEpoch tL) + (st.sessions t0).length
    let kUse ← if sIdx < m then getKey sIdx
      else StateT.lift (sampleT K)
    modify fun s =>
      { s with
        fTable := Function.update s.fTable t0 ((ik, kUse) :: s.fTable t0)
        sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }
    return kUse

private def rootSlotBucketGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {KR Sig I K T : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K] (q m : ℕ)
    (getKey : ℕ → HM tspec (LocalSlotBucketState T Sig K I) K)
    (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) :
    HM tspec (LocalSlotBucketState T Sig K I) (Sig × K) := do
  let tH := healEpoch tL; let pIk := prng.up σ0 ik0
  if pl || qep + 1 < t0 then return (pIk.1, pIk.2)
  else if tL.isSome && t0 = tH then
    let ir ← StateT.lift (sampleT I)
    let kSample ← StateT.lift (sampleT K)
    return ((prng.up σ0 ir).1, kSample)
  else if inStage2BucketGen 4 tL par t0 then
    let kLookup ← lookupSlotBucketGen q m getKey tL t0 ik0
    return (pIk.1, kLookup)
  else return (pIk.1, pIk.2)

private abbrev hooksSlotBucketOptGen {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (getKey : ℕ → HM tspec (LocalSlotBucketState T Sig K I) K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    Hooks tspec (LocalSlotBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS where
  startSend ctx _ t0 γ0 σ0 r0 := do
    let tH := healEpoch tL; let pl := postLeak tL ctx; let h0 ← get
    if pl && h0.lc.isNone && tH < t0 then modify fun s => { s with lc := some (t0 - 1) }
    let coins ← match r0 with
      | some c => pure c | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ0 coins
    let (σ', kVal) ← rootSlotBucketGen q m getKey prng qep tL par t0 pl c.2.2 σ0
    modify fun s => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
    return some (c.1, c.2.1, σ', fs.initSender kVal)
  startRecv ctx _ t0 γ0 σ0 tn0 := do
    let tH := healEpoch tL; let pl := postLeak tL ctx
    let honest := match (← get).cache t0 with
      | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
      | none => none
    match honest with
    | some (σc, kVal) => return some (some ((cka.receive γ0 tn0).1, σc, fs.initReceiver kVal))
    | none =>
      if mode == some true then
        if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 &&
            (tL.isSome && decide (t0 = tH)) then return none
        else return some none
      else if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
        if tL.isSome && t0 = tH then return none
        else if pl then
          let kk := cka.receive γ0 tn0; let p := prng.up σ0 kk.2
          return some (some (kk.1, p.1, fs.initReceiver p.2))
        else
          let kk := cka.receive γ0 tn0
          let k' ← lookupSlotBucketGen q m getKey tL t0 kk.2
          return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
      else return some none
  fsSend _ _ _ ss h m_msg _ := pure (some (fs.send ss h m_msg))
  fsRecv _ _ _ rs h e _ := pure (some (fs.receive rs h e))
  commit _ _ _ new := pure (some new)
  reveal ctx _ vp := do
    if mode == some false &&
        (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) then
      return none
    else
      let tH := healEpoch tL; let e := vp.tcur; let pl := postLeak tL ctx; let h0 ← get
      if !pl && h0.lc.isNone && !(e < tH) then modify fun s => { s with lc := some e }
      return some (realParty vp vp.γ vp.root vp.vS vp.vR)

private def initSlotBucketGen {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (q m : ℕ)
    (getKey : ℕ → HM tspec (LocalSlotBucketState T Sig K I) K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    HM tspec
      (LocalSlotBucketState T Sig K I) (Option (VP Γ T Sig SS RS × VP Γ T Sig SS RS)) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, kVal) ← rootSlotBucketGen q m getKey prng qep tL par 0 false lam (prng.init kr)
  return some (mkParties (cka.initA kc) (cka.initB kc) σ (fs.initSender kVal) (fs.initReceiver kVal))

private abbrev getKeyAt {T Sig K I : Type} (ks : ℕ → K) (sIdx : ℕ) : HM nilSpec
      (LocalSlotBucketState T Sig K I) K := pure (ks sIdx)

private abbrev getKeyLazy {T Sig K I : Type} (sIdx : ℕ) : HM (multiSessSpec (keySlotSpec K))
      (LocalSlotBucketState T Sig K I) K :=
  StateT.lift (liftM (OracleSpec.query
    (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K)

private abbrev lookupSlotBucketAt {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) :=
  lookupSlotBucketGen (T := T) (Sig := Sig) (K := K) (I := I) q m (getKeyAt ks)

private abbrev rootSlotBucketAt {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K] (q m : ℕ) (ks : ℕ → K) :=
  rootSlotBucketGen (KR := KR) (Sig := Sig) (I := I) (K := K) (T := T) q m (getKeyAt ks)

private def hooksSlotBucketOptAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :=
  hooksSlotBucketOptGen mode q m (getKeyAt ks) cka prng fs qep tL par

private abbrev initSlotBucketAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) :=
  initSlotBucketGen (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR)
    (Sig := Sig) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) q m (getKeyAt ks)

private def localSlotBucketOptAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool :=
  bucketRawOut 3 tL <$> simulateQ lImpl
      (engRunDFPaperBucketMode (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par)
        3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket
        (initSlotBucketAt q m ks cka prng fs lam qep tL par) {} false A)

private abbrev lookupSlotBucketLazy {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) :=
  lookupSlotBucketGen (T := T) (Sig := Sig) (K := K) (I := I) q m getKeyLazy

private abbrev rootSlotBucketLazy {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K] (q m : ℕ) :=
  rootSlotBucketGen (KR := KR) (Sig := Sig) (I := I) (K := K) (T := T) q m getKeyLazy

private def hooksSlotBucketOptLazy {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :=
  hooksSlotBucketOptGen mode q m getKeyLazy cka prng fs qep tL par

private abbrev initSlotBucketLazy {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (q m : ℕ) :=
  initSlotBucketGen (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR)
    (Sig := Sig) (K := K) (SS := SS) (RS := RS) (M := M) (E := E) q m getKeyLazy

private def localSlotBucketOptProg {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) Bool :=
  bucketRawOut 3 tL <$>
    engRunDFPaperBucketMode (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par)
      3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket
      (initSlotBucketLazy q m cka prng fs lam qep tL par) {} false A

private theorem lookupSlotBucketLazy_offRange {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : I) (h : LocalSlotBucketState T Sig K I) :
    OffZeroBound (fun u => sessOffRange m u) (fun _ => True)
      ((lookupSlotBucketLazy q m tL t0 ik).run h) := by
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange m (.inl u : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false :=
    fun _ => rfl
  unfold lookupSlotBucketLazy lookupSlotBucketGen
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => exact OffZeroBound.pure trivial
  | none =>
    dsimp only; by_cases hs : q * (t0 - healEpoch tL) + (h.sessions t0).length < m
    · simp only [hs, ↓reduceIte, getKeyLazy, StateT.run_bind, StateT.run_lift, StateT.run_modify,
        StateT.run_pure, bind_assoc, pure_bind]
      exact (OffZeroBound.query_false (by simp [sessOffRange, Nat.not_le.mpr hs])).bind
        fun _ _ => OffZeroBound.pure trivial
    · simp only [hs, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
        StateT.run_pure, bind_assoc, pure_bind]
      exact (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure trivial

private theorem rootSlotBucketLazy_offRange {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (q m : ℕ) (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) (h : LocalSlotBucketState T Sig K I) :
    OffZeroBound (fun u => sessOffRange m u) (fun _ => True)
      ((rootSlotBucketLazy q m prng qep tL par t0 pl ik0 σ0).run h) := by
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange m (.inl u : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false :=
    fun _ => rfl
  unfold rootSlotBucketLazy rootSlotBucketGen
  dsimp only
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte]; exact OffZeroBound.pure trivial
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      exact (off_sampleT hInl I).bind fun _ _ =>
        (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure (post := fun _ => True) trivial
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure]
        exact (lookupSlotBucketLazy_offRange q m tL t0 ik0 h).bind fun _ _ => OffZeroBound.pure trivial
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact OffZeroBound.pure trivial

private theorem localSlotBucketOptProg_offRange {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A).IsQueryBoundP
      (fun u => sessOffRange m u = true) 0 := by
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange m (.inl u : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false :=
    fun _ => rfl
  have hH : HooksInRange (fun u => sessOffRange m u)
      (fun _ (_ : LocalSlotBucketState T Sig K I) => True)
      (fun (_ : SS) => True) (fun (_ : RS) => True)
      (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) := by
    refine ⟨hInl, fun _ _ => trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ ctx _ t0 γ0 σ0 r0 h _ _
      simp only [hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind]
      have hbody : ∀ h1, OffZeroBound (fun u => sessOffRange m u)
          (fun (z : Option (Γ × T × Sig × SS) × LocalSlotBucketState T Sig K I) =>
            True ∧ ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → True)
          ((do
            let coins ← match r0 with
              | some c => pure c | none => StateT.lift (sampleT CCoins)
            let c := cka.send γ0 coins
            let (σ', kVal) ← rootSlotBucketLazy q m prng qep tL par t0 (postLeak tL ctx) c.2.2 σ0
            modify fun (s : LocalSlotBucketState T Sig K I) =>
              { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run h1) := by
        intro h1; rcases r0 with _ | coins
        · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
          exact (off_sampleT hInl CCoins).bind fun c _ =>
            (rootSlotBucketLazy_offRange q m prng qep tL par t0 _ (cka.send γ0 c).2.2 σ0 h1).bind
              fun _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          exact (rootSlotBucketLazy_offRange q m prng qep tL par t0 _ (cka.send γ0 coins).2.2 σ0 h1).bind
            fun _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
      split_ifs
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; exact hbody _
      · exact hbody _
    · intro _ ctx _ t0 γ0 σ0 tn0 h _ _
      simp only [hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind]
      have hnone : OffZeroBound (fun u => sessOffRange m u)
          (fun (z : Option (Option (Γ × Sig × RS)) × LocalSlotBucketState T Sig K I) =>
            True ∧ ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → True)
          ((if mode == some true then
              if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 && (tL.isSome && decide (t0 = healEpoch tL)) then
                return none
              else return some none
            else if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
              if tL.isSome && t0 = healEpoch tL then return none
              else if postLeak tL ctx then
                let kk := cka.receive γ0 tn0; let p := prng.up σ0 kk.2
                return some (some (kk.1, p.1, fs.initReceiver p.2))
              else do
                let kk := cka.receive γ0 tn0
                let k' ← lookupSlotBucketLazy q m tL t0 kk.2
                return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
            else return some none : HM _ _ _).run h) := by
        split_ifs
        all_goals first
          | exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
          | (simp only [StateT.run_bind, StateT.run_pure];
             exact (lookupSlotBucketLazy_offRange q m tL t0 _ h).bind fun _ _ =>
               OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩)
      cases h.cache t0 with
      | none => exact hnone
      | some val =>
        rcases val with ⟨Tc, σc, kVal⟩
        by_cases hT : Tc = tn0
        · simp only [hT, ↓reduceIte]; exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
        · simp only [hT, ↓reduceIte]; exact hnone
    · intro _ _ _ _ _ _ _ _ _ _ _; exact OffZeroBound.pure ⟨trivial, fun _ _ _ => trivial⟩
    · intro _ _ _ _ _ _ _ _ _ _ _; exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
    · intro _ _ _ _ _ _ _ _ _; exact OffZeroBound.pure ⟨trivial, fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩⟩
    · intro _ _ _ _ _ _ _ _; simp only [hooksSlotBucketOptLazy]; split_ifs
      · exact OffZeroBound.pure trivial
      · simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs <;> exact OffZeroBound.pure trivial
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  unfold localSlotBucketOptProg engRunDFPaperBucketMode initSlotBucketLazy initSlotBucketGen
  rw [map_eq_bind_pure_comp]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  refine (off_sampleT hInl KR).bind fun kr _ => (off_sampleT hInl KC).bind fun kc _ => ?_
  refine (rootSlotBucketLazy_offRange q m prng qep tL par 0 false lam (prng.init kr) {}).bind fun z _ => ?_
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := by
    unfold MakesAtMostQueriesDF at hq; convert hq using 1; funext x; rcases x with _ | _ <;> rfl
  exact (hH.implEDFPaperBucketMode_ok 3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false)
    isHonestHdrSlotBucket q A hq' _ none ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, trivial⟩).bind
    fun _ _ => OffZeroBound.pure trivial

private structure LazySlotRel {T Sig K I : Type} (q : ℕ) (tL : Option ℕ) (rem : ℕ)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K) : Prop where
  to_eq : h₁ = toLocalBucketState h₂
  zero_le : (h₂.sessions 0).length ≤ q
  pos_bound : ∀ t0, 1 ≤ t0 → (h₂.sessions t0).length + rem ≤ q
  tbl_dom : ∀ sIdx, tbl sIdx ≠ none →
    ∃ t0 j, healEpoch tL ≤ t0 ∧ j < (h₂.sessions t0).length ∧ sIdx = q * (t0 - healEpoch tL) + j

private theorem LazySlotRel.mono {T Sig K I : Type} {q rem₁ rem₂ : ℕ} {tL : Option ℕ}
    {h₁ : LocalBucketState T Sig K I} {h₂ : LocalSlotBucketState T Sig K I} {tbl : ℕ → Option K}
    (hle : rem₁ ≤ rem₂) (hR : LazySlotRel q tL rem₂ h₁ h₂ tbl) : LazySlotRel q tL rem₁ h₁ h₂ tbl :=
  ⟨hR.to_eq, hR.zero_le, fun t0 ht0 => le_trans (Nat.add_le_add_left hle _) (hR.pos_bound t0 ht0), hR.tbl_dom⟩

private theorem LazySlotRel.slot_fresh {T Sig K I : Type} {q rem : ℕ} {tL : Option ℕ}
    {h₁ : LocalBucketState T Sig K I} {h₂ : LocalSlotBucketState T Sig K I} {tbl : ℕ → Option K}
    (hR : LazySlotRel q tL rem h₁ h₂ tbl) {t0 : ℕ}
    (htH : healEpoch tL ≤ t0) (hlen : (h₂.sessions t0).length < q) :
    tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) = none := by
  by_contra hne
  obtain ⟨t1, j1, ht1, hj1, heq⟩ := hR.tbl_dom _ hne
  have hj1_q : j1 < q := by
    rcases Nat.eq_zero_or_pos t1 with rfl | hpos
    · exact lt_of_lt_of_le hj1 hR.zero_le
    · have := hR.pos_bound t1 hpos; omega
  obtain ⟨hteq, hjeq⟩ := bucketSlot_inj htH ht1 hlen hj1_q heq
  subst hteq; omega

private theorem lookupSlotBucketLazy_eqDist {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m rem_in rem_out : ℕ) (hle : rem_out ≤ rem_in) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (htH : healEpoch tL ≤ t0)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K)
    (hR : LazySlotRel q tL rem_in h₁ h₂ tbl)
    (hlen : (h₂.sessions t0).length < q)
    (hrem_upd : ∀ kUse, LazySlotRel q tL rem_out
      { h₁ with fTable := Function.update h₁.fTable t0 ((ik, kUse) :: h₁.fTable t0) }
      { h₂ with fTable := Function.update h₂.fTable t0 ((ik, kUse) :: h₂.fTable t0),
                sessions := Function.update h₂.sessions t0 (h₂.sessions t0 ++ [ik]) }
      (if q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m then
         Function.update tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) (some kUse)
       else tbl)) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem_out z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((lookupLocalBucketF t0 ik).run h₁))
      ((simulateQ (lazyKeyImpl K) ((lookupSlotBucketLazy q m tL t0 ik).run h₂)).run tbl) := by
  unfold lookupLocalBucketF lookupSlotBucketLazy lookupSlotBucketGen
  simp only [StateT.run_bind, StateT.run_get, pure_bind, getKeyLazy]
  have hf_eq : h₁.fTable t0 = h₂.fTable t0 := by rw [hR.to_eq]; rfl
  cases hlk : (h₂.fTable t0).lookup ik with
  | some k =>
    simp only [hf_eq, hlk, StateT.run_pure, simulateQ_pure]
    exact EqDistRel.pure ⟨rfl, hR.mono hle⟩
  | none =>
    have hlk1 : (h₁.fTable t0).lookup ik = none := by rw [hf_eq]; exact hlk
    simp only [hlk1]
    by_cases hs : q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m
    · simp only [hs, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      rw [simulateQ_bind, sim_sampleT_lImpl]
      simp only [simulateQ_pure]
      exact eqDist_keySlot_fresh (hR.slot_fresh htH hlen) fun k => by simpa [hs] using hrem_upd k
    · simp only [hs, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure,
        simulateQ_bind, simulateQ_pure]
      refine (eqDist_sampleT_lazyKey (R := fun a b c => a = h₁ ∧ b = h₂ ∧ c = tbl) ⟨rfl, rfl, rfl⟩).bind ?_
      rintro ⟨k, _⟩ ⟨⟨k', _⟩, _⟩ ⟨rfl, rfl, rfl, rfl⟩
      exact EqDistRel.pure ⟨rfl, by simpa [hs] using hrem_upd k⟩

private theorem lazySlotRel_step_pos {T Sig K I : Type} {q m rem : ℕ} {tL : Option ℕ}
    {h₁ : LocalBucketState T Sig K I} {h₂ : LocalSlotBucketState T Sig K I} {tbl : ℕ → Option K}
    (hR : LazySlotRel q tL (rem + 1) h₁ h₂ tbl) {t0 : ℕ} (ht0 : 1 ≤ t0)
    (htH : healEpoch tL ≤ t0) (ik : I) (kUse : K) :
    LazySlotRel q tL rem
      { h₁ with fTable := Function.update h₁.fTable t0 ((ik, kUse) :: h₁.fTable t0) }
      { h₂ with fTable := Function.update h₂.fTable t0 ((ik, kUse) :: h₂.fTable t0),
                sessions := Function.update h₂.sessions t0 (h₂.sessions t0 ++ [ik]) }
      (if q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m then
         Function.update tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) (some kUse)
       else tbl) := by
  refine ⟨by rw [hR.to_eq]; rfl, by dsimp only; rw [Function.update_of_ne (by omega)]; exact hR.zero_le, fun τ hτ => ?_, fun sIdx hs => ?_⟩
  · dsimp only
    by_cases hτ0 : τ = t0
    · subst hτ0; simp only [Function.update_self, List.length_append, List.length_singleton]
      have := hR.pos_bound τ hτ; omega
    · rw [Function.update_of_ne hτ0]; have := hR.pos_bound τ hτ; omega
  · split_ifs at hs with hlt
    · by_cases heq : sIdx = q * (t0 - healEpoch tL) + (h₂.sessions t0).length
      · exact ⟨t0, (h₂.sessions t0).length, htH, by simp, heq⟩
      · rw [Function.update_of_ne heq] at hs
        obtain ⟨t1, j1, ht1, hj1, hs1⟩ := hR.tbl_dom sIdx hs
        refine ⟨t1, j1, ht1, ?_, hs1⟩
        dsimp only
        by_cases ht10 : t1 = t0
        · subst ht10; simp only [Function.update_self, List.length_append, List.length_singleton]; omega
        · rw [Function.update_of_ne ht10]; exact hj1
    · obtain ⟨t1, j1, ht1, hj1, hs1⟩ := hR.tbl_dom sIdx hs
      refine ⟨t1, j1, ht1, ?_, hs1⟩
      dsimp only
      by_cases ht10 : t1 = t0
      · subst ht10; simp only [Function.update_self, List.length_append, List.length_singleton]; omega
      · rw [Function.update_of_ne ht10]; exact hj1

private theorem healEpoch_le_of_inStage2BucketGen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (h : inStage2BucketGen 4 tL par t0 = true) : healEpoch tL ≤ t0 := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at h
  cases tL with
  | none => simp [healEpoch]
  | some l => simp only [decide_eq_true_eq] at h; simp only [healEpoch]; omega

private theorem rootSlotBucketLazy_eqDist {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (q m rem_in rem_out : ℕ) (hle : rem_out ≤ rem_in) (prng : PRFPRNG KR Sig I K) (qep : ℕ)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K)
    (hR : LazySlotRel q tL rem_in h₁ h₂ tbl)
    (hlen : inStage2BucketGen 4 tL par t0 = true → (h₂.sessions t0).length < q)
    (hrem_upd : inStage2BucketGen 4 tL par t0 = true → ∀ kUse, LazySlotRel q tL rem_out
      { h₁ with fTable := Function.update h₁.fTable t0 ((ik0, kUse) :: h₁.fTable t0) }
      { h₂ with fTable := Function.update h₂.fTable t0 ((ik0, kUse) :: h₂.fTable t0),
                sessions := Function.update h₂.sessions t0 (h₂.sessions t0 ++ [ik0]) }
      (if q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m then
         Function.update tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) (some kUse)
       else tbl)) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem_out z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((rootLocalBucket prng 4 qep tL par t0 pl ik0 σ0).run h₁))
      ((simulateQ (lazyKeyImpl K)
        ((rootSlotBucketLazy q m prng qep tL par t0 pl ik0 σ0).run h₂)).run tbl) := by
  unfold rootLocalBucket rootSlotBucketLazy rootSlotBucketGen
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR.mono hle⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL rem_in) hR).bind ?_
      rintro ⟨ir, h₁'⟩ ⟨⟨ir', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩
      refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL rem_in) hR').bind ?_
      rintro ⟨k, h₁''⟩ ⟨⟨k', h₂''⟩, tbl''⟩ ⟨rfl, hR''⟩
      exact EqDistRel.pure ⟨rfl, hR''.mono hle⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · have h3' : _root_.CryptoGames.SM.Construction.DeliverForge.inStage2BucketGen 4 tL par t0 = true := h3
        simp only [h3, h3', ↓reduceIte, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
        have htH := healEpoch_le_of_inStage2BucketGen4 h3
        refine (lookupSlotBucketLazy_eqDist q m rem_in rem_out hle tL t0 ik0 htH h₁ h₂ tbl hR
          (hlen h3) (hrem_upd h3)).bind ?_
        rintro ⟨k, h₁'⟩ ⟨⟨k', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩; exact EqDistRel.pure ⟨rfl, hR'⟩
      · have h3' : _root_.CryptoGames.SM.Construction.DeliverForge.inStage2BucketGen 4 tL par t0 = false :=
          Bool.eq_false_iff.mpr h3
        simp only [h3, h3', Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono hle⟩

private theorem hooksSlotBucketOptLazy_eqDist {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksEqDist (LazySlotRel q tL) (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
      (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) := by
  refine ⟨fun hle hR => hR.mono hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rem ctx Q t0 γ0 σ0 r0 h₁ h₂ tbl ht0 hR
    have hlc : h₁.lc = h₂.lc := by rw [hR.to_eq]; rfl
    have hcoins : ∀ coins h₁' h₂' tbl' (hR' : LazySlotRel q tL (rem + 1) h₁' h₂' tbl'),
        EqDistRel (fun (z₁ : Option (Γ × T × Sig × SS) × LocalBucketState T Sig K I)
            (z₂ : (Option (Γ × T × Sig × SS) × LocalSlotBucketState T Sig K I) × (ℕ → Option K)) =>
            z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
          (simulateQ lImpl ((do
            let c := cka.send γ0 coins
            let (σ', kVal) ← rootLocalBucket prng 4 qep tL par t0 (postLeak tL ctx) c.2.2 σ0
            modify fun (s : LocalBucketState T Sig K I) =>
              { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run h₁'))
          ((simulateQ (lazyKeyImpl K) ((do
            let c := cka.send γ0 coins
            let (σ', kVal) ← rootSlotBucketLazy q m prng qep tL par t0 (postLeak tL ctx) c.2.2 σ0
            modify fun (s : LocalSlotBucketState T Sig K I) =>
              { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run h₂')).run tbl') := by
      intro coins h₁' h₂' tbl' hR'
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      refine (rootSlotBucketLazy_eqDist q m (rem + 1) rem (Nat.le_succ rem) prng qep tL par t0
        (postLeak tL ctx) (cka.send γ0 coins).2.2 σ0 h₁' h₂' tbl' hR'
        (fun _ => by have := hR'.pos_bound t0 ht0; omega)
        (fun h3 k => lazySlotRel_step_pos hR' ht0 (healEpoch_le_of_inStage2BucketGen4 h3) _ k)).bind ?_
      rintro ⟨⟨σ', kVal⟩, h₁''⟩ ⟨⟨⟨σ'', kVal'⟩, h₂''⟩, tbl''⟩ ⟨heq, hR''⟩
      cases heq
      exact EqDistRel.pure ⟨rfl, ⟨by rw [hR''.to_eq]; rfl, hR''.zero_le, hR''.pos_bound, hR''.tbl_dom⟩⟩
    have hbody : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
        (simulateQ lImpl
          (((hooksLocalBucket cka prng fs 1 qep tL par).startSend ctx Q t0 γ0 σ0 r0).run h₁))
        ((simulateQ (lazyKeyImpl K)
          (((hooksSlotBucketOptLazy mode q m cka prng fs qep tL par).startSend ctx Q t0 γ0 σ0 r0).run h₂)).run tbl) := by
      simp only [hooksLocalBucket, hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind, hlc]
      have hgo : ∀ h₁' h₂' (hR' : LazySlotRel q tL (rem + 1) h₁' h₂' tbl),
          EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
            (simulateQ lImpl ((do
              let coins ← match r0 with
                | some c => pure c | none => StateT.lift (sampleT CCoins)
              let c := cka.send γ0 coins
              let (σ', kVal) ← rootLocalBucket prng 4 qep tL par t0 (postLeak tL ctx) c.2.2 σ0
              modify fun (s : LocalBucketState T Sig K I) =>
                { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
              return some (c.1, c.2.1, σ', fs.initSender kVal)).run h₁'))
            ((simulateQ (lazyKeyImpl K) ((do
              let coins ← match r0 with
                | some c => pure c | none => StateT.lift (sampleT CCoins)
              let c := cka.send γ0 coins
              let (σ', kVal) ← rootSlotBucketLazy q m prng qep tL par t0 (postLeak tL ctx) c.2.2 σ0
              modify fun (s : LocalSlotBucketState T Sig K I) =>
                { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
              return some (c.1, c.2.1, σ', fs.initSender kVal)).run h₂')).run tbl) := fun h₁' h₂' hR' => by
        rcases r0 with _ | coins
        · rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, simulateQ_bind, StateT.run_bind]
          refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL (rem + 1)) hR').bind ?_
          rintro ⟨c, h₁''⟩ ⟨⟨c', h₂''⟩, tbl''⟩ ⟨rfl, hR''⟩; exact hcoins c h₁'' h₂'' tbl'' hR''
        · exact hcoins coins h₁' h₂' tbl hR'
      by_cases hcond : (postLeak tL ctx && h₂.lc.isNone && decide (healEpoch tL < t0)) = true
      · simp only [hcond, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind]
        exact hgo _ _ ⟨by rw [hR.to_eq]; rfl, hR.zero_le, hR.pos_bound, hR.tbl_dom⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact hgo h₁ h₂ hR
    cases mode with | none => exact hbody | some g => cases g <;> exact hbody
  · intro rem ctx Q t0 γ0 σ0 tn0 h₁ h₂ tbl ht0 hR
    have hcache : h₁.cache t0 = h₂.cache t0 := by rw [hR.to_eq]; rfl
    have hmiss_eq : ∀ (hM_f : (mode == some true) = false),
        EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
          (simulateQ lImpl ((if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
              if tL.isSome && t0 = healEpoch tL then return none
              else if postLeak tL ctx then
                let kk := cka.receive γ0 tn0; let p := prng.up σ0 kk.2
                return some (some (kk.1, p.1, fs.initReceiver p.2))
              else do
                let kk := cka.receive γ0 tn0; let k' ← lookupLocalBucketF t0 kk.2
                return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
            else return some none : HM _ _ _).run h₁))
          ((simulateQ (lazyKeyImpl K) ((if mode == some true then
              if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 && (tL.isSome && decide (t0 = healEpoch tL)) then
                return none else return some none
            else if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
              if tL.isSome && t0 = healEpoch tL then return none
              else if postLeak tL ctx then
                let kk := cka.receive γ0 tn0; let p := prng.up σ0 kk.2
                return some (some (kk.1, p.1, fs.initReceiver p.2))
              else do
                let kk := cka.receive γ0 tn0; let k' ← lookupSlotBucketLazy q m tL t0 kk.2
                return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
            else return some none : HM _ _ _).run h₂)).run tbl) := by
      intro hM_f; simp only [hM_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hbg : (!(qep + 1 < t0) && inStage2Bucket 1 tL par t0) = true
      · simp only [hbg, ↓reduceIte]
        have hbk : inStage2BucketGen 4 tL par t0 = true := (Bool.and_eq_true_iff.mp hbg).2
        by_cases htH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · simp only [htH, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
        · by_cases hpl : postLeak tL ctx = true
          · simp only [htH, hpl, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
          · simp only [htH, hpl, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
              simulateQ_bind, simulateQ_pure]
            have hleH := healEpoch_le_of_inStage2BucketGen4 hbk
            have hlen : (h₂.sessions t0).length < q := by have := hR.pos_bound t0 ht0; omega
            refine (lookupSlotBucketLazy_eqDist q m (rem + 1) rem (Nat.le_succ rem) tL t0
              (cka.receive γ0 tn0).2 hleH h₁ h₂ tbl hR hlen
              (fun k => lazySlotRel_step_pos hR ht0 hleH _ k)).bind ?_
            rintro ⟨k, h₁'⟩ ⟨⟨k', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩; exact EqDistRel.pure ⟨rfl, hR'⟩
      · simp only [hbg, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
    have hnon_true : (mode == some true) = false →
        EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
          (simulateQ lImpl
            (((hooksLocalBucket cka prng fs 1 qep tL par).startRecv ctx Q t0 γ0 σ0 tn0).run h₁))
          ((simulateQ (lazyKeyImpl K)
            (((hooksSlotBucketOptLazy mode q m cka prng fs qep tL par).startRecv ctx Q t0 γ0 σ0 tn0).run h₂)).run tbl) :=
      fun hM_f => by
        simp only [hooksLocalBucket, hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind, hcache]
        cases h₂.cache t0 with
        | none => exact hmiss_eq hM_f
        | some val =>
          rcases val with ⟨Tc, σc, kVal⟩; by_cases hT : Tc = tn0
          · simp only [hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
          · simp only [hT, ↓reduceIte]; exact hmiss_eq hM_f
    cases mode with
    | none => exact hnon_true rfl
    | some g =>
      cases g with
      | false => exact hnon_true rfl
      | true =>
        have hst : inStage2Bucket 1 tL par t0 = inStage2BucketGen 4 tL par t0 := rfl
        simp only [hooksLocalBucketOpt, hooksLocalBucketMain, hooksSlotBucketOptLazy, hst,
          StateT.run_bind, StateT.run_get, pure_bind, hcache, beq_self_eq_true, ↓reduceIte]
        have hmain_none : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
            (simulateQ lImpl
              ((if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 && (tL.isSome && decide (t0 = healEpoch tL)) then
                  return none else return some none :
                HM _ _ (Option (Option (Γ × Sig × RS)))).run h₁))
            ((simulateQ (lazyKeyImpl K)
              ((if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 && (tL.isSome && decide (t0 = healEpoch tL)) then
                  return none else return some none :
                HM _ _ (Option (Option (Γ × Sig × RS)))).run h₂)).run tbl) := by
          split_ifs <;> (simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩)
        cases h₂.cache t0 with
        | none => exact hmain_none
        | some val =>
          rcases val with ⟨Tc, σc, kVal⟩; by_cases hT : Tc = tn0
          · simp only [hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
          · simp only [hT, ↓reduceIte]; exact hmain_none
  · intro _ _ _ _ _ _ _ _ _ _ _ hR
    cases mode with | none => exact EqDistRel.pure ⟨rfl, hR⟩ | some g => cases g <;> exact EqDistRel.pure ⟨rfl, hR⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ hR
    cases mode with | none => exact EqDistRel.pure ⟨rfl, hR⟩ | some g => cases g <;> exact EqDistRel.pure ⟨rfl, hR⟩
  · intro _ _ _ _; cases mode with | none => exact ⟨_, rfl, rfl⟩ | some g => cases g <;> exact ⟨_, rfl, rfl⟩
  · intro rem ctx Q vp h₁ h₂ tbl hR
    have hlc : h₁.lc = h₂.lc := by rw [hR.to_eq]; rfl
    have hrev : EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem z₁.2 z₂.1.2 z₂.2)
        (simulateQ lImpl (((hooksLocalBucket cka prng fs 1 qep tL par).reveal ctx Q vp).run h₁))
        ((simulateQ (lazyKeyImpl K) ((do
          let tH := healEpoch tL; let e := vp.tcur; let pl := postLeak tL ctx; let h0 ← get
          if !pl && h0.lc.isNone && !(e < tH) then modify fun s => { s with lc := some e }
          return some (realParty vp vp.γ vp.root vp.vS vp.vR) : HM _ _ _).run h₂)).run tbl) := by
      simp only [hooksLocalBucket, StateT.run_bind, StateT.run_get, pure_bind, hlc]
      by_cases hc : (!postLeak tL ctx && h₂.lc.isNone && !decide (vp.tcur < healEpoch tL)) = true
      · simp only [hc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, ⟨by rw [hR.to_eq]; rfl, hR.zero_le, (hR.mono (Nat.le_succ rem)).pos_bound, hR.tbl_dom⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
    cases mode with
    | none => exact hrev
    | some g =>
      cases g with
      | false =>
        simp only [hooksLocalBucketOpt, hooksLocalBucketForgedHdr, hooksSlotBucketOptLazy,
          beq_self_eq_true, Bool.true_and]
        by_cases hfg : (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) = true
        · simp only [hfg, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
        · have hfg_f : (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) = false :=
            Bool.eq_false_iff.mpr hfg
          have hnot : (!decide (vp.tcur < healEpoch tL)) = false := by
            simp only [Bool.or_eq_true, not_or] at hfg; exact Bool.eq_false_iff.mpr hfg.1
          simp only [hfg_f, Bool.false_eq_true, ↓reduceIte]
          simp only [StateT.run_bind, StateT.run_get, hnot, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure]
          exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
      | true => exact hrev

private theorem localAuthDFPaperBucketOpt_evalDist_eq_lazy
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hq0 : 0 < q) (mode : Option Bool) (m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] =
      𝒟[Prod.fst <$> (simulateQ (lazyKeyImpl K)
        (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A)).run (fun _ => none)] := by
  have hL : localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A =
      bucketRawOut 3 tL <$> simulateQ lImpl
        (engRunDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket
          (initLocalBucket cka prng fs lam 4 qep tL par) {} false A) := by
    cases mode with
    | none => exact localAuthDFPaperBucketRaw_eq_map cka prng fs lam 1 qep tL par A
    | some g => cases g <;>
      (simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode, localAuthDFPaperBucketSplit,
        localAuthDFPaperBucketMain, localAuthDFPaperBucketForgedHdr, hooksLocalBucketOpt,
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
       rw [map_eq_bind_pure_comp]; congr 1; funext r; rcases r with _ | ⟨_, _, _ | _⟩ <;> rfl)
  rw [hL]
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := by
    unfold MakesAtMostQueriesDF at hq; convert hq using 1; funext x; rcases x with _ | _ <;> rfl
  have hrel : EqDistRel (fun b₁ b₂ => b₁ = b₂.1) (bucketRawOut 3 tL <$> simulateQ lImpl
        (engRunDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket
          (initLocalBucket cka prng fs lam 4 qep tL par) {} false A))
      ((simulateQ (lazyKeyImpl K)
        (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A)).run (fun _ => none)) := by
    unfold localSlotBucketOptProg engRunDFPaperBucketMode initLocalBucket initSlotBucketLazy initSlotBucketGen
    simp only [map_eq_bind_pure_comp, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, sim_sampleT_lImpl]
    rw [sim_sampleT_lazyKey]; simp only [bind_assoc, pure_bind]
    have hEq := hooksSlotBucketOptLazy_eqDist (M := M) (E := E) mode q m cka prng fs qep tL par
    have hcont : ∀ (σ : Sig) (kVal : K) (kc : KC)
        (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K),
        LazySlotRel q tL q h₁ h₂ tbl →
        let vp := mkParties (cka.initA kc) (cka.initB kc) σ (fs.initSender kVal) (fs.initReceiver kVal)
        let stInit : Party → VP Γ T Sig SS RS := fun P => match P with | .A => vp.1 | .B => vp.2
        EqDistRel (fun (b₁ : Bool) (b₂ : Bool × (ℕ → Option K)) => b₁ = b₂.1) (simulateQ lImpl
            ((simulateQ (implEDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket) A).run
              ({ g := { st := stInit, b := false }, h := h₁ }, none)) >>= fun z => pure (bucketRawOut 3 tL (some z)))
          ((simulateQ (lazyKeyImpl K)
            ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) A).run
              ({ g := { st := stInit, b := false }, h := h₂ }, none))).run tbl >>= fun p => pure (bucketRawOut 3 tL (some p.1), p.2)) := by
      intro σ kVal kc h₁ h₂ tbl hR vp stInit
      refine (hEq.implEDFPaperBucketMode_eqDist 3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
        (mode != some false) isHonestHdrLocalBucket isHonestHdrSlotBucket
        (fun _ _ _ _ hdr hR' => by rw [hR'.to_eq]; rfl) q A hq' _ false none h₁ h₂ tbl hR).bind ?_
      rintro ⟨u₁, es₁, we₁⟩ ⟨⟨u₂, es₂, we₂⟩, tbl'⟩ ⟨hu, hg, hab, hwe⟩
      subst hu; subst hwe
      refine EqDistRel.pure ?_
      cases we₁ with
      | none => rfl
      | some w => simp only [bucketRawOut]; rw [hg, hab]
    have hR0 : LazySlotRel q tL q ({} : LocalBucketState T Sig K I) ({} : LocalSlotBucketState T Sig K I) (fun _ => none) :=
      ⟨rfl, by simp, fun _ _ => by simp, fun _ h => (h rfl).elim⟩
    refine EqDistRel.bind (R := Eq) (fun _ _ hg => evalDist_bind_congr _ _ _ fun x => hg x x rfl) fun kr kr' hkr => ?_
    subst hkr
    rw [sim_sampleT_lazyKey]; simp only [bind_assoc, pure_bind]
    refine EqDistRel.bind (R := Eq) (fun _ _ hg => evalDist_bind_congr _ _ _ fun x => hg x x rfl) fun kc kc' hkc => ?_
    subst hkc
    refine (rootSlotBucketLazy_eqDist q m q q le_rfl prng qep tL par 0 false lam (prng.init kr)
        {} {} (fun _ => none) hR0 (fun _ => by simpa using hq0) (fun h3 kUse => by
          have htH := healEpoch_le_of_inStage2BucketGen4 h3
          refine ⟨rfl, by simp; omega, fun τ hτ => by simp [Function.update_of_ne (by omega : τ ≠ 0)], ?_⟩
          intro sIdx hs; split_ifs at hs with hlt
          · by_cases heq : sIdx = 0
            · exact ⟨0, 0, htH, by simp, by simp [heq]⟩
            · simp [Function.update_of_ne heq] at hs
          · simp at hs)).bind ?_
    rintro ⟨⟨σ, kVal⟩, h₁⟩ ⟨⟨⟨σ', kVal'⟩, h₂⟩, tbl'⟩ ⟨heq, hR1⟩
    cases heq; exact hcont σ kVal kc h₁ h₂ tbl' hR1
  simpa [id_map] using hrel.evalDist_eq id Prod.fst (fun _ _ h => h)

private theorem sim_fixed_sampleT {K α : Type} [SampleableType α] (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α) = ($ᵗ α : ProbComp α) := by
  suffices h : ∀ oa : ProbComp α,
      simulateQ (keySlotFixedImpl ks) (liftM oa : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) = oa from h _
  intro oa; induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    change simulateQ (keySlotFixedImpl ks)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inl t)) : OracleComp _ _) >>=
        fun u => (liftM (k u) : OracleComp _ α)) = _
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, keySlotFixedImpl,
      QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    exact bind_congr fun u => ih u

private theorem sim_fixed_lookupSlotBucketLazy {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) (tL : Option ℕ) (t0 : ℕ) (ik : I) (h : LocalSlotBucketState T Sig K I) :
    simulateQ (keySlotFixedImpl ks) ((lookupSlotBucketLazy q m tL t0 ik).run h) =
      simulateQ lImpl ((lookupSlotBucketAt q m ks tL t0 ik).run h) := by
  unfold lookupSlotBucketLazy lookupSlotBucketAt lookupSlotBucketGen
  simp only [StateT.run_bind, StateT.run_get, pure_bind, getKeyLazy, getKeyAt]
  cases (h.fTable t0).lookup ik with
  | some k => simp only [StateT.run_pure, simulateQ_pure]
  | none =>
    dsimp only
    by_cases hs : q * (t0 - healEpoch tL) + (h.sessions t0).length < m
    · simp only [hs, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
      erw [simulateQ_query_bind]
    · simp only [hs, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_fixed_sampleT, sim_sampleT_lImpl]

private theorem sim_fixed_rootSlotBucketLazy {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) (h : LocalSlotBucketState T Sig K I) :
    simulateQ (keySlotFixedImpl ks) ((rootSlotBucketLazy q m prng qep tL par t0 pl ik0 σ0).run h) =
      simulateQ lImpl ((rootSlotBucketAt q m ks prng qep tL par t0 pl ik0 σ0).run h) := by
  unfold rootSlotBucketLazy rootSlotBucketAt rootSlotBucketGen
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_pure, sim_fixed_sampleT, sim_sampleT_lImpl]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          sim_fixed_lookupSlotBucketLazy]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]

private theorem sim_fixed_localSlotBucketOptProg {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    simulateQ (keySlotFixedImpl ks) (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A) =
      localSlotBucketOptAt mode q m ks cka prng fs lam qep tL par A := by
  have hSend : ∀ ctx Q t0 γ0 σ0 r0 h,
      simulateQ (keySlotFixedImpl ks) (((hooksSlotBucketOptLazy mode q m cka prng fs qep tL par).startSend ctx Q t0 γ0 σ0 r0).run h) =
      simulateQ lImpl (((hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par).startSend ctx Q t0 γ0 σ0 r0).run h) := by
    intro ctx Q t0 γ0 σ0 r0 h
    simp only [hooksSlotBucketOptLazy, hooksSlotBucketOptAt, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> rcases r0 with _ | c <;>
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_pure, sim_fixed_sampleT, sim_sampleT_lImpl, sim_fixed_rootSlotBucketLazy]
  have hRecv : ∀ ctx Q t0 γ0 σ0 tn0 h,
      simulateQ (keySlotFixedImpl ks) (((hooksSlotBucketOptLazy mode q m cka prng fs qep tL par).startRecv ctx Q t0 γ0 σ0 tn0).run h) =
      simulateQ lImpl (((hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par).startRecv ctx Q t0 γ0 σ0 tn0).run h) := by
    intro ctx Q t0 γ0 σ0 tn0 h
    simp only [hooksSlotBucketOptLazy, hooksSlotBucketOptAt, StateT.run_bind, StateT.run_get, pure_bind]
    cases h.cache t0 with
    | none =>
      split_ifs <;> simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, sim_fixed_lookupSlotBucketLazy]
    | some val =>
      rcases val with ⟨Tc, σc, kVal⟩
      by_cases hT : Tc = tn0
      · simp only [hT, ↓reduceIte, StateT.run_pure, simulateQ_pure]
      · simp only [hT, ↓reduceIte]
        split_ifs <;> simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, sim_fixed_lookupSlotBucketLazy]
  have hRev : ∀ ctx Q vp h,
      simulateQ (keySlotFixedImpl ks) (((hooksSlotBucketOptLazy mode q m cka prng fs qep tL par).reveal ctx Q vp).run h) =
      simulateQ lImpl (((hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par).reveal ctx Q vp).run h) := by
    intro ctx Q vp h; simp only [hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
    split_ifs
    · simp only [StateT.run_pure, simulateQ_pure]
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
  have hvSend : ∀ ctx Q vp m_msg pair r0 h,
      simulateQ (keySlotFixedImpl ks) ((vSend (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) ctx Q vp m_msg pair r0).run h) =
      simulateQ lImpl ((vSend (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par) ctx Q vp m_msg pair r0).run h) := by
    intro ctx Q vp m_msg pair r0 h; unfold vSend; by_cases hs : vp.id.sendsIn (vp.tcur + 1) = true
    · simp only [hs, ↓reduceIte, StateT.run_bind, simulateQ_bind, hSend]
      refine bind_congr fun z => ?_; rcases z.1 with _ | ⟨_, _, _, _⟩ <;> simp [hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; cases hv : vp.vS <;>
        simp [hv, hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
  have hvRecv : ∀ ctx Q vp c rec h,
      simulateQ (keySlotFixedImpl ks) ((vRecv (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) ctx Q vp c rec).run h) =
      simulateQ lImpl ((vRecv (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par) ctx Q vp c rec).run h) := by
    intro ctx Q vp c rec h; unfold vRecv
    by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
    · simp only [hbad, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]; by_cases hc1 : c.1.1 = vp.tcur + 1
      · simp only [hc1, ↓reduceIte]; cases c.1.2 with
        | none => simp only [StateT.run_pure, pure_bind, simulateQ_pure]
        | some Tn =>
          simp only [StateT.run_bind, simulateQ_bind, hRecv]
          refine bind_congr fun z => ?_; rcases z.1 with _ | (_ | ⟨_, _, rs⟩)
          · simp [hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
          · simp [hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
          · dsimp only [hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
            cases hr : fs.receive rs c.1 c.2 <;> simp [hr]
      · simp only [hc1, ↓reduceIte, pure_bind]
        generalize vp.vR c.1.1 = ov; cases ov with
        | none => simp only [StateT.run_pure, simulateQ_pure]
        | some rs =>
          simp only [hooksSlotBucketOptLazy, hooksSlotBucketOptAt, pure_bind]
          generalize fs.receive rs c.1 c.2 = or; cases or <;> simp only [StateT.run_pure, simulateQ_pure]
  have hRaw : ∀ qr es,
      simulateQ (keySlotFixedImpl ks) (((implEDFPaperBucketRaw (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) 3 qep fs.maxSkip (bucketAuthCfg 1 tL par)) (.inr qr)).run es) =
      simulateQ lImpl (((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par) 3 qep fs.maxSkip (bucketAuthCfg 1 tL par)) (.inr qr)).run es) := by
    intro qr es; rcases qr with ((((⟨P, m_msg, r0⟩ | ⟨P, m0, m1, r0⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, transmitEBucket,
        StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · cases es.g.epMgmt 3 qep P r0.isSome with
        | none => simp only [StateT.run_pure, simulateQ_pure]
        | some s1 =>
          simp only [liftH_run_eq, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, hvSend]
          refine bind_congr fun z => ?_; rcases z.1 with _ | ⟨_, _⟩ <;> simp [abortE]
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, challEBucket, StateT.run_pure, simulateQ_pure]
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · cases es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure, simulateQ_pure]
        | some r0 =>
          simp only [liftH_run_eq, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, hvRecv]
          refine bind_congr fun z => ?_; rcases z.1 with _ | (_ | ⟨_, _, _, _⟩)
          · simp [abortE]
          · split_ifs <;> simp [StateT.run_map, StateT.run_modify, StateT.run_pure, simulateQ_pure]
          · simp [commitE, hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · simp only [liftH_run_eq, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, hvRecv]
        refine bind_congr fun z => ?_; rcases z.1 with _ | (_ | ⟨_, _, _, _⟩)
        · simp [abortE]
        · simp [StateT.run_pure, simulateQ_pure]
        · simp only [commitE, hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
          split_ifs <;> simp [StateT.run_bind, StateT.run_map, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · simp only [liftH_run_eq, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, hRev]
        refine bind_congr fun z => ?_; rcases z.1 with _ | _ <;> simp [abortE]
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]
      · cases es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure, simulateQ_pure]
        | some r0 =>
          dsimp only; split_ifs
          · simp only [StateT.run_pure, simulateQ_pure]
          · simp only [liftH_run_eq, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, hvRecv]
            refine bind_congr fun z => ?_; rcases z.1 with _ | (_ | ⟨_, _, _, _⟩)
            · simp [abortE]
            · simp [StateT.run_pure, simulateQ_pure]
            · simp only [commitE, hooksSlotBucketOptLazy, hooksSlotBucketOptAt]
              split_ifs <;> simp [StateT.run_bind, StateT.run_map, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
  have hRun : ∀ (gMain : Bool) {α : Type} (oa : OracleComp (unifSpec + specDF
        (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α) st,
      simulateQ (keySlotFixedImpl ks)
        ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) gMain isHonestHdrSlotBucket) oa).run st) =
      simulateQ lImpl
        ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) gMain isHonestHdrSlotBucket) oa).run st) := by
    intro gMain α oa; induction oa using OracleComp.inductionOn with
    | pure a => intro st; simp only [simulateQ_pure, StateT.run_pure]
    | query_bind t k ih =>
      rintro ⟨es, we⟩
      rw [simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, StateT.run_bind, simulateQ_bind, simulateQ_bind]
      rcases t with n | qr
      · cases gMain <;> (
          simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, Bool.false_eq_true, ↓reduceIte,
            implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE, StateT.run_mk, StateT.run_lift,
            bind_assoc, pure_bind, simulateQ_bind, keySlotFixedImpl,
            lImpl, simulateQ_pure]
          exact bind_congr fun u => ih u _)
      · cases gMain <;> (
          simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, Bool.false_eq_true, ↓reduceIte,
            StateT.run_mk, bind_assoc, simulateQ_bind, hRaw]
          exact bind_congr fun z => ih z.1 _)
  unfold localSlotBucketOptProg localSlotBucketOptAt engRunDFPaperBucketMode initSlotBucketLazy initSlotBucketAt initSlotBucketGen
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, simulateQ_bind]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
    simulateQ_bind, simulateQ_pure, sim_fixed_sampleT, sim_sampleT_lImpl, sim_fixed_rootSlotBucketLazy]
  refine bind_congr fun kr => bind_congr fun kc => bind_congr fun z => ?_
  rw [hRun]; simp only [Function.comp_apply, simulateQ_pure]

private theorem localAuthDFPaperBucketOpt_evalDist_eq_sampleVec
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hq0 : 0 < q) (mode : Option Bool) (k0 : K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (m : ℕ) :
    𝒟[sampleVec ($ᵗ K : ProbComp K) k0 m >>= fun ks =>
        localSlotBucketOptAt mode q m ks cka prng fs lam qep tL par A] =
      𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] := by
  symm
  rw [localAuthDFPaperBucketOpt_evalDist_eq_lazy hq0 mode m cka prng fs lam qep tL par A hq]
  rw [keySlot_lazy_eq_eager k0 m _ (localSlotBucketOptProg_offRange mode q m cka prng fs lam qep tL par A hq)]
  refine evalDist_bind_congr _ _ _ fun ks => congrArg evalDist ?_
  rw [simulateQ_sessLift_keySlotImpl_fst, sim_fixed_localSlotBucketOptProg]

end SeedAlignment

private theorem redFSAuthDFPaperMultiBucket_offRange_raw
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 := by
  apply isQueryBoundP_sessOffRange_of_ge_zero
  intro idx hidx
  convert
    Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero
      ℓ Pt C Dh encPt encT idOf lam q 1 4 qep (by decide) tL par la A hq idx (Or.inr (Or.inl hidx))
    using 1
  funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

/-! ### Independent Sub-Lemmas -/

/-- Sub-lemma 1 (Lazy-to-eager slot key pre-sampling): When `0 < q` and `MakesAtMostQueriesDF A q`,
pre-sampling `m` uniform session keys `ks ← sampleVec ($ᵗ K) k0 m` and feeding active bucket slots
`< m` from `ks` upper-bounds `localAuthDFPaperBucketOpt`. -/
private theorem localAuthBucketOpt_le_sampleVec {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (k0 : K)
    (q m qep : ℕ) (hq_pos : 0 < q) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] {true} ≤
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 m >>= fun ks =>
          localSlotBucketOptAt mode q m ks cka prng fs lam qep tL par A] {true} := by
  exact le_of_eq (congrArg (fun μ => μ {true})
    (localAuthDFPaperBucketOpt_evalDist_eq_sampleVec hq_pos mode k0 cka prng fs lam qep tL par A hq m).symm)

/-- Sub-lemma 2 (Mode-split multi-session `sessOffRange` `0`-query bound): Under
`0 < q` and `MakesAtMostQueriesDF A q`, `redFSAuthDFPaperMultiBucketMode` never queries session index
`≥ ((qep + 2) - healEpoch tL) * q`. -/
private theorem redFSAuthDFPaperMultiBucketMode_offRange
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qep : ℕ) (hq_pos : 0 < q) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep gMain la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 :=
  redFSAuthDFPaperMultiBucketMode_sessOffRange_zero_gen hq_pos
    (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep gMain tL par la A hq

section W7PerKeyCoupling

open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames.FSAEAD (withPub RatchetSenderState RatchetReceiverState fromAEADPRG
  ReceiveResult transmitImpl corruptSenderImpl deliverImpl injectImpl)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt HState DG transmitHWith corruptSenderH deliverH
  injectH SpecialOps)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (WFSeed SyncRM SyncRML syncRML_init mkRState keyAt
  inject_syncRML_of_not_lookahead)
open _root_.CryptoGames.FSAEAD.Thm5On (InTransitOk inTransitOk_of_injectH_not_lookahead
  inTransitOk_of_injectH_lookahead_none pure_eq_iff)
open _root_.CryptoGames.LibsignalSession (SignalRoundTripShort rustLenBound)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeOne
  leOne_of_lhs_zero leOne_bind leOne_bind_dummy_loc
  leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one
  lFS_initSender_eq lFS_initReceiver_eq lFS_send_eq lFS_receive_eq
  pubFsMultiImpl_inl_run pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run
  injectL_lookahead_some_accepted)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (ActiveSessInv
  authLosingConditionsAvoided_congr
  activeSessInv_init activeSessInv_to_phase2 activeSessInv_matched_iff
  activeSessInv_corruptSender activeSessInv_transmit activeSessInv_deliver
  activeSessInv_inject_phase2 activeSessInv_inject_phase1)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (CompUnhealed
  compUnhealed_init compUnhealed_epMgmt compUnhealed_record compUnhealed_accept
  compUnhealed_afterCorr trivial_eq_false_of_healed)

private def w7SendMsgsOkDF {St Msg Coins C α : Type} (ok : Msg → Bool)
    (A : OracleComp (unifSpec + specDF St Msg Coins C) α) : Prop :=
  A.IsQueryBoundP (fun t => badSendMsgDF (St := St) (Coins := Coins) (C := C) ok t = true) 0

private def hooksFSMultiDFBucketOpt {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool) :
    Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ) :=
  match mode with
  | none => hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la
  | some gMain => hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la


private def dfHaltedRet {Γ T Sig SS RS M CCoins E : Type} : (qr : (specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) →
    (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range (.inr qr)
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem implEDFPaperBucketRaw_halted_inr_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg)
      (.inr qr)).run es = pure (dfHaltedRet qr, es) := by
  rcases qr with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · simp only [implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, challEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, deliverE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, Bool.true_or, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, Bool.true_or, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr,
      dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind, hhalt, ↓reduceIte, StateT.run_pure]

private theorem implEDFPaperBucketMode_inl_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (n : unifSpec.Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inl n)).run (es, we) =
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl n)) :
          OracleComp (unifSpec + tspec) (Fin (n + 1))) >>=
        fun u => pure (u, (es, we))) := by
  have hnot : ∀ b : Bool, (!b && b) = false := fun b => by cases b <;> rfl
  cases gMain <;>
    (simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, implEDFPaperBucketRaw,
      coinsE, QueryImpl.add_apply_inl, StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind,
      ↓reduceIte, Bool.false_eq_true, hnot]; rfl)

private theorem implEDFPaperBucketMode_halted_inr_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, we) =
      pure (dfHaltedRet qr, (es, we)) := by
  have hraw := implEDFPaperBucketRaw_halted_inr_run hk Δ qep maxSkip cfg qr es hhalt
  have hnot : ∀ b : Bool, (!b && b) = false := fun b => by cases b <;> rfl
  cases gMain <;>
    simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, StateT.run_mk, hraw,
      pure_bind, ↓reduceIte, Bool.false_eq_true, hnot]

private theorem df_halted_leOne {Γ CCoins T Sig SS RS M E HSLoc HSM σM : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hkM : Hooks (FSMultiSpec SS RS T M E) HSM Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (tL : Option ℕ)
    (isHonestLoc : HSLoc → Header T → Bool) (isHonestM : HSM → Header T → Bool)
    (implM : QueryImpl (unifSpec + FSMultiSpec SS RS T M E) (StateT σM ProbComp))
    (hImplM_inl : ∀ (n : ℕ) (s : σM), (implM (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc)
    (esM : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) HSM)
    (winEp : Option ℕ) (sM : σM)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort)
    (hwin : esM.g.win = esLoc.g.win)
    (hleaks : esM.g.leaks = esLoc.g.leaks)
    (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne (simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc Δ qep maxSkip cfg gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket Δ tL (es, we))
      (Prod.fst <$> (simulateQ implM do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkM Δ qep maxSkip cfg gMain isHonestM) oa).run (esM, winEp)
        return authOutBucket Δ tL (es, we)).run sM) := by
  have hhaltM : (esM.abort || esM.g.win) = true := by rw [habort, hwin]; exact hhalt
  induction oa using OracleComp.inductionOn generalizing sM with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, LeOne]
    have hout : authOutBucket Δ tL (esLoc, winEp) = authOutBucket Δ tL (esM, winEp) := by
      cases winEp with
      | none => rfl
      | some tWin =>
        simp only [authOutBucket, authOut]
        rw [habort, hwin, authLosingConditionsAvoided_congr Δ tL tWin esLoc.g esM.g
          hleaks.symm hcorrs.symm]
    rw [hout]
  | query_bind q k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc n esLoc winEp,
        implEDFPaperBucketMode_inl_run hkM Δ qep maxSkip cfg gMain isHonestM n esM winEp,
        simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind, StateT.run_pure, hImplM_inl,
        bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u sM
    · rw [implEDFPaperBucketMode_halted_inr_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc qr esLoc winEp hhalt,
        implEDFPaperBucketMode_halted_inr_run hkM Δ qep maxSkip cfg gMain isHonestM qr esM winEp hhaltM]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (dfHaltedRet qr) sM

private theorem df_halted_cLoc_zero {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (tL : Option ℕ)
    (isHonestLoc : HSLoc → Header T → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc) (winEp : Option ℕ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (hout : authOutBucket Δ tL (esLoc, winEp) = false) :
    𝒟[simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc Δ qep maxSkip cfg gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket Δ tL (es, we)] {true} = 0 := by
  apply evalDist_bool_eq_zero_of_true_not_mem
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    simp [simulateQ_pure, StateT.run_pure, hout]
  | query_bind q k ih =>
    intro hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind] at hsup
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc n esLoc winEp,
        simulateQ_query_bind] at hsup
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, bind_assoc, pure_bind, mem_support_bind_iff] at hsup
      obtain ⟨u, _, hu⟩ := hsup
      exact ih u hu
    · rw [implEDFPaperBucketMode_halted_inr_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc qr esLoc winEp hhalt] at hsup
      simp only [simulateQ_pure, pure_bind] at hsup
      exact ih (dfHaltedRet qr) hsup

private theorem df_lfWin_aborted_eq_one {Γ CCoins T I K Sig SS RS M E σL : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkL : Hooks (FSMultiSpec SS RS T M E)
      (FSMultiDFBucketState T Sig K I E) Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonestL : FSMultiDFBucketState T Sig K I E → Header T → Bool)
    (implL : QueryImpl (unifSpec + FSMultiSpec SS RS T M E) (StateT σL ProbComp))
    (hImplL_inl : ∀ (n : ℕ) (s : σL), (implL (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esL : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T Sig K I E))
    (winEpL : Option ℕ) (sL : σL) (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    𝒟[Prod.fst <$> (simulateQ implL do
        let (_, es, _) ← (simulateQ (implEDFPaperBucketMode
          hkL Δ qep maxSkip cfg gMain isHonestL) oa).run (esL, winEpL)
        return es.h.lfWin).run sL] {true} = 1 := by
  have hhaltL : (esL.abort || esL.g.win) = true := by simp [habort]
  induction oa using OracleComp.inductionOn generalizing sL with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, hlf]
  | query_bind q k ih =>
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkL Δ qep maxSkip cfg gMain isHonestL n esL winEpL,
        simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, hImplL_inl, bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (1 : ℝ≥0∞) ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u sL
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    · rw [implEDFPaperBucketMode_halted_inr_run hkL Δ qep maxSkip cfg gMain isHonestL qr esL winEpL hhaltL]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (dfHaltedRet qr) sL

private theorem liftH_mem_support_g_eq {Γv T Sv SSv RSv M E HS α : Type} (hm : HM nilSpec HS α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    {z : α × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hz : z ∈ support (simulateQ lImpl ((liftH hm).run es))) :
    z.2.g = es.g ∧ z.2.abort = es.abort := by
  dsimp only [liftH, StateT.run] at hz
  simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨⟨_, _⟩, _, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem vRecv_mem_support_epoch_eq {Γ T Sig SS RS M E CCoins HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (h0 : HSLoc)
    {st' : VP Γ T Sig SS RS} {t' i' : ℕ} {m' : M} {h1 : HSLoc}
    (hz : (some (some (st', t', i', m')), h1) ∈ support (simulateQ lImpl
        ((vRecv hkLoc ctx P vp c rec).run h0))) :
    t' = c.1.1 := by
  unfold vRecv at hz
  by_cases hcond : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp [hcond] at hz
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hc1 : c.1.1 = vp.tcur + 1
    · rw [← hc1] at hz
      simp only [↓reduceIte] at hz
      cases htn : c.1.2 with
      | none => simp [htn] at hz
      | some Tn =>
        simp only [htn, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨sr, h_mid1⟩, _, hz1⟩
        rcases sr with _ | (_ | ⟨γ', σ', rs⟩)
        · simp at hz1
        · simp at hz1
        · simp only [StateT.run_bind, pure_bind, Function.update_self,
            simulateQ_bind, mem_support_bind_iff] at hz1
          rcases hz1 with ⟨⟨fso, _⟩, _, hz3⟩
          rcases fso with _ | (_ | ⟨_, _, _⟩)
          · simp at hz3
          · simp at hz3
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq, Option.some.injEq] at hz3
            exact hz3.1.2.1
    · simp only [hc1, ↓reduceIte, pure_bind] at hz
      cases hs1 : vp.vR c.1.1 with
      | none => simp [hs1] at hz
      | some v =>
        simp only [hs1, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨fso, _⟩, _, hz3⟩
        rcases fso with _ | (_ | ⟨_, _, _⟩)
        · simp at hz3
        · simp at hz3
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq, Option.some.injEq] at hz3
          exact hz3.1.2.1

private theorem implEDFPaperBucketRaw_step_corrs_and_win {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ s₁ P old new, hkLoc.commit s₁ P old new = pure (some new))
    (qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool)
    (q : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esLoc es1 : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc)
    (out : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range q)
    (hraw : (out, es1) ∈ support (simulateQ lImpl
        ((implEDFPaperBucketRaw hkLoc 3 qep maxSkip (bucketAuthCfg 1 tL par) q).run esLoc))) :
    (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
    (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
        (fun c : Header T × E => c.1.1) q = some tNew ∧
        inStage2Bucket 1 tL par tNew = true) := by
  have hNoop : es1 = esLoc → (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
      (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
          (fun c : Header T × E => c.1.1) q = some tNew ∧ inStage2Bucket 1 tL par tNew = true) := by
    intro h; subst h; exact ⟨fun _ h => h, Or.inl⟩
  have hPostVRecvEp : ∀ (P : Party) (c : Header T × E) (st' : VP Γ T Sig SS RS) (t' i' : ℕ) (m' : M)
      (es_m : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc),
      (some (some (st', t', i', m')), es_m) ∈ support (simulateQ lImpl
        ((liftH (vRecv hkLoc esLoc.g P (esLoc.g.st P) c none)).run esLoc)) →
      t' = c.1.1 := by
    intro P c st' t' i' m' es_m hv
    dsimp only [liftH, StateT.run] at hv
    simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    rcases hv with ⟨⟨rv0, h1⟩, hv0, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    exact vRecv_mem_support_epoch_eq hkLoc esLoc.g P (esLoc.g.st P) c none esLoc.h hv0
  have hAbort : ∀ {β} (a b : β) (es_m : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc),
      es_m.g = esLoc.g →
      (a, es1) ∈ support (simulateQ lImpl
        ((do abortE; pure b : StateT _ (TComp _) _).run es_m)) →
      (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
      (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
          (fun c : Header T × E => c.1.1) q = some tNew ∧ inStage2Bucket 1 tL par tNew = true) := by
    intro _ _ _ es_m hgm h2
    simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
      simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, rfl⟩
    exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
  have hPureM : ∀ {β} (a b : β) (es_m : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc),
      es_m.g = esLoc.g →
      (a, es1) ∈ support (simulateQ lImpl ((pure b : StateT _ (TComp _) _).run es_m)) →
      (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
      (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
          (fun c : Header T × E => c.1.1) q = some tNew ∧ inStage2Bucket 1 tL par tNew = true) := by
    intro _ _ _ es_m hgm h2
    simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, rfl⟩
    exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · simp only [implEDFPaperBucketRaw, coinsE, QueryImpl.add_apply_inl, StateT.run_lift,
      simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw
    rcases hraw with ⟨_, _, _, hEs⟩; exact hNoop hEs
  · simp only [implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
    · cases hep : esLoc.g.epMgmt 3 qep P r.isSome with
      | none => exact hNoop (by simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
      | some s1 =>
        simp only [hep, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
        rcases hraw with ⟨⟨res, es_m⟩, hv, hraw2⟩
        have hgm := (liftH_mem_support_g_eq _ _ hv).1
        cases res with
        | none =>
          simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          rcases hraw2 with ⟨_, rfl⟩
          exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
        | some o =>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, GameState.record] at hraw2
          rcases hraw2 with ⟨_, rfl⟩
          have hwin_s1 : s1.win = esLoc.g.win := by
            unfold GameState.epMgmt at hep; split_ifs at hep <;> simp only [Option.some.injEq] at hep
            all_goals subst hep; simp [GameState.leak]
          exact ⟨fun pe h => Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt.corrs_sub_epMgmt
              esLoc.g s1 3 qep P r.isSome hep pe h,
            fun hw => Or.inl (by dsimp only at hw; rwa [hwin_s1] at hw)⟩
  · exact hNoop (by simp only [implEDFPaperBucketRaw, challEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
  · simp only [implEDFPaperBucketRaw, deliverE, bucketAuthCfg, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
    · split at hraw
      · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
          mem_support_bind_iff] at hraw
        rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
        have hgm := (liftH_mem_support_g_eq _ _ hv).1
        rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          rcases hraw2 with ⟨_, rfl⟩
          exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          rcases hraw2 with ⟨_, rfl⟩
          exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
        · simp only [commitE, hcommit, StateT.run_bind, GameState.accept, GameState.delete] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, rfl⟩; exact ⟨fun _ h => h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
      rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
      have hgm := (liftH_mem_support_g_eq _ _ hv).1
      rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
      · exact hAbort out none es_m hgm (by dsimp only at hraw2; exact hraw2)
      · exact hPureM _ _ es_m hgm hraw2
      · have ht' := hPostVRecvEp P c st' t' i' m' es_m hv; subst ht'; dsimp only at hraw2
        split at hraw2
        · exact hPureM _ _ es_m hgm hraw2
        · split at hraw2
          · simp only [commitE, hcommit, StateT.run_bind, GameState.accept, GameState.delete] at hraw2
            rcases Prod.mk.inj hraw2 with ⟨_, rfl⟩; exact ⟨fun _ h => h, Or.inl⟩
          · split at hraw2
            · rename_i hinj
              simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
              rcases hraw2 with ⟨_, rfl⟩
              exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h,
                fun _ => Or.inr ⟨c.1.1, rfl, by simpa [bucketAuthCfg] using hinj⟩⟩
            · exact hPureM _ _ es_m hgm hraw2
  · simp only [implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
      rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
      have hgm := (liftH_mem_support_g_eq _ _ hv).1
      cases rv with
      | none => exact hAbort out none es_m hgm (by dsimp only at hraw2; exact hraw2)
      | some o =>
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq, GameState.afterCorr, GameState.leak] at hraw2
        rcases hraw2 with ⟨_, rfl⟩; exact ⟨fun _ h => List.mem_cons_of_mem _ h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
    · cases hin : esLoc.g.inTransit P.other c with
      | none => exact hNoop (by simp only [hin, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
      | some r_rec =>
        simp only [hin] at hraw; split at hraw
        · exact hNoop (by simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw; exact hraw.2)
        · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
          rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
          have hgm := (liftH_mem_support_g_eq _ _ hv).1
          rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
          · exact hAbort out none es_m hgm (by dsimp only at hraw2; exact hraw2)
          · exact hPureM _ _ es_m hgm hraw2
          · have ht' := hPostVRecvEp P c' st' t' i' m' es_m hv; subst ht'; dsimp only at hraw2
            split at hraw2
            · exact hPureM _ _ es_m hgm hraw2
            · split at hraw2
              · simp only [commitE, hcommit, StateT.run_bind, GameState.accept, GameState.delete] at hraw2
                rcases Prod.mk.inj hraw2 with ⟨_, rfl⟩; exact ⟨fun _ h => h, Or.inl⟩
              · split at hraw2
                · rename_i hinj
                  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
                  rcases hraw2 with ⟨_, rfl⟩
                  exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h,
                    fun _ => Or.inr ⟨c'.1.1, rfl, by simpa [bucketAuthCfg] using hinj⟩⟩
                · exact hPureM _ _ es_m hgm hraw2

private theorem df_cLoc_zero_of_receiver_corr {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ s₁ P old new, hkLoc.commit s₁ P old new = pure (some new))
    (qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (isHonestLoc : HSLoc → Header T → Bool)
    {t0 ep_bad : ℕ}
    (ht0 : inStage2BucketGen 4 tL par t0 = true)
    (hlt : ltOpt tL ep_bad = true)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc) (winEp : Option ℕ)
    (hmem : (Party.receiverOf t0, ep_bad) ∈ esLoc.g.corrs)
    (hwe : ∀ tWin, winEp = some tWin → inStage2Bucket 1 tL par tWin = true) :
    𝒟[simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc 3 qep maxSkip (bucketAuthCfg 1 tL par) gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket 3 tL (es, we)] {true} = 0 := by
  apply evalDist_bool_eq_zero_of_true_not_mem
  induction oa using OracleComp.inductionOn generalizing esLoc winEp with
  | pure _ =>
    intro hsup
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hsup
    cases winEp with
    | none => simp [authOutBucket] at hsup
    | some tWin =>
      have hw := hwe tWin rfl
      have hpar : Party.senderOf tWin = Party.senderOf t0 := by
        simp only [inStage2BucketGen, inStage2Bucket, Bool.and_eq_true, beq_iff_eq] at ht0 hw
        cases hs1 : Party.senderOf tWin <;> cases hs0 : Party.senderOf t0 <;> simp_all [partyPar]
      have hrec : Party.receiverOf tWin = Party.receiverOf t0 := by
        unfold Party.receiverOf; rw [hpar]
      have hall_false :
          esLoc.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false := by
        rw [List.all_eq_false]
        exact ⟨(Party.receiverOf t0, ep_bad), hmem, by simp [hrec, hlt]⟩
      simp only [authOutBucket, authOut,
        authLosingConditionsAvoided, hall_false, Bool.and_false] at hsup
      exact Bool.false_ne_true hsup.symm
  | query_bind q k ih =>
    intro hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hsup
    rcases hsup with ⟨⟨out, es1, we1⟩, hstep, hu⟩
    cases gMain
    · simp only [implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
        StateT.run_mk, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hstep
      rcases hstep with ⟨⟨out', es'⟩, hraw, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hwe_eq⟩
      obtain ⟨hcorrs_sub, hwin_step⟩ :=
        implEDFPaperBucketRaw_step_corrs_and_win hkLoc hcommit qep maxSkip tL par q esLoc es1 out hraw
      have hwe1 : ∀ tWin, we1 = some tWin → inStage2Bucket 1 tL par tWin = true := by
        by_cases hnw : (!esLoc.g.win && es1.g.win) = true
        · simp only [hnw, ↓reduceIte] at hwe_eq
          obtain ⟨hnotw, hw'⟩ := (Bool.and_eq_true _ _).mp hnw
          have hnotw' : esLoc.g.win = false := by simpa using hnotw
          obtain ⟨tNew, htNew, hbkNew⟩ := (hwin_step hw').resolve_left (by simp [hnotw'])
          rcases q with n | ((((q1 | q2) | q3) | ⟨P, c⟩) | q5) | q6
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · simp only [dfQueryTargetEpoch, Option.some.injEq] at htNew
            subst htNew
            by_cases hfg : (decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestLoc esLoc.h c.1) = true
            · simp only [hfg, ↓reduceIte] at hwe_eq
              rw [hwe_eq]; intro tWin ht; injection ht with htw; subst htw; exact hbkNew
            · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hwe_eq
              rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
        · simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hwe_eq
          rw [hwe_eq]; exact hwe
      exact ih out es1 we1 (hcorrs_sub _ hmem) hwe1 hu
    · simp only [implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF,
        StateT.run_mk, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hstep
      rcases hstep with ⟨⟨out', es'⟩, hraw, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hwe_eq⟩
      obtain ⟨hcorrs_sub, hwin_step⟩ :=
        implEDFPaperBucketRaw_step_corrs_and_win hkLoc hcommit qep maxSkip tL par q esLoc es1 out hraw
      have hwe1 : ∀ tWin, we1 = some tWin → inStage2Bucket 1 tL par tWin = true := by
        by_cases hnw : (!esLoc.g.win && es1.g.win) = true
        · simp only [hnw, ↓reduceIte] at hwe_eq
          obtain ⟨hnotw, hw'⟩ := (Bool.and_eq_true _ _).mp hnw
          have hnotw' : esLoc.g.win = false := by simpa using hnotw
          obtain ⟨tNew, htNew, hbkNew⟩ := (hwin_step hw').resolve_left (by simp [hnotw'])
          rw [hwe_eq, htNew]
          intro tWin ht; injection ht with htw; subst htw; exact hbkNew
        · simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hwe_eq
          rw [hwe_eq]; exact hwe
      exact ih out es1 we1 (hcorrs_sub _ hmem) hwe1 hu



section PerKeyCoupling


private abbrev LocHS (Pt : Type) :=
  LocalSlotBucketState Pt (BitVec 256) (BitVec 256) Pt

private abbrev MultiHS (Pt : Type) :=
  FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)

private abbrev LocES (Pt : Type) (ℓ : ℕ) :=
  EState (LocVP Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (LocHS Pt)

private abbrev MultiES (Pt : Type) (ℓ : ℕ) :=
  EState (MultiVP Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (MultiHS Pt)


private structure BucketSimInv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256)
    (phase1 : Bool) (rem : ℕ)
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ)
    (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  gsync : GSync esLoc.g esM.g
  abort_loc : esLoc.abort = false
  abort_M : esM.abort = false
  win_false : esLoc.g.win = false
  lfWin_M : esM.h.lfWin = false
  comp_unhealed : CompUnhealed esLoc.g
  tL_mem_leaks : ∀ cur, esLoc.g.tL = some cur → cur ∈ esLoc.g.leaks
  phase1_props : phase1 = true → postLeak tL esLoc.g = false ∧ esL = esM ∧
    ∀ sIdx, ((esM.h.book sIdx).getD {}).sCorr = false
  phase2_props : phase1 = false → postLeak tL esLoc.g = true
  -- Hook state sync
  sess_eq : esLoc.h.sessions = esM.h.sessions
  sess_nodup : ∀ t0, (esM.h.sessions t0).Nodup
  sess_zero_le : (esM.h.sessions 0).length ≤ q
  sess_pos_bound : ∀ t0, 1 ≤ t0 → (esM.h.sessions t0).length + rem ≤ q
  sess_epoch_ok : ∀ t0, esM.h.sessions t0 ≠ [] →
    !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
    !(tL.isSome && (t0 == healEpoch tL)) = true
  fTable_M_iff : ∀ t0 ik, ((esM.h.fTable t0).lookup ik).isSome = decide (ik ∈ esM.h.sessions t0)
  fTable_loc_eq : ∀ t0 ik, (esLoc.h.fTable t0).lookup ik =
    if ik ∈ esM.h.sessions t0 then
      some (ks (q * (t0 - healEpoch tL) + (esM.h.sessions t0).idxOf ik))
    else none
  cache_sync : ∀ t0, (esLoc.h.cache t0 = none ∧ esM.h.cache t0 = none) ∨
    (∃ Tc σc kVal, 1 ≤ t0 ∧ esLoc.h.cache t0 = some (Tc, σc, kVal) ∧
      esM.h.cache t0 = some (Tc, σc, kVal, none)) ∨
    (∃ Tc σc kMulti j, 1 ≤ t0 ∧ j < (esM.h.sessions t0).length ∧
      !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
      !(tL.isSome && (t0 == healEpoch tL)) = true ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      esLoc.h.cache t0 = some (Tc, σc, ks sIdx) ∧
      esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))
  -- Party state sync
  vp_id : ∀ P, (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P
  vp_tcur_eq : ∀ P, (esLoc.g.st P).tcur = esLoc.g.epoch P ∧ (esM.g.st P).tcur = esLoc.g.epoch P
  vp_γ_eq : ∀ P, (esLoc.g.st P).γ = (esM.g.st P).γ
  vp_root_eq : ∀ P, (esLoc.g.st P).root = (esM.g.st P).root
  vp_cka_eq : ∀ P, (esLoc.g.st P).curCkaMsg = (esM.g.st P).curCkaMsg
  vp_cka_cache : ∀ P, P.sendsIn (esLoc.g.epoch P) = true →
    ((esLoc.g.epoch P = 0 ∧ (esLoc.g.st P).curCkaMsg = none ∧
      ((inStage2BucketGen 4 tL par 0 = false ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
       (inStage2BucketGen 4 tL par 0 = true ∧ (esM.g.st P).vS = some (.inr 0)))) ∨
     (1 ≤ esLoc.g.epoch P ∧ ∃ Tc σc kMulti optIdx, (esLoc.g.st P).curCkaMsg = some Tc ∧
       esM.h.cache (esLoc.g.epoch P) = some (Tc, σc, kMulti, optIdx) ∧
       ((optIdx = none ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
        (∃ sIdx, optIdx = some sIdx ∧ (esM.g.st P).vS = some (.inr sIdx)))))
  epoch_bound : ∀ P, esLoc.g.epoch P + rem ≤ q
  vS_sync : ∀ P, ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
    (∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss)) ∨
    (∃ t0 j, t0 ≤ esLoc.g.epoch P ∧ (P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P) ∧
      P = Party.senderOf t0 ∧ !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
      !(tL.isSome && (t0 == healEpoch tL)) = true ∧ j < (esM.h.sessions t0).length ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      (esLoc.g.st P).vS = some (ssLoc sIdx) ∧ (esM.g.st P).vS = some (.inr sIdx))
  vR_dom : ∀ P t0, ((esM.g.st P).vR t0).isSome = true → t0 ≤ esLoc.g.epoch P ∧ P = Party.receiverOf t0
  vR_sync : ∀ P t0, ((esLoc.g.st P).vR t0 = none ∧ (esM.g.st P).vR t0 = none) ∨
    (∃ rs, (esLoc.g.st P).vR t0 = some rs ∧ (esM.g.st P).vR t0 = some (.inl rs)) ∨
    (∃ j, P = Party.receiverOf t0 ∧ !(qep + 1 < t0) = true ∧
      inStage2BucketGen 4 tL par t0 = true ∧ !(tL.isSome && (t0 == healEpoch tL)) = true ∧
      j < (esM.h.sessions t0).length ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      (esLoc.g.st P).vR t0 = some (rsLoc sIdx) ∧ (esM.g.st P).vR t0 = some (.inr sIdx))
  -- Per-session FS-AEAD invariant & freshness
  sess_inv : ∀ sIdx, ActiveSessInv C ℓ encT idOf (!((esM.h.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((esM.h.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)
  ss_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 →
    ssLoc (q * (t0 - healEpoch tL) + j) =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender (ks (q * (t0 - healEpoch tL) + j))
  rs_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.receiverOf t0) < t0 →
    rsLoc (q * (t0 - healEpoch tL) + j) =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks (q * (t0 - healEpoch tL) + j))
  book_fresh_before_send : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 → healedBy esLoc.g.tL 3 t0 = true →
    esM.h.book (q * (t0 - healEpoch tL) + j) = none
  -- Healed in-transit & honest-session pin (for `deliverE` & `deliverForgeE`)
  trans_meta : ∀ r ∈ esLoc.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
    (r.pos.epoch = 0 → r.ct.1 = (0, none)) ∧
    (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx))
  cache_empty_gt : ∀ t0, esLoc.g.epoch (Party.senderOf t0) < t0 → esM.h.cache t0 = none
  healed_sender_pin : ∀ P t0 j, P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P →
    (esM.g.st P).vS = some (.inr (q * (t0 - healEpoch tL) + j)) →
    healedBy esLoc.g.tL 3 t0 = true →
    let sIdx := q * (t0 - healEpoch tL) + j
    esLoc.g.idx P = ((esM.h.book sIdx).getD {}).fsCount ∧
    ((t0 = 0 ∧ j = 0 ∧ (esM.g.st P).curCkaMsg = none) ∨
     (1 ≤ t0 ∧ ∃ Tc σc kMulti, (esM.g.st P).curCkaMsg = some Tc ∧
       esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx)))
  healed_vR_pin : ∀ P t0 sIdx,
    (esM.g.st P).vR t0 = some (.inr sIdx) → healedBy esLoc.g.tL 3 t0 = true →
    (t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
    (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))
  healed_book_trans : ∀ t0 sIdx, healedBy esLoc.g.tL 3 t0 = true →
    (esLoc.g.epoch (Party.receiverOf t0) < t0 ∨
      (esM.g.st (Party.receiverOf t0)).vR t0 = some (.inr sIdx)) →
    ((t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
     (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))) →
    ((esM.h.book sIdx).getD {}).fsTrans =
      (esLoc.g.trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))

private theorem BucketSimInv.mono_rem {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {q qep : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {phase1 : Bool} {rem rem' : ℕ} (hle : rem' ≤ rem)
    {ssLoc : ℕ → RatchetSenderState (BitVec 256)}
    {rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256)}
    {esLoc : LocES Pt ℓ} {esM esL : MultiES Pt ℓ}
    {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL) :
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem' ssLoc rsLoc esLoc esM esL tblM tblL :=
  { h with
    sess_pos_bound := fun t0 ht0 => le_trans (Nat.add_le_add_left hle _) (h.sess_pos_bound t0 ht0)
    epoch_bound := fun P => le_trans (Nat.add_le_add_left hle _) (h.epoch_bound P) }




private theorem idxOf_append_singleton_of_not_mem {α : Type} [DecidableEq α]
    (l : List α) (x y : α) (hx : x ∉ l) :
    (l ++ [x]).idxOf y =
      if y = x then l.length else if y ∈ l then l.idxOf y else l.length + 1 := by
  induction l with
  | nil =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  | cons a tl ih =>
    have hax : a ≠ x := fun h => hx (by simp [h])
    have hx_tl : x ∉ tl := fun h => hx (by simp [h])
    by_cases hya : y = a
    · subst hya
      have hyx : y ≠ x := hax
      simp [hyx]
    · have hba : (a == y) = false := beq_false_of_ne (Ne.symm hya)
      have hmem_iff : (y ∈ a :: tl) ↔ (y ∈ tl) := by simp [hya]
      simp only [List.cons_append, List.idxOf_cons, hba, ih hx_tl, List.length_cons, hmem_iff]
      by_cases hyx : y = x <;> by_cases hytl : y ∈ tl <;> simp [hyx, hytl]

private abbrev hkLocOpt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) :=
  hooksSlotBucketOptAt mode q (((qep + 2) - healEpoch tL) * q) ks
    (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) qep tL par

private abbrev hkMultiOpt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :=
  hooksFSMultiDFBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la


private abbrev runLocCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (esLoc : LocES Pt ℓ) (winEp : Option ℕ) : ProbComp Bool :=
  simulateQ lImpl do
    let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
      (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrSlotBucket) oa).run (esLoc, winEp)
    return authOutBucket 3 tL (es, we)

private abbrev runMultiCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (es : MultiES Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
    let (_, es', we) ← (simulateQ (implEDFPaperBucketMode
      (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrFSMultiDFBucket) oa).run (es, winEp)
    return if la then es'.h.lfWin else authOutBucket 3 tL (es', we)).run (fun _ => false, tbl)

private theorem redFSAuthDFPaperMultiBucketOpt_eq {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    redFSAuthDFPaperMultiBucketOpt mode L cka prng fs lam 1 4 qep la tL par A = (do
        let r ← engRunDFPaperBucketMode
          (hooksFSMultiDFBucketOpt mode L cka prng fs 1 4 qep tL par la)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrFSMultiDFBucket
          (initFSMultiDFBucketPaper L cka prng fs lam 4 qep tL par) {} false A
        return match r with
          | none => false
          | some (_, st) => if la then st.1.h.lfWin else authOutBucket 3 tL st) := by
  cases mode with
  | none => rfl
  | some gMain => cases gMain <;> rfl


private theorem healedBy_of_inStage2BucketGen_phase1 {St Msg C : Type}
    {tL : Option ℕ} {par : Bool} {t0 : ℕ} {g : GameState St Msg C}
    (hpl : postLeak tL g = false) (hbk : inStage2BucketGen 4 tL par t0 = true) :
    healedBy g.tL 3 t0 = true := by
  apply Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.healedBy_of_not_postLeak tL g t0 hpl
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, Bool.and_eq_true] at hbk
  cases tL with
  | none => rfl
  | some l =>
    simp only [healedBy, decide_eq_true_eq] at hbk ⊢
    omega

private theorem inStage2Bucket_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) :
    inStage2Bucket 1 tL par t0 = true := hbk

private theorem healEpoch_le_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) :
    healEpoch tL ≤ t0 := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  cases tL with
  | none => simp [healEpoch]
  | some l =>
    simp only [decide_eq_true_eq] at hbk
    simp only [healEpoch]; omega

private theorem zero_eq_healEpoch_false (tL : Option ℕ) :
    (tL.isSome && decide (0 = healEpoch tL)) = false ∧
    (tL.isSome && (0 == healEpoch tL)) = false := by
  cases tL with
  | none => simp
  | some l => simp [healEpoch]

private theorem tL_none_of_gen4_zero {tL : Option ℕ} {par : Bool}
    (hbk : inStage2BucketGen 4 tL par 0 = true) :
    tL = none := by
  cases tL with
  | none => rfl
  | some l =>
    simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true,
      decide_eq_true_eq] at hbk
    omega

private theorem bucketSimInv_init_off {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hbk : inStage2BucketGen 4 tL par 0 = false)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (kr : BitVec 256) (kc : BitVec 256) :
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let p0 := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
    let (vA_loc, vB_loc) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (fs.initSender p0.2) (fs.initReceiver p0.2)
    let (vA_M, vB_M) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (.inl (fs.initSender p0.2)) (.inl (fs.initReceiver p0.2))
    let gLoc : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_loc | .B => vB_loc, b := false }
    let gM : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_M | .B => vB_M, b := false }
    let ssLoc := fun i => fs.initSender (ks i)
    let rsLoc := fun i => fs.initReceiver (ks i)
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc
      { g := gLoc, h := {} } { g := gM, h := {} } { g := gM, h := {} } tbl0 tbl0 := by
  intro fs p0
  dsimp only [mkParties]
  refine
    { gsync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      abort_loc := rfl
      abort_M := rfl
      win_false := rfl
      lfWin_M := rfl
      comp_unhealed := compUnhealed_init _ false
      tL_mem_leaks := fun _ h => by cases h
      phase1_props := fun _ => ⟨rfl, rfl, fun _ => rfl⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := rfl
      sess_nodup := fun _ => List.nodup_nil
      sess_zero_le := Nat.zero_le q
      sess_pos_bound := fun _ _ => by simp
      sess_epoch_ok := fun _ hne => absurd rfl hne
      fTable_M_iff := fun _ _ => rfl
      fTable_loc_eq := fun _ _ => rfl
      cache_sync := fun _ => Or.inl ⟨rfl, rfl⟩
      vp_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_tcur_eq := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_γ_eq := fun P => by cases P <;> rfl
      vp_root_eq := fun P => by cases P <;> rfl
      vp_cka_eq := fun P => by cases P <;> rfl
      epoch_bound := fun _ => by simp
      vS_sync := fun P => by
        cases P with
        | A => exact Or.inl ⟨rfl, rfl⟩
        | B => exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
      vR_dom := fun P t0 h => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; exact ⟨Nat.zero_le _, rfl⟩
          · simp [ht0] at h
        | B => simp at h
      vR_sync := fun P t0 => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; simp
          · simp [ht0]
        | B => exact Or.inl ⟨rfl, rfl⟩
      vp_cka_cache := fun P hP => by
        cases P
        · cases hP
        · exact Or.inl ⟨rfl, rfl, Or.inl ⟨hbk, _, rfl⟩⟩
      sess_inv := fun sIdx => activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
      ss_fresh := fun _ _ _ _ _ _ => rfl
      rs_fresh := fun _ _ _ _ _ _ => rfl
      book_fresh_before_send := fun _ _ _ _ _ _ _ => rfl
      trans_meta := fun _ hr => by cases hr
      cache_empty_gt := fun _ _ => rfl
      healed_sender_pin := fun P _ _ _ _ hv _ => by cases P <;> simp at hv
      healed_vR_pin := fun P t0 _ hv _ => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; simp at hv
          · simp [ht0] at hv
        | B => simp at hv
      healed_book_trans := fun _ _ _ _ hp => by
        rcases hp with ⟨_, _, hbk0, _⟩ | ⟨_, _, _, _, hc⟩
        · rw [hbk] at hbk0; cases hbk0
        · cases hc }

private theorem bucketSimInv_init_on {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (hq0 : 0 < q) (tL : Option ℕ) (par : Bool)
    (hbk : inStage2BucketGen 4 tL par 0 = true)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (kr kMulti : BitVec 256) (kc : BitVec 256) :
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let p0 := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
    let (vA_loc, vB_loc) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (fs.initSender (ks 0)) (fs.initReceiver (ks 0))
    let (vA_M, vB_M) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (.inr 0) (.inr 0)
    let gLoc : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_loc | .B => vB_loc, b := false }
    let gM : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_M | .B => vB_M, b := false }
    let hLoc : LocHS Pt :=
      { fTable := Function.update (fun _ => []) 0 [(lam, ks 0)]
        sessions := Function.update (fun _ => []) 0 [lam] }
    let hM : MultiHS Pt :=
      { fTable := Function.update (fun _ => []) 0 [(lam, kMulti)]
        sessions := Function.update (fun _ => []) 0 [lam] }
    let ssLoc := fun i => fs.initSender (ks i)
    let rsLoc := fun i => fs.initReceiver (ks i)
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc
      { g := gLoc, h := hLoc } { g := gM, h := hM } { g := gM, h := hM } tbl0 tbl0 := by
  have htL_none : tL = none := tL_none_of_gen4_zero hbk
  subst htL_none
  intro fs p0
  dsimp only [mkParties]
  refine
    { gsync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      abort_loc := rfl
      abort_M := rfl
      win_false := rfl
      lfWin_M := rfl
      comp_unhealed := compUnhealed_init _ false
      tL_mem_leaks := fun _ h => by cases h
      phase1_props := fun _ => ⟨rfl, rfl, fun _ => rfl⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := rfl
      sess_nodup := fun t0 => by
        by_cases ht0 : t0 = 0
        · subst ht0; simp [Function.update_self]
        · simp [Function.update_of_ne ht0]
      sess_zero_le := by simp [Function.update_self]; exact hq0
      sess_pos_bound := fun t0 ht0 => by
        have hne : t0 ≠ 0 := by omega
        simp [Function.update_of_ne hne]
      sess_epoch_ok := fun t0 hne => by
        by_cases ht0 : t0 = 0
        · subst ht0; exact ⟨by simp, hbk, rfl⟩
        · simp [Function.update_of_ne ht0] at hne
      fTable_M_iff := fun t0 ik => by
        by_cases ht0 : t0 = 0
        · subst ht0
          by_cases hik : ik = lam
          · subst hik; simp [Function.update_self]
          · have hb : (ik == lam) = false := beq_false_of_ne hik
            simp [Function.update_self, List.lookup, hb, hik]
        · simp [Function.update_of_ne ht0]
      fTable_loc_eq := fun t0 ik => by
        by_cases ht0 : t0 = 0
        · subst ht0
          by_cases hik : ik = lam
          · subst hik; simp [Function.update_self, healEpoch]
          · have hb : (ik == lam) = false := beq_false_of_ne hik
            simp [Function.update_self, List.lookup, hb, hik]
        · simp [Function.update_of_ne ht0]
      cache_sync := fun _ => Or.inl ⟨rfl, rfl⟩
      vp_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_tcur_eq := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_γ_eq := fun P => by cases P <;> rfl
      vp_root_eq := fun P => by cases P <;> rfl
      vp_cka_eq := fun P => by cases P <;> rfl
      epoch_bound := fun _ => by simp
      vS_sync := fun P => by
        cases P with
        | A => exact Or.inl ⟨rfl, rfl⟩
        | B =>
          refine Or.inr (Or.inr ⟨0, 0, le_rfl, fun _ => rfl, rfl, by simp, hbk, rfl, ?_, ?_⟩)
          · simp [Function.update_self]
          · simp [healEpoch]
      vR_dom := fun P t0 h => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; exact ⟨Nat.zero_le _, rfl⟩
          · simp [ht0] at h
        | B => simp at h
      vR_sync := fun P t0 => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0
            refine Or.inr (Or.inr ⟨0, rfl, by simp, hbk, rfl, ?_, ?_⟩)
            · simp [Function.update_self]
            · simp [healEpoch]
          · simp [ht0]
        | B => exact Or.inl ⟨rfl, rfl⟩
      vp_cka_cache := fun P hP => by
        cases P
        · cases hP
        · exact Or.inl ⟨rfl, rfl, Or.inr ⟨hbk, rfl⟩⟩
      sess_inv := fun sIdx => activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
      ss_fresh := fun _ _ _ _ _ _ => rfl
      rs_fresh := fun _ _ _ _ _ _ => rfl
      book_fresh_before_send := fun _ _ _ _ _ _ _ => rfl
      trans_meta := fun _ hr => by cases hr
      cache_empty_gt := fun _ _ => rfl
      healed_sender_pin := fun P t0 j _ ht0 hv _ => by
        cases P with
        | A => simp at hv
        | B =>
          have ht0' : t0 = 0 := ht0
          subst ht0'
          have hj : j = 0 := by
            dsimp only [healEpoch] at hv
            injection hv with hv'
            injection hv' with hj'
            omega
          exact ⟨rfl, Or.inl ⟨rfl, hj, rfl⟩⟩
      healed_vR_pin := fun P t0 sIdx hv _ => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0
            dsimp only [↓reduceIte] at hv
            injection hv with hv'
            injection hv' with hs'
            exact Or.inl ⟨rfl, hs'.symm, hbk, rfl⟩
          · simp [ht0] at hv
        | B => simp at hv
      healed_book_trans := fun _ _ _ _ _ => rfl }

private theorem sim_lookupSlotBucketAt {Pt : Type} [DecidableEq Pt]
    (q M_sess : ℕ) (ks : ℕ → BitVec 256) (tL : Option ℕ) (t0 : ℕ) (ik : Pt)
    (hLoc : LocHS Pt) :
    simulateQ lImpl ((lookupSlotBucketAt q M_sess ks tL t0 ik).run hLoc) =
    match (hLoc.fTable t0).lookup ik with
    | some k => pure (k, hLoc)
    | none =>
      let sIdx := q * (t0 - healEpoch tL) + (hLoc.sessions t0).length
      if sIdx < M_sess then
        pure (ks sIdx, { hLoc with
            fTable := Function.update hLoc.fTable t0 ((ik, ks sIdx) :: hLoc.fTable t0)
            sessions := Function.update hLoc.sessions t0 (hLoc.sessions t0 ++ [ik]) })
      else ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kDrawn =>
          pure (kDrawn, { hLoc with
              fTable := Function.update hLoc.fTable t0 ((ik, kDrawn) :: hLoc.fTable t0)
              sessions := Function.update hLoc.sessions t0 (hLoc.sessions t0 ++ [ik]) }) := by
  unfold lookupSlotBucketAt lookupSlotBucketGen; simp only [getKeyAt]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlk : (hLoc.fTable t0).lookup ik with _ | k
  · split_ifs with hs
    · simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, simulateQ_pure]
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
  · simp only [StateT.run_pure, simulateQ_pure]
private theorem sim_lookupMultiDFBucketF {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {σ : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (t0 : ℕ) (ik : Pt) (hM : MultiHS Pt) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) ((lookupMultiDFBucketF
        (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) t0 ik).run hM)).run st =
    match (hM.fTable t0).lookup ik with
    | some k => pure ((k, hM), st)
    | none =>
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun k =>
        pure ((k, { hM with fTable := Function.update hM.fTable t0 ((ik, k) :: hM.fTable t0) }), st)) := by
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlk : (hM.fTable t0).lookup ik with _ | k
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
    rw [sim_sampleT_pubImpl impl st]
    simp only [bind_assoc, pure_bind]
  · simp only [StateT.run_pure, simulateQ_pure, StateT.run_pure]

private theorem lookup_cons_fTable_M_iff {I K : Type} [DecidableEq I]
    (tb : List (I × K)) (ses : List I) (ik : I) (k : K)
    (hiff : ∀ ik', (tb.lookup ik').isSome = decide (ik' ∈ ses)) :
    ∀ ik', (((ik, k) :: tb).lookup ik').isSome = decide (ik' ∈ ses ++ [ik]) := by
  intro ik'
  by_cases heq : ik' = ik
  · subst heq; simp [List.lookup]
  · have hb : (ik' == ik) = false := beq_false_of_ne heq
    simp [List.lookup, hb, hiff ik', heq]

private theorem lookup_cons_fTable_loc_eq {I K : Type} [DecidableEq I]
    (tb : List (I × K)) (ses : List I) (ik : I) (base : ℕ) (ks : ℕ → K)
    (hnotmem : ik ∉ ses)
    (heq_tb : ∀ ik', tb.lookup ik' =
      if ik' ∈ ses then some (ks (base + ses.idxOf ik')) else none) :
    ∀ ik', (((ik, ks (base + ses.length)) :: tb).lookup ik') =
      if ik' ∈ ses ++ [ik] then some (ks (base + (ses ++ [ik]).idxOf ik')) else none := by
  intro ik'
  have hidx := idxOf_append_singleton_of_not_mem ses ik ik' hnotmem
  by_cases hik : ik' = ik
  · subst hik; simp [hidx]
  · have hb : (ik' == ik) = false := beq_false_of_ne hik
    rw [List.lookup_cons, hb]
    dsimp only [Bool.cond_false]
    rw [heq_tb ik']
    by_cases hmem : ik' ∈ ses
    · have hmem' : ik' ∈ ses ++ [ik] := List.mem_append_left [ik] hmem
      simp [hmem, hmem', hik, hidx]
    · have hmem' : ik' ∉ ses ++ [ik] := by simp [hmem, hik]
      simp [hmem, hmem']

private theorem inStage2BucketGen_false_of_tH {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (htH : (tL.isSome && decide (t0 = healEpoch tL)) = true) :
    inStage2BucketGen 4 tL par t0 = false := by
  rcases tL with _ | l
  · simp at htH
  · simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq] at htH
    cases hbk : inStage2BucketGen 4 (some l) par t0
    · rfl
    · exact absurd htH (not_tH_of_inStage2BucketGen_some hbk)

private theorem sim_rootSlotBucketAt {Pt : Type} [DecidableEq Pt] [SampleableType Pt] {KR : Type}
    (q M_sess : ℕ) (ks : ℕ → BitVec 256)
    (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hLoc : LocHS Pt) :
    simulateQ lImpl ((rootSlotBucketAt q M_sess ks prng qep tL par t0 pl ik0 σ0).run hLoc) =
    if pl || decide (qep + 1 < t0) then
      pure ((prng.up σ0 ik0), hLoc)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure (((prng.up σ0 ir).1, kSample), hLoc))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ lImpl ((lookupSlotBucketAt q M_sess ks tL t0 ik0).run hLoc)) >>= fun p =>
        pure (((prng.up σ0 ik0).1, p.1), p.2)
    else
      pure ((prng.up σ0 ik0), hLoc) := by
  unfold rootSlotBucketAt rootSlotBucketGen
  dsimp only
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure,
          simulateQ_bind, simulateQ_pure]
      · simp [h3]

private theorem sim_rootFSMultiDFBucketPaper {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    {ℓ : ℕ} {σ KR : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hM : MultiHS Pt) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) ((rootFSMultiDFBucketPaper
        (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) prng 4 qep tL par t0 pl ik0 σ0).run hM)).run st =
    if pl || decide (qep + 1 < t0) then
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure ((((prng.up σ0 ir).1, kSample, none), hM), st))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ (pubFsMultiImpl impl) ((lookupMultiDFBucketF
          (SS := RatchetSenderState (BitVec 256))
          (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
          (M := LibsignalMsgPublicPart × Plain ℓ) t0 ik0).run hM)).run st >>= fun p =>
        pure ((((prng.up σ0 ik0).1, p.1.1, some ik0), p.1.2), p.2)
    else
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  have hbeq : (t0 == healEpoch tL) = decide (t0 = healEpoch tL) := by
    by_cases h : t0 = healEpoch tL <;> simp [h]
  rw [hbeq]
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · have hbk : inStage2BucketGen 4 tL par t0 = false := inStage2BucketGen_false_of_tH h2
      simp only [hbk, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_pubImpl]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure,
          simulateQ_bind, simulateQ_pure]
      · simp [h3]

private theorem bucketRawOut_some_eq {VP M C HS : Type} [DecidableEq M] (Δ : ℕ) (tL : Option ℕ)
    (a : Bool × EState VP M C HS × Option ℕ) :
    bucketRawOut Δ tL (some a) = authOutBucket Δ tL a.2 := by
  rcases a with ⟨_, _, _ | _⟩ <;> rfl

private theorem runLocCont_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (esLoc : LocES Pt ℓ) (winEp : Option ℕ) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc winEp = (simulateQ lImpl
        ((simulateQ (implEDFPaperBucketMode
          (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrSlotBucket) oa).run (esLoc, winEp)) >>= fun a =>
        pure (authOutBucket 3 tL a.2)) := by
  simp [runLocCont]

private theorem runMultiCont_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (es : MultiES Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la oa es winEp tbl =
      ((simulateQ (pubFsImplOpt C ℓ encT idOf la) ((simulateQ (implEDFPaperBucketMode
          (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrFSMultiDFBucket) oa).run (es, winEp))).run (fun _ => false, tbl) >>= fun a =>
        pure (if la then a.1.2.1.h.lfWin else authOutBucket 3 tL a.1.2)) := by
  simp [runMultiCont]

private abbrev Fig8SpecDF (Pt : Type) (ℓ : ℕ) :=
  specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private theorem init_coupled_leAdd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (hq0 : 0 < q) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hPhase1 : ∀ ssLoc rsLoc esLoc esM esL tblM tblL,
      BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc esLoc esM esL tblM tblL →
      LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks A esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false A esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true A esL none tblL)) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    LeAdd (localSlotBucketOptAt mode q M_sess ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep false tL par A)).run
        (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep true tL par A)).run
        (fun _ => false, tbl0)) := by
  intro M_sess tbl0
  rw [redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1),
      redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1)]
  unfold localSlotBucketOptAt engRunDFPaperBucketMode initSlotBucketAt initSlotBucketGen initFSMultiDFBucketPaper
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure,
    sim_sampleT_lImpl, bucketRawOut_some_eq]
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kr _ => ?_
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kc _ => ?_
  rw [sim_rootSlotBucketAt, sim_rootFSMultiDFBucketPaper, sim_rootFSMultiDFBucketPaper]
  have h1 : (false || decide (qep + 1 < 0)) = false := by simp
  have h2 : (tL.isSome && decide (0 = healEpoch tL)) = false := (zero_eq_healEpoch_false tL).1
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  cases hbk : inStage2BucketGen 4 tL par 0
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
    have h := hPhase1 _ _ _ _ _ _ _
      (bucketSimInv_init_off C Dh encPt encT idOf lam ℓ q qep tL par hbk ks bs kr kc)
    rwa [runLocCont_eq, runMultiCont_eq, runMultiCont_eq] at h
  · have htL_none : tL = none := tL_none_of_gen4_zero hbk
    subst htL_none
    have h0_lt : 0 < M_sess := by
      dsimp only [M_sess, healEpoch]
      exact Nat.mul_pos (by omega) hq0
    simp only [↓reduceIte]
    rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
    have hlkL : (({} : LocHS Pt).fTable 0).lookup lam = none := rfl
    have hlenL : (({} : LocHS Pt).sessions 0).length = 0 := rfl
    have hnotmem : lam ∉ (({} : MultiHS Pt).sessions 0) := by intro h; cases h
    simp only [hlkL, hlenL, healEpoch, Nat.sub_zero, mul_zero, zero_add, h0_lt, ↓reduceIte,
      bind_assoc, pure_bind, regSessOptMultiDFBucket, regSessMultiDFBucket,
      hnotmem, List.nil_append]
    refine leAdd_bind_dummy_loc ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ => ?_
    have h := hPhase1 _ _ _ _ _ _ _
      (bucketSimInv_init_on C Dh encPt encT idOf lam ℓ q qep hq0 none par hbk ks bs kr kSample kc)
    rwa [runLocCont_eq, runMultiCont_eq, runMultiCont_eq] at h

private theorem phase_opt_lePhase {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (hStep : ∀ (phase1 : Bool) (rem : ℕ) (qr : (Fig8SpecDF Pt ℓ).Domain)
      (_hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
      {α : Type}
      (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (_hIH : ∀ (ph' : Bool), (ph' = true → phase1 = true) →
        ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
        BucketSimInv C ℓ encT idOf q qep tL par ks ph' rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
        LePhase ph' (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1)
        ssLoc rsLoc esLoc esM esL tblM tblL),
      LePhase phase1 (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL)) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (phase1 : Bool) (rem : ℕ) (_hq : MakesAtMostQueriesDF oa rem)
      (_hsh : w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) oa)
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL),
      LePhase phase1 (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true oa esL none tblL) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro phase1 rem _ _ _ _ esLoc esM esL tblM tblL hinv
    cases phase1 with
    | false => simp [LePhase, runLocCont, runMultiCont, authOutBucket, LeOne]
    | true =>
      have hlfL : esL.h.lfWin = false := by rw [(hinv.phase1_props rfl).2.1]; exact hinv.lfWin_M
      simp [LePhase, runLocCont, runMultiCont, authOutBucket, hlfL, LeAdd]
  | query_bind t r ih =>
    intro phase1 rem hq hsh ssLoc rsLoc esLoc esM esL tblM tblL hinv
    dsimp only [MakesAtMostQueriesDF, w7SendMsgsOkDF] at hq hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    rcases t with n | qr
    · have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem := fun u => by
        simpa [MakesAtMostQueriesDF] using hq.2 u
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, badSendMsgDF] using hsh.2 u
      have hLoc : runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inl n)) >>= r) esLoc none =
          (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u =>
            runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc none) := by
        dsimp only [runLocCont]; rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
        rw [StateT.run_bind, bind_assoc, simulateQ_bind,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esLoc none, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          lImpl, QueryImpl.add_apply_inl,
          QueryImpl.ofLift_apply, simulateQ_pure, bind_assoc, pure_bind]
        rfl
      have hMulti (la : Bool) (es : MultiES Pt ℓ) (tbl : ℕ → SessHSt Pt ℓ) :
          runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
            (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inl n)) >>= r) es none tbl =
          (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u =>
            runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la (r u) es none tbl) := by
        dsimp only [runMultiCont]; rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
        rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n es none, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          StateT.run_bind, simulateQ_pure, StateT.run_pure, pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
      rw [hLoc, hMulti false esM tblM, hMulti true esL tblL]
      exact lePhase_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
        ih u phase1 rem (hq' u) (hsh' u) ssLoc rsLoc esLoc esM esL tblM tblL hinv
    · have hpos : 0 < rem := by
        rcases hq.1 with hfalse | hpos
        · simp at hfalse
        · exact hpos
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem' := fun u => by
        have := hq.2 u; simpa [MakesAtMostQueriesDF, Nat.add_sub_cancel] using this
      have hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
          (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false := by
        rcases hsh.1 with h0 | hpos0
        · simpa using h0
        · omega
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, hbad] using hsh.2 u
      exact hStep phase1 rem' qr hbad r (fun ph' _ u => ih u ph' rem' (hq' u) (hsh' u))
        ssLoc rsLoc esLoc esM esL tblM tblL hinv

private theorem hkMultiOpt_startSend {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startSend =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).startSend := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_fsSend {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsSend =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsSend := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_fsRecv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsRecv := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_commit {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).commit =
      fun _ _ _ new => pure (some new) := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_reveal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (vp : MultiVP Pt) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).reveal ctx P vp =
      if mode == some false &&
          (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) then
        pure none
      else (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).reveal ctx P vp := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_startRecv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (tn0 : Pt) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv ctx P t0 γ0 σ0 tn0 =
      if mode == some true then
        (hooksFSMultiDFBucketPaperMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep true tL par la).startRecv
          ctx P t0 γ0 σ0 tn0
      else (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).startRecv
          ctx P t0 γ0 σ0 tn0 := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl


private theorem isHonestHdr_eq_of_cache_sync {Pt : Type} [DecidableEq Pt]
    {hLoc : LocHS Pt} {hM : MultiHS Pt} {q : ℕ} {tL : Option ℕ} {par : Bool} {qep : ℕ}
    {ks : ℕ → BitVec 256}
    (hcache : ∀ t0, (hLoc.cache t0 = none ∧ hM.cache t0 = none) ∨
      (∃ Tc σc kVal, 1 ≤ t0 ∧ hLoc.cache t0 = some (Tc, σc, kVal) ∧
        hM.cache t0 = some (Tc, σc, kVal, none)) ∨
      (∃ Tc σc kMulti j, 1 ≤ t0 ∧ j < (hM.sessions t0).length ∧
        !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
        !(tL.isSome && (t0 == healEpoch tL)) = true ∧
        let sIdx := q * (t0 - healEpoch tL) + j
        hLoc.cache t0 = some (Tc, σc, ks sIdx) ∧
        hM.cache t0 = some (Tc, σc, kMulti, some sIdx)))
    (hdr : Header Pt) :
    isHonestHdrSlotBucket hLoc hdr = isHonestHdrFSMultiDFBucket hM hdr := by
  rcases hdr with ⟨t0, o⟩
  rcases hcache t0 with ⟨h1, h2⟩ | ⟨Tc, σc, kVal, _, h1, h2⟩ |
      ⟨Tc, σc, kMulti, j, _, _, _, _, _, h1, h2⟩ <;>
    (cases o <;>
      simp [isHonestHdrSlotBucket, toLocalBucketState, isHonestHdrLocalBucket,
        isHonestHdrFSMultiDFBucket, h1, h2])


private def calcWinEp {St Msg Coins T' E' : Type}
    (gMain : Bool) (isHonest : Header T' → Bool) (epOf : Party → ℕ)
    (qr : (specDF St Msg Coins (Header T' × E')).Domain)
    (nowWin : Bool) : Option ℕ :=
  if nowWin then
    if gMain then
      @dfQueryTargetEpoch St Msg Coins (Header T' × E') (fun c => c.1.1) (.inr qr)
    else
      match qr with
      | .inl (.inl (.inr (P, c))) =>
        if decide (c.1.1 = epOf P + 1) && !isHonest c.1 then some c.1.1 else none
      | _ => none
  else none

private theorem implEDFPaperBucketMode_inr_run_of_not_win
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (hwin : es.g.win = false) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, none) =
      (((implEDFPaperBucketRaw hk Δ qep maxSkip cfg) (.inr qr)).run es >>= fun p =>
        pure (p.1, (p.2, calcWinEp gMain (isHonest es.h) (fun P => (es.g.st P).tcur) qr p.2.g.win))) := by
  cases gMain
  · cases qr with
    | inl q1 =>
      cases q1 with
      | inl q2 =>
        cases q2 with
        | inl _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
        | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, hwin, StateT.run_mk]
      | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
    | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
  · simp [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, calcWinEp, hwin, StateT.run_mk]

private theorem runLocCont_inr_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (hwin : esLoc.g.win = false) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
    (simulateQ lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) >>= fun p =>
      runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r p.1) p.2
        (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h)
          (fun P => (esLoc.g.st P).tcur) qr p.2.g.win)) := by
  dsimp only [runLocCont]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr esLoc hwin]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]

private theorem runMultiCont_inr_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es : MultiES Pt ℓ) (tbl : ℕ → SessHSt Pt ℓ) (hwin : es.g.win = false) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) es none tbl =
    ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run es)).run (fun _ => false, tbl) >>=
      fun p =>
        Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
          let (_, es', we) ← (simulateQ (implEDFPaperBucketMode
            (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
            isHonestHdrFSMultiDFBucket) (r p.1.1)).run
            (p.1.2, calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket es.h)
              (fun P => (es.g.st P).tcur) qr p.1.2.g.win)
          return if la then es'.h.lfWin else authOutBucket 3 tL (es', we)).run p.2) := by
  dsimp only [runMultiCont]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr es hwin]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]

private theorem runLocCont_inr_of_step {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc esLoc' : LocES Pt ℓ) (u : (Fig8SpecDF Pt ℓ).Range qr)
    (hwin : esLoc.g.win = false)
    (hstep : simulateQ lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
      pure (u, esLoc')) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc'
      (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h)
        (fun P => (esLoc.g.st P).tcur) qr esLoc'.g.win) := by
  rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hwin, hstep, pure_bind]

private theorem runMultiCont_inr_of_step {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es es' : MultiES Pt ℓ) (tbl tbl' : ℕ → SessHSt Pt ℓ) (u : (Fig8SpecDF Pt ℓ).Range qr)
    (hwin : es.g.win = false)
    (hstep : (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run es)).run (fun _ => false, tbl) =
      pure ((u, es'), (fun _ => false, tbl'))) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) es none tbl =
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la (r u) es'
      (calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket es.h)
        (fun P => (es.g.st P).tcur) qr es'.g.win) tbl' := by
  rw [runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r es tbl hwin, hstep, pure_bind]

private theorem exit_halted_leOne {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (esM : MultiES Pt ℓ) (we : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort) (hwin : esM.g.win = esLoc.g.win)
    (hleaks : esM.g.leaks = esLoc.g.leaks) (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM we tblM) :=
  df_halted_leOne _ _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) tL
    isHonestHdrSlotBucket isHonestHdrFSMultiDFBucket (pubFsImplOpt C ℓ encT idOf false)
    (fun n s => pubFsMultiImpl_inl_run _ n s) oa esLoc esM we (fun _ => false, tblM)
    hhalt habort hwin hleaks hcorrs

private theorem exit_cLoc_zero_leOne {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (we : Option ℕ) (cM : ProbComp Bool)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (hout : authOutBucket 3 tL (esLoc, we) = false) :
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we) cM :=
  leOne_of_lhs_zero (df_halted_cLoc_zero _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par)
    (mode != some false) tL isHonestHdrSlotBucket oa esLoc we hhalt hout)

private theorem exit_lfWin_leAdd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) {α : Type}
    (cLoc cM : ProbComp Bool)
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esL : MultiES Pt ℓ) (weL : Option ℕ) (tblL : ℕ → SessHSt Pt ℓ)
    (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    LeAdd cLoc cM (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true oa esL weL tblL) := by
  apply leAdd_of_la_one
  simpa [runMultiCont] using df_lfWin_aborted_eq_one
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true) 3 qep maxForwardJumps
    (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket
    (pubFsImplOpt C ℓ encT idOf true) (fun n s => pubFsMultiImpl_inl_run _ n s)
    oa esL weL (fun _ => false, tblL) habort hlf


private theorem record_win_false {St Msg C : Type}
    (s1 : GameState St Msg C) (Δ : ℕ) (P : Party) (st' : St) (r : Record Msg C) :
    (s1.record Δ P st' r false).win = s1.win := rfl


private theorem regSessOpt_some_mem {Pt : Type} [DecidableEq Pt]
    (q : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : Pt) (s : MultiHS Pt) (hmem : ik ∈ s.sessions t0) :
    regSessOptMultiDFBucket (q + 1) tL t0 (some ik) s =
      (some (q * (t0 - healEpoch tL) + (s.sessions t0).idxOf ik), s) := by
  simp [regSessOptMultiDFBucket, regSessMultiDFBucket, hmem]

private theorem regSessOpt_some_not_mem {Pt : Type} [DecidableEq Pt]
    (q : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : Pt) (s : MultiHS Pt) (hnotmem : ik ∉ s.sessions t0) :
    regSessOptMultiDFBucket (q + 1) tL t0 (some ik) s =
      (some (q * (t0 - healEpoch tL) + (s.sessions t0).length),
        { s with sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }) := by
  simp [regSessOptMultiDFBucket, regSessMultiDFBucket, hnotmem]


private theorem ite_false_eq {α : Type _} {c : Prop} [Decidable c] (a b : α) (hc : ¬ c) :
    (if c then a else b) = b := by
  by_cases h : c
  · exact False.elim (hc h)
  · simp [h]


section PerKeyDecEq
variable {Pt : Type} [DecidableEq Pt]
variable {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "BSI" => BucketSimInv C ℓ encT idOf q qep tL par ks
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32

private theorem BucketSimInv.j_lt_q {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {τ j : ℕ} (hj : j < (esM.h.sessions τ).length) : j < q := by
  by_cases hτ0 : τ = 0
  · subst hτ0; exact lt_of_lt_of_le hj hinv.sess_zero_le
  · have := hinv.sess_pos_bound τ (by omega); omega

private theorem BucketSimInv.pin_slot_ne {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {t0 j τ sIdx' : ℕ} (htH_le : healEpoch tL ≤ t0)
    (hj_q : j < q) (hne : τ ≠ t0)
    (hp : (τ = 0 ∧ sIdx' = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
      (1 ≤ τ ∧ ∃ Tc σc kMulti, esM.h.cache τ = some (Tc, σc, kMulti, some sIdx'))) :
    sIdx' ≠ q * (t0 - healEpoch tL) + j := by
  intro heq; subst heq
  rcases hp with ⟨h0, hs0, _, htL_n⟩ | ⟨h1, Tc, σc, kMulti, hc⟩
  · subst h0
    have ht0_pos : 1 ≤ t0 := by omega
    have hq_pos : 0 < q := by omega
    have hmul_pos : 0 < q * t0 := Nat.mul_pos hq_pos ht0_pos
    have hsub : t0 - healEpoch tL = t0 := by subst htL_n; simp [healEpoch]
    rw [hsub] at hs0; omega
  · rcases hinv.cache_sync τ with ⟨_, hcn⟩ | ⟨_, _, _, _, _, hcn⟩ |
        ⟨_, _, _, j', _, hj', _, hbk', _, _, hcs⟩
    · rw [hcn] at hc; cases hc
    · rw [hcn] at hc; cases hc
    · rw [hcs] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact hne (bucketSlot_inj (healEpoch_le_of_gen4 hbk') htH_le
        (hinv.j_lt_q hj') hj_q hc.2.2.2).1

end PerKeyDecEq

section PerKeyPass1

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "BSI" => BucketSimInv C ℓ encT idOf q qep tL par ks
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "rLoc" => runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "rMul" => runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par
local notation "hkL" => hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "hkM" => hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par

private theorem runMultiCont_fold_false {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es' : MultiES Pt ℓ) (we' : Option ℕ) (tbl' : ℕ → SessHSt Pt ℓ) :
    (Prod.fst <$> (simulateQ (pImpl false) ((simulateQ (implEDFPaperBucketMode (hkM false)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) oa).run (es', we') >>= fun x =>
      pure (authOutBucket 3 tL (x.2.1, x.2.2)))).run (fun _ => false, tbl')) =
    rMul false oa es' we' tbl' := rfl

private theorem runMultiCont_fold_true {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es' : MultiES Pt ℓ) (we' : Option ℕ) (tbl' : ℕ → SessHSt Pt ℓ) :
    (Prod.fst <$> (simulateQ (pImpl true) ((simulateQ (implEDFPaperBucketMode (hkM true)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) oa).run (es', we') >>= fun x =>
      pure x.2.1.h.lfWin)).run (fun _ => false, tbl')) =
    rMul true oa es' we' tbl' := rfl

private theorem BucketSimInv.reveal_vR_at {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) (t : ℕ) :
    (t < q + 1 → ((esLoc.g.st P).vR t = none ∧ (esM.g.st P).vR t = none) ∨
      ∃ rs, (esLoc.g.st P).vR t = some rs ∧ (esM.g.st P).vR t = some (.inl rs)) ∧
    (¬ t < q + 1 → (esLoc.g.st P).vR t = none) := by
  refine ⟨fun ht => ?_, fun hnt => ?_⟩
  · rcases hinv.vR_sync P t with h0 | h1 | ⟨_, _, _, _, _, _, _, h2⟩
    · exact Or.inl h0
    · exact Or.inr h1
    · exact False.elim (hvR_no_inr t _ ht h2)
  · cases hvM : (esM.g.st P).vR t with
    | none =>
      rcases hinv.vR_sync P t with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, _, _, _, _, h2⟩
      · exact h1
      · rw [hvM] at h2; cases h2
      · rw [hvM] at h2; cases h2
    | some _ =>
      have := (hinv.vR_dom P t (by simp [hvM])).1; have := hinv.epoch_bound P; omega

private theorem lePhase_of_pure_step {phase1 : Bool} {α : Type} (qr : (Fig8SpecDF Pt ℓ).Domain)
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (u : (Fig8SpecDF Pt ℓ).Range qr)
    (esLoc esLoc' : LocES Pt ℓ) (esM esM' esL : MultiES Pt ℓ)
    (tblM tblM' tblL tblL' : ℕ → SessHSt Pt ℓ)
    (hesL : phase1 = true → esL = esM)
    (hwinL : esLoc.g.win = false) (hwinM : esM.g.win = false)
    (hwinL' : esLoc'.g.win = false) (hwinM' : esM'.g.win = false)
    (hstepLoc : simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (u, esLoc'))
    (hstepM : (simulateQ (pImpl false) (((implEDFPaperBucketRaw (hkM false)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
      pure ((u, esM'), (fun _ => false, tblM')))
    (hstepL : phase1 = true → (simulateQ (pImpl true) (((implEDFPaperBucketRaw (hkM true)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
      pure ((u, esM'), (fun _ => false, tblL')))
    (hcont : LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
      (rMul true (r u) (if phase1 then esM' else esL) none tblL')) :
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  cases phase1
  · dsimp only [LePhase] at hcont ⊢
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' u hwinL hstepLoc,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM tblM' u hwinM hstepM]
    simpa only [hwinL', hwinM', calcWinEp, Bool.false_eq_true, ↓reduceIte] using hcont
  · have heq := hesL rfl; subst esL
    dsimp only [LePhase] at hcont ⊢
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' u hwinL hstepLoc,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM tblM' u hwinM hstepM,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblL tblL' u hwinM (hstepL rfl)]
    simpa only [hwinL', hwinM', calcWinEp, Bool.false_eq_true, ↓reduceIte] using hcont

private theorem sim_reveal_multi_inl_v {phase1 la : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL tbl}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party)
    (hvS : ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
      ∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss))
    (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) :
    (simulateQ (pImpl la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (bFS) 1 4 qep tL par la).reveal
        esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tbl) =
    pure ((some (realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
      (esLoc.g.st P).vS (esLoc.g.st P).vR), esM.h), (fun _ => false, tbl)) := by
  have htcur_eq := (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm
  rcases hvS with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ <;>
    (dsimp only [hooksFSMultiDFBucketPaper]; rw [hv2]; dsimp only; simp only [pure_bind]
     rw [ite_false_eq _ _ ?_]
     · simp only [StateT.run_pure, simulateQ_pure]; congr 4
       refine realParty_eq_of_vp_sync ((hinv.vp_id P).1.trans (hinv.vp_id P).2.symm)
         htcur_eq (hinv.vp_γ_eq P) (hinv.vp_root_eq P) (hinv.vp_cka_eq P) hv1.symm ?_
       funext t; by_cases ht : t < q + 1
       · simp only [ht, ↓reduceIte]
         rcases (hinv.reveal_vR_at P hvR_no_inr t).1 ht with ⟨h1, h2⟩ | ⟨rs, h1, h2⟩ <;> simp [h1, h2]
       · simp only [ht, ↓reduceIte]; exact ((hinv.reveal_vR_at P hvR_no_inr t).2 ht).symm
     · intro hany; obtain ⟨t, ht_mem, ht_m⟩ := List.any_eq_true.mp hany
       cases hv : (esM.g.st P).vR t with
       | none => rw [hv] at ht_m; cases ht_m
       | some v => cases v with
         | inl _ => rw [hv] at ht_m; cases ht_m
         | inr sIdx => exact hvR_no_inr t sIdx (List.mem_range.mp ht_mem) hv)

private theorem sim_reveal_multi_inr_v {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL} {sM' : SessHSt Pt ℓ}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (sIdx : ℕ)
    (hv1 : (esLoc.g.st P).vS = some (ssLoc sIdx))
    (hv2 : (esM.g.st P).vS = some (.inr sIdx))
    (hpub : (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)))
        ((liftFSMultiDFBucket sIdx CryptoGames.FSAEAD.corruptSenderQuery).run esM.h)).run
        (fun _ => false, tblM) =
      pure ((some (ssLoc sIdx), esM.h), (fun _ => false, Function.update tblM sIdx sM')))
    (hvR_no_inr : ∀ t sIdx0, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx0)) :
    let bk0 := (esM.h.book sIdx).getD {}
    let hM1 : MultiHS Pt :=
      { esM.h with book := Function.update esM.h.book sIdx (some { bk0 with sCorr := true }) }
    (simulateQ (pImpl false)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (bFS) 1 4 qep tL par false).reveal
        esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tblM) =
    pure ((some (realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
      (esLoc.g.st P).vS (esLoc.g.st P).vR), hM1), (fun _ => false, Function.update tblM sIdx sM')) := by
  intro bk0 hM1
  have htcur_eq := (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm
  dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  rw [hv2]; dsimp only
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hpub, pure_bind]
  dsimp only; simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  rw [ite_false_eq _ _ ?_]
  · simp only [StateT.run_pure, simulateQ_pure, bk0, hM1]; congr 4
    refine realParty_eq_of_vp_sync ((hinv.vp_id P).1.trans (hinv.vp_id P).2.symm)
      htcur_eq (hinv.vp_γ_eq P) (hinv.vp_root_eq P) (hinv.vp_cka_eq P) hv1.symm ?_
    funext t; by_cases ht : t < q + 1
    · simp only [ht, ↓reduceIte]
      rcases (hinv.reveal_vR_at P hvR_no_inr t).1 ht with ⟨h1, h2⟩ | ⟨rs, h1, h2⟩ <;> simp [h1, h2]
    · simp only [ht, ↓reduceIte]; exact ((hinv.reveal_vR_at P hvR_no_inr t).2 ht).symm
  · intro hany; obtain ⟨t, ht_mem, ht_m⟩ := List.any_eq_true.mp hany
    cases hv : (esM.g.st P).vR t with
    | none => rw [hv] at ht_m; cases ht_m
    | some v => cases v with
      | inl _ => rw [hv] at ht_m; cases ht_m
      | inr sIdx0 => exact hvR_no_inr t sIdx0 (List.mem_range.mp ht_mem) hv

private theorem BucketSimInv.afterCorr_step {phase1 phase1' : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL tblM1} {hLoc1 : LocHS Pt} {hM1 : MultiHS Pt}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party)
    (hp1 : phase1' = true → postLeak tL (esLoc.g.afterCorr P) = false ∧
      ∀ sIdx, ((hM1.book sIdx).getD {}).sCorr = false)
    (hp2 : phase1' = false → postLeak tL (esLoc.g.afterCorr P) = true)
    (hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions)
    (hhM1 : hM1.lfWin = esM.h.lfWin ∧ hM1.cache = esM.h.cache ∧
      hM1.fTable = esM.h.fTable ∧ hM1.sessions = esM.h.sessions)
    (hsinv1 : ∀ sIdx, ActiveSessInv C ℓ encT idOf (!((hM1.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx))
    (hbk_eq1 : ∀ sIdx, ((hM1.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      ((hM1.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans)
    (hbf1 : ∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
      esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
      hM1.book (q * (t1 - healEpoch tL) + j1) = none) :
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.afterCorr P, h := hM1 }
    BSI phase1' rem ssLoc rsLoc
      { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 } esM' (if phase1' then esM' else esL) tblM1 tblL := by
  intro esM'
  have hhealed_imp : ∀ t0, healedBy (esLoc.g.afterCorr P).tL 3 t0 = true → healedBy esLoc.g.tL 3 t0 = true :=
    fun t0 hh => (healedBy_leak_imp esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B)) 3 t0 hh).1
  have htL_mem' : ∀ cur, (esLoc.g.afterCorr P).tL = some cur → cur ∈ (esLoc.g.afterCorr P).leaks := by
    intro cur hcur
    have hl := leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))
    have : (esLoc.g.afterCorr P).tL = (esLoc.g.leak (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))).tL := rfl
    rw [this, hl.1, Option.some.injEq] at hcur; subst hcur; exact hl.2.1
  exact
    { gsync := hinv.gsync.afterCorr_sync P
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM1.1]; exact hinv.lfWin_M
      comp_unhealed := compUnhealed_afterCorr hinv.comp_unhealed
      tL_mem_leaks := htL_mem'
      phase1_props := fun h => by
        obtain ⟨hpl, hsc⟩ := hp1 h
        exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := hp2
      sess_eq := by dsimp only [esM']; rw [hhLoc1.2.2, hhM1.2.2.2]; exact hinv.sess_eq
      sess_nodup := by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.sess_nodup
      sess_zero_le := by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun t0 ht0 => by
        dsimp only [esM']; rw [hhM1.2.2.2]
        exact le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound t0 ht0)
      sess_epoch_ok := fun t0 hne => by dsimp only [esM'] at hne; rw [hhM1.2.2.2] at hne; exact hinv.sess_epoch_ok t0 hne
      fTable_M_iff := fun t0 ik => by dsimp only [esM']; rw [hhM1.2.2.1, hhM1.2.2.2]; exact hinv.fTable_M_iff t0 ik
      fTable_loc_eq := fun t0 ik => by dsimp only [esM']; rw [hhLoc1.2.1, hhM1.2.2.2]; exact hinv.fTable_loc_eq t0 ik
      cache_sync := fun t0 => by dsimp only [esM']; rw [hhLoc1.1, hhM1.2.1, hhM1.2.2.2]; exact hinv.cache_sync t0
      vp_id := hinv.vp_id
      vp_tcur_eq := hinv.vp_tcur_eq
      vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq
      vp_cka_eq := hinv.vp_cka_eq
      vp_cka_cache := fun Q hQ => by dsimp only [esM']; rw [hhM1.2.1]; exact hinv.vp_cka_cache Q hQ
      epoch_bound := fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q)
      vS_sync := fun Q => by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.vS_sync Q
      vR_dom := hinv.vR_dom
      vR_sync := fun Q t0 => by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.vR_sync Q t0
      sess_inv := hsinv1
      ss_fresh := hinv.ss_fresh
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := fun t0 j h1 h2 h3 h4 h5 => hbf1 t0 j h1 h2 h3 h4 (hhealed_imp t0 h5)
      trans_meta := fun rec hr => by
        rcases hinv.trans_meta rec hr with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, fun ht => by dsimp only [esM']; rw [hhM1.2.1]; exact h5 ht⟩
      cache_empty_gt := fun t0 hlt => by dsimp only [esM']; rw [hhM1.2.1]; exact hinv.cache_empty_gt t0 hlt
      healed_sender_pin := fun Q t0 j hs ht hv hh => by
        dsimp only [esM'] at hs ht hv hh ⊢
        rw [(hbk_eq1 _).1, hhM1.2.1]; exact hinv.healed_sender_pin Q t0 j hs ht hv (hhealed_imp t0 hh)
      healed_vR_pin := fun Q t0 sIdx hv hh => by
        dsimp only [esM'] at hv hh ⊢; rw [hhM1.2.1]; exact hinv.healed_vR_pin Q t0 sIdx hv (hhealed_imp t0 hh)
      healed_book_trans := fun t0 sIdx hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢
        rw [(hbk_eq1 sIdx).2]; rw [hhM1.2.1] at hp
        exact hinv.healed_book_trans t0 sIdx (hhealed_imp t0 hh) hro hp }

private theorem step_corr_v {phase1 : Bool} {α : Type}
    (P : Party) (r : Option (Fig8St Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ (ph' : Bool), (ph' = true → phase1 = true) →
      ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI ph' rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase ph' (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inr P)
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  by_cases hallow : esLoc.g.corrAllowedPaper P = true
  · have hallowM : esM.g.corrAllowedPaper P = true := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow
    have htcur_loc := (hinv.vp_tcur_eq P).1
    have htcur_M := (hinv.vp_tcur_eq P).2
    have hepA : esLoc.g.epoch .A = esM.g.epoch .A := congrFun hinv.gsync.epoch_eq .A
    have hepB : esLoc.g.epoch .B = esM.g.epoch .B := congrFun hinv.gsync.epoch_eq .B
    by_cases hguard : (mode == some false &&
        (!(esLoc.g.epoch P < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true
    · apply lePhase_of_leOne
      have hguardL : (mode == some false &&
          (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true := by
        rwa [htcur_loc]
      have hguardM : (mode == some false &&
          (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = true := by
        rwa [htcur_M, ← hepA, ← hepB]
      have hstepLoc : simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
          pure (none, { esLoc with abort := true }) := by
        simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftH_run_eq]
        dsimp only [hkLocOpt, hooksSlotBucketOptAt]
        simp only [hguardL, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
      have hstepM : (simulateQ (pImpl false) (((implEDFPaperBucketRaw (hkM false)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
          pure ((none, { esM with abort := true }), (fun _ => false, tblM)) := by
        simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftH_run_eq]
        rw [hkMultiOpt_reveal]
        simp only [hguardM, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
      rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ none hinv.win_false hstepLoc,
          runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM none hwinM hstepM]
      simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
      exact exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks (r none)
        { esLoc with abort := true } { esM with abort := true } none tblM
        (by simp) rfl hinv.gsync.win_eq.symm hinv.gsync.leaks_eq.symm hinv.gsync.corrs_eq.symm
    · have hguardL : (mode == some false &&
          (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = false := by
        rw [htcur_loc]; exact Bool.eq_false_iff.mpr hguard
      have hguardM : (mode == some false &&
          (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = false := by
        rw [htcur_M, ← hepA, ← hepB]; exact Bool.eq_false_iff.mpr hguard
      let hLoc1 : LocHS Pt :=
        if !postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL) then
          { esLoc.h with lc := some (esLoc.g.st P).tcur }
        else esLoc.h
      have hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions := by
        dsimp only [hLoc1]; split <;> exact ⟨rfl, rfl, rfl⟩
      let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
      have hstepLoc : simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
          pure (some stOut, { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 }) := by
        simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftH_run_eq]
        dsimp only [hkLocOpt, hooksSlotBucketOptAt]; simp only [hguardL, Bool.false_eq_true, ↓reduceIte]
        by_cases hcond : (!postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL)) = true <;>
          simp only [StateT.run_bind, StateT.run_get, hcond, Bool.false_eq_true, ↓reduceIte,
            StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, hLoc1, stOut]
      have hstepM_of (la : Bool) (tbl tbl1 : ℕ → SessHSt Pt ℓ) (hM1 : MultiHS Pt)
          (hrevM : (simulateQ (pImpl la)
            (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
              (bFS) 1 4 qep tL par la).reveal
              esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tbl) =
            pure ((some stOut, hM1), (fun _ => false, tbl1))) :
          (simulateQ (pImpl la) (((implEDFPaperBucketRaw (hkM la)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
          pure ((some stOut, { esM with g := esM.g.afterCorr P, h := hM1 }), (fun _ => false, tbl1)) := by
        simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftH_run_eq]
        rw [hkMultiOpt_reveal]
        simp only [hguardM, Bool.false_eq_true, ↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind, hrevM,
          pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      by_cases hpl_after : postLeak tL (esLoc.g.afterCorr P) = true
      · apply lePhase_of_leOne
        rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ (some stOut) hinv.win_false hstepLoc]
        simp only [show (esLoc.g.afterCorr P).win = false from hinv.win_false, calcWinEp, Bool.false_eq_true, ↓reduceIte]
        let pInr : ℕ → Bool := fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false
        by_cases hany : ((List.range (q + 1)).any pInr) = true
        · obtain ⟨t0, _, ht_inr⟩ := List.any_eq_true.mp hany
          dsimp only [pInr] at ht_inr
          cases hvRt : (esM.g.st P).vR t0 with
          | none => rw [hvRt] at ht_inr; cases ht_inr
          | some v =>
            cases v with
            | inl _ => rw [hvRt] at ht_inr; cases ht_inr
            | inr sIdx0 =>
              have hdom := hinv.vR_dom P t0 (by simp [hvRt])
              have hsyncR := hinv.vR_sync P t0; rw [hvRt] at hsyncR
              rcases hsyncR with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨j, _, _, hbk0, _, _, _, _⟩
              · cases h0
              · cases h0
              · have hlt_ep := ltOpt_of_inStage2BucketGen_le hbk0 hdom.1
                have hmem_corr : (Party.receiverOf t0, esLoc.g.epoch P) ∈ (esLoc.g.afterCorr P).corrs := by
                  rw [← hdom.2]; simp [GameState.afterCorr, GameState.leak]
                exact leOne_of_lhs_zero (df_cLoc_zero_of_receiver_corr (hkL)
                  (fun _ _ _ new => rfl) qep maxForwardJumps (mode != some false) tL par
                  isHonestHdrSlotBucket hbk0 hlt_ep
                  (r (some stOut)) { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 } none
                  hmem_corr (fun _ h => nomatch h))
        · have hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx) := fun t sIdx ht hv =>
            hany (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [pInr, hv]⟩)
          have hvS_step : ∃ (hM1 : MultiHS Pt) (tblM1 : ℕ → SessHSt Pt ℓ),
              (simulateQ (pImpl false)
                (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                  (bFS) 1 4 qep tL par false).reveal
                  esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tblM) =
              pure ((some stOut, hM1), (fun _ => false, tblM1)) ∧
              (hM1.lfWin = esM.h.lfWin ∧ hM1.cache = esM.h.cache ∧ hM1.fTable = esM.h.fTable ∧ hM1.sessions = esM.h.sessions) ∧
              (∀ sIdx, ActiveSessInv C ℓ encT idOf (!((hM1.book sIdx).getD {}).sCorr) (ks sIdx)
                (ssLoc sIdx) (rsLoc sIdx) ((hM1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx)) ∧
              (∀ sIdx, ((hM1.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
                ((hM1.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) ∧
              (∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
                esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
                hM1.book (q * (t1 - healEpoch tL) + j1) = none) := by
            rcases hinv.vS_sync P with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ |
                ⟨t0, j, _, _, hP_send, _, hbk0, _, hj_len, hv1, hv2⟩
            · exact ⟨esM.h, tblM, sim_reveal_multi_inl_v hinv P (.inl ⟨hv1, hv2⟩) hvR_no_inr,
                ⟨rfl, rfl, rfl, rfl⟩, hinv.sess_inv, fun _ => ⟨rfl, rfl⟩, hinv.book_fresh_before_send⟩
            · exact ⟨esM.h, tblM, sim_reveal_multi_inl_v hinv P (.inr ⟨ss, hv1, hv2⟩) hvR_no_inr,
                ⟨rfl, rfl, rfl, rfl⟩, hinv.sess_inv, fun _ => ⟨rfl, rfl⟩, hinv.book_fresh_before_send⟩
            · let sIdx := q * (t0 - healEpoch tL) + j
              let bk0 := (esM.h.book sIdx).getD {}
              have hinv0 : ActiveSessInv C ℓ encT idOf false (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk0 (tblM sIdx) (tblL sIdx) := by
                have hs0 := hinv.sess_inv sIdx; dsimp only [bk0] at hs0 ⊢
                cases hc : ((esM.h.book sIdx).getD {}).sCorr
                · rw [hc] at hs0; exact activeSessInv_to_phase2 C ℓ encT idOf hs0
                · rw [hc] at hs0; exact hs0
              rcases activeSessInv_corruptSender C ℓ encT idOf hinv0 with ⟨sM', hcs, hinv0'⟩
              let hM1 : MultiHS Pt := { esM.h with book := Function.update esM.h.book sIdx (some { bk0 with sCorr := true }) }
              refine ⟨hM1, Function.update tblM sIdx sM',
                sim_reveal_multi_inr_v hinv P sIdx hv1 hv2 (sim_liftFS_corruptSender_run C ℓ encT idOf sIdx esM.h tblM hcs) hvR_no_inr,
                ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
              · intro sIdx'; rcases eq_or_ne sIdx' sIdx with rfl | hs
                · simpa [hM1, bk0] using hinv0'
                · simp [hM1, hs, hinv.sess_inv sIdx']
              · intro sIdx'; rcases eq_or_ne sIdx' sIdx with rfl | hs
                · simp [hM1, bk0]
                · simp [hM1, hs]
              · intro t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
                have hne_t : t1 ≠ t0 := fun heq => by subst heq; rw [← hP_send] at hep1_lt; omega
                have hne_idx : q * (t1 - healEpoch tL) + j1 ≠ sIdx := fun heq =>
                  hne_t (bucketSlot_inj htH1 (healEpoch_le_of_gen4 hbk0) hj1_lt (hinv.j_lt_q hj_len) heq).1
                simp only [hM1, Function.update_of_ne hne_idx]
                exact hinv.book_fresh_before_send t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
          rcases hvS_step with ⟨hM1, tblM1, hM_eval, hhM1, hsinv1, hbk_eq1, hbf1⟩
          rw [runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM1 (some stOut) hwinM
            (hstepM_of false tblM tblM1 hM1 hM_eval)]
          simp only [show (esM.g.afterCorr P).win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          exact hIH false (fun hp => Bool.noConfusion hp) (some stOut) ssLoc rsLoc _ _ esL tblM1 tblL
            (hinv.afterCorr_step P (fun hp => Bool.noConfusion hp) (fun _ => hpl_after)
              hhLoc1 hhM1 hsinv1 hbk_eq1 hbf1)
      · have hpl_after_f := Bool.eq_false_iff.mpr hpl_after
        have hp1_t : phase1 = true := by
          cases hp : phase1
          · have := postLeak_afterCorr_of_postLeak P (hinv.phase2_props hp); rw [hpl_after_f] at this; cases this
          · rfl
        have hno_gen4_le : ∀ t0, t0 ≤ esLoc.g.epoch P → inStage2BucketGen 4 tL par t0 = false := fun t0 ht0_le => by
          cases hbk' : inStage2BucketGen 4 tL par t0
          · rfl
          · exfalso
            have hlt_ep := ltOpt_of_inStage2BucketGen_le hbk' ht0_le
            have hle_max : esLoc.g.epoch P ≤ maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B)) :=
              le_trans (by cases P <;> simp) (leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))).2.2.2.1
            have hpl_true : postLeak tL (esLoc.g.afterCorr P) = true := by
              change ltOpt tL (maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))) = true
              cases tL with
              | none => rfl
              | some l => simp only [ltOpt, decide_eq_true_eq] at hlt_ep ⊢; omega
            rw [hpl_after_f] at hpl_true; cases hpl_true
        have hvR_no_inr : ∀ t0 sIdx, (esM.g.st P).vR t0 ≠ some (.inr sIdx) := fun t0 sIdx hv => by
          have hdom := (hinv.vR_dom P t0 (by simp [hv])).1
          rcases hinv.vR_sync P t0 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, hbk0, _, _, _, _⟩
          · rw [hv] at h2; cases h2
          · rw [hv] at h2; cases h2
          · rw [hno_gen4_le t0 hdom] at hbk0; cases hbk0
        have hrevM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) : (simulateQ (pImpl la)
              (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                (bFS) 1 4 qep tL par la).reveal
                esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tbl) =
            pure ((some stOut, esM.h), (fun _ => false, tbl)) := by
          rcases hinv.vS_sync P with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ | ⟨t0, _, ht0_le, _, _, _, hbk0, _, _, _, _⟩
          · exact sim_reveal_multi_inl_v hinv P (.inl ⟨hv1, hv2⟩) (fun t s _ => hvR_no_inr t s)
          · exact sim_reveal_multi_inl_v hinv P (.inr ⟨ss, hv1, hv2⟩) (fun t s _ => hvR_no_inr t s)
          · rw [hno_gen4_le t0 ht0_le] at hbk0; cases hbk0
        refine lePhase_of_pure_step qr r (some stOut) esLoc { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 }
          esM { esM with g := esM.g.afterCorr P } esL tblM tblM tblL tblL hesL_eq
          hinv.win_false hwinM hinv.win_false hwinM hstepLoc
          (hstepM_of false tblM tblM esM.h (hrevM false tblM))
          (fun _ => hstepM_of true tblL tblL esM.h (hrevM true tblL)) ?_
        exact hIH phase1 id (some stOut) ssLoc rsLoc _ _ _ tblM tblL
          (hinv.afterCorr_step P (fun h => ⟨hpl_after_f, (hinv.phase1_props h).2.2⟩)
            (fun h => by rw [hp1_t] at h; cases h)
            hhLoc1 ⟨rfl, rfl, rfl, rfl⟩ hinv.sess_inv (fun _ => ⟨rfl, rfl⟩) hinv.book_fresh_before_send)
  · have hallow_f := Bool.eq_false_iff.mpr hallow
    have hallowM_f : esM.g.corrAllowedPaper P = false := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow_f
    refine lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_loc, hinv.win_false, hallow_f])
      (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hwinM, hallowM_f])
      (fun _ => by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hwinM, hallowM_f]) ?_
    exact hIH phase1 id none ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL
      (by cases phase1 with
        | false => exact hinv.mono_rem (Nat.le_succ rem)
        | true => rw [hesL_eq rfl] at hinv; exact hinv.mono_rem (Nat.le_succ rem))

private theorem sim_fsSend_multi_inl_v {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 : ℕ) (ss : BSS)
    (h : Header Pt) (m : BMsg) (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pImpl la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (bFS) 1 4 qep tL par la).fsSend
        ctx P t0 (.inl ss) h m none).run hM)).run (fun _ => false, tbl) =
    pure (((some (.inl ((bFS).send ss h m).1, ((bFS).send ss h m).2)), hM),
      (fun _ => false, tbl)) := by
  simp [hooksFSMultiDFBucketPaper]

private theorem sim_fsSend_multi_inr_nocheck_v {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (m : BMsg)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hnocheck : (!(ctx.safeCh 3 P) && !((hM.book sIdx).getD {}).sCorr) = false)
    {e : BCt} {s' : SessHSt Pt ℓ}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl sIdx) = pure (some e, s')) :
    let bk := (hM.book sIdx).getD {}
    let bk' : FSMultiBook Pt (BCt) :=
      { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, h, e) :: bk.fsTrans }
    (simulateQ (pImpl la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (bFS) 1 4 qep tL par la).fsSend
        ctx P t0 (.inr sIdx) h m none).run hM)).run (fun _ => false, tbl) =
    pure ((some (.inr sIdx, e), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx s')) := by
  intro bk bk'
  dsimp only [hooksFSMultiDFBucketPaper]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnocheck, Bool.false_eq_true, ↓reduceIte, Bool.not_true, simulateQ_bind]
  rw [sim_liftFS_transmit_run C ℓ encT idOf la sIdx h m hM tbl htx]
  dsimp only [bk', bk]; simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]

private theorem sim_fsSend_multi_inr_corrupt_v
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (m : BMsg)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hcheck : (!(ctx.safeCh 3 P) && !((hM.book sIdx).getD {}).sCorr) = true)
    {ssOut : BSS} {sM1 sM2 : SessHSt Pt ℓ}
    (hcorr : ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () :
        StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = pure (some ssOut, sM1))
    {e : BCt}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 false) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run sM1 = pure (some e, sM2)) :
    let bk := (hM.book sIdx).getD {}
    let bk' : FSMultiBook Pt (BCt) :=
      { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, h, e) :: bk.fsTrans }
    (simulateQ (pImpl false)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (bFS) 1 4 qep tL par false).fsSend
        ctx P t0 (.inr sIdx) h m none).run hM)).run (fun _ => false, tbl) =
    pure ((some (.inr sIdx, e), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx sM2)) := by
  intro bk bk'
  dsimp only [hooksFSMultiDFBucketPaper]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hcheck, ↓reduceIte, simulateQ_bind]
  rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tbl hcorr]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, simulateQ_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let hM1 : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some { bk with sCorr := true }) }
  let tbl1 := Function.update tbl sIdx sM1
  have htx1 : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 false) (DG (lChainPRG C.F))
      (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl1 sIdx) = pure (some e, sM2) := by
    simpa [tbl1] using htx
  rw [sim_liftFS_transmit_run C ℓ encT idOf false sIdx h m hM1 tbl1 htx1]
  have htbl_upd : Function.update tbl1 sIdx sM2 = Function.update tbl sIdx sM2 := by
    funext i; by_cases hi : i = sIdx <;> simp [tbl1, hi]
  have hbk_upd : Function.update hM1.book sIdx (some { (hM1.book sIdx).getD {} with
        fsCount := ((hM1.book sIdx).getD {}).fsCount + 1,
        fsTrans := (((hM1.book sIdx).getD {}).fsCount + 1, h, e) :: ((hM1.book sIdx).getD {}).fsTrans }) =
      Function.update hM.book sIdx (some bk') := by
    funext i; by_cases hi : i = sIdx
    · subst hi; simp [hM1, bk', bk]
    · simp [hM1, hi]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htbl_upd]
  rw [hbk_upd]

private theorem BucketSimInv.of_record {phase1 phase1' : Bool}
    {ssLoc ssLoc' rsLoc esLoc esM esL tblM tblM' tblL tblL'}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) {s1Loc : GameState (LocVP Pt) (BMsg) (Fig8C Pt)}
    {s1M : GameState (MultiVP Pt) (BMsg) (Fig8C Pt)}
    (stLoc' : LocVP Pt) (stM' : MultiVP Pt)
    (rec_ : Record (BMsg) (Fig8C Pt))
    (hLoc' : LocHS Pt) (hM' : MultiHS Pt)
    (hgs1 : GSync s1Loc s1M)
    (hstLoc1 : s1Loc.st = esLoc.g.st) (hstM1 : s1M.st = esM.g.st)
    (hwin1 : s1Loc.win = esLoc.g.win) (hcu1 : CompUnhealed s1Loc)
    (htL1 : ∀ cur, s1Loc.tL = some cur → cur ∈ s1Loc.leaks)
    (hsend_r : rec_.pos.sender = P) (hep_r : rec_.pos.epoch = s1Loc.epoch P)
    (hep_ge : ∀ Q, esLoc.g.epoch Q ≤ s1Loc.epoch Q)
    (hep_bound : ∀ Q, s1Loc.epoch Q + rem ≤ q)
    (hvp_P : stLoc'.id = P ∧ stM'.id = P ∧ stLoc'.tcur = s1Loc.epoch P ∧ stM'.tcur = s1Loc.epoch P ∧
      stLoc'.γ = stM'.γ ∧ stLoc'.root = stM'.root ∧ stLoc'.curCkaMsg = stM'.curCkaMsg ∧
      stLoc'.vR = (esLoc.g.st P).vR ∧ stM'.vR = (esM.g.st P).vR)
    (h_ne_ep : ∀ Q, Q ≠ P → s1Loc.epoch Q = esLoc.g.epoch Q)
    (hlfWin' : hM'.lfWin = false)
    (hp1' : phase1' = true → postLeak tL s1Loc = false ∧ ∀ sIdx, ((hM'.book sIdx).getD {}).sCorr = false)
    (hp2' : phase1' = false → postLeak tL s1Loc = true)
    (hsess_eq' : hLoc'.sessions = hM'.sessions)
    (hsess_nodup' : ∀ τ, (hM'.sessions τ).Nodup)
    (hsess_zero' : (hM'.sessions 0).length ≤ q)
    (hsess_pos' : ∀ τ, 1 ≤ τ → (hM'.sessions τ).length + rem ≤ q)
    (hsess_ok' : ∀ τ, hM'.sessions τ ≠ [] →
      !(qep + 1 < τ) = true ∧ inStage2BucketGen 4 tL par τ = true ∧ !(tL.isSome && (τ == healEpoch tL)) = true)
    (hsess_le : ∀ τ, (esM.h.sessions τ).length ≤ (hM'.sessions τ).length)
    (hfM' : ∀ τ ik, ((hM'.fTable τ).lookup ik).isSome = decide (ik ∈ hM'.sessions τ))
    (hfLoc' : ∀ τ ik, (hLoc'.fTable τ).lookup ik =
      if ik ∈ hM'.sessions τ then some (ks (q * (τ - healEpoch tL) + (hM'.sessions τ).idxOf ik)) else none)
    (hcache_sync' : ∀ τ, (hLoc'.cache τ = none ∧ hM'.cache τ = none) ∨
      (∃ Tc σc kVal, 1 ≤ τ ∧ hLoc'.cache τ = some (Tc, σc, kVal) ∧ hM'.cache τ = some (Tc, σc, kVal, none)) ∨
      (∃ Tc σc kMulti j, 1 ≤ τ ∧ j < (hM'.sessions τ).length ∧
        !(qep + 1 < τ) = true ∧ inStage2BucketGen 4 tL par τ = true ∧ !(tL.isSome && (τ == healEpoch tL)) = true ∧
        let sIdx := q * (τ - healEpoch tL) + j
        hLoc'.cache τ = some (Tc, σc, ks sIdx) ∧ hM'.cache τ = some (Tc, σc, kMulti, some sIdx)))
    (hcka_cache' : ∀ Q, Q.sendsIn (s1Loc.epoch Q) = true →
      ((s1Loc.epoch Q = 0 ∧ (Function.update s1Loc.st P stLoc' Q).curCkaMsg = none ∧
        ((inStage2BucketGen 4 tL par 0 = false ∧ ∃ ss, (Function.update s1M.st P stM' Q).vS = some (.inl ss)) ∨
         (inStage2BucketGen 4 tL par 0 = true ∧ (Function.update s1M.st P stM' Q).vS = some (.inr 0)))) ∨
       (1 ≤ s1Loc.epoch Q ∧ ∃ Tc σc kMulti optIdx,
         (Function.update s1Loc.st P stLoc' Q).curCkaMsg = some Tc ∧
         hM'.cache (s1Loc.epoch Q) = some (Tc, σc, kMulti, optIdx) ∧
         ((optIdx = none ∧ ∃ ss, (Function.update s1M.st P stM' Q).vS = some (.inl ss)) ∨
          (∃ sIdx, optIdx = some sIdx ∧ (Function.update s1M.st P stM' Q).vS = some (.inr sIdx))))))
    (hvS_sync' : ∀ Q,
      ((Function.update s1Loc.st P stLoc' Q).vS = none ∧ (Function.update s1M.st P stM' Q).vS = none) ∨
      (∃ ss, (Function.update s1Loc.st P stLoc' Q).vS = some ss ∧ (Function.update s1M.st P stM' Q).vS = some (.inl ss)) ∨
      (∃ t0 j, t0 ≤ s1Loc.epoch Q ∧ (Q.sendsIn (s1Loc.epoch Q) = true → t0 = s1Loc.epoch Q) ∧
        Q = Party.senderOf t0 ∧ !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
        !(tL.isSome && (t0 == healEpoch tL)) = true ∧ j < (hM'.sessions t0).length ∧
        let sIdx := q * (t0 - healEpoch tL) + j
        (Function.update s1Loc.st P stLoc' Q).vS = some (ssLoc' sIdx) ∧
        (Function.update s1M.st P stM' Q).vS = some (.inr sIdx)))
    (hsess_inv' : ∀ sIdx, ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc' sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx))
    (hss_fresh' : ∀ τ j, 1 ≤ τ → healEpoch tL ≤ τ → j < q → s1Loc.epoch (Party.senderOf τ) < τ →
      ssLoc' (q * (τ - healEpoch tL) + j) = (bFS).initSender (ks (q * (τ - healEpoch tL) + j)))
    (hbook_fresh' : ∀ τ j, 1 ≤ τ → healEpoch tL ≤ τ → j < q → s1Loc.epoch (Party.senderOf τ) < τ →
      healedBy s1Loc.tL 3 τ = true → hM'.book (q * (τ - healEpoch tL) + j) = none)
    (htrans_meta' : ∀ r' ∈ rec_ :: s1Loc.trans,
      r'.ct.1.1 = r'.pos.epoch ∧ r'.pos.sender = Party.senderOf r'.pos.epoch ∧
      r'.pos.epoch ≤ s1Loc.epoch r'.pos.sender ∧ (r'.pos.epoch = 0 → r'.ct.1 = (0, none)) ∧
      (1 ≤ r'.pos.epoch → ∃ Tc, r'.ct.1 = (r'.pos.epoch, some Tc) ∧
        ∃ σc kMulti optIdx, hM'.cache r'.pos.epoch = some (Tc, σc, kMulti, optIdx)))
    (hcache_empty' : ∀ τ, s1Loc.epoch (Party.senderOf τ) < τ → hM'.cache τ = none)
    (hsender_pin' : ∀ Q τ j, Q.sendsIn (s1Loc.epoch Q) = true → τ = s1Loc.epoch Q →
      (Function.update s1M.st P stM' Q).vS = some (.inr (q * (τ - healEpoch tL) + j)) →
      healedBy s1Loc.tL 3 τ = true →
      let sIdx := q * (τ - healEpoch tL) + j
      Function.update s1Loc.idx P rec_.pos.idx Q = ((hM'.book sIdx).getD {}).fsCount ∧
      ((τ = 0 ∧ j = 0 ∧ (Function.update s1M.st P stM' Q).curCkaMsg = none) ∨
       (1 ≤ τ ∧ ∃ Tc σc kMulti, (Function.update s1M.st P stM' Q).curCkaMsg = some Tc ∧
         hM'.cache τ = some (Tc, σc, kMulti, some sIdx))))
    (hvR_pin' : ∀ Q τ sIdx, (esM.g.st Q).vR τ = some (.inr sIdx) → healedBy s1Loc.tL 3 τ = true →
      (τ = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
      (1 ≤ τ ∧ ∃ Tc σc kMulti, hM'.cache τ = some (Tc, σc, kMulti, some sIdx)))
    (hbook_trans' : ∀ τ sIdx, healedBy s1Loc.tL 3 τ = true →
      (esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx)) →
      ((τ = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ τ ∧ ∃ Tc σc kMulti, hM'.cache τ = some (Tc, σc, kMulti, some sIdx))) →
      ((hM'.book sIdx).getD {}).fsTrans =
        ((rec_ :: s1Loc.trans).filter (fun r => r.pos.epoch == τ)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))) :
    let esLoc' : LocES Pt ℓ := { esLoc with g := s1Loc.record 3 P stLoc' rec_ false, h := hLoc' }
    let esM' : MultiES Pt ℓ := { esM with g := s1M.record 3 P stM' rec_ false, h := hM' }
    BSI phase1' rem ssLoc' rsLoc esLoc' esM' (if phase1' then esM' else esL) tblM' tblL' := by
  intro esLoc' esM'
  have hrec_pr := record_preserve_props s1Loc P stLoc' rec_ hsend_r hep_r hcu1 htL1
  have hvR_orig : ∀ Q τ, (Function.update s1Loc.st P stLoc' Q).vR τ = (esLoc.g.st Q).vR τ ∧
      (Function.update s1M.st P stM' Q).vR τ = (esM.g.st Q).vR τ := fun Q τ => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp [hvp_P.2.2.2.2.2.2.2.1, hvp_P.2.2.2.2.2.2.2.2]
    · simp [Function.update_of_ne hQ, hstLoc1, hstM1]
  exact
    { gsync := hgs1.record_sync 3 P stLoc' stM' rec_ false
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := by dsimp only [esLoc']; rw [hrec_pr.2.2.2, hwin1]; exact hinv.win_false
      lfWin_M := hlfWin'
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := fun h => by obtain ⟨hpl, hsc⟩ := hp1' h; exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := hp2'
      sess_eq := hsess_eq'
      sess_nodup := hsess_nodup'
      sess_zero_le := hsess_zero'
      sess_pos_bound := hsess_pos'
      sess_epoch_ok := hsess_ok'
      fTable_M_iff := hfM'
      fTable_loc_eq := hfLoc'
      cache_sync := hcache_sync'
      vp_id := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact ⟨by simpa using hvp_P.1, by simpa using hvp_P.2.1⟩
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, (hinv.vp_id Q).1, (hinv.vp_id Q).2]
      vp_tcur_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact ⟨by simpa using hvp_P.2.2.1, by simpa using hvp_P.2.2.2.1⟩
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, h_ne_ep Q hQ, (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
      vp_γ_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa using hvp_P.2.2.2.2.1
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa using hvp_P.2.2.2.2.2.1
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa using hvp_P.2.2.2.2.2.2.1
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_cka_eq Q]
      vp_cka_cache := hcka_cache'
      epoch_bound := hep_bound
      vS_sync := hvS_sync'
      vR_dom := fun Q τ hdom => by
        dsimp only [esLoc', esM', GameState.record] at hdom ⊢
        rw [(hvR_orig Q τ).2] at hdom
        obtain ⟨hle, hrecQ⟩ := hinv.vR_dom Q τ hdom
        exact ⟨le_trans hle (hep_ge Q), hrecQ⟩
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        rw [(hvR_orig Q τ).1, (hvR_orig Q τ).2]
        rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQ_rec, hc', hb', ht', hj', hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨j', hQ_rec, hc', hb', ht', lt_of_lt_of_le hj' (hsess_le τ), hv1, hv2⟩)
      sess_inv := hsess_inv'
      ss_fresh := hss_fresh'
      rs_fresh := fun τ j h1 h2 h3 hlt => hinv.rs_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hep_ge _) hlt)
      book_fresh_before_send := hbook_fresh'
      trans_meta := htrans_meta'
      cache_empty_gt := hcache_empty'
      healed_sender_pin := fun Q τ j hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢
        exact hsender_pin' Q τ j hsQ hτ hvS hh
      healed_vR_pin := fun Q τ sIdx hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢
        rw [(hvR_orig Q τ).2] at hvR; exact hvR_pin' Q τ sIdx hvR hh
      healed_book_trans := fun τ sIdx hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢
        have hro' : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx) := by
          rcases hro with hlt | hvR
          · exact Or.inl (lt_of_le_of_lt (hep_ge _) hlt)
          · rw [(hvR_orig _ τ).2] at hvR; exact Or.inr hvR
        exact hbook_trans' τ sIdx hh hro' hp }

private theorem BucketSimInv.transmit_newEp_inl {phase1 phase1' : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : BMsg) (bad : Bool)
    {s1Loc s1M}
    (hepLoc : esLoc.g.epMgmt 3 qep P bad = some s1Loc) (hepM : esM.g.epMgmt 3 qep P bad = some s1M)
    (hgs1 : GSync s1Loc s1M)
    (hp1 : phase1' = true → postLeak tL s1Loc = false ∧ ∀ sIdx, ((esM.h.book sIdx).getD {}).sCorr = false)
    (hp2 : phase1' = false → postLeak tL s1Loc = true)
    (hs : P.sendsIn (esLoc.g.epoch P + 1) = true)
    (hLoc1 : LocHS Pt)
    (hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions)
    (γ' : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (Tc : Pt) (σ' kVal : BitVec 256) :
    let t0 := esLoc.g.epoch P + 1
    let hdr : Header Pt := (t0, some Tc)
    let ss0 := (bFS).initSender kVal
    let o := (bFS).send ss0 hdr m
    let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some (.inl o.1) }
    let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩
    let esLoc' : LocES Pt ℓ :=
      { esLoc with g := s1Loc.record 3 P stLoc' rec_ false
                   h := { hLoc1 with cache := Function.update hLoc1.cache t0 (some (Tc, σ', kVal)) } }
    let esM' : MultiES Pt ℓ :=
      { esM with g := s1M.record 3 P stM' rec_ false
                 h := { esM.h with cache := Function.update esM.h.cache t0 (some (Tc, σ', kVal, none)) } }
    BSI phase1' rem ssLoc rsLoc esLoc' esM' (if phase1' then esM' else esL) tblM tblL := by
  intro t0 hdr ss0 o stLoc' stM' rec_ esLoc' esM'
  have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
  have hstM1 : s1M.st = esM.g.st := epMgmt_st_eq hepM
  obtain ⟨_, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
  have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
  have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
  have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
  have hcache0_none : esM.h.cache t0 = none := hinv.cache_empty_gt t0 (by rw [← hP_send]; dsimp only [t0]; omega)
  refine hinv.of_record P stLoc' stM' rec_
    { hLoc1 with cache := Function.update hLoc1.cache t0 (some (Tc, σ', kVal)) }
    { esM.h with cache := Function.update esM.h.cache t0 (some (Tc, σ', kVal, none)) }
    hgs1 hstLoc1 hstM1 hpr.2.2.1 hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1 rfl (by simp [rec_, hep1_P])
    hpr.2.2.2.2.2.2.2.2.2
    (fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> [rw [hep1_P]; simp only [hep1_loc, Function.update_of_ne hQ]] <;>
      (have := hinv.epoch_bound Q; dsimp only [t0] at *; omega))
    ⟨(hinv.vp_id P).1, (hinv.vp_id P).2, hep1_P.symm, hep1_P.symm, rfl, rfl, rfl, rfl, rfl⟩
    (fun Q hQ => by simp [hep1_loc, Function.update_of_ne hQ])
    hinv.lfWin_M hp1 hp2 (by rw [hhLoc1.2.2]; exact hinv.sess_eq) hinv.sess_nodup hinv.sess_zero_le
    (fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
    hinv.sess_epoch_ok (fun _ => le_rfl) hinv.fTable_M_iff
    (fun τ ik => by rw [hhLoc1.2.1]; exact hinv.fTable_loc_eq τ ik)
    (fun τ => by
      rcases eq_or_ne τ t0 with rfl | hτ
      · exact Or.inr (Or.inl ⟨Tc, σ', kVal, ht0_pos, by simp, by simp⟩)
      · dsimp only; rw [Function.update_of_ne hτ, Function.update_of_ne hτ, hhLoc1.1]; exact hinv.cache_sync τ)
    (fun Q hQ_sends => by
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr ⟨by rw [hep1_P]; exact ht0_pos, Tc, σ', kVal, none, by simp [stLoc'], by simp [hep1_P], Or.inl ⟨rfl, o.1, by simp [stM']⟩⟩
      · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
        rw [hepQ] at hQ_sends ⊢; simp only [Function.update_of_ne hQ, hstLoc1, hstM1]
        rcases hinv.vp_cka_cache Q hQ_sends with h0 | ⟨h1, Tc', σc', kMulti', optIdx, hc, hcache, hv⟩
        · exact Or.inl h0
        · have hne_t0 : esLoc.g.epoch Q ≠ t0 := fun heq => by
            rw [heq] at hQ_sends; exact hQ ((sendsIn_iff_senderOf Q t0).mp hQ_sends |>.trans hP_send.symm)
          exact Or.inr ⟨h1, Tc', σc', kMulti', optIdx, hc, by simp [Function.update_of_ne hne_t0, hcache], hv⟩)
    (fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr (Or.inl ⟨o.1, by simp [stLoc'], by simp [stM']⟩)
      · rw [Function.update_of_ne hQ, Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc, Function.update_of_ne hQ]
        exact hinv.vS_sync Q)
    hinv.sess_inv
    (fun τ j h1 h2 h3 hlt => hinv.ss_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt))
    (fun τ j h1 h2 h3 hlt hh => hinv.book_fresh_before_send τ j h1 h2 h3
      (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt) (hpr.2.2.2.2.2.2.2.2.1 τ hh))
    (fun r' hr' => by
      rw [hpr.2.1] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr_old
      · exact ⟨rfl, hP_send, by simp [rec_, hep1_P], fun h0 => by simp [rec_, t0] at h0,
          fun _ => ⟨Tc, rfl, σ', kVal, none, by simp [rec_]⟩⟩
      · rcases hinv.trans_meta r' hr_old with ⟨h1, h2, h3, h4, h5⟩
        have hne_t0 : r'.pos.epoch ≠ t0 := fun heq => by
          rw [heq, ← hP_send] at h2; rw [heq, h2] at h3; dsimp only [t0] at h3; omega
        exact ⟨h1, h2, le_trans h3 (hpr.2.2.2.2.2.2.2.2.2 _), h4, fun hpos => by
          rcases h5 hpos with ⟨Tc', hct, σc, kMulti, optIdx, hc⟩
          exact ⟨Tc', hct, σc, kMulti, optIdx, by simp [Function.update_of_ne hne_t0, hc]⟩⟩)
    (fun τ hlt => by
      have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [← hP_send, hep1_P] at hlt; omega
      dsimp only; rw [Function.update_of_ne hne_t0]; exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt))
    (fun Q τ j hsQ hτ hvS hh => by
      rcases eq_or_ne Q P with rfl | hQ
      · simp [stM'] at hvS
      · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
        have hidxQ : s1Loc.idx Q = esLoc.g.idx Q := by simp [hidx1_loc, Function.update_of_ne hQ]
        rw [hepQ] at hsQ hτ; simp only [Function.update_of_ne hQ, hstM1] at hvS ⊢; rw [hidxQ]
        have hne_t0 : τ ≠ t0 := fun heq => by
          rw [hτ] at heq; rw [heq] at hsQ; exact hQ ((sendsIn_iff_senderOf Q t0).mp hsQ |>.trans hP_send.symm)
        simp only [Function.update_of_ne hne_t0]
        exact hinv.healed_sender_pin Q τ j hsQ hτ hvS (hpr.2.2.2.2.2.2.2.2.1 τ hh))
    (fun Q τ sIdx hvR hh => by
      rcases hinv.healed_vR_pin Q τ sIdx hvR (hpr.2.2.2.2.2.2.2.2.1 τ hh) with h0 | ⟨h1, Tc', σc, kMulti, hc⟩
      · exact Or.inl h0
      · have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [hcache0_none] at hc; cases hc
        exact Or.inr ⟨h1, Tc', σc, kMulti, by simp [Function.update_of_ne hne_t0, hc]⟩)
    (fun τ sIdx hh hro hp => by
      rw [hpr.2.1]
      have hne_t0 : τ ≠ t0 := fun heq => by
        subst heq; rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc⟩ <;> [omega; simp at hc]
      have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hne_t0)
      simp only [List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
      apply hinv.healed_book_trans τ sIdx (hpr.2.2.2.2.2.2.2.2.1 τ hh) hro
      rcases hp with h0 | ⟨h1, Tc', σc, kMulti, hc⟩
      · exact Or.inl h0
      · simp only [Function.update_of_ne hne_t0] at hc; exact Or.inr ⟨h1, Tc', σc, kMulti, hc⟩)

private theorem BucketSimInv.transmit_newEp_inr {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI true (rem + 1) ssLoc rsLoc esLoc esM esM tblM tblL)
    (P : Party) (m : BMsg) (bad : Bool)
    {s1Loc s1M}
    (hepLoc : esLoc.g.epMgmt 3 qep P bad = some s1Loc) (hepM : esM.g.epMgmt 3 qep P bad = some s1M)
    (hgs1 : GSync s1Loc s1M) (hpl1_f : postLeak tL s1Loc = false)
    (hs : P.sendsIn (esLoc.g.epoch P + 1) = true)
    (hcap : !(qep + 1 < esLoc.g.epoch P + 1) = true)
    (hbk : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true)
    (htH_beq_f : !(tL.isSome && ((esLoc.g.epoch P + 1) == healEpoch tL)) = true)
    (γ' : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (Tc : Pt) (σ' kMulti : BitVec 256)
    (j : ℕ) (hj_q : j < q) (hLoc_mid : LocHS Pt) (hM_mid : MultiHS Pt)
    (hj_len : j < (hM_mid.sessions (esLoc.g.epoch P + 1)).length)
    (hsess_eq' : hLoc_mid.sessions = hM_mid.sessions)
    (hsess_nodup' : ∀ τ, (hM_mid.sessions τ).Nodup)
    (hsess_zero' : (hM_mid.sessions 0).length ≤ q)
    (hsess_pos' : ∀ τ, 1 ≤ τ → (hM_mid.sessions τ).length + rem ≤ q)
    (hsess_ok' : ∀ τ, hM_mid.sessions τ ≠ [] →
      !(qep + 1 < τ) = true ∧ inStage2BucketGen 4 tL par τ = true ∧ !(tL.isSome && (τ == healEpoch tL)) = true)
    (hfM' : ∀ τ ik, ((hM_mid.fTable τ).lookup ik).isSome = decide (ik ∈ hM_mid.sessions τ))
    (hfLoc' : ∀ τ ik, (hLoc_mid.fTable τ).lookup ik =
      if ik ∈ hM_mid.sessions τ then some (ks (q * (τ - healEpoch tL) + (hM_mid.sessions τ).idxOf ik)) else none)
    (hsess_le : ∀ τ, (esM.h.sessions τ).length ≤ (hM_mid.sessions τ).length)
    (hmid_eq : hLoc_mid.cache = esLoc.h.cache ∧ hM_mid.cache = esM.h.cache ∧
      hM_mid.book = esM.h.book ∧ hM_mid.lfWin = esM.h.lfWin)
    (sM' sL' : SessHSt Pt ℓ)
    (hsinv' :
      let t0 := esLoc.g.epoch P + 1
      let sIdx := q * (t0 - healEpoch tL) + j
      let hdr : Header Pt := (t0, some Tc)
      let o := (bFS).send (ssLoc sIdx) hdr m
      let bk := (esM.h.book sIdx).getD {}
      ActiveSessInv C ℓ encT idOf (!bk.sCorr) (ks sIdx) o.1 (rsLoc sIdx)
        { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans } sM' sL') :
    let t0 := esLoc.g.epoch P + 1
    let sIdx := q * (t0 - healEpoch tL) + j
    let hdr : Header Pt := (t0, some Tc)
    let o := (bFS).send (ssLoc sIdx) hdr m
    let ssLoc' := Function.update ssLoc sIdx o.1
    let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some (.inr sIdx) }
    let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt (BCt) :=
      { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    let esLoc' : LocES Pt ℓ :=
      { esLoc with g := s1Loc.record 3 P stLoc' rec_ false
                   h := { hLoc_mid with cache := Function.update hLoc_mid.cache t0 (some (Tc, σ', ks sIdx)) } }
    let esM' : MultiES Pt ℓ :=
      { esM with g := s1M.record 3 P stM' rec_ false
                 h := { hM_mid with cache := Function.update hM_mid.cache t0 (some (Tc, σ', kMulti, some sIdx))
                                    book := Function.update hM_mid.book sIdx (some bk') } }
    BSI true rem ssLoc' rsLoc esLoc' esM' esM'
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro t0 sIdx hdr o ssLoc' stLoc' stM' rec_ bk bk' esLoc' esM'
  obtain ⟨_, _, hscorr0⟩ := hinv.phase1_props rfl
  have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
  have hstM1 : s1M.st = esM.g.st := epMgmt_st_eq hepM
  obtain ⟨_, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
  have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
  have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
  have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
  have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk
  have hcache0_none : esM.h.cache t0 = none := hinv.cache_empty_gt t0 (by rw [← hP_send]; dsimp only [t0]; omega)
  have hhealed0 : healedBy esLoc.g.tL 3 t0 = true :=
    hpr.2.2.2.2.2.2.2.2.1 t0 (healedBy_of_inStage2BucketGen_phase1 hpl1_f hbk)
  have hbk_none : esM.h.book sIdx = none :=
    hinv.book_fresh_before_send t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega) hhealed0
  refine hinv.of_record P stLoc' stM' rec_
    { hLoc_mid with cache := Function.update hLoc_mid.cache t0 (some (Tc, σ', ks sIdx)) }
    { hM_mid with cache := Function.update hM_mid.cache t0 (some (Tc, σ', kMulti, some sIdx))
                  book := Function.update hM_mid.book sIdx (some bk') }
    hgs1 hstLoc1 hstM1 hpr.2.2.1 hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1 rfl (by simp [rec_, hep1_P])
    hpr.2.2.2.2.2.2.2.2.2
    (fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> [rw [hep1_P]; simp only [hep1_loc, Function.update_of_ne hQ]] <;>
      (have := hinv.epoch_bound Q; dsimp only [t0] at *; omega))
    ⟨(hinv.vp_id P).1, (hinv.vp_id P).2, hep1_P.symm, hep1_P.symm, rfl, rfl, rfl, rfl, rfl⟩
    (fun Q hQ => by simp [hep1_loc, Function.update_of_ne hQ])
    (by rw [hmid_eq.2.2.2]; exact hinv.lfWin_M)
    (fun _ => ⟨hpl1_f, fun sIdx' => by
      dsimp only; rw [hmid_eq.2.2.1]
      rcases eq_or_ne sIdx' sIdx with rfl | hs' <;> simp [Function.update_of_ne, *, bk', bk]⟩)
    (fun hp => Bool.noConfusion hp)
    hsess_eq' hsess_nodup' hsess_zero' hsess_pos' hsess_ok' hsess_le hfM' hfLoc'
    (fun τ => by
      dsimp only; rw [hmid_eq.1, hmid_eq.2.1]
      rcases eq_or_ne τ t0 with rfl | hτ
      · exact Or.inr (Or.inr ⟨Tc, σ', kMulti, j, ht0_pos, hj_len, hcap, hbk, htH_beq_f, by simp [sIdx], by simp [sIdx]⟩)
      · rw [Function.update_of_ne hτ, Function.update_of_ne hτ]
        rcases hinv.cache_sync τ with h0 | h1 | ⟨Tc', σc', kMulti', j', h1, hj', hc', hb', ht', hcl, hcm⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨Tc', σc', kMulti', j', h1, lt_of_lt_of_le hj' (hsess_le τ), hc', hb', ht', hcl, hcm⟩))
    (fun Q hQ_sends => by
      dsimp only; rw [hmid_eq.2.1]
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr ⟨by rw [hep1_P]; exact ht0_pos, Tc, σ', kMulti, some sIdx, by simp [stLoc'], by simp [hep1_P], Or.inr ⟨sIdx, rfl, by simp [stM']⟩⟩
      · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
        rw [hepQ] at hQ_sends ⊢; simp only [Function.update_of_ne hQ, hstLoc1, hstM1]
        rcases hinv.vp_cka_cache Q hQ_sends with h0 | ⟨h1, Tc', σc', kMulti', optIdx, hc, hcache, hv⟩
        · exact Or.inl h0
        · have hne_t0 : esLoc.g.epoch Q ≠ t0 := fun heq => by
            rw [heq] at hQ_sends; exact hQ ((sendsIn_iff_senderOf Q t0).mp hQ_sends |>.trans hP_send.symm)
          exact Or.inr ⟨h1, Tc', σc', kMulti', optIdx, hc, by simp [Function.update_of_ne hne_t0, hcache], hv⟩)
    (fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr (Or.inr ⟨t0, j, by rw [hep1_P], fun _ => hep1_P.symm, hP_send, hcap, hbk, htH_beq_f, hj_len,
          by simp [stLoc', ssLoc', sIdx], by simp [stM', sIdx]⟩)
      · simp only [Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc]
        rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj', hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq =>
            hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hj') hj_q heq).1 ▸ hP_send.symm))
          exact Or.inr (Or.inr ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht',
            lt_of_lt_of_le hj' (hsess_le τ), by simp [ssLoc', Function.update_of_ne hne_s, hv1], hv2⟩))
    (fun sIdx' => by
      dsimp only [ssLoc']; rw [hmid_eq.2.2.1]
      rcases eq_or_ne sIdx' sIdx with rfl | hs'
      · have hsCorr_eq : bk'.sCorr = bk.sCorr := rfl
        simpa [Function.update_self, hsCorr_eq, o, bk, sIdx, t0] using hsinv'
      · simpa [Function.update_of_ne hs'] using hinv.sess_inv sIdx')
    (fun τ j' h1 h2 h3 hlt => by
      dsimp only [ssLoc']
      have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
        rw [(bucketSlot_inj h2 htH_le h3 hj_q heq).1, ← hP_send, hep1_P] at hlt; omega
      rw [Function.update_of_ne hne_s]
      exact hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt))
    (fun τ j' h1 h2 h3 hlt hh => by
      dsimp only; rw [hmid_eq.2.2.1]
      have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
        rw [(bucketSlot_inj h2 htH_le h3 hj_q heq).1, ← hP_send, hep1_P] at hlt; omega
      rw [Function.update_of_ne hne_s]
      exact hinv.book_fresh_before_send τ j' h1 h2 h3
        (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt) (hpr.2.2.2.2.2.2.2.2.1 τ hh))
    (fun r' hr' => by
      dsimp only; rw [hpr.2.1] at hr'; rw [hmid_eq.2.1]
      rcases List.mem_cons.mp hr' with rfl | hr_old
      · exact ⟨rfl, hP_send, by simp [rec_, hep1_P], fun h0 => by simp [rec_, t0] at h0,
          fun _ => ⟨Tc, rfl, σ', kMulti, some sIdx, by simp [rec_]⟩⟩
      · rcases hinv.trans_meta r' hr_old with ⟨h1, h2, h3, h4, h5⟩
        have hne_t0 : r'.pos.epoch ≠ t0 := fun heq => by
          rw [heq, ← hP_send] at h2; rw [heq, h2] at h3; dsimp only [t0] at h3; omega
        exact ⟨h1, h2, le_trans h3 (hpr.2.2.2.2.2.2.2.2.2 _), h4, fun hpos => by
          rcases h5 hpos with ⟨Tc', hct, σc, kMulti', optIdx, hc⟩
          exact ⟨Tc', hct, σc, kMulti', optIdx, by simp [Function.update_of_ne hne_t0, hc]⟩⟩)
    (fun τ hlt => by
      dsimp only; rw [hmid_eq.2.1]
      have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [← hP_send, hep1_P] at hlt; omega
      rw [Function.update_of_ne hne_t0]
      exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt))
    (fun Q τ j' hsQ hτ hvS hh => by
      dsimp only; rw [hmid_eq.2.1, hmid_eq.2.2.1]
      rcases eq_or_ne Q P with rfl | hQ
      · rw [hep1_P] at hτ; simp only [Function.update_self, stM'] at hvS ⊢
        have heq_idx : q * (t0 - healEpoch tL) + j = q * (τ - healEpoch tL) + j' := by
          simp only [Option.some.injEq, Sum.inr.injEq, sIdx] at hvS; exact hvS
        rw [hτ] at heq_idx ⊢
        have hj'_eq : j' = j := by omega
        rw [hj'_eq]
        exact ⟨by simp [rec_, bk', bk, hbk_none, sIdx], Or.inr ⟨ht0_pos, Tc, σ', kMulti, rfl, by simp [sIdx]⟩⟩
      · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
        have hidxQ : s1Loc.idx Q = esLoc.g.idx Q := by simp [hidx1_loc, Function.update_of_ne hQ]
        rw [hepQ] at hsQ hτ; simp only [Function.update_of_ne hQ, hstM1] at hvS ⊢; rw [hidxQ]
        have hne_t0 : τ ≠ t0 := fun heq => by
          rw [hτ] at heq; rw [heq] at hsQ; exact hQ ((sendsIn_iff_senderOf Q t0).mp hsQ |>.trans hP_send.symm)
        rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hs', _, _, hb', _, hk', _, h0⟩
        · rw [h0] at hvS; cases hvS
        · rw [h0] at hvS; cases hvS
        · have heq_idx : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
            rw [hvS] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
          rw [hs' hsQ, ← hτ] at heq_idx hk' hb'
          have hk'_eq : j' = k' := by omega
          rw [hk'_eq] at hvS ⊢
          have hne_s : q * (τ - healEpoch tL) + k' ≠ sIdx := fun heq =>
            hne_t0 (bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1
          simp only [Function.update_of_ne hne_s, Function.update_of_ne hne_t0]
          exact hinv.healed_sender_pin Q τ k' hsQ hτ hvS (hpr.2.2.2.2.2.2.2.2.1 τ hh))
    (fun Q τ sIdx' hvR hh => by
      dsimp only; rw [hmid_eq.2.1]
      rcases hinv.healed_vR_pin Q τ sIdx' hvR (hpr.2.2.2.2.2.2.2.2.1 τ hh) with h0 | ⟨h1, Tc', σc', kMulti', hc⟩
      · exact Or.inl h0
      · have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [hcache0_none] at hc; cases hc
        exact Or.inr ⟨h1, Tc', σc', kMulti', by simp [Function.update_of_ne hne_t0, hc]⟩)
    (fun τ sIdx' hh hro hp => by
      dsimp only at hp ⊢; rw [hmid_eq.2.1] at hp; rw [hpr.2.1, hmid_eq.2.2.1]
      rcases eq_or_ne τ t0 with rfl | hτ_t0
      · have hs_eq : sIdx' = sIdx := by
          rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc'⟩
          · omega
          · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc'; exact hc'.2.2.2.symm
        rw [hs_eq]
        have hfilt_nil : List.filter (fun r => r.pos.epoch == t0) esLoc.g.trans = [] :=
          List.filter_eq_nil_iff.mpr fun r' hr' hbeq => by
            have heq_ep := eq_of_beq hbeq
            rcases hinv.trans_meta r' hr' with ⟨_, hsend', hle', _, _⟩
            rw [heq_ep, ← hP_send] at hsend'; rw [heq_ep, hsend'] at hle'; dsimp only [t0] at hle'; omega
        rw [Function.update_self, List.filter_cons_of_pos (by simp [rec_]), hfilt_nil]
        simp [bk', bk, hbk_none, rec_]
      · simp only [Function.update_of_ne hτ_t0] at hp
        have hne_s : sIdx' ≠ sIdx := hinv.pin_slot_ne htH_le hj_q hτ_t0 hp
        have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hτ_t0)
        simp only [Function.update_of_ne hne_s, List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
        exact hinv.healed_book_trans τ sIdx' (hpr.2.2.2.2.2.2.2.2.1 τ hh) hro hp)

private theorem BucketSimInv.transmit_sameEp_inl {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : BMsg)
    (hP_sends : P.sendsIn (esLoc.g.epoch P) = true)
    {ss : BSS}
    (hvM : (esM.g.st P).vS = some (.inl ss)) :
    let ep := esLoc.g.epoch P
    let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
    let o := (bFS).send ss hdr m
    let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
    let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false }
    BSI phase1 rem ssLoc rsLoc esLoc' esM' (if phase1 then esM' else esL) tblM tblL := by
  intro ep hdr o stLoc' stM' rec_ esLoc' esM'
  have hP_send : P = Party.senderOf ep := (sendsIn_iff_senderOf P ep).mp hP_sends
  refine hinv.of_record P stLoc' stM' rec_ esLoc.h esM.h
    hinv.gsync rfl rfl rfl hinv.comp_unhealed hinv.tL_mem_leaks rfl rfl (fun _ => le_rfl)
    (fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q))
    ⟨(hinv.vp_id P).1, (hinv.vp_id P).2, (hinv.vp_tcur_eq P).1, (hinv.vp_tcur_eq P).2,
      hinv.vp_γ_eq P, hinv.vp_root_eq P, hinv.vp_cka_eq P, rfl, rfl⟩
    (fun _ _ => rfl) hinv.lfWin_M
    (fun h => ⟨(hinv.phase1_props h).1, (hinv.phase1_props h).2.2⟩) hinv.phase2_props
    hinv.sess_eq hinv.sess_nodup hinv.sess_zero_le
    (fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
    hinv.sess_epoch_ok (fun _ => le_rfl) hinv.fTable_M_iff hinv.fTable_loc_eq hinv.cache_sync
    (fun Q hQ_sends => by
      rcases eq_or_ne Q P with rfl | hQ
      · rcases hinv.vp_cka_cache Q hQ_sends with ⟨h0, hc, ⟨hbk0, _, _⟩ | ⟨_, hv⟩⟩ |
            ⟨h1, Tc, σc, kMulti, optIdx, hc, hcache, ⟨hopt, _, _⟩ | ⟨_, _, hv⟩⟩
        · exact Or.inl ⟨h0, by simp [stLoc', hc], Or.inl ⟨hbk0, o.1, by simp [stM']⟩⟩
        · rw [hvM] at hv; cases hv
        · exact Or.inr ⟨h1, Tc, σc, kMulti, optIdx, by simp [stLoc', hc], hcache, Or.inl ⟨hopt, o.1, by simp [stM']⟩⟩
        · rw [hvM] at hv; cases hv
      · simpa [Function.update_of_ne hQ] using hinv.vp_cka_cache Q hQ_sends)
    (fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr (Or.inl ⟨o.1, by simp [stLoc'], by simp [stM']⟩)
      · rw [Function.update_of_ne hQ, Function.update_of_ne hQ]; exact hinv.vS_sync Q)
    hinv.sess_inv hinv.ss_fresh hinv.book_fresh_before_send
    (fun r' hr' => by
      rcases List.mem_cons.mp hr' with rfl | hr_old
      · refine ⟨rfl, hP_send, le_rfl, ?_, ?_⟩
        · intro h0; dsimp only [rec_, ep] at h0
          rcases hinv.vp_cka_cache P hP_sends with ⟨_, hc, _⟩ | ⟨h1, _⟩
          · simp [rec_, hdr, ep, h0, hc]
          · omega
        · intro h1; dsimp only [rec_, ep] at h1
          rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _⟩ | ⟨_, Tc, σc, kMulti, optIdx, hc, hcache, _⟩
          · omega
          · exact ⟨Tc, by simp [rec_, hdr, hc], σc, kMulti, optIdx, hcache⟩
      · exact hinv.trans_meta r' hr_old)
    hinv.cache_empty_gt
    (fun Q τ j' hsQ hτ hvS hh => by
      rcases eq_or_ne Q P with rfl | hQ
      · simp [stM'] at hvS
      · simp only [Function.update_of_ne hQ] at hvS ⊢; exact hinv.healed_sender_pin Q τ j' hsQ hτ hvS hh)
    hinv.healed_vR_pin
    (fun τ sIdx hh hro hp => by
      have hne_ep : τ ≠ ep := fun heq => by
        subst heq
        rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _, ⟨hbk0, _⟩ | ⟨_, hv⟩⟩ |
            ⟨h1, _, _, _, optIdx, _, hcache, ⟨hopt, _⟩ | ⟨_, _, hv⟩⟩
        · rcases hp with ⟨_, _, hbk1, _⟩ | ⟨h1, _⟩ <;> [rw [hbk0] at hbk1; omega]; cases hbk1
        · rw [hvM] at hv; cases hv
        · rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc⟩ <;> [omega; (rw [hopt] at hcache; rw [hcache] at hc; cases hc)]
        · rw [hvM] at hv; cases hv
      have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hne_ep)
      simp only [List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
      exact hinv.healed_book_trans τ sIdx hh hro hp)

private theorem BucketSimInv.transmit_sameEp_inr {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : BMsg) (j : ℕ)
    (hP_sends : P.sendsIn (esLoc.g.epoch P) = true)
    (hcap : !(qep + 1 < esLoc.g.epoch P) = true)
    (hbk : inStage2BucketGen 4 tL par (esLoc.g.epoch P) = true)
    (htH : !(tL.isSome && (esLoc.g.epoch P == healEpoch tL)) = true)
    (hj_len : j < (esM.h.sessions (esLoc.g.epoch P)).length)
    (hvM : (esM.g.st P).vS = some (.inr (q * (esLoc.g.epoch P - healEpoch tL) + j)))
    (sc' : Bool) (sM' sL' : SessHSt Pt ℓ)
    (hsc_p1 : phase1 = true → sc' = false)
    (hsinv' :
      let ep := esLoc.g.epoch P
      let sIdx := q * (ep - healEpoch tL) + j
      let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
      let o := (bFS).send (ssLoc sIdx) hdr m
      let bk := (esM.h.book sIdx).getD {}
      ActiveSessInv C ℓ encT idOf (!sc') (ks sIdx) o.1 (rsLoc sIdx)
        { bk with sCorr := sc', fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans } sM' sL') :
    let ep := esLoc.g.epoch P
    let sIdx := q * (ep - healEpoch tL) + j
    let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
    let o := (bFS).send (ssLoc sIdx) hdr m
    let ssLoc' := Function.update ssLoc sIdx o.1
    let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
    let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt (BCt) :=
      { bk with sCorr := sc', fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
    let esM' : MultiES Pt ℓ :=
      { esM with g := esM.g.record 3 P stM' rec_ false
                 h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
    BSI phase1 rem ssLoc' rsLoc esLoc' esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro ep sIdx hdr o ssLoc' stLoc' stM' rec_ bk bk' esLoc' esM'
  have hP_send : P = Party.senderOf ep := (sendsIn_iff_senderOf P ep).mp hP_sends
  have hj_q : j < q := hinv.j_lt_q hj_len
  have htH_le : healEpoch tL ≤ ep := healEpoch_le_of_gen4 hbk
  refine hinv.of_record P stLoc' stM' rec_ esLoc.h
    { esM.h with book := Function.update esM.h.book sIdx (some bk') }
    hinv.gsync rfl rfl rfl hinv.comp_unhealed hinv.tL_mem_leaks rfl rfl (fun _ => le_rfl)
    (fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q))
    ⟨(hinv.vp_id P).1, (hinv.vp_id P).2, (hinv.vp_tcur_eq P).1, (hinv.vp_tcur_eq P).2,
      hinv.vp_γ_eq P, hinv.vp_root_eq P, hinv.vp_cka_eq P, rfl, rfl⟩
    (fun _ _ => rfl) hinv.lfWin_M
    (fun h => ⟨(hinv.phase1_props h).1, fun sIdx' => by
      rcases eq_or_ne sIdx' sIdx with rfl | hs' <;> simp [Function.update_of_ne, *, bk', hsc_p1 h, (hinv.phase1_props h).2.2]⟩)
    hinv.phase2_props hinv.sess_eq hinv.sess_nodup hinv.sess_zero_le
    (fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
    hinv.sess_epoch_ok (fun _ => le_rfl) hinv.fTable_M_iff hinv.fTable_loc_eq hinv.cache_sync
    (fun Q hQ_sends => by
      by_cases hQ : Q = P
      · rw [hQ] at hQ_sends ⊢
        rcases hinv.vp_cka_cache P hP_sends with ⟨h0, hc, ⟨_, _, hv⟩ | ⟨hbk0, hv⟩⟩ |
            ⟨h1, Tc, σc, kMulti, optIdx, hc, hcache, ⟨_, _, hv⟩ | ⟨sIdx', hopt, hv⟩⟩
        · rw [hvM] at hv; cases hv
        · rw [hvM] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv
          exact Or.inl ⟨h0, by simp [stLoc', hc], Or.inr ⟨hbk0, by simp [stM', sIdx, ep, ← hv]⟩⟩
        · rw [hvM] at hv; cases hv
        · rw [hvM] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv
          exact Or.inr ⟨h1, Tc, σc, kMulti, optIdx, by simp [stLoc', hc], hcache,
            Or.inr ⟨sIdx, by dsimp only [sIdx, ep]; rw [hopt, hv], by simp [stM']⟩⟩
      · simpa [Function.update_of_ne hQ] using hinv.vp_cka_cache Q hQ_sends)
    (fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · exact Or.inr (Or.inr ⟨ep, j, le_rfl, fun _ => rfl, hP_send, hcap, hbk, htH, hj_len,
          by simp [stLoc', ssLoc', sIdx], by simp [stM', sIdx]⟩)
      · rw [Function.update_of_ne hQ, Function.update_of_ne hQ]
        rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj', hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq =>
            hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hj') hj_q heq).1 ▸ hP_send.symm))
          exact Or.inr (Or.inr ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj',
            by simp [ssLoc', Function.update_of_ne hne_s, hv1], hv2⟩))
    (fun sIdx' => by
      dsimp only [ssLoc']
      rcases eq_or_ne sIdx' sIdx with rfl | hs'
      · simpa [Function.update_self, bk', o] using hsinv'
      · simpa [Function.update_of_ne hs'] using hinv.sess_inv sIdx')
    (fun τ j' h1 h2 h3 hlt => by
      dsimp only [ssLoc']
      have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
        obtain ⟨hτ_eq, _⟩ := bucketSlot_inj h2 htH_le h3 hj_q heq; subst hτ_eq; rw [← hP_send] at hlt; omega
      rw [Function.update_of_ne hne_s]; exact hinv.ss_fresh τ j' h1 h2 h3 hlt)
    (fun τ j' h1 h2 h3 hlt hh => by
      dsimp only
      have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
        obtain ⟨hτ_eq, _⟩ := bucketSlot_inj h2 htH_le h3 hj_q heq; subst hτ_eq; rw [← hP_send] at hlt; omega
      rw [Function.update_of_ne hne_s]; exact hinv.book_fresh_before_send τ j' h1 h2 h3 hlt hh)
    (fun r' hr' => by
      rcases List.mem_cons.mp hr' with rfl | hr_old
      · refine ⟨rfl, hP_send, le_rfl, ?_, ?_⟩
        · intro h0; dsimp only [rec_, ep] at h0
          rcases hinv.vp_cka_cache P hP_sends with ⟨_, hc, _⟩ | ⟨h1, _⟩
          · simp [rec_, hdr, ep, h0, hc]
          · omega
        · intro h1; dsimp only [rec_, ep] at h1
          rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _⟩ | ⟨_, Tc, σc, kMulti, optIdx, hc, hcache, _⟩
          · omega
          · exact ⟨Tc, by simp [rec_, hdr, hc], σc, kMulti, optIdx, hcache⟩
      · exact hinv.trans_meta r' hr_old)
    hinv.cache_empty_gt
    (fun Q τ j' hsQ hτ hvS hh => by
      rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self, stM'] at hvS ⊢
        have heq_idx : q * (ep - healEpoch tL) + j = q * (τ - healEpoch tL) + j' := by
          simp only [Option.some.injEq, Sum.inr.injEq, sIdx] at hvS; exact hvS
        rw [hτ] at heq_idx ⊢
        have hj'_eq : j' = j := by dsimp only [ep] at heq_idx; omega
        rw [hj'_eq]
        obtain ⟨hidx_cnt, hpin_rest⟩ := hinv.healed_sender_pin Q ep j hP_sends rfl hvM (by dsimp only [ep]; rwa [← hτ])
        exact ⟨by simp [rec_, bk', bk, hidx_cnt, sIdx, ep], by simpa [stM', sIdx, ep] using hpin_rest⟩
      · simp only [Function.update_of_ne hQ] at hvS ⊢
        rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hs', hQ_send, _, hb', _, hk', _, h0⟩
        · rw [h0] at hvS; cases hvS
        · rw [h0] at hvS; cases hvS
        · have heq_idx : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
            rw [hvS] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
          rw [hs' hsQ, ← hτ] at heq_idx hk' hb' hQ_send
          have hk'_eq : j' = k' := by omega
          rw [hk'_eq] at hvS ⊢
          have hne_s : q * (τ - healEpoch tL) + k' ≠ sIdx := fun heq =>
            hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1 ▸ hP_send.symm))
          simp only [Function.update_of_ne hne_s]
          exact hinv.healed_sender_pin Q τ k' hsQ hτ hvS hh)
    hinv.healed_vR_pin
    (fun τ sIdx' hh hro hp => by
      rcases eq_or_ne τ ep with rfl | hτ_ep
      · obtain ⟨hidx_cnt, hpin_rest⟩ := hinv.healed_sender_pin P ep j hP_sends rfl hvM hh
        have hs_eq : sIdx' = sIdx := by
          rcases hpin_rest with ⟨h0, hj0, _⟩ | ⟨h1, _, _, _, _, hc⟩
          · rcases hp with ⟨_, rfl, _⟩ | ⟨h1, _⟩ <;> [simp [sIdx, h0, hj0]; omega]
          · rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc'⟩
            · omega
            · rw [hc] at hc'; simp only [Option.some.injEq, Prod.mk.injEq] at hc'; exact hc'.2.2.2.symm
        rw [hs_eq] at hro hp ⊢
        have hprev := hinv.healed_book_trans ep sIdx hh hro hp
        dsimp only; rw [Function.update_self, List.filter_cons_of_pos (by simp [rec_])]
        dsimp only [Option.getD, bk', bk, rec_, List.map_cons, sIdx] at hidx_cnt hprev ⊢
        rw [hidx_cnt, hprev]; rfl
      · have hne_s : sIdx' ≠ sIdx := hinv.pin_slot_ne htH_le hj_q hτ_ep hp
        have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hτ_ep)
        simp only [Function.update_of_ne hne_s, List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
        exact hinv.healed_book_trans τ sIdx' hh hro hp)

private theorem step_chall_v {phase1 : Bool} {α : Type}
    (P : Party) (m₀ m₁ : BMsg) (r₀ : Option (BitVec 256))
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r₀⟩))))
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  refine lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
    hinv.win_false hwinM hinv.win_false hwinM rfl rfl (fun _ => rfl) ?_
  exact hIH none ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL
    (by cases phase1 with | false => exact hinv.mono_rem (Nat.le_succ rem) | true => rw [hesL_eq rfl] at hinv; exact hinv.mono_rem (Nat.le_succ rem))

private theorem sim_r0_match_lImpl {α β HS : Type} [SampleableType α] (r0 : Option α)
    (k : α → HM nilSpec HS β) (h : HS) :
    simulateQ lImpl ((match r0 with
        | some c => k c
        | none => do
          let c ← StateT.lift (sampleT (tspec := nilSpec) α)
          k c).run h) =
    (r0Comp r0 >>= fun c => simulateQ lImpl ((k c).run h)) := by
  cases r0 with
  | some c => simp [r0Comp]
  | none => simp only [StateT.run_bind, simulateQ_bind]; rw [sim_r0Comp_lImpl none h]; simp [r0Comp]

private theorem step_transmit_v {phase1 : Bool} {α : Type}
    (hℓ : ℓ < 10 ^ 6) (P : Party) (m : BMsg) (r₀ : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ (ph' : Bool), (ph' = true → phase1 = true) →
      ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI ph' rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase ph' (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  rcases hinv.gsync.epMgmt_sync 3 qep P r₀.isSome with ⟨hnoneLoc, hnoneM⟩ | ⟨s1Loc, s1M, hepLoc, hepM, hgs1⟩
  · refine lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_loc, hinv.win_false, hnoneLoc])
      (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hwinM, hnoneM])
      (fun _ => by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hwinM, hnoneM]) ?_
    exact hIH phase1 id none ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL
      (by cases phase1 with
        | false => exact hinv.mono_rem (Nat.le_succ rem)
        | true => rw [hesL_eq rfl] at hinv; exact hinv.mono_rem (Nat.le_succ rem))
  · have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
    have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
    have hstM1 : s1M.st = esM.g.st := epMgmt_st_eq hepM
    by_cases hs : P.sendsIn (esLoc.g.epoch P + 1) = true
    · let t0 := esLoc.g.epoch P + 1
      obtain ⟨hq_not, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
      have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
      have hidx1_P : s1Loc.idx P = 0 := by simp [hidx1_loc]
      have hep1M_P : s1M.epoch P = t0 := by rw [← hgs1.epoch_eq]; exact hep1_P
      have hidx1M_P : s1M.idx P = 0 := by rw [← hgs1.idx_eq]; exact hidx1_P
      have hsLoc_id : (s1Loc.st P).id.sendsIn ((s1Loc.st P).tcur + 1) = true := by
        rw [hstLoc1, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1]; exact hs
      have hsM_id : (s1M.st P).id.sendsIn ((s1M.st P).tcur + 1) = true := by
        rw [hstM1, (hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs
      by_cases hpl1 : postLeak tL s1Loc = true
      · apply lePhase_of_leOne
        have hplM : postLeakDFBucket tL s1M = true := by
          rw [postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm]; exact hpl1
        let hLoc1 : LocHS Pt :=
          if esLoc.h.lc.isNone && decide (healEpoch tL < t0) then { esLoc.h with lc := some (t0 - 1) } else esLoc.h
        have hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions := by
          dsimp only [hLoc1]; split <;> exact ⟨rfl, rfl, rfl⟩
        let mkLoc (c : BitVec 256) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ c
          let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
          let hdr : Header Pt := (t0, some cOut.2.1)
          let o := (bFS).send ((bFS).initSender pIk.2) hdr m
          (some (hdr, o.2), ({ esLoc with
              g := s1Loc.record 3 P
                { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some o.1 }
                ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
              h := { hLoc1 with cache := Function.update hLoc1.cache t0 (some (cOut.2.1, pIk.1, pIk.2)) } } : LocES Pt ℓ))
        let mkM (c : BitVec 256) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ c
          let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
          let hdr : Header Pt := (t0, some cOut.2.1)
          let o := (bFS).send ((bFS).initSender pIk.2) hdr m
          ((some (hdr, o.2), ({ esM with
              g := s1M.record 3 P
                { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some (.inl o.1) }
                ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
              h := { esM.h with cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, pIk.2, none)) } } : MultiES Pt ℓ)),
            ((fun _ : ℕ => false), tblM))
        have hstepLoc : simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
            (r0Comp r₀ >>= fun c => pure (mkLoc c)) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hepLoc, liftH_run_eq, vSend, hsLoc_id]
          simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1,
            hpl1, Bool.true_and, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind]
          have hlc_rw : ∀ {β} (k : HM nilSpec (LocHS Pt) β),
              (if (esLoc.h.lc.isNone && decide (healEpoch tL < esLoc.g.epoch P + 1)) = true then
                do modify fun s : LocHS Pt => { s with lc := some (esLoc.g.epoch P + 1 - 1) }; k
              else k).run esLoc.h = k.run hLoc1 := by
            intro β k; dsimp only [hLoc1, t0]; split_ifs <;> simp
          rw [hlc_rw, sim_r0_match_lImpl]; simp only [bind_assoc]
          congr 1; funext c
          simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
          rw [sim_rootSlotBucketAt]
          simp only [Bool.true_or, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, simulateQ_pure, hep1_P, hidx1_P, zero_add, mkLoc, hinv.abort_loc, t0]
        have hstepM : (simulateQ (pImpl false) (((implEDFPaperBucketRaw (hkM false)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
            (r0Comp r₀ >>= fun c => pure (mkM c)) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hepM, liftH_run_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
          simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
            hplM, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
          cases r₀
          on_goal 1 =>
            simp only [r0Comp, StateT.run_bind, StateT.run_lift, simulateQ_bind,
              bind_assoc, pure_bind, pubFsImplOpt, sim_sampleT_pubImpl]
            congr 1; funext c
          on_goal 2 => simp only [r0Comp, pure_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
          all_goals
            rw [sim_rootFSMultiDFBucketPaper]
            simp only [Bool.true_or, ↓reduceIte, pure_bind, regSessOptMultiDFBucket, StateT.run_bind, StateT.run_get,
              StateT.run_set, StateT.run_modify, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, mkM, hinv.abort_M, t0]
        rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false,
            runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblM hwinM,
            hstepLoc, hstepM, bind_assoc, bind_assoc]
        refine leOne_bind (r0Comp r₀) fun c _ => ?_
        simp only [pure_bind, mkLoc, mkM, record_win_false, hpr.2.2.1, hgs1.win_eq.symm, hinv.win_false,
          calcWinEp, Bool.false_eq_true, ↓reduceIte]
        rw [runMultiCont_fold_false]
        exact hIH false (fun hp => Bool.noConfusion hp) _ ssLoc rsLoc _ _ esL tblM tblL
          (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun hp => Bool.noConfusion hp) (fun _ => hpl1)
            hs hLoc1 hhLoc1 ((dhScheme Dh).send (esLoc.g.st P).γ c).1 ((dhScheme Dh).send (esLoc.g.st P).γ c).2.1
            ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ c).2.2).1
            ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ c).2.2).2)
      · have hpl1_f := Bool.eq_false_iff.mpr hpl1
        have hp1_t : phase1 = true := by
          cases hp : phase1
          · have := postLeak_epMgmt_of_postLeak (hinv.phase2_props hp) hepLoc; rw [hpl1_f] at this; cases this
          · rfl
        subst hp1_t
        obtain ⟨_, hesL_eq', hscorr0⟩ := hinv.phase1_props rfl; subst esL
        have hplM_f : postLeakDFBucket tL s1M = false := by
          rw [postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm]; exact hpl1_f
        have hpl_or_f : (false || decide (qep + 1 < t0)) = false := by dsimp only [t0]; simp; omega
        let locBody (coins : BitVec 256) : ProbComp (Option (Fig8C Pt) × LocES Pt ℓ) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
          let hdr : Header Pt := (t0, some cOut.2.1)
          (if tL.isSome && decide (t0 = healEpoch tL) then
            ($ᵗ Pt : ProbComp Pt) >>= fun ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
              pure (((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1, kSample, esLoc.h)
          else if inStage2BucketGen 4 tL par t0 then
            simulateQ lImpl
              ((lookupSlotBucketAt q (((qep + 2) - healEpoch tL) * q) ks tL t0 cOut.2.2).run esLoc.h) >>= fun p =>
              pure (((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1, p.1, p.2)
          else
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            pure (pIk.1, pIk.2, esLoc.h)) >>= fun rk =>
          let o := (bFS).send ((bFS).initSender rk.2.1) hdr m
          pure (some (hdr, o.2), { esLoc with
              g := s1Loc.record 3 P { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := rk.1, vS := some o.1 }
                ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
              h := { rk.2.2 with cache := Function.update rk.2.2.cache t0 (some (cOut.2.1, rk.1, rk.2.1)) } })
        let multiBody (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (coins : BitVec 256) :
            ProbComp ((Option (Fig8C Pt) × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
          let hdr : Header Pt := (t0, some cOut.2.1)
          (if tL.isSome && decide (t0 = healEpoch tL) then
            ($ᵗ Pt : ProbComp Pt) >>= fun ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
              pure ((((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1, kSample, none, esM.h), (fun _ => false, tbl))
          else if inStage2BucketGen 4 tL par t0 then
            (simulateQ (pImpl la) ((lookupMultiDFBucketF (SS := BSS) (RS := BRS)
                (M := BMsg) t0 cOut.2.2).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
              pure ((((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1, p.1.1, some cOut.2.2, p.1.2), p.2)
          else
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            pure ((pIk.1, pIk.2, none, esM.h), (fun _ => false, tbl))) >>= fun rk =>
          let reg := regSessOptMultiDFBucket (q + 1) tL t0 rk.1.2.2.1 rk.1.2.2.2
          let hM2 : MultiHS Pt := { reg.2 with cache := Function.update reg.2.cache t0 (some (cOut.2.1, rk.1.1, rk.1.2.1, reg.1)) }
          let ssv : BSS ⊕ ℕ := match reg.1 with
            | none => .inl ((bFS).initSender rk.1.2.1)
            | some sIdx => .inr sIdx
          (simulateQ (pImpl la)
            (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                (bFS) 1 4 qep tL par la).fsSend
              s1M P t0 ssv hdr m none).run hM2)).run rk.2 >>= fun fsOut =>
          match fsOut.1.1 with
          | none => pure ((none, { esM with h := fsOut.1.2, abort := true }), fsOut.2)
          | some (v', e) =>
            pure ((some (hdr, e), { esM with
                g := s1M.record 3 P { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := rk.1.1, vS := some v' }
                  ⟨⟨P, t0, 1⟩, m, (hdr, e)⟩ false
                h := fsOut.1.2 }), fsOut.2)
        have hstepLoc_pre : simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = (r0Comp r₀ >>= locBody) := by
          simp only [qr, locBody, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepLoc, liftH_run_eq, vSend, hsLoc_id]
          simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1, hpl1_f, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind]
          rw [sim_r0_match_lImpl]; simp only [bind_assoc]
          congr 1; funext c
          simp only [StateT.run_bind, simulateQ_bind, bind_assoc]
          rw [sim_rootSlotBucketAt]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
          by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
          · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true <;>
              simp only [h3, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
        have hstepM_pre (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) : (simulateQ (pImpl la)
              (((implEDFPaperBucketRaw (hkM la)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
            (r0Comp r₀ >>= multiBody la tbl) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hepM, liftH_run_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
          simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
            hplM_f, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
          cases r₀
          on_goal 1 =>
            simp only [r0Comp, StateT.run_bind, StateT.run_lift, simulateQ_bind,
              bind_assoc, pure_bind, pubFsImplOpt, sim_sampleT_pubImpl]
            congr 1; funext c
          on_goal 2 => simp only [r0Comp, pure_bind]
          all_goals
            dsimp only [multiBody]
            simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
            rw [sim_rootFSMultiDFBucketPaper]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
            by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
            · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, hep1M_P, hidx1M_P, zero_add, t0]
              congr 1; funext ir; congr 1; funext kS; congr 1; funext fsOut
              rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE, hinv.abort_M]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true
              · simp only [h3, ↓reduceIte, bind_assoc, pure_bind, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext p; congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE, hinv.abort_M]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte, pure_bind, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE, hinv.abort_M]
        dsimp only [LePhase]
        rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false,
            runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblM hwinM,
            runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblL hwinM,
            hstepLoc_pre, hstepM_pre false tblM, hstepM_pre true tblL, bind_assoc, bind_assoc, bind_assoc]
        refine leAdd_bind (r0Comp r₀) fun coins _ => ?_
        dsimp only [locBody, multiBody]
        let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
        let hdr : Header Pt := (t0, some cOut.2.1)
        have hwin1Loc : s1Loc.win = false := by rw [hpr.2.2.1]; exact hinv.win_false
        have hwin1M : s1M.win = false := by rw [← hgs1.win_eq]; exact hwin1Loc
        by_cases htH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · simp only [htH, ↓reduceIte, bind_assoc, pure_bind, regSessOptMultiDFBucket]
          refine leAdd_bind ($ᵗ Pt : ProbComp Pt) fun ir _ => leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ => ?_
          rw [sim_fsSend_multi_inl_v, sim_fsSend_multi_inl_v]
          simp only [pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          rw [runMultiCont_fold_false, runMultiCont_fold_true]
          exact hIH true id _ ssLoc rsLoc _ _ _ tblM tblL
            (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun _ => ⟨hpl1_f, hscorr0⟩)
              (fun hp => Bool.noConfusion hp) hs esLoc.h ⟨rfl, rfl, rfl⟩ cOut.1 cOut.2.1
              ((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1 kSample)
        · simp only [htH, Bool.false_eq_true, ↓reduceIte]
          by_cases hbk : inStage2BucketGen 4 tL par t0 = true
          · simp only [hbk, ↓reduceIte, bind_assoc, pure_bind]
            have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
            have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk
            have hcap : !(qep + 1 < t0) = true := by dsimp only [t0]; simp; omega
            have htH_beq_f : !(tL.isSome && (t0 == healEpoch tL)) = true := by
              have hbeq : (t0 == healEpoch tL) = decide (t0 = healEpoch tL) := by by_cases h : t0 = healEpoch tL <;> simp [h]
              simp [hbeq, Bool.eq_false_iff.mpr htH]
            have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
            have hsc1_M : s1M.safeCh 3 P = true := by
              rw [← hgs1.safeCh_eq 3 P]; dsimp only [GameState.safeCh]; rw [hep1_P]
              exact healedBy_of_inStage2BucketGen_phase1 hpl1_f hbk
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            by_cases hmem : cOut.2.2 ∈ esM.h.sessions t0
            · let j := (esM.h.sessions t0).idxOf cOut.2.2
              have hj_len : j < (esM.h.sessions t0).length := List.idxOf_lt_length_of_mem hmem
              have hj_q : j < q := hinv.j_lt_q hj_len
              let sIdx := q * (t0 - healEpoch tL) + j
              have hlkLoc : (esLoc.h.fTable t0).lookup cOut.2.2 = some (ks sIdx) := by
                rw [hinv.fTable_loc_eq t0 cOut.2.2]; simp [hmem, sIdx, j]
              obtain ⟨kMulti, hlkM⟩ := Option.isSome_iff_exists.mp (by rw [hinv.fTable_M_iff t0 cOut.2.2]; simp [hmem])
              have hss_init := hinv.ss_fresh t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega)
              obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
                activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
              rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
              dsimp only [t0] at hlkLoc hlkM; rw [hlkLoc, hlkM]; simp only [pure_bind]
              rw [regSessOpt_some_mem q tL t0 cOut.2.2 esM.h hmem]
              let hM2 : MultiHS Pt := { esM.h with cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, kMulti, some sIdx)) }
              have hnocheck : (!(s1M.safeCh 3 P) && !((hM2.book sIdx).getD {}).sCorr) = false := by simp [hsc1_M]
              rw [sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblM hnocheck htxM,
                  sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblL hnocheck (htxL_imp (by simp [hscorr0 sIdx]))]
              have hss_init' : ssLoc sIdx = (bFS).initSender (ks sIdx) := hss_init
              simp only [← hss_init', pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
              rw [runMultiCont_fold_false, runMultiCont_fold_true]
              exact hIH true id _ _ rsLoc _ _ _ _ _
                (hinv.transmit_newEp_inr P m r₀.isSome hepLoc hepM hgs1 hpl1_f hs hcap hbk htH_beq_f
                  cOut.1 cOut.2.1 pIk.1 kMulti j hj_q esLoc.h esM.h hj_len hinv.sess_eq hinv.sess_nodup hinv.sess_zero_le
                  (fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
                  hinv.sess_epoch_ok hinv.fTable_M_iff hinv.fTable_loc_eq (fun _ => le_rfl) ⟨rfl, rfl, rfl, rfl⟩ sM' sL' hsinv')
            · let j := (esM.h.sessions t0).length
              have hj_q : j < q := by have := hinv.sess_pos_bound t0 ht0_pos; omega
              let sIdx := q * (t0 - healEpoch tL) + j
              have hs_lt : sIdx < ((qep + 2) - healEpoch tL) * q := bucketSlot_lt_mSess hcap hbk hj_q
              have hlkLoc : (esLoc.h.fTable t0).lookup cOut.2.2 = none := by rw [hinv.fTable_loc_eq t0 cOut.2.2]; simp [hmem]
              have hlkM : (esM.h.fTable t0).lookup cOut.2.2 = none := by
                have hiff := hinv.fTable_M_iff t0 cOut.2.2
                cases hlk : (esM.h.fTable t0).lookup cOut.2.2 with
                | none => rfl
                | some v => rw [hlk] at hiff; simp [hmem] at hiff
              have hss_init := hinv.ss_fresh t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega)
              obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
                activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
              rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
              dsimp only [sIdx] at hs_lt; rw [hlkLoc, hlkM]
              have hlen_loc : (esLoc.h.sessions t0).length = j := by rw [hinv.sess_eq]
              simp only [hlen_loc, hs_lt, ↓reduceIte, bind_assoc, pure_bind]
              refine leAdd_bind_dummy_loc ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kMulti _ => ?_
              let hM_f : MultiHS Pt := { esM.h with fTable := Function.update esM.h.fTable t0 ((cOut.2.2, kMulti) :: esM.h.fTable t0) }
              rw [regSessOpt_some_not_mem q tL t0 cOut.2.2 hM_f hmem]
              let hLoc_mid : LocHS Pt := { esLoc.h with fTable := Function.update esLoc.h.fTable t0 ((cOut.2.2, ks sIdx) :: esLoc.h.fTable t0)
                                                        sessions := Function.update esLoc.h.sessions t0 (esLoc.h.sessions t0 ++ [cOut.2.2]) }
              let hM_mid : MultiHS Pt := { esM.h with fTable := Function.update esM.h.fTable t0 ((cOut.2.2, kMulti) :: esM.h.fTable t0)
                                                      sessions := Function.update esM.h.sessions t0 (esM.h.sessions t0 ++ [cOut.2.2]) }
              let hM2 : MultiHS Pt := { hM_mid with cache := Function.update hM_mid.cache t0 (some (cOut.2.1, pIk.1, kMulti, some sIdx)) }
              have hnocheck : (!(s1M.safeCh 3 P) && !((hM2.book sIdx).getD {}).sCorr) = false := by simp [hsc1_M]
              rw [sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblM hnocheck htxM,
                  sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblL hnocheck (htxL_imp (by simp [hscorr0 sIdx]))]
              simp only [← hss_init, pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
              rw [runMultiCont_fold_false, runMultiCont_fold_true]
              exact hIH true id _ _ rsLoc _ _ _ _ _
                (hinv.transmit_newEp_inr P m r₀.isSome hepLoc hepM hgs1 hpl1_f hs hcap hbk htH_beq_f
                  cOut.1 cOut.2.1 pIk.1 kMulti j hj_q hLoc_mid hM_mid (by simp [hM_mid, t0, j])
                  (by dsimp only [hLoc_mid, hM_mid]; rw [hinv.sess_eq])
                  (fun τ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ
                    · rw [Function.update_self]; exact List.nodup_append.mpr ⟨hinv.sess_nodup t0, List.nodup_singleton _,
                        fun a ha b hb heq => by subst heq; cases hb with | head => exact hmem ha | tail _ h => cases h⟩
                    · rw [Function.update_of_ne hτ]; exact hinv.sess_nodup τ)
                  (by dsimp only [hM_mid]; rw [Function.update_of_ne (by omega)]; exact hinv.sess_zero_le)
                  (fun τ hτ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · rw [Function.update_self, List.length_append, List.length_singleton]; have := hinv.sess_pos_bound t0 ht0_pos; omega
                    · rw [Function.update_of_ne hτ_eq]; exact le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
                  (fun τ hne => by
                    dsimp only [hM_mid] at hne; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · exact ⟨hcap, hbk, htH_beq_f⟩
                    · rw [Function.update_of_ne hτ_eq] at hne; exact hinv.sess_epoch_ok τ hne)
                  (fun τ ik => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · simp only [Function.update_self]; exact lookup_cons_fTable_M_iff _ _ _ _ (hinv.fTable_M_iff t0) ik
                    · simp only [Function.update_of_ne hτ_eq]; exact hinv.fTable_M_iff τ ik)
                  (fun τ ik => by
                    dsimp only [hLoc_mid, hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · simp only [Function.update_self]; exact lookup_cons_fTable_loc_eq _ _ _ _ ks hmem (hinv.fTable_loc_eq t0) ik
                    · simp only [Function.update_of_ne hτ_eq]; exact hinv.fTable_loc_eq τ ik)
                  (fun τ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · rw [Function.update_self, List.length_append]; omega
                    · rw [Function.update_of_ne hτ_eq])
                  ⟨rfl, rfl, rfl, rfl⟩ sM' sL' hsinv')
          · simp only [hbk, Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
            rw [sim_fsSend_multi_inl_v, sim_fsSend_multi_inl_v]
            simp only [pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
            rw [runMultiCont_fold_false, runMultiCont_fold_true]
            exact hIH true id _ ssLoc rsLoc _ _ _ tblM tblL
              (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun _ => ⟨hpl1_f, hscorr0⟩)
                (fun hp => Bool.noConfusion hp) hs esLoc.h ⟨rfl, rfl, rfl⟩ cOut.1 cOut.2.1
                ((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1
                ((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).2)
    · have hs_f := Bool.eq_false_iff.mpr hs
      have hsM_f : P.sendsIn (esM.g.epoch P + 1) = false := by rw [← hinv.gsync.epoch_eq]; exact hs_f
      obtain ⟨_, hs1Loc_eq⟩ := epMgmt_some_not_sendsIn hepLoc hs_f
      obtain ⟨_, hs1M_eq⟩ := epMgmt_some_not_sendsIn hepM hsM_f
      subst hs1Loc_eq; subst hs1M_eq
      let ep := esLoc.g.epoch P
      obtain ⟨hP_sends, _⟩ := sendsIn_of_not_sendsIn_succ P ep hs_f
      have hsM_id : (esM.g.st P).id.sendsIn ((esM.g.st P).tcur + 1) = false := by
        rw [(hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs_f
      let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
      have hhdr_M : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by rw [(hinv.vp_tcur_eq P).2, ← hinv.vp_cka_eq P]
      have hstepLoc_same : ∀ (ss : BSS), (esLoc.g.st P).vS = some ss →
          let o := (bFS).send ss hdr m
          let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
          simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
          pure (some (hdr, o.2), { esLoc with g := esLoc.g.record 3 P { esLoc.g.st P with vS := some o.1 } rec_ false }) := by
        intro ss hvL
        simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hepLoc, liftH_run_eq, vSend, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1, hs_f, StateT.run_pure,
          hvL, hkLocOpt, hooksSlotBucketOptAt, StateT.run_modify, simulateQ_pure, hdr, ep]
      rcases hinv.vS_sync P with ⟨_, hvM_none⟩ | ⟨ss, hvLoc, hvM⟩ |
          ⟨t0_v, j, _, ht0_eq, _, hcap, hbk, htH, hj_len, hvLoc, hvM⟩
      · exfalso
        rcases hinv.vp_cka_cache P hP_sends with ⟨_, _, ⟨_, _, hv⟩ | ⟨_, hv⟩⟩ |
            ⟨_, _, _, _, _, _, _, ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ <;> (rw [hvM_none] at hv; cases hv)
      · let o := (bFS).send ss hdr m
        let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
        let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
        let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P { esLoc.g.st P with vS := some o.1 } rec_ false }
        let esM1 : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false }
        have hrec_eq : (⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ : Record (BMsg) (Fig8C Pt)) = rec_ := by
          simp [rec_, ep, ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P]
        have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) : (simulateQ (pImpl la)
              (((implEDFPaperBucketRaw (hkM la)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
            pure ((some (hdr, o.2), esM1), (fun _ => false, tbl)) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hepM, liftH_run_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind]
          rw [sim_fsSend_multi_inl_v]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hinv.abort_M, hrec_eq, o, stM', esM1]
        refine lePhase_of_pure_step qr r (some (hdr, o.2)) esLoc esLoc' esM esM1 esL tblM tblM tblL tblL hesL_eq
          hinv.win_false hwinM hinv.win_false hwinM (hstepLoc_same ss hvLoc) (hstepM false tblM) (fun _ => hstepM true tblL) ?_
        exact hIH phase1 id (some (hdr, o.2)) ssLoc rsLoc esLoc' esM1 (if phase1 then esM1 else esL) tblM tblL
          (hinv.transmit_sameEp_inl P m hP_sends hvM)
      · have ht0_eq_ep : t0_v = ep := ht0_eq hP_sends; subst ht0_eq_ep
        let sIdx := q * (ep - healEpoch tL) + j
        let bk := (esM.h.book sIdx).getD {}
        let o := (bFS).send (ssLoc sIdx) hdr m
        let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
        let rec_ : Record (BMsg) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
        let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P { esLoc.g.st P with vS := some o.1 } rec_ false }
        have hrec_eq : (⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ : Record (BMsg) (Fig8C Pt)) = rec_ := by
          simp [rec_, ep, ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P]
        have hstepLoc := hstepLoc_same (ssLoc sIdx) hvLoc
        by_cases hchk : (!(esM.g.safeCh 3 P) && !bk.sCorr) = true
        · have hp1_f : phase1 = false := by
            cases hp : phase1
            · rfl
            · have hsc_M : esM.g.safeCh 3 P = true := by
                rw [← hinv.gsync.safeCh_eq 3 P]; exact healedBy_of_inStage2BucketGen_phase1 (hinv.phase1_props hp).1 hbk
              simp [hsc_M] at hchk
          apply lePhase_of_leOne
          obtain ⟨_, hscorr_not⟩ := Bool.and_eq_true_iff.mp hchk
          have hsinv0 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hscorr_not] using hinv.sess_inv sIdx)
          obtain ⟨sM1, hcorr_run, hsinv1⟩ := activeSessInv_corruptSender C ℓ encT idOf hsinv0
          obtain ⟨sM2, sL2, htx_run, _, hsinv2⟩ :=
            activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf hsinv1 hdr m hshort
          let bk' : FSMultiBook Pt (BCt) :=
            { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false, h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
          have hstepM : (simulateQ (pImpl false) (((implEDFPaperBucketRaw (hkM false)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
              pure ((some (hdr, o.2), esM'), (fun _ => false, Function.update tblM sIdx sM2)) := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hepM, liftH_run_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind, ep]
            rw [sim_fsSend_multi_inr_corrupt_v esM.g P (esM.g.st P).tcur (q * (esLoc.g.epoch P - healEpoch tL) + j) hdr m esM.h tblM hchk hcorr_run htx_run]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
              hinv.abort_M, hrec_eq, bk', bk, o, stM', esM', ep, sIdx]
          rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
              runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM _ _ hwinM hstepM]
          simp only [show esLoc'.g.win = false from hinv.win_false, show esM'.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          subst hp1_f
          exact hIH false (fun hp => Bool.noConfusion hp) (some (hdr, o.2)) _ rsLoc esLoc' esM' esL _ _
            (hinv.transmit_sameEp_inr P m j hP_sends hcap hbk htH hj_len hvM true sM2 sL2 (fun hp => Bool.noConfusion hp) hsinv2)
        · have hchk_f := Bool.eq_false_iff.mpr hchk
          obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
            activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
          let bk' : FSMultiBook Pt (BCt) :=
            { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false, h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
          have hstepML (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ)
              (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
                (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
                (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, m.1), m.2)).run (tbl sIdx) = pure (some o.2, s')) :
              (simulateQ (pImpl la) (((implEDFPaperBucketRaw (hkM la)
                  3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
              pure ((some (hdr, o.2), esM'), (fun _ => false, Function.update tbl sIdx s')) := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hepM, liftH_run_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind, ep]
            dsimp only [bk, sIdx, ep] at hchk_f htx
            rw [sim_fsSend_multi_inr_nocheck_v esM.g P (esM.g.st P).tcur (q * (esLoc.g.epoch P - healEpoch tL) + j) hdr m esM.h tbl hchk_f htx]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
              hinv.abort_M, hrec_eq, bk', bk, o, stM', esM', sIdx, ep]
          refine lePhase_of_pure_step qr r (some (hdr, o.2)) esLoc esLoc' esM esM' esL tblM _ tblL _ hesL_eq
            hinv.win_false hwinM hinv.win_false hwinM hstepLoc
            (hstepML false tblM sM' htxM)
            (fun h1 => hstepML true tblL sL' (htxL_imp (by simp [(hinv.phase1_props h1).2.2 sIdx]))) ?_
          exact hIH phase1 id (some (hdr, o.2)) _ rsLoc esLoc' esM' (if phase1 then esM' else esL) _ _
            (hinv.transmit_sameEp_inr P m j hP_sends hcap hbk htH hj_len hvM bk.sCorr sM' sL'
              (fun h1 => (hinv.phase1_props h1).2.2 sIdx) hsinv')

end PerKeyPass1

section PerKeyRecvBuilders

variable {Pt : Type} [DecidableEq Pt]
variable {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "BSI" => BucketSimInv C ℓ encT idOf q qep tL par ks
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32


private theorem BucketSimInv.reject_book_update {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (sIdx : ℕ) {hM' : MultiHS Pt} {sM' sL' : SessHSt Pt ℓ}
    (hhM : hM'.lfWin = esM.h.lfWin ∧ hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions)
    (hbook_ne : ∀ i, i ≠ sIdx → hM'.book i = esM.h.book i)
    (hsc_p1 : phase1 = true → ((hM'.book sIdx).getD {}).sCorr = false)
    (hcnt : ((hM'.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount)
    (hinv_s' : ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL')
    (hbf_at : ∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
      esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
      q * (t1 - healEpoch tL) + j1 = sIdx → hM'.book sIdx = none)
    (htr_at : ∀ τ, healedBy esLoc.g.tL 3 τ = true →
      ((τ = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ τ ∧ ∃ Tc σc kMulti, esM.h.cache τ = some (Tc, σc, kMulti, some sIdx))) →
      ((hM'.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) :
    let esM' : MultiES Pt ℓ := { esM with h := hM' }
    BSI phase1 rem ssLoc rsLoc esLoc esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro esM'
  exact
    { gsync := hinv.gsync
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM.1]; exact hinv.lfWin_M
      comp_unhealed := hinv.comp_unhealed
      tL_mem_leaks := hinv.tL_mem_leaks
      phase1_props := fun h => by
        obtain ⟨hpl, _, hsc0⟩ := hinv.phase1_props h
        refine ⟨hpl, by simp [h], fun i => ?_⟩
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · exact hsc_p1 h
        · rw [hbook_ne i hi]; exact hsc0 i
      phase2_props := hinv.phase2_props
      sess_eq := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_eq
      sess_nodup := fun τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_nodup τ
      sess_zero_le := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_pos_bound τ hτ
      sess_epoch_ok := fun τ hne => by dsimp only [esM'] at hne; rw [hhM.2.2.2] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.1, hhM.2.2.2]; exact hinv.fTable_M_iff τ ik
      fTable_loc_eq := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.fTable_loc_eq τ ik
      cache_sync := fun τ => by dsimp only [esM']; rw [hhM.2.1, hhM.2.2.2]; exact hinv.cache_sync τ
      vp_id := hinv.vp_id
      vp_tcur_eq := hinv.vp_tcur_eq
      vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq
      vp_cka_eq := hinv.vp_cka_eq
      vp_cka_cache := fun Q hQ => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.vp_cka_cache Q hQ
      epoch_bound := hinv.epoch_bound
      vS_sync := fun Q => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.vS_sync Q
      vR_dom := hinv.vR_dom
      vR_sync := fun Q τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.vR_sync Q τ
      sess_inv := fun i => by
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · rw [Function.update_self, Function.update_self]; exact hinv_s'
        · rw [hbook_ne i hi, Function.update_of_ne hi, Function.update_of_ne hi]; exact hinv.sess_inv i
      ss_fresh := hinv.ss_fresh
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := fun t1 j1 h1 h2 h3 h4 h5 => by
        dsimp only [esM']
        rcases eq_or_ne (q * (t1 - healEpoch tL) + j1) sIdx with heq | hne
        · rw [heq]; exact hbf_at t1 j1 h1 h2 h3 h4 h5 heq
        · rw [hbook_ne _ hne]; exact hinv.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
      trans_meta := fun r hr => by
        rcases hinv.trans_meta r hr with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, fun hp => by dsimp only [esM']; rw [hhM.2.1]; exact h5 hp⟩
      cache_empty_gt := fun τ hlt => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.cache_empty_gt τ hlt
      healed_sender_pin := fun Q τ j' hs hτ hv hh => by
        dsimp only [esM'] at hs hτ hv hh ⊢; rw [hhM.2.1]
        have hcnt' : ((hM'.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount =
            ((esM.h.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount := by
          rcases eq_or_ne (q * (τ - healEpoch tL) + j') sIdx with heq | hne
          · rw [heq]; exact hcnt
          · rw [hbook_ne _ hne]
        rw [hcnt']; exact hinv.healed_sender_pin Q τ j' hs hτ hv hh
      healed_vR_pin := fun Q τ i hv hh => by dsimp only [esM'] at hv hh ⊢; rw [hhM.2.1]; exact hinv.healed_vR_pin Q τ i hv hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢; rw [hhM.2.1] at hp
        rcases eq_or_ne i sIdx with rfl | hi
        · rw [htr_at τ hh hp]; exact hinv.healed_book_trans τ i hh hro hp
        · rw [hbook_ne i hi]; exact hinv.healed_book_trans τ i hh hro hp }

private theorem BucketSimInv.of_accept {phase1 : Bool}
    {ssLoc rsLoc rsLoc' esLoc esM esL tblM tblM' tblL tblL'}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (pos : Pos) (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    {stLoc' : LocVP Pt} {stM' : MultiVP Pt} {hM' : MultiHS Pt}
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = max (esLoc.g.epoch P) pos.epoch ∧ stM'.tcur = max (esLoc.g.epoch P) pos.epoch)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ stM'.curCkaMsg = (esM.g.st P).curCkaMsg)
    (hvS : stLoc'.vS = (esLoc.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → stLoc'.vR τ = (esLoc.g.st P).vR τ ∧ stM'.vR τ = (esM.g.st P).vR τ)
    (hhM : hM'.lfWin = esM.h.lfWin ∧ hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions)
    (hp1_sc : phase1 = true → ∀ i, ((hM'.book i).getD {}).sCorr = false)
    (hvR_sync' : ∀ Q τ,
      let stL := Function.update esLoc.g.st P stLoc' Q
      let stM := Function.update esM.g.st P stM' Q
      (stL.vR τ = none ∧ stM.vR τ = none) ∨
      (∃ rs, stL.vR τ = some rs ∧ stM.vR τ = some (.inl rs)) ∨
      (∃ j, Q = Party.receiverOf τ ∧ !(qep + 1 < τ) = true ∧ inStage2BucketGen 4 tL par τ = true ∧
        !(tL.isSome && (τ == healEpoch tL)) = true ∧ j < (esM.h.sessions τ).length ∧
        stL.vR τ = some (rsLoc' (q * (τ - healEpoch tL) + j)) ∧
        stM.vR τ = some (.inr (q * (τ - healEpoch tL) + j))))
    (hsess_inv' : ∀ i, ActiveSessInv C ℓ encT idOf (!((hM'.book i).getD {}).sCorr) (ks i)
      (ssLoc i) (rsLoc' i) ((hM'.book i).getD {}) (tblM' i) (tblL' i))
    (hrs_fresh' : ∀ τ j, 1 ≤ τ → healEpoch tL ≤ τ → j < q →
      (esLoc.g.accept P stLoc' pos).epoch (Party.receiverOf τ) < τ →
      rsLoc' (q * (τ - healEpoch tL) + j) = (bFS).initReceiver (ks (q * (τ - healEpoch tL) + j)))
    (hbf' : ∀ τ j, 1 ≤ τ → healEpoch tL ≤ τ → j < q →
      (esLoc.g.accept P stLoc' pos).epoch (Party.senderOf τ) < τ → healedBy esLoc.g.tL 3 τ = true →
      hM'.book (q * (τ - healEpoch tL) + j) = none)
    (hcnt_pin' : ∀ Q τ j, Q.sendsIn (esLoc.g.epoch Q) = true → τ = esLoc.g.epoch Q →
      (esM.g.st Q).vS = some (.inr (q * (τ - healEpoch tL) + j)) → healedBy esLoc.g.tL 3 τ = true →
      ((hM'.book (q * (τ - healEpoch tL) + j)).getD {}).fsCount =
        ((esM.h.book (q * (τ - healEpoch tL) + j)).getD {}).fsCount)
    (hvR_pin_at : ∀ i, stM'.vR pos.epoch = some (.inr i) → healedBy esLoc.g.tL 3 pos.epoch = true →
      (pos.epoch = 0 ∧ i = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
      (1 ≤ pos.epoch ∧ ∃ Tc σc kMulti, esM.h.cache pos.epoch = some (Tc, σc, kMulti, some i)))
    (hbt_at : ∀ i, healedBy esLoc.g.tL 3 pos.epoch = true → stM'.vR pos.epoch = some (.inr i) →
      ((pos.epoch = 0 ∧ i = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ pos.epoch ∧ ∃ Tc σc kMulti, esM.h.cache pos.epoch = some (Tc, σc, kMulti, some i))) →
      ((hM'.book i).getD {}).fsTrans =
        ((esLoc.g.accept P stLoc' pos).trans.filter (fun r => r.pos.epoch == pos.epoch)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)))
    (hbt_ne : ∀ τ i, τ ≠ pos.epoch → healedBy esLoc.g.tL 3 τ = true →
      ((τ = 0 ∧ i = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ τ ∧ ∃ Tc σc kMulti, esM.h.cache τ = some (Tc, σc, kMulti, some i))) →
      hM'.book i = esM.h.book i) :
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' pos, h := hM' }
    BSI phase1 rem ssLoc rsLoc' esLoc' esM' (if phase1 then esM' else esL) tblM' tblL' := by
  intro esLoc' esM'
  have hP_ns : P.sendsIn pos.epoch = false := (not_sendsIn_iff_receiverOf P pos.epoch).mpr hP_recv
  obtain ⟨hepP, hepQ, htL_eq, hleaks_eq⟩ := accept_epoch_eq esLoc.g P stLoc' pos
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ esLoc'.g.epoch Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ <;> dsimp only [esLoc']
    · rw [hepP]; exact le_max_left _ _
    · rw [hepQ Q hQ]
  have hsend_P : P.sendsIn (esLoc'.g.epoch P) = true → esLoc'.g.epoch P = esLoc.g.epoch P := fun hs => by
    dsimp only [esLoc'] at hs ⊢; rw [hepP] at hs ⊢
    by_cases hle : pos.epoch ≤ esLoc.g.epoch P
    · exact Nat.max_eq_left hle
    · rw [Nat.max_eq_right (by omega)] at hs; rw [hP_ns] at hs; cases hs
  have hstLoc_P : esLoc'.g.st P = stLoc' := by simp [esLoc', GameState.accept, GameState.delete]
  have hstM_P : esM'.g.st P = stM' := by simp [esM', GameState.accept, GameState.delete]
  have hstLoc_ne : ∀ Q, Q ≠ P → esLoc'.g.st Q = esLoc.g.st Q := fun Q hQ => by
    simp [esLoc', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hstM_ne : ∀ Q, Q ≠ P → esM'.g.st Q = esM.g.st Q := fun Q hQ => by
    simp [esM', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  exact
    { gsync := hinv.gsync.accept_sync P stLoc' stM' pos
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM.1]; exact hinv.lfWin_M
      comp_unhealed := accept_compUnhealed esLoc.g P stLoc' pos hinv.comp_unhealed
      tL_mem_leaks := fun cur hc => by dsimp only [esLoc'] at hc ⊢; rw [htL_eq] at hc; rw [hleaks_eq]; exact hinv.tL_mem_leaks cur hc
      phase1_props := fun h => ⟨(hinv.phase1_props h).1, by simp [h], hp1_sc h⟩
      phase2_props := hinv.phase2_props
      sess_eq := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_eq
      sess_nodup := fun τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_nodup τ
      sess_zero_le := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_pos_bound τ hτ
      sess_epoch_ok := fun τ hne => by dsimp only [esM'] at hne; rw [hhM.2.2.2] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.1, hhM.2.2.2]; exact hinv.fTable_M_iff τ ik
      fTable_loc_eq := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.fTable_loc_eq τ ik
      cache_sync := fun τ => by dsimp only [esM']; rw [hhM.2.1, hhM.2.2.2]; exact hinv.cache_sync τ
      vp_id := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> [rw [hstLoc_P, hstM_P]; rw [hstLoc_ne Q hQ, hstM_ne Q hQ]]; exacts [hid, hinv.vp_id Q]
      vp_tcur_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; dsimp only [esLoc']; rw [hepP]; exact htcur
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vp_tcur_eq Q
      vp_γ_eq := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> [rw [hstLoc_P, hstM_P]; rw [hstLoc_ne Q hQ, hstM_ne Q hQ]]; exacts [hγ, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> [rw [hstLoc_P, hstM_P]; rw [hstLoc_ne Q hQ, hstM_ne Q hQ]]; exacts [hroot, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hcka.1, hcka.2]; exact hinv.vp_cka_eq Q
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_cka_eq Q
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esM']; rw [hhM.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · have heq := hsend_P hQ_sends; rw [heq] at hQ_sends ⊢; rw [hstLoc_P, hstM_P, hcka.1, hvS.2]; exact hinv.vp_cka_cache Q hQ_sends
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc'] at hQ_sends ⊢; rw [hepQ Q hQ] at hQ_sends ⊢; exact hinv.vp_cka_cache Q hQ_sends
      epoch_bound := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ <;> dsimp only [esLoc']
        · rw [hepP]; exact hep_bound_P
        · rw [hepQ Q hQ]; exact hinv.epoch_bound Q
      vS_sync := fun Q => by
        dsimp only [esM']; rw [hhM.2.2.2]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hvS.1, hvS.2]
          rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hse, hQ_send, hc, hb, ht, hj, hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨τ, j', le_trans hle (hep_mono Q),
              fun hs => by rw [hsend_P hs]; exact hse (by rwa [← hsend_P hs]), hQ_send, hc, hb, ht, hj, hv1, hv2⟩)
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hdom; dsimp only [esLoc']; rw [hepP]
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact ⟨le_max_right _ _, hP_recv⟩
          · rw [(hvR_ne τ hτ).2] at hdom; obtain ⟨hle, hrec⟩ := hinv.vR_dom Q τ hdom; exact ⟨le_trans hle (le_max_left _ _), hrec⟩
        · rw [hstM_ne Q hQ] at hdom; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by dsimp only [esLoc', esM', GameState.accept, GameState.delete]; rw [hhM.2.2.2]; exact hvR_sync' Q τ
      sess_inv := hsess_inv'
      ss_fresh := fun τ j' h1 h2 h3 hlt => hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      rs_fresh := hrs_fresh'
      book_fresh_before_send := hbf'
      trans_meta := fun r hr => by
        have hr0 : r ∈ esLoc.g.trans := (List.mem_filter.mp hr).1
        rcases hinv.trans_meta r hr0 with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, le_trans h3 (hep_mono _), h4, fun hp => by dsimp only [esM']; rw [hhM.2.1]; exact h5 hp⟩
      cache_empty_gt := fun τ hlt => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hep_mono _) hlt)
      healed_sender_pin := fun Q τ j' hs hτ hv hh => by
        dsimp only [esM'] at hs hτ hv hh ⊢; rw [hhM.2.1]
        have horig : Q.sendsIn (esLoc.g.epoch Q) = true ∧ τ = esLoc.g.epoch Q ∧
            (esM.g.st Q).vS = some (.inr (q * (τ - healEpoch tL) + j')) ∧
            (esM'.g.st Q).curCkaMsg = (esM.g.st Q).curCkaMsg := by
          rcases eq_or_ne Q P with rfl | hQ
          · have heq := hsend_P hs; rw [heq] at hs hτ; rw [hstM_P, hvS.2] at hv; rw [hstM_P, hcka.2]; exact ⟨hs, hτ, hv, rfl⟩
          · rw [hstM_ne Q hQ] at hv ⊢; dsimp only [esLoc'] at hs hτ; rw [hepQ Q hQ] at hs hτ; exact ⟨hs, hτ, hv, rfl⟩
        rcases horig with ⟨hs0, hτ0, hv0, hcka0⟩
        rw [hcnt_pin' Q τ j' hs0 hτ0 hv0 hh, hcka0]; exact hinv.healed_sender_pin Q τ j' hs0 hτ0 hv0 hh
      healed_vR_pin := fun Q τ i hv hh => by
        dsimp only [esM'] at hv hh ⊢; rw [hhM.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hv
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact hvR_pin_at i hv hh
          · rw [(hvR_ne τ hτ).2] at hv; exact hinv.healed_vR_pin Q τ i hv hh
        · rw [hstM_ne Q hQ] at hv; exact hinv.healed_vR_pin Q τ i hv hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢; rw [hhM.2.1] at hp
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rw [← hP_recv] at hro
          rcases hro with hlt | hvR
          · exfalso; dsimp only [esLoc'] at hlt; rw [hepP] at hlt; omega
          · rw [hstM_P] at hvR; exact hbt_at i hh hvR hp
        · have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr i) := by
            rcases hro with hlt | hvR
            · exact Or.inl (lt_of_le_of_lt (hep_mono _) hlt)
            · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
              · rw [hQ] at hvR ⊢; rw [hstM_P, (hvR_ne τ hτ).2] at hvR; exact hvR
              · rw [hstM_ne _ hQ] at hvR; exact hvR
          rw [hbt_ne τ i hτ hh hp]; dsimp only [esLoc', GameState.accept, GameState.delete]
          rw [filter_delete_pos_ne esLoc.g.trans pos τ hτ]; exact hinv.healed_book_trans τ i hh hro_orig hp }

private theorem BucketSimInv.accept_inl {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (pos : Pos) (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    {stLoc' : LocVP Pt} {stM' : MultiVP Pt} {rs' : BRS}
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = max (esLoc.g.epoch P) pos.epoch ∧ stM'.tcur = max (esLoc.g.epoch P) pos.epoch)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ stM'.curCkaMsg = (esM.g.st P).curCkaMsg)
    (hvS : stLoc'.vS = (esLoc.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hvR_eq : stLoc'.vR pos.epoch = some rs' ∧ stM'.vR pos.epoch = some (.inl rs'))
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → stLoc'.vR τ = (esLoc.g.st P).vR τ ∧ stM'.vR τ = (esM.g.st P).vR τ) :
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' pos }
    BSI phase1 rem ssLoc rsLoc esLoc' esM' (if phase1 then esM' else esL) tblM tblL := by
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ (esLoc.g.accept P stLoc' pos).epoch Q := fun Q => by
    obtain ⟨hP, hQ, _, _⟩ := accept_epoch_eq esLoc.g P stLoc' pos
    rcases eq_or_ne Q P with rfl | hne
    · rw [hP]; exact le_max_left _ _
    · rw [hQ Q hne]
  exact hinv.of_accept P pos hP_recv hep_bound_P hid htcur hγ hroot hcka hvS hvR_ne ⟨rfl, rfl, rfl, rfl⟩
    (fun h => (hinv.phase1_props h).2.2)
    (fun Q τ => by
      rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · exact Or.inr (Or.inl ⟨rs', hvR_eq.1, hvR_eq.2⟩)
        · rw [(hvR_ne τ hτ).1, (hvR_ne τ hτ).2]; exact hinv.vR_sync Q τ
      · simp only [Function.update_of_ne hQ]; exact hinv.vR_sync Q τ)
    hinv.sess_inv
    (fun τ j h1 h2 h3 hlt => hinv.rs_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt))
    (fun τ j h1 h2 h3 hlt hh => hinv.book_fresh_before_send τ j h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt) hh)
    (fun _ _ _ _ _ _ _ => rfl)
    (fun _ hv _ => by rw [hvR_eq.2] at hv; cases hv)
    (fun _ _ hv _ => by rw [hvR_eq.2] at hv; cases hv)
    (fun _ _ _ _ _ => rfl)

private theorem BucketSimInv.accept_inr {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (pos : Pos) (j : ℕ) (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    (hcap : !(qep + 1 < pos.epoch) = true) (hbk : inStage2BucketGen 4 tL par pos.epoch = true)
    (htH : !(tL.isSome && (pos.epoch == healEpoch tL)) = true) (hj_len : j < (esM.h.sessions pos.epoch).length)
    {stLoc' : LocVP Pt} {stM' : MultiVP Pt} {rs' : BRS}
    {hM' : MultiHS Pt} {sM' sL' : SessHSt Pt ℓ}
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = max (esLoc.g.epoch P) pos.epoch ∧ stM'.tcur = max (esLoc.g.epoch P) pos.epoch)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ stM'.curCkaMsg = (esM.g.st P).curCkaMsg)
    (hvS : stLoc'.vS = (esLoc.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hvR_eq : stLoc'.vR pos.epoch = some rs' ∧ stM'.vR pos.epoch = some (.inr (q * (pos.epoch - healEpoch tL) + j)))
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → stLoc'.vR τ = (esLoc.g.st P).vR τ ∧ stM'.vR τ = (esM.g.st P).vR τ)
    (hhM : hM'.lfWin = esM.h.lfWin ∧ hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions)
    (hbook_ne : ∀ i, i ≠ q * (pos.epoch - healEpoch tL) + j → hM'.book i = esM.h.book i)
    (hsc_p1 : phase1 = true → ((hM'.book (q * (pos.epoch - healEpoch tL) + j)).getD {}).sCorr = false)
    (hinv_s' : let sIdx := q * (pos.epoch - healEpoch tL) + j
      ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
        (ssLoc sIdx) rs' ((hM'.book sIdx).getD {}) sM' sL')
    (hhealed_t0 : let t0 := pos.epoch; let sIdx := q * (t0 - healEpoch tL) + j
      healedBy esLoc.g.tL 3 t0 = true →
      t0 ≤ esLoc.g.epoch (Party.senderOf t0) ∧
      ((t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))) ∧
      ((hM'.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      ((hM'.book sIdx).getD {}).fsTrans =
        ((esLoc.g.accept P stLoc' pos).trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))) :
    let sIdx := q * (pos.epoch - healEpoch tL) + j
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' pos, h := hM' }
    BSI phase1 rem ssLoc (Function.update rsLoc sIdx rs')
      esLoc' esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro sIdx
  have hj_q : j < q := hinv.j_lt_q hj_len
  have htH_le : healEpoch tL ≤ pos.epoch := healEpoch_le_of_gen4 hbk
  obtain ⟨hepP, hepQ, _, _⟩ := accept_epoch_eq esLoc.g P stLoc' pos
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ (esLoc.g.accept P stLoc' pos).epoch Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · rw [hepP]; exact le_max_left _ _
    · rw [hepQ Q hQ]
  have hne_slot : ∀ τ j', healEpoch tL ≤ τ → j' < q → τ ≠ pos.epoch → q * (τ - healEpoch tL) + j' ≠ sIdx :=
    fun τ j' h1 h2 hne heq => hne (bucketSlot_inj h1 htH_le h2 hj_q heq).1
  exact hinv.of_accept P pos hP_recv hep_bound_P hid htcur hγ hroot hcka hvS hvR_ne hhM
    (fun h i => by rcases eq_or_ne i sIdx with rfl | hi; exact hsc_p1 h; rw [hbook_ne i hi]; exact (hinv.phase1_props h).2.2 i)
    (fun Q τ => by
      rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · exact Or.inr (Or.inr ⟨j, hP_recv, hcap, hbk, htH, hj_len, by rw [Function.update_self]; exact hvR_eq.1, hvR_eq.2⟩)
        · rw [(hvR_ne τ hτ).1, (hvR_ne τ hτ).2]
          rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQr, hc', hb', ht', hj', hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨j', hQr, hc', hb', ht', hj',
              by rw [Function.update_of_ne (hne_slot τ j' (healEpoch_le_of_gen4 hb') (hinv.j_lt_q hj') hτ)]; exact hv1, hv2⟩)
      · simp only [Function.update_of_ne hQ]
        rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQr, hc', hb', ht', hj', hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · have hτ : τ ≠ pos.epoch := fun heq => hQ (by rw [hQr, heq, ← hP_recv])
          exact Or.inr (Or.inr ⟨j', hQr, hc', hb', ht', hj',
            by rw [Function.update_of_ne (hne_slot τ j' (healEpoch_le_of_gen4 hb') (hinv.j_lt_q hj') hτ)]; exact hv1, hv2⟩))
    (fun i => by
      rcases eq_or_ne i sIdx with rfl | hi
      · rw [Function.update_self, Function.update_self, Function.update_self]; exact hinv_s'
      · rw [hbook_ne i hi, Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]; exact hinv.sess_inv i)
    (fun τ j' h1 h2 h3 hlt => by
      have hτ : τ ≠ pos.epoch := fun heq => by subst heq; rw [← hP_recv, hepP] at hlt; omega
      rw [Function.update_of_ne (hne_slot τ j' h2 h3 hτ)]; exact hinv.rs_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt))
    (fun τ j' h1 h2 h3 hlt hh => by
      have hτ : τ ≠ pos.epoch := fun heq => by subst heq; have := (hhealed_t0 hh).1; have := lt_of_le_of_lt (hep_mono _) hlt; omega
      rw [hbook_ne _ (hne_slot τ j' h2 h3 hτ)]; exact hinv.book_fresh_before_send τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt) hh)
    (fun Q τ j' hs0 hτ0 hv0 hh => by
      rcases eq_or_ne (q * (τ - healEpoch tL) + j') sIdx with heq | hne
      · rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hse', _, _, hb', _, hk', _, h0⟩
        · rw [h0] at hv0; cases hv0
        · rw [h0] at hv0; cases hv0
        · have heq_k : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
            rw [hv0] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
          rw [hse' hs0, ← hτ0] at heq_k hb' hk'
          have hj'_eq : j' = k' := by omega
          subst hj'_eq
          have hτ_eq := (bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1
          subst hτ_eq; rw [heq]; exact (hhealed_t0 hh).2.2.1
      · rw [hbook_ne _ hne])
    (fun i hv hh => by rw [hvR_eq.2] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv; subst hv; exact (hhealed_t0 hh).2.1)
    (fun i hh hv _ => by rw [hvR_eq.2] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv; subst hv; exact (hhealed_t0 hh).2.2.2)
    (fun τ i hτ _ hp => hbook_ne i (hinv.pin_slot_ne htH_le hj_q hτ hp))

end PerKeyRecvBuilders

private theorem recv_inTransit_some_props {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {esLoc : LocES Pt ℓ} {esM : MultiES Pt ℓ}
    (hgs : GSync esLoc.g esM.g)
    (htr : ∀ r ∈ esLoc.g.trans,
      r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
      r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
      (r.pos.epoch = 0 → r.ct.1 = (0, none)) ∧
      (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
        ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx)))
    {P : Party} {c : Fig8C Pt} {r0 : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hinT : esLoc.g.inTransit P.other c = some r0) :
    esM.g.inTransit P.other c = some r0 ∧
    r0 ∈ esLoc.g.trans ∧ r0.pos.sender = P.other ∧ r0.ct = c ∧
    r0.pos.epoch = c.1.1 ∧ P = Party.receiverOf c.1.1 ∧ P.sendsIn c.1.1 = false ∧
    (1 ≤ c.1.1 → ∃ Tc, c.1 = (c.1.1, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache c.1.1 = some (Tc, σc, kMulti, optIdx)) := by
  have hinM : esM.g.inTransit P.other c = some r0 := by
    unfold GameState.inTransit at hinT ⊢; rw [← hgs.trans_eq]; exact hinT
  have hmem : r0 ∈ esLoc.g.trans := List.mem_of_find?_eq_some hinT
  have hpred := List.find?_some hinT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  obtain ⟨hsend, hct⟩ := hpred
  obtain ⟨hep_ct, hsend_of, _, _, hpos1⟩ := htr r0 hmem
  have hep : r0.pos.epoch = c.1.1 := by rw [← hep_ct, hct]
  have hP_other : P.other = Party.senderOf c.1.1 := by rw [← hsend, hsend_of, hep]
  have hP : P = Party.receiverOf c.1.1 := by unfold Party.receiverOf; rw [← hP_other]; cases P <;> rfl
  refine ⟨hinM, hmem, hsend, hct, hep, hP, (not_sendsIn_iff_receiverOf P c.1.1).mpr hP, fun h1 => ?_⟩
  obtain ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩ := hpos1 (by omega)
  rw [hct, hep] at hct1; rw [hep] at hcache
  exact ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩


private theorem recv_ct_beq_eq_decide (c1 c2 : ℕ × LibsignalCiphertextWithSalt32) :
    (c1 == c2) = @BEq.beq _ instBEqOfDecidableEq c1 c2 := by
  apply Bool.eq_iff_iff.mpr; rw [ct_beq_iff_local]; exact decide_eq_true_iff.symm

private theorem recv_fsTrans_find_eq {Pt : Type} [DecidableEq Pt]
    (L : List (ℕ × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32) :
    L.find? (fun x =>
      @BEq.beq (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
        (@instBEqProd (Header Pt) (ℕ × LibsignalCiphertextWithSalt32)
          (@instBEqProd ℕ (Option Pt) instBEqOfDecidableEq instBEqOption)
          instBEqOfDecidableEq) x.2 (hdr, (idxC, ctC))) =
    L.find? (fun x => x.2 == (hdr, (idxC, ctC))) := by
  congr 1; funext x
  change (x.2.1 == hdr && @BEq.beq _ instBEqOfDecidableEq x.2.2 (idxC, ctC)) = (x.2.1 == hdr && x.2.2 == (idxC, ctC))
  rw [recv_ct_beq_eq_decide]

section PerKeyDeliver

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "BSI" => BucketSimInv C ℓ encT idOf q qep tL par ks
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "rLoc" => runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "rMul" => runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par
local notation "hkL" => hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "hkM" => hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par

private theorem recv_startRecv_honest_cache_loc
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS) (BRS)
      (BMsg) (BCt))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (Tc : Pt) (σc kVal : BitVec 256) (hLoc : LocHS Pt)
    (hc : hLoc.cache t0 = some (Tc, σc, kVal)) :
    ((hkL).startRecv ctx P t0 γ0 σ0 Tc).run hLoc =
      pure (some (some (((dhScheme Dh).receive γ0 Tc).1, σc,
        (bFS).initReceiver kVal)), hLoc) := by
  simp [hkLocOpt, hooksSlotBucketOptAt, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]

private theorem recv_startRecv_honest_cache_multi {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (Tc : Pt) (σc kMulti : BitVec 256) (optIdx : Option ℕ)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hc : hM.cache t0 = some (Tc, σc, kMulti, optIdx)) :
    (simulateQ (pImpl la) (((hkM la).startRecv ctx P t0 γ0 σ0 Tc).run hM)).run
      (fun _ => false, tbl) =
    pure ((some (some (((dhScheme Dh).receive γ0 Tc).1, σc,
      match optIdx with
      | none => .inl ((bFS).initReceiver kMulti)
      | some sIdx => .inr sIdx)), hM), (fun _ => false, tbl)) := by
  rw [hkMultiOpt_startRecv]
  cases optIdx <;> cases mode with
  | none => simp [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]
  | some g => cases g <;> simp [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]

private theorem recv_sim_fsRecv_multi_inl {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 : ℕ) (rs : BRS)
    (h : Header Pt) (e : BCt)
    (rec_ : Option (Record (BMsg) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pImpl la) (((hkM la).fsRecv
        ctx P t0 (.inl rs) h e rec_).run hM)).run (fun _ => false, tbl) =
    pure ((some (((bFS).receive rs h e).map
      fun o => (.inl o.1, o.2.1, o.2.2)), hM), (fun _ => false, tbl)) := by
  rw [hkMultiOpt_fsRecv]; simp [hooksFSMultiDFBucketPaper, StateT.run_pure]

private theorem fsRecv_inr_deliver_run {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (rec : Option (Record (BMsg) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) (mEntry : ℕ × Header Pt × BCt)
    (p : LibsignalMsgPublicPart) (res : Option (ℕ × Plain ℓ)) (s' : SessHSt Pt ℓ)
    (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = some mEntry)
    (hpub : lPubOf protoSignalCodec ctC = some p)
    (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
      ((hdr, p), (idxC, ctC))).run (tbl sIdx) =
      pure (some (match res with | none => .rejected | some (i, m) => .accepted i (some m)), s')) :
    (simulateQ (pImpl la) (((hkM la).fsRecv
        ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM)).run (fun _ => false, tbl) =
    match res with
    | none => pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s'))
    | some (idxOut, msg) =>
      let bk := (hM.book sIdx).getD {}
      let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }) }
      pure ((some (some (.inr sIdx, idxOut, (p, msg))), hM'), (fun _ => false, Function.update tbl sIdx s')) := by
  rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch]
  cases rec <;> cases la <;> (
    simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.false_and, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [sim_liftFS_deliver_some_run C ℓ encT idOf _ sIdx hdr idxC ctC p hpub hM tbl hstep]
    cases res with
    | none => simp [Option.map, withPub, StateT.run_pure]
    | some val => rcases val with ⟨idxOut, msg⟩; simp [Option.map, withPub, StateT.run_modify, StateT.run_pure])

private theorem fsRecv_inr_inject_none_run {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (rec : Option (Record (BMsg) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
    (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM.book sIdx).getD {}).sCorr) = false)
    (hpub : lPubOf protoSignalCodec ctC = none) :
    (simulateQ (pImpl la) (((hkM la).fsRecv
        ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM)).run (fun _ => false, tbl) =
    pure ((some none, hM), (fun _ => false, tbl)) := by
  rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch]
  cases rec <;> (
    simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true,
      hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [sim_liftFS_inject_none_run C ℓ encT idOf la sIdx hdr idxC ctC hpub hM tbl]
    simp [StateT.run_pure])

private theorem fsRecv_inr_inject_rej_run {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (rec : Option (Record (BMsg) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart) (s' : SessHSt Pt ℓ)
    (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
    (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM.book sIdx).getD {}).sCorr) = false)
    (hpub : lPubOf protoSignalCodec ctC = some p)
    (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
      ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some .rejected, s')) :
    (simulateQ (pImpl la) (((hkM la).fsRecv
        ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM)).run (fun _ => false, tbl) =
    pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch]
  cases rec <;> (
    simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true,
      hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [sim_liftFS_inject_some_run C ℓ encT idOf la sIdx hdr idxC ctC p hpub hM tbl hstep]
    simp [Option.map, withPub, StateT.run_pure])

private theorem fsRecv_inr_inject_acc_f_run
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (rec : Option (Record (BMsg) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart)
    (idxOut : ℕ) (msg : Plain ℓ) (s' : SessHSt Pt ℓ)
    (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
    (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM.book sIdx).getD {}).sCorr) = false)
    (hpub : lPubOf protoSignalCodec ctC = some p)
    (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
      ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some (.accepted idxOut (some msg)), s')) :
    let bk := (hM.book sIdx).getD {}
    let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
    (simulateQ (pImpl false) (((hkM false).fsRecv
        ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM)).run (fun _ => false, tbl) =
    pure ((some (some (.inr sIdx, idxOut, (p, msg))), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx s')) := by
  rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch]
  cases rec <;> (
    simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.false_and, Bool.not_true,
      hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [sim_liftFS_inject_some_run C ℓ encT idOf false sIdx hdr idxC ctC p hpub hM tbl hstep]
    simp [Option.map, withPub, StateT.run_pure, StateT.run_modify])

private theorem fsRecv_inr_corrupt_red
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (rec : Option (Record (BMsg) (Fig8C Pt)))
    (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS)
    (hM : MultiHS Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
    (hheal_f : healedBy ctx.tL 3 t0 = false)
    (hinv_s : ActiveSessInv C ℓ encT idOf (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    let bk := (hM.book sIdx).getD {}
    ∃ (hM_c : MultiHS Pt) (sM_c : SessHSt Pt ℓ), (simulateQ (pImpl false) (((hkM false).fsRecv
          ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM)).run (fun _ => false, tblM) =
      (simulateQ (pImpl false) (((hkM false).fsRecv
          ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec).run hM_c)).run
        (fun _ => false, Function.update tblM sIdx sM_c) ∧
      (hM_c.lfWin = hM.lfWin ∧ hM_c.cache = hM.cache ∧ hM_c.fTable = hM.fTable ∧ hM_c.sessions = hM.sessions) ∧
      (∀ i, i ≠ sIdx → hM_c.book i = hM.book i) ∧
      ((hM_c.book sIdx).getD {}).sCorr = true ∧
      ((hM_c.book sIdx).getD {}).fsCount = bk.fsCount ∧ ((hM_c.book sIdx).getD {}).fsTrans = bk.fsTrans ∧
      ActiveSessInv C ℓ encT idOf false (ks sIdx) (ssLoc sIdx) (rsLoc sIdx)
        ((hM_c.book sIdx).getD {}) sM_c (tblL sIdx) := by
  intro bk
  cases hsc : bk.sCorr with
  | false =>
    have hinv_p2 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hsc] using hinv_s)
    obtain ⟨sM_c, hcs, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv_p2
    let hM_c : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some { bk with sCorr := true }) }
    have hbkc_eq : (hM_c.book sIdx).getD {} = { bk with sCorr := true } := by simp [hM_c]
    refine ⟨hM_c, sM_c, ?_, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp [hM_c, Function.update_of_ne hi],
      by simp [hM_c], by simp [hM_c, bk], by simp [hM_c, bk], by rw [hbkc_eq]; exact hinv_c⟩
    rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [recv_fsTrans_find_eq, hmatch, recv_fsTrans_find_eq, hbkc_eq]; dsimp only; rw [hmatch]
    have hsc_raw : ((hM.book sIdx).getD {}).sCorr = false := hsc
    have hheal_f' : healedBy ctx.tL (2 + 1) t0 = false := hheal_f
    cases rec <;> (
      simp only [Option.isNone, Option.isSome, hheal_f', hsc_raw,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tblM hcs]
      simp [StateT.run_bind, StateT.run_modify, hM_c, bk])
  | true =>
    refine ⟨hM, tblM sIdx, ?_, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, hsc, rfl, rfl, by simpa [bk, hsc] using hinv_s⟩
    rw [Function.update_eq_self]

private theorem deliver_sim_fsRecv_multi_inr {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (c : Fig8C Pt)
    (r0 : Record (BMsg) (Fig8C Pt))
    (ssLoc : ℕ → BSS)
    (rsLoc : ℕ → BRS)
    (hM : MultiHS Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hp1 : phase1 = true → healedBy ctx.tL 3 t0 = true ∧ ((hM.book sIdx).getD {}).sCorr = false)
    (hinv_s : ActiveSessInv C ℓ encT idOf (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))
    (hheal_match : healedBy ctx.tL 3 t0 = true →
      ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) =
        some (r0.pos.idx, c.1, c.2)) :
    match (bFS).receive (rsLoc sIdx) c.1 c.2 with
    | none =>
      ∃ hM' sM' sL', (simulateQ (pImpl false) (((hkM false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblM) =
          pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true → (simulateQ (pImpl true) (((hkM true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblL) =
            pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true → ((hM'.book sIdx).getD {}).fsTrans = ((hM.book sIdx).getD {}).fsTrans) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      ∃ hM' sM' sL', (simulateQ (pImpl false) (((hkM false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true → (simulateQ (pImpl true) (((hkM true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblL) =
            pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true →
          ((hM'.book sIdx).getD {}).fsTrans = (((hM.book sIdx).getD {}).fsTrans).filter (·.1 != r0.pos.idx)) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) rsLoc' ((hM'.book sIdx).getD {}) sM' sL' := by
  rcases c with ⟨hdr, idxC, ctC⟩; dsimp only at hheal_match ⊢
  obtain ⟨hrt, hℓ'⟩ := hrt_and_len_check ℓ hℓ
  let bk := (hM.book sIdx).getD {}
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) with
  | some mEntry =>
    obtain ⟨p, hpub, hdeliv⟩ := activeSessInv_deliver C hD hrt ℓ hℓ' encT idOf hinv_s hdr (idxC, ctC) hmatch
    cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
    | none =>
      rw [hrecv] at hdeliv; obtain ⟨sM', sL', hstepM, hstepL_imp, hinv_s'⟩ := hdeliv
      refine ⟨hM, sM', sL', fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC (some r0) hM tblM mEntry p none sM' hmatch hpub hstepM,
        fun h1 => ⟨fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC (some r0) hM tblL mEntry p none sL' hmatch hpub (hstepL_imp (by rw [(hp1 h1).2]; rfl)), (hp1 h1).2⟩,
        ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s'⟩
    | some val =>
      rcases val with ⟨rsLoc', idxOut, pmOut⟩
      rw [hrecv] at hdeliv; obtain ⟨_, sM', sL', hstepM, hstepL_imp, hp_eq, hinv_s'⟩ := hdeliv
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      let bk' : FSMultiBook Pt (BCt) := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
      let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
      refine ⟨hM', sM', sL',
        by simpa [hpm, hM', bk', bk] using fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC (some r0) hM tblM mEntry p (some (idxOut, pmOut.2)) sM' hmatch hpub hstepM,
        fun h1 => ⟨by simpa [hpm, hM', bk', bk] using fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC (some r0) hM tblL mEntry p (some (idxOut, pmOut.2)) sL' hmatch hpub (hstepL_imp (by rw [(hp1 h1).2]; rfl)), by simp [hM', bk', bk, (hp1 h1).2]⟩,
        ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp [hM', Function.update_of_ne hi],
        by simp [hM', bk', bk], ?_, by simpa [hM', bk', bk] using hinv_s'⟩
      intro hh; have hmEq := hheal_match hh
      change bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = some (r0.pos.idx, hdr, (idxC, ctC)) at hmEq
      rw [hmatch] at hmEq; injection hmEq with hmEq'
      simp [hM', bk', bk, congrArg Prod.fst hmEq']
  | none =>
    have hheal_f : healedBy ctx.tL 3 t0 = false := by
      cases hh : healedBy ctx.tL 3 t0 with
      | false => rfl
      | true => have hm := hheal_match hh; change bk.fsTrans.find? _ = _ at hm; rw [hmatch] at hm; cases hm
    have hp1_imp : ∀ (Q : Prop), phase1 = true → Q := fun _ h1 => by have := (hp1 h1).1; rw [hheal_f] at this; cases this
    obtain ⟨hM_c, sM_c, hcs_eq, hc_eqs, hc_oth, hbkc_sc, hbkc_cnt, hbkc_tr, hinv_c⟩ :=
      fsRecv_inr_corrupt_red (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep) (tL := tL) (par := par)
        ctx P t0 sIdx hdr idxC ctC (some r0) ssLoc rsLoc hM tblM tblL hmatch hheal_f hinv_s
    let tblM_c := Function.update tblM sIdx sM_c
    have hmatch_c : ((hM_c.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none := by rw [hbkc_tr]; exact hmatch
    have hnc_c : (!(healedBy ctx.tL (2 + 1) t0) && !((hM_c.book sIdx).getD {}).sCorr) = false := by simp [hbkc_sc]
    cases hpub : lPubOf protoSignalCodec ctC with
    | none =>
      rw [lFS_receive_eq, hpub]
      exact ⟨hM_c, sM_c, tblL sIdx, hcs_eq.trans (fsRecv_inr_inject_none_run ctx P t0 sIdx hdr idxC ctC (some r0) hM_c tblM_c hmatch_c hnc_c hpub),
        hp1_imp _, hc_eqs, hc_oth, hbkc_cnt, (fun hh => by rw [hheal_f] at hh; cases hh), by rw [hbkc_sc]; exact hinv_c⟩
    | some p =>
      have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hinv_c hbkc_sc hdr (idxC, ctC) hmatch_c p hpub
      cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
      | none =>
        rw [hrecv] at hinj; obtain ⟨sM', hstep_inj, hinv_c'⟩ := hinj
        exact ⟨hM_c, sM', tblL sIdx,
          by simpa [tblM_c, Function.update_idem] using hcs_eq.trans (fsRecv_inr_inject_rej_run ctx P t0 sIdx hdr idxC ctC (some r0) hM_c tblM_c p sM' hmatch_c hnc_c hpub (by simpa [tblM_c] using hstep_inj)),
          hp1_imp _, hc_eqs, hc_oth, hbkc_cnt, (fun hh => by rw [hheal_f] at hh; cases hh), by rw [hbkc_sc]; exact hinv_c'⟩
      | some val =>
        rcases val with ⟨rsLoc', idxOut, pmOut⟩
        rw [hrecv] at hinj; obtain ⟨sM', hstep_inj, hp_eq, hinv_c'⟩ := hinj
        have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
        let bk' : FSMultiBook Pt (BCt) :=
          { (hM_c.book sIdx).getD {} with fsTrans := ((hM_c.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
        let hM' : MultiHS Pt := { hM_c with book := Function.update hM_c.book sIdx (some bk') }
        exact ⟨hM', sM', tblL sIdx,
          by simpa [hpm, tblM_c, Function.update_idem, hM', bk'] using hcs_eq.trans (fsRecv_inr_inject_acc_f_run ctx P t0 sIdx hdr idxC ctC (some r0) hM_c tblM_c p idxOut pmOut.2 sM' hmatch_c hnc_c hpub (by simpa [tblM_c] using hstep_inj)),
          hp1_imp _, hc_eqs, (fun i hi => by simp [hM', Function.update_of_ne hi, hc_oth i hi]),
          (by simp [hM', bk', hbkc_cnt]), (fun hh => by rw [hheal_f] at hh; cases hh),
          (by simpa [hM', bk', hbkc_sc] using hinv_c')⟩

private theorem deliverE_of_vRecv_loc (P : Party) (c : Fig8C Pt) (r0 : Record (BMsg) (Fig8C Pt))
    (esLoc : LocES Pt ℓ) (hLoc' : LocHS Pt)
    (hab : esLoc.abort = false) (hwin : esLoc.g.win = false) (hinT : esLoc.g.inTransit P.other c = some r0)
    (vOut : Option (LocVP Pt × ℕ × ℕ × (BMsg)))
    (hvR : simulateQ lImpl ((vRecv (hkL)
        esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) = pure (some vOut, hLoc')) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    simulateQ lImpl (((implEDFPaperBucketRaw (hkL)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
    match vOut with
    | none => pure (some .rejected, { esLoc with h := hLoc' })
    | some (stLoc', t', i', m') =>
      pure (some (.accepted t' i' (if esLoc.g.chall.contains r0.pos then none else some m')),
        { esLoc with g := esLoc.g.accept P stLoc' r0.pos, h := hLoc' }) := by
  intro qr
  simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    deliverE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, bucketAuthCfg, Bool.false_and, liftH_run_eq, bind_assoc, simulateQ_bind]
  cases vOut with
  | none => dsimp only; rw [hvR]; simp [StateT.run_pure]
  | some val => rcases val with ⟨st', t', i', m'⟩; dsimp only; rw [hvR]; simp [commitE, hkLocOpt, hooksSlotBucketOptAt, StateT.run_pure, StateT.run_modify]

private theorem deliverE_of_vRecv_multi {la : Bool} (P : Party) (c : Fig8C Pt)
    (r0 : Record (BMsg) (Fig8C Pt))
    (esM : MultiES Pt ℓ) (hM' : MultiHS Pt) (tblM tblM' : ℕ → SessHSt Pt ℓ)
    (hab : esM.abort = false) (hwin : esM.g.win = false) (hinM : esM.g.inTransit P.other c = some r0)
    (vOut : Option (MultiVP Pt × ℕ × ℕ × (BMsg)))
    (hvR : (simulateQ (pImpl la) ((vRecv (hkM la)
        esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun _ => false, tblM) =
      pure ((some vOut, hM'), (fun _ => false, tblM'))) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    (simulateQ (pImpl la) (((implEDFPaperBucketRaw (hkM la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
    match vOut with
    | none => pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tblM'))
    | some (stM', t', i', m') =>
      pure ((some (.accepted t' i' (if esM.g.chall.contains r0.pos then none else some m')),
        { esM with g := esM.g.accept P stM' r0.pos, h := hM' }), (fun _ => false, tblM')) := by
  intro qr
  simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    deliverE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinM, bucketAuthCfg, Bool.false_and, liftH_run_eq, bind_assoc, simulateQ_bind]
  cases vOut with
  | none => dsimp only; rw [hvR]; simp [StateT.run_pure]
  | some val => rcases val with ⟨st', t', i', m'⟩; dsimp only; rw [hvR]; simp [commitE, hkMultiOpt_commit, StateT.run_pure, StateT.run_modify]

private theorem step_deliver_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inl (.inl (.inl (.inr ⟨P, c⟩)))) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hmono : BSI phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
    cases phase1
    · exact hinv.mono_rem (Nat.le_succ rem)
    · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    have hinM : esM.g.inTransit P.other c = none := by unfold GameState.inTransit at hinT ⊢; rw [← hinv.gsync.trans_eq]; exact hinT
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_loc, hinv.win_false, hinT])
      (by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_M, hwinM, hinM])
      (fun _ => by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_M, hwinM, hinM])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | some r0 =>
    obtain ⟨hinM, hr0_mem, hr0_send, hr0_ct, hr0_ep, hP_recv, hP_ns, hpos1⟩ :=
      recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
    let t0 := c.1.1
    have hsLoc_id : (esLoc.g.st P).id.sendsIn t0 = false := by rw [(hinv.vp_id P).1]; exact hP_ns
    have hsM_id : (esM.g.st P).id.sendsIn t0 = false := by rw [(hinv.vp_id P).2]; exact hP_ns
    have htcur_loc : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).1
    have htcur_M : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).2
    have hrej (hL : simulateQ lImpl
          ((vRecv (hkL) esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) = pure (some none, esLoc.h))
        (hM : ∀ la tbl, (simulateQ (pImpl la)
          ((vRecv (hkM la) esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun _ => false, tbl) =
          pure ((some none, esM.h), (fun _ => false, tbl))) :=
      lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
        hinv.win_false hwinM hinv.win_false hwinM
        (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none hL)
        (deliverE_of_vRecv_multi P c r0 esM esM.h tblM tblM hinv.abort_M hwinM hinM none (hM false tblM))
        (fun _ => deliverE_of_vRecv_multi P c r0 esM esM.h tblL tblL hinv.abort_M hwinM hinM none (hM true tblL))
        (hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL hmono)
    by_cases ht_gt : esLoc.g.epoch P + 1 < t0
    · exact hrej (by simp [vRecv, t0, hsLoc_id, htcur_loc, ht_gt, StateT.run_pure])
        (fun _ _ => by simp [vRecv, t0, hsM_id, htcur_M, ht_gt, StateT.run_pure])
    · have ht0_le_ep1 : t0 ≤ esLoc.g.epoch P + 1 := Nat.le_of_not_lt ht_gt
      let mkS1Loc (γ_new : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ_new : BitVec 256)
          (rs : BRS) : LocVP Pt :=
        { esLoc.g.st P with tcur := max (esLoc.g.epoch P) t0, γ := γ_new, root := σ_new,
                            vR := Function.update (esLoc.g.st P).vR t0 (some rs) }
      let mkS1M (γ_new : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ_new : BitVec 256)
          (vr : BRS ⊕ ℕ) : MultiVP Pt :=
        { esM.g.st P with tcur := max (esLoc.g.epoch P) t0, γ := γ_new, root := σ_new,
                          vR := Function.update (esM.g.st P).vR t0 (some vr) }
      have hvR_stage : (simulateQ lImpl ((vRecv (hkL)
                esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) = pure (some none, esLoc.h) ∧
           ∀ la tbl, (simulateQ (pImpl la) ((vRecv (hkM la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              pure ((some none, esM.h), (fun (_ : ℕ) => false, tbl))) ∨
          (∃ γ_new σ_new rs, simulateQ lImpl ((vRecv (hkL)
                esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) =
              pure (some (((bFS).receive rs c.1 c.2).map
                (fun o => ({ mkS1Loc γ_new σ_new rs with
                  vR := Function.update (mkS1Loc γ_new σ_new rs).vR t0 (some o.1) }, t0, o.2.1, o.2.2))), esLoc.h) ∧
            ∀ la tbl, (simulateQ (pImpl la) ((vRecv (hkM la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              pure ((some (((bFS).receive rs c.1 c.2).map
                (fun o => ({ mkS1M γ_new σ_new (.inl rs) with
                  vR := Function.update (mkS1M γ_new σ_new (.inl rs)).vR t0 (some (.inl o.1)) }, t0, o.2.1, o.2.2))),
                esM.h), (fun (_ : ℕ) => false, tbl))) ∨
          (∃ γ_new σ_new j, !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
            !(tL.isSome && (t0 == healEpoch tL)) = true ∧ j < (esM.h.sessions t0).length ∧
            (healedBy esLoc.g.tL 3 t0 = true →
              (t0 = 0 ∧ q * (t0 - healEpoch tL) + j = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
              (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some (q * (t0 - healEpoch tL) + j)))) ∧
            (esLoc.g.epoch (Party.receiverOf t0) < t0 ∨
              (esM.g.st (Party.receiverOf t0)).vR t0 = some (.inr (q * (t0 - healEpoch tL) + j))) ∧
            simulateQ lImpl ((vRecv (hkL) esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) =
              pure (some (((bFS).receive (rsLoc (q * (t0 - healEpoch tL) + j)) c.1 c.2).map
                (fun o => ({ mkS1Loc γ_new σ_new (rsLoc (q * (t0 - healEpoch tL) + j)) with
                  vR := Function.update (mkS1Loc γ_new σ_new (rsLoc (q * (t0 - healEpoch tL) + j))).vR
                    t0 (some o.1) }, t0, o.2.1, o.2.2))), esLoc.h) ∧
            ∀ la tbl, (simulateQ (pImpl la) ((vRecv (hkM la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              ((simulateQ (pImpl la) (((hkM la).fsRecv
                  esM.g P t0 (.inr (q * (t0 - healEpoch tL) + j)) c.1 c.2 (some r0)).run esM.h)).run
                (fun (_ : ℕ) => false, tbl) >>= fun p =>
                pure ((p.1.1.map (Option.map (fun o =>
                  ({ mkS1M γ_new σ_new (.inr (q * (t0 - healEpoch tL) + j)) with
                    vR := Function.update (mkS1M γ_new σ_new (.inr (q * (t0 - healEpoch tL) + j))).vR
                      t0 (some o.1) }, t0, o.2.1, o.2.2))), p.1.2), p.2))) := by
        have hγ_sync : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp_γ_eq P).symm
        have hroot_sync : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp_root_eq P).symm
        by_cases ht_new : t0 = esLoc.g.epoch P + 1
        · have ht1 : 1 ≤ t0 := by omega
          have hep_max : max (esLoc.g.epoch P) t0 = t0 := Nat.max_eq_right (by omega)
          obtain ⟨Tc, hc1, σc, kMulti, optIdx, hcacheM⟩ := hpos1 ht1
          have hc12 : c.1.2 = some Tc := by rw [hc1]
          rcases hinv.cache_sync t0 with ⟨_, hcn⟩ | ⟨Tc', σc', kVal, _, hcLoc, hcM⟩ |
              ⟨Tc', σc', kMulti', j, _, hj_len, hcap, hbk_gen, htH_ne, hcLoc, hcM⟩
          · rw [hcn] at hcacheM; cases hcacheM
          · rw [hcacheM] at hcM; simp only [Option.some.injEq, Prod.mk.injEq] at hcM; rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
            right; left
            refine ⟨((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, σc,
              (bFS).initReceiver kMulti, ?_, fun la tbl => ?_⟩
            · dsimp only [vRecv, mkS1Loc]; simp only [t0] at hsLoc_id ht_gt ht_new hep_max ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti esLoc.h hcLoc]
              simp only [hep_max, pure_bind, simulateQ_pure, Function.update_self, hkLocOpt, hooksSlotBucketOptAt]
              cases ((bFS).receive ((bFS).initReceiver kMulti) c.1 c.2) <;> simp [StateT.run_pure]
            · dsimp only [vRecv, mkS1M]; simp only [t0] at hsM_id ht_gt ht_new hep_max ⊢
              simp only [hsM_id, htcur_M, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, hγ_sync, hroot_sync, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_multi esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti none esM.h tbl hcacheM]
              simp only [hep_max, pure_bind, StateT.run_bind, simulateQ_bind, Function.update_self]
              rw [recv_sim_fsRecv_multi_inl esM.g P c.1.1 ((bFS).initReceiver kMulti) c.1 c.2 (some r0) esM.h tbl]
              cases ((bFS).receive ((bFS).initReceiver kMulti) c.1 c.2) <;> simp [StateT.run_pure]
          · rw [hcacheM] at hcM; simp only [Option.some.injEq, Prod.mk.injEq] at hcM; rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
            let sIdx := q * (t0 - healEpoch tL) + j
            have hep_recv_lt : esLoc.g.epoch (Party.receiverOf t0) < t0 := by rw [← hP_recv]; omega
            have hrs_init : (bFS).initReceiver (ks sIdx) = rsLoc sIdx :=
              (hinv.rs_fresh t0 j ht1 (healEpoch_le_of_gen4 hbk_gen) (hinv.j_lt_q hj_len) hep_recv_lt).symm
            right; right
            refine ⟨((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, σc, j, hcap, hbk_gen, htH_ne, hj_len,
              fun _ => Or.inr ⟨ht1, Tc, σc, kMulti, hcacheM⟩, Or.inl hep_recv_lt, ?_, fun la tbl => ?_⟩
            · dsimp only [vRecv, mkS1Loc]; simp only [t0, sIdx] at hsLoc_id ht_gt ht_new hep_max hrs_init hcLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc (ks (q * (c.1.1 - healEpoch tL) + j)) esLoc.h hcLoc, hrs_init]
              simp only [hep_max, pure_bind, simulateQ_pure, Function.update_self, hkLocOpt, hooksSlotBucketOptAt]
              cases ((bFS).receive (rsLoc (q * (c.1.1 - healEpoch tL) + j)) c.1 c.2) <;> simp [StateT.run_pure]
            · dsimp only [vRecv, mkS1M]; simp only [t0] at hsM_id ht_gt ht_new hep_max ⊢
              simp only [hsM_id, htcur_M, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, hγ_sync, hroot_sync, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_multi esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti (some (q * (c.1.1 - healEpoch tL) + j)) esM.h tbl hcacheM]
              simp only [hep_max, pure_bind, StateT.run_bind, simulateQ_bind, Function.update_self]
              congr 1; funext p; rcases p with ⟨⟨o1, _⟩, _⟩
              cases o1 with
              | none => simp [StateT.run_pure]
              | some o2 => cases o2 <;> simp [StateT.run_pure]
        · have hep_max : max (esLoc.g.epoch P) t0 = esLoc.g.epoch P := Nat.max_eq_left (by omega)
          rcases hinv.vR_sync P t0 with ⟨hvLoc_n, hvM_n⟩ | ⟨rs, hvLoc, hvM⟩ |
              ⟨j, _, hcap, hbk_gen, htH_ne, hj_len, hvLoc, hvM⟩
          · exact Or.inl ⟨by simp [vRecv, t0, htcur_loc, ht_new, hvLoc_n, StateT.run_pure],
                          fun _ _ => by simp [vRecv, t0, htcur_M, ht_new, hvM_n, StateT.run_pure]⟩
          · right; left; refine ⟨(esLoc.g.st P).γ, (esLoc.g.st P).root, rs, ?_, fun la tbl => ?_⟩
            · have hs1_eq : mkS1Loc (esLoc.g.st P).γ (esLoc.g.st P).root rs = esLoc.g.st P := by
                dsimp only [mkS1Loc]; rw [hep_max, ← htcur_loc, Function.update_eq_self_iff.mpr hvLoc.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsLoc_id ht_gt ht_new hvLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, hvLoc, hkLocOpt, hooksSlotBucketOptAt]
              cases ((bFS).receive rs c.1 c.2) <;> simp [StateT.run_pure]
            · have hs1_eq : mkS1M (esLoc.g.st P).γ (esLoc.g.st P).root (.inl rs) = esM.g.st P := by
                dsimp only [mkS1M]; rw [hep_max, ← htcur_M, ← hγ_sync, ← hroot_sync, Function.update_eq_self_iff.mpr hvM.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsM_id ht_gt ht_new hvM ⊢
              simp only [hsM_id, htcur_M, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, simulateQ_bind, hvM]
              rw [recv_sim_fsRecv_multi_inl esM.g P c.1.1 rs c.1 c.2 (some r0) esM.h tbl]
              cases ((bFS).receive rs c.1 c.2) <;> simp [StateT.run_pure]
          · let sIdx := q * (t0 - healEpoch tL) + j
            right; right
            refine ⟨(esLoc.g.st P).γ, (esLoc.g.st P).root, j, hcap, hbk_gen, htH_ne, hj_len,
              hinv.healed_vR_pin P t0 sIdx hvM, Or.inr (by rw [← hP_recv]; exact hvM), ?_, fun la tbl => ?_⟩
            · have hs1_eq : mkS1Loc (esLoc.g.st P).γ (esLoc.g.st P).root (rsLoc sIdx) = esLoc.g.st P := by
                dsimp only [mkS1Loc, sIdx]; rw [hep_max, ← htcur_loc, Function.update_eq_self_iff.mpr hvLoc.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsLoc_id ht_gt ht_new hvLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, hvLoc, hkLocOpt, hooksSlotBucketOptAt]
              cases ((bFS).receive (rsLoc (q * (c.1.1 - healEpoch tL) + j)) c.1 c.2) <;> simp [StateT.run_pure]
            · have hs1_eq : mkS1M (esLoc.g.st P).γ (esLoc.g.st P).root (.inr sIdx) = esM.g.st P := by
                dsimp only [mkS1M, sIdx]; rw [hep_max, ← htcur_M, ← hγ_sync, ← hroot_sync, Function.update_eq_self_iff.mpr hvM.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsM_id ht_gt ht_new hvM ⊢
              simp only [hsM_id, htcur_M, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, simulateQ_bind, hvM]
              congr 1; funext p; rcases p with ⟨⟨o1, _⟩, _⟩
              cases o1 with
              | none => simp [StateT.run_pure]
              | some o2 => cases o2 <;> simp [StateT.run_pure]
      rcases hvR_stage with ⟨hvLoc, hvM⟩ | ⟨γ_new, σ_new, rs, hvLoc, hvM⟩ |
          ⟨γ_new, σ_new, j, hcap, hbk_gen, htH_ne, hj_len, hpin_t0, hro_pre, hvLoc, hvM⟩
      · exact hrej hvLoc hvM
      · dsimp only at hvLoc hvM
        cases hrecv : (bFS).receive rs c.1 c.2 with
        | none =>
          rw [hrecv] at hvLoc; dsimp only [Option.map] at hvLoc
          exact hrej hvLoc (fun la tbl => by have h := hvM la tbl; rw [hrecv] at h; exact h)
        | some val =>
          rcases val with ⟨rs', idxOut, pmOut⟩
          rw [hrecv] at hvLoc; dsimp only [mkS1Loc] at hvLoc; simp only [Option.map, Function.update_idem] at hvLoc
          have hvM' (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := by
            have h := hvM la tbl; rw [hrecv] at h; dsimp only [mkS1M] at h; simpa only [Option.map, Function.update_idem] using h
          let ep' := max (esLoc.g.epoch P) t0
          let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esLoc.g.st P).vR t0 (some rs') }
          let stM' : MultiVP Pt := { esM.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esM.g.st P).vR t0 (some (.inl rs')) }
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' r0.pos }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' r0.pos }
          have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := by
            have h := deliverE_of_vRecv_multi P c r0 esM esM.h tbl tbl hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut)) (hvM' la tbl)
            rw [← hinv.gsync.chall_eq] at h; exact h
          refine lePhase_of_pure_step qr r (some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)))
            esLoc esLoc' esM esM' esL tblM tblM tblL tblL hesL_eq hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT (some (stLoc', t0, idxOut, pmOut)) hvLoc)
            (hstepM false tblM) (fun _ => hstepM true tblL) ?_
          have hinv' := (hinv.mono_rem (Nat.le_succ rem)).accept_inl (stLoc' := stLoc') (stM' := stM') P r0.pos
            (by rw [hr0_ep]; exact hP_recv) (by rw [hr0_ep]; have := hinv.epoch_bound P; omega)
            ⟨(hinv.vp_id P).1, (hinv.vp_id P).2⟩ ⟨by rw [hr0_ep], by rw [hr0_ep]⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
            ⟨by dsimp only [stLoc', t0]; rw [hr0_ep, Function.update_self],
             by dsimp only [stM', t0]; rw [hr0_ep, Function.update_self]⟩
            (fun τ hτ => ⟨by dsimp only [stLoc', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)],
                          by dsimp only [stM', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)]⟩)
          exact hIH _ ssLoc rsLoc esLoc' esM' _ tblM tblL hinv'
      · dsimp only at hvLoc hvM
        let sIdx := q * (t0 - healEpoch tL) + j
        have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk_gen
        have hj_q : j < q := hinv.j_lt_q hj_len
        have hheal_match : healedBy esM.g.tL 3 t0 = true →
            ((esM.h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (r0.pos.idx, c.1, c.2) := by
          intro hhM
          have hh : healedBy esLoc.g.tL 3 t0 = true := by rwa [hinv.gsync.tL_eq]
          rw [hinv.healed_book_trans t0 sIdx hh hro_pre (hpin_t0 hh)]
          have hP_oth : P.other = Party.senderOf c.1.1 := by rw [← hr0_send, (hinv.trans_meta r0 hr0_mem).2.1, hr0_ep]
          have hff := find_filter_map_trans esLoc.g.trans c.1.1 P.other c
            (fun r' hr' => ⟨(hinv.trans_meta r' hr').1, (hinv.trans_meta r' hr').2.1⟩) hP_oth rfl
          dsimp only [t0]; rw [hff]
          have hpred : (fun rec : Record (BMsg) (Fig8C Pt) =>
              rec.pos.sender == P.other && rec.ct == c) =
              (fun rec => rec.pos.sender == P.other && decide (rec.ct = c)) := by
            funext rec; congr 1
            have hct_iff : (rec.ct == c) = true ↔ rec.ct = c := by
              change (rec.ct.1 == c.1 && rec.ct.2 == c.2) = true ↔ _
              rw [Bool.and_eq_true, hdr_beq_iff_local, ct_beq_iff_local]; simp [Prod.ext_iff]
            exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hct_iff)
          rw [hpred]
          change (esLoc.g.inTransit P.other c).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) = _
          rw [hinT, Option.map_some, hr0_ct]
        have hp1_heal : phase1 = true → healedBy esM.g.tL 3 t0 = true ∧ ((esM.h.book sIdx).getD {}).sCorr = false := fun h1 =>
          ⟨by rw [← hinv.gsync.tL_eq]; exact healedBy_of_inStage2BucketGen_phase1 (hinv.phase1_props h1).1 hbk_gen,
           (hinv.phase1_props h1).2.2 sIdx⟩
        have hsim_inr := deliver_sim_fsRecv_multi_inr (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep) (tL := tL) (par := par)
          hD hℓ esM.g P t0 sIdx c r0 ssLoc rsLoc esM.h tblM tblL hp1_heal (hinv.sess_inv sIdx) hheal_match
        cases hrecv : (bFS).receive (rsLoc sIdx) c.1 c.2 with
        | none =>
          rw [hrecv] at hvLoc hsim_inr; dsimp only [Option.map] at hvLoc
          obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM', hoth, hcnt, hheal_tr, hinv_s'⟩ := hsim_inr
          let esM' : MultiES Pt ℓ := { esM with h := hM' }
          have hvM_f := by have h := hvM false tblM; rw [hfsM] at h; simpa only [pure_bind, Option.map] using h
          have hstepL : phase1 = true → (simulateQ (pImpl true)
              (((implEDFPaperBucketRaw (hkM true)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
              pure ((some .rejected, esM'), (fun _ => false, Function.update tblL sIdx sL')) := fun h1 => by
            have hv := hvM true tblL; rw [(hfsL_imp h1).1] at hv
            exact deliverE_of_vRecv_multi P c r0 esM hM' tblL (Function.update tblL sIdx sL') hinv.abort_M hwinM hinM none
              (by simpa only [pure_bind, Option.map] using hv)
          refine lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM' esL tblM (Function.update tblM sIdx sM')
            tblL (Function.update tblL sIdx sL') hesL_eq hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none hvLoc)
            (deliverE_of_vRecv_multi P c r0 esM hM' tblM (Function.update tblM sIdx sM') hinv.abort_M hwinM hinM none hvM_f)
            hstepL ?_
          exact hIH (some .rejected) ssLoc rsLoc esLoc esM' _ _ _
            ((hinv.mono_rem (Nat.le_succ rem)).reject_book_update sIdx hhM' hoth
              (fun h1 => (hfsL_imp h1).2) hcnt hinv_s'
              (fun t1 j1 _ htH1 hj1_lt hep1_lt _ heq => by
                obtain ⟨rfl, _⟩ := bucketSlot_inj htH1 htH_le hj1_lt hj_q heq
                obtain ⟨_, hs_of, hle, _, _⟩ := hinv.trans_meta r0 hr0_mem
                rw [hr0_ep] at hs_of hle; rw [← hs_of] at hep1_lt; omega)
              (fun τ hh hp => by
                rcases eq_or_ne τ t0 with rfl | hne
                · exact hheal_tr (by rw [← hinv.gsync.tL_eq]; exact hh)
                · exact False.elim (hinv.pin_slot_ne htH_le hj_q hne hp rfl)))
        | some val =>
          rcases val with ⟨rsLoc_new, idxOut, pmOut⟩
          rw [hrecv] at hvLoc hsim_inr; dsimp only [mkS1Loc] at hvLoc; simp only [Option.map, Function.update_idem] at hvLoc
          obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM', hoth, hcnt, hheal_tr, hinv_s'⟩ := hsim_inr
          let ep' := max (esLoc.g.epoch P) t0
          let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esLoc.g.st P).vR t0 (some rsLoc_new) }
          let stM' : MultiVP Pt := { esM.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esM.g.st P).vR t0 (some (.inr sIdx)) }
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' r0.pos }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' r0.pos, h := hM' }
          have hvM_f := by have h := hvM false tblM; rw [hfsM] at h; dsimp only [mkS1M] at h; simpa only [pure_bind, Option.map, Function.update_idem] using h
          have hstepM_f := deliverE_of_vRecv_multi P c r0 esM hM' tblM (Function.update tblM sIdx sM') hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut)) hvM_f
          rw [← hinv.gsync.chall_eq] at hstepM_f
          have hstepL : phase1 = true → (simulateQ (pImpl true)
              (((implEDFPaperBucketRaw (hkM true)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
              pure ((some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)), esM'),
                (fun _ => false, Function.update tblL sIdx sL')) := fun h1 => by
            have hv := hvM true tblL; rw [(hfsL_imp h1).1] at hv; dsimp only [mkS1M] at hv
            have h := deliverE_of_vRecv_multi P c r0 esM hM' tblL (Function.update tblL sIdx sL') hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut))
              (by simpa only [pure_bind, Option.map, Function.update_idem] using hv)
            rwa [← hinv.gsync.chall_eq] at h
          refine lePhase_of_pure_step qr r (some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)))
            esLoc esLoc' esM esM' esL tblM (Function.update tblM sIdx sM') tblL (Function.update tblL sIdx sL') hesL_eq
            hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT (some (stLoc', t0, idxOut, pmOut)) hvLoc)
            hstepM_f hstepL ?_
          obtain ⟨_, hr0_send_of, hr0_le_ep, _, _⟩ := hinv.trans_meta r0 hr0_mem
          have hinv' := (hinv.mono_rem (Nat.le_succ rem)).accept_inr (stLoc' := stLoc') (stM' := stM') P r0.pos j
            (by rw [hr0_ep]; exact hP_recv) (by rw [hr0_ep]; have := hinv.epoch_bound P; omega)
            (by rw [hr0_ep]; exact hcap) (by rw [hr0_ep]; exact hbk_gen) (by rw [hr0_ep]; exact htH_ne)
            (by rw [hr0_ep]; exact hj_len)
            ⟨(hinv.vp_id P).1, (hinv.vp_id P).2⟩ ⟨by rw [hr0_ep], by rw [hr0_ep]⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
            ⟨by dsimp only [stLoc', t0]; rw [hr0_ep, Function.update_self],
             by dsimp only [stM', t0, sIdx]; rw [hr0_ep, Function.update_self]⟩
            (fun τ hτ => ⟨by dsimp only [stLoc', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)],
                          by dsimp only [stM', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)]⟩)
            hhM' (by rw [hr0_ep]; exact hoth) (fun h1 => by rw [hr0_ep]; exact (hfsL_imp h1).2)
            (by rw [hr0_ep]; exact hinv_s')
            (fun hh => by
              rw [hr0_ep] at hh ⊢
              have hsend : ∀ r ∈ esLoc.g.trans, r.pos.epoch = r0.pos.epoch → r.pos.sender = r0.pos.sender := fun r hr heq => by
                rw [(hinv.trans_meta r hr).2.1, hr0_send_of, heq]
              have htr_eq := filter_map_delete_pos esLoc.g.trans r0.pos r0.pos.epoch rfl hsend
              rw [hr0_ep] at htr_eq
              refine ⟨by rw [← hr0_ep] at *; rw [← hr0_send_of]; exact hr0_le_ep, hpin_t0 hh, hcnt, ?_⟩
              rw [hheal_tr (by rw [← hinv.gsync.tL_eq]; exact hh),
                  hinv.healed_book_trans c.1.1 sIdx hh hro_pre (hpin_t0 hh)]
              simpa only [GameState.accept, GameState.delete] using htr_eq.symm)
          exact hIH _ ssLoc (Function.update rsLoc sIdx rsLoc_new) esLoc' esM' _ _ _ (by simpa only [hr0_ep, t0, sIdx] using hinv')

end PerKeyDeliver

section PerKeyInject

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "BSI" => BucketSimInv C ℓ encT idOf q qep tL par ks
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "rLoc" => runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "rMul" => runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par
local notation "hkL" => hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks
local notation "hkM" => hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par

private abbrev runMultiContSt (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es : MultiES Pt ℓ) (we : Option ℕ) (st : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
    let (_, es', we') ← (simulateQ (implEDFPaperBucketMode
      (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrFSMultiDFBucket) oa).run (es, we)
    return if la then es'.h.lfWin else authOutBucket 3 tL (es', we')).run st

local notation "rMulSt" => runMultiContSt mode C Dh encPt encT idOf ℓ q qep tL par

private theorem inj_tH_check_false_of_gen4 {t0 : ℕ} (h : inStage2BucketGen 4 tL par t0 = true) :
    (tL.isSome && (t0 == healEpoch tL)) = false := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at h
  cases tL with
  | none => simp
  | some l =>
    simp only [Option.isSome_some, Bool.true_and, beq_eq_false_iff_ne, healEpoch]
    simp only [decide_eq_true_eq] at h; omega

private theorem inj_calcWinEp_sync {esLoc : LocES Pt ℓ} {esM : MultiES Pt ℓ}
    {ssLoc rsLoc esL tblM tblL} {phase1 : Bool}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (gMain : Bool) (qr : (Fig8SpecDF Pt ℓ).Domain) (w : Bool) :
    calcWinEp gMain (isHonestHdrSlotBucket esLoc.h) (fun P => (esLoc.g.st P).tcur) qr w =
      calcWinEp gMain (isHonestHdrFSMultiDFBucket esM.h) (fun P => (esM.g.st P).tcur) qr w := by
  rw [funext (isHonestHdr_eq_of_cache_sync hinv.cache_sync),
      funext fun P => (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm]

private theorem inj_healed_win_zero {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI false rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {tWin : ℕ} (hheal : healedBy esLoc.g.tL 3 tWin = true)
    {we : Option ℕ} (hwe : we = none ∨ we = some tWin)
    {α : Type} (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α) (cM : ProbComp Bool) :
    LeOne (rLoc oa { esLoc with g := { esLoc.g with win := true } } we) cM := by
  refine exit_cLoc_zero_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks oa _ we cM (by simp) ?_
  rcases hwe with rfl | rfl
  · rfl
  · have hpl := hinv.phase2_props rfl; unfold postLeak at hpl
    cases htL : esLoc.g.tL with
    | none => rw [htL] at hpl; cases hpl
    | some cur =>
      rw [htL] at hpl hheal; simp only [healedBy, decide_eq_true_eq] at hheal
      have hlt : cur < tWin := by omega
      have hno : authLosingConditionsAvoided 3 tL tWin { esLoc.g with win := true } = false :=
        authLosing_false_of_leak_lt_tWin (hinv.tL_mem_leaks cur htL) hpl hlt
      simp [authOutBucket, authOut, hno]

private theorem inj_new_recv_sess {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI true (rem + 1) ssLoc rsLoc esLoc esM esM tblM tblL)
    {t0 : ℕ} {ik : Pt} (kMulti : BitVec 256)
    (ht1 : 1 ≤ t0) (hcap : !(qep + 1 < t0) = true) (hgen : inStage2BucketGen 4 tL par t0 = true)
    (htH_f : !(tL.isSome && (t0 == healEpoch tL)) = true) (hnotmem : ik ∉ esM.h.sessions t0) :
    let sIdx := q * (t0 - healEpoch tL) + (esM.h.sessions t0).length
    let hLoc' : LocHS Pt :=
      { esLoc.h with
        fTable := Function.update esLoc.h.fTable t0 ((ik, ks sIdx) :: esLoc.h.fTable t0)
        sessions := Function.update esLoc.h.sessions t0 (esLoc.h.sessions t0 ++ [ik]) }
    let hM' : MultiHS Pt :=
      { esM.h with
        fTable := Function.update esM.h.fTable t0 ((ik, kMulti) :: esM.h.fTable t0)
        sessions := Function.update esM.h.sessions t0 (esM.h.sessions t0 ++ [ik]) }
    BSI true rem ssLoc rsLoc
      { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM tblL := by
  intro sIdx hLoc' hM'
  exact
    { gsync := hinv.gsync, abort_loc := hinv.abort_loc, abort_M := hinv.abort_M
      win_false := hinv.win_false, lfWin_M := hinv.lfWin_M
      comp_unhealed := hinv.comp_unhealed, tL_mem_leaks := hinv.tL_mem_leaks
      phase1_props := fun _ => ⟨(hinv.phase1_props rfl).1, rfl, (hinv.phase1_props rfl).2.2⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := funext fun τ => by by_cases hτ : τ = t0 <;> simp [hLoc', hM', hτ, hinv.sess_eq]
      sess_nodup := fun τ => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hM'] using List.Nodup.append (hinv.sess_nodup t0) (List.nodup_singleton ik) (by simp [hnotmem])
        · simp [hM', hτ, hinv.sess_nodup τ]
      sess_zero_le := by simpa [hM', Function.update_of_ne (show (0 : ℕ) ≠ t0 by omega)] using hinv.sess_zero_le
      sess_pos_bound := fun τ hτ1 => by
        by_cases hτ : τ = t0
        · subst τ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; have := hinv.sess_pos_bound t0 ht1; omega
        · simp only [hM', Function.update_of_ne hτ]; have := hinv.sess_pos_bound τ hτ1; omega
      sess_epoch_ok := fun τ hne => by
        by_cases hτ : τ = t0
        · subst τ; exact ⟨hcap, hgen, htH_f⟩
        · simp only [hM', Function.update_of_ne hτ] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik' => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hM'] using lookup_cons_fTable_M_iff _ _ ik kMulti (hinv.fTable_M_iff t0) ik'
        · simp [hM', hτ, hinv.fTable_M_iff τ ik']
      fTable_loc_eq := fun τ ik' => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hLoc', hM', sIdx] using lookup_cons_fTable_loc_eq _ _ ik _ ks hnotmem (hinv.fTable_loc_eq t0) ik'
        · simp [hLoc', hM', hτ, hinv.fTable_loc_eq τ ik']
      cache_sync := fun τ => by
        rcases hinv.cache_sync τ with h0 | h1 | ⟨Tc, σc, kM0, j, ht, hj, hc1, hc2, hc3, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨Tc, σc, kM0, j, ht, ?_, hc1, hc2, hc3, h1, h2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      vp_id := hinv.vp_id, vp_tcur_eq := hinv.vp_tcur_eq, vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq, vp_cka_eq := hinv.vp_cka_eq, vp_cka_cache := hinv.vp_cka_cache
      epoch_bound := fun Q => by dsimp only; have := hinv.epoch_bound Q; omega
      vS_sync := fun Q => by
        rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j, hle, hs, hp, hc1, hc2, hc3, hj, hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨τ, j, hle, hs, hp, hc1, hc2, hc3, ?_, hv1, hv2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      vR_dom := hinv.vR_dom
      vR_sync := fun Q τ => by
        rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j, hp, hc1, hc2, hc3, hj, hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨j, hp, hc1, hc2, hc3, ?_, hv1, hv2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      sess_inv := hinv.sess_inv, ss_fresh := hinv.ss_fresh, rs_fresh := hinv.rs_fresh
      book_fresh_before_send := hinv.book_fresh_before_send, trans_meta := hinv.trans_meta
      cache_empty_gt := hinv.cache_empty_gt, healed_sender_pin := hinv.healed_sender_pin
      healed_vR_pin := hinv.healed_vR_pin, healed_book_trans := hinv.healed_book_trans }

/-- Pure post-processing applied to the output of `vRecv` by both `injectE` and `deliverForgeE`. -/
private def injPostVRecv {T M E Γv Sv SSv RSv HS : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (badCond : ℕ → Bool) (cfg : Config M) (P : Party)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) × HS) :
    Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
  match p.1 with
  | none => (none, { es with h := p.2, abort := true })
  | some none => (some .rejected, { es with h := p.2 })
  | some (some (st', t', i', m')) =>
    if badCond t' then (some .rejected, { es with h := p.2 })
    else
      let pos : Pos := ⟨P.other, t', i'⟩
      if es.g.trivial 3 pos then
        (some (.accepted t' i' (some m')), { es with g := es.g.accept P st' pos, h := p.2 })
      else if cfg.injectFull t' then
        (some .rejected, { es with g := { es.g with win := true }, h := p.2 })
      else (some .rejected, { es with h := p.2 })

private theorem injectE_raw_after_guards {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (habort : es.abort = false) (hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 3)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run es =
      ((vRecv hk es.g P (es.g.st P) c none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t')) cfg P es p)) := by
  change (injectE hk 3 qep cfg ⟨P, c⟩).run es = _
  unfold injectE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, bind_assoc]
  congr 1; funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases hgt : qep + 1 < t'
    · simp [hgt, StateT.run_pure, habort]
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]

private theorem deliverForgeE_raw_after_guards {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c c' : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (r_rec : Record M (Header T × E)) (habort : es.abort = false) (hwin : es.g.win = false)
    (hinT : es.g.inTransit P.other c = some r_rec)
    (hg2 : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_rec.pos || (c.1 != c'.1)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inr ⟨P, c, c'⟩))).run es =
      ((vRecv hk es.g P (es.g.st P) c' none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) cfg P es p)) := by
  change (deliverForgeE hk 3 qep cfg ⟨P, c, c'⟩).run es = _
  unfold deliverForgeE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, hg2, liftH_run_eq, bind_assoc]
  congr 1; funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases h1 : qep + 1 < t'
    · simp [h1, StateT.run_pure, habort]
    · by_cases h2 : t' = r_rec.pos.epoch
      · subst h2; simp only [h1, decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]
      · simp [h2, StateT.run_pure, habort]

private theorem inj_fsRecv_inr_step {phase1 : Bool} (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ)
      (BMsg) (BCt))
    (P : Party) (t0 sIdx : ℕ) (c : Fig8C Pt)
    (ssLoc : ℕ → BSS)
    (rsLoc : ℕ → BRS)
    (hM : MultiHS Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hp1 : phase1 = true → healedBy ctx.tL 3 t0 = true ∧ ((hM.book sIdx).getD {}).sCorr = false)
    (hinv_s : ActiveSessInv C ℓ encT idOf (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    (phase1 = true ∧ ∃ sL', (simulateQ (pImpl true) (((hkM true).fsRecv
          ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblL) =
        pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL'))) ∨
    match (bFS).receive (rsLoc sIdx) c.1 c.2 with
    | none =>
      ∃ hM' sM' sL', (simulateQ (pImpl false) (((hkM false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblM) =
          pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true → (simulateQ (pImpl true) (((hkM true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblL) =
            pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true → hM' = hM) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      (phase1 = false ∧ healedBy ctx.tL 3 t0 = true) ∨
      ∃ hM' sM' sL', (simulateQ (pImpl false) (((hkM false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = false →
          ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
            (ssLoc sIdx) rsLoc' ((hM'.book sIdx).getD {}) sM' sL') := by
  rcases c with ⟨hdr, idxC, ctC⟩; dsimp only
  obtain ⟨hrt, hℓ'⟩ := hrt_and_len_check ℓ hℓ
  let bk := (hM.book sIdx).getD {}
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) with
  | some mEntry =>
    right
    obtain ⟨p, hpub, hdeliv⟩ := activeSessInv_deliver C hD hrt ℓ hℓ' encT idOf hinv_s hdr (idxC, ctC) hmatch
    cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
    | none =>
      rw [hrecv] at hdeliv; obtain ⟨sM', sL', hstepM, hstepL_imp, hinv_s'⟩ := hdeliv
      exact ⟨hM, sM', sL', fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC none hM tblM mEntry p none sM' hmatch hpub hstepM,
        fun h1 => ⟨fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC none hM tblL mEntry p none sL' hmatch hpub (hstepL_imp (by rw [(hp1 h1).2]; rfl)), (hp1 h1).2⟩,
        ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s'⟩
    | some val =>
      rcases val with ⟨rsLoc', idxOut, pmOut⟩
      rw [hrecv] at hdeliv; obtain ⟨_, sM', sL', hstepM, _, hp_eq, hinv_s'⟩ := hdeliv
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      let bk' : FSMultiBook Pt (BCt) := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
      let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
      exact Or.inr ⟨hM', sM', sL',
        by simpa [hpm, hM', bk', bk] using fsRecv_inr_deliver_run ctx P t0 sIdx hdr idxC ctC none hM tblM mEntry p (some (idxOut, pmOut.2)) sM' hmatch hpub hstepM,
        ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _, by simp [hM', bk', bk], fun _ => by simpa [hM', bk', bk] using hinv_s'⟩
  | none =>
    cases hphase : phase1 with
    | true =>
      obtain ⟨hhealed, hsc_f⟩ := hp1 hphase
      have hnc : (!(healedBy ctx.tL (2 + 1) t0) && !bk.sCorr) = false := by
        change (!(healedBy ctx.tL 3 t0) && !bk.sCorr) = false; simp [hhealed]
      have hact1 : ActiveSessInv C ℓ encT idOf true (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk (tblM sIdx) (tblL sIdx) := by
        simpa [bk, hsc_f] using hinv_s
      cases hpub : lPubOf protoSignalCodec ctC with
      | none =>
        right; rw [lFS_receive_eq, hpub]
        exact ⟨hM, tblM sIdx, tblL sIdx,
          by simpa [Function.update_eq_self] using fsRecv_inr_inject_none_run ctx P t0 sIdx hdr idxC ctC none hM tblM hmatch hnc hpub,
          fun _ => ⟨by simpa [Function.update_eq_self] using fsRecv_inr_inject_none_run ctx P t0 sIdx hdr idxC ctC none hM tblL hmatch hnc hpub, hsc_f⟩,
          ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s⟩
      | some p =>
        rcases activeSessInv_inject_phase1 C ℓ encT idOf hact1 hdr (idxC, ctC) hmatch p hpub with
          ⟨msg, sL', _, hlt, hinjL⟩ | hres
        · left; refine ⟨rfl, sL', ?_⟩
          rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch]
          have hnc' : (!healedBy ctx.tL (2 + 1) t0 && !((hM.book sIdx).getD {}).sCorr) = false := hnc
          simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true, hnc', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_inject_some_run C ℓ encT idOf true sIdx hdr idxC ctC p hpub hM tblL hinjL]
          simp [Option.map, withPub, bk, hsc_f, hlt, StateT.run_pure, StateT.run_modify]
        · right
          cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            rw [hrecv] at hres; obtain ⟨sM', sL', hinjM, hinjL, hact'⟩ := hres
            exact ⟨hM, sM', sL', fsRecv_inr_inject_rej_run ctx P t0 sIdx hdr idxC ctC none hM tblM p sM' hmatch hnc hpub hinjM,
              fun _ => ⟨fsRecv_inr_inject_rej_run ctx P t0 sIdx hdr idxC ctC none hM tblL p sL' hmatch hnc hpub hinjL, hsc_f⟩,
              ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, by simpa [bk, hsc_f] using hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrecv] at hres; obtain ⟨sM', sL', hinjM, _, _, hp_eq, _⟩ := hres
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
            let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
            exact Or.inr ⟨hM', sM', sL',
              by simpa [hpm, hM', bk', bk] using fsRecv_inr_inject_acc_f_run ctx P t0 sIdx hdr idxC ctC none hM tblM p idxOut pmOut.2 sM' hmatch hnc hpub hinjM,
              ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _, by simp [hM', bk', bk],
              fun hh => by rw [hhealed] at hh; cases hh⟩
    | false =>
      right
      cases hheal : healedBy ctx.tL 3 t0 with
      | true =>
        have hnc : (!(healedBy ctx.tL (2 + 1) t0) && !bk.sCorr) = false := by
          change (!(healedBy ctx.tL 3 t0) && !bk.sCorr) = false; simp [hheal]
        cases hpub : lPubOf protoSignalCodec ctC with
        | none =>
          rw [lFS_receive_eq, hpub]
          exact ⟨hM, tblM sIdx, tblL sIdx,
            by simpa [Function.update_eq_self] using fsRecv_inr_inject_none_run ctx P t0 sIdx hdr idxC ctC none hM tblM hmatch hnc hpub,
            fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s⟩
        | some p =>
          cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            obtain ⟨sM', sL', hinjM, hact'⟩ : ∃ sM' sL',
                (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
                  (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
                  ((hdr, p), (idxC, ctC))).run (tblM sIdx) = pure (some .rejected, sM') ∧
                ActiveSessInv C ℓ encT idOf (!bk.sCorr) (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk sM' sL' := by
              cases hsc : bk.sCorr with
              | true =>
                have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [bk, hsc] using hinv_s) hsc hdr (idxC, ctC) hmatch p hpub
                rw [hrecv] at h2; obtain ⟨sM', hm, ha⟩ := h2; exact ⟨sM', tblL sIdx, hm, by simpa [hsc] using ha⟩
              | false =>
                have h1 := activeSessInv_inject_receive_none C ℓ encT idOf (by simpa [bk, hsc] using hinv_s) hdr (idxC, ctC) hmatch p hpub hrecv
                obtain ⟨sM', sL', hm, ha⟩ := h1; exact ⟨sM', sL', hm, by simpa [hsc] using ha⟩
            exact ⟨hM, sM', sL', fsRecv_inr_inject_rej_run ctx P t0 sIdx hdr idxC ctC none hM tblM p sM' hmatch hnc hpub hinjM,
              fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hact'⟩
          | some _ => exact Or.inl ⟨rfl, rfl⟩
      | false =>
        obtain ⟨hM_c, sM_c, hcs_eq, hc_eqs, hc_oth, hbkc_sc, hbkc_cnt, hbkc_tr, hinv_c⟩ :=
          fsRecv_inr_corrupt_red (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep) (tL := tL) (par := par)
            ctx P t0 sIdx hdr idxC ctC none ssLoc rsLoc hM tblM tblL hmatch hheal hinv_s
        let tblM_c := Function.update tblM sIdx sM_c
        have hmatch_c : ((hM_c.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none := by rw [hbkc_tr]; exact hmatch
        have hnc_c : (!(healedBy ctx.tL (2 + 1) t0) && !((hM_c.book sIdx).getD {}).sCorr) = false := by simp [hbkc_sc]
        cases hpub : lPubOf protoSignalCodec ctC with
        | none =>
          rw [lFS_receive_eq, hpub]
          exact ⟨hM_c, sM_c, tblL sIdx, hcs_eq.trans (fsRecv_inr_inject_none_run ctx P t0 sIdx hdr idxC ctC none hM_c tblM_c hmatch_c hnc_c hpub),
            fun hp => Bool.noConfusion hp, hc_eqs, hc_oth, hbkc_cnt, (fun hh => by cases hh), by rw [hbkc_sc]; exact hinv_c⟩
        | some p =>
          have h2 := activeSessInv_inject_phase2 C ℓ encT idOf hinv_c hbkc_sc hdr (idxC, ctC) hmatch_c p hpub
          cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            rw [hrecv] at h2; obtain ⟨sM', hinjM, hact'⟩ := h2
            exact ⟨hM_c, sM', tblL sIdx,
              by simpa [tblM_c, Function.update_idem] using hcs_eq.trans (fsRecv_inr_inject_rej_run ctx P t0 sIdx hdr idxC ctC none hM_c tblM_c p sM' hmatch_c hnc_c hpub (by simpa [tblM_c] using hinjM)),
              fun hp => Bool.noConfusion hp, hc_eqs, hc_oth, hbkc_cnt, (fun hh => by cases hh), by rw [hbkc_sc]; exact hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrecv] at h2; obtain ⟨sM', hinjM, hp_eq, hact'⟩ := h2
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            let bk' := { (hM_c.book sIdx).getD {} with fsTrans := ((hM_c.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
            let hM' : MultiHS Pt := { hM_c with book := Function.update hM_c.book sIdx (some bk') }
            exact Or.inr ⟨hM', sM', tblL sIdx,
              by simpa [hpm, tblM_c, Function.update_idem, hM', bk'] using hcs_eq.trans (fsRecv_inr_inject_acc_f_run ctx P t0 sIdx hdr idxC ctC none hM_c tblM_c p idxOut pmOut.2 sM' hmatch_c hnc_c hpub (by simpa [tblM_c] using hinjM)),
              hc_eqs, (fun i hi => by simp [hM', Function.update_of_ne hi, hc_oth i hi]),
              by simp [hM', bk', hbkc_cnt], fun _ => by simpa [hM', bk', hbkc_sc] using hact'⟩

/-- Unified post-`vRecv` continuation after `s₁` has been computed (with `.inl rs0` or `.inr sIdx` at `c.1.1`). -/
private theorem inj_finish_after_s1 {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult (BMsg)) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc1 esM1 esL0 tblM tblL} {rem1 : ℕ}
    (hinv1 : BSI phase1 rem1 ssLoc rsLoc esLoc1 esM1 (if phase1 then esM1 else esL0) tblM tblL)
    (hrem : rem ≤ rem1) (hep_P : esLoc1.g.epoch P + (rem + 1) ≤ q)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hP_recv : P = Party.receiverOf c.1.1) (ht0_le : c.1.1 ≤ esLoc1.g.epoch P + 1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1))
    (s₁Loc : LocVP Pt) (s₁M : MultiVP Pt)
    (hid : s₁Loc.id = P ∧ s₁M.id = P)
    (htcur : s₁Loc.tcur = max (esLoc1.g.epoch P) c.1.1 ∧ s₁M.tcur = max (esLoc1.g.epoch P) c.1.1)
    (hγ : s₁Loc.γ = s₁M.γ) (hroot : s₁Loc.root = s₁M.root)
    (hcka : s₁Loc.curCkaMsg = (esLoc1.g.st P).curCkaMsg ∧ s₁M.curCkaMsg = (esM1.g.st P).curCkaMsg)
    (hvS : s₁Loc.vS = (esLoc1.g.st P).vS ∧ s₁M.vS = (esM1.g.st P).vS)
    (hvR_ne : ∀ τ, τ ≠ c.1.1 → s₁Loc.vR τ = (esLoc1.g.st P).vR τ ∧ s₁M.vR τ = (esM1.g.st P).vR τ)
    (hvR_at : (∃ rs0, s₁Loc.vR c.1.1 = some rs0 ∧ s₁M.vR c.1.1 = some (.inl rs0)) ∨
      (∃ j, !(qep + 1 < c.1.1) = true ∧ inStage2BucketGen 4 tL par c.1.1 = true ∧
        !(tL.isSome && (c.1.1 == healEpoch tL)) = true ∧ j < (esM1.h.sessions c.1.1).length ∧
        s₁Loc.vR c.1.1 = some (rsLoc (q * (c.1.1 - healEpoch tL) + j)) ∧
        s₁M.vR c.1.1 = some (.inr (q * (c.1.1 - healEpoch tL) + j)))) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × (BMsg))) × LocHS Pt) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc1 p
      rLoc (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool) (p : (Option (Option (MultiVP Pt × ℕ × ℕ × (BMsg))) × MultiHS Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM1 p.1
      rMulSt la (r z.1) z.2 (weFn z.2.g.win) p.2
    let tailL := simulateQ lImpl ((match s₁Loc.vR c.1.1 with
        | none => pure (some none)
        | some v => do
          match ← (hkL).fsRecv esLoc1.g P c.1.1 v c.1 c.2 none with
          | none => pure none
          | some none => pure (some none)
          | some (some (v', i, m)) => pure (some (some ({ s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some v') }, c.1.1, i, m)))).run esLoc1.h)
    let tailM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := (simulateQ (pImpl la)
      ((match s₁M.vR c.1.1 with
        | none => pure (some none)
        | some v => do
          match ← (hkM la).fsRecv esM1.g P c.1.1 v c.1 c.2 none with
          | none => pure none
          | some none => pure (some none)
          | some (some (v', i, m)) => pure (some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some v') }, c.1.1, i, m)))).run esM1.h)).run (fun _ => false, tbl)
    LePhase phase1 (tailL >>= postL) (tailM false tblM >>= postM false) (tailM true tblL >>= postM true) := by
  intro postL postM tailL tailM
  have hwinM1 : esM1.g.win = false := by rw [← hinv1.gsync.win_eq]; exact hinv1.win_false
  have hL_fs : ∀ rs0, s₁Loc.vR c.1.1 = some rs0 →
      tailL = pure (match (bFS).receive rs0 c.1 c.2 with
        | none => some none
        | some (rs', i, m) => some (some ({ s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }, c.1.1, i, m)), esLoc1.h) := fun rs0 hv => by
    dsimp only [tailL]; rw [hv]
    simp only [hkLocOpt, hooksSlotBucketOptAt, pure_bind]
    cases (bFS).receive rs0 c.1 c.2 <;> simp [StateT.run_pure, simulateQ_pure]
  have hwin_eq_branch : ∀ (hM' : MultiHS Pt) (tblM' : ℕ → SessHSt Pt ℓ),
      let esLocW : LocES Pt ℓ := { esLoc1 with g := { esLoc1.g with win := true } }
      let esMW : MultiES Pt ℓ := { esM1 with g := { esM1.g with win := true }, h := hM' }
      LePhase phase1 (rLoc (r (some .rejected)) esLocW (weFn true))
        (rMul false (r (some .rejected)) esMW (weFn true) tblM')
        (tailM true tblL >>= postM true) := fun hM' tblM' =>
    lePhase_of_leOne (exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks
      (r (some .rejected)) _ _ (weFn true) tblM' (by simp) (hinv1.abort_M.trans hinv1.abort_loc.symm) rfl
      hinv1.gsync.leaks_eq.symm hinv1.gsync.corrs_eq.symm)
  rcases hvR_at with ⟨rs0, hvL, hvM⟩ | ⟨j, hcap, hbk, htH, hj_len, hvL, hvM⟩
  · have hM_fs : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        tailM la tbl = pure ((match (bFS).receive rs0 c.1 c.2 with
          | none => some none
          | some (rs', i, m) => some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inl rs')) }, c.1.1, i, m)), esM1.h), (fun _ => false, tbl)) := fun la tbl => by
      dsimp only [tailM]; rw [hvM]
      simp only [StateT.run_bind, simulateQ_bind]; rw [recv_sim_fsRecv_multi_inl]
      cases (bFS).receive rs0 c.1 c.2 <;> simp [Option.map, StateT.run_pure, simulateQ_pure]
    rw [hL_fs rs0 hvL, hM_fs false tblM, hM_fs true tblL]; simp only [pure_bind]
    cases hrecv : (bFS).receive rs0 c.1 c.2 with
    | none =>
      simp only [postL, postM, injPostVRecv, hinv1.win_false, hwinM1, hwe_f]
      have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
      cases phase1 <;> exact hIH_r
    | some val =>
      rcases val with ⟨rs', idxOut, pmOut⟩
      simp only [postL, postM, injPostVRecv]
      cases hbad : badCond c.1.1 with
      | true =>
        simp only [↓reduceIte, hinv1.win_false, hwinM1, hwe_f]
        have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
        cases phase1 <;> exact hIH_r
      | false =>
        let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
        have htriv_eq := hinv1.gsync.trivial_eq 3 pos
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases htrivL : esLoc1.g.trivial 3 pos with
        | true =>
          let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }
          let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inl rs')) }
          have hwL : ∀ st', (esLoc1.g.accept P st' pos).win = false := fun _ => hinv1.win_false
          have hwM : ∀ st', (esM1.g.accept P st' pos).win = false := fun _ => hwinM1
          simp only [pos, htrivL, ← htriv_eq, ↓reduceIte, hwL, hwM, hwe_f]
          have hacc := (hinv1.mono_rem hrem).accept_inl (stLoc' := stLoc') (stM' := stM') P pos hP_recv
            (by dsimp only [pos]; omega) hid htcur hγ hroot hcka hvS
            ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
            (fun τ hτ => ⟨(Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).1, (Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).2⟩)
          have hIH_a := hIH (some (.accepted c.1.1 idxOut (some pmOut))) ssLoc rsLoc _ _ _ tblM tblL hacc
          cases phase1 <;> exact hIH_a
        | false =>
          simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte]
          cases hinjF : (bucketAuthCfg (Msg := BMsg) 1 tL par).injectFull c.1.1 with
          | true =>
            simp only [↓reduceIte]
            exact lePhase_of_leOne (exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks
              (r (some .rejected)) _ _ (weFn true) tblM (by simp) (hinv1.abort_M.trans hinv1.abort_loc.symm) rfl
              hinv1.gsync.leaks_eq.symm hinv1.gsync.corrs_eq.symm)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hinv1.win_false, hwinM1, hwe_f]
            have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
            cases phase1 <;> exact hIH_r
  · let sIdx := q * (c.1.1 - healEpoch tL) + j
    have hp1_prop : phase1 = true → healedBy esM1.g.tL 3 c.1.1 = true ∧ ((esM1.h.book sIdx).getD {}).sCorr = false := fun hp1 =>
      ⟨by rw [← hinv1.gsync.tL_eq]; exact healedBy_of_inStage2BucketGen_phase1 (hinv1.phase1_props hp1).1 hbk,
       (hinv1.phase1_props hp1).2.2 sIdx⟩
    have hstep := inj_fsRecv_inr_step (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep)
      (tL := tL) (par := par) (ks := ks) (phase1 := phase1) hD hℓ esM1.g P c.1.1 sIdx c ssLoc rsLoc esM1.h tblM tblL hp1_prop (hinv1.sess_inv sIdx)
    rcases hstep with ⟨hp1_t, sL', hlf_run⟩ | hstep
    · subst hp1_t
      have htailL : tailM true tblL = pure ((none, { esM1.h with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL')) := by
        dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hlf_run]
        simp [StateT.run_pure, simulateQ_pure]
      rw [htailL]; simp only [pure_bind, postM, injPostVRecv, hwinM1, hwe_f]
      exact exit_lfWin_leAdd mode C Dh encPt encT idOf ℓ q qep tL par _ _ (r none) _ none _ rfl rfl
    · rw [hL_fs (rsLoc sIdx) hvL]
      cases hrecv : (bFS).receive (rsLoc sIdx) c.1 c.2 with
      | none =>
        rw [hrecv] at hstep
        obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM, hbk_ne, hcnt, hheal_eq, hact'⟩ := hstep
        have htailM_f : tailM false tblM = pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) := by
          dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hfsM]; simp [StateT.run_pure, simulateQ_pure]
        have hinv_rej := (hinv1.mono_rem hrem).reject_book_update sIdx hhM hbk_ne (fun hp1 => (hfsL_imp hp1).2) hcnt hact'
          (fun t1 j1 h1 h2 h3 h4 h5 heq => by
            by_cases hhe : healedBy esLoc1.g.tL 3 c.1.1 = true
            · rw [hheal_eq (by rw [← hinv1.gsync.tL_eq]; exact hhe), ← heq]; exact hinv1.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
            · have hne : t1 ≠ c.1.1 := fun h => hhe (h ▸ h5)
              exact False.elim (hne (bucketSlot_inj h2 (healEpoch_le_of_gen4 hbk) h3 (hinv1.j_lt_q hj_len) heq).1))
          (fun τ hhe hp => by
            by_cases hτ : τ = c.1.1
            · subst hτ; rw [hheal_eq (by rw [← hinv1.gsync.tL_eq]; exact hhe)]
            · exact False.elim (hinv1.pin_slot_ne (healEpoch_le_of_gen4 hbk) (hinv1.j_lt_q hj_len) hτ hp rfl))
        rw [htailM_f]; simp only [pure_bind, postL, postM, injPostVRecv, hinv1.win_false, hwinM1, hwe_f]
        cases hp : phase1 with
        | false =>
          subst hp; exact hIH (some .rejected) ssLoc rsLoc esLoc1 _ esL0 _ _ hinv_rej
        | true =>
          subst hp
          have htailM_t : tailM true tblL = pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) := by
            dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [(hfsL_imp rfl).1]; simp [StateT.run_pure, simulateQ_pure]
          rw [htailM_t]; simp only [pure_bind, hwinM1, hwe_f]
          have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 _ _ _ _ hinv_rej
          exact hIH_r
      | some val =>
        rcases val with ⟨rs', idxOut, pmOut⟩
        rw [hrecv] at hstep
        have hbad_f : badCond c.1.1 = false := by rw [hbad_iff]; simpa using hcap
        let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
        have hinjF : (bucketAuthCfg (Msg := BMsg) 1 tL par).injectFull c.1.1 = true := by
          simpa [bucketAuthCfg] using inStage2Bucket_of_gen4 hbk
        rcases hstep with ⟨hp1_f, hhealM⟩ | ⟨hM', sM', sL', hfsM, hhM, hbk_ne, hcnt, hact_unh⟩
        · subst hp1_f
          have hhealL : healedBy esLoc1.g.tL 3 c.1.1 = true := by rw [hinv1.gsync.tL_eq]; exact hhealM
          have htrivL : esLoc1.g.trivial 3 pos = false := trivial_eq_false_of_healed hinv1.comp_unhealed hhealL
          simp only [pure_bind, postL, injPostVRecv, hbad_f, pos, htrivL, hinjF, Bool.false_eq_true, ↓reduceIte]
          exact inj_healed_win_zero hinv1 hhealL hwe_t _ _
        · have htailM_f : tailM false tblM = pure ((some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inr sIdx)) }, c.1.1, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) := by
            dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hfsM]; simp [StateT.run_pure, simulateQ_pure]
          have htriv_eq := hinv1.gsync.trivial_eq 3 pos
          rw [htailM_f]; simp only [pure_bind, postL, postM, injPostVRecv, hbad_f, Bool.false_eq_true, ↓reduceIte]
          cases hheal : healedBy esLoc1.g.tL 3 c.1.1 with
          | true =>
            have htrivL : esLoc1.g.trivial 3 pos = false := trivial_eq_false_of_healed hinv1.comp_unhealed hheal
            simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte, hinjF]
            exact hwin_eq_branch hM' (Function.update tblM sIdx sM')
          | false =>
            have hp1_f : phase1 = false := by
              cases hp : phase1
              · rfl
              · have := (hp1_prop hp).1; rw [← hinv1.gsync.tL_eq, hheal] at this; cases this
            subst hp1_f
            cases htrivL : esLoc1.g.trivial 3 pos with
            | true =>
              let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }
              let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inr sIdx)) }
              have hwL : ∀ st', (esLoc1.g.accept P st' pos).win = false := fun _ => hinv1.win_false
              have hwM : ∀ st', (esM1.g.accept P st' pos).win = false := fun _ => hwinM1
              simp only [pos, htrivL, ← htriv_eq, ↓reduceIte, hwL, hwM, hwe_f]
              have hacc := (hinv1.mono_rem hrem).accept_inr (stLoc' := stLoc') (stM' := stM') P pos j hP_recv
                (by dsimp only [pos]; omega) hcap hbk htH hj_len hid htcur hγ hroot hcka hvS
                ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
                (fun τ hτ => ⟨(Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).1, (Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).2⟩)
                hhM hbk_ne (fun hp => Bool.noConfusion hp) (hact_unh (by rw [← hinv1.gsync.tL_eq]; exact hheal))
                (fun hh => by rw [hheal] at hh; cases hh)
              have hIH_a := hIH (some (.accepted c.1.1 idxOut (some pmOut))) ssLoc _ _ _ _ _ _ hacc
              exact hIH_a
            | false =>
              simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte, hinjF]
              exact hwin_eq_branch hM' (Function.update tblM sIdx sM')

/-- Unified `vRecv` coupling for both `injectE` and `deliverForgeE` across both `phase1 = false` and `phase1 = true`. -/
private theorem inj_vRecv_step {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult (BMsg)) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL0 tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM (if phase1 then esM else esL0) tblM tblL)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1)) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × (BMsg))) × LocHS Pt) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
      rLoc (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool) (p : (Option (Option (MultiVP Pt × ℕ × ℕ × (BMsg))) × MultiHS Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p.1
      rMulSt la (r z.1) z.2 (weFn z.2.g.win) p.2
    LePhase phase1 (simulateQ lImpl ((vRecv (hkL)
          esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
      ((simulateQ (pImpl false) ((vRecv (hkM false)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
      ((simulateQ (pImpl true) ((vRecv (hkM true)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
  intro postL postM
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hidL : (esLoc.g.st P).id = P := (hinv.vp_id P).1
  have hidM : (esM.g.st P).id = P := (hinv.vp_id P).2
  have htcurL : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).1
  have htcurM : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).2
  have hγ_eq : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp_γ_eq P).symm
  have hroot_eq : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp_root_eq P).symm
  have hep_P : esLoc.g.epoch P + (rem + 1) ≤ q := hinv.epoch_bound P
  have hpure_rej (hL : simulateQ lImpl ((vRecv (hkL)
          esLoc.g P (esLoc.g.st P) c none).run esLoc.h) = pure (some none, esLoc.h))
      (hM : ∀ la tbl, (simulateQ (pImpl la) ((vRecv (hkM la)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) = pure ((some none, esM.h), (fun _ => false, tbl))) :
      LePhase phase1 (simulateQ lImpl ((vRecv (hkL)
            esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
        ((simulateQ (pImpl false) ((vRecv (hkM false)
            esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
        ((simulateQ (pImpl true) ((vRecv (hkM true)
            esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
    rw [hL, hM false tblM, hM true tblL]; simp only [pure_bind, postL, postM, injPostVRecv, hinv.win_false, hwinM, hwe_f]
    have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL (hinv.mono_rem (Nat.le_succ rem))
    cases phase1 <;> exact hIH_r
  by_cases hbad_ep : (P.sendsIn c.1.1 || decide (esLoc.g.epoch P + 1 < c.1.1)) = true
  · refine hpure_rej ?_ fun la tbl => ?_
    · unfold vRecv; simp [hidL, htcurL, hbad_ep, StateT.run_pure]
    · unfold vRecv; simp [hidM, htcurM, hbad_ep, StateT.run_pure]
  · have hP_ns : P.sendsIn c.1.1 = false := by cases hs : P.sendsIn c.1.1 <;> simp [hs] at hbad_ep ⊢
    have hnot_gt : ¬ (esLoc.g.epoch P + 1 < c.1.1) := by
      have : decide (esLoc.g.epoch P + 1 < c.1.1) = false := by cases hd : decide (esLoc.g.epoch P + 1 < c.1.1) <;> simp [hd, hP_ns] at hbad_ep ⊢
      exact decide_eq_false_iff_not.mp this
    have hP_recv : P = Party.receiverOf c.1.1 := (not_sendsIn_iff_receiverOf P c.1.1).mp hP_ns
    have ht0_le : c.1.1 ≤ esLoc.g.epoch P + 1 := Nat.le_of_not_lt hnot_gt
    by_cases hnew : c.1.1 = esLoc.g.epoch P + 1
    · have ht1 : 1 ≤ c.1.1 := by omega
      have hmax : max (esLoc.g.epoch P) c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
      cases hc2 : c.1.2 with
      | none =>
        refine hpure_rej ?_ fun la tbl => ?_
        · unfold vRecv
          simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp [hnew, hc2, StateT.run_pure]
        · unfold vRecv
          simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp [hnew, hc2, StateT.run_pure]
      | some Tn =>
        have hvL_sr : simulateQ lImpl ((vRecv (hkL)
              esLoc.g P (esLoc.g.st P) c none).run esLoc.h) =
            (simulateQ lImpl (((hkL).startRecv
                esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) >>= fun p =>
              match p.1 with
              | none => pure (none, p.2)
              | some none => pure (some none, p.2)
              | some (some (γ', σ', v0)) =>
                let s₁ : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σ', vR := Function.update (esLoc.g.st P).vR c.1.1 (some v0) }
                simulateQ lImpl ((match s₁.vR c.1.1 with
                    | none => pure (some none)
                    | some v => do
                      match ← (hkL).fsRecv esLoc.g P c.1.1 v c.1 c.2 none with
                      | none => pure none
                      | some none => pure (some none)
                      | some (some (v', i, m)) => pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run p.2)) := by
          unfold vRecv
          simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp only [hnew, ↓reduceIte, hc2, StateT.run_bind, simulateQ_bind]
          congr 1; funext ⟨o, h'⟩; rcases o with _ | (_ | ⟨γ', σ', v0⟩)
          · simp
          · simp
          · simp; refine bind_congr fun ⟨o, h''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
        have hvM_sr : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ), (simulateQ (pImpl la)
              ((vRecv (hkM la)
                esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) =
            ((simulateQ (pImpl la) (((hkM la).startRecv
                esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
              match p.1.1 with
              | none => pure ((none, p.1.2), p.2)
              | some none => pure ((some none, p.1.2), p.2)
              | some (some (γ', σ', v0)) =>
                let s₁ : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σ', vR := Function.update (esM.g.st P).vR c.1.1 (some v0) }
                (simulateQ (pImpl la) ((match s₁.vR c.1.1 with
                    | none => pure (some none)
                    | some v => do
                      match ← (hkM la).fsRecv esM.g P c.1.1 v c.1 c.2 none with
                      | none => pure none
                      | some none => pure (some none)
                      | some (some (v', i, m)) => pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run p.1.2)).run p.2) := fun la tbl => by
          unfold vRecv
          simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp only [hnew, ↓reduceIte, hc2, hγ_eq, hroot_eq, StateT.run_bind, simulateQ_bind]
          congr 1; funext ⟨⟨o, h'⟩, st'⟩; rcases o with _ | (_ | ⟨γ', σ', v0⟩)
          · simp
          · simp
          · simp; refine bind_congr fun ⟨⟨o, h''⟩, st''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
        have hmiss_branch
            (hL_miss : esLoc.h.cache c.1.1 = none ∨ ∃ Tc σc kV, Tc ≠ Tn ∧ esLoc.h.cache c.1.1 = some (Tc, σc, kV))
            (hM_miss : esM.h.cache c.1.1 = none ∨ ∃ Tc σc kV opt, Tc ≠ Tn ∧ esM.h.cache c.1.1 = some (Tc, σc, kV, opt)) :
            LePhase phase1 (simulateQ lImpl ((vRecv (hkL)
                  esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
              ((simulateQ (pImpl false) ((vRecv (hkM false)
                  esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
              ((simulateQ (pImpl true) ((vRecv (hkM true)
                  esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
          have hbk_eq : inStage2Bucket 1 tL par c.1.1 = inStage2BucketGen 4 tL par c.1.1 := rfl
          have hsrL_miss : ((hkL).startRecv
              esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h =
              (if (mode == some true) then
                if !(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1 && (tL.isSome && decide (c.1.1 = healEpoch tL)) then return none else return some none
              else if !(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1 then
                if tL.isSome && decide (c.1.1 = healEpoch tL) then return none
                else if postLeak tL esLoc.g then
                  let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
                  let p := (rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2
                  return some (some (kk.1, p.1, (bFS).initReceiver p.2))
                else do
                  let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
                  let k ← lookupSlotBucketAt q (((qep + 2) - healEpoch tL) * q) ks tL c.1.1 kk.2
                  return some (some (kk.1, ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1,
                    (bFS).initReceiver k))
              else return some none : HM _ _ _).run esLoc.h := by
            rcases hL_miss with hc | ⟨Tc, σc, kV, hne, hc⟩
            · dsimp only [hkLocOpt, hooksSlotBucketOptAt]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq]
            · dsimp only [hkLocOpt, hooksSlotBucketOptAt]
              simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq, hne, ↓reduceIte]
          have hsrM_miss : ∀ la, ((hkM la).startRecv
              esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h =
              (if (mode == some true) then
                if !(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1 && (tL.isSome && (c.1.1 == healEpoch tL)) then return none else return some none
              else if !(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1 then
                if tL.isSome && (c.1.1 == healEpoch tL) then return none
                else if postLeakDFBucket tL esM.g then
                  let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
                  let p := (rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2
                  return some (some (kk.1, p.1, Sum.inl ((bFS).initReceiver p.2)))
                else do
                  let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
                  let _ ← lookupMultiDFBucketF (SS := BSS) (RS := BRS) (M := BMsg) c.1.1 kk.2
                  let (sIdx, h1) := regSessMultiDFBucket (q + 1) tL c.1.1 kk.2 (← get)
                  set h1
                  return some (some (kk.1, ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1, Sum.inr sIdx))
              else return some none : HM _ _ _).run esM.h := fun la => by
            rw [hkMultiOpt_startRecv]
            rcases hM_miss with hc | ⟨Tc, σc, kV, opt, hne, hc⟩
            · cases hm : (mode == some true) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaperMode,
                  hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc]
            · cases hm : (mode == some true) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaperMode,
                  hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc, hne]
          by_cases hrej_cond : (mode == some true) = true ∨ (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = false
          · have hsrL : simulateQ lImpl (((hkL).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) = pure (some none, esLoc.h) := by
              rw [hsrL_miss]
              cases hm : (mode == some true) with
              | true =>
                simp only [↓reduceIte]
                cases hgen : inStage2BucketGen 4 tL par c.1.1 with
                | false => simp [StateT.run_pure]
                | true =>
                  have htH : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by simpa [beq_iff_eq] using inj_tH_check_false_of_gen4 hgen
                  simp [htH, StateT.run_pure]
              | false => simp [hrej_cond.resolve_left (by simp [hm]), StateT.run_pure]
            have hsrM : ∀ la tbl, (simulateQ (pImpl la) (((hkM la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                pure ((some none, esM.h), (fun _ => false, tbl)) := fun la tbl => by
              rw [hsrM_miss]
              cases hm : (mode == some true) with
              | true =>
                simp only [↓reduceIte]
                cases hgen : inStage2BucketGen 4 tL par c.1.1 with
                | false => simp [StateT.run_pure]
                | true => simp [inj_tH_check_false_of_gen4 hgen, StateT.run_pure]
              | false => simp [hrej_cond.resolve_left (by simp [hm]), StateT.run_pure]
            exact hpure_rej (by rw [hvL_sr, hsrL, pure_bind]) (fun la tbl => by rw [hvM_sr la tbl, hsrM la tbl, pure_bind])
          · push Not at hrej_cond
            have hm_f : (mode == some true) = false := Bool.eq_false_iff.mpr hrej_cond.1
            have hbg_t : (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = true := Bool.eq_true_of_not_eq_false hrej_cond.2
            have ⟨hcap, hgen⟩ := Bool.and_eq_true_iff.mp hbg_t
            have htH_beq : (tL.isSome && (c.1.1 == healEpoch tL)) = false := inj_tH_check_false_of_gen4 hgen
            have htH_dec : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by simpa [beq_iff_eq] using htH_beq
            have htH_not : !(tL.isSome && (c.1.1 == healEpoch tL)) = true := by simp [htH_beq]
            let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
            let pr := (rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2
            cases hp : phase1 with
            | false =>
              subst hp
              have hplL : postLeak tL esLoc.g = true := hinv.phase2_props rfl
              have hplM : postLeakDFBucket tL esM.g = true := by rw [postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm]; exact hplL
              let rs0 := (bFS).initReceiver pr.2
              let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some rs0) }
              let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs0)) }
              have hsrL : simulateQ lImpl (((hkL).startRecv
                    esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                  pure (some (some (kk.1, pr.1, rs0)), esLoc.h) := by
                rw [hsrL_miss]; simp [hm_f, hcap, hgen, htH_dec, hplL, kk, pr, rs0, StateT.run_pure]
              have hsrM : (simulateQ (pImpl false) (((hkM false).startRecv
                    esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tblM) =
                  pure ((some (some (kk.1, pr.1, .inl rs0)), esM.h), (fun _ => false, tblM)) := by
                rw [hsrM_miss]; simp [hm_f, hcap, hgen, htH_beq, hplM, kk, pr, rs0, StateT.run_pure]
              rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM]; simp only [pure_bind]
              exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                (Or.inl ⟨rs0, Function.update_self _ _ _, Function.update_self _ _ _⟩)
            | true =>
              subst hp
              have hplL : postLeak tL esLoc.g = false := (hinv.phase1_props rfl).1
              have hplM : postLeakDFBucket tL esM.g = false := by rw [postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm]; exact hplL
              by_cases hmem : kk.2 ∈ esM.h.sessions c.1.1
              · let j := (esM.h.sessions c.1.1).idxOf kk.2
                let sIdx := q * (c.1.1 - healEpoch tL) + j
                have hj_len : j < (esM.h.sessions c.1.1).length := List.idxOf_lt_length_of_mem hmem
                have hj_q : j < q := hinv.j_lt_q hj_len
                have hrs_eq : (bFS).initReceiver (ks sIdx) = rsLoc sIdx :=
                  (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hgen) hj_q (by rw [← hP_recv]; omega)).symm
                have hlkL : (esLoc.h.fTable c.1.1).lookup kk.2 = some (ks sIdx) := by
                  rw [hinv.fTable_loc_eq c.1.1 kk.2]; simp [hmem, sIdx, j]
                obtain ⟨kM_hit, hlkM⟩ := Option.isSome_iff_exists.mp (by rw [hinv.fTable_M_iff c.1.1 kk.2]; simp [hmem])
                let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
                let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
                have hsrL : simulateQ lImpl (((hkL).startRecv
                      esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                    pure (some (some (kk.1, pr.1, rsLoc sIdx)), esLoc.h) := by
                  rw [hsrL_miss]
                  simp only [hm_f, hcap, hgen, Bool.and_self, htH_dec, hplL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
                  rw [sim_lookupSlotBucketAt]; simp [kk, pr, hlkL, hrs_eq, StateT.run_pure]
                have hsrM : ∀ la tbl, (simulateQ (pImpl la) (((hkM la).startRecv
                      esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                    pure ((some (some (kk.1, pr.1, .inr sIdx)), esM.h), (fun _ => false, tbl)) := fun la tbl => by
                  rw [hsrM_miss]
                  simp only [hm_f, hcap, hgen, Bool.and_self, htH_beq, hplM, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
                  rw [sim_lookupMultiDFBucketF]
                  simp [kk, pr, hlkM, regSessMultiDFBucket, hmem, sIdx, j, StateT.run_set, StateT.run_pure]
                rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
                exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                  s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                  (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                  (Or.inr ⟨j, hcap, hgen, htH_not, hj_len, Function.update_self _ _ _, Function.update_self _ _ _⟩)
              · let j := (esM.h.sessions c.1.1).length
                let sIdx := q * (c.1.1 - healEpoch tL) + j
                have hj_q : j < q := by have := hinv.sess_pos_bound c.1.1 ht1; omega
                have hlen_eq : (esLoc.h.sessions c.1.1).length = j := by rw [congrFun hinv.sess_eq c.1.1]
                have hsIdx_lt : q * (c.1.1 - healEpoch tL) + (esLoc.h.sessions c.1.1).length < ((qep + 2) - healEpoch tL) * q :=
                  hlen_eq ▸ bucketSlot_lt_mSess hcap hgen hj_q
                have hrs_eq : (bFS).initReceiver (ks sIdx) = rsLoc sIdx :=
                  (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hgen) hj_q (by rw [← hP_recv]; omega)).symm
                have hlkL : (esLoc.h.fTable c.1.1).lookup kk.2 = none := by
                  rw [hinv.fTable_loc_eq c.1.1 kk.2]; simp [hmem]
                have hlkM : (esM.h.fTable c.1.1).lookup kk.2 = none := by
                  have := hinv.fTable_M_iff c.1.1 kk.2; simp only [hmem, decide_false] at this
                  cases hlk : (esM.h.fTable c.1.1).lookup kk.2 with | none => rfl | some _ => rw [hlk] at this; cases this
                let hLoc' : LocHS Pt :=
                  { esLoc.h with
                    fTable := Function.update esLoc.h.fTable c.1.1 ((kk.2, ks sIdx) :: esLoc.h.fTable c.1.1)
                    sessions := Function.update esLoc.h.sessions c.1.1 (esLoc.h.sessions c.1.1 ++ [kk.2]) }
                let hM' (kMulti : BitVec 256) : MultiHS Pt :=
                  { esM.h with
                    fTable := Function.update esM.h.fTable c.1.1 ((kk.2, kMulti) :: esM.h.fTable c.1.1)
                    sessions := Function.update esM.h.sessions c.1.1 (esM.h.sessions c.1.1 ++ [kk.2]) }
                let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
                let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
                have hsrL : simulateQ lImpl (((hkL).startRecv
                      esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                    pure (some (some (kk.1, pr.1, rsLoc sIdx)), hLoc') := by
                  rw [hsrL_miss]
                  simp only [hm_f, hcap, hgen, Bool.and_self, htH_dec, hplL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
                  rw [sim_lookupSlotBucketAt]; simp only [kk, pr, hlkL, hsIdx_lt, ↓reduceIte, pure_bind, StateT.run_pure, simulateQ_pure]
                  rw [hlen_eq, hrs_eq]
                have hsrM : ∀ la tbl, (simulateQ (pImpl la) (((hkM la).startRecv
                      esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                    (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kMulti =>
                      pure ((some (some (kk.1, pr.1, .inr sIdx)), hM' kMulti), (fun _ => false, tbl))) := fun la tbl => by
                  rw [hsrM_miss]
                  simp only [hm_f, hcap, hgen, Bool.and_self, htH_beq, hplM, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
                  rw [sim_lookupMultiDFBucketF]
                  simp [kk, pr, hlkM, regSessMultiDFBucket, hmem, sIdx, j, hM', StateT.run_set, StateT.run_pure]
                rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]
                simp only [bind_assoc, pure_bind]
                refine leAdd_bind_dummy_loc ($ᵗ (BitVec 256)) fun kMulti _ => ?_
                have hinv1 := inj_new_recv_sess hinv kMulti ht1 hcap hgen htH_not hmem
                have hj_len' : j < ((hM' kMulti).sessions c.1.1).length := by simp [hM', j]
                exact inj_finish_after_s1 (esL0 := esL0) hD hℓ P c badCond weFn r hIH hinv1 (le_refl rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                  s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                  (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                  (Or.inr ⟨j, hcap, hgen, htH_not, hj_len', Function.update_self _ _ _, Function.update_self _ _ _⟩)
        rcases hinv.cache_sync c.1.1 with ⟨hcL, hcM⟩ | ⟨Tc, σc, kVal, _, hcL, hcM⟩ |
            ⟨Tc, σc, kMulti, j, ht1', hj_len, hcap, hbk, htH, hcL, hcM⟩
        · exact hmiss_branch (Or.inl hcL) (Or.inl hcM)
        · by_cases hT : Tc = Tn
          · subst hT
            let γ' := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1
            let rs0 := (bFS).initReceiver kVal
            let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esLoc.g.st P).vR c.1.1 (some rs0) }
            let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs0)) }
            have hsrL : simulateQ lImpl (((hkL).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esLoc.h) =
                pure (some (some (γ', σc, rs0)), esLoc.h) := by
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 _ _ Tc σc kVal esLoc.h hcL]; simp [γ', rs0]
            have hsrM : ∀ la tbl, (simulateQ (pImpl la) (((hkM la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esM.h)).run (fun _ => false, tbl) =
                pure ((some (some (γ', σc, .inl rs0)), esM.h), (fun _ => false, tbl)) := fun la tbl =>
              recv_startRecv_honest_cache_multi esM.g P c.1.1 _ _ Tc σc kVal none esM.h tbl hcM
            rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
            exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
              s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
              (Or.inl ⟨rs0, Function.update_self _ _ _, Function.update_self _ _ _⟩)
          · exact hmiss_branch (Or.inr ⟨Tc, σc, kVal, hT, hcL⟩) (Or.inr ⟨Tc, σc, kVal, none, hT, hcM⟩)
        · by_cases hT : Tc = Tn
          · subst hT
            let sIdx := q * (c.1.1 - healEpoch tL) + j
            let γ' := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1
            let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
            let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
            have hrs_eq : (bFS).initReceiver (ks sIdx) = rsLoc sIdx :=
              (hinv.rs_fresh c.1.1 j ht1' (healEpoch_le_of_gen4 hbk) (hinv.j_lt_q hj_len) (by rw [← hP_recv]; omega)).symm
            have hsrL : simulateQ lImpl (((hkL).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esLoc.h) =
                pure (some (some (γ', σc, rsLoc sIdx)), esLoc.h) := by
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 _ _ Tc σc (ks sIdx) esLoc.h hcL, hrs_eq]; simp [γ']
            have hsrM : ∀ la tbl, (simulateQ (pImpl la) (((hkM la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esM.h)).run (fun _ => false, tbl) =
                pure ((some (some (γ', σc, .inr sIdx)), esM.h), (fun _ => false, tbl)) := fun la tbl =>
              recv_startRecv_honest_cache_multi esM.g P c.1.1 _ _ Tc σc kMulti (some sIdx) esM.h tbl hcM
            rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
            exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
              s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
              (Or.inr ⟨j, hcap, hbk, htH, hj_len, Function.update_self _ _ _, Function.update_self _ _ _⟩)
          · exact hmiss_branch (Or.inr ⟨Tc, σc, ks (q * (c.1.1 - healEpoch tL) + j), hT, hcL⟩)
              (Or.inr ⟨Tc, σc, kMulti, some (q * (c.1.1 - healEpoch tL) + j), hT, hcM⟩)
    · have hmax : max (esLoc.g.epoch P) c.1.1 = esLoc.g.epoch P := Nat.max_eq_left (by omega)
      have hvL_old : simulateQ lImpl ((vRecv (hkL)
            esLoc.g P (esLoc.g.st P) c none).run esLoc.h) =
          simulateQ lImpl ((match (esLoc.g.st P).vR c.1.1 with
              | none => pure (some none)
              | some v => do
                match ← (hkL).fsRecv esLoc.g P c.1.1 v c.1 c.2 none with
                | none => pure none
                | some none => pure (some none)
                | some (some (v', i, m)) => pure (some (some ({ esLoc.g.st P with vR := Function.update (esLoc.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))).run esLoc.h) := by
        unfold vRecv; simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnew]
        cases hv : (esLoc.g.st P).vR c.1.1 with
        | none => simp [hv]
        | some v => simp [hv, hidL, htcurL]; refine bind_congr fun ⟨o, h''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
      have hvM_old : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ), (simulateQ (pImpl la)
            ((vRecv (hkM la)
              esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) =
          (simulateQ (pImpl la) ((match (esM.g.st P).vR c.1.1 with
              | none => pure (some none)
              | some v => do
                match ← (hkM la).fsRecv esM.g P c.1.1 v c.1 c.2 none with
                | none => pure none
                | some none => pure (some none)
                | some (some (v', i, m)) => pure (some (some ({ esM.g.st P with vR := Function.update (esM.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))).run esM.h)).run (fun _ => false, tbl) := fun la tbl => by
        unfold vRecv; simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnew]
        cases hv : (esM.g.st P).vR c.1.1 with
        | none => simp [hv]
        | some v => simp [hv, hidM, htcurM]; refine bind_congr fun ⟨⟨o, h''⟩, st''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
      rcases hinv.vR_sync P c.1.1 with ⟨hvL, hvM⟩ | hrest
      · exact hpure_rej (by rw [hvL_old, hvL]; simp [StateT.run_pure]) (fun la tbl => by rw [hvM_old la tbl, hvM]; simp [StateT.run_pure])
      · rw [hvL_old, hvM_old false tblM, hvM_old true tblL]
        exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
          (esLoc.g.st P) (esM.g.st P) ⟨hidL, hidM⟩ ⟨by rw [htcurL, hmax], by rw [htcurM, hmax]⟩
          hγ_eq.symm hroot_eq.symm ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩)
          (hrest.imp id fun ⟨j, _, hcap, hbk, htH, hj_len, hvL, hvM⟩ => ⟨j, hcap, hbk, htH, hj_len, hvL, hvM⟩)

private theorem inj_vRecv_run_bridge {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (qr : (Fig8SpecDF Pt ℓ).Domain)
    (heq_range : (Fig8SpecDF Pt ℓ).Range qr = Option (RecvResult (BMsg)))
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool)
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (hwe_t : calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr true = none ∨
      calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr true = some c.1.1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1))
    (hrawL : ((implEDFPaperBucketRaw (hkL)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc =
      ((vRecv (hkL) esLoc.g P (esLoc.g.st P) c none).run esLoc.h >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
        pure (heq_range ▸ z.1, z.2)))
    (hrawM : ∀ la, ((implEDFPaperBucketRaw (hkM la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM =
      ((vRecv (hkM la) esM.g P (esM.g.st P) c none).run esM.h >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p
        pure (heq_range ▸ z.1, z.2))) :
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hwe_sync := inj_calcWinEp_sync hinv (mode != some false) qr
  let weFn := calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr
  have hinv' : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
    cases phase1; · exact hinv
    · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv
  have hstep := inj_vRecv_step (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
    (ℓ := ℓ) (q := q) (qep := qep) (rem := rem) (tL := tL) (par := par) (ks := ks) (esL0 := esL)
    hD hℓ P c badCond weFn (fun u => r (heq_range ▸ u)) (fun u => hIH (heq_range ▸ u)) hinv' rfl hwe_t hbad_iff
  have hLoc_rw : rLoc
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
      (simulateQ lImpl ((vRecv (hkL) esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
        rLoc (r (heq_range ▸ z.1)) z.2 (weFn z.2.g.win)) := by
    rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false, hrawL]
    simp [simulateQ_bind, weFn]
  have hMulti_rw : ∀ la tbl, rMul la
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tbl =
      ((simulateQ (pImpl la) ((vRecv (hkM la)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p.1
        rMulSt la (r (heq_range ▸ z.1)) z.2 (weFn z.2.g.win) p.2) := fun la tbl => by
    rw [runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tbl hwinM, hrawM la, simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun p => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, ← hwe_sync, weFn]
  cases hp : phase1 with
  | false => rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢; rw [hLoc_rw, hMulti_rw false tblM]; exact hstep
  | true =>
    have hesL : esL = esM := hesL_eq hp; subst esL; rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢
    rw [hLoc_rw, hMulti_rw false tblM, hMulti_rw true tblL]; exact hstep

private theorem step_inject_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inl (.inl (.inr ⟨P, c⟩))) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inr ⟨P, c⟩))
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hsafe_eq : esLoc.g.safeInj 3 = esM.g.safeInj 3 := by unfold GameState.safeInj; simp [hinv.gsync.epoch_eq, hinv.gsync.tL_eq]
  have hinT_eq : esLoc.g.inTransit P.other c = esM.g.inTransit P.other c := by unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
  have hg_eq : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) =
      (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) := by
    rw [hinv.abort_loc, hinv.abort_M, hinv.win_false, hwinM, hinT_eq, hsafe_eq]
  cases hg : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) with
  | true =>
    have hgM := hg_eq ▸ hg
    have hmono : BSI phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
      cases phase1; · exact hinv.mono_rem (Nat.le_succ rem)
      · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hgM, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hgM, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | false =>
    exact inj_vRecv_run_bridge hD hℓ qr rfl P c (fun t' => decide (qep + 1 < t')) r hIH hinv
      (by dsimp only [calcWinEp, qr]; cases (mode != some false)
          · by_cases h : (decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestHdrSlotBucket esLoc.h c.1) = true <;> simp [h]
          · right; rfl)
      rfl
      (injectE_raw_after_guards _ qep maxForwardJumps _ rfl P c esLoc hinv.abort_loc hg)
      (fun la => injectE_raw_after_guards _ qep maxForwardJumps _ (by funext _ _ _ _; rw [hkMultiOpt_commit]) P c esM hinv.abort_M (hg_eq ▸ hg))

private theorem step_deliverForge_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c c' : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inr ⟨P, c, c'⟩) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BSI phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
        (rMul true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inr ⟨P, c, c'⟩
    LePhase phase1 (rLoc
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (rMul false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (rMul true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hmono : BSI phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
    cases phase1; · exact hinv.mono_rem (Nat.le_succ rem)
    · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
  have hinT_eq : esLoc.g.inTransit P.other c = esM.g.inTransit P.other c := by unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    have hinM := hinT_eq ▸ hinT
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp [hinv.abort_loc, hinv.win_false, hinT])
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp [hinv.abort_M, hwinM, hinM])
      (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp [hinv.abort_M, hwinM, hinM])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | some r_rec =>
    obtain ⟨hinM, _, _, _, hr_ep, _, _, _⟩ := recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
    have hinT'_eq : esLoc.g.inTransit P.other c' = esM.g.inTransit P.other c' := by unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
    have hg2_eq : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) =
        ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r_rec.pos || (c.1 != c'.1)) := by
      rw [hinT'_eq, hinv.gsync.comp_eq]
    cases hg2 : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) with
    | true =>
      have hg2M := hg2_eq ▸ hg2
      exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
        hinv.win_false hwinM hinv.win_false hwinM
        (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, hg2, StateT.run_pure, simulateQ_pure])
        (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinM, hg2M, StateT.run_pure, simulateQ_pure])
        (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinM, hg2M, StateT.run_pure, simulateQ_pure])
        (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
    | false =>
      have hhdr_eq : c.1 = c'.1 := by simpa [bne_eq_false_iff_eq] using (Bool.or_eq_false_iff.mp hg2).2
      exact inj_vRecv_run_bridge hD hℓ qr rfl P c' (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) r hIH hinv
        (by dsimp only [calcWinEp, qr]; cases (mode != some false) <;> simp [dfQueryTargetEpoch])
        (by rw [← hhdr_eq, hr_ep]; simp)
        (deliverForgeE_raw_after_guards _ qep maxForwardJumps _ rfl P c c' esLoc r_rec hinv.abort_loc hinv.win_false hinT hg2)
        (fun la => deliverForgeE_raw_after_guards _ qep maxForwardJumps _ (by funext _ _ _ _; rw [hkMultiOpt_commit]) P c c' esM r_rec hinv.abort_M hwinM hinM (hg2_eq ▸ hg2))

end PerKeyInject

private theorem step_dispatch {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (hℓ : ℓ < 10 ^ 6) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (phase1 : Bool) (rem : ℕ) (qr : (Fig8SpecDF Pt ℓ).Domain)
    (hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
    {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ (ph' : Bool), (ph' = true → phase1 = true) →
      ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks ph' rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase ph' (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    LePhase phase1 (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  rcases qr with ((((⟨P, m, r₀⟩ | ⟨P, m₀, m₁, r₀⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · have hshort : m.1.shortB = true :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB
        (by simpa [badSendMsgDF] using hbad)
    exact step_transmit_v hℓ P m r₀ hshort r hIH hinv
  · exact step_chall_v P m₀ m₁ r₀ r (hIH phase1 id) hinv
  · exact step_deliver_v hD hℓ P c r (hIH phase1 id) hinv
  · exact step_inject_v hD hℓ P c r (hIH phase1 id) hinv
  · exact step_corr_v P r hIH hinv
  · exact step_deliverForge_v hD hℓ P c c' r (hIH phase1 id) hinv

private theorem localSlotBucketOptAt_perKey_coupling
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (hq_pos : 0 < q) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    LeAdd (localSlotBucketOptAt mode q M_sess ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep false tL par A)).run
        (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep true tL par A)).run
        (fun _ => false, tbl0)) :=
  init_coupled_leAdd mode C Dh encPt encT idOf lam ℓ q qep hq_pos tL par ks bs A
    (fun ssLoc rsLoc esLoc esM esL tblM tblL hinv =>
      phase_opt_lePhase mode C Dh encPt encT idOf ℓ q qep tL par ks
        (step_dispatch mode C Dh hD encPt encT idOf ℓ q qep hℓ tL par ks)
        A true q hq hsh ssLoc rsLoc esLoc esM esL tblM tblL hinv)

end PerKeyCoupling

end W7PerKeyCoupling

private theorem localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split
    (mode : Option Bool) (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A)
    𝒟[localAuthDFPaperBucketOpt mode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  by_cases hq0 : q = 0
  · subst hq0
    rw [localAuthDFPaperBucketOpt_eq_zero_of_q_zero mode (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A hq]
    simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    let M := ((qep + 2) - healEpoch tL) * q
    refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf Adv
      (localAuthDFPaperBucketOpt mode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A)
      (fun ks => localSlotBucketOptAt mode q M ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      M (0 : BitVec 256)
      (localAuthBucketOpt_le_sampleVec (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 q M qep hq_pos mode tL par A hq)
      (fun la => multiSessPubToAD_offRange protoSignalCodec _ M (by
        cases mode with
        | none => exact redFSAuthDFPaperMultiBucket_offRange_raw ℓ Pt C Dh encPt encT idOf lam q qep tL par la A hq
        | some gMain => exact redFSAuthDFPaperMultiBucketMode_offRange ℓ Pt C Dh encPt encT idOf lam q qep hq_pos gMain tL par la A hq))
      (fun ks bs => ?_)
    dsimp only [Adv]
    rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
      simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
    exact localSlotBucketOptAt_perKey_coupling mode C Dh hD encPt encT idOf lam hℓ
      q qep hq_pos tL par ks bs A hq hsh

/-! ### Glue Theorems (`localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split` & `Mode`) -/

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketRaw_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A)
    𝒟[localAuthDFPaperBucketRaw (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true :=
  localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split none ℓ Pt C Dh hD encPt encT idOf lam hℓ q qep tL par A hq hsh

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketMode_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketMode_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep gMain la tL par A)
    𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep gMain tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true :=
  localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split (some gMain) ℓ Pt C Dh hD encPt encT idOf lam hℓ q qep tL par A hq hsh

end

end Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit

