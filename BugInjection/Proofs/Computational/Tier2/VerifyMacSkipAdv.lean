/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# Tier 2 Adversary for `Synthetic/Bug05` (`verify-mac-skip`)

Defines the concrete 3-session randomized PKCS#7-padding `inject (.A, forgedWhisper b)`
adversary `verifyMacSkipAdv ℓ` against `cliPqExpWithKeygen` at `benchmarkSetup`, and proves:
1. Syntactic multi-session query bounds (`benchmarkQueries.BoundsKeygenCli`);
2. Honest send coins (`CliHonestSendCoins`, zero `transmit`/`chall` queries);
3. Query-length fit (`AllQueriesFit benchmarkN (cliGameAdversaryReassoc (verifyMacSkipAdv ℓ))`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv

open scoped BigOperators
open OracleComp OracleSpec
open MainSecurity (AllQueriesFit BitCodec)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.SM (RecvResult)
open SignalPqxdh (KeyIndQuery KeyIndResponse PreKeyBundleInput SessionId)
open CryptoVerification.E2E (BHDRCtlQuery CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliGameAdversaryQueryBounded CliHonestSendCoins ComposedHonestSendCoins bhIsInstQueryWithSpqr
  cliGameAdversaryReassoc cliGameSpec composedChoosesCoins)
open CryptoVerification.E2E.Abstract (BhKeygenCliGA MultiSessionQueryProfile
  cliKeygenBitCodecDrSigma cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt)
open CryptoVerification.LibsignalCli.Benchmark (benchmarkN benchmarkQueries benchmarkSetup)
open BugInjection.Proofs.Computational.Tier2.VerifyMacSkipSpec (forgedWhisper forgedWhisper_length)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-! ## 1. Adversary Definition -/

/-- Maximum bit length accepted for the `genSPK 1 0` sigma-encoded answer (`14 + 8 + |enc bnd|`).
Honest `keygen` bundles encode in `15,932 ≤ 60,000 < 65,536 = benchmarkN` bits. -/
@[expose] def maxBundleRespBits : ℕ := 60000

/-- Single `KeyInd` query in `cliGameSpec benchmarkSetup ℓ (BitVec 512)`. -/
@[expose] def kiQ (ℓ : ℕ) (kq : KeyIndQuery benchmarkSetup) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) KeyIndResponse :=
  query (spec := cliGameSpec benchmarkSetup ℓ (BitVec 512)) (.inl (.inl (.inr kq)))

/-- Single `startDR` control query in `cliGameSpec benchmarkSetup ℓ (BitVec 512)`. -/
@[expose] def startQ (ℓ : ℕ) (sid : SessionId benchmarkSetup) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) (Option ℕ) :=
  query (spec := cliGameSpec benchmarkSetup ℓ (BitVec 512)) (.inl (.inr (.startDR sid)))

/-- Single `inject (.A, forgedWhisper b)` SM query on instance `s`. -/
@[expose] def injectAQ (ℓ s : ℕ) (b : BitVec 8) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) (Option (RecvResult (Plain ℓ))) :=
  query (spec := cliGameSpec benchmarkSetup ℓ (BitVec 512))
    (.inr (s, .inl (.inr (.A, forgedWhisper b))))

/-- Uniform byte draw `Fin 256` from `unifSpec` (`query 255`). -/
@[expose] def randByte (ℓ : ℕ) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) (Fin 256) :=
  query (spec := cliGameSpec benchmarkSetup ℓ (BitVec 512)) (.inl (.inl (.inl 255)))

/-- Issue `k` consecutive `inject (.A, forgedWhisper ((r + j) % 256))` queries on session `s`. -/
@[expose] def injectLoopFrom (ℓ s r : ℕ) : ℕ → ℕ →
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) Unit
  | _, 0 => pure ()
  | j, k + 1 => do
      let _ ← injectAQ ℓ s (BitVec.ofNat 8 ((r + j) % 256))
      injectLoopFrom ℓ s r (j + 1) k

/-- Principal `0` (Alice, initiator) in `benchmarkSetup`. -/
@[expose] def prin0 : Fin benchmarkSetup.N_id := ⟨0, by decide⟩

/-- Principal `1` (Bob, responder) in `benchmarkSetup`. -/
@[expose] def prin1 : Fin benchmarkSetup.N_id := ⟨1, by decide⟩

/-- SPK slot `0` in `benchmarkSetup`. -/
@[expose] def spkIdx0 : Fin benchmarkSetup.N_recv := ⟨0, by decide⟩

/-- No-OPK send index `0` in `benchmarkSetup`. -/
@[expose] def sendIdx0 : Fin benchmarkSetup.N_send_no_opk := ⟨0, by decide⟩

/-- No-OPK send index `1` in `benchmarkSetup`. -/
@[expose] def sendIdx1 : Fin benchmarkSetup.N_send_no_opk := ⟨1, by decide⟩

/-- No-OPK send index `2` in `benchmarkSetup`. -/
@[expose] def sendIdx2 : Fin benchmarkSetup.N_send_no_opk := ⟨2, by decide⟩

/-- One promoted session `s : Fin benchmarkSetup.N_send_no_opk`: `initiateNoOPK 0 s bnd`,
`startDR (.sendNoOPK 0 s)`, uniform starting byte `r ← Fin 256`, and `64` consecutive
padding-byte `inject (.A, ...)` calls. -/
@[expose] def runOneSession (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk)
    (bnd : PreKeyBundleInput) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) Unit := do
  let _ ← kiQ ℓ (.initiateNoOPK prin0 s bnd)
  let _ ← startQ ℓ (.sendNoOPK prin0 s)
  let r ← randByte ℓ
  injectLoopFrom ℓ s.val r.val 0 64

/-- Full adversary program: initialize principals `0` and `1`, fetch principal `1`'s SPK/PQSPK
bundle, verify the wire-size guard `|enc bnd| + 22 ≤ 60000`, attack 3 independent promoted
sessions (`0, 1, 2`) with `64` randomized `inject (.A, ...)` queries each, and output `false`. -/
@[expose] def verifyMacSkipRun (ℓ : ℕ) :
    OracleComp (cliGameSpec benchmarkSetup ℓ (BitVec 512)) Bool := do
  let _ ← kiQ ℓ (.initPrin prin0)
  let _ ← kiQ ℓ (.initPrin prin1)
  let rSpk ← kiQ ℓ (.genSPK prin1 spkIdx0)
  match rSpk with
  | .bundleResp bnd =>
      if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then
        runOneSession ℓ sendIdx0 bnd
        runOneSession ℓ sendIdx1 bnd
        runOneSession ℓ sendIdx2 bnd
        return false
      else
        return false
  | _ => return false

/-- Tier 2 `CliGameAdversary` targeting `Synthetic/Bug05` (`verify-mac-skip`). -/
@[expose] def verifyMacSkipAdv (ℓ : ℕ) : CliGameAdversary benchmarkSetup ℓ (BitVec 512) :=
  ⟨verifyMacSkipRun ℓ⟩

/-! ## 2. Generic `IsQueryBoundP` Composition Helpers -/

private theorem qb_query_of_imp {ι : Type} {spec : OracleSpec ι}
    (Q : spec.Domain → Prop) [DecidablePred Q] (t : spec.Domain) (c : ℕ) (h : Q t → 1 ≤ c) :
    OracleComp.IsQueryBoundP (query (spec := spec) t : OracleComp spec (spec.Range t)) Q c := by
  have hEq : (query (spec := spec) t : OracleComp spec (spec.Range t)) =
      (liftM (OracleSpec.query t) >>= pure) := by simp
  rw [hEq, isQueryBoundP_query_bind_iff]
  by_cases hQ : Q t
  · exact ⟨Or.inr (lt_of_lt_of_le Nat.zero_lt_one (h hQ)), fun u => isQueryBoundP_pure Q u _⟩
  · exact ⟨Or.inl hQ, fun u => isQueryBoundP_pure Q u _⟩

private theorem qb_injectLoopFrom {ℓ s r : ℕ}
    (Q : (cliGameSpec benchmarkSetup ℓ (BitVec 512)).Domain → Prop) [DecidablePred Q]
    (c : ℕ) (hc : ∀ b : BitVec 8, Q (.inr (s, .inl (.inr (.A, forgedWhisper b)))) → 1 ≤ c) :
    ∀ j k, OracleComp.IsQueryBoundP (injectLoopFrom ℓ s r j k) Q (k * c)
  | _, 0 => by simp only [injectLoopFrom, Nat.zero_mul]; exact isQueryBoundP_pure Q () 0
  | j, k + 1 => by
      unfold injectLoopFrom injectAQ
      refine (isQueryBoundP_bind (qb_query_of_imp Q _ c (hc _)) fun _ _ =>
        qb_injectLoopFrom (r := r) Q c hc (j + 1) k).mono (by rw [Nat.succ_mul, Nat.add_comm])

private theorem qb_runOneSession {ℓ : ℕ} {s : Fin benchmarkSetup.N_send_no_opk}
    {bnd : PreKeyBundleInput}
    (Q : (cliGameSpec benchmarkSetup ℓ (BitVec 512)).Domain → Prop) [DecidablePred Q]
    (cInit cStart cInj : ℕ)
    (hInit : Q (.inl (.inl (.inr (.initiateNoOPK prin0 s bnd)))) → 1 ≤ cInit)
    (hStart : Q (.inl (.inr (.startDR (.sendNoOPK prin0 s)))) → 1 ≤ cStart)
    (hRand : ¬ Q (.inl (.inl (.inl 255))))
    (hInj : ∀ b : BitVec 8, Q (.inr (s.val, .inl (.inr (.A, forgedWhisper b)))) → 1 ≤ cInj) :
    OracleComp.IsQueryBoundP (runOneSession ℓ s bnd) Q (cInit + cStart + 64 * cInj) := by
  unfold runOneSession kiQ startQ randByte
  refine (isQueryBoundP_bind (qb_query_of_imp Q _ cInit hInit) fun _ _ =>
    isQueryBoundP_bind (qb_query_of_imp Q _ cStart hStart) fun _ _ =>
      isQueryBoundP_bind (qb_query_of_imp Q _ 0 (fun h => absurd h hRand)) fun r _ =>
        qb_injectLoopFrom (ℓ := ℓ) (s := s.val) (r := r.val) Q cInj hInj 0 64).mono (by omega)

private theorem qb_verifyMacSkipRun_le {ℓ B : ℕ}
    {Q : (cliGameSpec benchmarkSetup ℓ (BitVec 512)).Domain → Prop} [DecidablePred Q]
    (cPrin0 cPrin1 cSpk cInit cStart cInj0 cInj1 cInj2 : ℕ)
    (hP0 : Q (.inl (.inl (.inr (.initPrin prin0)))) → 1 ≤ cPrin0)
    (hP1 : Q (.inl (.inl (.inr (.initPrin prin1)))) → 1 ≤ cPrin1)
    (hSpk : Q (.inl (.inl (.inr (.genSPK prin1 spkIdx0)))) → 1 ≤ cSpk)
    (hInit : ∀ (s : Fin benchmarkSetup.N_send_no_opk) bnd,
      Q (.inl (.inl (.inr (.initiateNoOPK prin0 s bnd)))) → 1 ≤ cInit)
    (hStart : ∀ (s : Fin benchmarkSetup.N_send_no_opk),
      Q (.inl (.inr (.startDR (.sendNoOPK prin0 s)))) → 1 ≤ cStart)
    (hRand : ¬ Q (.inl (.inl (.inl 255))))
    (hInj0 : ∀ b : BitVec 8, Q (.inr (0, .inl (.inr (.A, forgedWhisper b)))) → 1 ≤ cInj0)
    (hInj1 : ∀ b : BitVec 8, Q (.inr (1, .inl (.inr (.A, forgedWhisper b)))) → 1 ≤ cInj1)
    (hInj2 : ∀ b : BitVec 8, Q (.inr (2, .inl (.inr (.A, forgedWhisper b)))) → 1 ≤ cInj2)
    (hB : cPrin0 + cPrin1 + cSpk + 3 * cInit + 3 * cStart +
      64 * cInj0 + 64 * cInj1 + 64 * cInj2 ≤ B) :
    OracleComp.IsQueryBoundP (verifyMacSkipRun ℓ) Q B := by
  unfold verifyMacSkipRun kiQ
  let nBody := 3 * cInit + 3 * cStart + 64 * cInj0 + 64 * cInj1 + 64 * cInj2
  refine (isQueryBoundP_bind (qb_query_of_imp Q _ cPrin0 hP0) fun _ _ =>
    isQueryBoundP_bind (qb_query_of_imp Q _ cPrin1 hP1) fun _ _ =>
      isQueryBoundP_bind (qb_query_of_imp Q _ cSpk hSpk) fun rSpk _ =>
        (show OracleComp.IsQueryBoundP _ Q nBody from ?_)).mono (by dsimp only [nBody]; omega)
  cases rSpk with
  | bundleResp bnd =>
      dsimp only; split_ifs
      · refine (isQueryBoundP_bind (qb_runOneSession (s := sendIdx0) Q cInit cStart cInj0 (hInit _ _) (hStart _) hRand hInj0) fun _ _ =>
          isQueryBoundP_bind (qb_runOneSession (s := sendIdx1) Q cInit cStart cInj1 (hInit _ _) (hStart _) hRand hInj1) fun _ _ =>
            isQueryBoundP_bind (qb_runOneSession (s := sendIdx2) Q cInit cStart cInj2 (hInit _ _) (hStart _) hRand hInj2) fun _ _ =>
              isQueryBoundP_pure Q false 0).mono (by dsimp only [nBody]; omega)
      · exact isQueryBoundP_pure Q false nBody
  | _ => exact isQueryBoundP_pure Q false nBody

/-! ## 3. Query-Bound and Honest-Send-Coins Proofs -/

local macro "qb_run" c0:num c1:num c2:num c3:num c4:num c5:num c6:num c7:num "," hB:term : tactic =>
  `(tactic| refine qb_verifyMacSkipRun_le $c0 $c1 $c2 $c3 $c4 $c5 $c6 $c7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ $hB)

theorem verifyMacSkipAdv_bounds (ℓ : ℕ) :
    benchmarkQueries.BoundsKeygenCli (verifyMacSkipAdv ℓ) := by
  unfold MultiSessionQueryProfile.BoundsKeygenCli CliGameAdversaryPerInstanceBounded
    CliGameAdversaryQueryBounded verifyMacSkipAdv
  rw [show (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k) = 1024 by decide]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · qb_run 0 0 0 0 0 0 0 0, (by decide) <;> simp
  · qb_run 0 0 0 1 0 0 0 0, (by show 3 ≤ benchmarkSetup.N_send_tot; decide) <;> simp
  · qb_run 0 0 0 0 0 0 0 0, (by decide) <;> simp
  · qb_run 1 1 1 1 0 0 0 0, (by show 6 ≤ benchmarkQueries.b.q_total; decide) <;> simp
  · qb_run 1 1 1 1 0 0 0 0, (by show 6 ≤ benchmarkQueries.b.q_on; decide) <;> simp
  · qb_run 0 0 0 0 1 0 0 0, (by show 3 ≤ benchmarkSetup.N_send_tot; decide) <;> simp
  · qb_run 0 0 0 0 0 1 1 1, (by decide) <;> simp
  · qb_run 0 0 0 0 1 0 0 0, (by show 3 ≤ benchmarkQueries.qStart; decide) <;> simp
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; qb_run 0 0 0 0 0 1 0 0, (by show 64 ≤ benchmarkQueries.qs 0; decide) <;> simp [bhIsInstQueryWithSpqr]
    · by_cases hk1 : k = 1
      · subst hk1; qb_run 0 0 0 0 0 0 1 0, (by show 64 ≤ benchmarkQueries.qs 1; decide) <;> simp [bhIsInstQueryWithSpqr]
      · by_cases hk2 : k = 2
        · subst hk2; qb_run 0 0 0 0 0 0 0 1, (by show 64 ≤ benchmarkQueries.qs 2; decide) <;> simp [bhIsInstQueryWithSpqr]
        · qb_run 0 0 0 0 0 0 0 0, (by omega) <;> (simp [bhIsInstQueryWithSpqr]; try omega)

theorem verifyMacSkipAdv_honestCoins (ℓ : ℕ) :
    CliHonestSendCoins (verifyMacSkipAdv ℓ) := by
  unfold CliHonestSendCoins ComposedHonestSendCoins verifyMacSkipAdv
  qb_run 0 0 0 0 0 0 0 0, (by decide) <;> simp [composedChoosesCoins]

/-! ## 4. Query-Length Fit (`AllQueriesFit benchmarkN`) -/

private theorem allQueriesFit_pure {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} (a : α) :
    AllQueriesFit (G := G) n (pure a) :=
  trivial

private theorem allQueriesFit_bind {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α β : Type} {oa : OracleComp (unifSpec + G) α}
    {ob : α → OracleComp (unifSpec + G) β}
    (ha : AllQueriesFit n oa) (hb : ∀ a, AllQueriesFit n (ob a)) :
    AllQueriesFit n (oa >>= ob) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hb a
  | query_bind q k ih =>
      unfold AllQueriesFit at ha ⊢
      cases q with
      | inl u =>
          intro x
          exact ih x (ha x)
      | inr t =>
          exact ⟨ha.1, fun x => ih x (ha.2 x)⟩

private theorem allQueriesFit_unif {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} (u : ℕ) :
    AllQueriesFit (G := G) n (query (spec := unifSpec + G) (.inl u)) :=
  fun _ => trivial

private theorem allQueriesFit_query {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} (q : G.Domain) (hq : (BitCodec.encode q).length ≤ n) :
    AllQueriesFit (G := G) n (query (spec := unifSpec + G) (.inr q)) :=
  ⟨hq, fun _ => trivial⟩

/-- Reassociated `injectLoopFrom` over `unifSpec + BhKeygenCliGA benchmarkSetup ℓ`. -/
@[expose] def injectLoopReassoc (ℓ s r : ℕ) : ℕ → ℕ →
    OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Unit
  | _, 0 => pure ()
  | j, k + 1 => do
      let _ ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
        (.inr (.inr (s, .inl (.inr (.A, forgedWhisper (BitVec.ofNat 8 ((r + j) % 256)))))))
      injectLoopReassoc ℓ s r (j + 1) k

/-- Reassociated `runOneSession` over `unifSpec + BhKeygenCliGA benchmarkSetup ℓ`. -/
@[expose] def runOneSessionReassoc (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk)
    (bnd : PreKeyBundleInput) :
    OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Unit := do
  let _ ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
    (.inr (.inl (.inl (.initiateNoOPK prin0 s bnd))))
  let _ ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
    (.inr (.inl (.inr (.startDR (.sendNoOPK prin0 s)))))
  let r ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ) (.inl 255)
  injectLoopReassoc ℓ s.val r.val 0 64

/-- Explicit closed form of `cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)`. -/
@[expose] def verifyMacSkipReassoc (ℓ : ℕ) :
    OracleComp (unifSpec + BhKeygenCliGA benchmarkSetup ℓ) Bool := do
  let _ ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
    (.inr (.inl (.inl (.initPrin prin0))))
  let _ ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
    (.inr (.inl (.inl (.initPrin prin1))))
  let rSpk ← query (spec := unifSpec + BhKeygenCliGA benchmarkSetup ℓ)
    (.inr (.inl (.inl (.genSPK prin1 spkIdx0))))
  match rSpk with
  | .bundleResp bnd =>
      if (BitCodec.encode bnd).length + 22 ≤ maxBundleRespBits then
        runOneSessionReassoc ℓ sendIdx0 bnd
        runOneSessionReassoc ℓ sendIdx1 bnd
        runOneSessionReassoc ℓ sendIdx2 bnd
        return false
      else
        return false
  | _ => return false

private abbrev reassocImpl (ℓ : ℕ) :
    QueryImpl (cliGameSpec benchmarkSetup ℓ (BitVec 512))
      (OracleComp (unifSpec + CryptoVerification.E2E.bhGameSpec benchmarkSetup ℓ (BitVec 512))) :=
  fun q => match q with
    | .inl (.inl (.inl n)) =>
        query (spec := unifSpec + CryptoVerification.E2E.bhGameSpec benchmarkSetup ℓ (BitVec 512))
          (.inl n)
    | .inl (.inl (.inr kq)) =>
        query (spec := unifSpec + CryptoVerification.E2E.bhGameSpec benchmarkSetup ℓ (BitVec 512))
          (.inr (.inl (.inl kq)))
    | .inl (.inr cq) =>
        query (spec := unifSpec + CryptoVerification.E2E.bhGameSpec benchmarkSetup ℓ (BitVec 512))
          (.inr (.inl (.inr cq)))
    | .inr dq =>
        query (spec := unifSpec + CryptoVerification.E2E.bhGameSpec benchmarkSetup ℓ (BitVec 512))
          (.inr (.inr dq))

private theorem reassoc_injectLoopFrom (ℓ s r j k : ℕ) :
    simulateQ (reassocImpl ℓ) (injectLoopFrom ℓ s r j k) = injectLoopReassoc ℓ s r j k := by
  induction k generalizing j with
  | zero => simp [injectLoopFrom, injectLoopReassoc]
  | succ k ih =>
      unfold injectLoopFrom injectLoopReassoc injectAQ
      simp only [simulateQ_bind, simulateQ_HasQuery_query, reassocImpl]
      exact bind_congr fun _ => ih (j + 1)

private theorem reassoc_runOneSession (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk)
    (bnd : PreKeyBundleInput) :
    simulateQ (reassocImpl ℓ) (runOneSession ℓ s bnd) = runOneSessionReassoc ℓ s bnd := by
  unfold runOneSession runOneSessionReassoc kiQ startQ randByte
  simp only [simulateQ_bind, simulateQ_HasQuery_query, reassocImpl, reassoc_injectLoopFrom]; rfl

theorem cliGameAdversaryReassoc_verifyMacSkipAdv (ℓ : ℕ) :
    cliGameAdversaryReassoc (verifyMacSkipAdv ℓ) = verifyMacSkipReassoc ℓ := by
  unfold cliGameAdversaryReassoc verifyMacSkipAdv; dsimp only
  refine Eq.trans (b := simulateQ (reassocImpl ℓ) (verifyMacSkipRun ℓ))
    (congrArg (fun f => simulateQ f (verifyMacSkipRun ℓ))
      (funext fun q => by rcases q with ((_ | _) | _) | _ <;> rfl)) ?_
  unfold verifyMacSkipRun verifyMacSkipReassoc kiQ
  simp only [simulateQ_bind, simulateQ_HasQuery_query, reassocImpl]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun rSpk => ?_
  cases rSpk with
  | bundleResp bnd =>
      dsimp only; split_ifs
      · simp only [simulateQ_bind, simulateQ_pure, reassoc_runOneSession]
      · simp
  | _ => simp

theorem enc_nat_zero : BitCodec.encode (0 : ℕ) = [false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]
theorem enc_nat_one : BitCodec.encode (1 : ℕ) = [true, true, false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]
theorem enc_nat_two : BitCodec.encode (2 : ℕ) = [true, false, true, true, false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]
theorem enc_nat_three : BitCodec.encode (3 : ℕ) = [true, true, true, true, false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]
theorem enc_nat_four : BitCodec.encode (4 : ℕ) = [true, false, true, false, true, true, false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]
theorem enc_nat_five : BitCodec.encode (5 : ℕ) = [true, true, true, false, true, true, false, false] := by
  simp [BitCodec.encode, MainSecurity.natToBits]

theorem enc_initPrin0 (ℓ : ℕ) :
    BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.initPrin prin0))) =
      [false, false, false, false, false, false] := by
  change false :: false :: (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (0 : ℕ)) = _
  rw [enc_nat_zero]; rfl

theorem enc_initPrin1 (ℓ : ℕ) :
    BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.initPrin prin1))) =
      [false, false, false, false, true, true, false, false] := by
  change false :: false :: (BitCodec.encode (0 : ℕ) ++ BitCodec.encode (1 : ℕ)) = _
  rw [enc_nat_zero, enc_nat_one]; rfl

theorem enc_genSPK (ℓ : ℕ) :
    BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0))) =
      [false, false, true, false, true, true, false, false,
       true, true, false, false, false, false] := by
  change false :: false :: (BitCodec.encode (2 : ℕ) ++ BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ)) = _
  rw [enc_nat_two, enc_nat_one, enc_nat_zero]; rfl

theorem enc_initPrin0_len (ℓ : ℕ) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.initPrin prin0)))).length = 6 := by
  rw [enc_initPrin0]; rfl

theorem enc_initPrin1_len (ℓ : ℕ) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.initPrin prin1)))).length = 8 := by
  rw [enc_initPrin1]; rfl

theorem enc_genSPK_len (ℓ : ℕ) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain) (.inl (.inl (.genSPK prin1 spkIdx0)))).length = 14 := by
  rw [enc_genSPK]; rfl

theorem enc_fin4_le_six (s : Fin benchmarkSetup.N_send_no_opk) : (BitCodec.encode s).length ≤ 6 := by
  rcases s with ⟨v, hv⟩; change (BitCodec.encode v).length ≤ 6; have : v < 4 := hv
  interval_cases v <;> simp [enc_nat_zero, enc_nat_one, enc_nat_two, enc_nat_three]

theorem enc_startDR_len (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inr (.startDR (.sendNoOPK prin0 s))))).length ≤ 16 := by
  change (false :: true :: (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (0 : ℕ) ++ BitCodec.encode s)).length ≤ 16
  have := enc_fin4_le_six s; rw [enc_nat_one, enc_nat_zero]; simp; omega

theorem enc_initiateNoOPK_len (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk) (bnd : PreKeyBundleInput) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inl (.inl (.initiateNoOPK prin0 s bnd)))).length =
      (BitCodec.encode s).length + 12 + (BitCodec.encode bnd).length := by
  change (false :: false :: (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (0 : ℕ) ++
    BitCodec.encode s ++ BitCodec.encode bnd)).length = _
  rw [enc_nat_five, enc_nat_zero]; simp; omega

theorem enc_list_bv8_len (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      change (true :: (BitCodec.encode b ++ BitCodec.encode tl)).length = _
      have hb : (BitCodec.encode b).length = 8 := by simp [BitCodec.encode]
      simp [hb, ih]; omega

theorem enc_injectA_len (ℓ : ℕ) (s : Fin benchmarkSetup.N_send_no_opk) (b : BitVec 8) :
    (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
      (.inr (s.val, .inl (.inr (.A, forgedWhisper b))))).length ≤ 805 := by
  change (true :: (BitCodec.encode s.val ++ (false :: true :: false :: BitCodec.encode (forgedWhisper b)))).length ≤ 805
  have : (BitCodec.encode s.val).length ≤ 6 := enc_fin4_le_six s
  simp only [List.length_cons, List.length_append, enc_list_bv8_len, forgedWhisper_length]; omega

theorem verifyMacSkipAdv_allQueriesFit (ℓ : ℕ) :
    AllQueriesFit benchmarkN (cliGameAdversaryReassoc (verifyMacSkipAdv ℓ)) := by
  rw [cliGameAdversaryReassoc_verifyMacSkipAdv]; unfold verifyMacSkipReassoc
  refine allQueriesFit_bind (allQueriesFit_query _ (by rw [enc_initPrin0_len]; decide)) fun _ =>
    allQueriesFit_bind (allQueriesFit_query _ (by rw [enc_initPrin1_len]; decide)) fun _ =>
    allQueriesFit_bind (allQueriesFit_query _ (by rw [enc_genSPK_len]; decide)) fun rSpk => ?_
  cases rSpk with
  | bundleResp bnd =>
      dsimp only; split_ifs with hlen
      · have hOne : ∀ s : Fin benchmarkSetup.N_send_no_opk,
            AllQueriesFit benchmarkN (runOneSessionReassoc ℓ s bnd) := fun s => by
          unfold runOneSessionReassoc
          have hInitLen : (BitCodec.encode (α := (BhKeygenCliGA benchmarkSetup ℓ).Domain)
              (.inl (.inl (.initiateNoOPK prin0 s bnd)))).length ≤ benchmarkN := by
            rw [enc_initiateNoOPK_len]; have := enc_fin4_le_six s; unfold maxBundleRespBits at hlen; unfold benchmarkN; omega
          refine allQueriesFit_bind (allQueriesFit_query _ hInitLen) fun _ =>
            allQueriesFit_bind (allQueriesFit_query _ (le_trans (enc_startDR_len ℓ s) (by decide))) fun _ =>
            allQueriesFit_bind (allQueriesFit_unif 255) fun r => ?_
          have hLoop : ∀ j k, AllQueriesFit benchmarkN (injectLoopReassoc ℓ s.val r.val j k) := fun j k => by
            induction k generalizing j with
            | zero => exact allQueriesFit_pure ()
            | succ k ih => exact allQueriesFit_bind (allQueriesFit_query _ (le_trans (enc_injectA_len ℓ s _) (by decide))) fun _ => ih (j + 1)
          exact hLoop 0 64
        exact allQueriesFit_bind (hOne sendIdx0) fun _ =>
          allQueriesFit_bind (hOne sendIdx1) fun _ =>
            allQueriesFit_bind (hOne sendIdx2) fun _ => allQueriesFit_pure false
      · exact allQueriesFit_pure false
  | _ => exact allQueriesFit_pure false

end BugInjection.Proofs.Computational.Tier2.VerifyMacSkipAdv
