/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementSession
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.KemFailFind
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
import Computational.Proofs.SpecLemmas.Session.GameRCoinLogged
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
public import ToMathlib.MeasureTheory.Measure.Bool
import ProofLib.Solvers
import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false

/-!
# SPQR V1 braid tracker and halted `SM.gameR` bridge

**Checked by Lean.**

Defines the per-session SPQR V1 braid tracker (`KemFailTrackState`, `KemFailSessionTrack`) and
tracker-halted `SM.gameR` (`gameRTrackHalted`), and proves online bad-event and `boolBias`
transfer bounds from `SM.gameR` via `gameRCoinLogged`.
-/

namespace Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge

open MeasureTheory (Measure IsProbabilityMeasure)
open OracleComp OracleSpec
open scoped ENNReal
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey RootKey ShaCompress)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionScheme)
open CryptoGames.SM (Adversary ConfigR GameState RecvResult challImpl challR corrR deliverR
  gameR initState injectR oracleImplR runR samIfNec spec transmitImpl transmitR)
open CryptoVerification.E2E (Bytes SampledSessionKey SMSchemeRM challRM configRefuseEarlyBobCorr
  deliverRM gameRCoinLogged injectRM liftStateT oracleImplRM paramsIdsWithSpqr sessionKemFailProb
  sessionSchemeFixedSpk smSchemeCoinLogged transmitRM)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Epoch MlKem coinBytes coinBytes_length
  spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.InSync (Msg Seed St freshDec)
open CryptoVerification.SpqrV1Sync.Braid (EncRand authNext coinEquiv ekSide encRandOf nextCoins
  noneMsg)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain (coinEquiv_apply nextCoins_init_coin
  nextCoins_seed_coin)
open Computational.Proofs.SpecLemmas.Session.GameRCoinLogged (AgreeInv AgreeInvS1 ProjStateEq
  ProjStateEqS1 boolBias_le_add_two_mul_of_boolDist_le boolDist_fst_le_prEvent_of_good_le
  fst_gameRCoinLogged gameRCoinLogged_eq_state liftM_state_run liftStateT_run_state
  prEvent_le_of_support_imp smSchemeCoinState stateT_run_modify)

attribute [local supp_simp]
  mem_support_bind_iff support_pure Set.mem_singleton_iff
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set StateT.run_lift
  StateT.run_monadLift monadLift_self liftM_state_run liftStateT_run_state stateT_run_modify

/-! ## Braid tracker and tracker-halted `SM.gameR` -/

@[expose] def kemBraidParty : Party → CryptoVerification.SpqrV1Sync.Braid.Party
  | .A => .a
  | .B => .b

/-- Per-session SPQR V1 braid tracker monitoring cross-party `(seed, encRandOf r)` pairs. -/
structure KemFailTrackState (F : ShaCompress) where
  e : Epoch
  auth : Authenticator
  c : CryptoVerification.SpqrV1Sync.Braid.Coins
  st : Party → St F
  sentB : List (Msg × BitVec 32)
  sendCtr : Party → ℕ → ℕ
  cand : Option (List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 32)

/-- Pairs `KemFailTrackState F` with the prepend-only `(wire, sender)` history of honest sends. -/
abbrev KemFailSessionTrack (F : ShaCompress) (C : Type) : Type :=
  KemFailTrackState F × List (C × Party)

@[expose] def initKemFailTrack (F : ShaCompress) (k : BitVec 256) : KemFailTrackState F :=
  let auth₀ := Authenticator.new F (keyToBytes32 k) 1#64
  let stA₀ : St F := .keysUnsampled { uc := { epoch := 1#64, auth := auth₀ } }
  let stB₀ : St F := .noHeaderReceived
    { uc := { epoch := 1#64, auth := auth₀ }, receiving_hdr := freshDec 96 }
  { e := 1#64
    auth := auth₀
    c := .init
    st := fun Q => match Q with | .A => stA₀ | .B => stB₀
    sentB := []
    sendCtr := fun _ _ => 0
    cand := none }

@[expose] def initKemFailSessionTrack (F : ShaCompress) (C : Type) (k : BitVec 256) :
    KemFailSessionTrack F C :=
  (initKemFailTrack F k, [])

/-- Advances `KemFailTrackState` on a send by `Q`, latching `cand` if encapsulation fails. -/
@[expose] def stepKemFailSend (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F) (Q : Party)
    (r : BitVec 512) : KemFailTrackState F :=
  let cand' :=
    match tr.cand with
    | some p => some p
    | none =>
      if ekSide tr.e != kemBraidParty Q then
        match tr.c, tr.st Q with
        | .seed s, .headerReceived _ =>
          if K.honestExchangeFails s (encRandOf r) then some (s, encRandOf r) else none
        | _, _ => none
      else none
  match (tr.st Q).send K (coinBytes r) with
  | .ok (out, _) =>
    let E := out.msg.epoch.toNat - 1
    let n := tr.sendCtr Q E
    { tr with
      c := nextCoins F tr.c (tr.st Q) (coinBytes r)
      st := Function.update tr.st Q out.state
      sentB := tr.sentB ++ [(out.msg, BitVec.ofNat 32 (n + 1))]
      sendCtr := Function.update tr.sendCtr Q (Function.update (tr.sendCtr Q) E (n + 1))
      cand := cand' }
  | .error _ => { tr with cand := cand' }

/-- Advances `KemFailTrackState` on an accepted delivery of honest send `j` to `Q`. -/
@[expose] def stepKemFailDeliver (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F) (Q : Party)
    (j : ℕ) : KemFailTrackState F :=
  match tr.sentB[j]? with
  | none => tr
  | some (m, _) =>
    match (tr.st Q).recv K m with
    | .ok out =>
      let tr1 := { tr with st := Function.update tr.st Q out.state }
      if m = noneMsg (tr.e + 1#64) then
        match tr.c with
        | .both s r =>
          { tr1 with e := tr.e + 1#64, auth := authNext F K tr.e tr.auth s r, c := .init }
        | _ => tr1
      else tr1
    | .error _ => tr

/-- Tracker-halted `transmit` oracle latching `cand` and returning `none` when `stepKemFailSend` fails. -/
@[expose] def transmitRTrackHalted {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let (tr, honestWires) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr with cand := tr'.cand }, honestWires))
        return none
      else
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
        StateT.lift (set (tr', (out.2, P) :: honestWires))
        return some out.2

/-- Tracker-halted `chall` oracle latching `cand` and returning `none` when `stepKemFailSend` fails. -/
@[expose] def challRTrackHalted {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let (tr, honestWires) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr with cand := tr'.cand }, honestWires))
        return none
      else
        let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
        StateT.lift (set (tr', (out.2, P) :: honestWires))
        return some out.2

/-- Tracker-halted `deliver` oracle advancing `stepKemFailDeliver` upon accepted honest deliveries. -/
@[expose] def deliverRTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨Q, w⟩ => do
    let (_, honestWires) ← StateT.lift get
    let j? := honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
    let res ← liftStateT (deliverR sm cfg (Q, w))
    match res, j? with
    | some (.accepted _ _ _), some j =>
      StateT.lift (modify fun ⟨tr, hw⟩ => (stepKemFailDeliver F K tr Q j, hw))
    | _, _ => pure ()
    return res

@[expose] def oracleImplRTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg (BitVec 512) C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  transmitRTrackHalted F K sm Δ qep cfg + challRTrackHalted F K sm Δ qep cfg +
    deliverRTrackHalted F K sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp))) +
    ((fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)))

@[expose] def runRTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (b : Bool) (A : Adversary St Msg (BitVec 512) C) :
    ProbComp ((Bool × GameState St Msg C) × KemFailSessionTrack F C) := do
  let k ← ($ᵗ Key : ProbComp Key)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRTrackHalted F K sm Δ qep cfg
  ((simulateQ impl A).run (initState sm.sendPart k b)).run (initKemFailTrack F (pqrOf k), [])

/-- Tracker-halted `SM.gameR` returning `(b == b' || s.win, stTrack)`. -/
@[expose] def gameRTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    ProbComp (Bool × KemFailSessionTrack F C) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let k ← ($ᵗ Key : ProbComp Key)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRTrackHalted F K sm Δ qep cfg
  let ((b', s), stTrack) ←
    ((simulateQ impl A).run (initState sm.sendPart k b)).run (initKemFailTrack F (pqrOf k), [])
  return (b == b' || s.win, stTrack)

abbrev sampledSessionPqrOf (k : SampledSessionKey) : BitVec 256 := k.2.2

abbrev libsignalSessionPqrOf (k : RootKey × BitVec 256 × BitVec 256 × BitVec 256) : BitVec 256 :=
  k.2.2.2

theorem gameRTrackHalted_eq_bind_runRTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    gameRTrackHalted pqrOf F K sm Δ qep cfg A =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ((b', s), stTrack) ← runRTrackHalted pqrOf F K sm Δ qep cfg b A
        return (b == b' || s.win, stTrack)) := by
  simp [gameRTrackHalted, runRTrackHalted]

/-! ## `KemTrackLoggedInv` -/

theorem tapePairFails_coinBytes (K : MlKem) (r₁ r₂ : BitVec 512) :
    K.tapePairFails (coinBytes r₁) (coinBytes r₂) =
      K.honestExchangeFails (coinEquiv r₁) (encRandOf r₂) := by
  have h₁ := coinBytes_length r₁; have h₂ := coinBytes_length r₂
  simp only [MlKem.tapePairFails, h₁, h₂, ↓reduceDIte]
  rw [show (⟨coinBytes r₁, h₁⟩ : Seed) = coinEquiv r₁ from
        List.Vector.eq _ _ (coinEquiv_apply r₁).symm,
    show (⟨(coinBytes r₂).take 32, by simp [h₂]⟩ : EncRand) = encRandOf r₂ from
        List.Vector.eq _ _ rfl]

theorem kemFailBad_of_honestExchangeFails_coinEquiv (K : MlKem) (log : List (BitVec 512))
    {r₁ r₂ : BitVec 512} (hr₁ : r₁ ∈ log) (hr₂ : r₂ ∈ log)
    (hfail : K.honestExchangeFails (coinEquiv r₁) (encRandOf r₂) = true) :
    K.KemFailBad (log.map coinBytes) = true := by
  simp only [MlKem.KemFailBad, List.any_eq_true, List.mem_map]
  exact ⟨_, ⟨r₁, hr₁, rfl⟩, _, ⟨r₂, hr₂, rfl⟩, (tapePairFails_coinBytes K r₁ r₂).trans hfail⟩

theorem kemFailBad_mono_subset {K : MlKem} {l₁ l₂ : List (List (BitVec 8))}
    (hsub : ∀ t ∈ l₁, t ∈ l₂) (hbad : K.KemFailBad l₁ = true) : K.KemFailBad l₂ = true := by
  simp only [MlKem.KemFailBad, List.any_eq_true] at hbad ⊢
  rcases hbad with ⟨t₁, ht₁, t₂, ht₂, hf⟩
  exact ⟨t₁, hsub t₁ ht₁, t₂, hsub t₂ ht₂, hf⟩

theorem kemFailBad_mono (K : MlKem) {l₁ l₂ : List (List (BitVec 8))}
    (hbad : K.KemFailBad l₁ = true) : K.KemFailBad (l₁ ++ l₂) = true :=
  kemFailBad_mono_subset (fun _ ht => List.mem_append_left l₂ ht) hbad

/-- Invariant tying `KemFailTrackState` (`tr.c` and `tr.cand`) to a send-coin log `log`. -/
structure KemTrackLoggedInv {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) (log : List (BitVec 512)) : Prop where
  seed_mem : ∀ s, tr.c = .seed s → ∃ r₁ ∈ log, s = coinEquiv r₁
  cand_mem : ∀ p, tr.cand = some p →
    ∃ r₁ ∈ log, ∃ r₂ ∈ log,
      p = (coinEquiv r₁, encRandOf r₂) ∧ K.honestExchangeFails p.1 p.2 = true

theorem kemTrackLoggedInv_init (F : ShaCompress) (K : MlKem) (pqrKey : BitVec 256) :
    KemTrackLoggedInv K (initKemFailTrack F pqrKey) [] :=
  ⟨fun _ hs => by simp [initKemFailTrack] at hs, fun _ hc => by simp [initKemFailTrack] at hc⟩

theorem kemTrackLoggedInv_mono {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log log' : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (hsub : ∀ r ∈ log, r ∈ log') :
    KemTrackLoggedInv K tr log' where
  seed_mem s hs := let ⟨r₁, hr₁, hEq⟩ := hinv.seed_mem s hs; ⟨r₁, hsub r₁ hr₁, hEq⟩
  cand_mem p hp := let ⟨r₁, hr₁, r₂, hr₂, hEq, hf⟩ := hinv.cand_mem p hp
    ⟨r₁, hsub r₁ hr₁, r₂, hsub r₂ hr₂, hEq, hf⟩

theorem nextCoins_seed_mem {F : ShaCompress} {c : CryptoVerification.SpqrV1Sync.Braid.Coins}
    {st : St F} {log : List (BitVec 512)} (r : BitVec 512)
    (hseed : ∀ s, c = .seed s → ∃ r₁ ∈ log, s = coinEquiv r₁)
    {s' : Seed} (hs' : nextCoins F c st (coinBytes r) = .seed s') :
    ∃ r₁ ∈ log ++ [r], s' = coinEquiv r₁ := by
  cases c with
  | init => cases st with
    | keysUnsampled ku =>
      rw [nextCoins_init_coin F r (.keysUnsampled ku) ⟨ku, rfl⟩] at hs'; cases hs'
      exact ⟨r, by simp, rfl⟩
    | _ => simp [nextCoins] at hs'
  | seed s => cases st with
    | headerReceived hr =>
      rw [nextCoins_seed_coin F s r (.headerReceived hr) ⟨hr, rfl⟩] at hs'; cases hs'
    | _ =>
      simp [nextCoins] at hs'; subst hs'
      obtain ⟨r₁, hr₁, hEq⟩ := hseed s rfl
      exact ⟨r₁, List.mem_append_left _ hr₁, hEq⟩
  | both _ _ => simp [nextCoins] at hs'

theorem stepKemFailSend_cand_mem {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (Q : Party) (r : BitVec 512)
    {p : Seed × EncRand} (hp : (stepKemFailSend F K tr Q r).cand = some p) :
    ∃ r₁ ∈ log ++ [r], ∃ r₂ ∈ log ++ [r],
      p = (coinEquiv r₁, encRandOf r₂) ∧ K.honestExchangeFails p.1 p.2 = true := by
  have hcand : (stepKemFailSend F K tr Q r).cand = match tr.cand with
      | some p => some p
      | none => if ekSide tr.e != kemBraidParty Q then match tr.c, tr.st Q with
        | .seed s, .headerReceived _ =>
          if K.honestExchangeFails s (encRandOf r) then some (s, encRandOf r) else none
        | _, _ => none else none := by
    unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes r) <;> rfl
  rw [hcand] at hp
  cases htc : tr.cand with
  | some p₀ =>
    rw [htc] at hp
    obtain ⟨r₁, hr₁, r₂, hr₂, hEq, hf⟩ := hinv.cand_mem p₀ htc
    cases hp
    exact ⟨r₁, List.mem_append_left _ hr₁, r₂, List.mem_append_left _ hr₂, hEq, hf⟩
  | none =>
    rw [htc] at hp
    by_cases hek : (ekSide tr.e != kemBraidParty Q) = true
    · simp only [hek, ↓reduceIte] at hp
      cases hc : tr.c <;> rw [hc] at hp
      · cases hp
      · rename_i s
        cases hst : tr.st Q <;> rw [hst] at hp <;> try cases hp
        by_cases hf : K.honestExchangeFails s (encRandOf r) = true
        · have hp' : (s, encRandOf r) = p := by simpa [hf] using hp
          subst hp'; obtain ⟨r₁, hr₁, rfl⟩ := hinv.seed_mem s hc
          exact ⟨r₁, List.mem_append_left _ hr₁, r, by simp, rfl, hf⟩
        · simp [hf] at hp
      · cases hp
    · simp [hek] at hp

theorem kemTrackLoggedInv_stepKemFailSend {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (Q : Party) (r : BitVec 512) :
    KemTrackLoggedInv K (stepKemFailSend F K tr Q r) (log ++ [r]) where
  seed_mem s' hs' := by
    unfold stepKemFailSend at hs'
    cases hsend : (tr.st Q).send K (coinBytes r) with
    | error _ =>
      simp only [hsend] at hs'
      obtain ⟨r₁, hr₁, hEq⟩ := hinv.seed_mem s' hs'
      exact ⟨r₁, List.mem_append_left _ hr₁, hEq⟩
    | ok val =>
      rcases val with ⟨out, _⟩; simp only [hsend] at hs'
      exact nextCoins_seed_mem r hinv.seed_mem hs'
  cand_mem _ hp := stepKemFailSend_cand_mem hinv Q r hp

theorem kemTrackLoggedInv_stepKemFailSend_candOnly {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (Q : Party) (r : BitVec 512) :
    KemTrackLoggedInv K { tr with cand := (stepKemFailSend F K tr Q r).cand } (log ++ [r]) where
  seed_mem s' hs' := let ⟨r₁, hr₁, hEq⟩ := hinv.seed_mem s' hs'; ⟨r₁, List.mem_append_left _ hr₁, hEq⟩
  cand_mem _ hp := stepKemFailSend_cand_mem hinv Q r hp

theorem stepKemFailDeliver_cand {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) :
    (stepKemFailDeliver F K tr Q j).cand = tr.cand := by
  unfold stepKemFailDeliver
  split <;> [rfl; (split <;> [(dsimp only; split <;> [(split <;> rfl); rfl]); rfl])]

theorem stepKemFailDeliver_c_eq_seed {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {Q : Party} {j : ℕ} {s' : Seed}
    (hs' : (stepKemFailDeliver F K tr Q j).c = .seed s') : tr.c = .seed s' := by
  unfold stepKemFailDeliver at hs'
  split at hs' <;> [exact hs'; (split at hs' <;>
    [(dsimp only at hs'; split at hs' <;> [(split at hs' <;> [cases hs'; exact hs']); exact hs']); exact hs'])]

theorem kemTrackLoggedInv_stepKemFailDeliver {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (Q : Party) (j : ℕ) :
    KemTrackLoggedInv K (stepKemFailDeliver F K tr Q j) log :=
  ⟨fun s' hs' => hinv.seed_mem s' (stepKemFailDeliver_c_eq_seed hs'),
   fun p hp => hinv.cand_mem p (stepKemFailDeliver_cand K tr Q j ▸ hp)⟩

/-- Under `KemTrackLoggedInv`, `tr.cand.isSome` implies `K.KemFailBad (log.map coinBytes)`. -/
theorem kemFailBad_of_kemTrackLoggedInv {F : ShaCompress} {K : MlKem}
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (hcand : tr.cand.isSome = true) :
    K.KemFailBad (log.map coinBytes) = true := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hcand
  obtain ⟨r₁, hr₁, r₂, hr₂, rfl, hfail⟩ := hinv.cand_mem p hp
  exact kemFailBad_of_honestExchangeFails_coinEquiv K log hr₁ hr₂ hfail

theorem cand_eq_none_of_kemTrackLoggedInv {F : ShaCompress} (K : MlKem)
    {tr : KemFailTrackState F} {log : List (BitVec 512)}
    (hinv : KemTrackLoggedInv K tr log) (hgood : K.KemFailBad (log.map coinBytes) = false) :
    tr.cand = none := by
  cases hc : tr.cand with
  | none => rfl
  | some _ =>
    have hbad := kemFailBad_of_kemTrackLoggedInv hinv (by simp [hc])
    rw [hgood] at hbad; cases hbad

/-! ## Ghost-coupled online agreement -/

private abbrev TL (F : ShaCompress) (C : Type) : Type :=
  KemFailSessionTrack F C × List (BitVec 512)

private theorem deliverRM_smSchemeCoinState_eq {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party × C) :
    deliverRM (smSchemeCoinState sm) cfg q = liftStateT (deliverR sm cfg q) := by
  rcases q with ⟨P, c⟩; ext s log
  rw [liftStateT_run_state]; unfold deliverRM deliverR smSchemeCoinState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  cases s.inTransit P.other c with
  | none => simp
  | some r =>
    dsimp only; simp only [StateT.run_bind, StateT.run_lift, liftM_state_run, bind_assoc, pure_bind]
    congr 1; funext rc
    cases sm.receive (s.st P) c rc with
    | none => split_ifs <;> simp [StateT.run_map]
    | some x => rcases x with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [StateT.run_map]

private theorem injectRM_smSchemeCoinState_eq {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : Party × C) :
    injectRM (smSchemeCoinState sm) Δ qep cfg q = liftStateT (injectR sm Δ qep cfg q) := by
  rcases q with ⟨P, c⟩; ext s log
  rw [liftStateT_run_state]; unfold injectRM injectR smSchemeCoinState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c)) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_bind,
      StateT.run_lift, liftM_state_run, bind_assoc]
  congr 1; funext rc
  cases sm.receive (s.st P) c rc with
  | none => simp
  | some x => rcases x with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [StateT.run_map]

private def sendStepGhost {Key St Msg RCoins C : Type} (halted : Bool)
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ : ℕ) (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool) :
    StateT (GameState St Msg C) (StateT (TL F C) ProbComp) (Option C) := do
  let ((tr, honestWires), log) ← StateT.lift get
  let tr' := stepKemFailSend F K tr P coins
  if halted && tr'.cand.isSome then
    StateT.lift (set (({ tr with cand := tr'.cand }, honestWires), log ++ [coins]))
    return none
  else
    let out := sm.send (s₁.st P) m coins
    set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
    StateT.lift (set ((tr', (out.2, P) :: honestWires), log ++ [coins]))
    return some out.2

private def transmitRGhost {Key St Msg RCoins C : Type} (halted : Bool)
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)) :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ => sendStepGhost halted F K sm Δ P s₁ m coins false

private def challRGhost {Key St Msg RCoins C : Type} (halted : Bool)
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
      sendStepGhost halted F K sm Δ P s₁ m coins true

private def deliverRGhost {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)) :=
  fun ⟨Q, w⟩ => do
    let ((_, honestWires), _) ← StateT.lift get
    let j? := honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
    let res ← liftStateT (deliverR sm cfg (Q, w))
    match res, j? with
    | some (.accepted _ _ _), some j =>
      StateT.lift (modify fun ⟨⟨tr, hw⟩, log⟩ => ((stepKemFailDeliver F K tr Q j, hw), log))
    | _, _ => pure ()
    return res

private def oracleImplRGhost {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (halted : Bool) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg (BitVec 512) C)
      (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)) :=
  transmitRGhost halted F K sm Δ qep cfg + challRGhost halted F K sm Δ qep cfg +
    deliverRGhost F K sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (TL F C) ProbComp))) +
    ((fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)))

private theorem projStateEqS1_oracleImplRGhostLogged {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) :
    ProjStateEqS1 Prod.snd (oracleImplRGhost false F K sm Δ qep cfg q)
      (oracleImplRM (smSchemeCoinState sm) Δ qep cfg q) := by
  have hstep : ∀ (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool),
      ProjStateEqS1 Prod.snd (sendStepGhost false F K sm Δ P s₁ m coins isChal)
        (do let out ← StateT.lift ((smSchemeCoinState sm).send (s₁.st P) m coins)
            set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
            return some out.2) := by
    rintro P s₁ m coins isChal s₀ ⟨⟨tr, hw⟩, log⟩
    simp [sendStepGhost, smSchemeCoinState, StateT.run_bind, StateT.run_lift,
      StateT.run_get, StateT.run_set, StateT.run_map]; dsimp [StateT.run]; simp
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change ProjStateEqS1 Prod.snd (transmitRGhost false F K sm Δ qep cfg (P, m, r))
      (transmitRM (smSchemeCoinState sm) Δ qep cfg (P, m, r))
    unfold transmitRGhost transmitRM; dsimp only
    exact ProjStateEqS1.sendGuard Prod.snd Δ qep cfg P r _ _ fun _ s₁ cb => hstep P s₁ m cb.1 false
  · change ProjStateEqS1 Prod.snd (challRGhost false F K sm Δ qep cfg (P, m₀, m₁, r))
      (challRM (smSchemeCoinState sm) Δ qep cfg (P, m₀, m₁, r))
    unfold challRGhost challRM; dsimp only
    refine ProjStateEqS1.sendGuard Prod.snd Δ qep cfg P r _ _ fun s s₁ cb => ?_
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · exact hstep P s₁ _ cb.1 true
    · exact ProjStateEqS1.pure Prod.snd _
  · change ProjStateEqS1 Prod.snd (deliverRGhost F K sm cfg (Q, w))
      (deliverRM (smSchemeCoinState sm) cfg (Q, w))
    rw [deliverRM_smSchemeCoinState_eq]; rintro s₀ ⟨⟨tr₀, hw₀⟩, log₀⟩; unfold deliverRGhost
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext ⟨res, s₁⟩
    cases res with
    | none => simp
    | some rr =>
      cases rr
      · simp
      · cases hw₀.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
          simp [StateT.run_lift, StateT.run_map]
  · change ProjStateEqS1 Prod.snd (liftStateT (injectR sm Δ qep cfg (Q, w)))
      (injectRM (smSchemeCoinState sm) Δ qep cfg (Q, w))
    rw [injectRM_smSchemeCoinState_eq]; exact ProjStateEqS1.liftStateT Prod.snd _
  · exact ProjStateEqS1.liftStateT Prod.snd _

private theorem projStateEqS1_oracleImplRGhostHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) :
    ProjStateEqS1 Prod.fst (oracleImplRGhost true F K sm Δ qep cfg q)
      (oracleImplRTrackHalted F K sm Δ qep cfg q) := by
  have hstep : ∀ (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool),
      ProjStateEqS1 Prod.fst (sendStepGhost true F K sm Δ P s₁ m coins isChal)
        (do let (tr, honestWires) ← StateT.lift get
            let tr' := stepKemFailSend F K tr P coins
            if tr'.cand.isSome then
              StateT.lift (set ({ tr with cand := tr'.cand }, honestWires)); return none
            else
              let out := sm.send (s₁.st P) m coins
              set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChal)
              StateT.lift (set (tr', (out.2, P) :: honestWires)); return some out.2) := by
    rintro P s₁ m coins isChal s₀ ⟨⟨tr, hw⟩, log⟩
    simp only [sendStepGhost, Bool.true_and, StateT.run_bind, StateT.run_lift, StateT.run_get,
      pure_bind, bind_assoc]
    cases (stepKemFailSend F K tr P coins).cand.isSome <;>
      simp [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_map]
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change ProjStateEqS1 Prod.fst (transmitRGhost true F K sm Δ qep cfg (P, m, r))
      (transmitRTrackHalted F K sm Δ qep cfg (P, m, r))
    unfold transmitRGhost transmitRTrackHalted; dsimp only
    exact ProjStateEqS1.sendGuard Prod.fst Δ qep cfg P r _ _ fun _ s₁ cb => hstep P s₁ m cb.1 false
  · change ProjStateEqS1 Prod.fst (challRGhost true F K sm Δ qep cfg (P, m₀, m₁, r))
      (challRTrackHalted F K sm Δ qep cfg (P, m₀, m₁, r))
    unfold challRGhost challRTrackHalted; dsimp only
    refine ProjStateEqS1.sendGuard Prod.fst Δ qep cfg P r _ _ fun s s₁ cb => ?_
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hstep P s₁ _ cb.1 true
    · exact ProjStateEqS1.pure Prod.fst _
  · change ProjStateEqS1 Prod.fst (deliverRGhost F K sm cfg (Q, w))
      (deliverRTrackHalted F K sm cfg (Q, w))
    rintro s₀ ⟨⟨tr₀, hw₀⟩, log₀⟩; unfold deliverRGhost deliverRTrackHalted
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext ⟨res, s₁⟩
    cases res with
    | none => simp
    | some rr =>
      cases rr
      · simp
      · cases hw₀.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
          simp [StateT.run_lift, StateT.run_map]
  · exact ProjStateEqS1.liftStateT Prod.fst _
  · exact ProjStateEqS1.liftStateT Prod.fst _

private abbrev invTL {F : ShaCompress} {C : Type} (K : MlKem) (tl : TL F C) : Prop :=
  KemTrackLoggedInv K tl.1.1 tl.2

private abbrev goodTL {F : ShaCompress} {C : Type} (K : MlKem) (tl : TL F C) : Prop :=
  K.KemFailBad (tl.2.map coinBytes) = false

private theorem bad_append_coin {K : MlKem} {log : List (BitVec 512)} (coins : BitVec 512)
    (hbad : ¬ K.KemFailBad (log.map coinBytes) = false) :
    ¬ K.KemFailBad ((log ++ [coins]).map coinBytes) = false := by
  have htrue : K.KemFailBad ((log ++ [coins]).map coinBytes) = true := by
    simpa [List.map_append] using
      kemFailBad_mono K (l₂ := [coinBytes coins]) (Bool.eq_true_of_not_eq_false hbad)
  rw [htrue]; decide

private theorem agreeInvS1_send_step {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ : ℕ) (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool) :
    AgreeInvS1 (invTL K) (goodTL K)
      (sendStepGhost false F K sm Δ P s₁ m coins isChal)
      (sendStepGhost true F K sm Δ P s₁ m coins isChal) := by
  intro s₀
  refine
    { inv₁ := fun ⟨⟨tr, hw⟩, log⟩ hinv _ _ => by
        have := kemTrackLoggedInv_stepKemFailSend hinv P coins
        supp_solve [sendStepGhost]
      inv₂ := fun ⟨⟨tr, hw⟩, log⟩ hinv _ _ => by
        have h1 := kemTrackLoggedInv_stepKemFailSend hinv P coins
        have h2 := kemTrackLoggedInv_stepKemFailSend_candOnly hinv P coins
        cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
          supp_solve [sendStepGhost, hc]
      pres₁ := fun ⟨⟨tr, hw⟩, log⟩ _ hbad _ _ => by
        have := bad_append_coin (K := K) coins hbad
        supp_solve [sendStepGhost, goodTL]
      pres₂ := fun ⟨⟨tr, hw⟩, log⟩ _ hbad _ _ => by
        have := bad_append_coin (K := K) coins hbad
        cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
          supp_solve [sendStepGhost, goodTL, hc]
      agree := fun ⟨⟨tr, hw⟩, log⟩ hinv _ p => by
        have hinv' := kemTrackLoggedInv_stepKemFailSend hinv P coins
        by_cases hg' : K.KemFailBad ((log ++ [coins]).map coinBytes) = false
        · have hc : (stepKemFailSend F K tr P coins).cand.isSome = false := by
            simp [cand_eq_none_of_kemTrackLoggedInv K hinv' hg']
          simp only [sendStepGhost, Bool.false_and, Bool.true_and, StateT.run_bind, StateT.run_lift,
            StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hc,
            Bool.false_eq_true, ↓reduceIte]
        · cases hc : (stepKemFailSend F K tr P coins).cand.isSome
          · simp only [sendStepGhost, Bool.false_and, Bool.true_and, StateT.run_bind, StateT.run_lift,
              StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hc,
              Bool.false_eq_true, ↓reduceIte]
          · rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
                have := h.2; supp_solve [sendStepGhost, goodTL, hc]),
              prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
                have := h.2; supp_solve [sendStepGhost, goodTL, hc])] }

private theorem stepKemFailSend_cand_ne_none_of_ne_none {F : ShaCompress} (K : MlKem)
    {tr : KemFailTrackState F} (h : tr.cand ≠ none) (Q : Party) (r : BitVec 512) :
    (stepKemFailSend F K tr Q r).cand ≠ none := by
  cases hc : tr.cand with
  | none => exact absurd hc h
  | some p => unfold stepKemFailSend; cases (tr.st Q).send K (coinBytes r) <;> simp [hc]

private theorem agreeCandS1_send_step {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ : ℕ) (P : Party) (s₁ : GameState St Msg C) (m : Msg) (coins : BitVec 512) (isChal : Bool) :
    AgreeInvS1 (fun _ : TL F C => True) (fun tl => tl.1.1.cand = none)
      (sendStepGhost false F K sm Δ P s₁ m coins isChal)
      (sendStepGhost true F K sm Δ P s₁ m coins isChal) := by
  intro s₀
  refine
    { inv₁ := fun _ _ _ _ => trivial
      inv₂ := fun _ _ _ _ => trivial
      pres₁ := fun ⟨⟨tr, hw⟩, log⟩ _ hb _ _ => by
        have := stepKemFailSend_cand_ne_none_of_ne_none K hb P coins; supp_solve [sendStepGhost]
      pres₂ := fun ⟨⟨tr, hw⟩, log⟩ _ hb _ _ => by
        have hne := stepKemFailSend_cand_ne_none_of_ne_none K hb P coins
        have his : (stepKemFailSend F K tr P coins).cand.isSome = true :=
          Option.isSome_iff_ne_none.mpr hne
        supp_solve [sendStepGhost, his]
      agree := fun ⟨⟨tr, hw⟩, log⟩ _ _ p => by
        cases hc : (stepKemFailSend F K tr P coins).cand.isSome with
        | false =>
          simp only [sendStepGhost, Bool.false_and, Bool.true_and, StateT.run_bind, StateT.run_lift,
            StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hc,
            Bool.false_eq_true, ↓reduceIte]
        | true =>
          have hne : (stepKemFailSend F K tr P coins).cand ≠ none :=
            Option.isSome_iff_ne_none.mp hc
          rw [prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
                have := h.2; supp_solve [sendStepGhost, hc]),
            prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => by
                have := h.2; supp_solve [sendStepGhost, hc])] }

private theorem agreeInvS1_oracleImplRGhost {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (inv good : TL F C → Prop)
    (hsend : ∀ P s₁ m coins isChal, AgreeInvS1 inv good
      (sendStepGhost false F K sm Δ P s₁ m coins isChal)
      (sendStepGhost true F K sm Δ P s₁ m coins isChal))
    (hdelInv : ∀ Q j tl, inv tl → inv ((stepKemFailDeliver F K tl.1.1 Q j, tl.1.2), tl.2))
    (hdelPres : ∀ Q j tl, inv tl → ¬ good tl →
      ¬ good ((stepKemFailDeliver F K tl.1.1 Q j, tl.1.2), tl.2))
    (q : (spec St Msg (BitVec 512) C).Domain) :
    AgreeInvS1 inv good
      (oracleImplRGhost false F K sm Δ qep cfg q)
      (oracleImplRGhost true F K sm Δ qep cfg q) := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change AgreeInvS1 inv good
      (transmitRGhost false F K sm Δ qep cfg (P, m, r))
      (transmitRGhost true F K sm Δ qep cfg (P, m, r))
    unfold transmitRGhost; dsimp only
    exact AgreeInvS1.sendGuard inv good Δ qep cfg P r _ _ fun _ s₁ cb =>
      hsend P s₁ m cb.1 false
  · change AgreeInvS1 inv good
      (challRGhost false F K sm Δ qep cfg (P, m₀, m₁, r))
      (challRGhost true F K sm Δ qep cfg (P, m₀, m₁, r))
    unfold challRGhost; dsimp only
    refine AgreeInvS1.sendGuard inv good Δ qep cfg P r _ _ fun s s₁ cb => ?_
    cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hsend P s₁ _ cb.1 true
    · exact AgreeInvS1.pure _ _ _
  · change AgreeInvS1 inv good
      (deliverRGhost F K sm cfg (Q, w)) (deliverRGhost F K sm cfg (Q, w))
    unfold deliverRGhost
    refine AgreeInvS1.bind (AgreeInvS1.lift (AgreeInv.get _ _)) fun ⟨⟨_, honestWires⟩, _⟩ => ?_
    refine AgreeInvS1.bind (AgreeInvS1.liftStateT _ _ _) fun res => ?_
    cases res with
    | none => exact AgreeInvS1.bind (AgreeInvS1.pure _ _ ()) fun _ => AgreeInvS1.pure _ _ _
    | some rr =>
      cases rr
      · exact AgreeInvS1.bind (AgreeInvS1.pure _ _ ()) fun _ => AgreeInvS1.pure _ _ _
      · cases honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
        | none => exact AgreeInvS1.bind (AgreeInvS1.pure _ _ ()) fun _ => AgreeInvS1.pure _ _ _
        | some j =>
          refine AgreeInvS1.bind (AgreeInvS1.lift (AgreeInv.modify _
            (fun tl hinv => hdelInv Q j tl hinv) (fun tl hinv hb => hdelPres Q j tl hinv hb)))
            fun _ => AgreeInvS1.pure _ _ _
  · exact AgreeInvS1.liftStateT _ _ _
  · exact AgreeInvS1.liftStateT _ _ _

/-! ## Boolean distance and bias transfer -/

private theorem couple_gameRCoinLogged_trackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C)
    (inv good : TL F C → Prop) (R : ℝ≥0∞ → ℝ≥0∞ → Prop)
    (hL : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f g : α → ℝ≥0∞),
      (∀ x, R (f x) (g x)) → R (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ))
    (hsend : ∀ P s₁ m coins isChal, AgreeInvS1 inv good
      (sendStepGhost false F K sm Δ P s₁ m coins isChal)
      (sendStepGhost true F K sm Δ P s₁ m coins isChal))
    (hdelInv : ∀ Q j tl, inv tl → inv ((stepKemFailDeliver F K tl.1.1 Q j, tl.1.2), tl.2))
    (hdelPres : ∀ Q j tl, inv tl → ¬ good tl →
      ¬ good ((stepKemFailDeliver F K tl.1.1 Q j, tl.1.2), tl.2))
    (hinv₀ : ∀ k, inv ((initKemFailTrack F (pqrOf k), []), []))
    (hgood₀ : ∀ k, good ((initKemFailTrack F (pqrOf k), []), []))
    (pL : Bool × List (BitVec 512) → Prop) (pH : Bool × KemFailSessionTrack F C → Prop)
    (hrel : ∀ (mL mH : ProbComp (Bool × TL F C)),
      (∀ z ∈ support mL, inv z.2) → (∀ z ∈ support mH, inv z.2) →
      (∀ q : Bool × TL F C → Prop, Pr{let z ← mL}[q z ∧ good z.2] = Pr{let z ← mH}[q z ∧ good z.2]) →
      R Pr{let z ← mL}[pL (z.1, z.2.2)] Pr{let z ← mH}[pH (z.1, z.2.1)]) :
    R Pr{let z ← gameRCoinLogged sm Δ qep cfg A}[pL z]
      Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[pH z] := by
  rw [gameRCoinLogged_eq_state]; unfold gameRTrackHalted
  simp only [StateT.run_bind, liftM_state_run, bind_assoc, pure_bind]
  let : MeasurableSpace Bool := ⊤; let : MeasurableSpace Key := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine hL _ _ _ fun b => ?_
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine hL _ _ _ fun k => ?_
  let implG (halted : Bool) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (TL F C) ProbComp)) +
    oracleImplRGhost halted F K sm Δ qep cfg
  let implLog := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (List (BitVec 512)) ProbComp)) +
    oracleImplRM (smSchemeCoinState sm) Δ qep cfg
  let implHalt := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRTrackHalted F K sm Δ qep cfg
  let tl₀ : TL F C := ((initKemFailTrack F (pqrOf k), []), [])
  let gs₀ := initState sm.sendPart k b
  have hDropTrack : ProjStateEq Prod.snd
      (do let (b', s) ← (simulateQ (implG false) A).run gs₀; return (b == b' || s.win))
      (do let (b', s) ← (simulateQ implLog A).run gs₀; return (b == b' || s.win)) := by
    refine ProjStateEq.bind (ProjStateEqS1.simulateQ Prod.snd (implG false) implLog ?_ A gs₀)
      fun ⟨b', s⟩ => ProjStateEq.pure Prod.snd (b == b' || s.win)
    rintro (u | q)
    · exact ProjStateEqS1.lift (ProjStateEq.liftM Prod.snd _)
    · exact projStateEqS1_oracleImplRGhostLogged F K sm Δ qep cfg q
  have hSimHalt :
      (fun z => (z.1, z.2.1)) <$> ((simulateQ (implG true) A).run gs₀).run tl₀ =
        ((simulateQ implHalt A).run gs₀).run (initKemFailTrack F (pqrOf k), []) := by
    refine ProjStateEqS1.simulateQ Prod.fst (implG true) implHalt ?_ A gs₀ tl₀
    rintro (u | q)
    · exact ProjStateEqS1.lift (ProjStateEq.liftM Prod.fst _)
    · exact projStateEqS1_oracleImplRGhostHalted F K sm Δ qep cfg q
  have hAgree : AgreeInv inv good
      (do let (b', s) ← (simulateQ (implG false) A).run gs₀; return (b == b' || s.win))
      (do let (b', s) ← (simulateQ (implG true) A).run gs₀; return (b == b' || s.win)) := by
    refine AgreeInv.bind (AgreeInvS1.simulateQ (implG false) (implG true) ?_ A gs₀) fun ⟨b', s⟩ =>
      AgreeInv.pure _ _ (b == b' || s.win)
    rintro (u | q)
    · exact AgreeInvS1.lift (AgreeInv.liftM _ _ _)
    · exact agreeInvS1_oracleImplRGhost F K sm Δ qep cfg inv good hsend hdelInv hdelPres q
  let mGLog := (do let (b', s) ← (simulateQ (implG false) A).run gs₀; return (b == b' || s.win)).run tl₀
  let mGHalt := (do let (b', s) ← (simulateQ (implG true) A).run gs₀; return (b == b' || s.win)).run tl₀
  have hmap := hDropTrack tl₀
  conv at hmap => rhs; rw [StateT.run_bind]
  have heqR :
      (do
          let ((b', s), stTrack) ←
            ((simulateQ implHalt A).run gs₀).run (initKemFailTrack F (pqrOf k), [])
          return (b == b' || s.win, stTrack)) =
        (fun z : Bool × TL F C => (z.1, z.2.1)) <$> mGHalt := by
    rw [← hSimHalt]
    simp only [mGHalt, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
  rw [← hmap, prEvent_map, heqR, prEvent_map]
  exact hrel mGLog mGHalt (hAgree.inv₁ tl₀ (hinv₀ k)) (hAgree.inv₂ tl₀ (hinv₀ k))
    (hAgree.agree tl₀ (hinv₀ k) (hgood₀ k))

theorem gameRCoinLogged_good_le_trackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C)
    (p : Bool → Prop) :
    Pr{let z ← gameRCoinLogged sm Δ qep cfg A}[p z.1 ∧ K.KemFailBad (z.2.map coinBytes) = false] ≤
      Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[p z.1 ∧ z.2.1.cand = none] :=
  couple_gameRCoinLogged_trackHalted pqrOf F K sm Δ qep cfg A (invTL K) (goodTL K) (· ≤ ·)
    (fun _ _ _ h => MeasureTheory.lintegral_mono h)
    (agreeInvS1_send_step F K sm Δ)
    (fun Q j _ hinv => kemTrackLoggedInv_stepKemFailDeliver hinv Q j)
    (fun _ _ _ _ hb => hb)
    (fun k => kemTrackLoggedInv_init F K (pqrOf k)) (fun _ => rfl)
    (fun z => p z.1 ∧ K.KemFailBad (z.2.map coinBytes) = false) (fun z => p z.1 ∧ z.2.1.cand = none)
    fun mL mH _ hinvH hagree => by
      change Pr{let z ← mL}[p z.1 ∧ goodTL K z.2] ≤ Pr{let z ← mH}[p z.1 ∧ z.2.1.1.cand = none]
      rw [hagree (fun z => p z.1)]
      exact prEvent_le_of_support_imp mH _ _ fun z hz ⟨hpz, hgz⟩ =>
        ⟨hpz, cand_eq_none_of_kemTrackLoggedInv K (hinvH z hz) hgz⟩

theorem trackHalted_good_le_gameR {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) (b : Bool) :
    Pr{let z ← gameRTrackHalted pqrOf F K sm Δ qep cfg A}[z.1 = b ∧ ¬ z.2.1.cand.isSome = true] ≤
      Pr{let b' ← gameR sm Δ qep cfg A}[b' = b] := by
  have hnot : ∀ z : Bool × KemFailSessionTrack F C,
      (z.1 = b ∧ ¬ z.2.1.cand.isSome = true) ↔ (z.1 = b ∧ z.2.1.cand = none) := fun z => by
    cases z.2.1.cand <;> simp
  rw [prEvent_congr _ _ _ hnot, ← fst_gameRCoinLogged sm Δ qep cfg A, prEvent_map]
  exact couple_gameRCoinLogged_trackHalted pqrOf F K sm Δ qep cfg A
    (fun _ => True) (fun tl => tl.1.1.cand = none) (· ≥ ·)
    (fun _ _ _ h => MeasureTheory.lintegral_mono h)
    (agreeCandS1_send_step F K sm Δ)
    (fun _ _ _ _ => trivial)
    (fun Q j tl _ hb => by simpa [stepKemFailDeliver_cand] using hb)
    (fun _ => trivial) (fun _ => rfl)
    (fun z => z.1 = b) (fun z => z.1 = b ∧ z.2.1.cand = none)
    fun mL mH _ _ hagree => by
      change Pr{let z ← mH}[z.1 = b ∧ z.2.1.1.cand = none] ≤ Pr{let z ← mL}[z.1 = b]
      rw [← hagree (fun z => z.1 = b)]
      exact prEvent_mono _ _ _ fun _ hz => hz.1

theorem boolDist_bind_gameR_trackHalted_le {α Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (oa : ProbComp α) (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : α → SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : α → Adversary St Msg (BitVec 512) C) :
    (𝒟[oa >>= fun o => gameR (sm o) Δ qep cfg (A o)]).boolDist
        (𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOf F K (sm o) Δ qep cfg (A o)]) ≤
      Pr{let z ← oa >>= fun o => gameRCoinLogged (sm o) Δ qep cfg (A o)}[
        K.KemFailBad (z.2.map coinBytes) = true] := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace (Bool × KemFailSessionTrack F C) := ⊤
  have hfst :
      (oa >>= fun o => gameR (sm o) Δ qep cfg (A o)) =
        Prod.fst <$> (oa >>= fun o => gameRCoinLogged (sm o) Δ qep cfg (A o)) := by
    simp [map_eq_bind_pure_comp, bind_assoc, ← fst_gameRCoinLogged]
  rw [hfst]
  refine boolDist_fst_le_prEvent_of_good_le
    (oa >>= fun o => gameRCoinLogged (sm o) Δ qep cfg (A o))
    (oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOf F K (sm o) Δ qep cfg (A o))
    (fun z => K.KemFailBad (z.2.map coinBytes) = true) fun b => ?_
  simp only [Bool.not_eq_true]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_mono fun o => ?_
  calc Pr{let z ← gameRCoinLogged (sm o) Δ qep cfg (A o)}[
          z.1 = b ∧ K.KemFailBad (z.2.map coinBytes) = false]
      ≤ Pr{let z ← gameRTrackHalted pqrOf F K (sm o) Δ qep cfg (A o)}[
          z.1 = b ∧ z.2.1.cand = none] :=
        gameRCoinLogged_good_le_trackHalted pqrOf F K (sm o) Δ qep cfg (A o) (· = b)
    _ ≤ Pr{let b' ← Prod.fst <$> gameRTrackHalted pqrOf F K (sm o) Δ qep cfg (A o)}[b' = b] := by
        rw [prEvent_map, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
        exact MeasureTheory.measure_mono fun _ h => h.1

theorem boolBias_bind_gameR_le_trackHalted_add_two_mul {α Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (oa : ProbComp α) (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : α → SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : α → Adversary St Msg (BitVec 512) C) :
    (𝒟[oa >>= fun o => gameR (sm o) Δ qep cfg (A o)]).boolBias ≤
      (𝒟[oa >>= fun o => Prod.fst <$> gameRTrackHalted pqrOf F K (sm o) Δ qep cfg (A o)]).boolBias +
        2 * Pr{let z ← oa >>= fun o => gameRCoinLogged (sm o) Δ qep cfg (A o)}[
          K.KemFailBad (z.2.map coinBytes) = true] :=
  boolBias_le_add_two_mul_of_boolDist_le _ _ _
    (boolDist_bind_gameR_trackHalted_le oa pqrOf F K sm Δ qep cfg A)

/-- Bounds the `SessionSecure` game bias by `gameRTrackHalted` plus twice `sessionKemFailProb`. -/
theorem boolBias_session_le_trackHalted_add_two_mul_sessionKemFailProb {α : Type}
    (C : Crypto) (K : MlKem) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (qep : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey) (s : α → BitVec 256)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    let sm := fun o => sessionSchemeFixedSpk
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) (ida o) (idb o)) ℓ (s o)
    (𝒟[oa >>= fun o => gameR (sm o) 3 qep (configRefuseEarlyBobCorr decT encT) (A o)]).boolBias ≤
      (𝒟[oa >>= fun o =>
          Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K (sm o) 3 qep
            (configRefuseEarlyBobCorr decT encT) (A o)]).boolBias +
        2 * sessionKemFailProb C K ℓ decT encT qep oa ida idb s A := by
  unfold sessionKemFailProb
  exact boolBias_bind_gameR_le_trackHalted_add_two_mul oa sampledSessionPqrOf C.F K _ 3 qep
    (configRefuseEarlyBobCorr decT encT) A

end Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
