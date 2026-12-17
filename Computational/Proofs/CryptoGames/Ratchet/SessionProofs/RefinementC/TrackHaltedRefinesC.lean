/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Epoch0Events
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Simulation -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepCorrSend
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.CorrSend
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Deliver
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Deliver.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Eager
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.EvictedMismatch.Base
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.HiddenSaltBound -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Inject.Base
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Eager
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import

/-!
# Tracker-halted refinement under decision C

Couples the tracker-halted real game `KemFailTrackBridge.gameRTrackHalted` on
`libsignalSessionScheme` with `SM.game` on `runLibsignalToModularSchemeSimTrackHalted`
(`sim_game_boolDist_le_C_trackHalted`). Once the KEM-fail candidate latches, send queries return
`none` on both sides and reduce to the unhalted coupling via `dropSendsAdv`.
-/

set_option autoImplicit false

public section

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open scoped ENNReal BigOperators
open OracleComp OracleSpec ENNReal MeasureTheory
open Computational.Proofs.SpecLemmas.Session
open CryptoGames
open CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.CKA CryptoGames.Ratchet
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst
open CryptoGames.Ratchet.LibsignalSim CryptoGames.Ratchet.LibsignalSimC
open CryptoGames.LibsignalSM CryptoGames.LibsignalSM.Proofs CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoGames.CBC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes)
open CryptoVerification.SpqrV1Sync.InSync (Seed)
open CryptoVerification.SpqrV1Sync.Braid (EncRand)
open CryptoVerification.E2E (liftStateT)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

local macro "GhostGS" pq:term:max l:term:max : term =>
  ``(SM.GameState (GhostState $pq) (Plain $l) (List (BitVec 8)))
local macro "Fig8GS" pt:term:max l:term:max : term =>
  ``(SM.GameState (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l) (Fig8C $pt))
local macro "Fig8Sch" pt:term:max l:term:max : term =>
  ``(SMScheme (BitVec 256 × BitVec 256) (Fig8St $pt) (LibsignalMsgPublicPart × Plain $l)
    (BitVec 256) (Fig8C $pt))
local macro "SimCSt" pq:term:max pt:term:max l:term:max : term =>
  ``(LibsignalToModularSchemeSimState $pq $pt $l)
local macro "SMSpec" pq:term:max l:term:max : term =>
  ``(SM.spec (GhostState $pq) (Plain $l) (BitVec 512) (List (BitVec 8)))
local macro "SMAdv" pq:term:max l:term:max a:term:max : term =>
  ``(SM.AdversaryComp (GhostState $pq) (Plain $l) (BitVec 512) (List (BitVec 8)) $a)
local macro "unif256" : term => ``(($ᵗ BitVec 256 : ProbComp (BitVec 256)))
local macro "unif512" : term => ``(($ᵗ BitVec 512 : ProbComp (BitVec 512)))

/-! ## Public tracker-halted event definitions -/

@[expose] def eps0EventTrackHalted {PQ Pt : Type} [Inhabited PQ] (P : Params PQ (BitVec 512))
    (K : MlKem) (ℓ : ℕ) (encPt : Pt → List (BitVec 8)) (lam : Pt)
    (onImage : List (BitVec 8) → Bool) (qep : ℕ) (A : LibAdv PQ (BitVec 512) ℓ) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ← KemFailTrackBridge.runRTrackHalted
    KemFailTrackBridge.libsignalSessionPqrOf P.C.F K
    (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

@[expose] def simCNoneWinEventTrackHalted {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (lam : Pt) (qep : ℕ)
    (A : SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) (List (BitVec 8))) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let (_, s) ← SM.run sm 3 (qep + 1) SM.Config.h1 b
    (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A)
  return s.win

/-! ## Shared internal context and tracker state isomorphism -/

private structure Ctx (PQ Pt : Type) (ℓ : ℕ) where
  P : Params PQ (BitVec 512)
  K : MlKem
  Dh : DHFun (BitVec 256) Pt
  encPt : Pt → List (BitVec 8)
  encT : Pt → PublicKey
  decT : PublicKey → Option Pt
  idOf : Party → IdentityKey
  lam : Pt
  qep : ℕ

private abbrev Ctx.fig {PQ Pt : Type} [Zero Pt] {ℓ : ℕ} (c : Ctx PQ Pt ℓ) : Fig8Sch Pt ℓ :=
  lFig8 c.Dh c.encPt c.P.C c.P.codec ℓ c.encT c.idOf 25000 c.lam

private abbrev Ctx.fs {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :=
  lFS c.P.C c.P.codec ℓ c.encT c.idOf 25000

private abbrev Ctx.sm {PQ Pt : Type} [Inhabited PQ] {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :=
  libsignalSessionScheme c.P ℓ c.encPt c.lam

private abbrev Ctx.adm {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) : List (BitVec 8) → Bool :=
  ratchetKeyAdmissible c.P.codec c.decT c.encT

private abbrev Ctx.cfgR1 {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :
    ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8)) :=
  configR1OnCurve c.adm

private abbrev Ctx.cfgD0 {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :
    ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8)) :=
  configEpoch0Distinguisher c.adm

private abbrev Ctx.Tr {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :=
  KemFailTrackState c.P.C.F

private abbrev Ctx.SessTr {PQ Pt : Type} {ℓ : ℕ} (c : Ctx PQ Pt ℓ) :=
  KemFailTrackBridge.KemFailSessionTrack c.P.C.F (List (BitVec 8))

private structure Hyp {PQ Pt : Type} [Zero Pt] {ℓ : ℕ} (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (q : ℕ) (δ : ℝ≥0∞) : Prop where
  hDh : c.Dh.Commutes
  hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT
  hdec : ∀ T, c.decT (c.encT T) = some T
  hD : ∀ k x, c.P.C.D k (c.P.C.E k x) = x
  hrt : RoundTrip.RtHyp c.P ℓ
  hinj : Function.Injective c.encT
  hdum : ∀ T, c.encT T ≠ dummyKey
  hz : ∀ x, c.Dh.dh x 0 = 0
  hid : c.idOf .A = c.P.idA ∧ c.idOf .B = c.P.idB
  hS : SpqrCLocal c.P.spqr q Inv
  hq32 : q < 2 ^ 32
  hδ : ∀ Q : Pt, 𝒟[unif256] {x | c.Dh.dh x c.Dh.base = Q} ≤ δ

private def toRefTrack {F : ShaCompress}
    (tr : KemFailTrackBridge.KemFailTrackState F) : KemFailTrackState F :=
  { e := tr.e, auth := tr.auth, c := tr.c, st := tr.st,
    sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

private def ofRefTrack {F : ShaCompress}
    (tr : KemFailTrackState F) : KemFailTrackBridge.KemFailTrackState F :=
  { e := tr.e, auth := tr.auth, c := tr.c, st := tr.st,
    sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

private theorem ofRefTrack_cand {F : ShaCompress} (tr : KemFailTrackState F) :
    (ofRefTrack tr).cand = tr.cand := rfl

private theorem ofRefTrack_toRefTrack {F : ShaCompress}
    (tr : KemFailTrackBridge.KemFailTrackState F) : ofRefTrack (toRefTrack tr) = tr := by
  cases tr; rfl

private theorem ofRefTrack_stepSend (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F)
    (Q : Party) (r : BitVec 512) :
    ofRefTrack (stepKemFailSend F K tr Q r) =
      KemFailTrackBridge.stepKemFailSend F K (ofRefTrack tr) Q r := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailSend KemFailTrackBridge.stepKemFailSend ofRefTrack
  dsimp only
  have hbp : kemBraidParty Q = KemFailTrackBridge.kemBraidParty Q := by cases Q <;> rfl
  rw [hbp]
  cases (st Q).send K (coinBytes r) with
  | error _ => rfl
  | ok p => rcases p with ⟨out, _⟩; rfl

private theorem ofRefTrack_stepDeliver (F : ShaCompress) (K : MlKem) (tr : KemFailTrackState F)
    (Q : Party) (j : ℕ) :
    ofRefTrack (stepKemFailDeliver F K tr Q j) =
      KemFailTrackBridge.stepKemFailDeliver F K (ofRefTrack tr) Q j := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailDeliver KemFailTrackBridge.stepKemFailDeliver ofRefTrack
  dsimp only
  cases h : sentB[j]? with
  | none => rfl
  | some mb =>
    rcases mb with ⟨m, _⟩; dsimp only
    cases (st Q).recv K m with
    | error _ => rfl
    | ok out => dsimp only; split <;> [cases c <;> rfl; rfl]

private theorem bridge_stepKemFailSend_cand_sticky {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackBridge.KemFailTrackState F) (Q : Party) (rq : BitVec 512)
    {p : Seed × EncRand} (hc : tr.cand = some p) :
    (KemFailTrackBridge.stepKemFailSend F K tr Q rq).cand = some p := by
  have h1 := stepKemFailSend_cand_sticky K (toRefTrack tr) Q rq hc
  have h2 := congrArg (·.cand) (ofRefTrack_stepSend F K (toRefTrack tr) Q rq)
  simpa [ofRefTrack_toRefTrack] using h2.symm.trans h1

private theorem bridge_stepKemFailDeliver_cand {F : ShaCompress} (K : MlKem)
    (tr : KemFailTrackBridge.KemFailTrackState F) (Q : Party) (j : ℕ) :
    (KemFailTrackBridge.stepKemFailDeliver F K tr Q j).cand = tr.cand := by
  have h1 := stepKemFailDeliver_cand K (toRefTrack tr) Q j
  have h2 := congrArg (·.cand) (ofRefTrack_stepDeliver F K (toRefTrack tr) Q j)
  rw [ofRefTrack_toRefTrack] at h2
  exact h2.symm.trans h1

private def honestWiresOf {Pt : Type} (honest : List (List (BitVec 8) × Fig8C Pt)) :
    List (List (BitVec 8) × Party) :=
  honest.map fun wc => (wc.1, Party.senderOf wc.2.1.1)

private theorem honestWiresOf_reverse_findIdx_eq {Pt : Type}
    (honest : List (List (BitVec 8) × Fig8C Pt)) (Q : Party) (w : List (BitVec 8)) :
    (honestWiresOf honest).reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) =
      honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) := by
  unfold honestWiresOf; rw [← List.map_reverse, List.findIdx?_map]; rfl

private def dropSendsImpl (PQ PQC : Type) (ℓ : ℕ) :
    QueryImpl (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) :=
  fun t => match t with
  | .inl u => liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) (.inl u))
  | .inr (.inl (.inl (.inl (.inl _)))) => pure none
  | .inr (.inl (.inl (.inl (.inr _)))) => pure none
  | .inr (.inl (.inl (.inr qw))) => liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) (.inr (.inl (.inl (.inr qw)))))
  | .inr (.inl (.inr qw)) => liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) (.inr (.inl (.inr qw))))
  | .inr (.inr Q) => liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) (.inr (.inr Q)))

private def dropSendsAdv {PQ PQC α : Type} {ℓ : ℕ}
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α) :
    SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α :=
  simulateQ (dropSendsImpl PQ PQC ℓ) oa

private theorem isQueryBoundP_dropSendsAdv {PQ PQC α : Type} {ℓ r : ℕ}
    {p : (unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain → Prop}
    [DecidablePred p]
    (oa : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (hq : oa.IsQueryBoundP p r) :
    (dropSendsAdv oa).IsQueryBoundP p r := by
  induction oa using OracleComp.inductionOn generalizing r with
  | pure a => simp only [dropSendsAdv, simulateQ_pure]; exact hq
  | query_bind t cont ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    have hlift {β : Type} (m : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) β) :
        (liftM m : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) β) = m := rfl
    rcases t with u | (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q <;>
      simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl,
        OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM_pure, hlift]
    · rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [pure_bind]; exact (ih none (hq.2 none)).mono (by split <;> omega)
    · rw [pure_bind]; exact (ih none (hq.2 none)).mono (by split <;> omega)
    · rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩
    · rw [OracleComp.isQueryBoundP_query_bind_iff]; exact ⟨hq.1, fun ans => ih ans (hq.2 ans)⟩

/-! ## Tracked runners, invariant, and step combinators -/

private def stepRTrack {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain) (s : GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ProbComp (((SM.spec St Msg (BitVec 512) C).Range q × GameState St Msg C) ×
      KemFailTrackBridge.KemFailSessionTrack F C) :=
  ((KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg q).run s).run stTr

private def stepRTrackSend {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (Q : Party) (m₀ : Msg) (chal : Option Msg) (rc : Option (BitVec 512))
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ProbComp ((Option C × GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C) :=
  chal.elim (stepRTrack F K sm Δ qep cfg (.inl (.inl (.inl (.inl (Q, m₀, rc))))) s stTr)
    (fun m₁ => stepRTrack F K sm Δ qep cfg (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) s stTr)

private def runRContTrack {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (oa : SM.AdversaryComp St Msg (BitVec 512) C α) (s : GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ProbComp ((α × GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailTrackBridge.KemFailSessionTrack F C) ProbComp)) +
    KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg
  ((simulateQ impl oa).run s).run stTr

private theorem stepRTrackSend_eq {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (Q : Party) (m₀ : Msg) (chal : Option Msg) (rc : Option (BitVec 512))
    (s_R : SM.GameState St Msg C) (stTrR : KemFailTrackBridge.KemFailSessionTrack F C) :
    stepRTrackSend F K sm Δ qep cfg Q m₀ chal rc s_R stTrR =
      if (!(cfg.sendOK s_R Q) || s_R.win) = true then pure ((none, s_R), stTrR)
      else samCoin rc >>= fun rq =>
        match s_R.epMgmt Δ qep Q rc.isSome with
        | none => pure ((none, s_R), stTrR)
        | some s₁ =>
          if (chal.isSome && (!(s₁.safeCh Δ Q) || !(cfg.base.challAllowedIn (s₁.epoch Q)))) = true then
            pure ((none, s_R), stTrR)
          else
            let tr' := KemFailTrackBridge.stepKemFailSend F K stTrR.1 Q rq
            if tr'.cand.isSome then
              pure ((none, s_R), ({ stTrR.1 with cand := tr'.cand }, stTrR.2))
            else
              let m := chal.elim m₀ (fun m₁ => (cfg.base.challMsg (s₁.epoch Q)).getD (if s_R.b then m₁ else m₀))
              let out := sm.send (s₁.st Q) m rq
              pure ((some out.2, s₁.record Δ Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩ chal.isSome),
                    (tr', (out.2, Q) :: stTrR.2)) := by
  rcases stTrR with ⟨tr, hw⟩
  have hls : ∀ {σ τ α : Type} (x : ProbComp α) (s₀ : σ) (t₀ : τ),
      ((StateT.lift (liftM x : StateT τ ProbComp α) : StateT σ (StateT τ ProbComp) α).run s₀).run t₀ =
        (x >>= fun a => pure ((a, s₀), t₀)) := fun _ _ _ => by
    simp [StateT.run_lift, liftM, monadLift, MonadLift.monadLift, bind_assoc, pure_bind]
  cases chal with
  | none =>
    change ((KemFailTrackBridge.transmitRTrackHalted F K sm Δ qep cfg (Q, m₀, rc)).run s_R).run (tr, hw) = _
    unfold KemFailTrackBridge.transmitRTrackHalted
    cases hok : cfg.sendOK s_R Q
    · simp [hok, StateT.run_bind, StateT.run_get, StateT.run_pure]
    · cases hw_R : s_R.win
      · simp only [hok, hw_R, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false,
          Option.isSome_none, Bool.false_and, StateT.run_bind, StateT.run_get, hls, pure_bind,
          bind_assoc, samIfNec_bind_eq]
        congr 1; funext rq
        cases s_R.epMgmt Δ qep Q rc.isSome with
        | none => simp [StateT.run_pure]
        | some s₁ =>
          dsimp only
          by_cases hc : (KemFailTrackBridge.stepKemFailSend F K tr Q rq).cand.isSome = true
          · simp [hc, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure]
          · simp [Bool.eq_false_iff.mpr hc, StateT.run_bind, StateT.run_get, StateT.run_lift,
              StateT.run_set, StateT.run_pure]
      · simp [hok, hw_R, StateT.run_bind, StateT.run_get, StateT.run_pure]
  | some m₁ =>
    change ((KemFailTrackBridge.challRTrackHalted F K sm Δ qep cfg (Q, m₀, m₁, rc)).run s_R).run (tr, hw) = _
    unfold KemFailTrackBridge.challRTrackHalted
    cases hok : cfg.sendOK s_R Q
    · simp [hok, StateT.run_bind, StateT.run_get, StateT.run_pure]
    · cases hw_R : s_R.win
      · simp only [hok, hw_R, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false,
          Option.isSome_some, Bool.true_and, StateT.run_bind, StateT.run_get, hls, pure_bind,
          bind_assoc, samIfNec_bind_eq]
        congr 1; funext rq
        cases s_R.epMgmt Δ qep Q rc.isSome with
        | none => simp [StateT.run_pure]
        | some s₁ =>
          dsimp only
          cases hsafe : s₁.safeCh Δ Q
          · simp [hsafe, StateT.run_pure]
          · cases hall : cfg.base.challAllowedIn (s₁.epoch Q)
            · simp [hsafe, hall, StateT.run_pure]
            · simp only [hsafe, hall, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
              by_cases hc : (KemFailTrackBridge.stepKemFailSend F K tr Q rq).cand.isSome = true
              · simp [hc, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure]
              · simp [Bool.eq_false_iff.mpr hc, StateT.run_bind, StateT.run_get, StateT.run_lift,
                  StateT.run_set, StateT.run_pure]
      · simp [hok, hw_R, StateT.run_bind, StateT.run_get, StateT.run_pure]

private theorem stepRTrack_deliver_eq {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (Q : Party) (w : C) (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    stepRTrack F K sm Δ qep cfg (.inl (.inl (.inr (Q, w)))) s stTr =
      stepR sm Δ qep cfg (.inl (.inl (.inr (Q, w)))) s >>= fun res_s =>
        let j? := stTr.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
        let tr' := match res_s.1, j? with
          | some (.accepted _ _ _), some j => KemFailTrackBridge.stepKemFailDeliver F K stTr.1 Q j
          | _, _ => stTr.1
        pure (res_s, (tr', stTr.2)) := by
  change ((KemFailTrackBridge.deliverRTrackHalted F K sm cfg (Q, w)).run s).run stTr = _
  unfold KemFailTrackBridge.deliverRTrackHalted
  rcases stTr with ⟨tr, hw⟩
  have hls : ∀ {σ τ α : Type} (x : StateT σ ProbComp α) (s₀ : σ) (t₀ : τ),
      ((liftStateT (n := StateT τ ProbComp) x).run s₀).run t₀ = (x.run s₀ >>= fun a => pure (a, t₀)) :=
    fun _ _ _ => rfl
  have hmod : ∀ {σ : Type} (f : σ → σ) (t₀ : σ),
      (modify f : StateT σ ProbComp PUnit).run t₀ = pure ((), f t₀) := fun _ _ => rfl
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, hls, hmod, StateT.run_pure,
    pure_bind, bind_assoc]
  congr 1; funext ⟨res, s'⟩
  cases res with
  | none => simp [StateT.run_bind, StateT.run_pure]
  | some rr =>
    cases rr with
    | rejected => simp [StateT.run_bind, StateT.run_pure]
    | accepted _ _ _ =>
      cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
        simp [StateT.run_bind, StateT.run_lift, hmod, StateT.run_pure]

private theorem runRContTrack_pure {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (a : α) (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg (pure a) s stTr = pure ((a, s), stTr) := by
  simp [runRContTrack]

private theorem runRContTrack_inl_bind {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (u : unifSpec.Domain) (cont : unifSpec.Range u → SM.AdversaryComp St Msg (BitVec 512) C α)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg
        (liftM (OracleSpec.query (spec := unifSpec + SM.spec St Msg (BitVec 512) C) (.inl u)) >>= cont)
        s stTr =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runRContTrack F K sm Δ qep cfg (cont y) s stTr := by
  simp only [runRContTrack, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]
  have h1 :
      ((liftM (((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (GameState St Msg C) (StateT (KemFailTrackBridge.KemFailSessionTrack F C) ProbComp)) +
        KemFailTrackBridge.oracleImplRTrackHalted F K sm Δ qep cfg) (.inl u)) :
        StateT _ (StateT _ ProbComp) (unifSpec.Range u)).run s).run stTr =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure ((y, s), stTr)) := by
    simp [StateT.run_lift, bind_assoc]
  rw [h1]; simp only [bind_assoc, pure_bind]

private theorem runRContTrack_inr_bind {Key St Msg RCoins C α : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain)
    (cont : (SM.spec St Msg (BitVec 512) C).Range q → SM.AdversaryComp St Msg (BitVec 512) C α)
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    runRContTrack F K sm Δ qep cfg
        (liftM (OracleSpec.query (spec := unifSpec + SM.spec St Msg (BitVec 512) C) (.inr q)) >>= cont)
        s stTr =
      stepRTrack F K sm Δ qep cfg q s stTr >>= fun r =>
        runRContTrack F K sm Δ qep cfg (cont r.1.1) r.1.2 r.2 := by
  simp only [runRContTrack, stepRTrack, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

private theorem thb_stepRTrack_fst_mem_or_eq {Key St Msg RCoins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (SM.spec St Msg (BitVec 512) C).Domain) (s : SM.GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) :
    ∀ z ∈ support (stepRTrack F K sm Δ qep cfg q s stTr),
      z.1.2 = s ∨ z.1 ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s) := by
  have hsend : ∀ (Q : Party) (m₀ : Msg) (chal : Option Msg) (rc : Option (BitVec 512)) z,
      z ∈ support (stepRTrackSend F K sm Δ qep cfg Q m₀ chal rc s stTr) →
      z.1.2 = s ∨ z.1 ∈ support ((chal.elim (SM.transmitR sm Δ qep cfg (Q, m₀, rc))
        (fun m₁ => SM.challR sm Δ qep cfg (Q, m₀, m₁, rc))).run s) := by
    intro Q m₀ chal rc z hz
    rw [stepRTrackSend_eq] at hz
    by_cases hg : (!(cfg.sendOK s Q) || s.win) = true
    · simp only [hg, ite_true, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
    · simp only [hg, Bool.false_eq_true, ite_false, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨rq, hrq, hz⟩
      cases hep : s.epMgmt Δ qep Q rc.isSome with
      | none => rw [hep] at hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
      | some s₁ =>
        rw [hep] at hz; dsimp only at hz
        by_cases hch : (chal.isSome && (!(s₁.safeCh Δ Q) || !(cfg.base.challAllowedIn (s₁.epoch Q)))) = true
        · simp only [hch, ite_true, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
        · simp only [hch, Bool.false_eq_true, ite_false] at hz
          by_cases hc : (KemFailTrackBridge.stepKemFailSend F K stTr.1 Q rq).cand.isSome = true
          · simp only [hc, ite_true, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact Or.inl rfl
          · simp only [hc, Bool.false_eq_true, ite_false, support_pure, Set.mem_singleton_iff] at hz
            subst hz; refine Or.inr ?_
            have hok : cfg.sendOK s Q = true := by cases h : cfg.sendOK s Q <;> simp [h] at hg; rfl
            have hwin : s.win = false := by cases h : s.win <;> simp [hok, h] at hg; rfl
            have hsam : (rq, rc.isSome) ∈ support (SM.samIfNec rc) := by
              cases rc with | some r₀ => simp [samCoin] at hrq; subst hrq; simp [SM.samIfNec] | none => simp [SM.samIfNec]
            have hls : ∀ {τ α : Type} (c0 : ProbComp α) (t0 : τ),
                (liftM c0 : StateT τ ProbComp α).run t0 = (c0 >>= fun a => pure (a, t0)) := fun _ _ => rfl
            cases chal with
            | none =>
              simp only [Option.elim_none, SM.transmitR, SM.transmitImpl, StateT.run_bind, StateT.run_get,
                StateT.run_lift, hls, StateT.run_monadLift, MonadLift.monadLift, StateT.run_pure,
                pure_bind, bind_assoc, hok, hwin, Bool.not_true, Bool.false_eq_true, ite_false,
                MonadAttach.mem_support_bind]
              refine ⟨(rq, rc.isSome), hsam, ?_⟩
              simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff]; rfl
            | some m₁ =>
              have hch' : (!(s₁.safeCh Δ Q) || !(cfg.base.challAllowedIn (s₁.epoch Q))) = false := by
                cases h1 : s₁.safeCh Δ Q <;> cases h2 : cfg.base.challAllowedIn (s₁.epoch Q) <;> simp [h1, h2] at hch ⊢
              simp only [Option.elim_some, SM.challR, SM.challImpl, StateT.run_bind, StateT.run_get,
                StateT.run_lift, hls, StateT.run_monadLift, MonadLift.monadLift, StateT.run_pure,
                pure_bind, bind_assoc, hok, hwin, Bool.not_true, Bool.false_eq_true, ite_false,
                MonadAttach.mem_support_bind]
              refine ⟨(rq, rc.isSome), hsam, ?_⟩
              simp only [hep, hch', Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_set,
                StateT.run_pure, support_pure, Set.mem_singleton_iff]; rfl
  rcases q with ((((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hsend Q m none rc
  · exact hsend Q m₀ (some m₁) rc
  · intro z hz; rw [stepRTrack_deliver_eq] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres
  · intro z hz; change z ∈ support (stepR sm Δ qep cfg (.inl (.inr (Q, w))) s >>= fun res_s => pure (res_s, stTr)) at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres
  · intro z hz; change z ∈ support (stepR sm Δ qep cfg (.inr Q) s >>= fun res_s => pure (res_s, stTr)) at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res_s, hres, rfl⟩; exact Or.inr hres

private theorem thb_evalDist_runRContTrack_preserve {Key St Msg RCoins C α : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (inv : SM.GameState St Msg C → Prop)
    (hstep : ∀ q s, inv s → ∀ z ∈ support ((SM.oracleImplR sm Δ qep cfg q).run s), inv z.2)
    (oa : SM.AdversaryComp St Msg (BitVec 512) C α) (s : SM.GameState St Msg C)
    (stTr : KemFailTrackBridge.KemFailSessionTrack F C) (hs : inv s)
    (G : (α × SM.GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C → ProbComp Bool)
    (hG : ∀ z, inv z.1.2 → 𝒟[G z] {true} = 1) :
    𝒟[runRContTrack F K sm Δ qep cfg oa s stTr >>= G] {true} = 1 := by
  refine Construction.AuthL11.evalDist_bind_eq_one _ G ?_
  induction oa using OracleComp.inductionOn generalizing s stTr with
  | pure a =>
    intro z hz; rw [runRContTrack_pure] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hG _ hs
  | query_bind t cont ih =>
    intro z hz; rcases t with u | q
    · rw [runRContTrack_inl_bind] at hz; simp only [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨y, _, hz⟩; exact ih y s stTr hs z hz
    · rw [runRContTrack_inr_bind] at hz; simp only [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨w, hw, hz⟩
      have hinv' : inv w.1.2 := by
        rcases thb_stepRTrack_fst_mem_or_eq F K sm Δ qep cfg q s stTr w hw with heq | hmem
        · rw [heq]; exact hs
        · exact hstep q s hs w.1 hmem
      exact ih w.1.1 w.1.2 w.2 hinv' z hz

section TrackCore

variable {Pt PQ : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited PQ] {ℓ : ℕ}

private def stepDeliverTrR (F : ShaCompress) (K : MlKem)
    (stTrR : KemFailTrackBridge.KemFailSessionTrack F (List (BitVec 8)))
    (Q : Party) (w : List (BitVec 8)) (ans : Option (RecvResult (Plain ℓ))) :
    KemFailTrackBridge.KemFailSessionTrack F (List (BitVec 8)) :=
  let j? := stTrR.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
  let tr' := match ans, j? with
    | some (.accepted _ _ _), some j => KemFailTrackBridge.stepKemFailDeliver F K stTrR.1 Q j
    | _, _ => stTrR.1
  (tr', stTrR.2)

private def stepDeliverTrC (F : ShaCompress) (K : MlKem)
    (honest : List (List (BitVec 8) × Fig8C Pt)) (trC : KemFailTrackState F)
    (Q : Party) (w : List (BitVec 8)) (ans : Option (RecvResult (Plain ℓ))) : KemFailTrackState F :=
  let j? := honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
  match ans, j? with
  | some (.accepted _ _ _), some j => stepKemFailDeliver F K trC Q j
  | _, _ => trC

private def stepSimCEagerSendTrack (c : Ctx PQ Pt ℓ) (_k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    ProbComp (Option (List (BitVec 8)) × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256))) :=
  if !x.2.1.win && inReceiveOnlyEpoch x.1.base.mir Q &&
      !(x.1.base.stopped || x.1.base.mir.win || !(SM.noBobSendInEpoch0 x.1.base.mir Q)) then
    match x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
    | some s₁ =>
      if chal.isSome && !(s₁.safeCh 3 Q) then pure (none, ((x, tr), ec))
      else
        (match r with | some rq => pure rq | none => unif512) >>= fun rq =>
        let tr' := stepKemFailSend c.P.C.F c.K tr Q rq
        if tr'.cand.isSome then pure (none, ((x, { tr with cand := tr'.cand }), ec))
        else
          let res := simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal r.isSome s₁ rq (ec Q) x.sim
          let tr'' := if res.1.isSome then tr' else { tr with cand := tr'.cand }
          updateAllEagerCoins x.1.base.mir res.2.1.mir (· == Q) ec >>= fun ec' =>
          pure (res.1, (((cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q x.1 res.2.1 res.1, res.2.2, x.2.2), tr''), ec'))
    | none => pure (none, ((x, tr), ec))
  else
    ((simulateQ (fig8ImplH1 c.fig (c.qep + 1))
        ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run (x.1, tr))).run x.2.1) >>= fun z =>
    let x' : JointC PQ Pt ℓ := (z.1.2.1, z.2, x.2.2)
    let tr' := z.1.2.2
    if z.1.1.isNone then pure (z.1.1, ((x', tr'), ec))
    else
      updateAllEagerCoins x.1.base.mir x'.1.base.mir (fun _ => false) ec >>= fun ec' =>
      pure (z.1.1, ((x', tr'), ec'))

private def stepSimCEagerDeliverTrack (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (x : JointC PQ Pt ℓ) (tr : c.Tr)
    (ec : Party → BitVec 256) :
    ProbComp (Option (RecvResult (Plain ℓ)) × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256))) :=
  stepSimCEagerDeliver c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w x ec >>= fun res =>
    pure (res.1, ((res.2.1, stepDeliverTrC c.P.C.F c.K x.1.base.honest tr Q w res.1), res.2.2))

private def stepSimCEagerTrack (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (q : (SMSpec PQ ℓ).Domain) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    ProbComp ((SMSpec PQ ℓ).Range q × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256))) :=
  match q with
  | .inl (.inl (.inl (.inl (Q, m₀, r)))) => stepSimCEagerSendTrack c k Q m₀ none r x tr ec
  | .inl (.inl (.inl (.inr (Q, m₀, m₁, r)))) => stepSimCEagerSendTrack c k Q m₀ (some m₁) r x tr ec
  | .inl (.inl (.inr (Q, w))) => stepSimCEagerDeliverTrack c k Q w x tr ec
  | .inl (.inr (Q, w)) =>
    stepSimCEagerInject c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w x ec >>= fun res =>
      pure (res.1, ((res.2.1, tr), res.2.2))
  | .inr Q =>
    stepSimCEagerCorr c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q x ec >>= fun res =>
      pure (res.1, ((res.2.1, tr), res.2.2))

private def simEagerImplCTrack (c : Ctx PQ Pt ℓ) (k : Option ℕ) :
    QueryImpl (SMSpec PQ ℓ) (StateT ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)) ProbComp) :=
  fun q => StateT.mk fun ⟨⟨x, tr⟩, ec⟩ => stepSimCEagerTrack c k q x tr ec

private def runSimCEagerTrack {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    ProbComp (α × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256))) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)) ProbComp) +
    simEagerImplCTrack c k
  (simulateQ impl oa).run ((x, tr), ec)

private def runWinAtCTrack {α : Type} (c : Ctx PQ Pt ℓ) (oa : SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (winBefore : ℕ → Bool) (idx : ℕ) : ProbComp Bool :=
  match idx with
  | 0 => runSimCEagerTrack c none oa x tr ec >>= fun r => pure r.2.1.1.2.1.win
  | j + 1 =>
    if j < x.1.base.amb then pure (winBefore j)
    else runSimCEagerTrack c (some j) oa x tr ec >>= fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)

private def runHidCTrack {α : Type} (c : Ctx PQ Pt ℓ) (oa : SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) : ProbComp Bool :=
  runSimCEagerTrack c none oa x tr ec >>= fun r => pure r.2.1.1.2.2

private structure SimInvCXTrack (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop) (q r : ℕ)
    (x₀ : BitVec 256) (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ)
    (trC : c.Tr) (s_fig8 : Fig8GS Pt ℓ) (ec : Party → BitVec 256)
    (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256) : Prop where
  hcx : SimInvCX c.P Inv ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep q r x₀ s_R sC s_fig8 ec winBefore epExp
  htr : stTrR.1 = ofRefTrack trC
  hhw : stTrR.2 = honestWiresOf sC.base.honest

private def CloseByStateCTrack {α : Type} (c : Ctx PQ Pt ℓ) (q : ℕ) (δ : ℝ≥0∞)
    (post : α → Bool) (oa : SMAdv PQ ℓ α) (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr)
    (sC : SimCSt PQ Pt ℓ) (trC : c.Tr) (s_fig8 : Fig8GS Pt ℓ)
    (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool) : Prop :=
  CloseByRefinesH (q + 1) (stepSlack c.P c.encPt c.Dh q c.qep δ (remWin c.qep sC.base.mir))
    (runRContTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 oa s_R stTrR >>= fun z => pure (post z.1.1 || z.1.2.win))
    (runSimCEagerTrack c none oa (sC, s_fig8, fl) trC ec >>= fun z => pure (post z.1 || z.2.1.1.2.1.win))
    (runWinAtCTrack c oa (sC, s_fig8, fl) trC ec winBefore)
    (runRContTrack c.P.C.F c.K c.sm 3 c.qep c.cfgD0 oa s_R stTrR >>= fun z =>
      pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0))))
    (runHidCTrack c oa (sC, s_fig8, fl) trC ec)

private theorem simulateQ_fig8ImplH1_liftM_bind {α β : Type} (fig : Fig8Sch Pt ℓ) (qep : ℕ)
    (c0 : ProbComp α) (k : α → Fig8Comp Pt ℓ β) (s_f : Fig8GS Pt ℓ) :
    (simulateQ (fig8ImplH1 fig (qep + 1)) ((liftM c0 : Fig8Comp Pt ℓ α) >>= k)).run s_f =
      (c0 >>= fun a => (simulateQ (fig8ImplH1 fig (qep + 1)) (k a)).run s_f) := by
  induction c0 using OracleComp.inductionOn with
  | pure a => change (simulateQ (fig8ImplH1 fig (qep + 1)) (pure a >>= k)).run s_f = _; rw [pure_bind, pure_bind]
  | query_bind u cont ih =>
    have hq : (liftM (liftM (OracleSpec.query (spec := unifSpec) u) >>= cont) : Fig8Comp Pt ℓ α) =
        liftM (OracleSpec.query
          (spec := unifSpec + SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
          (Sum.inl u)) >>= fun y => liftM (cont y) := rfl
    rw [hq, bind_assoc]
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    have h1 : (liftM ((fig8ImplH1 fig (qep + 1)) (Sum.inl u)) : StateT _ ProbComp (unifSpec.Range u)).run s_f =
        ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure (y, s_f)) := rfl
    rw [h1]; simp only [bind_assoc, pure_bind]; congr 1; funext y; exact ih y

private theorem runSimCEagerTrack_pure {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (a : α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    runSimCEagerTrack c k (pure a) x tr ec = pure (a, ((x, tr), ec)) := by
  simp [runSimCEagerTrack]

private theorem runSimCEagerTrack_inl_bind {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (u : unifSpec.Domain) (cont : unifSpec.Range u → SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    runSimCEagerTrack c k (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inl u)) >>= cont) x tr ec =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runSimCEagerTrack c k (cont y) x tr ec := by
  simp only [runSimCEagerTrack, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]
  have h1 : (liftM ((QueryImpl.liftTarget (StateT ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)) ProbComp)
      (QueryImpl.ofLift unifSpec ProbComp) + simEagerImplCTrack c k) (.inl u)) :
      StateT _ ProbComp (unifSpec.Range u)).run ((x, tr), ec) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure (y, ((x, tr), ec))) := rfl
  rw [h1]; simp only [bind_assoc, pure_bind]

private theorem runSimCEagerTrack_inr_bind {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (q : (SMSpec PQ ℓ).Domain) (cont : (SMSpec PQ ℓ).Range q → SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) :
    runSimCEagerTrack c k (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q)) >>= cont) x tr ec =
      stepSimCEagerTrack c k q x tr ec >>= fun r =>
        runSimCEagerTrack c k (cont r.1) r.2.1.1 r.2.1.2 r.2.2 := by
  simp only [runSimCEagerTrack, simEagerImplCTrack, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

private theorem stepSimCEagerTrack_some_eq_none_of_not_div (c : Ctx PQ Pt ℓ) (idx : ℕ)
    (q : (SMSpec PQ ℓ).Domain) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (hidx : idx ≠ x.1.base.amb) :
    stepSimCEagerTrack c (some idx) q x tr ec = stepSimCEagerTrack c none q x tr ec := by
  have hbase := stepSimCEager_some_eq_none_of_not_div c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam
    c.qep idx q x ec hidx
  rcases q with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · change (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some idx) (.inl (.inl (.inr (Q, w)))) x ec >>= _) =
      (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none (.inl (.inl (.inr (Q, w)))) x ec >>= _)
    rw [hbase]
  · change (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some idx) (.inl (.inr (Q, w))) x ec >>= _) =
      (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none (.inl (.inr (Q, w))) x ec >>= _)
    rw [hbase]
  · change (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some idx) (.inr Q) x ec >>= _) =
      (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none (.inr Q) x ec >>= _)
    rw [hbase]

private theorem stepSimCEagerTrack_preserve_fl (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (q : (SMSpec PQ ℓ).Domain) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (hfl : x.2.2 = true) :
    ∀ z ∈ support (stepSimCEagerTrack c k q x tr ec), z.2.1.1.2.2 = true := by
  have hsend : ∀ Q m₀ chal r z, z ∈ support (stepSimCEagerSendTrack c k Q m₀ chal r x tr ec) → z.2.1.1.2.2 = true := by
    intro Q m₀ chal r z hz; unfold stepSimCEagerSendTrack at hz; split at hz
    · cases hep : x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
      | none => rw [hep] at hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hfl
      | some s₁ =>
        rw [hep] at hz; dsimp only at hz; split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hfl
        · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨rq, _, hz⟩; split at hz
          · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hfl
          · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
            rcases hz with ⟨_, _, rfl⟩; exact hfl
    · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨z₀, _, hz⟩; split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hfl
      · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, _, rfl⟩; exact hfl
  intro z hz
  rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hsend Q m₀ none r' z hz
  · exact hsend Q m₀ (some m₁) r' z hz
  · simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k
      (.inl (.inl (.inr (Q, w)))) x ec hfl res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k
      (.inl (.inr (Q, w))) x ec hfl res hres
  · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_fl c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (.inr Q) x ec hfl res hres

private theorem evalDist_runHidCTrack_of_fl_true {α : Type} (c : Ctx PQ Pt ℓ) (oa : SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) (hfl : x.2.2 = true) :
    𝒟[runHidCTrack c oa x tr ec] {true} = 1 := by
  unfold runHidCTrack runSimCEagerTrack
  refine Construction.AuthL11.evalDist_bind_eq_one _ _ fun z hz => ?_
  have h := simulateQ_run_preserve (simEagerImplCTrack c none) (fun s => s.1.1.2.2 = true)
    (fun q s hs z hz => stepSimCEagerTrack_preserve_fl c none q s.1.1 s.1.2 s.2 hs z hz) oa ((x, tr), ec) hfl z hz
  simp [h]

private theorem stepRTrack_D0_eq_of_simInvC (c : Ctx PQ Pt ℓ) (Inv : PQ → Prop) (q r : ℕ)
    (x₀ : BitVec 256) (q_sm : (SMSpec PQ ℓ).Domain) (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr)
    (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ) (ec : Party → BitVec 256)
    (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvC c.P Inv ℓ c.Dh c.encPt c.encT c.qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hq : ∀ Qw, q_sm ≠ .inl (.inr Qw)) :
    stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgD0 q_sm s_R stTrR =
      stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR := by
  have hbase := stepR_D0_eq_of_simInvC c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.lam c.qep q r x₀ q_sm
    s_R s s_fig8 ec winBefore epExp hinv hq
  rcases q_sm with ((((⟨Q, m₀, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · rw [stepRTrack_deliver_eq, stepRTrack_deliver_eq, hbase]
  · exact False.elim (hq (Q, w) rfl)
  · change (stepR c.sm 3 c.qep c.cfgD0 (.inr Q) s_R >>= _) = (stepR c.sm 3 c.qep c.cfgR1 (.inr Q) s_R >>= _)
    rw [hbase]

private theorem closeByStateCTrack_inr_same_amb_bind_const_sim_dep {α γ β : Type} (c : Ctx PQ Pt ℓ)
    (q : ℕ) (δ : ℝ≥0∞) (post : α → Bool) (q_sm : (SMSpec PQ ℓ).Domain)
    (cont : (SMSpec PQ ℓ).Range q_sm → SMAdv PQ ℓ α)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (N : ProbComp γ) (M : γ → ProbComp β)
    (fR : γ → ((SMSpec PQ ℓ).Range q_sm × GhostGS PQ ℓ) × c.SessTr)
    (fS : γ → (SMSpec PQ ℓ).Range q_sm × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)))
    (hans : ∀ x, (fR x).1.1 = (fS x).1)
    (hD0 : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgD0 q_sm s_R stTrR =
      stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR)
    (hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR = N >>= fun x => pure (fR x))
    (hstepSim : stepSimCEagerTrack c none q_sm (sC, s_fig8, fl) trC ec = N >>= fun x => M x >>= fun _ => pure (fS x))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      stepSimCEagerTrack c (some idx) q_sm (sC, s_fig8, fl) trC ec = N >>= fun x => M x >>= fun _ => pure (fS x))
    (hamb : ∀ x, (fS x).2.1.1.1.base.amb = sC.base.amb)
    (hrem : ∀ x, remWin c.qep (fS x).2.1.1.1.base.mir ≤ remWin c.qep sC.base.mir)
    (hcont : ∀ x, CloseByStateCTrack c q δ post (cont (fS x).1) (fR x).1.2 (fR x).2 (fS x).2.1.1.1
      (fS x).2.1.2 (fS x).2.1.1.2.1 (fS x).2.1.1.2.2 (fS x).2.2 winBefore) :
    CloseByStateCTrack c q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_bind (q + 1) (stepSlack c.P c.encPt c.Dh q c.qep δ (remWin c.qep sC.base.mir)) N
      (fun x => closeByRefinesH_mono_d (stepSlack_mono c.P c.encPt c.Dh q c.qep δ (hrem x)) (hcont x)))
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runSimCEagerTrack_inr_bind, hstepSim, bind_assoc, pure_bind]
    exact evalDist_bind_congr N _ _ fun x => OracleComp.evalDist_bind_const (M x) _
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero =>
      rw [runSimCEagerTrack_inr_bind, hstepSim]; simp only [bind_assoc, pure_bind]
      exact evalDist_bind_congr N _ _ fun x => OracleComp.evalDist_bind_const (M x) _
    | succ j =>
      dsimp only; simp only [hamb]; split
      · exact (OracleComp.evalDist_bind_const _ _).symm
      · rename_i hnot; rw [runSimCEagerTrack_inr_bind, hstepWin j hnot]; simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr N _ _ fun x => OracleComp.evalDist_bind_const (M x) _
  · simp only [runRContTrack_inr_bind, hD0, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, hstepSim, bind_assoc, pure_bind]
    exact evalDist_bind_congr N _ _ fun x => OracleComp.evalDist_bind_const (M x) _

private theorem closeByStateCTrack_inr_same_amb_bind_const_R {α γ : Type} (c : Ctx PQ Pt ℓ)
    (q : ℕ) (δ : ℝ≥0∞) (post : α → Bool) (q_sm : (SMSpec PQ ℓ).Domain)
    (cont : (SMSpec PQ ℓ).Range q_sm → SMAdv PQ ℓ α)
    (s_R s_R' : GhostGS PQ ℓ) (stTrR stTrR' : c.SessTr) (sC sC' : SimCSt PQ Pt ℓ)
    (trC trC' : c.Tr) (s_fig8 s_fig8' : Fig8GS Pt ℓ) (fl fl' : Bool)
    (ec ec' : Party → BitVec 256) (winBefore : ℕ → Bool) (N : ProbComp γ)
    (ans : (SMSpec PQ ℓ).Range q_sm)
    (hD0 : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgD0 q_sm s_R stTrR =
      stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR)
    (hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR = N >>= fun _ => pure ((ans, s_R'), stTrR'))
    (hstepSim : stepSimCEagerTrack c none q_sm (sC, s_fig8, fl) trC ec = pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hstepWin : ∀ idx, ¬ idx < sC.base.amb →
      stepSimCEagerTrack c (some idx) q_sm (sC, s_fig8, fl) trC ec = pure (ans, (((sC', s_fig8', fl'), trC'), ec')))
    (hamb : sC'.base.amb = sC.base.amb)
    (hrem : remWin c.qep sC'.base.mir ≤ remWin c.qep sC.base.mir)
    (hcont : CloseByStateCTrack c q δ post (cont ans) s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore) :
    CloseByStateCTrack c q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_
    (closeByRefinesH_mono_d (stepSlack_mono c.P c.encPt c.Dh q c.qep δ hrem) hcont)
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [runSimCEagerTrack_inr_bind, hstepSim, pure_bind]
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero => simp only [runSimCEagerTrack_inr_bind, hstepSim, pure_bind]
    | succ j =>
      dsimp only; rw [hamb]; split
      · rfl
      · rename_i hnot; rw [runSimCEagerTrack_inr_bind, hstepWin j hnot, pure_bind]
  · simp only [runRContTrack_inr_bind, hD0, hstepR, bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, hstepSim, pure_bind]

/-! ## Stopped-state absorbency and `StepEnvC` bridge -/

private theorem sb_stepSimCEagerSendTrack_of_stopped (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256) (hstop : x.1.base.stopped = true) :
    stepSimCEagerSendTrack c k Q m₀ chal r x tr ec = pure (none, ((x, tr), ec)) := by
  unfold stepSimCEagerSendTrack
  simp [simSendCTrackHalted, hstop, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, pure_bind]

private theorem sb_evalDist_runSimCEagerTrack_stopped {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (hstop : x.1.base.stopped = true) :
    𝒟[runSimCEagerTrack c k oa x tr ec >>= fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)] =
      𝒟[(pure x.2.1.win : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing tr ec with
  | pure _ => simp [runSimCEagerTrack_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inl_bind, bind_assoc]
      exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
        fun v => ih v tr ec).trans (OracleComp.evalDist_bind_const _ _)
    | inr q_sm =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inr_bind]
      rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · simp only [stepSimCEagerTrack, sb_stepSimCEagerSendTrack_of_stopped c k Q m₀ none r x tr ec hstop, pure_bind]
        exact ih none tr ec
      · simp only [stepSimCEagerTrack, sb_stepSimCEagerSendTrack_of_stopped c k Q m₀ (some m₁) r x tr ec hstop, pure_bind]
        exact ih none tr ec
      · have hdel : stepSimCEagerDeliverTrack c k Q w x tr ec =
            (updateAllEagerCoins x.1.base.mir x.1.base.mir (fun _ => false) ec >>= fun ec' => pure (none, ((x, tr), ec'))) := by
          unfold stepSimCEagerDeliverTrack stepDeliverTrC
          simp [stepSimCEagerDeliver, simRecvUsesCoin, JointC.sim, hstop,
            evictStopsC_of_stopped c.P c.encT c.decT k Q w _ x hstop,
            stepSimC_of_stopped c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k _ x hstop, smRangeNone, bind_assoc]
        simp only [stepSimCEagerTrack, hdel, bind_assoc, pure_bind]
        exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
          fun ec' => ih none tr ec').trans (OracleComp.evalDist_bind_const _ _)
      · have hinj : stepSimCEagerInject c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w x ec =
            (updateAllEagerCoins x.1.base.mir x.1.base.mir (fun _ => false) ec >>= fun ec' => pure (none, (x, ec'))) := by
          simp [stepSimCEagerInject, simRecvUsesCoin, JointC.sim, hstop,
            evictStopsC_of_stopped c.P c.encT c.decT k Q w _ x hstop,
            stepSimC_of_stopped c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k _ x hstop, smRangeNone]
        simp only [stepSimCEagerTrack, hinj, bind_assoc, pure_bind]
        exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
          fun ec' => ih none tr ec').trans (OracleComp.evalDist_bind_const _ _)
      · simp only [stepSimCEagerTrack, stepSimCEagerCorr,
          stepSimC_of_stopped c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k _ x hstop,
          smRangeNone, bind_assoc, pure_bind]
        exact (evalDist_bind_congr _ _ (fun _ => (pure x.2.1.win : ProbComp Bool))
          fun ec' => ih none tr ec').trans (OracleComp.evalDist_bind_const _ _)

private def tb_stPost {S α : Type} (fig : Fig8Sch Pt ℓ) (qep : ℕ)
    (post : S → α → S → Prop) (m : StateT S (Fig8Comp Pt ℓ) α) : Prop :=
  ∀ s s_f z, z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) (m.run s)).run s_f) → post s z.1.1 z.1.2

private theorem tb_stPost_simSendCTrackHalted (c : Ctx PQ Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    tb_stPost c.fig c.qep
      (fun (st : SimCSt PQ Pt ℓ × c.Tr) (ans : Option (List (BitVec 8))) st' =>
        (ans.isNone = true → st'.1 = st.1) ∧
        st'.1.base.stopped = st.1.base.stopped ∧ st'.1.base.amb = st.1.base.amb)
      (simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r) := by
  have hpure : ∀ {S α : Type} {post : S → α → S → Prop} (a : α), (∀ s, post s a s) →
      tb_stPost c.fig c.qep post (pure a) := fun a h s s_f z hz => by
    simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h s
  have hset : ∀ {S α : Type} {post : S → α → S → Prop} (s' : S) (a : α), (∀ s, post s a s') →
      tb_stPost c.fig c.qep post (set s' >>= fun _ => pure a) := fun s' a h s s_f z hz => by
    change z ∈ support ((simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (pure (a, s'))).run s_f) at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h s
  have hget : ∀ {S α : Type} {post : S → α → S → Prop} (k : S → StateT S (Fig8Comp Pt ℓ) α),
      (∀ s, tb_stPost c.fig c.qep (fun s₀ a s' => s₀ = s → post s₀ a s') (k s)) →
      tb_stPost c.fig c.qep post (get >>= k) := fun k hk s s_f z hz => by
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hz; exact hk s s s_f z hz rfl
  have hlift : ∀ {S α β : Type} {post : S → β → S → Prop} (m : Fig8Comp Pt ℓ α)
      (k : α → StateT S (Fig8Comp Pt ℓ) β), (∀ a, tb_stPost c.fig c.qep post (k a)) →
      tb_stPost c.fig c.qep post (StateT.lift m >>= k) := fun m k hk s s_f z hz => by
    have hrun : (StateT.lift m >>= k).run s = (m >>= fun a => (k a).run s) := by simp [StateT.run_bind, StateT.run_lift]
    rw [hrun, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨y, _, hz⟩; exact hk y.1 s y.2 z hz
  have hite : ∀ {S α : Type} {post : S → α → S → Prop} {P_cond : Prop} [Decidable P_cond]
      {t e : StateT S (Fig8Comp Pt ℓ) α},
      tb_stPost c.fig c.qep post t → tb_stPost c.fig c.qep post e →
      tb_stPost c.fig c.qep post (if P_cond then t else e) := by
    intro _ _ _ P_cond _ _ _ ht he; by_cases h : P_cond <;> simp only [h, ite_true, ite_false]; exacts [ht, he]
  unfold simSendCTrackHalted
  refine hget _ fun ⟨sC₀, tr₀⟩ => hite (hpure _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩) ?_
  cases sC₀.base.mir.epMgmt 3 c.qep Q r.isSome with
  | none => exact hpure _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩
  | some s₁ =>
    refine hite (hpure _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩) ?_
    refine hlift _ _ fun rq => hite (hset _ _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩) ?_
    refine hlift _ _ fun rc => ?_
    cases LibsignalSim.mkPub (P := c.P) sC₀.base Q rq
        (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with
    | none => exact hset _ _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩
    | some pp =>
      rcases pp with ⟨pq', pub⟩
      refine hlift _ _ fun res => ?_
      cases res with
      | none => exact hset _ _ fun _ h => by subst h; exact ⟨fun _ => rfl, rfl, rfl⟩
      | some _ => exact hset _ _ fun _ h => by subst h; exact ⟨fun hno => by simp at hno, rfl, rfl⟩

private theorem thb_evalDist_runSimCEagerTrack_win_true {α : Type} (c : Ctx PQ Pt ℓ)
    (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (hwin : x.2.1.win = true)
    (F : α × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)) → ProbComp Bool)
    (hF : ∀ z, z.2.1.1.2.1.win = true → 𝒟[F z] {true} = 1) :
    𝒟[runSimCEagerTrack c none oa x tr ec >>= F] {true} = 1 := by
  unfold runSimCEagerTrack
  refine Construction.AuthL11.evalDist_bind_eq_one _ F fun z hz => hF z (simulateQ_run_preserve
    (simEagerImplCTrack c none) (fun s => s.1.1.2.1.win = true) (fun q s hs w hw => ?_) oa ((x, tr), ec) hwin z hz)
  have hsend : ∀ Q m₀ chal r z,
      z ∈ support (stepSimCEagerSendTrack c none Q m₀ chal r s.1.1 s.1.2 s.2) → z.2.1.1.2.1.win = true := by
    intro Q m₀ chal r z hz; unfold stepSimCEagerSendTrack at hz
    simp only [hs, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨z₀, hz₀, hz⟩
    have hz₀_win : z₀.2.win = true := simulateQ_run_preserve (SM.oracleImpl c.fig (2 + 1) (c.qep + 1) SM.Config.h1)
      (fun st => st.win = true) (fun q' st hst => oracleImpl_run_of_win_true c.fig (2 + 1) (c.qep + 1) SM.Config.h1 q' st hst)
      _ s.1.1.2.1 hs z₀ hz₀
    split at hz
    · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hz₀_win
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact hz₀_win
  rcases q with ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w'⟩) | ⟨Q, w'⟩) | Q)
  · exact hsend Q m₀ none r' w hw
  · exact hsend Q m₀ (some m₁) r' w hw
  · dsimp only [simEagerImplCTrack, StateT.run_mk, stepSimCEagerTrack, stepSimCEagerDeliverTrack] at hw
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (.inl (.inl (.inr (Q, w')))) s.1.1 s.2 hs res hres
  · dsimp only [simEagerImplCTrack, StateT.run_mk, stepSimCEagerTrack] at hw
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (.inl (.inr (Q, w'))) s.1.1 s.2 hs res hres
  · dsimp only [simEagerImplCTrack, StateT.run_mk, stepSimCEagerTrack] at hw
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨res, hres, rfl⟩
    exact stepSimCEager_preserve_win_true c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inr Q) s.1.1 s.2 hs res hres

private theorem thb_evalDist_runSimCEagerTrack_stopped_win_of_lt_amb {α : Type} (c : Ctx PQ Pt ℓ)
    (j : ℕ) (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    (hstop : x.1.base.stopped = false) (hlt : j < x.1.base.amb) :
    𝒟[runSimCEagerTrack c (some j) oa x tr ec >>= fun r => pure (r.2.1.1.1.base.stopped && r.2.1.1.2.1.win)] =
      𝒟[(pure false : ProbComp Bool)] := by
  have hstep_sa : ∀ q_sm (x : JointC PQ Pt ℓ) (tr : c.Tr) ec z,
      z ∈ support (stepSimCEagerTrack c none q_sm x tr ec) →
      z.2.1.1.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ z.2.1.1.1.base.amb := by
    intro q_sm x tr ec z hz
    have hsend : ∀ Q m₀ chal r z, z ∈ support (stepSimCEagerSendTrack c none Q m₀ chal r x tr ec) →
        z.2.1.1.1.base.stopped = x.1.base.stopped ∧ x.1.base.amb ≤ z.2.1.1.1.base.amb := by
      intro Q m₀ chal r z hz; unfold stepSimCEagerSendTrack at hz; split at hz
      · cases hep : x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
        | none => rw [hep] at hz; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
        | some s₁ =>
          rw [hep] at hz; dsimp only at hz; split at hz
          · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
          · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨rq, _, hz⟩; split at hz
            · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, le_rfl⟩
            · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
              rcases hz with ⟨_, _, rfl⟩
              dsimp only; rw [c7_cxSend_base]; unfold simSendStep; dsimp only
              cases LibsignalSim.mkPub (P := c.P) x.sim.1 Q rq
                  (if s₁.epoch Q ≠ x.sim.1.mir.epoch Q then BitVec.ofNat 32 (x.sim.1.mir.idx Q - 1) else x.sim.1.pn Q) with
              | none => exact ⟨rfl, le_rfl⟩
              | some pp => rcases pp with ⟨_, _⟩; dsimp only; split <;> exact ⟨rfl, le_rfl⟩
      · simp only [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨z₀, hz₀, hz⟩
        have hz₀_sa := (tb_stPost_simSendCTrackHalted c Q m₀ chal r (x.1, tr) x.2.1 z₀ hz₀).2
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨hz₀_sa.1, hz₀_sa.2.ge⟩
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, _, rfl⟩; exact ⟨hz₀_sa.1, hz₀_sa.2.ge⟩
    rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact hsend Q m₀ none r z hz
    · exact hsend Q m₀ (some m₁) r z hz
    · simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨res, hres, rfl⟩
      exact n1_stepSimCEager_none_stopped_and_amb_le c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (.inl (.inl (.inr (Q, w)))) x ec res hres
    · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨res, hres, rfl⟩
      exact n1_stepSimCEager_none_stopped_and_amb_le c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (.inl (.inr (Q, w))) x ec res hres
    · simp only [stepSimCEagerTrack, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨res, hres, rfl⟩
      exact n1_stepSimCEager_none_stopped_and_amb_le c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (.inr Q) x ec res hres
  induction oa using OracleComp.inductionOn generalizing x tr ec with
  | pure a => simp [runSimCEagerTrack_pure, hstop]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inl_bind, bind_assoc]
      exact evalDist_bind_const_of_support _ _ (pure false) fun y _ => ih y x tr ec hstop hlt
    | inr q_sm =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inr_bind, bind_assoc]
      rw [stepSimCEagerTrack_some_eq_none_of_not_div c j q_sm x tr ec (Nat.ne_of_lt hlt)]
      refine evalDist_bind_const_of_support _ _ (pure false) fun r hr => ?_
      have hst := hstep_sa q_sm x tr ec r hr
      exact ih r.1 r.2.1.1 r.2.1.2 r.2.2 (hst.1.trans hstop) (Nat.lt_of_lt_of_le hlt hst.2)

private theorem thb_simRecvStepCGen_honest (c : Ctx PQ Pt ℓ) (c3a : Bool) (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (x : JointC PQ Pt ℓ) :
    (simRecvStepCGen c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep c3a Q w isDel x).2.1.base.honest =
      x.1.base.honest := by
  have honAcc : ∀ isDel' t i m ci? T pq' (s : SimState PQ Pt ℓ),
      (onAcceptPure c.qep Q w isDel' t i m ci? T pq' s).2.honest = s.honest := by
    intro isDel' t i m ci? T pq' s; unfold onAcceptPure; dsimp only; repeat' (first | rfl | split)
  have honAns : ∀ ci? T pq' res (s : SimState PQ Pt ℓ),
      (onAnswerPure c.qep Q w isDel ci? T pq' res s).2.honest = s.honest := by
    intro ci? T pq' res s; unfold onAnswerPure
    cases res with | none => rfl | some r => cases r with | rejected => rfl | accepted t i pm => exact honAcc isDel t i _ ci? T pq' s
  have honFwd : ∀ c3a' ci? T pq' (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) (y : JointC PQ Pt ℓ),
      (fwdCPure c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep c3a' Q w isDel ci? T pq' honestC c' y).2.1.base.honest =
        y.1.base.honest := by
    intro c3a' ci? T pq' honestC c' y; unfold fwdCPure; dsimp only
    cases honestC with
    | none => exact honAns ci? T pq' _ y.1.base
    | some hc =>
      dsimp only; split
      · cases predictReceiveWithSnapshots (fig := c.fig) (fs := c.fs) c.P y.1 Q w hc c' with
        | none => rfl
        | some o => cases o with
          | none => rfl
          | some tipm => rcases tipm with ⟨t, i, pm⟩; dsimp only; split <;> [exact honAcc true t i pm.2 ci? T pq' y.1.base; rfl]
      · exact honAns ci? T pq' _ y.1.base
  have hite : ∀ {P_c : Prop} [Decidable P_c] {a b : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ},
      a.2.1.base.honest = x.1.base.honest → b.2.1.base.honest = x.1.base.honest →
      (if P_c then a else b).2.1.base.honest = x.1.base.honest := by
    intro P_c _ _ _ ha hb; by_cases hc : P_c <;> simp only [hc, ite_true, ite_false]; exacts [ha, hb]
  unfold simRecvStepCGen; dsimp only
  refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
  cases (signalWireCodec c.P.codec).parse (w.take (w.length - 8)) with
  | none => rfl
  | some hb =>
    rcases hb with ⟨h, _⟩; dsimp only; refine hite rfl (hite rfl ?_)
    cases c.P.spqr.recv (x.1.base.pq Q) h.pqRatchet with
    | error _ => rfl
    | ok ps =>
      rcases ps with ⟨pq', _⟩; dsimp only
      cases (x.1.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci => dsimp only; exact hite rfl (honFwd c3a (some ci) h.senderRatchetKey pq' _ _ x)
      | none =>
        dsimp only; refine hite rfl (hite rfl ?_)
        set x₁ : JointC PQ Pt ℓ :=
          if (inReceiveOnlyEpoch x.1.base.mir Q || (Q == Party.A && (x.1.base.chains Q).any (·.key.isNone))) then
            ({ x.1 with base := { x.1.base with amb := x.1.base.amb + 1 } }, x.2) else x
        have hx₁ : x₁.1.base.honest = x.1.base.honest := by dsimp only [x₁]; split <;> rfl
        refine hite hx₁ ?_
        cases c.decT h.senderRatchetKey with
        | none => exact hx₁
        | some _ =>
          dsimp only; refine hite ?_ ?_
          · unfold fwdEvictCPure; dsimp only; split
            · exact hx₁
            · exact (honFwd false none h.senderRatchetKey pq' none _ x₁).trans hx₁
          · exact (honFwd c3a none h.senderRatchetKey pq' _ _ x₁).trans hx₁

private theorem stepSimCEager_nonSend_preserve_honest (c : Ctx PQ Pt ℓ) (q_sm : (SMSpec PQ ℓ).Domain)
    (x : JointC PQ Pt ℓ) (ec : Party → BitVec 256)
    (hns : (∃ Q w, q_sm = .inl (.inl (.inr (Q, w)))) ∨ (∃ Q w, q_sm = .inl (.inr (Q, w))) ∨ ∃ Q, q_sm = .inr Q) :
    ∀ z ∈ support (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none q_sm x ec),
      z.2.1.1.base.honest = x.1.base.honest := by
  intro z hz
  rcases hns with ⟨Q, w, rfl⟩ | ⟨Q, w, rfl⟩ | ⟨Q, rfl⟩
  · rw [stepSimCEager_deliver_of_not_stops c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none Q w x ec
      (simRecvUsesCoin_none c.P c.encT c.decT Q w true x.sim)
      (simRecvStops_none c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep Q w true x.sim)] at hz
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact thb_simRecvStepCGen_honest c true Q w true x
  · change z ∈ support (stepSimCEagerInject c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none Q w x ec) at hz
    unfold stepSimCEagerInject at hz
    rw [simRecvUsesCoin_none c.P c.encT c.decT Q w false x.sim] at hz
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, evictStopsC_none, stepSimC,
      simRecvStops_none c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep Q w false x.sim,
      stepSimCNone_inject_eq, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; exact thb_simRecvStepCGen_honest c true Q w false x
  · change z ∈ support (stepSimCEagerCorr c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none Q x ec) at hz
    unfold stepSimCEagerCorr at hz
    change z ∈ support (stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inr Q) x >>= _) at hz
    rw [c8_stepSimCNone_corr_eq] at hz
    simp only [pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩; unfold c8_simCorrPureC; dsimp only
    split
    · rfl
    · split
      · rfl
      · cases corrPure Q x.2.1 with | mk o _ => cases o <;> rfl

private def stepEnvC_track {α : Type} (c : Ctx PQ Pt ℓ) (post : α → Bool)
    (q_sm : (SMSpec PQ ℓ).Domain) (cont : (SMSpec PQ ℓ).Range q_sm → SMAdv PQ ℓ α)
    (honest₀ : List (List (BitVec 8) × Fig8C Pt))
    (updR : (SMSpec PQ ℓ).Range q_sm → c.SessTr) (updC : (SMSpec PQ ℓ).Range q_sm → c.Tr) :
    StepEnvC PQ Pt ℓ ((SMSpec PQ ℓ).Range q_sm) where
  contR ans s_R := runRContTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 (cont ans) s_R (updR ans) >>= fun z => pure (post z.1.1 || z.1.2.win)
  contSim ans x ec := runSimCEagerTrack c none (cont ans) x (updC ans) ec >>= fun z => pure (post z.1 || z.2.1.1.2.1.win)
  contWin0 ans x ec := runSimCEagerTrack c none (cont ans) x (updC ans) ec >>= fun z => pure z.2.1.1.2.1.win
  contWinS j ans x ec := runSimCEagerTrack c (some j) (cont ans) x (updC ans) ec >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win)
  contEps ans s_R := runRContTrack c.P.C.F c.K c.sm 3 c.qep c.cfgD0 (cont ans) s_R (updR ans) >>= fun z =>
    pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0)))
  contHid ans x ec := runHidCTrack c (cont ans) x (updC ans) ec
  postOk sC' := sC'.base.honest = honest₀
  h_stopped_win j ans x ec hstop _ := sb_evalDist_runSimCEagerTrack_stopped c (some j) (cont ans) x (updC ans) ec hstop
  h_lt_amb j ans x ec hstop hlt := thb_evalDist_runSimCEagerTrack_stopped_win_of_lt_amb c j (cont ans) x (updC ans) ec hstop hlt
  h_win_sim ans x ec hwin := thb_evalDist_runSimCEagerTrack_win_true c (cont ans) x (updC ans) ec hwin _ (fun _ hz => by simp [hz])
  h_win_win0 ans x ec hwin := thb_evalDist_runSimCEagerTrack_win_true c (cont ans) x (updC ans) ec hwin _ (fun _ hz => by simp [hz])
  h_win_R ans s_R hwin := thb_evalDist_runRContTrack_preserve c.P.C.F c.K c.sm 3 c.qep c.cfgR1
    (fun st => st.win = true) (fun q st hst => oracleImplR_run_of_win_true _ 3 c.qep _ q st hst)
    (cont ans) s_R (updR ans) hwin _ (fun _ hz => by simp [hz])
  h_eps0 ans s_R heps := thb_evalDist_runRContTrack_preserve c.P.C.F c.K c.sm 3 c.qep c.cfgD0
    eps0Cond (fun q st hst => oracleImplR_run_of_eps0 _ 3 c.qep _ q st hst)
    (cont ans) s_R (updR ans) heps _ (fun _ hz => by rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
  h_fl ans x ec hfl := evalDist_runHidCTrack_of_fl_true c (cont ans) x (updC ans) ec hfl

private theorem closeByStateCTrack_of_closeByStateCK {α : Type} (c : Ctx PQ Pt ℓ) (q : ℕ)
    (δ : ℝ≥0∞) (post : α → Bool) (q_sm : (SMSpec PQ ℓ).Domain)
    (cont : (SMSpec PQ ℓ).Range q_sm → SMAdv PQ ℓ α)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (updR : (SMSpec PQ ℓ).Range q_sm → c.SessTr) (updC : (SMSpec PQ ℓ).Range q_sm → c.Tr)
    (hhon : ∀ z ∈ support (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none q_sm (sC, s_fig8, fl) ec),
      z.2.1.1.base.honest = sC.base.honest)
    (hstepR : ∀ cfg, stepRTrack c.P.C.F c.K c.sm 3 c.qep cfg q_sm s_R stTrR =
      (stepR c.sm 3 c.qep cfg q_sm s_R >>= fun res_s => pure (res_s, updR res_s.1)))
    (hstepS : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, fl) trC ec =
      (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k q_sm (sC, s_fig8, fl) ec >>=
        fun res => pure (res.1, ((res.2.1, updC res.1), res.2.2))))
    (h : CloseByStateCK c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q δ q_sm
      (stepEnvC_track c post q_sm cont sC.base.honest updR updC) s_R sC s_fig8 fl ec winBefore) :
    CloseByStateCTrack c q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q_sm)) >>= cont)
      s_R stTrR sC trC s_fig8 fl ec winBefore := by
  have h' := h hhon
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all ?_ ?_ ?_ ?_ ?_ h'
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind, stepEnvC_track]
  · simp only [runSimCEagerTrack_inr_bind, hstepS, bind_assoc, pure_bind, stepEnvC_track]
  · intro idx _; unfold runWinAtCTrack
    cases idx with
    | zero => simp only [runSimCEagerTrack_inr_bind, hstepS, bind_assoc, pure_bind, stepEnvC_track]
    | succ j =>
      dsimp only [stepEnvC_track]; split
      · rfl
      · simp only [runSimCEagerTrack_inr_bind, hstepS, bind_assoc, pure_bind]
  · simp only [runRContTrack_inr_bind, hstepR, bind_assoc, pure_bind, stepEnvC_track]
  · simp only [runHidCTrack, runSimCEagerTrack_inr_bind, hstepS, bind_assoc, pure_bind, stepEnvC_track]

private theorem closeByPostK_track_of_closeByStateCTrack {α : Type} (c : Ctx PQ Pt ℓ) (q : ℕ)
    (δ : ℝ≥0∞) (post : α → Bool) (q_sm : (SMSpec PQ ℓ).Domain)
    (cont : (SMSpec PQ ℓ).Range q_sm → SMAdv PQ ℓ α)
    (honest₀ : List (List (BitVec 8) × Fig8C Pt))
    (updR : (SMSpec PQ ℓ).Range q_sm → c.SessTr) (updC : (SMSpec PQ ℓ).Range q_sm → c.Tr)
    (ans : (SMSpec PQ ℓ).Range q_sm) (s_R' : GhostGS PQ ℓ) (sC' : SimCSt PQ Pt ℓ)
    (s_fig8' : Fig8GS Pt ℓ) (fl' : Bool) (ec' : Party → BitVec 256) (winBefore' : ℕ → Bool)
    (h : sC'.base.honest = honest₀ →
      CloseByStateCTrack c q δ post (cont ans) s_R' (updR ans) sC' (updC ans) s_fig8' fl' ec' winBefore') :
    CloseByPostK c.P ℓ c.Dh c.encPt c.qep q δ (stepEnvC_track c post q_sm cont honest₀ updR updC)
      ans s_R' sC' s_fig8' fl' ec' winBefore' := fun hhon =>
  closeByRefinesH_congr_all rfl rfl (fun idx _ => by cases idx <;> rfl) rfl rfl (h hhon)

private theorem stepRTrack_deliver_eq_stepDeliverTrR (c : Ctx PQ Pt ℓ)
    (cfg : SM.ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (Q : Party) (w : List (BitVec 8)) (s : GhostGS PQ ℓ) (stTrR : c.SessTr) :
    stepRTrack c.P.C.F c.K c.sm 3 c.qep cfg (.inl (.inl (.inr (Q, w)))) s stTrR =
      (stepR c.sm 3 c.qep cfg (.inl (.inl (.inr (Q, w)))) s >>= fun res_s =>
        pure (res_s, stepDeliverTrR c.P.C.F c.K stTrR Q w res_s.1)) := by
  rw [stepRTrack_deliver_eq]; congr 1; funext ⟨ans, s'⟩; dsimp only [stepDeliverTrR]
  have hbeq : ∀ a b : List (BitVec 8), instBEqOfDecidableEq.beq a b = (a == b) := fun a b => by
    by_cases h : a = b <;> simp [instBEqOfDecidableEq, h]
  have hj : List.findIdx? (fun wp => instBEqOfDecidableEq.beq wp.1 w && instBEqOfDecidableEq.beq wp.2 Q.other) stTrR.2.reverse =
      List.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) stTrR.2.reverse := by
    congr 1; funext wp; rw [hbeq]
  rw [hj]; cases ans with | none => rfl | some rr => cases rr <;> cases List.findIdx? _ _ <;> rfl

/-! ## Unified `simSendCTrackHalted` unrolling and pre-latch send step -/

private def fig8SendPure (c : Ctx PQ Pt ℓ) (Q : Party) (pub : LibsignalMsgPublicPart)
    (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (c_cka : BitVec 256) (bad : Bool) (s_f : Fig8GS Pt ℓ) :
    Option (Fig8C Pt) × Fig8GS Pt ℓ :=
  chal.elim (transmitPure c.fig 3 (c.qep + 1) Q (pub, m₀) c_cka bad s_f)
    (fun m₁ => challPure c.fig 3 (c.qep + 1) SM.Config.h1 Q (pub, m₀) (pub, m₁) c_cka bad s_f)

private theorem simulateQ_fig8Send_run {α : Type} (c : Ctx PQ Pt ℓ) (Q : Party)
    (pub : LibsignalMsgPublicPart) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (rc : Option (BitVec 256)) (m : Fig8Comp Pt ℓ (Option (Fig8C Pt)))
    (hm : m = match chal with
      | none => SM.transmitQuery Q (pub, m₀) rc
      | some m₁ => SM.challQuery Q (pub, m₀) (pub, m₁) rc)
    (k : Option (Fig8C Pt) → Fig8Comp Pt ℓ α) (s_f : Fig8GS Pt ℓ) :
    (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (m >>= k)).run s_f =
      if s_f.win then (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (k none)).run s_f
      else SM.samIfNec rc >>= fun cb =>
        let r := fig8SendPure c Q pub m₀ chal cb.1 cb.2 s_f
        (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (k r.1)).run r.2 := by
  subst hm; cases chal with
  | none => dsimp only [fig8ImplH1, fig8SendPure]; rw [simulateQ_transmitQuery_run]; rfl
  | some m₁ => dsimp only [fig8ImplH1, fig8SendPure]; rw [simulateQ_challQuery_run]; rfl

private theorem samCoin_fig8_lift_bind {α : Type} (fig : Fig8Sch Pt ℓ) (qep : ℕ)
    (r : Option (BitVec 512)) (m : Fig8Comp Pt ℓ (BitVec 512)) (hm : m = liftM (samCoin r))
    (k : BitVec 512 → Fig8Comp Pt ℓ α) (s_f : Fig8GS Pt ℓ) :
    (simulateQ (fig8ImplH1 fig (qep + 1)) (m >>= k)).run s_f =
      samCoin r >>= fun rq => (simulateQ (fig8ImplH1 fig (qep + 1)) (k rq)).run s_f := by
  rw [hm]; exact simulateQ_fig8ImplH1_liftM_bind fig qep (samCoin r) k s_f

private theorem optCka_support {α : Type} (fig : Fig8Sch Pt ℓ) (qep : ℕ) (r : Option (BitVec 512))
    (m : Fig8Comp Pt ℓ (Option (BitVec 256)))
    (hm : m = match r with | some _ => some <$> liftM unif256 | none => pure none)
    (k : Option (BitVec 256) → Fig8Comp Pt ℓ α) (s_f : Fig8GS Pt ℓ) (z : α × Fig8GS Pt ℓ)
    (hz : z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) (m >>= k)).run s_f)) :
    ∃ rc_opt : Option (BitVec 256), z ∈ support ((simulateQ (fig8ImplH1 fig (qep + 1)) (k rc_opt)).run s_f) := by
  subst hm; cases r with
  | none => exact ⟨none, by simpa only [pure_bind] using hz⟩
  | some _ =>
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] at hz
    rw [simulateQ_fig8ImplH1_liftM_bind, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨c_cka, _, hz⟩; exact ⟨some c_cka, hz⟩

private theorem simSendCTrackHalted_early_eq (c : Ctx PQ Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (sC : SimCSt PQ Pt ℓ) (trC : c.Tr) (s_fig8 : Fig8GS Pt ℓ)
    (hearly : (sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)) = true ∨
      sC.base.mir.epMgmt 3 c.qep Q r.isSome = none ∨
      ∃ s₁, sC.base.mir.epMgmt 3 c.qep Q r.isSome = some s₁ ∧ (chal.isSome && !(s₁.safeCh 3 Q)) = true) :
    (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
      ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run (sC, trC))).run s_fig8 =
      pure ((none, (sC, trC)), s_fig8) := by
  unfold simSendCTrackHalted; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hearly with h1 | h2 | ⟨s₁, hep, hch⟩
  · simp [h1, StateT.run_pure]
  · by_cases h1 : (sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)) = true
    · simp [h1, StateT.run_pure]
    · simp [Bool.eq_false_iff.mpr h1, h2, StateT.run_pure]
  · by_cases h1 : (sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)) = true
    · simp [h1, StateT.run_pure]
    · simp [Bool.eq_false_iff.mpr h1, hep, hch, StateT.run_pure]

private theorem simSendCTrackHalted_run_eq (c : Ctx PQ Pt ℓ) (Inv : PQ → Prop)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (sC : SimCSt PQ Pt ℓ) (tr : c.Tr) (s_f : Fig8GS Pt ℓ)
    (hwin : s_f.win = false) (hpq : ∀ R, Inv (sC.base.pq R)) (hW0 : Corr.SpqrSendTotalOn c.P.spqr Inv) :
    (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
      ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run (sC, tr))).run s_f =
      if sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q) then
        pure ((none, (sC, tr)), s_f)
      else match sC.base.mir.epMgmt 3 c.qep Q r.isSome with
      | none => pure ((none, (sC, tr)), s_f)
      | some s₁ =>
        if chal.isSome && !(s₁.safeCh 3 Q) then pure ((none, (sC, tr)), s_f)
        else
          samCoin r >>= fun rq =>
          let tr' := stepKemFailSend c.P.C.F c.K tr Q rq
          if tr'.cand.isSome then pure ((none, (sC, { tr with cand := tr'.cand })), s_f)
          else
            unif256 >>= fun c_cka =>
            let res := simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal r.isSome s₁ rq c_cka (sC.base, s_f)
            let tr'' := if res.1.isSome then tr' else { tr with cand := tr'.cand }
            pure ((res.1, (cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q sC res.2.1 res.1, tr'')), res.2.2) := by
  unfold simSendCTrackHalted; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hg : (sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)) = true
  · simp [hg, StateT.run_pure]
  · simp only [hg, Bool.false_eq_true, ite_false]
    cases hep : sC.base.mir.epMgmt 3 c.qep Q r.isSome with
    | none => simp [hep, StateT.run_pure]
    | some s₁ =>
      simp only [hep]
      by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp [hch, StateT.run_pure]
      · simp only [hch, Bool.false_eq_true, ite_false, idHook_lift, StateT.run_bind, StateT.run_lift,
          map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        rw [samCoin_fig8_lift_bind c.fig c.qep r _ (by cases r <;> rfl) _ s_f]; congr 1; funext rq
        by_cases hc : (stepKemFailSend c.P.C.F c.K tr Q rq).cand.isSome = true
        · simp [hc, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
        · have hc_f := Bool.eq_false_iff.mpr hc
          simp only [hc_f, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_lift, idHook_lift,
            bind_assoc, pure_bind]
          have hmk := Option.isSome_iff_exists.mp (mkPub_isSomeW c.P Inv sC.base Q rq
            (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) hpq hW0)
          rcases hmk with ⟨⟨pq', pub⟩, hmk⟩
          have hsim_eq : ∀ (b : Bool) (c_cka : BitVec 256),
              simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal b s₁ rq c_cka (sC.base, s_f) =
                let z := fig8SendPure c Q pub m₀ chal c_cka b s_f
                match z.1 with
                | none => (none, (sC.base, z.2))
                | some c_out =>
                  let w := toWire c_out
                  (some w, ({ sC.base with
                    mir := s₁.record 3 Q () ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, w⟩ chal.isSome,
                    pq := Function.update sC.base.pq Q pq',
                    pn := Function.update sC.base.pn Q
                      (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q),
                    honest := (w, c_out) :: sC.base.honest }, z.2)) := fun b c_cka => by
            unfold simSendStep fig8SendPure; dsimp only; rw [hmk]; cases chal <;> rfl
          cases r with
          | some _ =>
            simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
            rw [simulateQ_fig8ImplH1_liftM_bind]; congr 1; funext c_cka
            simp only [hmk, StateT.run_bind, StateT.run_lift, idHook_lift, map_eq_bind_pure_comp,
              Function.comp_apply, bind_assoc, pure_bind]
            rw [simulateQ_fig8Send_run c Q pub m₀ chal (some c_cka) _ (by cases chal <;> rfl)]
            simp only [hwin, Bool.false_eq_true, ite_false, SM.samIfNec, pure_bind, Option.isSome_some,
              hsim_eq true c_cka]
            rcases hfp : fig8SendPure c Q pub m₀ chal c_cka true s_f with ⟨res_f, s_f'⟩
            cases res_f with
            | none => simp [hfp, cxSend, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
            | some _ =>
              simp [hfp, cxSend, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
              cases (sC.kept Q).full <;> rfl
          | none =>
            simp only [hmk, StateT.run_bind, StateT.run_lift, idHook_lift, map_eq_bind_pure_comp,
              Function.comp_apply, bind_assoc, pure_bind]
            rw [simulateQ_fig8Send_run c Q pub m₀ chal none _ (by cases chal <;> rfl)]
            simp only [hwin, Bool.false_eq_true, ite_false, SM.samIfNec, map_eq_bind_pure_comp,
              Function.comp_apply, bind_assoc, pure_bind]
            congr 1; funext c_cka
            simp only [Option.isSome_none, hsim_eq false c_cka]
            rcases hfp : fig8SendPure c Q pub m₀ chal c_cka false s_f with ⟨res_f, s_f'⟩
            cases res_f with
            | none => simp [hfp, cxSend, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
            | some _ =>
              simp [hfp, cxSend, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure]
              cases (sC.kept Q).full <;> rfl

private theorem simSendCTrackHalted_support (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop) (q r : ℕ)
    (hS : SpqrCLocal c.P.spqr q Inv) (hr0 : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r_opt : Option (BitVec 512))
    (sC : SimCSt PQ Pt ℓ) (tr : c.Tr) (s_f : Fig8GS Pt ℓ)
    (hpq : ∀ R, InvB Inv q r (sC.base.pq R))
    (z : (Option (List (BitVec 8)) × (SimCSt PQ Pt ℓ × c.Tr)) × Fig8GS Pt ℓ)
    (hz : z ∈ support ((simulateQ (fig8ImplH1 c.fig (c.qep + 1))
        ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r_opt).run (sC, tr))).run s_f)) :
    z.1.2.1.base.stopped = sC.base.stopped ∧
    (∀ R, InvB Inv q (r - 1) (z.1.2.1.base.pq R)) ∧
    (z.1.1.isNone = true → z.1.2.1 = sC) ∧
    (s_f.win = true → z.1.2.1 = sC ∧ z.2 = s_f) := by
  have hpq_sub : ∀ R, InvB Inv q (r - 1) (sC.base.pq R) := fun R => InvB.mono (by omega) (hpq R)
  unfold simSendCTrackHalted at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hg1 : sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)
  · simp [hg1, StateT.run_pure, simulateQ_pure] at hz; subst hz
    exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [hg1, Bool.false_eq_true, ite_false] at hz
    cases hep : sC.base.mir.epMgmt 3 c.qep Q r_opt.isSome with
    | none => simp [hep, StateT.run_pure, simulateQ_pure] at hz; subst hz
              exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    | some s₁ =>
      simp only [hep] at hz
      by_cases hch : chal.isSome && !(s₁.safeCh 3 Q)
      · simp [hch, StateT.run_pure, simulateQ_pure] at hz; subst hz
        exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
      · simp only [hch, Bool.false_eq_true, ite_false, idHook_lift, StateT.run_bind, StateT.run_lift,
          map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] at hz
        rw [samCoin_fig8_lift_bind c.fig c.qep r_opt _ (by cases r_opt <;> rfl) _ s_f, MonadAttach.mem_support_bind] at hz
        rcases hz with ⟨rq, _, hz⟩
        by_cases hcand : (stepKemFailSend c.P.C.F c.K tr Q rq).cand.isSome
        · simp [hcand, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure] at hz; subst hz
          exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
        · have hcand_f := Bool.eq_false_iff.mpr hcand
          simp only [hcand_f, Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_lift,
            idHook_lift, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] at hz
          rcases optCka_support c.fig c.qep r_opt _ (by cases r_opt <;> rfl) _ s_f z hz with ⟨rc_opt, hz⟩
          cases hmk : LibsignalSim.mkPub (P := c.P) sC.base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with
          | none =>
            simp only [hmk, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hz; subst hz
            exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
          | some pp =>
            rcases pp with ⟨pq', pub⟩
            have hupd := pq_update_inv (Q := Q) hpq_sub (mkPub_invB c.P hS hr0 sC.base Q rq _ pq' pub hpq hmk)
            simp only [hmk, StateT.run_bind, StateT.run_lift, idHook_lift, map_eq_bind_pure_comp,
              Function.comp_apply, bind_assoc, pure_bind] at hz
            rw [simulateQ_fig8Send_run c Q pub m₀ chal rc_opt _ (by cases chal <;> rfl)] at hz
            by_cases hw : s_f.win = true
            · simp [hw, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure] at hz; subst hz
              exact ⟨rfl, hpq_sub, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
            · simp only [hw, Bool.false_eq_true, ite_false, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
              rcases hz with ⟨cb, _, hz⟩
              cases hz1 : (fig8SendPure c Q pub m₀ chal cb.1 cb.2 s_f).1 with
              | none =>
                simp [hz1, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure] at hz; subst hz
                exact ⟨rfl, hpq_sub, fun _ => rfl, fun h => False.elim (hw h)⟩
              | some c_out =>
                simp [hz1, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure] at hz; subst hz
                exact ⟨rfl, hupd, fun hno => by simp at hno, fun h => False.elim (hw h)⟩

private theorem fig8_send_sender_eq (c : Ctx PQ Pt ℓ) (Inv : PQ → Prop) (q r : ℕ) (x₀ : BitVec 256)
    (Q : Party) (pub : LibsignalMsgPublicPart) (m_enc : Plain ℓ)
    (s_R : GhostGS PQ ℓ) (s : SimState PQ Pt ℓ) (s_fig8 : Fig8GS Pt ℓ)
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hsim : SimInvC c.P Inv ℓ c.Dh c.encPt c.encT c.qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (hnoBob : SM.noBobSendInEpoch0 s.mir Q = true) :
    Party.senderOf ((c.fig.send (s_fig8.st Q) (pub, m_enc) (ec Q)).2.1.1) = Q := by
  cases hinw : inReceiveOnlyEpoch s.mir Q with
  | false =>
    rcases sendsIn_of_inWin_false s.mir Q hnoBob hinw with ⟨hsends, _⟩
    have hnot_succ : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = false := by
      rw [hsim.hst_id Q, hsim.htcur Q]; exact sendsIn_succ_of_sendsIn Q (s.mir.epoch Q) hsends
    rcases hsim.hspur Q with ⟨_, _, _, hinw_Q, _⟩
    rcases hinw_Q hinw with ⟨_, _, v, hvS, _⟩
    unfold Ctx.fig lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG; dsimp only
    rw [hnot_succ, ite_eq_right Bool.false_ne_true, hvS, hsim.htcur Q]
    cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends ⊢ <;> omega
  | true =>
    have hsends_succ : Q.sendsIn (s.mir.epoch Q + 1) = true := (sendsIn_succ_of_inWin_true s.mir Q hinw).2
    have hsucc : (s_fig8.st Q).id.sendsIn ((s_fig8.st Q).tcur + 1) = true := by
      rw [hsim.hst_id Q, hsim.htcur Q]; exact hsends_succ
    rcases hsim.hspur Q with ⟨_, _, hinw_Q, _, _⟩
    have hγ := (hinw_Q hinw).2.1
    unfold Ctx.fig lFig8 SM.Construction.scheme SM.Construction.send lFS FSAEAD.fromAEADPRG dhScheme; dsimp only
    rw [hsucc, ite_eq_left rfl, hγ, hsim.htcur Q]
    cases Q <;> simp [Party.sendsIn, Party.senderOf] at hsends_succ ⊢ <;> omega

private theorem simSendStep_preserves_simInvCXTrack {Inv : ℕ → PQ → Prop} {q : ℕ} {δ : ℝ≥0∞}
    (c : Ctx PQ Pt ℓ) (H : Hyp c Inv q δ) {r : ℕ} (hr : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXTrack c Inv q r x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp)
    (hnoBob_mir : SM.noBobSendInEpoch0 sC.base.mir Q = true)
    (hep_mir : sC.base.mir.epMgmt 3 c.qep Q bad = some s₁)
    (hsafeCh : chal.isSome = true → s₁.safeCh 3 Q = true) :
    let fR := chal.elim (transmitPure c.sm.sendPart 3 c.qep Q m₀ rq bad s_R)
      (fun m₁ => challPure c.sm.sendPart 3 c.qep SM.Config.h1 Q m₀ m₁ rq bad s_R)
    let res := simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal bad s₁ rq (ec Q) (sC.base, s_fig8)
    let ec' := if inReceiveOnlyEpoch sC.base.mir Q then Function.update ec Q 0 else ec
    let sC' := cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q sC res.2.1 res.1
    let tr' := stepKemFailSend c.P.C.F c.K trC Q rq
    ∃ w : List (BitVec 8),
      fR.1 = some w ∧ res.1 = some w ∧ res.2.1.amb = sC.base.amb ∧
      remWin c.qep res.2.1.mir ≤ remWin c.qep sC.base.mir ∧
      (inReceiveOnlyEpoch sC.base.mir Q = true → updateAllEagerCoins sC.base.mir res.2.1.mir (· == Q) ec = pure ec') ∧
      (inReceiveOnlyEpoch sC.base.mir Q = false →
        updateAllEagerCoins sC.base.mir res.2.1.mir (fun _ => false) ec = pure ec' ∧
        ∀ c_cka : BitVec 256,
          simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal bad s₁ rq c_cka (sC.base, s_fig8) = res) ∧
      SimInvCXTrack c Inv q (r - 1) x₀ fR.2 (ofRefTrack tr', (w, Q) :: stTrR.2) sC' tr' res.2.2 ec' winBefore epExp := by
  intro fR res ec' sC' tr'
  have hpres := c7_simSendStep_preserves_simInvC c.P Inv ℓ c.Dh H.hDh c.encPt c.encT c.decT c.idOf
    H.hX H.hD H.hrt H.hid c.lam c.qep q r H.hS H.hq32 hr Q m₀ chal bad s₁ rq x₀ s_R sC.base s_fig8
    ec winBefore epExp hinv.hcx.hsim hnoBob_mir hep_mir hsafeCh
  rcases simSendStep_preserves_simInvC_core c.P (InvB Inv q r) (InvB Inv q (r - 1)) ℓ c.Dh c.encPt
      c.encT c.decT c.idOf H.hX H.hrt H.hid c.lam c.qep q r H.hq32 hr Q m₀ chal bad s₁ rq x₀ s_R
      sC.base s_fig8 ec winBefore epExp hinv.hcx.hsim
      (spqrCLocal_total H.hS hr (sC.base.pq Q) rq (hinv.hcx.hsim.hpqInv Q))
      (spqrCLocal_noSendPanic H.hS hr (sC.base.pq Q) rq (hinv.hcx.hsim.hpqInv Q))
      (fun pq' _ _ hspqr R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [Function.update_self]; exact InvB.send H.hS hr (hinv.hcx.hsim.hpqInv R) hspqr
        · rw [Function.update_of_ne hRQ]; exact InvB.mono (Nat.sub_le r 1) (hinv.hcx.hsim.hpqInv R))
      hnoBob_mir hep_mir hsafeCh with
    ⟨hfR_eq, hamb, hrem, hinw_t, hinw_f, hsimC, _, _, pub, m_enc, w, hres1, hhon_eq, _, _, _⟩
  have hbase : sC'.base = res.2.1 := c7_cxSend_base c.P c.Dh c.encPt c.encT c.idOf c.lam Q sC res.2.1 res.1
  rcases hpres.2.2.2.2.2.2.1 hinv.hcx.huniq hinv.hcx.hidx with ⟨huniq', hidx'⟩
  rcases hpres.2.2.2.2.2.2.2 sC rfl hinv.hcx.hkept hinv.hcx.hsync with ⟨hkept', hsync'⟩
  have hcx' : SimInvCX c.P Inv ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep q (r - 1) x₀ fR.2 sC' res.2.2 ec' winBefore epExp :=
    ⟨hbase ▸ hsimC, hbase ▸ huniq', hkept', hbase ▸ hidx', hsync'⟩
  have hsender := fig8_send_sender_eq c (InvB Inv q r) q r x₀ Q pub m_enc s_R sC.base s_fig8 ec
    winBefore epExp hinv.hcx.hsim hnoBob_mir
  refine ⟨w, hfR_eq.trans hres1, hres1, hamb, hrem, hinw_t, hinw_f, ⟨hcx', rfl, ?_⟩⟩
  rw [hbase, hhon_eq]; simp only [honestWiresOf, List.map_cons, hsender, hinv.hhw]

private theorem closeByStateCTrack_send_step {α : Type} {Inv : ℕ → PQ → Prop} {q : ℕ} {δ : ℝ≥0∞}
    (c : Ctx PQ Pt ℓ) (H : Hyp c Inv q δ) {r : ℕ} (hr : 0 < r) (post : α → Bool)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (rc : Option (BitVec 512))
    (q_sm : (SMSpec PQ ℓ).Domain)
    (hq_sm : q_sm = match chal with
      | none => .inl (.inl (.inl (.inl (Q, m₀, rc))))
      | some m₁ => .inl (.inl (.inl (.inr (Q, m₀, m₁, rc)))))
    (cont : Option (List (BitVec 8)) → SMAdv PQ ℓ α) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXTrack c Inv q r x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCXTrack c Inv q (r - 1) x₀ s_R' stTrR' sC' trC' s_fig8' ec' winBefore' epExp' →
      CloseByStateCTrack c q δ post (cont ans) s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore') :
    CloseByStateCTrack c q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q_sm)) >>=
        (fun a => cont (cast (by subst hq_sm; cases chal <;> rfl) a)))
      s_R stTrR sC trC s_fig8 false ec winBefore := by
  subst hq_sm
  let s := sC.base
  let q_sm : (SMSpec PQ ℓ).Domain := match chal with
    | none => .inl (.inl (.inl (.inl (Q, m₀, rc))))
    | some m₁ => .inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))
  have hrange : (SMSpec PQ ℓ).Range q_sm = Option (List (BitVec 8)) := by cases chal <;> rfl
  have hD0 := stepRTrack_D0_eq_of_simInvC c (InvB Inv q r) q r x₀ q_sm s_R stTrR s s_fig8 ec winBefore epExp
    hinv.hcx.hsim (by cases chal <;> (intro _ h; dsimp [q_sm] at h; nomatch h))
  have hwin_R := hinv.hcx.hsim.hmeta.hwin_R
  have hwin_mir := hinv.hcx.hsim.hmeta.hwin_mir
  have hwin_fig8 := hinv.hcx.hsim.hmeta.hwin_fig8
  have hstop := hinv.hcx.hsim.hmeta.hstop
  have hnoBob_R := hinv.hcx.hsim.hmeta.noBobEpoch0_R Q
  have hW0 := spqrCLocal_total H.hS hr
  have hstepR_def : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR =
      (stepRTrackSend c.P.C.F c.K c.sm 3 c.qep c.cfgR1 Q m₀ chal rc s_R stTrR >>= fun z =>
        pure ((cast hrange.symm z.1.1, z.1.2), z.2)) := by
    cases chal <;> simp [q_sm, stepRTrackSend]
  have hstepSim_def : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
      (stepSimCEagerSendTrack c k Q m₀ chal rc (sC, s_fig8, false) trC ec >>= fun r =>
        pure (cast hrange.symm r.1, r.2)) := fun k => by cases chal <;> simp [q_sm, stepSimCEagerTrack]
  have hih_stay : CloseByStateCTrack c q δ post (cont (cast hrange (cast hrange.symm none)))
      s_R stTrR sC trC s_fig8 false ec winBefore := by
    simpa using ih none s_R stTrR sC trC s_fig8 false ec winBefore epExp
      ⟨hinv.hcx.mono_r (Nat.sub_le r 1), hinv.htr, hinv.hhw⟩
  cases hnoBob_mir : SM.noBobSendInEpoch0 s.mir Q
  · have hguard : (!SM.noBobSendInEpoch0 s.mir Q) = true := by rw [hnoBob_mir]; rfl
    have hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR =
        pure ((cast hrange.symm none, s_R), stTrR) := by
      rw [hstepR_def, stepRTrackSend_eq]
      change ((if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure ((none, s_R), stTrR) else _) >>= _) = _
      rw [hnoBob_R, hwin_R, hguard, Bool.true_or, ite_eq_left rfl, pure_bind]
    have hstepSim : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
        pure (cast hrange.symm none, (((sC, s_fig8, false), trC), ec)) := fun k => by
      rw [hstepSim_def k]; unfold stepSimCEagerSendTrack; dsimp only
      rw [hstop, hwin_mir, hguard, Bool.false_or, Bool.false_or, Bool.not_true, Bool.and_false,
        ite_eq_right Bool.false_ne_true,
        simSendCTrackHalted_early_eq c Q m₀ chal rc sC trC s_fig8 (Or.inl (by simp [s, hstop, hwin_mir, hnoBob_mir])),
        pure_bind]; simp
    exact closeByStateCTrack_inr_same_amb_bind_const_R c q δ post q_sm (fun a => cont (cast hrange a))
      s_R s_R stTrR stTrR sC sC trC trC s_fig8 s_fig8 false false ec ec winBefore (pure ())
      (cast hrange.symm none) hD0 (by rw [hstepR, pure_bind]) (hstepSim none) (fun idx _ => hstepSim (some idx))
      rfl le_rfl hih_stay
  · have hguard_f : (!SM.noBobSendInEpoch0 s.mir Q) = false := by rw [hnoBob_mir]; rfl
    cases hep_mir : s.mir.epMgmt 3 c.qep Q rc.isSome with
    | none =>
      have hep_R := hinv.hcx.hsim.hmeta.epMgmt_none Q c.qep rc.isSome hep_mir
      have hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR =
          samCoin rc >>= fun _ => pure ((cast hrange.symm none, s_R), stTrR) := by
        rw [hstepR_def, stepRTrackSend_eq]
        change ((if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure ((none, s_R), stTrR) else _) >>= _) = _
        rw [hnoBob_R, hwin_R, hguard_f, Bool.false_or, ite_eq_right Bool.false_ne_true, bind_assoc]
        congr 1; funext rq; rw [hep_R, pure_bind]
      have hstepSim : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
          pure (cast hrange.symm none, (((sC, s_fig8, false), trC), ec)) := fun k => by
        rw [hstepSim_def k]; unfold stepSimCEagerSendTrack; dsimp only; split
        · rw [hep_mir]; simp
        · rw [simSendCTrackHalted_early_eq c Q m₀ chal rc sC trC s_fig8 (Or.inr (Or.inl hep_mir)), pure_bind]; simp
      exact closeByStateCTrack_inr_same_amb_bind_const_R c q δ post q_sm (fun a => cont (cast hrange a))
        s_R s_R stTrR stTrR sC sC trC trC s_fig8 s_fig8 false false ec ec winBefore (samCoin rc)
        (cast hrange.symm none) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl hih_stay
    | some s₁ =>
      rcases hinv.hcx.hsim.hmeta.epMgmt_some Q c.qep rc.isSome hep_mir with ⟨s_R₁, _, hep_R, _, _, _, hmeta₁⟩
      by_cases hch_bad : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · have hcs : chal.isSome = true := by simp only [Bool.and_eq_true] at hch_bad; exact hch_bad.1
        have hsafeCh : s₁.safeCh 3 Q = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hch_bad; exact hch_bad.2
        have hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR =
            samCoin rc >>= fun _ => pure ((cast hrange.symm none, s_R), stTrR) := by
          rw [hstepR_def, stepRTrackSend_eq]
          change ((if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure ((none, s_R), stTrR) else _) >>= _) = _
          rw [hnoBob_R, hwin_R, hguard_f, Bool.false_or, ite_eq_right Bool.false_ne_true, bind_assoc]
          congr 1; funext rq; rw [hep_R]; dsimp only
          rw [hcs, hmeta₁.safeCh_R 3 Q, hsafeCh]; simp
        have hstepSim : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
            pure (cast hrange.symm none, (((sC, s_fig8, false), trC), ec)) := fun k => by
          rw [hstepSim_def k]; unfold stepSimCEagerSendTrack; dsimp only; split
          · rw [hep_mir]; simp [hch_bad]
          · rw [simSendCTrackHalted_early_eq c Q m₀ chal rc sC trC s_fig8 (Or.inr (Or.inr ⟨s₁, hep_mir, hch_bad⟩)), pure_bind]; simp
        exact closeByStateCTrack_inr_same_amb_bind_const_R c q δ post q_sm (fun a => cont (cast hrange a))
          s_R s_R stTrR stTrR sC sC trC trC s_fig8 s_fig8 false false ec ec winBefore (samCoin rc)
          (cast hrange.symm none) hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx)) rfl le_rfl hih_stay
      · have hch_f : (chal.isSome && !(s₁.safeCh 3 Q)) = false := Bool.eq_false_iff.mpr hch_bad
        have hsafeCh_imp : chal.isSome = true → s₁.safeCh 3 Q = true := fun hcs => by
          simp only [hcs, Bool.true_and, Bool.not_eq_false'] at hch_f; exact hch_f
        let tr' := fun rq => stepKemFailSend c.P.C.F c.K trC Q rq
        let fR_base := fun rq => chal.elim (transmitPure c.sm.sendPart 3 c.qep Q m₀ rq rc.isSome s_R)
          (fun m₁ => challPure c.sm.sendPart 3 c.qep SM.Config.h1 Q m₀ m₁ rq rc.isSome s_R)
        let res := fun rq => simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal rc.isSome s₁ rq (ec Q) (s, s_fig8)
        let ec'_act := if inReceiveOnlyEpoch s.mir Q then Function.update ec Q 0 else ec
        let sC'_act := fun rq => cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q sC (res rq).2.1 (res rq).1
        let fR_track := fun rq =>
          if (tr' rq).cand.isSome then
            ((cast hrange.symm none, s_R), (ofRefTrack { trC with cand := (tr' rq).cand }, stTrR.2))
          else
            ((cast hrange.symm (fR_base rq).1, (fR_base rq).2),
             (ofRefTrack (tr' rq), ((fR_base rq).1.getD [], Q) :: stTrR.2))
        let fS_track := fun rq =>
          if (tr' rq).cand.isSome then
            (cast hrange.symm none, (((sC, s_fig8, false), { trC with cand := (tr' rq).cand }), ec))
          else
            (cast hrange.symm (res rq).1, (((sC'_act rq, (res rq).2.2, false), tr' rq), ec'_act))
        have hpres := fun rq => simSendStep_preserves_simInvCXTrack c H hr Q m₀ chal rc.isSome s₁ rq x₀
          s_R stTrR sC trC s_fig8 ec winBefore epExp hinv hnoBob_mir hep_mir hsafeCh_imp
        have hstepR : stepRTrack c.P.C.F c.K c.sm 3 c.qep c.cfgR1 q_sm s_R stTrR =
            samCoin rc >>= fun rq => pure (fR_track rq) := by
          rw [hstepR_def, stepRTrackSend_eq]
          change ((if (!noBobSendInEpoch0 s_R Q || s_R.win) = true then pure ((none, s_R), stTrR) else _) >>= _) = _
          rw [hnoBob_R, hwin_R, hguard_f, Bool.false_or, ite_eq_right Bool.false_ne_true, bind_assoc]
          congr 1; funext rq; rw [hep_R]; dsimp only
          have hcond_R : (chal.isSome && (!(s_R₁.safeCh 3 Q) || !(c.cfgR1.base.challAllowedIn (s_R₁.epoch Q)))) = false := by
            cases chal with
            | none => rfl
            | some _ => rw [hmeta₁.safeCh_R 3 Q, hsafeCh_imp rfl]; rfl
          rw [hcond_R, ite_eq_right Bool.false_ne_true, hinv.htr, ← ofRefTrack_stepSend c.P.C.F c.K trC Q rq, ofRefTrack_cand]
          dsimp only [fR_track, tr', fR_base]
          by_cases hc' : (stepKemFailSend c.P.C.F c.K trC Q rq).cand.isSome = true
          · simp only [hc', ite_true, pure_bind]
            have hcand_of : { ofRefTrack trC with cand := (stepKemFailSend c.P.C.F c.K trC Q rq).cand } =
                ofRefTrack { trC with cand := (stepKemFailSend c.P.C.F c.K trC Q rq).cand } := by cases trC; rfl
            rw [hcand_of]
          · have hc'_f := Bool.eq_false_iff.mpr hc'
            simp only [hc'_f, Bool.false_eq_true, ite_false, pure_bind]
            cases chal with
            | none => unfold transmitPure; rw [hep_R]; rfl
            | some m₁ =>
              have hsf : (!s_R₁.safeCh 3 Q) = false := by rw [hmeta₁.safeCh_R 3 Q, hsafeCh_imp rfl]; rfl
              unfold challPure; rw [hep_R]; dsimp only; rw [hsf]; rfl
        have hans : ∀ rq, (fR_track rq).1.1 = (fS_track rq).1 := fun rq => by
          dsimp only [fR_track, fS_track]; split
          · rfl
          · rcases hpres rq with ⟨w, hwR, hwS, _⟩; exact congrArg (cast hrange.symm) (hwR.trans hwS.symm)
        have hamb_tr : ∀ rq, (fS_track rq).2.1.1.1.base.amb = sC.base.amb := fun rq => by
          dsimp only [fS_track]; split
          · rfl
          · rw [c7_cxSend_base]; exact (hpres rq).choose_spec.2.2.1
        have hrem_tr : ∀ rq, remWin c.qep (fS_track rq).2.1.1.1.base.mir ≤ remWin c.qep sC.base.mir := fun rq => by
          dsimp only [fS_track]; split
          · exact le_rfl
          · rw [c7_cxSend_base]; exact (hpres rq).choose_spec.2.2.2.1
        have hcont_tr : ∀ rq, CloseByStateCTrack c q δ post (cont (cast hrange (fS_track rq).1))
            (fR_track rq).1.2 (fR_track rq).2 (fS_track rq).2.1.1.1 (fS_track rq).2.1.2
            (fS_track rq).2.1.1.2.1 (fS_track rq).2.1.1.2.2 (fS_track rq).2.2 winBefore := fun rq => by
          dsimp only [fR_track, fS_track]
          by_cases hc' : (tr' rq).cand.isSome = true
          · simp only [hc', ite_true, cast_cast, cast_eq]
            exact ih none s_R (ofRefTrack { trC with cand := (tr' rq).cand }, stTrR.2) sC
              { trC with cand := (tr' rq).cand } s_fig8 false ec winBefore epExp
              ⟨hinv.hcx.mono_r (Nat.sub_le r 1), rfl, hinv.hhw⟩
          · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ite_false, cast_cast, cast_eq]
            rcases hpres rq with ⟨w, hwR, hwS, _, _, _, _, hinv'⟩
            rw [hwR]; dsimp only [Option.getD]
            exact ih (res rq).1 (fR_base rq).2 (ofRefTrack (tr' rq), (w, Q) :: stTrR.2) (sC'_act rq)
              (tr' rq) (res rq).2.2 false ec'_act winBefore epExp hinv'
        cases hinw : inReceiveOnlyEpoch s.mir Q with
        | true =>
          have hstepSim : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
              samCoin rc >>= fun rq => pure () >>= fun _ => pure (fS_track rq) := fun k => by
            rw [hstepSim_def k]; unfold stepSimCEagerSendTrack; dsimp only
            rw [hwin_fig8, hinw, hstop, hwin_mir, hguard_f, Bool.not_false, Bool.true_and,
              Bool.false_or, Bool.false_or, Bool.not_false, Bool.and_true, ite_eq_left rfl, hep_mir]
            dsimp only; rw [hch_f, ite_eq_right Bool.false_ne_true, bind_assoc]
            congr 1
            · generalize rc = r; cases r <;> rfl
            · funext rq; dsimp only [s, fS_track, tr', res, sC'_act, ec'_act, JointC.sim]
              by_cases hc' : (stepKemFailSend c.P.C.F c.K trC Q rq).cand.isSome = true
              · simp [hc']
              · rcases hpres rq with ⟨w, _, hwS, _, _, hinw_t, _⟩
                simp only [Bool.eq_false_iff.mpr hc', hwS, Option.isSome_some, Bool.false_eq_true,
                  ite_false, ite_true, bind_assoc, pure_bind]
                rw [hinw_t hinw, pure_bind]
          exact closeByStateCTrack_inr_same_amb_bind_const_sim_dep c q δ post q_sm (fun a => cont (cast hrange a))
            s_R stTrR sC trC s_fig8 false ec winBefore (samCoin rc) (fun _ => pure ())
            fR_track fS_track hans hD0 hstepR (hstepSim none) (fun idx _ => hstepSim (some idx))
            hamb_tr hrem_tr hcont_tr
        | false =>
          let M : BitVec 512 → ProbComp (BitVec 256) := fun rq => if (tr' rq).cand.isSome then pure 0 else unif256
          have hstepSim : ∀ k, stepSimCEagerTrack c k q_sm (sC, s_fig8, false) trC ec =
              samCoin rc >>= fun rq => M rq >>= fun _ => pure (fS_track rq) := fun k => by
            rw [hstepSim_def k]; unfold stepSimCEagerSendTrack; dsimp only
            rw [hinw, Bool.and_false, Bool.false_and, ite_eq_right Bool.false_ne_true]
            have hg_f : (sC.base.stopped || sC.base.mir.win || !(SM.noBobSendInEpoch0 sC.base.mir Q)) = false := by
              simp [s, hstop, hwin_mir, hnoBob_mir]
            rw [simSendCTrackHalted_run_eq c (InvB Inv q r) Q m₀ chal rc sC trC s_fig8 hwin_fig8
              hinv.hcx.hsim.hpqInv hW0]
            simp only [s, hg_f, Bool.false_eq_true, ite_false, hep_mir, hch_f, bind_assoc]
            congr 1; funext rq; dsimp only [M, fS_track, tr', res, sC'_act, ec'_act]
            by_cases hc' : (stepKemFailSend c.P.C.F c.K trC Q rq).cand.isSome = true
            · simp [hc']
            · simp only [Bool.eq_false_iff.mpr hc', Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
              congr 1; funext c_cka
              rcases hpres rq with ⟨w, _, hwS, _, _, _, hinw_f, _⟩
              rcases hinw_f hinw with ⟨hupd, hcoins⟩
              rw [hcoins c_cka, hwS]
              simp only [Option.isSome_some, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false]
              rw [c7_cxSend_base, hupd, pure_bind, pure_bind]
          exact closeByStateCTrack_inr_same_amb_bind_const_sim_dep c q δ post q_sm (fun a => cont (cast hrange a))
            s_R stTrR sC trC s_fig8 false ec winBefore (samCoin rc) M fR_track fS_track hans hD0 hstepR
            (hstepSim none) (fun idx _ => hstepSim (some idx)) hamb_tr hrem_tr hcont_tr

/-! ## Eager-coin bridge -/

private def stepSimCTrackNone (c : Ctx PQ Pt ℓ) (q : (SMSpec PQ ℓ).Domain)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    ProbComp ((SMSpec PQ ℓ).Range q × (JointC PQ Pt ℓ × c.Tr)) :=
  (((simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh (.inr q)).run
      (x.1, tr)).run x.2) >>= fun r => pure (r.1.1, ((r.1.2.1, r.2), r.1.2.2))

private def simStepImplCTrackNone (c : Ctx PQ Pt ℓ) :
    QueryImpl (SMSpec PQ ℓ) (StateT (JointC PQ Pt ℓ × c.Tr) ProbComp) :=
  fun q => StateT.mk fun ⟨x, tr⟩ => stepSimCTrackNone c q x tr

private def runSimCTrackNone {α : Type} (c : Ctx PQ Pt ℓ) (oa : SMAdv PQ ℓ α)
    (x : JointC PQ Pt ℓ) (tr : c.Tr) : ProbComp (α × (JointC PQ Pt ℓ × c.Tr)) :=
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (JointC PQ Pt ℓ × c.Tr) ProbComp) +
    simStepImplCTrackNone c
  (simulateQ impl oa).run (x, tr)

private theorem runSimCTrackNone_inl_bind {α : Type} (c : Ctx PQ Pt ℓ) (u : unifSpec.Domain)
    (cont : unifSpec.Range u → SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    runSimCTrackNone c (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inl u)) >>= cont) x tr =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y =>
        runSimCTrackNone c (cont y) x tr := by
  simp only [runSimCTrackNone, simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    id_eq, StateT.run_bind]
  have h1 : (liftM ((QueryImpl.liftTarget (StateT (JointC PQ Pt ℓ × c.Tr) ProbComp)
      (QueryImpl.ofLift unifSpec ProbComp) + simStepImplCTrackNone c) (.inl u)) :
      StateT _ ProbComp (unifSpec.Range u)).run (x, tr) =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure (y, (x, tr))) := rfl
  rw [h1]; simp only [bind_assoc, pure_bind]

private theorem runSimCTrackNone_inr_bind {α : Type} (c : Ctx PQ Pt ℓ) (q : (SMSpec PQ ℓ).Domain)
    (cont : (SMSpec PQ ℓ).Range q → SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    runSimCTrackNone c (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inr q)) >>= cont) x tr =
      stepSimCTrackNone c q x tr >>= fun r => runSimCTrackNone c (cont r.1) r.2.1 r.2.2 := by
  simp only [runSimCTrackNone, simStepImplCTrackNone, simulateQ_query_bind, OracleQuery.input_query,
    OracleQuery.cont_query, id_eq, StateT.run_bind]; rfl

private theorem tb_simulateQ_probeHook_eq_runSimCTrackNone {α : Type} (c : Ctx PQ Pt ℓ)
    (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    (((simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh)
        oa).run (x.1, tr)).run x.2 >>= fun r => pure (r.1.1, ((r.1.2.1, r.2), r.1.2.2))) =
      runSimCTrackNone c oa x tr := by
  induction oa using OracleComp.inductionOn generalizing x tr with
  | pure a => simp [runSimCTrackNone]
  | query_bind t cont ih =>
    cases t with
    | inl u =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, simulateQ_query_bind,
        StateT.run_bind, bind_assoc, runSimCTrackNone_inl_bind]
      have h1 : (((simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh
          (.inl u)).run (x.1, tr)).run x.2) =
          ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure ((y, (x.1, tr)), x.2)) := by
        change (((StateT.lift ((probeHook c.fig (c.qep + 1)).lift
          (liftM (OracleSpec.query (spec := unifSpec) u : ProbComp _) : Fig8Comp Pt ℓ _)) :
          StateT (SimCSt PQ Pt ℓ × c.Tr) (ProbeM Pt ℓ) _).run (x.1, tr)).run x.2) = _
        simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, StateT.run_bind,
          probeHook_lift_run, bind_assoc, pure_bind, StateT.run_pure]
        have hlift : (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
            (liftM (OracleSpec.query (spec := unifSpec) u : ProbComp _) : Fig8Comp Pt ℓ _)).run x.2.1 =
            ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun y => pure (y, x.2.1)) := by
          unfold fig8ImplH1; rw [Construction.AuthL11.simulateQ_liftM_run]
        rw [hlift]; simp only [bind_assoc, pure_bind]
      change (((simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh
        (.inl u)).run (x.1, tr)).run x.2 >>= _) = _
      rw [h1]; simp only [bind_assoc, pure_bind]; congr 1; funext y; exact ih y x tr
    | inr q =>
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, simulateQ_query_bind,
        StateT.run_bind, bind_assoc, runSimCTrackNone_inr_bind]
      unfold stepSimCTrackNone; simp only [bind_assoc, pure_bind]
      congr 1; funext r; exact ih r.1.1 (r.1.2.1, r.2) r.1.2.2

private theorem tb_stRel_simSendCTrackHalted (c : Ctx PQ Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    probeRel c.fig (c.qep + 1)
      (simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r)
      (simSendCTrackHalted c.P c.K c.qep c.fig (probeHook c.fig (c.qep + 1)) Q m₀ chal r) := by
  unfold simSendCTrackHalted
  refine probeRel_bind (probeRel_get c.fig (c.qep + 1)) fun ⟨sC, _⟩ => ?_
  dsimp only; refine probeRel_ite (probeRel_pure c.fig (c.qep + 1) none) ?_
  cases sC.base.mir.epMgmt 3 c.qep Q r.isSome with
  | none => exact probeRel_pure c.fig (c.qep + 1) none
  | some s₁ =>
    dsimp only; refine probeRel_ite (probeRel_pure c.fig (c.qep + 1) none) ?_
    refine probeRel_bind (probeRel_lift_hook c.fig (c.qep + 1) _) fun rq => ?_
    refine probeRel_ite (probeRel_bind (probeRel_set c.fig (c.qep + 1) _) fun _ => probeRel_pure c.fig (c.qep + 1) none) ?_
    refine probeRel_bind (probeRel_lift_hook c.fig (c.qep + 1) _) fun _ => ?_
    cases mkPub (P := c.P) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with
    | none => exact probeRel_bind (probeRel_set c.fig (c.qep + 1) _) fun _ => probeRel_pure c.fig (c.qep + 1) none
    | some pp =>
      rcases pp with ⟨_, _⟩; dsimp only
      refine probeRel_bind (probeRel_lift_hook c.fig (c.qep + 1) _) fun res => ?_
      cases res with
      | none => exact probeRel_bind (probeRel_set c.fig (c.qep + 1) _) fun _ => probeRel_pure c.fig (c.qep + 1) none
      | some _ => exact probeRel_bind (probeRel_set c.fig (c.qep + 1) _) fun _ => probeRel_pure c.fig (c.qep + 1) _

private theorem tb_stRel_simulateQ {α : Type} (c : Ctx PQ Pt ℓ) (oa : SMAdv PQ ℓ α) :
    probeRel c.fig (c.qep + 1)
      (simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs idHook c.Dh) oa)
      (simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact probeRel_pure c.fig (c.qep + 1) a
  | query_bind t cont ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    refine probeRel_bind ?_ ih
    rcases t with u | ((((⟨Q, m₀, r'⟩ | ⟨Q, m₀, m₁, r'⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact probeRel_lift_hook c.fig (c.qep + 1) _
    · exact tb_stRel_simSendCTrackHalted c Q m₀ none r'
    · exact tb_stRel_simSendCTrackHalted c Q m₀ (some m₁) r'
    · dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add]
      refine probeRel_bind (probeRel_get c.fig (c.qep + 1)) fun ⟨_, _⟩ => ?_
      refine probeRel_bind (probeRel_liftS (probeRel_guardC (probeRel_simRecvC c.P c.encT c.decT c.qep c.fig c.fs (c.qep + 1) Q w true))) fun _ => ?_
      dsimp only; split
      · exact probeRel_bind (probeRel_modify c.fig (c.qep + 1) _) fun _ => probeRel_pure c.fig (c.qep + 1) _
      · exact probeRel_bind (probeRel_pure c.fig (c.qep + 1) ()) fun _ => probeRel_pure c.fig (c.qep + 1) _
    · exact probeRel_liftS (probeRel_guardC (probeRel_simRecvC c.P c.encT c.decT c.qep c.fig c.fs (c.qep + 1) Q w false))
    · exact probeRel_liftS (probeRel_guardC (probeRel_simCorrC c.P c.encT c.fig (c.qep + 1) c.Dh Q))

private theorem tb_hiddenSaltGameTrackHalted_eq_runSimCTrackNone (c : Ctx PQ Pt ℓ)
    (A : LibAdv PQ (BitVec 512) ℓ) :
    hiddenSaltGameTrackHalted c.P c.K ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep A =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ (BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
        unif256 >>= fun pqrKey =>
          runSimCTrackNone c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
            SM.initState c.fig k b, false) (initKemFailTrack c.P.C.F pqrKey) >>= fun z => pure z.2.1.2.2) := by
  unfold hiddenSaltGameTrackHalted simRunCTrackHaltedWith
  congr 1; funext b; congr 1; funext k
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply, StateT.run_bind, StateT.run_pure,
    probeHook_lift_run, bind_assoc, pure_bind]
  have h1 : (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (liftM unif256 : Fig8Comp Pt ℓ (BitVec 256))).run
      (SM.initState c.fig k b) = (unif256 >>= fun pqrKey => pure (pqrKey, SM.initState c.fig k b)) := by
    unfold fig8ImplH1; rw [Construction.AuthL11.simulateQ_liftM_run]
  change (do
    let p ← (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (liftM unif256)).run (SM.initState c.fig k b)
    let x ← (((simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs (probeHook c.fig (c.qep + 1)) c.Dh) A).run
      (initSimC (c.P.spqr.init .a2b p.1) (c.P.spqr.init .b2a p.1), initKemFailTrack c.P.C.F p.1)).run (p.2, false))
    pure x.2.2) = _
  rw [h1]; simp only [bind_assoc, pure_bind]; congr 1; funext pqrKey
  rw [← tb_simulateQ_probeHook_eq_runSimCTrackNone c A _ _]; simp only [bind_assoc, pure_bind]

private theorem tb_simRunCTrackHalted_eq_runSimCTrackNone (c : Ctx PQ Pt ℓ)
    (A : LibAdv PQ (BitVec 512) ℓ) (post : Bool → Bool → Fig8GS Pt ℓ → Bool) :
    (($ᵗ Bool : ProbComp Bool) >>= fun b => SM.run c.fig 3 (c.qep + 1) SM.Config.h1 b
      (runLibsignalToModularSchemeSimTrackHalted c.P c.K c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep A) >>=
        fun r => pure (post b r.1 r.2)) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ (BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
        unif256 >>= fun pqrKey =>
          runSimCTrackNone c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
            SM.initState c.fig k b, false) (initKemFailTrack c.P.C.F pqrKey) >>= fun z => pure (post b z.1 z.2.1.2.1)) := by
  unfold runLibsignalToModularSchemeSimTrackHalted simRunCTrackHaltedWith
  congr 1; funext b; rw [run_h1_eq]; simp only [bind_assoc]; congr 1; funext k
  simp only [idHook_lift, StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  have h1 : (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (liftM unif256 : Fig8Comp Pt ℓ (BitVec 256))).run
      (SM.initState c.fig k b) = (unif256 >>= fun pqrKey => pure (pqrKey, SM.initState c.fig k b)) := by
    unfold fig8ImplH1; rw [Construction.AuthL11.simulateQ_liftM_run]
  change (do
    let x ← (simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (liftM unif256)).run (SM.initState c.fig k b)
    let x ← (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
      ((simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs idHook c.Dh) A).run
        (initSimC (c.P.spqr.init .a2b x.1) (c.P.spqr.init .b2a x.1), initKemFailTrack c.P.C.F x.1))).run x.2
    pure (post b x.1.1 x.2)) = _
  rw [h1]; simp only [bind_assoc, pure_bind]; congr 1; funext pqrKey
  have hrel := tb_stRel_simulateQ c A
    (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey), initKemFailTrack c.P.C.F pqrKey)
    (SM.initState c.fig k b, false)
  rw [← tb_simulateQ_probeHook_eq_runSimCTrackNone c A _ _]
  change (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
    ((simulateQ (simImplCTrackHalted c.P c.K c.encT c.decT c.qep c.fig c.fs idHook c.Dh) A).run
      (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey), initKemFailTrack c.P.C.F pqrKey))).run
    (SM.initState c.fig k b, false).1 >>= _ = _
  rw [hrel]; simp only [bind_assoc, pure_bind]

private def stepSimCTrackNoneSend (c : Ctx PQ Pt ℓ) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    ProbComp (Option (List (BitVec 8)) × (JointC PQ Pt ℓ × c.Tr)) :=
  ((simulateQ (fig8ImplH1 c.fig (c.qep + 1))
      ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run (x.1, tr))).run x.2.1) >>=
    fun z => pure (z.1.1, ((z.1.2.1, z.2, x.2.2), z.1.2.2))

private theorem tb_noProbe_simSendCTrackHalted (c : Ctx PQ Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (st : SimCSt PQ Pt ℓ × c.Tr) (gh : Fig8GS Pt ℓ × Bool) :
    ((simSendCTrackHalted c.P c.K c.qep c.fig (probeHook c.fig (c.qep + 1)) Q m₀ chal r).run st).run gh =
      ((simulateQ (fig8ImplH1 c.fig (c.qep + 1))
        ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run st)).run gh.1 >>=
        fun r => pure (r.1, (r.2, gh.2))) := by
  let noP {S α : Type} (mId : StateT S (Fig8Comp Pt ℓ) α) (mPr : StateT S (ProbeM Pt ℓ) α) : Prop :=
    ∀ st gh, (mPr.run st).run gh =
      ((simulateQ (fig8ImplH1 c.fig (c.qep + 1)) (mId.run st)).run gh.1 >>= fun r => pure (r.1, (r.2, gh.2)))
  have hpure : ∀ {S α : Type} (a : α), noP (S := S) (pure a) (pure a) := fun _ _ _ => by simp
  have hget : ∀ {S : Type}, noP (S := S) get get := fun _ _ => by simp
  have hset : ∀ {S : Type} (s' : S), noP (S := S) (set s') (set s') := fun _ _ _ => by simp
  have hite : ∀ {S α : Type} {P_c : Prop} [Decidable P_c] {tI eI : StateT S (Fig8Comp Pt ℓ) α}
      {tP eP : StateT S (ProbeM Pt ℓ) α}, noP tI tP → noP eI eP →
      noP (if P_c then tI else eI) (if P_c then tP else eP) := by
    intro _ _ P_c _ _ _ _ _ ht he; by_cases h : P_c <;> simp only [h, ite_true, ite_false]; exacts [ht, he]
  have hbind : ∀ {S α β : Type} {mI : StateT S (Fig8Comp Pt ℓ) α} {mP : StateT S (ProbeM Pt ℓ) α}
      {kI : α → StateT S (Fig8Comp Pt ℓ) β} {kP : α → StateT S (ProbeM Pt ℓ) β},
      noP mI mP → (∀ a, noP (kI a) (kP a)) → noP (mI >>= kI) (mP >>= kP) := fun hm hk st' gh' => by
    simp only [StateT.run_bind, simulateQ_bind, bind_assoc]; rw [hm st' gh']; simp only [bind_assoc, pure_bind]
    congr 1; funext r'; exact hk r'.1.1 r'.1.2 (r'.2, gh'.2)
  have hlift : ∀ {S α : Type} (m : Fig8Comp Pt ℓ α),
      noP (S := S) (StateT.lift (idHook.lift m)) (StateT.lift ((probeHook c.fig (c.qep + 1)).lift m)) :=
    fun _ _ _ => by simp only [StateT.run_lift, idHook_lift, map_eq_bind_pure_comp, Function.comp_apply,
      simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, probeHook_lift_run, bind_assoc, pure_bind]
  suffices h : noP (simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r)
      (simSendCTrackHalted c.P c.K c.qep c.fig (probeHook c.fig (c.qep + 1)) Q m₀ chal r) from h st gh
  unfold simSendCTrackHalted
  refine hbind hget fun ⟨sC, _⟩ => hite (hpure none) ?_
  cases sC.base.mir.epMgmt 3 c.qep Q r.isSome with
  | none => exact hpure none
  | some s₁ =>
    refine hite (hpure none) (hbind (hlift _) fun rq => hite (hbind (hset _) fun _ => hpure none) ?_)
    refine hbind (hlift _) fun _ => ?_
    cases mkPub (P := c.P) sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with
    | none => exact hbind (hset _) fun _ => hpure none
    | some pp =>
      rcases pp with ⟨_, _⟩; refine hbind (hlift _) fun res => ?_
      cases res with
      | none => exact hbind (hset _) fun _ => hpure none
      | some _ => exact hbind (hset _) fun _ => hpure _

private theorem tb_stepSimCTrackNone_send_eq (c : Ctx PQ Pt ℓ) (Q : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    chal.elim (stepSimCTrackNone c (.inl (.inl (.inl (.inl (Q, m₀, r))))) x tr)
      (fun m₁ => stepSimCTrackNone c (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) x tr) =
      stepSimCTrackNoneSend c Q m₀ chal r x tr := by
  have hrel := tb_noProbe_simSendCTrackHalted c Q m₀ chal r (x.1, tr) x.2
  cases chal <;> {
    unfold stepSimCTrackNone stepSimCTrackNoneSend
    dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add]
    change (((simSendCTrackHalted c.P c.K c.qep c.fig (probeHook c.fig (c.qep + 1)) Q m₀ _ r).run (x.1, tr)).run x.2 >>= _) =
      ((simulateQ (fig8ImplH1 c.fig (c.qep + 1)) ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ _ r).run (x.1, tr))).run x.2.1 >>= _)
    rw [hrel]; simp only [bind_assoc, pure_bind] }

private theorem tb_stepSimCTrackNone_deliver_eq (c : Ctx PQ Pt ℓ) (Q : Party) (w : List (BitVec 8))
    (x : JointC PQ Pt ℓ) (tr : c.Tr) :
    stepSimCTrackNone c (.inl (.inl (.inr (Q, w)))) x tr =
      stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inl (.inl (.inr (Q, w)))) x >>= fun res =>
        pure (res.1, (res.2, stepDeliverTrC c.P.C.F c.K x.1.base.honest tr Q w res.1)) := by
  unfold stepSimCTrackNone stepSimCNone stepDeliverTrC
  dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_modify,
    StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  congr 1; funext ⟨⟨res, sC'⟩, gh'⟩
  cases res with
  | none => simp
  | some rr => cases rr <;> cases x.1.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) <;> simp

private theorem tb_evalDist_stepSimCEagerSendTrack_none (c : Ctx PQ Pt ℓ) (Inv : PQ → Prop)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : c.Tr)
    (G : Option (List (BitVec 8)) → JointC PQ Pt ℓ × c.Tr → (Party → BitVec 256) → ProbComp Bool)
    (hpq : ∀ R, Inv (x.1.base.pq R)) (hW0 : Corr.SpqrSendTotalOn c.P.spqr Inv) :
    𝒟[withEagerCoins x.1.base.mir (fun ec => stepSimCEagerSendTrack c none Q m₀ chal r x tr ec >>= fun res => G res.1 res.2.1 res.2.2)] =
      𝒟[stepSimCTrackNoneSend c Q m₀ chal r x tr >>= fun res => withEagerCoins res.2.1.1.base.mir (G res.1 res.2)] := by
  unfold stepSimCEagerSendTrack
  cases hcond : (!x.2.1.win && inReceiveOnlyEpoch x.1.base.mir Q &&
      !(x.1.base.stopped || x.1.base.mir.win || !(SM.noBobSendInEpoch0 x.1.base.mir Q))) with
  | false =>
    let M := (simulateQ (fig8ImplH1 c.fig (c.qep + 1))
      ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r).run (x.1, tr))).run x.2.1
    simp only [Bool.false_eq_true, ite_false, bind_assoc]
    rw [evalDist_withEagerCoins_bind_swap x.1.base.mir M]
    unfold stepSimCTrackNoneSend; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_congr_support M _ _ fun z hz => ?_
    cases hno : z.1.1.isNone with
    | true =>
      have hsC : z.1.2.1 = x.1 := (tb_stPost_simSendCTrackHalted c Q m₀ chal r (x.1, tr) x.2.1 z hz).1 hno
      simp [hno, hsC]
    | false =>
      simp only [hno, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      simpa only [pure_bind] using evalDist_withEagerCoins_step_unused x.1.base.mir (pure z)
        (fun w => w.1.2.1.base.mir) (fun w ec' => G w.1.1 ((w.1.2.1, w.2, x.2.2), w.1.2.2) ec')
  | true =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; rcases hcond with ⟨⟨hwin, hinw⟩, hstop⟩
    unfold stepSimCTrackNoneSend
    rw [simSendCTrackHalted_run_eq c Inv Q m₀ chal r x.1 tr x.2.1 hwin hpq hW0]
    simp only [hstop, Bool.false_eq_true, ite_true, ite_false]
    cases hep : x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
    | none => simp [hep]
    | some s₁ =>
      simp only [hep]
      cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) with
      | true => simp [hch]
      | false =>
        simp only [hch, Bool.false_eq_true, ite_false, bind_assoc]
        have hsam : ∀ r' : Option (BitVec 512), (match r' with | some rq => pure rq | none => unif512) = samCoin r' :=
          fun r' => by cases r' <;> rfl
        rw [hsam r, evalDist_withEagerCoins_bind_swap x.1.base.mir (samCoin r)]
        refine evalDist_bind_congr _ _ _ fun rq => ?_
        cases hcand : (stepKemFailSend c.P.C.F c.K tr Q rq).cand.isSome with
        | true => simp [hcand]
        | false =>
          simp only [hcand, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
          have hused := evalDist_withEagerCoins_used_pair_pure Q x.1.base.mir hinw
            (fun c_cka => simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal r.isSome s₁ rq c_cka x.sim)
            (fun ans st' ec' => G ans ((cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q x.1 st'.1 ans, st'.2, x.2.2),
              if ans.isSome then stepKemFailSend c.P.C.F c.K tr Q rq
              else { tr with cand := (stepKemFailSend c.P.C.F c.K tr Q rq).cand }) ec')
          simp only [bind_assoc, pure_bind] at hused
          exact hused.trans (by simp only [cxSend_base, JointC.sim]; rfl)

private theorem tb_evalDist_stepSimCEagerTrack_none (c : Ctx PQ Pt ℓ) (Inv : PQ → Prop)
    (q_sm : (SMSpec PQ ℓ).Domain) (x : JointC PQ Pt ℓ) (tr : c.Tr)
    (G : (SMSpec PQ ℓ).Range q_sm → JointC PQ Pt ℓ × c.Tr → (Party → BitVec 256) → ProbComp Bool)
    (hpq : ∀ R, Inv (x.1.base.pq R)) (hW0 : Corr.SpqrSendTotalOn c.P.spqr Inv) :
    𝒟[withEagerCoins x.1.base.mir (fun ec => stepSimCEagerTrack c none q_sm x tr ec >>= fun r => G r.1 r.2.1 r.2.2)] =
      𝒟[stepSimCTrackNone c q_sm x tr >>= fun r => withEagerCoins r.2.1.1.base.mir (G r.1 r.2)] := by
  rcases q_sm with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · dsimp only [stepSimCEagerTrack]
    rw [show stepSimCTrackNone c (.inl (.inl (.inl (.inl (Q, m₀, r))))) x tr = _ from tb_stepSimCTrackNone_send_eq c Q m₀ none r x tr]
    exact tb_evalDist_stepSimCEagerSendTrack_none c Inv Q m₀ none r x tr G hpq hW0
  · dsimp only [stepSimCEagerTrack]
    rw [show stepSimCTrackNone c (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) x tr = _ from tb_stepSimCTrackNone_send_eq c Q m₀ (some m₁) r x tr]
    exact tb_evalDist_stepSimCEagerSendTrack_none c Inv Q m₀ (some m₁) r x tr G hpq hW0
  · rw [tb_stepSimCTrackNone_deliver_eq]
    simp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack, stepSimCEagerDeliver, simRecvUsesCoin_none,
      Bool.false_and, Bool.false_eq_true, ite_false, evictStopsC_none, stepSimC_none_eq, bind_assoc, pure_bind]
    exact evalDist_withEagerCoins_step_unused x.1.base.mir
      (stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inl (.inl (.inr (Q, w)))) x)
      (fun res => res.2.1.base.mir) (fun res => G res.1 (res.2, stepDeliverTrC c.P.C.F c.K x.1.base.honest tr Q w res.1))
  · have hinj : stepSimCTrackNone c (.inl (.inr (Q, w))) x tr =
        stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inl (.inr (Q, w))) x >>= fun res => pure (res.1, (res.2, tr)) := by
      unfold stepSimCTrackNone stepSimCNone
      dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]; rfl
    rw [hinj]
    simp only [stepSimCEagerTrack, stepSimCEagerInject, simRecvUsesCoin_none, Bool.false_and,
      Bool.false_eq_true, ite_false, evictStopsC_none, stepSimC_none_eq, bind_assoc, pure_bind]
    exact evalDist_withEagerCoins_step_unused x.1.base.mir
      (stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inl (.inr (Q, w))) x)
      (fun res => res.2.1.base.mir) (fun res => G res.1 (res.2, tr))
  · have hcorr : stepSimCTrackNone c (.inr Q) x tr =
        stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inr Q) x >>= fun res => pure (res.1, (res.2, tr)) := by
      unfold stepSimCTrackNone stepSimCNone
      dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]; rfl
    rw [hcorr]
    simp only [stepSimCEagerTrack, stepSimCEagerCorr, stepSimC_none_eq, bind_assoc, pure_bind]
    exact evalDist_withEagerCoins_step_unused x.1.base.mir
      (stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inr Q) x)
      (fun res => res.2.1.base.mir) (fun res => G res.1 (res.2, tr))

private theorem evalDist_init_runSimCTrackNone_eq_eagerCTrack (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (q : ℕ) (A : LibAdv PQ (BitVec 512) ℓ) (hq : SM.MakesAtMostQueries A q)
    (hS : SpqrCLocal c.P.spqr q Inv) (G : Bool → Bool → JointC PQ Pt ℓ × c.Tr → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ (BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
        unif256 >>= fun pqrKey =>
          runSimCTrackNone c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
            SM.initState c.fig k b, false) (initKemFailTrack c.P.C.F pqrKey) >>= fun z => G b z.1 z.2] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
        unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
          runSimCEagerTrack c none A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
            SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack c.P.C.F pqrKey)
            (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z => G b z.1 z.2.1] := by
  have hstep_pres : ∀ (r : ℕ), 0 < r → ∀ (q_sm : (SMSpec PQ ℓ).Domain) (x : JointC PQ Pt ℓ) (tr : c.Tr),
      (∀ R, InvB Inv q r (x.1.base.pq R)) → ∀ z ∈ support (stepSimCTrackNone c q_sm x tr),
        ∀ R, InvB Inv q (r - 1) (z.2.1.1.base.pq R) := by
    intro r hr0 q_sm x tr hpq z hz
    rcases q_sm with ((((⟨Q, m₀, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · rw [show stepSimCTrackNone c (.inl (.inl (.inl (.inl (Q, m₀, rc))))) x tr = _ from tb_stepSimCTrackNone_send_eq c Q m₀ none rc x tr] at hz
      unfold stepSimCTrackNoneSend at hz; rw [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact (simSendCTrackHalted_support c Inv q r hS hr0 Q m₀ none rc x.1 tr x.2.1 hpq w hw).2.1
    · rw [show stepSimCTrackNone c (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc))))) x tr = _ from tb_stepSimCTrackNone_send_eq c Q m₀ (some m₁) rc x tr] at hz
      unfold stepSimCTrackNoneSend at hz; rw [MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨w, hw, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact (simSendCTrackHalted_support c Inv q r hS hr0 Q m₀ (some m₁) rc x.1 tr x.2.1 hpq w hw).2.1
    · rw [tb_stepSimCTrackNone_deliver_eq, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨res, hres, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact (stepSimCNone_recv_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r hS Q w true x hpq res hres).2
    · have hinj : stepSimCTrackNone c (.inl (.inr (Q, w))) x tr =
          stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inl (.inr (Q, w))) x >>= fun res => pure (res.1, (res.2, tr)) := by
        unfold stepSimCTrackNone stepSimCNone; dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]; rfl
      rw [hinj, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨res, hres, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact (stepSimCNone_recv_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r hS Q w false x hpq res hres).2
    · have hcorr : stepSimCTrackNone c (.inr Q) x tr =
          stepSimCNone c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (.inr Q) x >>= fun res => pure (res.1, (res.2, tr)) := by
        unfold stepSimCTrackNone stepSimCNone; dsimp only [simImplCTrackHalted, simImplC, HAdd.hAdd, Add.add, QueryImpl.add]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]; rfl
      rw [hcorr, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨res, hres, hz⟩; simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact (stepSimCNone_corr_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r Q x hpq res hres).2
  have hrun : ∀ {α : Type} {p : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p]
      (r : ℕ) (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr)
      (F : α → JointC PQ Pt ℓ × c.Tr → (Party → BitVec 256) → ProbComp Bool),
      (∀ t, ¬ p (.inl t)) → (∀ t, p (.inr t)) → oa.IsQueryBoundP p r →
      (∀ R, InvB Inv q r (x.1.base.pq R)) →
      𝒟[withEagerCoins x.1.base.mir (fun ec => runSimCEagerTrack c none oa x tr ec >>= fun res => F res.1 res.2.1 res.2.2)] =
        𝒟[runSimCTrackNone c oa x tr >>= fun res => withEagerCoins res.2.1.1.base.mir (F res.1 res.2)] := by
    intro α p _ r oa x tr F hp_inl hp_inr hq' hpq
    induction oa using OracleComp.inductionOn generalizing r x tr with
    | pure a => simp [runSimCEagerTrack_pure, runSimCTrackNone]
    | query_bind t cont ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hq'
      cases t with
      | inl u =>
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inl_bind,
          runSimCTrackNone_inl_bind, bind_assoc]
        rw [evalDist_withEagerCoins_bind_swap x.1.base.mir (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)]
        exact evalDist_bind_congr _ _ _ fun y => ih y r x tr (by simpa [hp_inl u] using hq'.2 y) hpq
      | inr q_sm =>
        have hr0 : 0 < r := hq'.1.resolve_left (not_not.mpr (hp_inr q_sm))
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, runSimCEagerTrack_inr_bind,
          runSimCTrackNone_inr_bind, bind_assoc]
        rw [tb_evalDist_stepSimCEagerTrack_none c (InvB Inv q r) q_sm x tr
          (fun ans xt' ec' => runSimCEagerTrack c none (cont ans) xt'.1 xt'.2 ec' >>= fun res => F res.1 res.2.1 res.2.2)
          hpq (spqrCLocal_total hS hr0)]
        refine evalDist_bind_congr_support _ _ _ fun res hres =>
          ih res.1 (r - 1) res.2.1 res.2.2 (by simpa [hp_inr q_sm] using hq'.2 res.1)
            (hstep_pres r hr0 q_sm x tr hpq res hres)
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  rw [sample_prod_bind]
  refine evalDist_bind_congr unif256 _ _ fun k_root => evalDist_bind_congr unif256 _ _ fun x₀ => ?_
  have h1 : ∀ pqrKey,
      𝒟[runSimCTrackNone c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
        SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack c.P.C.F pqrKey) >>= fun z => G b z.1 z.2] =
      𝒟[unif256 >>= fun eA₀ => runSimCEagerTrack c none A (initSimC (c.P.spqr.init .a2b pqrKey)
        (c.P.spqr.init .b2a pqrKey), SM.initState c.fig (k_root, x₀) b, false)
        (initKemFailTrack c.P.C.F pqrKey) (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z => G b z.1 z.2.1] := by
    intro pqrKey
    have he := (hrun q A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
        SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack c.P.C.F pqrKey) (fun a s _ => G b a s)
      (fun _ => by rintro ⟨⟩) (fun _ => rfl) hq (initSimC_pqInvB c.P Inv q hS pqrKey)).symm
    refine (evalDist_bind_congr (runSimCTrackNone c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
        SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack c.P.C.F pqrKey)) _ _ fun r =>
      (evalDist_withEagerCoins_const r.2.1.1.base.mir (G b r.1 r.2)).symm).trans he
  rw [evalDist_bind_congr unif256 _ _ h1]
  exact OracleComp.evalDist_bind_bind_swap unif256 unif256 _

/-! ## Spurious-step bridge -/

private theorem sb_withEagerCoins_stopped_eq {α : Type} (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr) (hstop : x.1.base.stopped = true) :
    𝒟[withEagerCoins x.1.base.mir (fun ec' =>
        runSimCEagerTrack c k oa x tr ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] =
      𝒟[(pure x.2.1.win : ProbComp Bool)] := by
  have h1 : 𝒟[withEagerCoins x.1.base.mir (fun ec' =>
      runSimCEagerTrack c k oa x tr ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] =
      𝒟[withEagerCoins x.1.base.mir (fun _ => (pure x.2.1.win : ProbComp Bool))] := by
    unfold withEagerCoins
    refine evalDist_bind_congr _ _ _ fun _ => evalDist_bind_congr _ _ _ fun _ => ?_
    exact sb_evalDist_runSimCEagerTrack_stopped c k oa x tr _ hstop
  exact h1.trans (evalDist_withEagerCoins_const _ _)

private theorem sb_simSendStep_stopped_and_pqInvB (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (q r : ℕ) (hS : SpqrCLocal c.P.spqr q Inv) (hr0 : 0 < r)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (bad : Bool)
    (s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (rq : BitVec 512) (c_cka : BitVec 256)
    (st : SimState PQ Pt ℓ × Fig8GS Pt ℓ) (hpq : ∀ R, InvB Inv q r (st.1.pq R)) :
    let res := simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal bad s₁ rq c_cka st
    res.2.1.stopped = st.1.stopped ∧ ∀ R, InvB Inv q (r - 1) (res.2.1.pq R) := by
  have hpq_sub : ∀ R, InvB Inv q (r - 1) (st.1.pq R) := fun R => InvB.mono (by omega) (hpq R)
  dsimp only [simSendStep]
  cases hmk : LibsignalSim.mkPub (P := c.P) st.1 Q rq
      (if s₁.epoch Q ≠ st.1.mir.epoch Q then BitVec.ofNat 32 (st.1.mir.idx Q - 1) else st.1.pn Q) with
  | none => exact ⟨rfl, hpq_sub⟩
  | some pp =>
    rcases pp with ⟨pq', pub⟩; dsimp only; split
    · exact ⟨rfl, hpq_sub⟩
    · exact ⟨rfl, pq_update_inv hpq_sub (mkPub_invB c.P hS hr0 st.1 Q rq _ pq' pub hpq hmk)⟩

private theorem sb_stepSimCEagerSendTrack_prob_le {α : Type} (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (j q r : ℕ) (hS : SpqrCLocal c.P.spqr q Inv) (hr0 : 0 < r)
    {p : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p]
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (hpq : ∀ Q, InvB Inv q r (x.1.base.pq Q))
    (hstop : x.1.base.stopped = false)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r_opt : Option (BitVec 512))
    (cont' : Option (List (BitVec 8)) → SMAdv PQ ℓ α) (hq_send : ∀ ans, (cont' ans).IsQueryBoundP p (r - 1))
    (ih_send : ∀ ans (r' : ℕ), (cont' ans).IsQueryBoundP p r' → ∀ (x' : JointC PQ Pt ℓ) (tr' : c.Tr),
      (∀ Q, InvB Inv q r' (x'.1.base.pq Q)) → x'.1.base.stopped = false →
      𝒟[withEagerCoins x'.1.base.mir (fun ec =>
        runSimCEagerTrack c (some j) (cont' ans) x' tr' ec >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] {true} ≤
        spurUnitPt c.P.C.F c.encPt c.Dh) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        (stepSimCEagerSendTrack c (some j) Q m₀ chal r_opt x tr ec >>= fun res =>
          runSimCEagerTrack c (some j) (cont' res.1) res.2.1.1 res.2.1.2 res.2.2) >>=
          fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] {true} ≤
      spurUnitPt c.P.C.F c.encPt c.Dh := by
  have hpq_sub : ∀ R, InvB Inv q (r - 1) (x.1.base.pq R) := fun R => InvB.mono (by omega) (hpq R)
  unfold stepSimCEagerSendTrack
  by_cases hcond : (!x.2.1.win && inReceiveOnlyEpoch x.1.base.mir Q &&
      !(x.1.base.stopped || x.1.base.mir.win || !(SM.noBobSendInEpoch0 x.1.base.mir Q))) = true
  · have hinw : inReceiveOnlyEpoch x.1.base.mir Q = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
    simp only [hcond, ite_true]
    cases hep : x.1.base.mir.epMgmt 3 c.qep Q r_opt.isSome with
    | none => simp only [pure_bind]; exact ih_send none (r - 1) (hq_send none) x tr hpq_sub hstop
    | some s₁ =>
      dsimp only
      by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true
      · simp only [hch, ite_true, pure_bind]; exact ih_send none (r - 1) (hq_send none) x tr hpq_sub hstop
      · simp only [hch, Bool.false_eq_true, ite_false, bind_assoc]
        have hsam : ∀ r' : Option (BitVec 512), (match r' with | some rq => pure rq | none => unif512) = samCoin r' :=
          fun r' => by cases r' <;> rfl
        rw [hsam r_opt, evalDist_withEagerCoins_bind_swap x.1.base.mir (samCoin r_opt)]
        refine evalDist_bind_true_le_of_support _ _ _ fun rq _ => ?_
        by_cases hcand : (stepKemFailSend c.P.C.F c.K tr Q rq).cand.isSome = true
        · simp only [hcand, ite_true, pure_bind]
          exact ih_send none (r - 1) (hq_send none) x { tr with cand := (stepKemFailSend c.P.C.F c.K tr Q rq).cand } hpq_sub hstop
        · simp only [hcand, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
          have hused := evalDist_withEagerCoins_step_used Q x.1.base.mir hinw (pure ())
            (fun _ c_cka => simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal r_opt.isSome s₁ rq c_cka x.sim)
            (fun res => res.2.1.mir)
            (fun res ec' => runSimCEagerTrack c (some j) (cont' res.1)
              (cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)
              (if res.1.isSome then stepKemFailSend c.P.C.F c.K tr Q rq else { tr with cand := (stepKemFailSend c.P.C.F c.K tr Q rq).cand })
              ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))
          simp only [pure_bind] at hused; rw [hused]
          refine evalDist_bind_true_le_of_support _ _ _ fun c_cka _ => ?_
          obtain ⟨hstop_s, hpq_s⟩ := sb_simSendStep_stopped_and_pqInvB c Inv q r hS hr0 Q m₀ chal r_opt.isSome s₁ rq c_cka x.sim hpq
          set res := simSendStep c.P ℓ c.Dh c.encPt c.encT c.idOf c.lam c.qep Q m₀ chal r_opt.isSome s₁ rq c_cka x.sim
          set x' : JointC PQ Pt ℓ := (cxSend c.P c.Dh c.encPt c.encT c.idOf c.lam Q x.1 res.2.1 res.1, res.2.2, x.2.2)
          have hbase : x'.1.base = res.2.1 := cxSend_base c.P c.Dh c.encPt c.encT c.idOf c.lam Q x.1 res.2.1 res.1
          rw [← hbase]
          exact ih_send res.1 (r - 1) (hq_send res.1) x'
            (if res.1.isSome then stepKemFailSend c.P.C.F c.K tr Q rq else { tr with cand := (stepKemFailSend c.P.C.F c.K tr Q rq).cand })
            (fun R => by rw [hbase]; exact hpq_s R) (by rw [hbase]; exact hstop_s.trans hstop)
  · simp only [hcond, Bool.false_eq_true, ite_false, bind_assoc]
    rw [evalDist_withEagerCoins_bind_swap x.1.base.mir
      ((simulateQ (fig8ImplH1 c.fig (c.qep + 1)) ((simSendCTrackHalted c.P c.K c.qep c.fig idHook Q m₀ chal r_opt).run (x.1, tr))).run x.2.1) _]
    refine evalDist_bind_true_le_of_support _ _ _ fun z hz => ?_
    obtain ⟨hstop_z, hpq_z, hnone_z, _⟩ := simSendCTrackHalted_support c Inv q r hS hr0 Q m₀ chal r_opt x.1 tr x.2.1 hpq z hz
    set x' : JointC PQ Pt ℓ := (z.1.2.1, z.2, x.2.2)
    have hstop' : x'.1.base.stopped = false := hstop_z.trans hstop
    by_cases hnone : z.1.1.isNone = true
    · simp only [hnone, ite_true, pure_bind]
      have hmir_eq : x.1.base.mir = x'.1.base.mir := congrArg (fun s => s.base.mir) (hnone_z hnone).symm
      rw [hmir_eq]; exact ih_send z.1.1 (r - 1) (hq_send z.1.1) x' z.1.2.2 hpq_z hstop'
    · simp only [hnone, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      rw [evalDist_withEagerCoins_unused x.1.base.mir x'.1.base.mir]
      exact ih_send z.1.1 (r - 1) (hq_send z.1.1) x' z.1.2.2 hpq_z hstop'

private theorem sb_stepSimCEagerRecvTrack_prob_le {α : Type} (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (j q r : ℕ) {p : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p]
    (x : JointC PQ Pt ℓ) (hstop : x.1.base.stopped = false)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (trOf : Option (SM.RecvResult (Plain ℓ)) → c.Tr)
    (stepC : ProbComp (Option (SM.RecvResult (Plain ℓ)) × JointC PQ Pt ℓ))
    (hstepC_stops : simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim = false →
      simRecvStops c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel x.sim = true →
      stepC = pure (let r₀ := simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel 0 x.sim; (r₀.1, x.withSim r₀.2)))
    (hstepC_nostops : simRecvStops c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel x.sim = false →
      ∀ z ∈ support stepC, z.2.1.base.stopped = x.1.base.stopped ∧ ∀ R, InvB Inv q (r - 1) (z.2.1.base.pq R))
    (cont' : Option (SM.RecvResult (Plain ℓ)) → SMAdv PQ ℓ α) (hq_recv : ∀ u, (cont' u).IsQueryBoundP p (r - 1))
    (ih' : ∀ u (r' : ℕ), (cont' u).IsQueryBoundP p r' → ∀ (x' : JointC PQ Pt ℓ) (tr' : c.Tr),
      (∀ Q, InvB Inv q r' (x'.1.base.pq Q)) → x'.1.base.stopped = false →
      𝒟[withEagerCoins x'.1.base.mir (fun ec =>
        runSimCEagerTrack c (some j) (cont' u) x' tr' ec >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] {true} ≤
        spurUnitPt c.P.C.F c.encPt c.Dh) :
    𝒟[withEagerCoins x.1.base.mir (fun ec =>
        (if simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim && !recvPanicsW c.P Q w x.1.base then
          let res := simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel (ec Q) x.sim
          updateAllEagerCoins x.1.base.mir res.2.1.mir (· == Q) ec >>= fun ec' => pure (res.1, (x.withSim res.2, ec'))
        else if evictStopsC c.P c.encT c.decT (some j) Q w isDel x then
          let res := evictStopStepC c.P c.Dh c.encPt c.decT Q w (ec Q) x
          updateAllEagerCoins x.1.base.mir res.2.1.base.mir (· == Q) ec >>= fun ec' => pure (res.1, (res.2, ec'))
        else
          stepC >>= fun res => updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' => pure (res.1, (res.2, ec'))) >>=
        fun res => runSimCEagerTrack c (some j) (cont' res.1) res.2.1 (trOf res.1) res.2.2 >>=
          fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] {true} ≤
      spurUnitPt c.P.C.F c.encPt c.Dh := by
  by_cases huse' : (simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim && !recvPanicsW c.P Q w x.1.base) = true
  · have huse : simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim = true := by simp only [Bool.and_eq_true] at huse'; exact huse'.1
    simp only [huse', ite_true, bind_assoc, pure_bind]
    have h0 := evalDist_withEagerCoins_step_used Q x.1.base.mir
      (inWin_of_simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim huse) (pure ())
      (fun _ c_cka => simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel c_cka x.sim)
      (fun r => r.2.1.mir)
      (fun r ec' => runSimCEagerTrack c (some j) (cont' r.1) (x.withSim r.2) (trOf r.1) ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))
    simp only [pure_bind] at h0; rw [h0]
    have hcongr : 𝒟[unif256 >>= fun c_cka =>
        let res := simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel c_cka x.sim
        withEagerCoins res.2.1.mir (fun ec' =>
          runSimCEagerTrack c (some j) (cont' res.1) (x.withSim res.2) (trOf res.1) ec' >>=
            fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] =
        𝒟[unif256 >>= fun c_cka => pure (spurPtStep c.P c.Dh c.encPt c.decT Q w isDel c_cka x.sim)] := by
      refine evalDist_bind_congr _ _ _ fun c_cka => ?_
      set res := simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel c_cka x.sim
      have hsw := simRecvStep_stopped_iff_and_win c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel c_cka x.sim hstop
      change 𝒟[withEagerCoins (x.withSim res.2).1.base.mir _] = _
      rw [sb_withEagerCoins_stopped_eq c (some j) _ (x.withSim res.2) _ (hsw.1 huse)]
      simp [res, JointC.withSim, hsw.2 (hsw.1 huse), huse]
    rw [hcongr]; exact spurPtStep_prob_le c.P c.Dh c.encPt c.decT Q w isDel x.sim
  · have huse_f' := Bool.eq_false_iff.mpr huse'
    by_cases hev : evictStopsC c.P c.encT c.decT (some j) Q w isDel x = true
    · simp only [huse_f', hev, Bool.false_eq_true, ite_false, ite_true, bind_assoc, pure_bind]
      have h0 := evalDist_withEagerCoins_step_used Q x.1.base.mir
        (inWin_of_evictStopsC c.P c.encT c.decT (some j) Q w isDel x hev) (pure ())
        (fun _ c_cka => evictStopStepC c.P c.Dh c.encPt c.decT Q w c_cka x) (fun r => r.2.1.base.mir)
        (fun r ec' => runSimCEagerTrack c (some j) (cont' r.1) r.2 (trOf r.1) ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))
      simp only [pure_bind] at h0; rw [h0]
      have hcongr : 𝒟[unif256 >>= fun c_cka =>
          let ev := evictStopStepC c.P c.Dh c.encPt c.decT Q w c_cka x
          withEagerCoins ev.2.1.base.mir (fun ec' =>
            runSimCEagerTrack c (some j) (cont' ev.1) ev.2 (trOf ev.1) ec' >>=
              fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] =
          𝒟[unif256 >>= fun c_cka => pure (spurPtStep c.P c.Dh c.encPt c.decT Q w false c_cka x.sim)] := by
        refine evalDist_bind_congr _ _ _ fun c_cka => ?_
        rw [sb_withEagerCoins_stopped_eq c (some j) _ (evictStopStepC c.P c.Dh c.encPt c.decT Q w c_cka x).2 _ rfl]
        simp [evictStopStepC]
      rw [hcongr]; exact spurPtStep_prob_le c.P c.Dh c.encPt c.decT Q w false x.sim
    · simp only [huse_f', Bool.eq_false_iff.mpr hev, Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
      rw [evalDist_withEagerCoins_step_unused x.1.base.mir stepC (fun res => res.2.1.base.mir)
        (fun res ec' => runSimCEagerTrack c (some j) (cont' res.1) res.2 (trOf res.1) ec' >>=
          fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))]
      by_cases hstops : simRecvStops c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel x.sim = true
      · have hnpW := recvPanicsW_eq_false_of_simRecvStops c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel x.sim hstops
        have huse_f : simRecvUsesCoin c.P c.encT c.decT (some j) Q w isDel x.sim = false := by
          dsimp only [JointC.sim] at hnpW; rw [hnpW, Bool.not_false, Bool.and_true] at huse_f'; exact huse_f'
        rw [hstepC_stops huse_f hstops, pure_bind]
        set r₀ := simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel 0 x.sim
        have hst' : r₀.2.1.stopped = true := by
          rw [simRecvStops_eq_of_not_recvPanicsW c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel x.sim hnpW hstop] at hstops
          exact hstops
        have hsw := simRecvStep_stopped_iff_and_win c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) Q w isDel 0 x.sim hstop
        have hwin' : r₀.2.2.win = false := by have h2 := hsw.2 hst'; simp [huse_f] at h2; exact h2
        rw [sb_withEagerCoins_stopped_eq c (some j) _ (x.withSim r₀.2) _ hst']; simp [JointC.withSim, hwin']
      · refine evalDist_bind_true_le_of_support _ _ _ fun res hres => ?_
        obtain ⟨hstop', hpq'⟩ := hstepC_nostops (Bool.eq_false_iff.mpr hstops) res hres
        exact ih' res.1 (r - 1) (hq_recv res.1) res.2 (trOf res.1) hpq' (hstop'.trans hstop)

private theorem evalDist_runWinAtCTrack_succ_init_leC (c : Ctx PQ Pt ℓ) (Inv : ℕ → PQ → Prop)
    (j q : ℕ) (A : LibAdv PQ (BitVec 512) ℓ) (hq : SM.MakesAtMostQueries A q)
    (hS : SpqrCLocal c.P.spqr q Inv) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
      unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
        runWinAtCTrack c A (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
          SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack c.P.C.F pqrKey)
          (fun Q => match Q with | .A => eA₀ | .B => 0) (fun _ => false) (j + 1)] {true} ≤
      spurUnitPt c.P.C.F c.encPt c.Dh := by
  have hind : ∀ {α : Type} {p : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p]
      (r : ℕ) (oa : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (tr : c.Tr),
      (∀ t, ¬ p (.inl t)) → (∀ t, p (.inr t)) → oa.IsQueryBoundP p r →
      (∀ Q, InvB Inv q r (x.1.base.pq Q)) → x.1.base.stopped = false →
      𝒟[withEagerCoins x.1.base.mir (fun ec =>
        runSimCEagerTrack c (some j) oa x tr ec >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] {true} ≤
        spurUnitPt c.P.C.F c.encPt c.Dh := by
    intro α p _ r oa x tr hp_inl hp_inr hq' hpq hstop
    induction oa using OracleComp.inductionOn generalizing r x tr with
    | pure _ => simp only [runSimCEagerTrack_pure, pure_bind, hstop, Bool.false_and]; rw [evalDist_withEagerCoins_const]; simp
    | query_bind t cont ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hq'
      cases t with
      | inl u =>
        have hswap : 𝒟[withEagerCoins x.1.base.mir (fun ec => runSimCEagerTrack c (some j)
            (liftM (OracleSpec.query (spec := unifSpec + SMSpec PQ ℓ) (.inl u)) >>= cont) x tr ec >>=
            fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] =
            𝒟[(liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v =>
              withEagerCoins x.1.base.mir (fun ec => runSimCEagerTrack c (some j) (cont v) x tr ec >>=
                fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] := by
          simp only [runSimCEagerTrack_inl_bind, bind_assoc]
          exact evalDist_withEagerCoins_bind_swap x.1.base.mir (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) _
        rw [hswap]
        exact evalDist_bind_true_le_of_support _ _ _ fun v _ => ih v r x tr (by simpa [hp_inl u] using hq'.2 v) hpq hstop
      | inr q_sm =>
        have hr0 : 0 < r := hq'.1.resolve_left (not_not.mpr (hp_inr q_sm))
        have hq'' : ∀ ans, (cont ans).IsQueryBoundP p (r - 1) := fun ans => by simpa [hp_inr q_sm] using hq'.2 ans
        rcases q_sm with ((((⟨Q, m₀, r_opt⟩ | ⟨Q, m₀, m₁, r_opt⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
        · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack]
          exact sb_stepSimCEagerSendTrack_prob_le c Inv j q r hS hr0 (p := p) x tr hpq hstop Q m₀ none r_opt cont hq''
            (fun ans r' hq''' x' tr' hpq' hstop' => ih ans r' x' tr' hq''' hpq' hstop')
        · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack]
          exact sb_stepSimCEagerSendTrack_prob_le c Inv j q r hS hr0 (p := p) x tr hpq hstop Q m₀ (some m₁) r_opt cont hq''
            (fun ans r' hq''' x' tr' hpq' hstop' => ih ans r' x' tr' hq''' hpq' hstop')
        · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, stepSimCEagerDeliverTrack,
            stepSimCEagerDeliver, bind_assoc, pure_bind]
          refine sb_stepSimCEagerRecvTrack_prob_le c Inv j q r (p := p) x hstop Q w true
            (stepDeliverTrC c.P.C.F c.K x.1.base.honest tr Q w) _
            (fun huse_f hstops => by simp only [stepSimC, hstops, ite_true, stepSim_deliver_eq, huse_f, Bool.false_eq_true, ite_false, pure_bind])
            (fun hstops_f z hz => by
              simp only [stepSimC, hstops_f, Bool.false_eq_true, ite_false] at hz
              exact stepSimCNone_recv_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r hS Q w true x hpq z hz)
            cont hq'' (fun u r' hq''' x' tr' hpq' hstop' => ih u r' x' tr' hq''' hpq' hstop')
        · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, stepSimCEagerInject, bind_assoc, pure_bind]
          refine sb_stepSimCEagerRecvTrack_prob_le c Inv j q r (p := p) x hstop Q w false (fun _ => tr) _
            (fun huse_f hstops => by simp only [stepSimC, hstops, ite_true, stepSim_inject_eq, huse_f, Bool.false_eq_true, ite_false, pure_bind])
            (fun hstops_f z hz => by
              simp only [stepSimC, hstops_f, Bool.false_eq_true, ite_false] at hz
              exact stepSimCNone_recv_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r hS Q w false x hpq z hz)
            cont hq'' (fun u r' hq''' x' tr' hpq' hstop' => ih u r' x' tr' hq''' hpq' hstop')
        · simp only [runSimCEagerTrack_inr_bind, stepSimCEagerTrack, stepSimCEagerCorr, bind_assoc, pure_bind]
          rw [evalDist_withEagerCoins_step_unused x.1.base.mir
            (stepSimC c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some j) (.inr Q) x) (fun res => res.2.1.base.mir)
            (fun res ec' => runSimCEagerTrack c (some j) (cont res.1) res.2 tr ec' >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))]
          refine evalDist_bind_true_le_of_support _ _ _ fun res hres => ?_
          obtain ⟨hstop', hpq'⟩ := stepSimCNone_corr_preserve c.P Inv ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep q r Q x hpq res hres
          exact ih res.1 (r - 1) res.2 tr (hq'' res.1) hpq' (hstop'.trans hstop)
  refine evalDist_bind_true_le_of_support _ _ _ fun b _ => evalDist_bind_true_le_of_support _ _ _ fun k_root _ =>
    evalDist_bind_true_le_of_support _ _ _ fun x₀ _ => ?_
  rw [OracleComp.evalDist_bind_bind_swap unif256 unif256]
  refine evalDist_bind_true_le_of_support _ _ _ fun pqrKey _ => ?_
  let x_init : JointC PQ Pt ℓ := (initSimC (c.P.spqr.init .a2b pqrKey) (c.P.spqr.init .b2a pqrKey),
    SM.initState c.fig (k_root, x₀) b, false)
  have h1 : 𝒟[unif256 >>= fun eA₀ => runWinAtCTrack c A x_init (initKemFailTrack c.P.C.F pqrKey)
      (fun Q => match Q with | .A => eA₀ | .B => 0) (fun _ => false) (j + 1)] =
      𝒟[withEagerCoins x_init.1.base.mir (fun ec => runSimCEagerTrack c (some j) A x_init
        (initKemFailTrack c.P.C.F pqrKey) ec >>= fun z => pure (z.2.1.1.1.base.stopped && z.2.1.1.2.1.win))] := rfl
  rw [h1]
  exact hind q A x_init (initKemFailTrack c.P.C.F pqrKey) (fun _ => by rintro ⟨⟩) (fun _ => rfl) hq
    (initSimC_pqInvB c.P Inv q hS pqrKey) rfl

/-! ## Post-latch reduction and main coupling -/

private theorem evalDist_stepRTrackSend_of_cand_isSome {Key St Msg RCoins C : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType RCoins] (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (Q : Party) (m₀ : Msg) (chal : Option Msg) (rc : Option (BitVec 512))
    (s : GameState St Msg C) (stTr : KemFailTrackBridge.KemFailSessionTrack F C)
    {p : Seed × EncRand} (hc : stTr.1.cand = some p)
    (g : (Option C × GameState St Msg C) × KemFailTrackBridge.KemFailSessionTrack F C → ProbComp Bool) :
    𝒟[stepRTrackSend F K sm Δ qep cfg Q m₀ chal rc s stTr >>= g] = 𝒟[g ((none, s), stTr)] := by
  rw [stepRTrackSend_eq]
  split
  · simp only [pure_bind]
  · simp only [bind_assoc]
    trans 𝒟[samCoin rc >>= fun _ => g ((none, s), stTr)]
    · refine evalDist_bind_congr (β := Bool) (samCoin rc) _ _ fun rq => ?_
      cases s.epMgmt Δ qep Q rc.isSome with
      | none => simp only [pure_bind]
      | some s₁ =>
        dsimp only; split
        · simp only [pure_bind]
        · rcases stTr with ⟨tr, _⟩; dsimp only at hc ⊢
          have hc' := bridge_stepKemFailSend_cand_sticky K tr Q rq hc
          have htr : { tr with cand := some p } = tr := by cases tr; dsimp at hc ⊢; subst hc; rfl
          simp only [hc', Option.isSome_some, ite_true, htr, pure_bind]
    · exact OracleComp.evalDist_bind_const _ _

private theorem evalDist_stepSimCEagerSendTrack_of_cand_isSome (c : Ctx PQ Pt ℓ) (k : Option ℕ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (x : JointC PQ Pt ℓ) (tr : c.Tr) (ec : Party → BitVec 256)
    {p : Seed × EncRand} (hc : tr.cand = some p)
    (g : Option (List (BitVec 8)) × ((JointC PQ Pt ℓ × c.Tr) × (Party → BitVec 256)) → ProbComp Bool) :
    𝒟[stepSimCEagerSendTrack c k Q m₀ chal r x tr ec >>= g] = 𝒟[g (none, ((x, tr), ec))] := by
  have htr_id : { tr with cand := some p } = tr := by cases tr; dsimp at hc ⊢; subst hc; rfl
  unfold stepSimCEagerSendTrack; split
  · cases x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
    | none => simp only [pure_bind]
    | some _ =>
      dsimp only; split
      · simp only [pure_bind]
      · simp only [bind_assoc]
        have hsam : (match r with | some rq => pure rq | none => unif512) = samCoin r := by cases r <;> rfl
        rw [hsam]
        trans 𝒟[samCoin r >>= fun _ => g (none, ((x, tr), ec))]
        · refine evalDist_bind_congr (β := Bool) (samCoin r) _ _ fun rq => ?_
          simp only [stepKemFailSend_cand_sticky c.K tr Q rq hc, Option.isSome_some, ite_true, htr_id, pure_bind]
        · exact OracleComp.evalDist_bind_const _ _
  · unfold simSendCTrackHalted; simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]; split
    · simp [StateT.run_pure, simulateQ_pure, pure_bind]
    · cases x.1.base.mir.epMgmt 3 c.qep Q r.isSome with
      | none => simp [StateT.run_pure, simulateQ_pure, pure_bind]
      | some _ =>
        dsimp only; split
        · simp [StateT.run_pure, simulateQ_pure, pure_bind]
        · dsimp only [idHook]; simp only [StateT.run_bind, StateT.run_lift, map_eq_bind_pure_comp,
            Function.comp_apply, bind_assoc, pure_bind]
          rw [samCoin_fig8_lift_bind c.fig c.qep r _ (by cases r <;> rfl) _ x.2.1]; simp only [bind_assoc, pure_bind]
          trans 𝒟[samCoin r >>= fun _ => g (none, ((x, tr), ec))]
          · refine evalDist_bind_congr (β := Bool) (samCoin r) _ _ fun rq => ?_
            simp only [stepKemFailSend_cand_sticky c.K tr Q rq hc, Option.isSome_some, ite_true, htr_id,
              StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind, Option.isNone_none]
          · exact OracleComp.evalDist_bind_const _ _

private theorem closeByStateCTrack_of_cand_isSome {α : Type} {Inv : ℕ → PQ → Prop} {q r : ℕ}
    {δ : ℝ≥0∞} (c : Ctx PQ Pt ℓ) (H : Hyp c Inv q δ) (post : α → Bool)
    {p_q : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p_q]
    (hp_inl : ∀ t, ¬ p_q (.inl t)) (hp_inr : ∀ t, p_q (.inr t))
    (oa : SMAdv PQ ℓ α) (hq : oa.IsQueryBoundP p_q r) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXTrack c Inv q r x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp)
    {p_cand : Seed × EncRand} (hcC : trC.cand = some p_cand) :
    CloseByStateCTrack c q δ post oa s_R stTrR sC trC s_fig8 fl ec winBefore := by
  have hcR : stTrR.1.cand = some p_cand := by rw [hinv.htr]; exact hcC
  have hlift {β : Type} (m : SMAdv PQ ℓ β) : (liftM m : SMAdv PQ ℓ β) = m := rfl
  have hR (cfg : ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (f : α × GhostGS PQ ℓ → Bool) :
      𝒟[runRContTrack c.P.C.F c.K c.sm 3 c.qep cfg oa s_R stTrR >>= fun z => pure (f z.1)] =
        𝒟[runRCont c.sm 3 c.qep cfg (dropSendsAdv oa) s_R >>= fun z => pure (f z)] := by
    clear hq hinv; induction oa using OracleComp.inductionOn generalizing s_R stTrR with
    | pure a => rw [show dropSendsAdv (pure a) = pure a from rfl, runRContTrack_pure, runRCont_pure, pure_bind, pure_bind]
    | query_bind t cont ih =>
      rcases t with u | (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runRContTrack_inl_bind, runRCont_inl_bind, bind_assoc]
        exact evalDist_bind_congr _ _ _ fun y => ih y s_R stTrR hcR
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, liftM_pure, pure_bind, runRContTrack_inr_bind, bind_assoc]
        exact (evalDist_stepRTrackSend_of_cand_isSome c.P.C.F c.K c.sm 3 c.qep cfg Q m none rc s_R stTrR hcR _).trans
          (ih none s_R stTrR hcR)
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, liftM_pure, pure_bind, runRContTrack_inr_bind, bind_assoc]
        exact (evalDist_stepRTrackSend_of_cand_isSome c.P.C.F c.K c.sm 3 c.qep cfg Q m₀ (some m₁) rc s_R stTrR hcR _).trans
          (ih none s_R stTrR hcR)
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runRContTrack_inr_bind, runRCont_inr_bind,
          stepRTrack_deliver_eq, bind_assoc, pure_bind]
        refine evalDist_bind_congr _ _ _ fun res_s => ih res_s.1 res_s.2 _ ?_
        dsimp only; split
        · exact (bridge_stepKemFailDeliver_cand c.K stTrR.1 Q _).trans hcR
        · exact hcR
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runRContTrack_inr_bind, runRCont_inr_bind, bind_assoc]
        change 𝒟[(stepR c.sm 3 c.qep cfg (.inl (.inr (Q, w))) s_R >>= fun res_s => pure (res_s, stTrR)) >>= _] = _
        simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr _ _ _ fun res_s => ih res_s.1 res_s.2 stTrR hcR
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runRContTrack_inr_bind, runRCont_inr_bind, bind_assoc]
        change 𝒟[(stepR c.sm 3 c.qep cfg (.inr Q) s_R >>= fun res_s => pure (res_s, stTrR)) >>= _] = _
        simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr _ _ _ fun res_s => ih res_s.1 res_s.2 stTrR hcR
  have hC : ∀ (k : Option ℕ) (f : α × (JointC PQ Pt ℓ × (Party → BitVec 256)) → Bool)
      (oa' : SMAdv PQ ℓ α) (x : JointC PQ Pt ℓ) (trC : c.Tr) (ec : Party → BitVec 256),
      trC.cand = some p_cand →
      𝒟[runSimCEagerTrack c k oa' x trC ec >>= fun z => pure (f (z.1, (z.2.1.1, z.2.2)))] =
        𝒟[runSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (dropSendsAdv oa') x ec >>=
          fun z => pure (f z)] := by
    intro k f oa' x trC ec hcC'
    induction oa' using OracleComp.inductionOn generalizing x trC ec with
    | pure a => rw [show dropSendsAdv (pure a) = pure a from rfl, runSimCEagerTrack_pure, runSimCEager_pure, pure_bind, pure_bind]
    | query_bind t cont ih =>
      rcases t with u | (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runSimCEagerTrack_inl_bind, runSimCEager_inl_bind, bind_assoc]
        exact evalDist_bind_congr _ _ _ fun y => ih y x trC ec hcC'
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, liftM_pure, pure_bind, runSimCEagerTrack_inr_bind, bind_assoc]
        exact (evalDist_stepSimCEagerSendTrack_of_cand_isSome c k Q m none rc x trC ec hcC' _).trans (ih none x trC ec hcC')
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, liftM_pure, pure_bind, runSimCEagerTrack_inr_bind, bind_assoc]
        exact (evalDist_stepSimCEagerSendTrack_of_cand_isSome c k Q m₀ (some m₁) rc x trC ec hcC' _).trans (ih none x trC ec hcC')
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runSimCEagerTrack_inr_bind, runSimCEager_inr_bind]
        dsimp only [stepSimCEagerTrack, stepSimCEagerDeliverTrack]; simp only [bind_assoc, pure_bind]
        refine evalDist_bind_congr (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (.inl (.inl (.inr (Q, w)))) x ec)
          _ _ fun res => ih res.1 res.2.1 _ res.2.2 ?_
        dsimp only [stepDeliverTrC]; split
        · exact (stepKemFailDeliver_cand c.K trC Q _).trans hcC'
        · exact hcC'
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runSimCEagerTrack_inr_bind, runSimCEager_inr_bind]
        dsimp only [stepSimCEagerTrack]; simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (.inl (.inr (Q, w))) x ec)
          _ _ fun res => ih res.1 res.2.1 trC res.2.2 hcC'
      · simp only [dropSendsAdv, simulateQ_query_bind, dropSendsImpl, OracleQuery.input_query,
          OracleQuery.cont_query, id_eq, hlift, runSimCEagerTrack_inr_bind, runSimCEager_inr_bind]
        dsimp only [stepSimCEagerTrack]; simp only [bind_assoc, pure_bind]
        exact evalDist_bind_congr (stepSimCEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (.inr Q) x ec)
          _ _ fun res => ih res.1 res.2.1 trC res.2.2 hcC'
  have hbase := simInvCX_run_closeByStateC c.P Inv ℓ c.Dh H.hDh c.encPt c.encT c.decT c.idOf
    H.hX H.hdec H.hD H.hrt H.hinj H.hdum H.hz H.hid c.lam c.qep q r H.hS H.hq32 δ H.hδ post
    hp_inl hp_inr (dropSendsAdv oa) (isQueryBoundP_dropSendsAdv oa hq) x₀ s_R sC s_fig8 fl ec winBefore epExp hinv.hcx
  unfold CloseByStateCTrack
  refine closeByRefinesH_congr_all
    (hR c.cfgR1 (fun z => post z.1 || z.2.win))
    (hC none (fun z => post z.1 || z.2.1.2.1.win) oa (sC, s_fig8, fl) trC ec hcC)
    (fun idx _ => by
      unfold runWinAtCTrack runWinAtC
      cases idx with
      | zero => exact hC none (fun z => z.2.1.2.1.win) oa (sC, s_fig8, fl) trC ec hcC
      | succ j =>
        dsimp only; split
        · rfl
        · exact hC (some j) (fun z => z.2.1.1.base.stopped && z.2.1.2.1.win) oa (sC, s_fig8, fl) trC ec hcC)
    (hR c.cfgD0 (fun z => (decide (0 < z.2.maxAcc .A 0) || z.2.win) && !(z.2.corrs.contains (.B, 0))))
    (hC none (fun z => z.2.1.2.2) oa (sC, s_fig8, fl) trC ec hcC) hbase

private theorem simInvCXTrack_run_closeByStateCTrack {α : Type} {Inv : ℕ → PQ → Prop} {q : ℕ}
    {δ : ℝ≥0∞} (c : Ctx PQ Pt ℓ) (H : Hyp c Inv q δ) (r : ℕ) (post : α → Bool)
    {p : (unifSpec + SMSpec PQ ℓ).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMAdv PQ ℓ α) (hq : oa.IsQueryBoundP p r) (x₀ : BitVec 256)
    (s_R : GhostGS PQ ℓ) (stTrR : c.SessTr) (sC : SimCSt PQ Pt ℓ) (trC : c.Tr)
    (s_fig8 : Fig8GS Pt ℓ) (fl : Bool) (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (epExp : ℕ → BitVec 256)
    (hinv : SimInvCXTrack c Inv q r x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp) :
    CloseByStateCTrack c q δ post oa s_R stTrR sC trC s_fig8 fl ec winBefore := by
  induction oa using OracleComp.inductionOn generalizing r s_R stTrR sC trC s_fig8 fl ec winBefore epExp with
  | pure a =>
    unfold CloseByStateCTrack; rw [runRContTrack_pure, runSimCEagerTrack_pure]
    simp only [pure_bind, hinv.hcx.hsim.hmeta.hwin_R, hinv.hcx.hsim.hmeta.hwin_fig8]
    exact closeByRefinesH_of_eq (q + 1) rfl
  | query_bind t cont ih =>
    cases fl with
    | true => exact closeByRefinesH_of_hid_eq_one (evalDist_runHidCTrack_of_fl_true c _ _ trC ec rfl)
    | false =>
      cases hcC : trC.cand with
      | some p_cand =>
        exact closeByStateCTrack_of_cand_isSome c H post hp_inl hp_inr _ hq x₀ s_R stTrR sC trC s_fig8 false ec winBefore epExp hinv hcC
      | none =>
        rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
        rcases t with u | q_sm
        · have hq' : ∀ x, (cont x).IsQueryBoundP p r := fun x => by simpa [hp_inl u] using hq.2 x
          unfold CloseByStateCTrack
          refine closeByRefinesH_congr_all
            (by simp only [runRContTrack_inl_bind, bind_assoc])
            (by simp only [runSimCEagerTrack_inl_bind, bind_assoc])
            (fun idx _ => by
              unfold runWinAtCTrack; cases idx with
              | zero => simp only [runSimCEagerTrack_inl_bind, bind_assoc]
              | succ j =>
                dsimp only; split
                · exact (OracleComp.evalDist_bind_const _ _).symm
                · simp only [runSimCEagerTrack_inl_bind, bind_assoc])
            (by simp only [runRContTrack_inl_bind, bind_assoc])
            (by unfold runHidCTrack; simp only [runSimCEagerTrack_inl_bind, bind_assoc])
            (closeByRefinesH_bind (q + 1) (stepSlack c.P c.encPt c.Dh q c.qep δ (remWin c.qep sC.base.mir))
              (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) fun x =>
                ih x r (hq' x) s_R stTrR sC trC s_fig8 false ec winBefore epExp hinv)
        · have hr : 0 < r := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
          have hq' : ∀ ans, (cont ans).IsQueryBoundP p (r - 1) := fun ans => by simpa [hp_inr q_sm] using hq.2 ans
          have ih' : ∀ ans s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore' epExp',
              SimInvCXTrack c Inv q (r - 1) x₀ s_R' stTrR' sC' trC' s_fig8' ec' winBefore' epExp' →
              CloseByStateCTrack c q δ post (cont ans) s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore' :=
            fun ans s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore' epExp' hinv' =>
              ih ans (r - 1) (hq' ans) s_R' stTrR' sC' trC' s_fig8' fl' ec' winBefore' epExp' hinv'
          rcases q_sm with (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
          · exact closeByStateCTrack_send_step c H hr post Q m none rc (.inl (.inl (.inl (.inl (Q, m, rc)))))
              rfl cont x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp hinv ih'
          · exact closeByStateCTrack_send_step c H hr post Q m₀ (some m₁) rc (.inl (.inl (.inl (.inr (Q, m₀, m₁, rc)))))
              rfl cont x₀ s_R stTrR sC trC s_fig8 ec winBefore epExp hinv ih'
          · exact closeByStateCTrack_of_closeByStateCK c q δ post (.inl (.inl (.inr (Q, w)))) cont s_R stTrR
              sC trC s_fig8 false ec winBefore (stepDeliverTrR c.P.C.F c.K stTrR Q w)
              (stepDeliverTrC c.P.C.F c.K sC.base.honest trC Q w)
              (stepSimCEager_nonSend_preserve_honest c _ _ ec (Or.inl ⟨Q, w, rfl⟩))
              (fun cfg => stepRTrack_deliver_eq_stepDeliverTrR c cfg Q w s_R stTrR) (fun _ => rfl)
              (closeByStateCK_deliver_step c.P Inv ℓ c.Dh H.hDh c.encPt c.encT c.decT c.idOf H.hX H.hdec H.hD
                H.hrt H.hinj H.hdum H.hz H.hid c.lam c.qep q r H.hS H.hq32 δ H.hδ hr Q w _ x₀ s_R sC s_fig8 ec
                winBefore epExp hinv.hcx fun ans s_R' sC' s_fig8' fl' ec' winBefore' epExp' hcx' =>
                  closeByPostK_track_of_closeByStateCTrack c q δ post (.inl (.inl (.inr (Q, w)))) cont sC.base.honest
                    (stepDeliverTrR c.P.C.F c.K stTrR Q w) (stepDeliverTrC c.P.C.F c.K sC.base.honest trC Q w)
                    ans s_R' sC' s_fig8' fl' ec' winBefore' fun hhon =>
                    ih' ans s_R' (stepDeliverTrR c.P.C.F c.K stTrR Q w ans) sC'
                      (stepDeliverTrC c.P.C.F c.K sC.base.honest trC Q w ans) s_fig8' fl' ec' winBefore' epExp'
                      ⟨hcx', (by
                        dsimp only [stepDeliverTrR, stepDeliverTrC]
                        rw [hinv.hhw, honestWiresOf_reverse_findIdx_eq, hinv.htr]
                        cases ans with
                        | none => rfl
                        | some rr =>
                          cases rr with
                          | rejected => rfl
                          | accepted _ _ _ =>
                            cases sC.base.honest.reverse.findIdx? _ with
                            | none => rfl
                            | some j => exact (ofRefTrack_stepDeliver c.P.C.F c.K trC Q j).symm),
                       (by dsimp only [stepDeliverTrR]; rw [hinv.hhw, hhon])⟩)
          · exact closeByStateCTrack_of_closeByStateCK c q δ post (.inl (.inr (Q, w))) cont s_R stTrR sC trC
              s_fig8 false ec winBefore (fun _ => stTrR) (fun _ => trC)
              (stepSimCEager_nonSend_preserve_honest c _ _ ec (Or.inr (Or.inl ⟨Q, w, rfl⟩)))
              (fun _ => rfl) (fun _ => rfl)
              (closeByStateCK_inject_step c.P Inv ℓ c.Dh H.hDh c.encPt c.encT c.decT c.idOf H.hX H.hdec H.hD
                H.hrt H.hinj H.hdum H.hz H.hid c.lam c.qep q r H.hS H.hq32 δ H.hδ hr Q w _ x₀ s_R sC s_fig8 ec
                winBefore epExp hinv.hcx fun ans s_R' sC' s_fig8' fl' ec' winBefore' epExp' hcx' =>
                  closeByPostK_track_of_closeByStateCTrack c q δ post (.inl (.inr (Q, w))) cont sC.base.honest
                    (fun _ => stTrR) (fun _ => trC) ans s_R' sC' s_fig8' fl' ec' winBefore' fun hhon =>
                    ih' ans s_R' stTrR sC' trC s_fig8' fl' ec' winBefore' epExp'
                      ⟨hcx', hinv.htr, hinv.hhw.trans (congrArg honestWiresOf hhon.symm)⟩)
          · exact closeByStateCTrack_of_closeByStateCK c q δ post (.inr Q) cont s_R stTrR sC trC
              s_fig8 false ec winBefore (fun _ => stTrR) (fun _ => trC)
              (stepSimCEager_nonSend_preserve_honest c _ _ ec (Or.inr (Or.inr ⟨Q, rfl⟩)))
              (fun _ => rfl) (fun _ => rfl)
              (closeByStateCK_corr_step c.P Inv ℓ c.Dh H.hDh c.encPt c.encT c.decT c.idOf H.hX H.hdec H.hD
                H.hrt H.hinj H.hdum H.hz H.hid c.lam c.qep q r H.hS H.hq32 δ H.hδ hr Q _ x₀ s_R sC s_fig8 ec
                winBefore epExp hinv.hcx fun ans s_R' sC' s_fig8' fl' ec' winBefore' epExp' hcx' =>
                  closeByPostK_track_of_closeByStateCTrack c q δ post (.inr Q) cont sC.base.honest
                    (fun _ => stTrR) (fun _ => trC) ans s_R' sC' s_fig8' fl' ec' winBefore' fun hhon =>
                    ih' ans s_R' stTrR sC' trC s_fig8' fl' ec' winBefore' epExp'
                      ⟨hcx', hinv.htr, hinv.hhw.trans (congrArg honestWiresOf hhon.symm)⟩)

end TrackCore

/-- Bounds the boolean distance between `gameRTrackHalted` and `SM.game` on
`runLibsignalToModularSchemeSimTrackHalted`. -/
theorem sim_game_boolDist_le_C_trackHalted {Pt PQ : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited PQ] (P : Params PQ (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hD : ∀ k x, P.C.D k (P.C.E k x) = x) (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (idOf : Party → IdentityKey) (hid : idOf .A = P.idA ∧ idOf .B = P.idB) (lam : Pt) (qep q : ℕ)
    (hS : Corr.SpqrSendCorrectQ P.spqr q) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (A : LibAdv PQ (BitVec 512) ℓ) (hq : SM.MakesAtMostQueries A q) :
    let onImage := ratchetKeyAdmissible P.codec decT encT
    (𝒟[Prod.fst <$> KemFailTrackBridge.gameRTrackHalted KemFailTrackBridge.libsignalSessionPqrOf
        P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve onImage) A]).boolDist
      (𝒟[SM.game (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam) 3 (qep + 1) SM.Config.h1
          (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A)]) ≤
      (LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q +
        𝒟[simCNoneWinEventTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] {true}) +
      hiddenSaltTermTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A +
      (LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ) +
      𝒟[eps0EventTrackHalted P K ℓ encPt lam onImage qep A] {true} := by
  obtain ⟨Inv, hSL⟩ := (spqrSendCorrectQ_iff_exists_spqrCLocal P.spqr q).mp hS
  intro onImage
  let c : Ctx PQ Pt ℓ := ⟨P, K, Dh, encPt, encT, decT, idOf, lam, qep⟩
  have H : Hyp c Inv q δ := ⟨hDh, hX, hdec, hD, hrt, hinj, hdum, hz, hid, hSL, hq32, hδ⟩
  have hsam4 : ∀ (f : (BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256) → ProbComp Bool),
      𝒟[($ᵗ (BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256) : ProbComp _) >>= f] =
        𝒟[unif256 >>= fun k_root => unif256 >>= fun x₀ => unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
          f (k_root, x₀, eA₀, pqrKey)] := fun _ => by
    rw [sample_prod_bind]; refine evalDist_bind_congr _ _ _ fun _ => ?_
    rw [sample_prod_bind]; refine evalDist_bind_congr _ _ _ fun _ => ?_; rw [sample_prod_bind]
  let cWinInit : ℕ → ProbComp Bool := fun idx =>
    ($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
      unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
        runWinAtCTrack c A (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
          SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack P.C.F pqrKey)
          (fun Q => match Q with | .A => eA₀ | .B => 0) (fun _ => false) idx
  have hgameR : (Prod.fst <$> KemFailTrackBridge.gameRTrackHalted KemFailTrackBridge.libsignalSessionPqrOf
      P.C.F K c.sm 3 qep c.cfgR1 A) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (LibsignalSession.RootKey × BitVec 256 × BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
          runRContTrack P.C.F K c.sm 3 qep c.cfgR1 A (SM.initState c.sm.sendPart k b)
            (KemFailTrackBridge.initKemFailTrack P.C.F k.2.2.2, []) >>= fun z => pure (b == z.1.1 || z.1.2.win)) := by
    simp [KemFailTrackBridge.gameRTrackHalted, runRContTrack, KemFailTrackBridge.libsignalSessionPqrOf,
      map_eq_bind_pure_comp, bind_assoc]
  have hepsR : eps0EventTrackHalted P K ℓ encPt lam onImage qep A =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (LibsignalSession.RootKey × BitVec 256 × BitVec 256 × BitVec 256) : ProbComp _) >>= fun k =>
          runRContTrack P.C.F K c.sm 3 qep c.cfgD0 A (SM.initState c.sm.sendPart k b)
            (KemFailTrackBridge.initKemFailTrack P.C.F k.2.2.2, []) >>= fun z =>
            pure ((decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0)))) := by
    simp [c, Ctx.sm, Ctx.cfgD0, Ctx.adm, onImage, eps0EventTrackHalted, KemFailTrackBridge.runRTrackHalted,
      runRContTrack, KemFailTrackBridge.libsignalSessionPqrOf, bind_assoc]
  have hgameS : 𝒟[SM.game c.fig 3 (qep + 1) SM.Config.h1
      (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
        unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
          runSimCEagerTrack c none A (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
            SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack P.C.F pqrKey)
            (fun Q => match Q with | .A => eA₀ | .B => 0) >>= fun z => pure ((b == z.1) || z.2.1.1.2.1.win)] := by
    change 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => SM.run c.fig 3 (qep + 1) SM.Config.h1 b
      (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A) >>=
        fun r => pure (b == r.1 || r.2.win)] = _
    rw [tb_simRunCTrackHalted_eq_runSimCTrackNone c A (fun b a s => b == a || s.win)]
    exact evalDist_init_runSimCTrackNone_eq_eagerCTrack c Inv q A hq hSL (fun b a s => pure ((b == a) || s.1.2.1.win))
  have hhidS : 𝒟[hiddenSaltGameTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => unif256 >>= fun k_root => unif256 >>= fun x₀ =>
        unif256 >>= fun eA₀ => unif256 >>= fun pqrKey =>
          runHidCTrack c A (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey),
            SM.initState c.fig (k_root, x₀) b, false) (initKemFailTrack P.C.F pqrKey)
            (fun Q => match Q with | .A => eA₀ | .B => 0)] := by
    rw [tb_hiddenSaltGameTrackHalted_eq_runSimCTrackNone c A]
    exact evalDist_init_runSimCTrackNone_eq_eagerCTrack c Inv q A hq hSL (fun _ _ s => pure s.1.2.2)
  have hclose : CloseByRefinesH (q + 1)
      (LibsignalSim.spuriousStepTerm P.C.F encPt Dh q qep + (qep + 2) * (q + qep + 2) * δ)
      (Prod.fst <$> KemFailTrackBridge.gameRTrackHalted KemFailTrackBridge.libsignalSessionPqrOf
        P.C.F K c.sm 3 qep c.cfgR1 A)
      (SM.game c.fig 3 (qep + 1) SM.Config.h1
        (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A))
      cWinInit (eps0EventTrackHalted P K ℓ encPt lam onImage qep A)
      (hiddenSaltGameTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A) := by
    refine closeByRefinesH_congr_all
      ((congrArg evalDist hgameR).trans (evalDist_bind_congr ($ᵗ Bool) _ _ fun _ => hsam4 _))
      hgameS (fun _ _ => rfl)
      ((congrArg evalDist hepsR).trans (evalDist_bind_congr ($ᵗ Bool) _ _ fun _ => hsam4 _))
      hhidS ?_
    refine closeByRefinesH_bind (q + 1) _ ($ᵗ Bool) fun b => closeByRefinesH_bind (q + 1) _ unif256 fun k_root =>
      closeByRefinesH_bind (q + 1) _ unif256 fun x₀ =>
      closeByRefinesH_mono_d (stepSlack_init_le P encPt Dh q qep δ) ?_
    have hbad_le : 𝒟[unif256] {eA₀ | decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base) = true} ≤
        2 * ((q + qep + 2 : ℝ≥0∞) * δ) := by
      have hset : {eA₀ : BitVec 256 | decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base) = true} =
          {eA₀ : BitVec 256 | Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base} := by ext; simp
      rw [hset]
      calc 𝒟[unif256] {eA₀ | Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base}
          ≤ δ := hδ (Dh.dh x₀ Dh.base)
        _ = 1 * δ := (one_mul δ).symm
        _ ≤ (2 * (q + qep + 2 : ℝ≥0∞)) * δ := mul_le_mul_of_nonneg_right
            (calc (1 : ℝ≥0∞) ≤ 2 * 2 := by norm_num
              _ ≤ 2 * (q + qep + 2 : ℝ≥0∞) := by gcongr; exact le_add_of_nonneg_left (by positivity))
            (by positivity)
        _ = 2 * ((q + qep + 2 : ℝ≥0∞) * δ) := by ring
    refine closeByRefinesH_bind_of_bad (q + 1) unif256
      (fun eA₀ => decide (Dh.dh eA₀ Dh.base = Dh.dh x₀ Dh.base)) hbad_le fun eA₀ hbad =>
      closeByRefinesH_bind (q + 1) _ unif256 fun pqrKey => ?_
    have hinv0 : SimInvCXTrack c Inv q q x₀ (SM.initState c.sm.sendPart (k_root, x₀, eA₀, pqrKey) b)
        (KemFailTrackBridge.initKemFailTrack P.C.F pqrKey, [])
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) (initKemFailTrack P.C.F pqrKey)
        (SM.initState c.fig (k_root, x₀) b) (fun Q => match Q with | .A => eA₀ | .B => 0)
        (fun _ => false) (fun t => if t = 0 then x₀ else if t = 1 then eA₀ else 0) :=
      ⟨simInvCX_init P Inv ℓ Dh encPt encT idOf lam qep q hX b k_root x₀ eA₀ pqrKey
        (of_decide_eq_false hbad) hSL, rfl, rfl⟩
    exact closeByRefinesH_mono_d (stepSlack_mono P encPt Dh q qep δ (Nat.sub_le qep _))
      (simInvCXTrack_run_closeByStateCTrack c H q (fun b' => b == b') (fun _ => by rintro ⟨⟩) (fun _ => rfl)
        A hq x₀ _ _ _ _ _ false _ (fun _ => false) _ hinv0)
  have hsum : (∑ idx ∈ Finset.range (q + 1), 𝒟[cWinInit idx] {true}) ≤
      LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q +
        𝒟[simCNoneWinEventTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] {true} := by
    rw [Finset.sum_range_succ']
    have h0 : 𝒟[cWinInit 0] {true} = 𝒟[simCNoneWinEventTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] {true} := by
      have hwin : 𝒟[simCNoneWinEventTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A] = 𝒟[cWinInit 0] := by
        change 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => SM.run c.fig 3 (qep + 1) SM.Config.h1 b
          (runLibsignalToModularSchemeSimTrackHalted P K Dh encPt encT decT idOf lam qep A) >>= fun r => pure r.2.win] = _
        rw [tb_simRunCTrackHalted_eq_runSimCTrackNone c A (fun _ _ s => s.win)]
        exact evalDist_init_runSimCTrackNone_eq_eagerCTrack c Inv q A hq hSL (fun _ _ s => pure s.1.2.1.win)
      rw [hwin]
    have hsucc : (∑ j ∈ Finset.range q, 𝒟[cWinInit (j + 1)] {true}) ≤
        LibsignalSim.forgedEpochStartSpuriousStepTerm P.C.F encPt Dh q := by
      rw [spurBoundPt_eq_mul_spurUnitPt P.C.F encPt Dh q]
      calc (∑ j ∈ Finset.range q, 𝒟[cWinInit (j + 1)] {true})
          ≤ ∑ _j ∈ Finset.range q, spurUnitPt P.C.F encPt Dh :=
            Finset.sum_le_sum fun j _ => evalDist_runWinAtCTrack_succ_init_leC c Inv j q A hq hSL
        _ = (q : ℝ≥0∞) * spurUnitPt P.C.F encPt Dh := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [h0]; gcongr
  refine (boolDist_le_of_closeByRefinesH hclose).trans ?_; gcongr; exact le_of_eq rfl

end CryptoGames.LibsignalSM.Proofs.Refinement
