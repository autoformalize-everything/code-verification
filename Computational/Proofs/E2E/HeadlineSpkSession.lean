/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.E2E.SpkHop2
public import Computational.Proofs.E2E.SpkHop1Phases01 -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SpkHop2Red
import Computational.Proofs.ReductionDsl.SpkLeakRedU
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.E2E.SpkHop1InitBridge
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInProg
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInProg
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedTier2Prog -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementSpkModel

/-!
# Leaked-signed-pre-key Double Ratchet session reductions and terminal hybrid bound

**Checked by Lean.** Every theorem in this file depends only on
(`propext`, `Classical.choice`, `Quot.sound`).

Proves the length side conditions at `paramsIdsWithSpqr`, the `configRefuseEarlyBobCorr` config
rewrite (`DEV-LS33`, `DEV-LS34`), the costed SPK reduction bundle `mkSpkCostedReds` with its
size/cost/evaluation bridges, and the terminal Hop-2 hybrid bound `evalDist_hop2PrfRedK_last_le`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.HeadlineSpk

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.MACScheme HMAC CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalTripleRatchetRepr
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
  CryptoVerification.E2E.SpkHop1 CryptoVerification.E2E.SpkHop2
open CryptoGames.CKA (DHFun)
open Computational.Proofs.Game.PromotedCostedReds

/-! ## Side conditions at `paramsIds` -/

theorem addrsE_length (uuidParse : UuidParser) (s r : Party) (a : List (BitVec 8))
    (h : serializedPartyAddresses uuidParse s r = some a) : a.length = 36 := by
  unfold serializedPartyAddresses at h
  cases hs : serviceIdParse uuidParse (utf8 (partyAddressName s)) <;>
    cases hr : serviceIdParse uuidParse (utf8 (partyAddressName r)) <;> simp_all [addrBytes]
  subst h; simp

theorem lengthsOk_paramsIdsWithSpqr {PQC : Type} (C : Crypto) (spqr : Spqr Bytes PQC)
    (idA idB : IdentityKey) (ℓ : ℕ) (hℓ : ℓ < 2 ^ 31)
    (hLspqr : ∀ st rq st' salt msg, spqr.send st rq = some (st', salt, msg) →
      msg.length < 2 ^ 29) :
    LengthsOk (paramsIdsWithSpqr C spqr idA idB) ℓ :=
  ⟨by omega, fun st rq st' salt msg h => hLspqr st rq st' salt msg h,
    fun a h => by rw [addrsE_length _ _ _ a h]; decide,
    fun a h => by rw [addrsE_length _ _ _ a h]; decide⟩

@[simp] theorem configSpkS_eq_configR1OnCurveSpk {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {St Msg : Type} :
    (configRefuseEarlyBobCorr decT encT : SM.ConfigR St Msg Bytes) =
      configR1OnCurveSpk (ratchetKeyAdmissible protoSignalCodec decT encT) := rfl

/-! ## Costed SPK reduction bundle -/

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

/-- Hop-3 uniform-scalar wrapper `spkLeakRedU` expressed over `ReductionDsl.atomicPureOps ℓ Pt`. -/
@[expose] def spkLeakRedUAtomicProg (ℓ : ℕ := 0) : SpkLeakRedUProg Pt ℓ where
  σ := .unit
  init :=
    .bind (.sample (ReductionDsl.UniformSamplerTag.base ReductionDsl.AtomicBaseUnif.bv256) .unit)
      (.ret (.pair (.var .zero) .unit))
  handle := .bind (.query () (.var (.succ .zero))) (.ret (.pair (.var .zero) .unit))
  finish := .ret (.var (.succ .zero))

@[simp] private theorem spkEnv_get_zero {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)}
    {t : ReductionDsl.Ty S} (x : t.denote) (ρ : ReductionDsl.Env Γ) :
    (ReductionDsl.Env.cons x ρ).get ReductionDsl.Var.zero = x := rfl

@[simp] private theorem spkEnv_get_succ {S : ReductionDsl.Sig} {Γ : List (ReductionDsl.Ty S)}
    {t u : ReductionDsl.Ty S} (x : u.denote) (ρ : ReductionDsl.Env Γ)
    (v : ReductionDsl.Var Γ t) :
    (ReductionDsl.Env.cons x ρ).get (ReductionDsl.Var.succ v) = ρ.get v := rfl

private theorem spkSimulateQ_run_StateT_of_step {κ : Type} {spec : OracleSpec κ} {m : Type → Type}
    [Monad m] [LawfulMonad m] {σ α : Type}
    {impl : QueryImpl spec (StateT σ m)} {qi : QueryImpl spec m}
    (hstep : ∀ t s, (impl t).run s = (fun x => (x, s)) <$> qi t)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run s = (fun x => (x, s)) <$> simulateQ qi oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp [simulateQ_pure, StateT.run_pure]
  | query_bind t mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind]
    change ((impl t).run s >>= fun p => (simulateQ impl (mx p.1)).run p.2) =
      (fun x => (x, s)) <$> (qi t >>= fun u => simulateQ qi (mx u))
    rw [hstep, bind_map_left, map_bind]; exact bind_congr fun u => ih u s

@[simp] private theorem spkSimulateQ_query_id {κ : Type} {spec : OracleSpec κ} {α : Type}
    (oa : OracleComp spec α) :
    simulateQ (fun t => (liftM (spec.query t) : OracleComp spec (spec.Range t))) oa = oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih => rw [simulateQ_query_bind]; exact bind_congr ih

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem spkLeakRedUAtomicProg_impl (ℓ : ℕ) :
    (spkLeakRedUAtomicProg (Pt := Pt) ℓ).impl =
      fun t => StateT.lift (liftM ((unifSpec + MACScheme.prfSpec Pt (BitVec 256)).query t)) := by
  funext t; rcases t with n | q
  all_goals (apply StateT.ext; intro s; change Unit at s; cases s)
  · simp only [ReductionDsl.CostedReduction.impl, ReductionDsl.handlerImpl, spkLeakRedUAtomicProg,
      ReductionDsl.extractPtPrfBaseIface, ReductionDsl.atomicPrfIface, OracleSpec.query]; rfl
  · simp only [ReductionDsl.CostedReduction.impl, ReductionDsl.handlerImpl, spkLeakRedUAtomicProg,
      ReductionDsl.extractPtPrfCodec, ReductionDsl.atomicPrfCodec,
      ReductionDsl.extractPtPrfBaseIface, ReductionDsl.atomicPrfIface,
      ReductionDsl.Comp.eval, ReductionDsl.Expr.eval, spkEnv_get_zero, spkEnv_get_succ,
      StateT.run_lift, map_eq_bind_pure_comp, OracleSpec.query]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem spkLeakRedUAtomicProg_impl_run (ℓ : ℕ)
    (t : (unifSpec + MACScheme.prfSpec Pt (BitVec 256)).Domain)
    (s : (spkLeakRedUAtomicProg (Pt := Pt) ℓ).σ.denote) :
    ((spkLeakRedUAtomicProg (Pt := Pt) ℓ).impl t).run s =
      (fun u => (u, s)) <$> liftM ((unifSpec + MACScheme.prfSpec Pt (BitVec 256)).query t) := by
  rw [spkLeakRedUAtomicProg_impl]; simp [StateT.run_lift, map_eq_bind_pure_comp]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType PQC] in
theorem spkLeakRedUAtomicProg_eval (ℓ : ℕ) (D : SpkLeakRed Pt ℓ PQC) (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    evalSpkLeakRedU (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
        (fun x => D P Dh encPt encT decT qep x A) =
      spkLeakRedU D P Dh encPt encT decT qep A := by
  simp only [evalSpkLeakRedU, ReductionDsl.CostedReduction.eval, spkLeakRedU,
    spkSimulateQ_run_StateT_of_step (spkLeakRedUAtomicProg_impl_run (Pt := Pt) ℓ)]
  simp [spkLeakRedUAtomicProg, ReductionDsl.extractPtPrfBaseIface, ReductionDsl.atomicPrfIface,
    ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers, ReductionDsl.AtomicBaseUnif.sort,
    ReductionDsl.Comp.eval, ReductionDsl.Expr.eval, bind_map_left]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem spkLeakRedUAtomicProg_gRedBounded_tight (ℓ q : ℕ) :
    GRedBounded (spkLeakRedUAtomicProg (Pt := Pt) ℓ) (fun _ => 1) (fun _ => 0)
      (q + 1) (q + 1) (spkLeakRedUBudget q) := by
  refine Costed.gRedBounded_of_bounds (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    (fun _ => 1) (fun _ => 0) (q + 1) (q + 1) (spkLeakRedUBudget q) ?_ ?_ ?_
    (ReductionDsl.atomicPureOps_sizeHonest ℓ Pt)
    (ReductionDsl.atomicBaseSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt) (ReductionDsl.atomicPureOps_noTbl ℓ Pt)
    (ReductionDsl.extractPtPrfBaseIface_ioHonest ℓ Pt)
  · have hmax11 : max 1 11 = 11 := rfl
    simp only [ReductionDsl.CostedReduction.totalCost, spkLeakRedUAtomicProg, spkLeakRedUBudget,
      ReductionDsl.Comp.cost, ReductionDsl.Expr.cost, ReductionDsl.extractPtPrfBaseIface,
      ReductionDsl.atomicPrfIface, ReductionDsl.extractPtPrfCodec, ReductionDsl.atomicPrfCodec,
      ReductionDsl.atomicBaseSamplers, ReductionDsl.unifSamplers,
      ReductionDsl.AtomicBaseUnif.cost, Nat.reduceAdd, hmax11]; omega
  · simp only [ReductionDsl.CostedReduction.size, spkLeakRedUAtomicProg,
      ReductionDsl.Comp.size, ReductionDsl.Expr.size, ReductionDsl.reductionSizeBudget]; omega
  · simp only [ReductionDsl.CostedReduction.totalQueries, spkLeakRedUAtomicProg,
      ReductionDsl.Comp.queries]; omega

section MkSpkCosted

variable (ℓ : ℕ) (C : Crypto) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt) (q qep : ℕ)

/-- Canonical `SpkCostedReds` bundle over `atomicSessionOps`, selecting Tier-1 witnesses when
`spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ` and Tier-2 witnesses otherwise. -/
@[expose] def mkSpkCostedReds : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam where
  spkLeakRed :=
    if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then
      SpkLeakRedRInDefs.spkLeakRed C K Dh encPt encT decT idA idB lam ℓ q qep
    else SpkLeakRedTier2Prog.spkLeakRedTier2 C K Dh encPt encT decT idA idB lam ℓ q qep
  spkLeakRedU := spkLeakRedUAtomicProg ℓ
  hop2PrgRedK k :=
    if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then
      SpkHop2RInDefs.hop2PrgRedK C K Dh encPt encT decT idA idB lam ℓ q qep k
    else SpkHop2Tier2Prog.hop2PrgRedKTier2 C K Dh encPt encT decT idA idB lam ℓ q qep k
  hop2PrfRedK k :=
    if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then
      SpkHop2RInDefs.hop2PrfRedK C K Dh encPt encT decT idA idB lam ℓ q qep k
    else SpkHop2Tier2Prog.hop2PrfRedKTier2 C K Dh encPt encT decT idA idB lam ℓ q qep k

theorem mkSpkCostedReds_bounds (hqep : qep ≤ q + 10) :
    spkCostedBounds q qep
      (mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep) := by
  dsimp only [spkCostedBounds, mkSpkCostedReds, spkHopBudget]
  by_cases h : spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ
  · simp only [h, ↓reduceIte, Nat.min_eq_left h]
    exact ⟨SpkLeakRedRInDefs.spkLeakRed_gRedBounded_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep hqep,
      spkLeakRedUAtomicProg_gRedBounded_tight ℓ q,
      fun k _ => SpkHop2RInDefs.hop2PrgRedK_gRedBounded_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep k hqep,
      fun k _ => SpkHop2RInDefs.hop2PrfRedK_gRedBounded_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep k hqep⟩
  · simp only [h, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_le h)]
    exact ⟨SpkLeakRedTier2Prog.spkLeakRedTier2_gRedBounded C K Dh encPt encT decT idA idB lam ℓ q qep hqep,
      spkLeakRedUAtomicProg_gRedBounded_tight ℓ q,
      fun k _ => SpkHop2Tier2Prog.hop2PrgRedKTier2_gRedBounded C K Dh encPt encT decT idA idB lam ℓ q qep k hqep,
      fun k _ => SpkHop2Tier2Prog.hop2PrfRedKTier2_gRedBounded C K Dh encPt encT decT idA idB lam ℓ q qep k hqep⟩

theorem mkSpkCostedReds_evalSpkLeakRed (s : BitVec 256)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
    (hq : SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkLeakRed
        (mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).spkLeakRed s A =
      spkLeakRed (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep s A := by
  dsimp only [mkSpkCostedReds]
  by_cases h : spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ <;> simp only [h, ↓reduceIte]
  · exact SpkLeakRedRInProg.spkLeakRed_eval C K Dh encPt encT decT idA idB lam ℓ q qep s A hq hℓ
  · exact SpkLeakRedTier2Prog.spkLeakRedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep s A hq hℓ

theorem mkSpkCostedReds_evalSpkLeakRedU
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
    (hq : SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkLeakRedU
        (mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).spkLeakRedU
        (fun x => evalSpkLeakRed
          (mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).spkLeakRed x A) =
      spkLeakRedU spkLeakRed
        (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep A := by
  have heq : (fun x => evalSpkLeakRed
        (mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).spkLeakRed x A) =
      (fun x => spkLeakRed
        (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep x A) :=
    funext fun x => mkSpkCostedReds_evalSpkLeakRed ℓ C K idA idB Dh encPt encT decT lam q qep x A hq hℓ
  dsimp only [mkSpkCostedReds] at heq ⊢; rw [heq]
  exact spkLeakRedUAtomicProg_eval ℓ spkLeakRed
    (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
    Dh encPt encT decT qep A

theorem mkSpkCostedReds_evalHop2PrgRedK_of_dec (s : BitVec 256) (k : ℕ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < spkSwapHybridCount)
    (hq : SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
        ((mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).hop2PrgRedK k) s A =
      hop2PrgRedK (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ Dh encPt encT decT qep s k A := by
  dsimp only [mkSpkCostedReds]
  by_cases h : spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ <;> simp only [h, ↓reduceIte]
  · exact SpkHop2RInProg.hop2PrgRedK_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hk hq hℓ
  · exact SpkHop2Tier2Prog.hop2PrgRedKTier2_eval_of_dec
      C K Dh encPt encT decT idA idB lam ℓ q qep k s A hdec hk hq hℓ

theorem mkSpkCostedReds_evalHop2PrfRedK_of_dec (s : BitVec 256) (k : ℕ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < spkSwapHybridCount)
    (hq : SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
        ((mkSpkCostedReds (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam q qep).hop2PrfRedK k) s A =
      hop2PrfRedK (paramsIdsWithSpqr C (LibsignalSpqrV1.spqrV1SessionUniformCoins C.F K) idA idB)
        ℓ Dh encT decT qep s k A := by
  dsimp only [mkSpkCostedReds]
  by_cases h : spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ <;> simp only [h, ↓reduceIte]
  · exact SpkHop2RInProg.hop2PrfRedK_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hk hq hℓ
  · exact SpkHop2Tier2Prog.hop2PrfRedKTier2_eval_of_dec
      C K Dh encPt encT decT idA idB lam ℓ q qep k s A hdec hk hq hℓ

end MkSpkCosted

/-! ## Terminal Hop-2 hybrid bound (`k = 8`) -/

section Hop2Last

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme LibsignalAead

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

attribute [local simp] simulateQ_lazyImpl_evalQuery simulateQ_lazyImpl_hop2Unif

section LastAux

variable {ℓ : ℕ} {P : Params Bytes PQC} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {s : BitVec 256}

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem dh_eq_of_hker (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (b rc a : BitVec 256) (T : Pt) (h : Dh.dh b T = Dh.dh b (Dh.dh a Dh.base)) :
    Dh.dh rc T = Dh.dh a (Dh.dh rc Dh.base) := by
  rw [← hDh rc a, hker rc, ← hker b]; exact h

private theorem senderRatchetKey_ne_spk_of_dh_ne
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (a : BitVec 256) (T : Pt) (k : PublicKey) (hencT : encT T = k)
    (hne : Dh.dh a T ≠ Dh.dh a (Dh.dh s Dh.base)) :
    k ≠ (KeyPair.generate P.C s).publicKey := by
  have hspk := keyPair_generate_publicKey hX s
  intro heq
  have hT : some T = some (Dh.dh s Dh.base) := by rw [← hdec T, hencT, heq, hspk, hdec]
  exact hne (Option.some.inj hT ▸ rfl)

private theorem lookup_cons_ne {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} {v : β}
    {l : List (α × β)} (hne : k ≠ k') : ((k', v) :: l).lookup k = l.lookup k := by
  simp [List.lookup, beq_eq_false_iff_ne.mpr hne]

omit [Zero Pt] [SampleableType Pt] in
private theorem mem_support_lazy_pure {α σ : Type} {a : α} {st : σ} {tbl : List (Pt × BitVec 256)}
    {z : (α × σ) × List (Pt × BitVec 256)}
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt)) ((pure a : StateT σ _ α).run st)).run tbl)) :
    z = ((a, st), tbl) := by
  simpa only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] using hz

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_B {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl tbl_next : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (hbad : st_next.2.bad = false)
    (hstA : st_next.1.st .A = st.1.st .A) (hpB : (st_next.1.st .B).party = .B)
    (hidxA : st_next.2.idx .A = st.2.idx .A) (hcoinsA : st_next.2.coins .A = st.2.coins .A)
    (hlazy : ∀ t Q, t % 2 = 1 → st_next.2.lazy.lookup (t, Q) = st.2.lazy.lookup (t, Q))
    (htbl_lt : k_A < 4 → tbl_next = tbl)
    (htbl_fresh : tbl_next.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none)
    (hmade_gt : ∀ t ≥ 2 * k_A + 2, ∀ Q, st_next.2.made.lookup (t, Q) = none)
    (hmade_odd : ∀ Q ck, st_next.2.made.lookup (2 * k_A + 1, Q) = some ck →
      Q ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))
    (hbob : Hop2BobState Dh k_A st_next.2) :
    Hop2LastActiveAt P Dh s k_A st_next tbl_next where
  hkA := h.hkA
  bad_false := hbad
  party_A := hstA ▸ h.party_A
  party_B := hpB
  rem_A := hstA ▸ h.rem_A
  loc_A := hstA ▸ h.loc_A
  chains_len_A := hstA ▸ h.chains_len_A
  epochs_len_A := hstA ▸ h.epochs_len_A
  pos_tail_A := hstA ▸ h.pos_tail_A
  no_spk_A := hstA ▸ h.no_spk_A
  idx_A := hidxA.trans h.idx_A
  lazy_odd := fun t Q hodd => (hlazy t Q hodd).trans (h.lazy_odd t Q hodd)
  tbl_empty_lt := fun hk => (htbl_lt hk).trans (h.tbl_empty_lt hk)
  tbl_fresh := hcoinsA ▸ htbl_fresh
  made_gt := hmade_gt
  made_odd := fun Q ck hck => hcoinsA ▸ hmade_odd Q ck hck
  bob_state := hbob

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_B_noop {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl tbl_next : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (hbad : st_next.2.bad = false)
    (hstA : st_next.1.st .A = st.1.st .A) (hpB : (st_next.1.st .B).party = .B)
    (hidx : st_next.2.idx = st.2.idx) (hcoins : st_next.2.coins = st.2.coins)
    (hmade : st_next.2.made = st.2.made)
    (hlazy : ∀ t Q, t % 2 = 1 → st_next.2.lazy.lookup (t, Q) = st.2.lazy.lookup (t, Q))
    (htbl_lt : k_A < 4 → tbl_next = tbl)
    (htbl_fresh : tbl_next.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none) :
    Hop2LastActiveAt P Dh s k_A st_next tbl_next :=
  hop2LastActiveAt_of_B h hbad hstA hpB (congrFun hidx .A) (congrFun hcoins .A) hlazy htbl_lt
    htbl_fresh (fun t ht Q => hmade ▸ h.made_gt t ht Q) (fun Q ck hck => h.made_odd Q ck (hmade ▸ hck))
    (h.bob_state.of_eq (congrFun hidx .B) hmade hcoins)

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_B_offChain {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl tbl_next : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (rc : BitVec 256) (hbad : st_next.2.bad = false)
    (hstA : st_next.1.st .A = st.1.st .A) (hpB : (st_next.1.st .B).party = .B)
    (hidx : st_next.2.idx = (hop2Commit st.2 .B (some ⟨none, rc, none⟩)).idx)
    (hcoins : st_next.2.coins = (hop2Commit st.2 .B (some ⟨none, rc, none⟩)).coins)
    (hmade : st_next.2.made = (hop2Commit st.2 .B (some ⟨none, rc, none⟩)).made)
    (hlazy : ∀ t Q, t % 2 = 1 → st_next.2.lazy.lookup (t, Q) = st.2.lazy.lookup (t, Q))
    (htbl_lt : k_A < 4 → tbl_next = tbl)
    (htbl_fresh : tbl_next.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none) :
    Hop2LastActiveAt P Dh s k_A st_next tbl_next :=
  hop2LastActiveAt_of_B h hbad hstA hpB
    (by rw [hidx]; simp [hop2Commit]) (by rw [hcoins]; simp [hop2Commit])
    hlazy htbl_lt htbl_fresh
    (fun t ht Q => by rw [hmade]; exact h.made_gt t ht Q)
    (fun Q ck hck => by rw [hmade] at hck; exact h.made_odd Q ck hck)
    (.offChain (by rw [hidx]; simp [hop2Commit]))

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_B_atNext {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (hklt : k_A < 4) (rc ckS : BitVec 256) (Q' : Pt)
    (hQ'_eq : Q' = Dh.dh (st.2.coins .A) (Dh.dh rc Dh.base))
    (hQ'_ne : Q' ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))
    (hmade_odd_none : ∀ Q, st.2.made.lookup (2 * k_A + 1, Q) = none) (hbad : st_next.2.bad = false)
    (hstA : st_next.1.st .A = st.1.st .A) (hpB : (st_next.1.st .B).party = .B)
    (hidx : st_next.2.idx =
      (hop2Commit st.2 .B (some ⟨some (2 * k_A + 2), rc, some ((2 * k_A + 1, Q'), ckS)⟩)).idx)
    (hcoins : st_next.2.coins =
      (hop2Commit st.2 .B (some ⟨some (2 * k_A + 2), rc, some ((2 * k_A + 1, Q'), ckS)⟩)).coins)
    (hmade : st_next.2.made =
      (hop2Commit st.2 .B (some ⟨some (2 * k_A + 2), rc, some ((2 * k_A + 1, Q'), ckS)⟩)).made)
    (hlazy : ∀ t Q, t % 2 = 1 → st_next.2.lazy.lookup (t, Q) = st.2.lazy.lookup (t, Q)) :
    Hop2LastActiveAt P Dh s k_A st_next tbl :=
  have hmem_odd : ∀ Q ck, st_next.2.made.lookup (2 * k_A + 1, Q) = some ck → Q = Q' := fun Q ck hck => by
    rw [hmade] at hck; dsimp [hop2Commit] at hck
    by_contra hQ
    rw [lookup_cons_ne (fun heq => hQ (Prod.mk.inj heq).2), hmade_odd_none] at hck; cases hck
  hop2LastActiveAt_of_B h hbad hstA hpB
    (by rw [hidx]; simp [hop2Commit]) (by rw [hcoins]; simp [hop2Commit])
    hlazy (fun _ => rfl) h.tbl_fresh
    (fun t ht Q => by
      rw [hmade]; dsimp [hop2Commit]
      rw [lookup_cons_ne (fun heq => by rcases Prod.mk.inj heq with ⟨rfl, _⟩; omega)]; exact h.made_gt t ht Q)
    (fun Q ck hck => by rw [hmem_odd Q ck hck]; exact hQ'_ne)
    (.atNext hklt (by rw [hidx]; simp [hop2Commit]) fun Q ck hck => by
      rw [hcoins]; simp only [hop2Commit, Function.update_of_ne (show Party.A ≠ Party.B by decide),
        Function.update_self, hmem_odd Q ck hck]; exact hQ'_eq)

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2BobState_even_idx {k_A : ℕ} {aux : Hop2Aux Pt}
    (hkA : k_A ≤ 4) (h : Hop2BobState Dh k_A aux) :
    aux.idx .B = none ∨ ∃ t, aux.idx .B = some t ∧ t % 2 = 0 ∧ t ≤ 8 := by
  rcases h with ⟨h1⟩ | ⟨h1, _, _⟩ | ⟨hk, h1, _⟩
  · exact .inl h1
  · exact .inr ⟨2 * k_A, h1, by omega, by omega⟩
  · exact .inr ⟨2 * k_A + 2, h1, by omega, by omega⟩

omit [SampleableType Pt] in
private theorem hop2Recv_B_support_active (r : Ratchet.RootKey) (c_chall : BitVec 256)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (k_A : ℕ) (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256))
    (hact : Hop2LastActiveAt P Dh s k_A st tbl) (c : Bytes) (rc : BitVec 256)
    (hrc : Dh.dh (st.2.coins .A) (Dh.dh rc Dh.base) ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .B c (st.1.st .B) post)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .B) c rc).run st)).run tbl)) :
    Hop2LastActiveAt P Dh s k_A (post z.1.1 z.1.2).2 z.2 := by
  have hbadB := hop2BadAt_eq_false_of_party_B P s (st.1.st .B) c hact.party_B
  have hret_none : z = ((none, st), tbl) → Hop2LastActiveAt P Dh s k_A (post z.1.1 z.1.2).2 z.2 := by
    intro h; subst h; rw [hpost.on_none]; exact hact
  have hrec_direct : z = (((((sessionSchemeU P ℓ).receive (st.1.st .B) c rc).map (·, none)), st), tbl) →
      Hop2LastActiveAt P Dh s k_A (post z.1.1 z.1.2).2 z.2 := by
    intro hzeq; subst hzeq; dsimp only []
    cases hrec_u : (sessionSchemeU P ℓ).receive (st.1.st .B) c rc with
    | none => dsimp only [Option.map]; rw [hpost.on_none]; exact hact
    | some val =>
      rcases val with ⟨st', t', i', m'⟩; dsimp only [Option.map]
      have hp := hpost.on_some st' t' i' m' none st
      have hbad_n : (post (some ((st', t', i', m'), none)) st).2.2.bad = false := by
        rw [hp.1, hact.bad_false, hbadB]; rfl
      have hpe := (sessionSchemeU_receive_party_epochs P (st.1.st .B) c rc st' t' i' m' hrec_u).1.trans hact.party_B
      rcases hp.2.2 with ⟨hst_eq, hidx_eq, hcoins_eq, hmade_eq⟩ | ⟨hst_upd, hidx_eq, hcoins_eq, hmade_eq⟩
      · exact hop2LastActiveAt_of_B_noop hact hbad_n (congrFun hst_eq .A)
          ((congrArg GhostState.party (congrFun hst_eq .B)).trans hact.party_B)
          hidx_eq hcoins_eq hmade_eq (fun _ _ _ => congrArg (List.lookup _) hp.2.1) (fun _ => rfl) hact.tbl_fresh
      · exact hop2LastActiveAt_of_B_noop hact hbad_n (by rw [hst_upd, Function.update_of_ne (by decide)])
          (by rw [hst_upd, Function.update_self]; exact hpe)
          hidx_eq hcoins_eq hmade_eq (fun _ _ _ => congrArg (List.lookup _) hp.2.1) (fun _ => rfl) hact.tbl_fresh
  unfold hop2Recv at hz
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rw [htry] at hz; exact hret_none (mem_support_lazy_pure hz)
  | ok msg =>
    rw [htry] at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind, hact.party_B] at hz
    cases hidxB : st.2.idx .B with
    | none => rw [hidxB] at hz; exact hrec_direct (mem_support_lazy_pure hz)
    | some t =>
      rw [hidxB] at hz; dsimp only [] at hz; split_ifs at hz with hfind
      · unfold hop2DH at hz
        cases hdec : decT msg.senderRatchetKey with
        | none => rw [hdec] at hz; exact hret_none (mem_support_lazy_pure hz)
        | some T =>
          rw [hdec] at hz; dsimp only [] at hz
          by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
          · simp only [hT, ↓reduceIte] at hz; exact hret_none (mem_support_lazy_pure hz)
          · simp only [hT, ↓reduceIte] at hz
            cases hsc : (st.1.st .B).session.senderChain with
            | none => rw [hsc] at hz; exact hret_none (mem_support_lazy_pure hz)
            | some sc =>
              rw [hsc] at hz; simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hz
              rcases hz with ⟨⟨⟨r1, st1⟩, tbl1⟩, hz1, hz2⟩
              have heven_t : some t = none ∨ ∃ t', some t = some t' ∧ t' % 2 = 0 ∧ t' ≤ 8 := by
                have := hop2BobState_even_idx hact.hkA hact.bob_state; rwa [hidxB] at this
              rcases hop2RecvHalf_even_support P r c_chall (some t) (st.1.st .B).session.rootKey
                msg.senderRatchetKey sc.ratchetKey.privateKey (Dh.dh (st.2.coins .B) T) st tbl heven_t _ hz1
                with ⟨hst1, hbad1, hidx1, hcoins1, hmade1, hlazy1, htbl1, hr1⟩
              rw [htbl1] at hz2
              have hnoop1 : ∀ tbl_m, (k_A < 4 → tbl_m = tbl) →
                  tbl_m.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none →
                  Hop2LastActiveAt P Dh s k_A (post none st1).2 tbl_m := fun tbl_m hlt hfr => by
                rw [hpost.on_none]
                exact hop2LastActiveAt_of_B_noop hact (hbad1.trans hact.bad_false)
                  (congrFun (congrArg SM.GameState.st hst1) .A) (hst1 ▸ hact.party_B)
                  hidx1 hcoins1 hmade1 hlazy1 hlt hfr
              cases r1 with
              | none => rcases mem_support_lazy_pure hz2 with rfl; exact hnoop1 tbl (fun _ => rfl) hact.tbl_fresh
              | some p1 =>
                rcases p1 with ⟨idx1, rkM, ckR⟩
                simp only [stateT_lift_run_hop2, StateT.run_bind, bind_assoc, pure_bind,
                  simulateQ_bind, MonadAttach.mem_support_bind] at hz2
                rcases hz2 with ⟨⟨r2, tbl_mid⟩, hz_send, hz3⟩
                have hs := hop2SendHalf_support r c_chall idx1 rkM msg.senderRatchetKey
                  (KeyPair.generate P.C rc).privateKey (Dh.dh rc T) tbl (r2, tbl_mid) hz_send
                have hStepB : ∀ (htbl_lt : k_A < 4 → tbl_mid = tbl)
                    (htbl_fr : tbl_mid.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none)
                    (hAccept : ∀ idx2 rk2 ckS pend, r2 = some (idx2, rk2, ckS, pend) →
                      ∀ (st' : GhostState Bytes) (st_next : Hop2State Pt ℓ),
                        st'.party = .B → st_next.2.bad = false →
                        st_next.1.st = Function.update st1.1.st .B st' →
                        st_next.2.idx = (hop2Commit st1.2 .B (some ⟨idx2, rc, pend⟩)).idx →
                        st_next.2.coins = (hop2Commit st1.2 .B (some ⟨idx2, rc, pend⟩)).coins →
                        st_next.2.made = (hop2Commit st1.2 .B (some ⟨idx2, rc, pend⟩)).made →
                        st_next.2.lazy = st1.2.lazy →
                        Hop2LastActiveAt P Dh s k_A st_next tbl_mid),
                    Hop2LastActiveAt P Dh s k_A (post z.1.1 z.1.2).2 z.2 := by
                  intro htbl_lt htbl_fr hAccept
                  cases r2 with
                  | none => rcases mem_support_lazy_pure hz3 with rfl; exact hnoop1 tbl_mid htbl_lt htbl_fr
                  | some p2 =>
                    rcases p2 with ⟨idx2, rk2, ckS, pend⟩; dsimp only [] at hz3
                    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr
                      (P.expectedAddrs (st.1.st .B).party) msg .whisper rc _ with ⟨r_tr, s_out⟩
                    rw [htr] at hz3
                    cases r_tr with
                    | error _ => rcases mem_support_lazy_pure hz3 with rfl; exact hnoop1 tbl_mid htbl_lt htbl_fr
                    | ok m_plain =>
                      rcases mem_support_lazy_pure hz3 with rfl; dsimp only []
                      set st' : GhostState Bytes :=
                        { (st.1.st .B) with
                          session := s_out, epoch := (st.1.st .B).epoch + 1
                          chainEpochs := ((st.1.st .B).chainEpochs ++ [(st.1.st .B).epoch + 1]).drop
                            (((st.1.st .B).chainEpochs.length + 1) - s_out.receiverChains.length) }
                      have hp := hpost.on_some st' ((st.1.st .B).epoch + 1) (msg.counter.toNat + 1)
                        (padOrTruncatePlain ℓ m_plain) (some ⟨idx2, rc, pend⟩) st1
                      have hbad_n : (post (some ((st', (st.1.st .B).epoch + 1,
                          msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
                          some ⟨idx2, rc, pend⟩)) st1).2.2.bad = false := by
                        rw [hp.1, hbad1, hact.bad_false, hbadB]; rfl
                      rcases hp.2.2 with ⟨hst_eq, hidx_eq, hcoins_eq, hmade_eq⟩ |
                        ⟨hst_upd, hidx_eq, hcoins_eq, hmade_eq⟩
                      · exact hop2LastActiveAt_of_B_noop hact hbad_n
                          ((congrFun hst_eq .A).trans (congrFun (congrArg SM.GameState.st hst1) .A))
                          ((congrArg GhostState.party (congrFun hst_eq .B)).trans (hst1 ▸ hact.party_B))
                          (hidx_eq.trans hidx1) (hcoins_eq.trans hcoins1) (hmade_eq.trans hmade1)
                          (fun t0 Q0 h0 => (congrArg (List.lookup (t0, Q0)) hp.2.1).trans (hlazy1 t0 Q0 h0))
                          htbl_lt htbl_fr
                      · exact hAccept idx2 rk2 ckS pend rfl st' _ hact.party_B hbad_n hst_upd
                          hidx_eq hcoins_eq hmade_eq hp.2.1
                have hoffChain : ∀ (htbl_lt : k_A < 4 → tbl_mid = tbl)
                    (htbl_fr : tbl_mid.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none)
                    (hs_some : ∀ idx2 rk2 ckS pend, r2 = some (idx2, rk2, ckS, pend) → idx2 = none ∧ pend = none),
                    Hop2LastActiveAt P Dh s k_A (post z.1.1 z.1.2).2 z.2 :=
                  fun htbl_lt htbl_fr hs_some => hStepB htbl_lt htbl_fr fun idx2 rk2 ckS pend hr2 st' st_next hpB hbad_n hst_u hidx_e hcoins_e hmade_e hlazy_e => by
                    rcases hs_some idx2 rk2 ckS pend hr2 with ⟨rfl, rfl⟩
                    exact hop2LastActiveAt_of_B_offChain hact rc hbad_n
                      (by rw [hst_u, Function.update_of_ne (by decide), hst1])
                      (by rw [hst_u, Function.update_self]; exact hpB)
                      (by rw [hidx_e]; dsimp [hop2Commit]; rw [hidx1])
                      (by rw [hcoins_e]; dsimp [hop2Commit]; rw [hcoins1])
                      (by rw [hmade_e]; dsimp [hop2Commit]; rw [hmade1])
                      (fun t0 Q0 h0 => (congrArg (List.lookup (t0, Q0)) hlazy_e).trans (hlazy1 t0 Q0 h0))
                      htbl_lt htbl_fr
                rcases hr1 idx1 rkM ckR rfl with rfl | ⟨t', ht_eq, hmade_t, rfl⟩
                · rcases hs.1 rfl with ⟨htbl_mid, hs_some⟩; dsimp only [] at htbl_mid
                  exact hoffChain (fun _ => htbl_mid) (htbl_mid ▸ hact.tbl_fresh) hs_some
                · injection ht_eq with hteq; subst hteq
                  rcases hact.bob_state with ⟨hb_none⟩ | ⟨hb_even, hmade_odd_none, hmade_even⟩ |
                    ⟨_, hb_next, _⟩
                  · rw [hidxB] at hb_none; cases hb_none
                  · rw [hidxB] at hb_even; injection hb_even with hbeven; subst hbeven
                    have hQ'_eq := dh_eq_of_hker hDh hker (st.2.coins .B) rc (st.2.coins .A) T
                      (hmade_even _ ckR hmade_t)
                    have hQ'_ne : Dh.dh rc T ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base) := hQ'_eq ▸ hrc
                    by_cases hklt : k_A < 4
                    · rcases hs.2.1 (2 * k_A + 1) rfl (by omega) with ⟨htbl_mid, hs_some⟩
                      dsimp only [] at htbl_mid
                      exact hStepB (fun _ => htbl_mid) (htbl_mid ▸ hact.tbl_fresh)
                        fun idx2 rk2 ckS pend hr2 st' st_next hpB hbad_n hst_u hidx_e hcoins_e hmade_e hlazy_e => by
                          rcases hs_some idx2 rk2 ckS pend hr2 with ⟨rfl, ck', rfl⟩; rw [htbl_mid]
                          exact hop2LastActiveAt_of_B_atNext hact hklt rc ck' (Dh.dh rc T) hQ'_eq
                            hQ'_ne hmade_odd_none hbad_n
                            (by rw [hst_u, Function.update_of_ne (by decide), hst1])
                            (by rw [hst_u, Function.update_self]; exact hpB)
                            (by rw [hidx_e]; dsimp [hop2Commit]; rw [hidx1])
                            (by rw [hcoins_e]; dsimp [hop2Commit]; rw [hcoins1])
                            (by rw [hmade_e]; dsimp [hop2Commit]; rw [hmade1])
                            (fun t0 Q0 h0 => (congrArg (List.lookup (t0, Q0)) hlazy_e).trans (hlazy1 t0 Q0 h0))
                    · rcases hs.2.2 (2 * k_A + 1) rfl (by have := hact.hkA; omega) with ⟨htbl_mid, hs_some⟩
                      exact hoffChain (fun hlt => (hklt hlt).elim) (htbl_mid _ hQ'_ne hact.tbl_fresh) hs_some
                  · rw [hidxB] at hb_next; injection hb_next with hbnext; subst hbnext
                    rw [hact.made_gt (2 * k_A + 2) (le_refl _) (Dh.dh (st.2.coins .B) T)] at hmade_t
                    cases hmade_t
      · exact hrec_direct (mem_support_lazy_pure hz)

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_A_noop {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl tbl_next : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (hbad : st_next.2.bad = false)
    (hst : st_next.1.st = st.1.st) (hidx : st_next.2.idx = st.2.idx)
    (hcoins : st_next.2.coins = st.2.coins) (hmade : st_next.2.made = st.2.made)
    (hlazy : st_next.2.lazy = st.2.lazy) (htbl_lt : k_A < 4 → tbl_next = tbl)
    (htbl_fresh : tbl_next.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none) :
    Hop2LastActiveAt P Dh s k_A st_next tbl_next :=
  hop2LastActiveAt_of_B_noop h hbad (congrFun hst .A)
    ((congrArg GhostState.party (congrFun hst .B)).trans h.party_B)
    hidx hcoins hmade (fun _ _ _ => congrArg (List.lookup _) hlazy) htbl_lt htbl_fresh

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_A_existing {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (st' : GhostState Bytes) (hbad : st_next.2.bad = false)
    (hst : st_next.1.st = Function.update st.1.st .A st') (hpA : st'.party = .A)
    (hremA : st'.session.remoteIdentity = (st.1.st .A).session.remoteIdentity)
    (hlocA : st'.session.localIdentity = (st.1.st .A).session.localIdentity)
    (hlenA : st'.session.receiverChains.length = (st.1.st .A).session.receiverChains.length)
    (hepA : st'.chainEpochs = (st.1.st .A).chainEpochs)
    (hnoA : NoKeyInChains (KeyPair.generate P.C s).publicKey st'.session.receiverChains)
    (hidx : st_next.2.idx = st.2.idx) (hcoins : st_next.2.coins = st.2.coins)
    (hmade : st_next.2.made = st.2.made) (hlazy : st_next.2.lazy = st.2.lazy) :
    Hop2LastActiveAt P Dh s k_A st_next tbl where
  hkA := h.hkA
  bad_false := hbad
  party_A := by rw [hst, Function.update_self]; exact hpA
  party_B := by rw [hst, Function.update_of_ne (by decide)]; exact h.party_B
  rem_A := by rw [hst, Function.update_self, hremA]; exact h.rem_A
  loc_A := by rw [hst, Function.update_self, hlocA]; exact h.loc_A
  chains_len_A := by rw [hst, Function.update_self, hlenA]; exact h.chains_len_A
  epochs_len_A := by rw [hst, Function.update_self, hepA]; exact h.epochs_len_A
  pos_tail_A := by rw [hst, Function.update_self, hepA]; exact h.pos_tail_A
  no_spk_A := by rw [hst, Function.update_self]; exact hnoA
  idx_A := (congrFun hidx .A).trans h.idx_A
  lazy_odd := fun t Q hodd => hlazy ▸ h.lazy_odd t Q hodd
  tbl_empty_lt := h.tbl_empty_lt
  tbl_fresh := by rw [congrFun hcoins .A]; exact h.tbl_fresh
  made_gt := fun t ht Q => hmade ▸ h.made_gt t ht Q
  made_odd := fun Q ck hck => by rw [congrFun hcoins .A]; exact h.made_odd Q ck (hmade ▸ hck)
  bob_state := h.bob_state.of_eq (congrFun hidx .B) hmade hcoins

omit [Zero Pt] [SampleableType Pt] in
private theorem hop2LastActiveAt_of_A_step_lt {k_A : ℕ} {st st_next : Hop2State Pt ℓ}
    {tbl : List (Pt × BitVec 256)}
    (h : Hop2LastActiveAt P Dh s k_A st tbl) (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (hklt : k_A < 4) (T : Pt) (ckR rc ckS : BitVec 256)
    (hmade_t : st.2.made.lookup (2 * k_A + 1, Dh.dh (st.2.coins .A) T) = some ckR)
    (st' : GhostState Bytes) (hbad : st_next.2.bad = false)
    (hst : st_next.1.st = Function.update st.1.st .A st') (hpA : st'.party = .A)
    (hremA : st'.session.remoteIdentity = (st.1.st .A).session.remoteIdentity)
    (hlocA : st'.session.localIdentity = (st.1.st .A).session.localIdentity)
    (hlenA : st'.session.receiverChains.length = (k_A + 1) + 1)
    (hep_lenA : st'.chainEpochs.length = (k_A + 1) + 1)
    (hpos_tailA : ∀ e ∈ st'.chainEpochs.tail, 0 < e)
    (hnoA : NoKeyInChains (KeyPair.generate P.C s).publicKey st'.session.receiverChains)
    (hidx : st_next.2.idx =
      (hop2Commit st.2 .A (some ⟨some (2 * k_A + 3), rc, some ((2 * k_A + 2, Dh.dh rc T), ckS)⟩)).idx)
    (hcoins : st_next.2.coins =
      (hop2Commit st.2 .A (some ⟨some (2 * k_A + 3), rc, some ((2 * k_A + 2, Dh.dh rc T), ckS)⟩)).coins)
    (hmade : st_next.2.made =
      (hop2Commit st.2 .A (some ⟨some (2 * k_A + 3), rc, some ((2 * k_A + 2, Dh.dh rc T), ckS)⟩)).made)
    (hlazy : st_next.2.lazy = st.2.lazy) :
    Hop2LastActiveAt P Dh s (k_A + 1) st_next tbl :=
  have hmade_gt' : ∀ t ≥ 2 * (k_A + 1) + 1, ∀ Q, st_next.2.made.lookup (t, Q) = none := fun t ht Q => by
    rw [hmade]; dsimp [hop2Commit]
    rw [lookup_cons_ne (fun heq => by rcases Prod.mk.inj heq with ⟨rfl, _⟩; omega)]
    exact h.made_gt t (by omega) Q
  { hkA := by omega
    bad_false := hbad
    party_A := by rw [hst, Function.update_self]; exact hpA
    party_B := by rw [hst, Function.update_of_ne (by decide)]; exact h.party_B
    rem_A := by rw [hst, Function.update_self, hremA]; exact h.rem_A
    loc_A := by rw [hst, Function.update_self, hlocA]; exact h.loc_A
    chains_len_A := by rw [hst, Function.update_self]; exact hlenA
    epochs_len_A := by rw [hst, Function.update_self]; exact hep_lenA
    pos_tail_A := by rw [hst, Function.update_self]; exact hpos_tailA
    no_spk_A := by rw [hst, Function.update_self]; exact hnoA
    idx_A := by rw [hidx]; simp [hop2Commit]; omega
    lazy_odd := fun t Q hodd => hlazy ▸ h.lazy_odd t Q hodd
    tbl_empty_lt := fun _ => h.tbl_empty_lt hklt
    tbl_fresh := by rw [h.tbl_empty_lt hklt]; rfl
    made_gt := fun t ht Q => hmade_gt' t (by omega) Q
    made_odd := fun Q ck hck => by rw [hmade_gt' _ (le_refl _) Q] at hck; cases hck
    bob_state := by
      rcases h.bob_state with ⟨hb_none⟩ | ⟨_, hmade_odd_none, _⟩ | ⟨_, hb_next, hmade_odd_eq⟩
      · exact .offChain (by rw [hidx]; simp [hop2Commit, hb_none])
      · rw [hmade_odd_none (Dh.dh (st.2.coins .A) T)] at hmade_t; cases hmade_t
      · refine .atEven (by rw [hidx]; simp [hop2Commit, hb_next]; omega)
          (hmade_gt' _ (le_refl _)) fun Q ck hck => ?_
        rw [hcoins]; simp only [hop2Commit, Function.update_of_ne (show Party.B ≠ Party.A by decide),
          Function.update_self]
        rw [hmade] at hck; dsimp [hop2Commit] at hck
        have hQ'_eq := dh_eq_of_hker hDh hker (st.2.coins .A) rc (st.2.coins .B) T
          (hmade_odd_eq _ ckR hmade_t)
        by_cases hQ : Q = Dh.dh rc T
        · exact hQ.trans hQ'_eq
        · rw [lookup_cons_ne (fun heq => hQ (Prod.mk.inj heq).2),
            h.made_gt (2 * (k_A + 1)) (by omega) Q] at hck; cases hck }

private theorem hop2OffChainOut_step_four_inv
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (st : Hop2State Pt ℓ) (tbl tbl2 : List (Pt × BitVec 256))
    (hact : Hop2LastActiveAt P Dh s 4 st tbl)
    (c : Bytes) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (rc u : BitVec 256)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : ((st.1.st .A).session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (henc : encT T = msg.senderRatchetKey)
    (hQA : Dh.dh (st.2.coins .A) T ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))
    (htbl2 : tbl2.lookup (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) = none)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .A c (st.1.st .A) post) :
    Hop2LastInv P Dh s
      (withLazy st.2.lazy (post (hop2OffChainOut P ℓ (st.1.st .A) msg sc rc u) st).2) tbl2 := by
  have hne_spk := senderRatchetKey_ne_spk_of_dh_ne hX hdec (st.2.coins .A) T msg.senderRatchetKey henc hQA
  have hbadA := hop2BadAt_eq_false_of_senderRatchetKey_ne P s (st.1.st .A) c msg htry hne_spk
  have hnone : Hop2LastInv P Dh s (withLazy st.2.lazy (post none st).2) tbl2 := by
    rw [hpost.on_none, withLazy_self]
    exact .inr ⟨4, hop2LastActiveAt_of_A_noop hact hact.bad_false rfl rfl rfl rfl rfl (by omega) htbl2⟩
  dsimp only [hop2OffChainOut]
  cases hcc : rootCreateChain P.C (Ratchet.rootExpand P.C.F (keyToBytes32 u)).1
    msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
  | error _ => exact hnone
  | ok p2 =>
    rcases p2 with ⟨rk2, ck2⟩; dsimp only []
    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr
      (P.expectedAddrs (st.1.st .A).party) msg .whisper rc _ with ⟨r_tr, s_out⟩
    cases r_tr with
    | error _ => exact hnone
    | ok m_plain =>
      dsimp only []
      set st' : GhostState Bytes :=
        { (st.1.st .A) with
          session := s_out, epoch := (st.1.st .A).epoch + 1
          chainEpochs := ((st.1.st .A).chainEpochs ++ [(st.1.st .A).epoch + 1]).drop
            (((st.1.st .A).chainEpochs.length + 1) - s_out.receiverChains.length) }
      have hp := hpost.on_some st' ((st.1.st .A).epoch + 1) (msg.counter.toNat + 1)
        (padOrTruncatePlain ℓ m_plain) (some ⟨none, rc, none⟩) st
      have hbad_n : (withLazy st.2.lazy (post (some ((st', (st.1.st .A).epoch + 1,
          msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain), some ⟨none, rc, none⟩)) st).2).2.bad = false := by
        change (post _ st).2.2.bad = false; rw [hp.1, hact.bad_false, hbadA]; rfl
      rcases hp.2.2 with ⟨hst_eq, hidx_eq, hcoins_eq, hmade_eq⟩ | ⟨hst_upd, _, _, _⟩
      · exact .inr ⟨4, hop2LastActiveAt_of_A_noop hact hbad_n hst_eq hidx_eq hcoins_eq hmade_eq rfl (by omega) htbl2⟩
      · have hstep_pr := tryDecryptFromRecord_stepped_props P (st.1.st .A) msg rc
          (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1) rk2
          (Ratchet.rootExpand P.C.F (keyToBytes32 u)).2 (some ⟨KeyPair.generate P.C rc, ⟨ck2.key, 0⟩⟩)
          m_plain s_out (Option.isNone_iff_eq_none.mp hfind) htr
        have hlen5 : s_out.receiverChains.length = 5 :=
          hstep_pr.2.2.1.trans (evictReceiverChains_append_length_four _ _ hact.chains_len_A)
        exact .inl ⟨hbad_n,
          by dsimp only [withLazy]; rw [hst_upd, Function.update_self]; exact hact.party_A,
          by dsimp only [withLazy]; rw [hst_upd, Function.update_of_ne (by decide)]; exact hact.party_B,
          by dsimp only [withLazy]; rw [hst_upd, Function.update_self]; dsimp only [st']; rw [hlen5]
             exact chainEpochs_step_four _ _ hact.epochs_len_A hact.pos_tail_A (by omega)⟩

private theorem sessionSchemeU_receive_existing_props (stA : GhostState Bytes) (c : Bytes)
    (rc : BitVec 256) (msg : SignalMessage) (k : PublicKey) (st' : GhostState Bytes)
    (t' i' : ℕ) (m' : CBC.Plain ℓ) (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (stA.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = false)
    (hepochs : stA.chainEpochs.length = stA.session.receiverChains.length)
    (hno : NoKeyInChains k stA.session.receiverChains)
    (hrec : (sessionSchemeU P ℓ).receive stA c rc = some (st', t', i', m')) :
    st'.party = stA.party ∧ st'.session.remoteIdentity = stA.session.remoteIdentity ∧
    st'.session.localIdentity = stA.session.localIdentity ∧
    st'.session.receiverChains.length = stA.session.receiverChains.length ∧
    st'.chainEpochs = stA.chainEpochs ∧ NoKeyInChains k st'.session.receiverChains := by
  unfold sessionSchemeU Params.receive at hrec; simp only [Option.map_eq_some_iff] at hrec
  rcases hrec with ⟨⟨g1, t1, i1, m1⟩, hy, htuple⟩; rcases Prod.mk.inj htuple with ⟨rfl, _⟩
  rw [htry] at hy; dsimp only [] at hy
  rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs stA.party)
    msg .whisper rc stA.session with ⟨r_tr, s_out⟩
  rw [htr] at hy
  cases r_tr with
  | error _ => cases hy
  | ok m_plain =>
    dsimp only [] at hy; injection hy with hy'; rcases Prod.mk.inj hy' with ⟨rfl, _⟩
    cases hf : stA.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with
    | none => rw [hf] at hfind; cases hfind
    | some idx =>
      have hex := tryDecryptFromRecord_existing_props P stA msg rc idx m_plain s_out hf htr
      exact ⟨rfl, hex.1, hex.2.1, hex.2.2.1, by simp [hepochs, hex.2.2.1], hex.2.2.2 k hno⟩

private theorem hop2Recv_A_none_step_lt
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (r : Ratchet.RootKey) (c_chall : BitVec 256) (k_A : ℕ) (st : Hop2State Pt ℓ)
    (tbl : List (Pt × BitVec 256)) (hact : Hop2LastActiveAt P Dh s k_A st tbl)
    (c : Bytes) (rc : BitVec 256) (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : ((st.1.st .A).session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdecT : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (henc : encT T = msg.senderRatchetKey) (hsc : (st.1.st .A).session.senderChain = some sc)
    (hklt : k_A < 4) (hQ0 : Dh.dh (st.2.coins .A) T ≠ 0)
    (hkey : hop2LazyKey P Dh encT decT (hop2HybLast r c_chall) (st.1.st .A) c st = none)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .A c (st.1.st .A) post)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2DH P Dh encT decT (hop2HybLast r c_chall) (some (2 * k_A + 1)) (st.2.coins .A)
        (st.1.st .A) msg rc).run (withLazy [] st))).run tbl)) :
    Hop2LastInv P Dh s (withLazy st.2.lazy (post z.1.1 st).2) z.2 := by
  unfold hop2DH at hz; rw [hdecT] at hz; simp only [hT, ↓reduceIte, hsc] at hz
  have htle : 2 * k_A + 1 ≤ (hop2HybLast (Pt := Pt) r c_chall).k := by change 2 * k_A + 1 ≤ 8; omega
  have hmade_some : ∃ ckR, st.2.made.lookup (2 * k_A + 1, Dh.dh (st.2.coins .A) T) = some ckR := by
    unfold hop2LazyKey at hkey
    simp only [htry, hact.party_A, hact.idx_A, hfind, hdecT, hT, hsc, hQ0, htle, ↓reduceIte] at hkey
    cases hm : st.2.made.lookup (2 * k_A + 1, Dh.dh (st.2.coins .A) T) with
    | none => rw [hm] at hkey; cases hkey
    | some ckR => exact ⟨ckR, rfl⟩
  rcases hmade_some with ⟨ckR, hmade_t⟩
  have hmade_wl : (withLazy [] st).2.made.lookup (2 * k_A + 1, Dh.dh (st.2.coins .A) T) = some ckR := hmade_t
  unfold hop2RecvHalf at hz
  simp only [hQ0, ↓reduceIte, htle, StateT.run_bind, StateT.run_get, pure_bind, hmade_wl,
    StateT.run_pure, stateT_lift_run_hop2, bind_assoc, simulateQ_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨⟨r2, tbl_out⟩, hz2, hz3⟩
  have hs := hop2SendHalf_support (P := P) r c_chall (some (2 * k_A + 1 + 1)) 0
    msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey (Dh.dh rc T) tbl (r2, tbl_out) hz2
  have hne_spk := senderRatchetKey_ne_spk_of_dh_ne hX hdec (st.2.coins .A) T msg.senderRatchetKey henc
    (hact.made_odd _ ckR hmade_t)
  have hbadA := hop2BadAt_eq_false_of_senderRatchetKey_ne P s (st.1.st .A) c msg htry hne_spk
  rcases hs.2.1 (2 * k_A + 1 + 1) rfl (by omega) with ⟨htbl_out, hs_some⟩; subst htbl_out
  cases r2 with
  | none =>
    rcases mem_support_lazy_pure hz3 with rfl; dsimp only []; rw [hpost.on_none, withLazy_self]; exact .inr ⟨k_A, hact⟩
  | some p2 =>
    rcases p2 with ⟨idx2, rk2, ckS, pend⟩; rcases hs_some idx2 rk2 ckS pend rfl with ⟨rfl, ck', rfl⟩
    dsimp only [] at hz3
    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr
      (P.expectedAddrs (st.1.st .A).party) msg .whisper rc _ with ⟨r_tr, s_out⟩
    rw [htr] at hz3
    cases r_tr with
    | error _ =>
      rcases mem_support_lazy_pure hz3 with rfl; dsimp only []; rw [hpost.on_none, withLazy_self]; exact .inr ⟨k_A, hact⟩
    | ok m_plain =>
      rcases mem_support_lazy_pure hz3 with rfl; dsimp only []
      set st' : GhostState Bytes :=
        { (st.1.st .A) with
          session := s_out, epoch := (st.1.st .A).epoch + 1
          chainEpochs := ((st.1.st .A).chainEpochs ++ [(st.1.st .A).epoch + 1]).drop
            (((st.1.st .A).chainEpochs.length + 1) - s_out.receiverChains.length) }
      set u_comm : Option (Hop2Upd Pt) :=
        some ⟨some (2 * k_A + 1 + 1 + 1), rc, some ((2 * k_A + 1 + 1, Dh.dh rc T), ck')⟩
      have hp := hpost.on_some st' ((st.1.st .A).epoch + 1) (msg.counter.toNat + 1)
        (padOrTruncatePlain ℓ m_plain) u_comm st
      have hbad_n : (withLazy st.2.lazy (post (some ((st', (st.1.st .A).epoch + 1,
          msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain), u_comm)) st).2).2.bad = false := by
        change (post _ st).2.2.bad = false; rw [hp.1, hact.bad_false, hbadA]; rfl
      rcases hp.2.2 with ⟨hst_eq, hidx_eq, hcoins_eq, hmade_eq⟩ | ⟨hst_upd, hidx_eq, hcoins_eq, hmade_eq⟩
      · exact .inr ⟨k_A, hop2LastActiveAt_of_A_noop hact hbad_n hst_eq hidx_eq
          hcoins_eq hmade_eq rfl (fun _ => rfl) hact.tbl_fresh⟩
      · have hstep_pr := tryDecryptFromRecord_stepped_props P (st.1.st .A) msg rc
          (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1) rk2 ckR
          (some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩) m_plain s_out
          (Option.isNone_iff_eq_none.mp hfind) htr
        have hlen_succ : s_out.receiverChains.length = (k_A + 1) + 1 :=
          hstep_pr.2.2.1.trans (evictReceiverChains_append_length_lt _ _ k_A hact.chains_len_A hklt)
        have hep_props : st'.chainEpochs.length = (k_A + 1) + 1 ∧ ∀ e ∈ st'.chainEpochs.tail, 0 < e := by
          dsimp only [st']; rw [hlen_succ]
          exact chainEpochs_step_lt _ _ k_A hact.epochs_len_A hact.pos_tail_A (by omega)
        exact .inr ⟨k_A + 1, hop2LastActiveAt_of_A_step_lt hact hDh hker hklt T ckR rc ck'
          hmade_t st' hbad_n hst_upd hact.party_A hstep_pr.1 hstep_pr.2.1
          hlen_succ hep_props.1 hep_props.2 (hstep_pr.2.2.2 _ hact.no_spk_A hne_spk)
          hidx_eq hcoins_eq hmade_eq rfl⟩

private theorem hop2Recv_A_none_support_inv
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (r : Ratchet.RootKey) (c_chall : BitVec 256) (k_A : ℕ) (st : Hop2State Pt ℓ)
    (tbl : List (Pt × BitVec 256)) (hact : Hop2LastActiveAt P Dh s k_A st tbl)
    (c : Bytes) (rc : BitVec 256)
    (hkey : hop2LazyKey P Dh encT decT (hop2HybLast r c_chall) (st.1.st .A) c st = none)
    (hnot_four_spk : ¬ (k_A = 4 ∧ ∃ msg T sc,
      SignalMessage.tryFrom P.codec c = .ok msg ∧
      ((st.1.st .A).session.receiverChains.findIdx?
        (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
      decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
      (st.1.st .A).session.senderChain = some sc ∧
      Dh.dh (st.2.coins .A) T = Dh.dh (st.2.coins .A) (Dh.dh s Dh.base) ∧
      Dh.dh (st.2.coins .A) T ≠ 0))
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .A c (st.1.st .A) post)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .A) c rc).run
        (withLazy [] st))).run tbl)) :
    Hop2LastInv P Dh s (withLazy st.2.lazy (post z.1.1 st).2) z.2 := by
  have hnone : z.1.1 = none → z.2 = tbl → Hop2LastInv P Dh s (withLazy st.2.lazy (post z.1.1 st).2) z.2 :=
    fun h1 h2 => by rw [h1, h2, hpost.on_none, withLazy_self]; exact .inr ⟨k_A, hact⟩
  have hret : ∀ s', z = ((none, s'), tbl) → Hop2LastInv P Dh s (withLazy st.2.lazy (post z.1.1 st).2) z.2 :=
    fun _ hz' => by subst hz'; exact hnone rfl rfl
  have hz_orig := hz; unfold hop2Recv at hz
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rw [htry] at hz; exact hret _ (mem_support_lazy_pure hz)
  | ok msg =>
    rw [htry] at hz
    have hidxA_wl : (withLazy [] st).2.idx (st.1.st .A).party = some (2 * k_A + 1) := by
      dsimp [withLazy]; rw [hact.party_A, hact.idx_A]
    have hcoinsA_wl : (withLazy [] st).2.coins (st.1.st .A).party = st.2.coins .A := by
      dsimp [withLazy]; rw [hact.party_A]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hidxA_wl, hcoinsA_wl] at hz
    cases hfind : ((st.1.st .A).session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone with
    | false =>
      rw [hfind] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rcases mem_support_lazy_pure hz with rfl; dsimp only []
      cases hrec_u : (sessionSchemeU P ℓ).receive (st.1.st .A) c rc with
      | none => simpa [hrec_u] using hnone (by simp [hrec_u]) rfl
      | some val =>
        rcases val with ⟨st', t', i', m'⟩; dsimp only [Option.map]
        have hne_spk : msg.senderRatchetKey ≠ (KeyPair.generate P.C s).publicKey := fun heq => by
          rw [heq, findIdx?_eq_none_of_noKeyInChains _ _ hact.no_spk_A] at hfind; cases hfind
        have hbadA := hop2BadAt_eq_false_of_senderRatchetKey_ne P s (st.1.st .A) c msg htry hne_spk
        have hp := hpost.on_some st' t' i' m' none st
        have hbad_n : (withLazy st.2.lazy (post (some ((st', t', i', m'), none)) st).2).2.bad = false := by
          change (post _ st).2.2.bad = false; rw [hp.1, hact.bad_false, hbadA]; rfl
        have hex := sessionSchemeU_receive_existing_props (st.1.st .A) c rc msg
          (KeyPair.generate P.C s).publicKey st' t' i' m' htry hfind
          (hact.epochs_len_A.trans hact.chains_len_A.symm) hact.no_spk_A hrec_u
        rcases hp.2.2 with ⟨hst_eq, hidx_eq, hcoins_eq, hmade_eq⟩ | ⟨hst_upd, hidx_eq, hcoins_eq, hmade_eq⟩
        · exact .inr ⟨k_A, hop2LastActiveAt_of_A_noop hact hbad_n hst_eq hidx_eq
            hcoins_eq hmade_eq rfl (fun _ => rfl) hact.tbl_fresh⟩
        · exact .inr ⟨k_A, hop2LastActiveAt_of_A_existing hact st' hbad_n hst_upd
            (hex.1.trans hact.party_A) hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2.1
            hex.2.2.2.2.2 hidx_eq hcoins_eq hmade_eq rfl⟩
    | true =>
      rw [hfind] at hz; simp only [↓reduceIte] at hz; have hz_dh := hz; unfold hop2DH at hz
      cases hdecT : decT msg.senderRatchetKey with
      | none => rw [hdecT] at hz; exact hret _ (mem_support_lazy_pure hz)
      | some T =>
        rw [hdecT] at hz; dsimp only [] at hz
        by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
        · simp only [hT, ↓reduceIte] at hz; exact hret _ (mem_support_lazy_pure hz)
        · simp only [hT, ↓reduceIte] at hz
          have henc : encT T = msg.senderRatchetKey := Decidable.of_not_not (not_or.mp hT).2
          cases hsc : (st.1.st .A).session.senderChain with
          | none => rw [hsc] at hz; exact hret _ (mem_support_lazy_pure hz)
          | some sc =>
            rw [hsc] at hz; dsimp only [] at hz
            by_cases hQ0 : Dh.dh (st.2.coins .A) T = 0
            · unfold hop2RecvHalf at hz
              simp only [hQ0, ↓reduceIte, StateT.run_pure, pure_bind, simulateQ_pure,
                support_pure, Set.mem_singleton_iff] at hz
              exact hret _ hz
            · by_cases hklt : k_A < 4
              · exact hop2Recv_A_none_step_lt hX hdec hDh hker r c_chall k_A st tbl hact c rc msg T sc
                  htry hfind hdecT hT henc hsc hklt hQ0 hkey post hpost z hz_dh
              · have hk4 : k_A = 4 := by have := hact.hkA; omega
                have hQA_ne : Dh.dh (st.2.coins .A) T ≠ Dh.dh (st.2.coins .A) (Dh.dh s Dh.base) :=
                  fun hQA_eq => hnot_four_spk ⟨hk4, msg, T, sc, htry, hfind, hdecT, hT, hsc, hQA_eq, hQ0⟩
                have hidx9 : st.2.idx (st.1.st .A).party = some 9 := by rw [hact.party_A, hact.idx_A, hk4]
                have hcoinsA : st.2.coins (st.1.st .A).party = st.2.coins .A := by rw [hact.party_A]
                have hrun9 := hop2Recv_run_at_nine P Dh encT decT r c_chall
                  (st.1.st .A) c rc st msg T sc hidx9 htry hfind hdecT hT hsc (hcoinsA ▸ hQ0)
                rw [hcoinsA] at hrun9; rw [hrun9] at hz_orig
                simp only [map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind, simulateQ_pure,
                  StateT.run_pure, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                  Function.comp_apply] at hz_orig
                rcases hz_orig with ⟨⟨u, tbl2⟩, hu, hz_eq⟩; subst hz_eq; dsimp only []
                have htbl2 := evalQuery_support_lookup_eq_none (Dh.dh (st.2.coins .A) T) _ tbl hQA_ne
                  hact.tbl_fresh (u, tbl2) hu
                exact hop2OffChainOut_step_four_inv hX hdec st tbl tbl2 (hk4 ▸ hact) c msg T sc rc u
                  htry hfind henc hQA_ne htbl2 post hpost

omit [SampleableType Pt] in
private theorem hop2LazyKey_some_props (h : Hop2Hyb Pt) (k_A : ℕ) (st : Hop2State Pt ℓ)
    (tbl : List (Pt × BitVec 256)) (hact : Hop2LastActiveAt P Dh s k_A st tbl)
    (c : Bytes) (tq : ℕ × Pt) (msg : SignalMessage) (sc : SenderChain)
    (hkey : hop2LazyKey P Dh encT decT h (st.1.st .A) c st = some (tq, msg, sc)) :
    SignalMessage.tryFrom P.codec c = .ok msg ∧
    (st.1.st .A).session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) = none ∧
    st.2.lazy.lookup tq = none := by
  unfold hop2LazyKey at hkey
  cases htry : SignalMessage.tryFrom P.codec c <;> simp only [htry] at hkey
  · cases hkey
  · rename_i msg'; rw [hact.party_A, hact.idx_A] at hkey; dsimp only [] at hkey
    split at hkey
    · cases hdecT : decT msg'.senderRatchetKey <;> simp only [hdecT] at hkey
      · cases hkey
      · rename_i T; split at hkey
        · cases hkey
        · cases hsc : (st.1.st .A).session.senderChain <;> simp only [hsc] at hkey
          · cases hkey
          · rename_i sc'; split at hkey
            · cases hkey
            · split at hkey
              · cases hm : st.2.made.lookup (2 * k_A + 1, Dh.dh (st.2.coins .A) T) <;> simp only [hm] at hkey
                · rcases Option.some.inj hkey with hprod
                  rcases Prod.mk.inj hprod with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
                  exact ⟨rfl, Option.isNone_iff_eq_none.mp ‹_›, hact.lazy_odd _ _ (by omega)⟩
                · cases hkey
              · cases hkey
    · cases hkey

private theorem mul_sub_one_add {q : ℕ} (hq0 : 0 < q) (U : ℝ≥0∞) :
    U + ((q - 1 : ℕ) : ℝ≥0∞) * U = (q : ℝ≥0∞) * U := by
  have hq_eq : q = (q - 1) + 1 := by omega
  conv_rhs => rw [hq_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem hop2DeliverPost_transShort (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (r : SM.Record (CBC.Plain ℓ) Bytes) (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ)
    (h : TransShort st2.1) : TransShort (hop2DeliverPost P s Q c g₀ r o st2).2.1 := by
  rcases o with _ | ⟨⟨st', _, _, _⟩, _⟩
  · exact h
  · exact transShort_accept h Q st' r.pos

private theorem hop2InjectPost_transShort (qep : ℕ) (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ) (h : TransShort st2.1) :
    TransShort (hop2InjectPost P qep s Q c g₀ o st2).2.1 := by
  rcases o with _ | ⟨⟨st', _, _, _⟩, _⟩
  · exact h
  · simp only [hop2InjectPost]; split_ifs <;> [exact h; exact transShort_accept h Q st' _; exact h]

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_recvWithPost_B_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (r : Ratchet.RootKey) (c_chall : BitVec 256)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (k_A : ℕ) (st : Hop2State Pt ℓ) (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (tbl : List (Pt × BitVec 256)) (hact : Hop2LastActiveAt P Dh s k_A st tbl) (c : Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .B c (st.1.st .B) post)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) →
      OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool)
    (hts : TransShort st.1) (hpts : ∀ o st2, TransShort st2.1 → TransShort (post o st2).2.1)
    (M : ℝ≥0∞)
    (ih : ∀ a st' tr' tbl', Hop2LastInv P Dh s st' tbl' → TransShort st'.1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k a) st' tr' tbl'] {true} ≤ M) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .B) c rc).run st
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} ≤
      hop2CollUnit Dh + M := by
  have heq : ((do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .B) c rc).run st
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k z.1.1) z.1.2 (tr_next z.1.1) z.2) :
      ProbComp Bool) =
      (do
        let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .B) c rc).run st)).run tbl
        runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k (post z.1.1 z.1.2).1)
          (post z.1.1 z.1.2).2 (tr_next (post z.1.1 z.1.2).1) z.2) := by
    simp [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif, bind_assoc]
  rw [heq]
  refine (bind_apply_le_add_of_bad ($ᵗ BitVec 256)
    _ (fun rc => decide (Dh.dh (st.2.coins .A) (Dh.dh rc Dh.base) =
      Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))) M (fun rc hbadF => ?_)).trans
    (add_le_add_left (dh_coll_prob_le_hop2CollUnit Dh (st.2.coins .A) (Dh.dh s Dh.base)) M)
  refine bind_le_of_support _ _ (measurableSet_singleton _) fun z hz =>
    ih _ _ _ z.2
      (.inr ⟨k_A, hop2Recv_B_support_active r c_chall hDh hker k_A st tbl hact c rc
        (of_decide_eq_false hbadF) post hpost z hz⟩)
      (hpts _ _ (by
        rw [(SpkHop1.hop2Recv_support_done P Dh encT decT (hop2HybLast r c_chall) (st.1.st .B)
          c rc st tbl z hz).1]; exact hts))

private theorem evalDist_runHop2Cfg_recvWithPost_A_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (r : Ratchet.RootKey) (c_chall : BitVec 256) (k_A : ℕ) (st : Hop2State Pt ℓ)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr) (tbl : List (Pt × BitVec 256))
    (hact : Hop2LastActiveAt P Dh s k_A st tbl) (c : Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s .A c (st.1.st .A) post)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) →
      OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool)
    (hc : ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32)
    (hts : TransShort st.1) (hpts : ∀ o st2, TransShort st2.1 → TransShort (post o st2).2.1)
    (M : ℝ≥0∞)
    (ih : ∀ a st' tr' tbl', Hop2LastInv P Dh s st' tbl' → TransShort st'.1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k a) st' tr' tbl'] {true} ≤ M) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st .A) c rc).run st
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} ≤
      hop2FreshUnit P.C.F + M := by
  have hrun := runHop2Cfg_recvWithPost cfg Dh s (hop2HybLast r c_chall) .A c
    st.2.lazy st tr_next tbl post hpost k
  rw [withLazy_self] at hrun; rw [hrun]
  refine bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun rc _ => ?_
  have hFreshStep : ∀ (msg : SignalMessage) (sc : SenderChain) (f g : BitVec 256 → ProbComp Bool),
      SignalMessage.tryFrom P.codec c = .ok msg →
      (st.1.st .A).session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) = none →
      (∀ u, hop2OffChainOut (Pt := Pt) P ℓ (st.1.st .A) msg sc rc u = none → f u = g u) →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= g] =
        𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k (some .rejected)) st
          (tr_next (some .rejected)) tbl] →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= f] {true} ≤ hop2FreshUnit P.C.F + M :=
    fun msg sc f g htry hfn heqg hcons => by
      refine (bind_apply_le_add_of_eq_on_good ($ᵗ BitVec 256) f g
        (fun u => testSpk P (st.1.st .A).session.pqRatchetState c ((Ratchet.expandPRG P.C.F).gen u).2)
        fun u hbadF => heqg u (hop2OffChainOut_eq_none_of_testSpk_false P ℓ (st.1.st .A) c msg sc rc u
          hact.party_A hact.rem_A hact.loc_A htry hfn hbadF)).trans ?_
      refine add_le_add (testSpk_expandPRG_le_hop2FreshUnit P (st.1.st .A).session.pqRatchetState c hc) ?_
      rw [congrArg (fun d => (d : MeasureTheory.Measure Bool) {true}) hcons]
      exact ih (some .rejected) st (tr_next (some .rejected)) tbl (.inr ⟨k_A, hact⟩) hts
  cases hkey : hop2LazyKey P Dh encT decT (hop2HybLast r c_chall) (st.1.st .A) c st with
  | some val =>
    rcases val with ⟨tq, msg, sc⟩; dsimp only []
    have hprops := hop2LazyKey_some_props (hop2HybLast r c_chall) k_A st tbl hact c tq msg sc hkey
    rw [hprops.2.2]; dsimp only []
    exact hFreshStep msg sc _
      (fun u => runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k (some .rejected))
        (withLazy ((tq, u) :: st.2.lazy) st) (tr_next (some .rejected)) tbl)
      hprops.1 hprops.2.1 (fun u hout => by rw [hout, hpost.on_none])
      (by
        simpa only [withLazy_self] using evalDist_runHop2Cfg_lazy_cons_fresh cfg Dh s
          (hop2HybLast r c_chall) (k (some .rejected)) st (tr_next (some .rejected)) tbl
          st.2.lazy tq hprops.2.2)
  | none =>
    dsimp only []
    by_cases hfour : k_A = 4 ∧ ∃ msg T sc,
      SignalMessage.tryFrom P.codec c = .ok msg ∧
      ((st.1.st .A).session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
      decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
      (st.1.st .A).session.senderChain = some sc ∧
      Dh.dh (st.2.coins .A) T = Dh.dh (st.2.coins .A) (Dh.dh s Dh.base) ∧
      Dh.dh (st.2.coins .A) T ≠ 0
    · rcases hfour with ⟨hk4, msg, T, sc, htry, hfind, hdecT, hT, hsc, hQA_eq, hQ0⟩
      have hidx9 : st.2.idx (st.1.st .A).party = some 9 := by rw [hact.party_A, hact.idx_A, hk4]
      have hcoinsA : st.2.coins (st.1.st .A).party = st.2.coins .A := by rw [hact.party_A]
      have hrun9 := hop2Recv_run_at_nine P Dh encT decT r c_chall
        (st.1.st .A) c rc st msg T sc hidx9 htry hfind hdecT hT hsc (hcoinsA ▸ hQ0)
      rw [hcoinsA, hQA_eq] at hrun9; rw [hrun9]
      have hstep : (SpkHop1.lazyStep (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base))).run tbl =
          (fun u => (u, (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base), u) :: tbl)) <$>
            ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
        unfold SpkHop1.lazyStep
        simp [StateT.run_bind, StateT.run_get, hact.tbl_fresh, StateT.run_set, StateT.run_pure,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      simp only [map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_evalQuery,
        hstep, StateT.run_pure, simulateQ_pure, bind_assoc, pure_bind, Function.comp_apply]
      exact hFreshStep msg sc _
        (fun u => runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k (some .rejected)) st
          (tr_next (some .rejected)) ((Dh.dh (st.2.coins .A) (Dh.dh s Dh.base), u) :: tbl))
        htry (Option.isNone_iff_eq_none.mp hfind)
        (fun u hout => by rw [hout, hpost.on_none, withLazy_self])
        (evalDist_runHop2Cfg_tbl_cons_fresh cfg Dh s (hop2HybLast r c_chall) (k (some .rejected))
          st (tr_next (some .rejected)) tbl (Dh.dh (st.2.coins .A) (Dh.dh s Dh.base)) hact.tbl_fresh)
    · refine (bind_le_of_support _ _ (measurableSet_singleton _) fun z hz => ?_).trans le_add_self
      exact ih _ _ _ z.2 (hop2Recv_A_none_support_inv hX hdec hDh hker r c_chall k_A st tbl
        hact c rc hkey hfour post hpost z hz) (hpts z.1.1 st hts)

private theorem evalDist_runHop2Cfg_recvWithPost_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (r : Ratchet.RootKey) (c_chall : BitVec 256) (k_A : ℕ) (st : Hop2State Pt ℓ)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr) (tbl : List (Pt × BitVec 256))
    (hact : Hop2LastActiveAt P Dh s k_A st tbl) (Q : Party) (c : Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsHop2Post P s Q c (st.1.st Q) post)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) →
      OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool)
    (hc : Q = .A → ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32)
    (hts : TransShort st.1) (hpts : ∀ o st2, TransShort st2.1 → TransShort (post o st2).2.1)
    {rem : ℕ} (hq0 : 0 < rem)
    (ih : ∀ a st' tr' tbl', Hop2LastInv P Dh s st' tbl' → TransShort st'.1 →
      𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k a) st' tr' tbl'] {true} ≤
        ((rem - 1 : ℕ) : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh)) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybLast r c_chall) (st.1.st Q) c rc).run st
        return post res.1 res.2)).run tbl
      runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} ≤
      (rem : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh) := by
  cases Q with
  | A =>
    exact (evalDist_runHop2Cfg_recvWithPost_A_le cfg hX hdec hDh hker r c_chall k_A st tr_next tbl
      hact c post hpost k (hc rfl) hts hpts _ ih).trans
      ((add_le_add_left (le_self_add : hop2FreshUnit P.C.F ≤ _) _).trans_eq (mul_sub_one_add hq0 _))
  | B =>
    exact (evalDist_runHop2Cfg_recvWithPost_B_le cfg r c_chall hDh hker k_A st tr_next tbl
      hact c post hpost k hts hpts _ ih).trans
      ((add_le_add_left (le_add_self : hop2CollUnit Dh ≤ _) _).trans_eq (mul_sub_one_add hq0 _))

private theorem evalDist_runHop2Cfg_last_le {Tr : Type} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (r : Ratchet.RootKey) (c_chall : BitVec 256)
    (oa : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool)
    (hcodec : P.codec = protoSignalCodec) (hrt : LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ)
    (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (st : Hop2State Pt ℓ) (tr : Tr) (tbl : List (Pt × BitVec 256))
    (hinv : Hop2LastInv P Dh s st tbl) (hts : TransShort st.1) :
    𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) oa st tr tbl] {true} ≤
      (rem : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh) := by
  induction oa using OracleComp.inductionOn generalizing rem st tr tbl with
  | pure b =>
    rcases hinv with hdone | ⟨k_A, hact⟩
    · rw [evalDist_runHop2Cfg_eq_zero_of_done cfg Dh s _ _ st tr tbl hdone]; exact zero_le
    · rw [runHop2Cfg_pure, hact.bad_false]; simp
  | query_bind t k ih =>
    rcases hinv with hdone | ⟨k_A, hact⟩
    · rw [evalDist_runHop2Cfg_eq_zero_of_done cfg Dh s _ _ st tr tbl hdone]; exact zero_le
    · rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
      rw [runHop2Cfg_bind_query]
      have hSend : ∀ (m : ProbComp ((Option Bytes × GameSt Bytes ℓ) × Tr))
          (k_s : Option Bytes → OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) Bool),
          0 < rem → (∀ a, SM.MakesAtMostQueries (k_s a) (rem - 1)) →
          (∀ res ∈ support m, res.1 = (none, st.1) ∨ (StSendStep P st.1 res.1.2 ∧ TransShort res.1.2)) →
          (∀ a rem', SM.MakesAtMostQueries (k_s a) rem' → ∀ st' tr' tbl',
            Hop2LastInv P Dh s st' tbl' → TransShort st'.1 →
            𝒟[runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k_s a) st' tr' tbl'] {true} ≤
              (rem' : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh)) →
          𝒟[m >>= fun res => runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k_s res.1.1) (res.1.2, st.2) res.2 tbl] {true} ≤
            (rem : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh) :=
        fun m k_s hq0 hqk hsupp ih_s =>
          (bind_le_of_support _ _ (measurableSet_singleton _) fun res hres => by
            rcases hsupp res hres with hnone | ⟨hstep, hts'⟩
            · rw [hnone]; exact ih_s none (rem - 1) (hqk none) st res.2 tbl (.inr ⟨k_A, hact⟩) hts
            · exact ih_s res.1.1 (rem - 1) (hqk res.1.1) (res.1.2, st.2) res.2 tbl
                (.inr ⟨k_A, hact.of_stSendStep hstep⟩) hts').trans
            (le_add_self.trans_eq (mul_sub_one_add hq0 _))
      rcases t with n | ((((⟨Q, m, r_c⟩ | ⟨Q, m₀, m₁, r_c⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
      · rw [runHop2Cfg_unif]
        exact bind_le_of_support _ _ (measurableSet_singleton _) fun u _ =>
          ih u rem (by simpa [SM.MakesAtMostQueries] using hq.2 u) st tr tbl (.inr ⟨k_A, hact⟩) hts
      · rw [runHop2Cfg_transmit]
        exact hSend _ k (hq.1.resolve_left (by simp)) (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a)
          (fun res hres => (cfg.transmit_support (Q, m, r_c) st.1 tr res hres).imp id fun hmem =>
            ⟨transmitR_support_stSendStep P decT encT qep (Q, m, r_c) st.1 res.1 hmem,
             transmitR_support_transShort P hrt _ qep st.1 (Q, m, r_c) hts res.1 hmem⟩) ih
      · rw [runHop2Cfg_chall]
        exact hSend _ k (hq.1.resolve_left (by simp)) (fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a)
          (fun res hres => (cfg.chall_support (Q, m₀, m₁, r_c) st.1 tr res hres).imp id fun hmem =>
            ⟨challR_support_stSendStep P decT encT qep (Q, m₀, m₁, r_c) st.1 res.1 hmem,
             challR_support_transShort P hrt _ qep st.1 (Q, m₀, m₁, r_c) hts res.1 hmem⟩) ih
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp); rw [runHop2Cfg_deliver]
        have hnoop : (hop2Deliver P Dh encT decT s (hop2HybLast r c_chall) (Q, c)).run st = pure (none, st) →
            𝒟[(simulateQ (lazyImpl (Pt := Pt)) ((hop2Deliver P Dh encT decT s (hop2HybLast r c_chall) (Q, c)).run st)).run tbl >>=
                fun z => runHop2Cfg cfg Dh s (hop2HybLast r c_chall) (k z.1.1) z.1.2 (cfg.onDeliver tr (Q, c) z.1.1) z.2] {true} ≤
              (rem : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh) := fun hst => by
          simp only [hst, simulateQ_pure, StateT.run_pure, pure_bind]
          exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
            st _ tbl (.inr ⟨k_A, hact⟩) hts).trans (le_add_self.trans_eq (mul_sub_one_add hq0 _))
        by_cases hwin : st.1.win = true
        · exact hnoop (by unfold hop2Deliver; simp [StateT.run_bind, StateT.run_get, hwin, StateT.run_pure])
        · have hwinF := Bool.eq_false_iff.mpr hwin
          cases hin : st.1.inTransit Q.other c with
          | none => exact hnoop (by unfold hop2Deliver; simp [StateT.run_bind, StateT.run_get, hwinF, hin, StateT.run_pure])
          | some r_tr =>
            rw [hop2Deliver_run_eq_post P Dh encT decT s (hop2HybLast r c_chall) Q c st r_tr hwinF hin]
            exact evalDist_runHop2Cfg_recvWithPost_le cfg hX hdec hDh hker r c_chall k_A st
              (cfg.onDeliver tr (Q, c)) tbl hact Q c _ (hop2DeliverPost_isHop2Post P s Q c (st.1.st Q) r_tr) k
              (fun _ _ _ => ct_length_lt_of_inTransit hts _ c r_tr hin) hts
              (hop2DeliverPost_transShort Q c (st.1.st Q) r_tr) hq0
              (fun a st' tr' tbl' hinv' hts' =>
                ih a (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 a) st' tr' tbl' hinv' hts')
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp); rw [runHop2Cfg_inject]
        by_cases hg : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
            !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
        · have hstep : (hop2Inject P Dh encT decT qep s (hop2HybLast r c_chall) (Q, c)).run st = pure (none, st) := by
            unfold hop2Inject; simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte, StateT.run_pure]
          simp only [hstep, simulateQ_pure, StateT.run_pure, pure_bind]
          exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none)
            st tr tbl (.inr ⟨k_A, hact⟩) hts).trans (le_add_self.trans_eq (mul_sub_one_add hq0 _))
        · have hgF := Bool.eq_false_iff.mpr hg
          have hadm : ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
            revert hgF; cases ratchetKeyAdmissible protoSignalCodec decT encT c <;> simp
          have hc32 : ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32 :=
            fun msg htry => ratchetKeyAdmissible_length_lt_of_tryFrom protoSignalCodec decT encT c
              msg hadm (by rw [← hcodec]; exact htry)
          rw [hop2Inject_run_eq_post P Dh encT decT qep s (hop2HybLast r c_chall) Q c st hgF]
          exact evalDist_runHop2Cfg_recvWithPost_le cfg hX hdec hDh hker r c_chall k_A st
            (fun _ => tr) tbl hact Q c _ (hop2InjectPost_isHop2Post (Pt := Pt) (ℓ := ℓ) P qep s Q c (st.1.st Q)) k
            (fun _ => hc32) hts (hop2InjectPost_transShort qep Q c (st.1.st Q)) hq0
            (fun a st' tr' tbl' hinv' hts' =>
              ih a (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 a) st' tr' tbl' hinv' hts')
      · have hq0 : 0 < rem := hq.1.resolve_left (by simp); rw [runHop2Cfg_corr]
        refine (bind_le_of_support _ _ (measurableSet_singleton _) fun res hres => ?_).trans
          (le_add_self.trans_eq (mul_sub_one_add hq0 _))
        exact ih res.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 res.1)
          (res.2, st.2) tr tbl (.inr ⟨k_A,
            hact.of_stSendStep (corrR_support_stSendStep P decT encT Q st.1 res hres)⟩)
          (corrR_support_transShort _ st.1 Q hts res hres)

private theorem hop2LastActiveAt_init
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (b : Bool) (ck0 x alice pqr ck1 : BitVec 256)
    (hx_ne : Dh.dh s (Dh.dh x Dh.base) ≠ Dh.dh s (Dh.dh s Dh.base)) :
    Hop2LastActiveAt P Dh s 0 (hop2InitState (ℓ := ℓ) P Dh b ck0 x alice pqr ck1) [] where
  hkA := by decide
  bad_false := rfl
  party_A := rfl
  party_B := rfl
  rem_A := rfl
  loc_A := rfl
  chains_len_A := rfl
  epochs_len_A := rfl
  pos_tail_A := by simp [hop2InitState]
  no_spk_A := fun ch hch => by
    rcases List.mem_singleton.mp hch with rfl
    exact senderRatchetKey_ne_spk_of_dh_ne hX hdec s (Dh.dh x Dh.base)
      (KeyPair.generate P.C x).publicKey (keyPair_generate_publicKey hX x).symm hx_ne
  idx_A := rfl
  lazy_odd := fun _ _ _ => rfl
  tbl_empty_lt := fun _ => rfl
  tbl_fresh := rfl
  made_gt := fun t ht Q => by
    dsimp [hop2InitState]
    exact lookup_cons_ne (fun h => by
      rcases Prod.mk.inj h with ⟨rfl, _⟩
      omega)
  made_odd := fun Q ck hck => by
    dsimp [hop2InitState] at hck
    rw [lookup_cons_ne (fun h => by
      rcases Prod.mk.inj h with ⟨h1, _⟩
      omega)] at hck
    cases hck
  bob_state := .atEven rfl
    (fun Q => by
      dsimp [hop2InitState]
      exact lookup_cons_ne (fun h => by
        rcases Prod.mk.inj h with ⟨h1, _⟩
        omega))
    (fun Q ck hck => by
      dsimp [hop2InitState] at hck ⊢
      by_contra hQ
      rw [lookup_cons_ne (fun h => hQ (Prod.mk.inj h).2)] at hck
      cases hck)

end LastAux

/-- Generic terminal Hop-2 bound (`k = 8`) for any `Hop2RunCfg`. -/
theorem evalDist_hop2Cfg_last_le {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ) (q : ℕ) (tr₀ : BitVec 256 → Tr)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
    (hq : SM.MakesAtMostQueries A q) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
      sampleHop2Init fun b ck0 x alice pqr u1 =>
        runHop2Cfg cfg Dh s (hop2HybLast r c_chall) A
          (hop2InitState P Dh b ck0 x alice pqr u1) (tr₀ pqr) []] {true} ≤
      spkSwapSpuriousStepTerm P.C.F q + spkSwapCreationPointHitTerm Dh q := by
  unfold sampleHop2Init
  refine bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun r _ =>
    bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun c_chall _ =>
    bind_le_of_support ($ᵗ Bool) _ (measurableSet_singleton _) fun b _ =>
    bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun ck0 _ => ?_
  refine (bind_apply_le_add_of_bad ($ᵗ BitVec 256) _
    (fun x => decide (Dh.dh s (Dh.dh x Dh.base) = Dh.dh s (Dh.dh s Dh.base)))
    ((q : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh)) (fun x hbadF =>
      bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun alice _ =>
      bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun pqr _ =>
      bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun u1 _ =>
      evalDist_runHop2Cfg_last_le cfg hX hdec hDh hker r c_chall A hcodec
        ⟨hcodec ▸ signalRoundTripShort_proto, hL, hcodec ▸ signalEncodeFits32_proto⟩ q hq _ _ []
        (.inr ⟨0, hop2LastActiveAt_init hX hdec b ck0 x alice pqr u1 (of_decide_eq_false hbadF)⟩)
        (by intro r hr; simp [hop2InitState] at hr))).trans ?_
  calc 𝒟[($ᵗ BitVec 256) >>= fun x =>
        pure (decide (Dh.dh s (Dh.dh x Dh.base) = Dh.dh s (Dh.dh s Dh.base)))] {true} +
      (q : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh)
    _ ≤ hop2CollUnit Dh + (q : ℝ≥0∞) * (hop2FreshUnit P.C.F + hop2CollUnit Dh) :=
      add_le_add_left (dh_coll_prob_le_hop2CollUnit Dh s (Dh.dh s Dh.base)) _
    _ = spkSwapSpuriousStepTerm P.C.F q + spkSwapCreationPointHitTerm Dh q := by
      rw [hop2FreshTerm_eq_mul_unit, hop2CollTerm_eq_mul_unit, Nat.cast_add, Nat.cast_one,
        mul_add, add_mul, one_mul]; ac_rfl

/-- Terminal Hop-2 bound (`k = 8`): in the `b = true` random-function branch of `hop2PrfRedK`,
the probability of `bad = true` is at most
`spkSwapSpuriousStepTerm P.C.F q + spkSwapCreationPointHitTerm Dh q`. -/
theorem evalDist_hop2PrfRedK_last_le {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hDh : Dh.Commutes) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P₁ P₂ : Pt), Dh.dh x P₁ = Dh.dh x P₂ ↔ Dh.dh s P₁ = Dh.dh s P₂)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
    (hq : SM.MakesAtMostQueries A q) :
    𝒟[(extractPRF P.C.F encPt).branch true
        (hop2PrfRedK P ℓ Dh encT decT qep s (spkSwapHybridCount - 1) A)] {true} ≤
      spkSwapSpuriousStepTerm P.C.F q + spkSwapCreationPointHitTerm Dh q := by
  rw [evalDist_branch_true_eq_lazyImpl]
  have hunfold : (simulateQ (lazyImpl (Pt := Pt))
        (hop2PrfRedK P ℓ Dh encT decT qep s (spkSwapHybridCount - 1) A)).run' [] =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (plainRunCfg P decT encT qep) Dh s (hop2HybLast r c_chall) A
            (hop2InitState P Dh b ck0 x alice pqr u1) () []) := by
    unfold hop2PrfRedK hop2Game
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_lazyImpl_hop2Prefix]
    exact sampleHop2Init_congr fun _ _ _ _ _ _ => runHop2_eq_runHop2Cfg Dh s _ A _ []
  rw [hunfold]
  exact evalDist_hop2Cfg_last_le (plainRunCfg P decT encT qep) Dh encPt hX hdec hDh s hker
    hcodec hL q (fun _ => ()) A hq

end Hop2Last

end CryptoVerification.E2E.HeadlineSpk
