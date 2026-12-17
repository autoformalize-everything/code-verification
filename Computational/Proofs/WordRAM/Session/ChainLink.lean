/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg -- proof-setup: allow-public-import spkHop2PrgProgHaltedTier1/spkHop2PrfProgHaltedTier1 appear in v1SpkHaltedTier1
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg -- proof-setup: allow-public-import spkLeakRedHaltedTier1 appears in v1SpkHaltedTier1
public import Computational.Proofs.WordRAM.Session.AbstractBridge -- proof-setup: allow-public-import transitive public export for DynSessionBounded
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import transitive public export for DynSessionBounded/SpkOuterCoinSim
public import Computational.Proofs.WordRAM.Session.SpkExtCode -- proof-setup: allow-public-import v1SessionRedsHaltedClamped/qepClamp projections
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval
import ProofLib.Solvers

/-!
# Tier-1 SPK `SpkCostedReds` Bundle & Exact `.eval` Agreement (`Session/ChainLink`)

**Not trusted.** Provides `v1SpkHaltedTier1` (using `spkLeakRedHaltedTier1`,
`spkLeakRedUAtomicProg`, `spkHop2PrgProgHaltedTier1`, and
`spkHop2PrfProgHaltedTier1` at `qepClamp qep q = min qep (q + 4)`) and proves
`spkDslMaps_v1SpkHaltedTier1_eq_clamped` (exact `=` agreement with
`(v1SessionRedsHaltedClamped …).spk` under `Function.Injective encT`,
`ℓ < 10 ^ 6`, and `MakesAtMostQueries X q`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (extractPRF)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (Adversary GameState MakesAtMostQueries boolEq_eval
  corrR orE_eval)
open CryptoVerification.E2E (Bytes SpkCostedReds SpkMaps
  configRefuseEarlyBobCorr deliverSpk evalSpkLeakRed evalSpkLeakRedU
  evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid hop2Unif injectSpk
  oracleImplR_preserves_b paramsIdsWithSpqr sessionSchemeU spkSwapHybridCount
  v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.HeadlineSpk (spkLeakRedUAtomicProg)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open ReductionDsl (Comp CostedReduction Expr bind_congr_of_mem_support'
  e2eSessionCodec)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsEnc)
open Computational.Proofs.E2E.HaltedSpkDefs (SpkTrackHaltedM
  challRTrackHalted_support deliverSpkTrackHalted hop2PrfRedKTrackHalted
  hop2PrgRedKTrackHalted liftSpkNoTrackM spkLeakRedTrackHalted
  spkOracleImplTrackHalted transmitRTrackHalted_support)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (liftVal wk1Comp_eval)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
  (hop2GameTrackRed hop2GameTrackRed_eval
  redCoinToPrf_hop2GameTrackRed_prgCoinMode spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrfProgHalted_eval_of_inj
  spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1
  spkHop2PrgProgHalted_eval_of_inj)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
  (hop2InitPrfTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
  (spkLeakRedHaltedTier1 spkLeakRedRInProgHaltedReal
  spkLeakRedRInProgHalted_eval)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
  (SpkHaltedStepInv deliverPostTrack spkHaltedEnc
  spkInitHaltedC_eval_and_inv spkInitHaltedImpl spkStepHaltedC
  spkStepHaltedC_eval_and_inv spkStepTrackRef)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (comp_eval_bind e2eSessionCodec_rdec_liftVal_smRenc
  eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
  (compCoinToPrf compCoinToPrf_eval_eq_liftM compCoinToPrf_wk1Comp
  draw256Coin_eval eval_redCoinToPrf prfOracleMode prfOracleMode_evalSpec
  prgCoinMode prgLiftedMode prgLiftedMode_evalSpec)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted
  mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt
  mkSpkCostedRedsHalted_spkLeakRed mkSpkCostedRedsHalted_spkLeakRedU
  qepClamp)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (KemFailSessionTrack challRTrackHalted initKemFailTrack
  transmitRTrackHalted)
open Computational.Proofs.WordRAM.Session.DslMaps (spkDslMaps)
open Computational.Proofs.WordRAM.Session.SpkExtCode
  (v1SessionRedsHaltedClamped_hop2PrfRedK_of_lt
  v1SessionRedsHaltedClamped_hop2PrgRedK_of_lt
  v1SessionRedsHaltedClamped_spkLeakRed v1SessionRedsHaltedClamped_spkLeakRedU)

namespace Computational.Proofs.WordRAM.Session.ChainLink

section Tier1SpkEval

private def uncurryStateT {S₁ S₂ : Type} {M : Type → Type} [Monad M] {α : Type}
    (m : StateT S₁ (StateT S₂ M) α) : StateT (S₁ × S₂) M α :=
  StateT.mk fun st =>
    (fun z => (z.1.1, (z.1.2, z.2))) <$> ((m.run st.1).run st.2)

private theorem simulateQ_uncurryStateT_run {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
    {S₁ S₂ α : Type}
    (impl : QueryImpl spec₁ (StateT S₁ (StateT S₂ (OracleComp spec₂))))
    (oa : OracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (simulateQ (fun qy => uncurryStateT (impl qy)) oa).run (s₁, s₂) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (((simulateQ impl oa).run s₁).run s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind qy k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_bind, uncurryStateT, StateT.run_mk,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    congr 1; funext z
    simpa only [uncurryStateT, id_eq, map_eq_bind_pure_comp,
      Function.comp_def] using ih z.1.1 z.1.2 z.2

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey)

omit [SampleableType Pt] in
private theorem spkOracleImplTrackHalted_run_inr_aux {ℓ : ℕ}
    (qep : ℕ) (s : BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512)
      Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (((spkOracleImplTrackHalted P K ℓ Dh encT decT qep s (.inr sq)).run
        st).run trk) =
      spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep s
        sq st trk := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  rcases trk with ⟨tk, hw⟩
  change (((spkOracleImplTrackHalted P K ℓ Dh encT decT qep s (.inr sq)).run
      st).run ((tk, hw) : KemFailSessionTrack P.C.F Bytes)) = _
  rcases sq with (((x | x) | ⟨Q, w⟩) | x) | x
  · rfl
  · rfl
  · unfold spkOracleImplTrackHalted deliverSpkTrackHalted liftSpkNoTrackM
      spkStepTrackRef deliverPostTrack
    simp only [StateT.run_bind, StateT.run_mk, StateT.run_lift, StateT.run_get,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨res, st'⟩ => ?_
    cases res with
    | none => simp; rfl
    | some r =>
      cases r with
      | accepted _ _ _ =>
        cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
          (simp; rfl)
      | rejected => simp; rfl
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp,
      Function.comp_def]; rfl
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp,
      Function.comp_def]; rfl

omit [SampleableType Pt] in
private theorem spkOracleImplTrackHalted_preserves_b_aux {ℓ : ℕ}
    (qep : ℕ) (s : BitVec 256)
    (qy : (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ)
      (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes)
    {z : ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ)
      (BitVec 512) Bytes).Range qy ×
      GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
      KemFailSessionTrack C.F Bytes}
    (hz : z ∈ support (((spkOracleImplTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s qy).run st).run trk)) :
    z.1.2.b = st.b := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  rcases qy with n | sq
  · change z ∈ support (((liftM (OracleSpec.query
        (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
        fun a => pure (a, trk)) >>= fun p => pure ((p.1, st), p.2)) at hz
    supp_solve [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
  · rw [spkOracleImplTrackHalted_run_inr_aux C K Dh encT decT idA idB qep s
      sq st trk] at hz
    rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) |
        ⟨party, c⟩) | ⟨party, c⟩) | party
    · change z ∈ support (liftM (((transmitRTrackHalted C.F K
        (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT)
        (party, m, optR)).run st).run trk)) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases transmitRTrackHalted_support C.F K (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (party, m, optR) st trk hz with
          hz0 | hz1
      · exact congrArg (fun x => x.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT)
          (.inl (.inl (.inl (.inl (party, m, optR))))) st hz1
    · change z ∈ support (liftM (((challRTrackHalted C.F K
        (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT)
        (party, m0, m1, optR)).run st).run trk)) at hz
      rw [← liftComp_eq_liftM, support_liftComp] at hz
      rcases challRTrackHalted_support C.F K (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT)
          (party, m0, m1, optR) st trk hz with hz0 | hz1
      · exact congrArg (fun x => x.2.b) hz0
      · exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT)
          (.inl (.inl (.inl (.inr (party, m0, m1, optR))))) st hz1
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      supp_solve! [deliverSpk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff]
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      supp_solve! [injectSpk, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff]
    · dsimp only [spkStepTrackRef] at hz
      rcases OracleComp.mem_support_map_peel _ _ hz with ⟨out, hout, rfl⟩
      change out ∈ support
        (liftM (corrR (configRefuseEarlyBobCorr decT encT) party st)) at hout
      rw [← liftComp_eq_liftM, support_liftComp] at hout
      exact oracleImplR_preserves_b (sessionSchemeU P ℓ) 3 qep
        (configRefuseEarlyBobCorr decT encT) (.inr party) st hout

private theorem spkLeakRedHaltedTier1_eval_pub (encPt : Pt → Bytes) (lam : Pt)
    (ℓ q qep : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam
        ℓ q qep).eval (fun _ => A) s =
      spkLeakRedTrackHalted (Pt := Pt) (ℓ := ℓ) K
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        Dh encPt encT decT qep s A := by
  unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let spkImpl : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState Bytes)
      (Plain ℓ) (BitVec 512) Bytes) (SpkTrackHaltedM C.F Pt ℓ) :=
    spkOracleImplTrackHalted P K ℓ Dh encT decT qep s
  let so := fun qy => uncurryStateT (spkImpl qy)
  let enc := spkHaltedEnc (ℓ := ℓ) (Pt := Pt) (F := C.F) s
  let Inv : ℕ → GameState (GhostState Bytes) (Plain ℓ) Bytes ×
      KemFailSessionTrack C.F Bytes → Prop :=
    fun m gst => m ≤ q ∧ SpkHaltedStepInv (ℓ := ℓ) C K (q - m) gst
  have hinitBoth := spkInitHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt)
    C K Dh encPt encT decT idA idB lam s
  have hsim := eval_eq_simulateQ_of_enc
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB
      lam ℓ q qep)
    enc Inv (spkInitHaltedImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB) so
    (fun s₁ b' => pure (s₁.1.b == b' || s₁.1.win)) q s hinitBoth.1
    (fun r hr => ⟨Nat.le_refl q, Nat.sub_self q ▸ hinitBoth.2 r hr⟩)
    (fun n ⟨gs, trk⟩ => by
      change (fun z : (Fin (n + 1) ×
          GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
          KemFailSessionTrack C.F Bytes => (z.1.1, (z.1.2, z.2))) <$>
        (((liftM (OracleSpec.query
          (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, trk)) >>= fun p => pure ((p.1, gs), p.2)) =
        ((liftM (OracleSpec.query
          (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, (gs, trk)))
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
        pure_bind])
    (fun m sq ⟨gs, trk⟩ hs => by
      have hQ : SpkHaltedStepInv (ℓ := ℓ) C K q (gs, trk) :=
        hs.2.mono (by omega)
      have hstep := spkStepHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt)
        C K Dh encPt encT decT idA idB lam q (q - (m + 1)) qep s gs trk sq
        hQ hs.2
      have hinr : (so (.inr sq)).run (gs, trk) =
          (fun z => (z.1.1, (z.1.2, z.2))) <$>
            spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep
              s sq gs trk := by
        dsimp only [so, spkImpl, uncurryStateT, StateT.run_mk]
        exact congrArg (fun m => (fun z => (z.1.1, (z.1.2, z.2))) <$> m)
          (spkOracleImplTrackHalted_run_inr_aux C K Dh encT decT idA idB qep
            s sq gs trk)
      refine ⟨?_, fun r hr => ?_⟩
      · change (do
            let p ← (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
              lam q qep).eval
              (.cons (enc (gs, trk)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq)
                .nil))
            pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) =
          Prod.map id enc <$> (so (.inr sq)).run (gs, trk)
        rw [hstep.1, hinr]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
          pure_bind, Prod.map, id_eq]
        exact bind_congr fun z => congrArg pure
          (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq z.1.1) rfl)
      · rw [hinr, support_map, Set.mem_image] at hr
        rcases hr with ⟨z, hz, rfl⟩
        exact ⟨by omega, (show q - (m + 1) + 1 = q - m by omega) ▸
          hstep.2 z hz⟩)
    (fun s₁ b' _ => by
      dsimp only [spkLeakRedRInProgHaltedReal, Comp.eval]
      simp [orE_eval, boolEq_eval, e2eGsEnc, liftVal, Expr.eval, Expr.v0,
        Expr.v1, enc, spkHaltedEnc])
    (fun _ hmn hn => ⟨by omega, hn.2.mono (by omega)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; unfold spkLeakRedTrackHalted spkInitHaltedImpl
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest =>
    bind_congr fun stA => ?_
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with
        | .A => stA | .B => P.initB ⟨0, ck0, s, rest.1, rest.2⟩, b := b }
  let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F rest.2, [])
  change (do
      let z ← (simulateQ (fun qy => uncurryStateT (spkImpl qy)) A).run
        (initSt, tr₀)
      pure (z.2.1.b == z.1 || z.2.1.win)) =
    (do
      let z ← (((simulateQ spkImpl A).run initSt).run tr₀)
      pure (b == z.1.1 || z.1.2.win))
  rw [simulateQ_uncurryStateT_run spkImpl A initSt tr₀]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr_of_mem_support'
    (((simulateQ spkImpl A).run initSt).run tr₀) fun ⟨⟨b', finalSt⟩, finalTr⟩
      hr => ?_
  have hb_pres : ∀ {α : Type}
      {oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes)
        (Plain ℓ) (BitVec 512) Bytes) α}
      (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (trk : KemFailSessionTrack C.F Bytes)
      (z : (α × GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
        KemFailSessionTrack C.F Bytes),
      z ∈ support (((simulateQ spkImpl oa).run gs).run trk) →
      z.1.2.b = gs.b := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro gs trk z hz0
      simp only [simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz0; subst hz0; rfl
    | query_bind qy mx ih =>
      intro gs trk z hz0
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind,
        mem_support_bind_iff] at hz0
      obtain ⟨⟨⟨u, s'⟩, trk'⟩, hst, hz0⟩ := hz0
      exact (ih u s' trk' z hz0).trans
        (spkOracleImplTrackHalted_preserves_b_aux C K Dh encT decT idA idB
          qep s qy gs trk hst)
  have hbEq : finalSt.b = b := hb_pres initSt tr₀ ((b', finalSt), finalTr) hr
  dsimp only [initSt] at hbEq ⊢; rw [hbEq]

private theorem spkHop2PrgProgHaltedTier1_eval_pub (encPt : Pt → Bytes)
    (lam : Pt) (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q)
    (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB
        lam ℓ q qep k) s A =
    hop2PrgRedKTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encPt encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  funext chall; dsimp only [evalSpkSwapPrgHybrid]
  unfold spkHop2PrgProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte, spkHop2PrgProgHaltedReal]
  let prfReal : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp :=
    fun I => pure ((extractPRF C.F encPt).tag chall.1 I)
  rw [eval_redCoinToPrf
      (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
        q qep k)
      prfReal (fun _ => A) (s, chall),
    redCoinToPrf_hop2GameTrackRed_prgCoinMode C K Dh encPt encT decT idA idB
      lam q qep k,
    hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      prgLiftedMode_evalSpec q qep k s chall A hA]
  rfl

private theorem spkHop2PrfProgHaltedTier1_eval_pub (encPt : Pt → Bytes)
    (lam : Pt) (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q)
    (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB
        lam ℓ q qep k) s A =
    hop2PrfRedKTrackHalted
      (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  dsimp only [evalSpkSwapPrfHybrid]; unfold spkHop2PrfProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte]
  let RG := hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k
  have hinit :
      (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB
        lam k).eval (.cons s .nil) =
      (do
        let r ← hop2Unif (Pt := Pt)
        let c ← hop2Unif (Pt := Pt)
        RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfTrackC, RG, hop2GameTrackRed, prfOracleMode,
      compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]
    simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval,
      wk1Comp_eval]
    rfl
  dsimp only [CostedReduction.eval, spkHop2PrfProgHaltedReal, RG,
    hop2GameTrackRed] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold hop2PrfRedKTrackHalted
  refine bind_congr fun r => bind_congr fun c => ?_
  exact hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    prfOracleMode_evalSpec q qep k s (r, c) A hA

end Tier1SpkEval

/-- **Tier-1 SPK `SpkCostedReds` bundle (`v1SpkHaltedTier1`)**:
uses `spkLeakRedHaltedTier1`, `spkLeakRedUAtomicProg`,
`spkHop2PrgProgHaltedTier1`, and `spkHop2PrfProgHaltedTier1` at
`qepClamp qep q = min qep (q + 4)`. -/
@[expose] def v1SpkHaltedTier1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) : SpkCostedReds Pt ℓ C K Dh encPt encT decT lam :=
  mkSpkCostedRedsHalted
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
      (qepClamp qep q))
    (spkLeakRedUAtomicProg (Pt := Pt) ℓ)
    (fun k => spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT
      idA idB lam ℓ q (qepClamp qep q) k)
    (fun k => spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT
      idA idB lam ℓ q (qepClamp qep q) k)

/-- **Exact `=` agreement of `spkDslMaps (v1SpkHaltedTier1 …)` with
`v1SessionRedsHaltedClamped`** under `Function.Injective encT`,
`ℓ < 10 ^ 6`, and `MakesAtMostQueries X q`. -/
theorem spkDslMaps_v1SpkHaltedTier1_eq_clamped {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ : ℕ) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (hInj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6) :
    let m₁ : SpkMaps Pt ℓ := spkDslMaps
      (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)
    let m₂ : SpkMaps Pt ℓ := spkDslMaps
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).spk
    (∀ s X, MakesAtMostQueries X q → m₁.spkLeakRed s X = m₂.spkLeakRed s X) ∧
    (∀ F, m₁.spkLeakRedU F = m₂.spkLeakRedU F) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, MakesAtMostQueries X q →
      m₁.hop2PrgRedK j s X = m₂.hop2PrgRedK j s X) ∧
    (∀ j < spkSwapHybridCount, ∀ s X, MakesAtMostQueries X q →
      m₁.hop2PrfRedK j s X = m₂.hop2PrfRedK j s X) := by
  intro m₁ m₂
  refine ⟨fun s X hQ => ?_, fun F => ?_, fun j hj s X hQ => ?_,
    fun j hj s X hQ => ?_⟩
  · dsimp only [m₁, m₂, spkDslMaps, evalSpkLeakRed, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_spkLeakRed,
      v1SessionRedsHaltedClamped_spkLeakRed ℓ C K idA idB Dh encPt encT decT
        lam qep q,
      spkLeakRedHaltedTier1_eval_pub C K Dh encT decT idA idB encPt lam ℓ q
        (qepClamp qep q) s X hQ hℓ,
      spkLeakRedRInProgHalted_eval C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) s X hQ hℓ]
  · dsimp only [m₁, m₂, spkDslMaps, evalSpkLeakRedU, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_spkLeakRedU,
      v1SessionRedsHaltedClamped_spkLeakRedU ℓ C K idA idB Dh encPt encT decT
        lam qep q]
  · dsimp only [m₁, m₂, spkDslMaps, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hj,
      v1SessionRedsHaltedClamped_hop2PrgRedK_of_lt ℓ C K idA idB Dh encPt encT
        decT lam qep q hj,
      spkHop2PrgProgHaltedTier1_eval_pub C K Dh encT decT idA idB encPt lam ℓ
        q (qepClamp qep q) j s X hj hQ hℓ,
      spkHop2PrgProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j s X hInj hj hQ hℓ]
  · dsimp only [m₁, m₂, spkDslMaps, v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj,
      v1SessionRedsHaltedClamped_hop2PrfRedK_of_lt ℓ C K idA idB Dh encPt encT
        decT lam qep q hj,
      spkHop2PrfProgHaltedTier1_eval_pub C K Dh encT decT idA idB encPt lam ℓ
        q (qepClamp qep q) j s X hj hQ hℓ,
      spkHop2PrfProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j s X hInj hj hQ hℓ]

end Computational.Proofs.WordRAM.Session.ChainLink
