/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
import Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep
import Computational.Proofs.GameHop.CompDedup

/-!
# Game-Level Coupling for Tracker-Halted Figure 8 Simulation

Proves `SM.run`, `SM.game`, and `simCNoneWinEventHalted` equivalence between
`simFig8ClampSanHalted` and `libsignalToModularSchemeSimHalted` under `MakesAtMostQueries A q`.
-/

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedCoupling

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Params PublicKey IdentityKey GhostState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS lFig8)
open CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C SimFig8C Fig8Comp GhostChain SimState initSim pushChain inReceiveOnlyEpoch
   mkPub toWire onAcceptPure onAnswerPure evalCKClamp_eq_evalCK
   semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook
   simStateCanon simStateCCanon simStateCCanon_idem SimBaseClampInv
   makesAtMostQueries_iff_isGameQuery)
open CryptoGames.Ratchet.LibsignalSimC
  (Kept LibsignalToModularSchemeSimState idHook guardC liftC initSimC
   predictReceive sentEval kDecryptFig8 predictReceiveWithSnapshots
   simRecvC simCorrC)
open CryptoGames.SM
  (GameState RecvResult Record noBobSendInEpoch0 noAliceCorrWhileAliceBelowEpoch10)
open CryptoVerification.LibsignalSpqrV1 (MlKem Bytes)
open CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailSend stepKemFailDeliver)
open Computational.Proofs.GameHop.CompDedup
  (canonComp canonComp_epMgmt canonComp_record run'_simulateQ_eq_of_idem_proj)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
  (simImplCTrackHalted libsignalToModularSchemeSimHalted
   simCNoneWinEventHalted semSendHookHalted simFig8ClampSanHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedEvalStep (semSendHookHalted_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle (simFig8OracleSan)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
  (KeptInv keptInv_send GameSanInv gameSanInv_init gameSanInv_transmitImpl
   gameSanInv_challImpl gameSanInv_deliverImpl gameSanInv_injectImpl gameSanInv_corrImpl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (Fig8G fig8GameImpl semRecvHook_elim simParseRecvC_tryFrom_and_idx
   semHandleHookDedupS_inl_eq semCorrHookTGB_idHook_eq_semCorrHookTGDedup
   simulateQ_runner_eq_of_inv SanInv sanInv_init fig8SanRunner
   semRecvHook_sanInv_gen semCorrHookTGDedup_sanInv
   modify_mem_inv getD_mem_of_findIdx?_eq_some
   simulateQ_fig8GameImpl_liftProb simulateQ_fig8GameImpl_transmitQuery
   simulateQ_fig8GameImpl_challQuery simulateQ_fig8GameImpl_deliverQuery
   simulateQ_fig8GameImpl_injectQuery simulateQ_fig8GameImpl_corrQuery)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (fig8IdSemHook fig8StTruncSkOpt fig8StTruncSkOpt_eq_self semCorrHookTG semCorrHookTGDedup
   simFig8OracleTG simFig8OracleTGDedup
   semHandleHookDedup_simStateCCanon' semHandleHook_simStateCCanon'
   semCorrHookTG_canon_both semRecvHook_idHook_eq
   epMgmt_epoch_trans lFig8_send_bounds_skip lFig8_receive_bounds_skip)

section HaltedPrivate

set_option linter.unusedSectionVars false

private abbrev SimSt (PQ Pt : Type) (ℓ : ℕ) := LibsignalToModularSchemeSimState PQ Pt ℓ
private abbrev SMSpec (PQ : Type) (ℓ : ℕ) :=
  CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes
private abbrev Fig8Cfg (ℓ : ℕ) := CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)
private abbrev Fig8Scheme (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
private abbrev idOfP {PQ : Type} (P : Params PQ (BitVec 512)) : Party → IdentityKey :=
  fun R => if R == Party.A then P.idA else P.idB
private abbrev lFig8P {PQ Pt : Type} [Zero Pt] (ℓ : ℕ) (P : Params PQ (BitVec 512))
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  lFig8 Dh encPt P.C P.codec ℓ encT (idOfP P) 25000 lam
private abbrev lFSP {PQ Pt : Type} (ℓ : ℕ) (P : Params PQ (BitVec 512)) (encT : Pt → PublicKey) :=
  lFS P.C P.codec ℓ encT (idOfP P) 25000
private abbrev idSem {Pt : Type} {ℓ : ℕ} :=
  fig8IdSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ) none
private abbrev runG {Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (qep : ℕ) (cfg : Fig8Cfg ℓ)
    (m : Fig8Comp Pt ℓ α) (gs : Fig8G Pt ℓ) : ProbComp (α × Fig8G Pt ℓ) :=
  (simulateQ (fig8GameImpl fig qep cfg) m).run gs

private theorem stateT_mk_run {σ : Type} {M : Type → Type} {α : Type}
    (f : σ → M (α × σ)) (s : σ) : (StateT.mk f).run s = f s := rfl
private theorem stateT_liftProb_run {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun a => pure (a, s)) := rfl

private theorem mem_st_pure {σ α : Type} {a a' : α} {s s' : σ}
    (h : (a', s') ∈ support ((pure a : StateT σ ProbComp α).run s)) : a' = a ∧ s' = s := by
  simpa only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem mem_st_set_pure {σ α : Type} {a a' : α} {s s₁ s' : σ}
    (h : (a', s') ∈ support ((set s₁ >>= fun _ => (pure a : StateT σ ProbComp α)).run s)) :
    a' = a ∧ s' = s₁ := by
  simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem mem_sim_pure {Pt σ α : Type} [DecidableEq Pt] {ℓ : ℕ}
    {fig : Fig8Scheme Pt ℓ} {qep : ℕ} {cfg : Fig8Cfg ℓ}
    {a a' : α} {s s' : σ} {gs gs' : Fig8G Pt ℓ}
    (h : ((a', s'), gs') ∈ support (runG fig qep cfg (pure (a, s)) gs)) :
    a' = a ∧ s' = s ∧ gs' = gs := by
  simp only [runG, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem mem_sim_pure_fst {Pt σ τ α : Type} [DecidableEq Pt] {ℓ : ℕ}
    {fig : Fig8Scheme Pt ℓ} {qep : ℕ} {cfg : Fig8Cfg ℓ}
    {a a' : α} {s s' : σ} {u u' : τ} {gs gs' : Fig8G Pt ℓ}
    (h : ((a', s', u'), gs') ∈ support (runG fig qep cfg (pure (a, s, u)) gs)) :
    s' = s ∧ gs' = gs := by
  rcases mem_sim_pure h with ⟨_, hst, rfl⟩; exact ⟨congrArg Prod.fst hst, rfl⟩

private theorem simulateQ_fig8GameImpl_inl_halted {PQ Pt τ : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (qep : ℕ) (cfg : Fig8Cfg ℓ) (n : ℕ)
    (sC : SimSt PQ Pt ℓ) (tr : τ) (gs : Fig8G Pt ℓ) :
    runG fig qep cfg
      ((fun (a, sC') => (a, (sC', tr))) <$>
        (StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
          StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC) gs =
      (query (spec := unifSpec) n >>= fun u => pure ((u, (sC, tr)), gs)) := by
  have h : (fun (a, sC') => (a, (sC', tr))) <$>
      (StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
        StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC =
      (liftM ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, (sC, tr))) :
        Fig8Comp Pt ℓ _) := by
    change (fun (a, sC') => (a, (sC', tr))) <$>
      (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n) >>=
          fun u => pure (u, sC)) = _
    rw [map_bind, liftM_bind]; exact bind_congr fun _ => rfl
  rw [runG, h, simulateQ_fig8GameImpl_liftProb, bind_assoc]; exact bind_congr fun _ => by simp

private theorem mem_sim_recv_dedup_elim {PQ Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {fig : Fig8Scheme Pt ℓ} {qep : ℕ} {cfg : Fig8Cfg ℓ}
    {m : Fig8Comp Pt ℓ (Option (RecvResult (Plain ℓ)) × (SimSt PQ Pt ℓ × Unit))}
    {gs : Fig8G Pt ℓ} {Inv : SimSt PQ Pt ℓ → Fig8G Pt ℓ → Prop}
    (hm : ∀ z ∈ support (runG fig qep cfg m gs), Inv z.1.2.1 z.2) :
    (∀ y ∈ support (runG fig qep cfg
        (Prod.map id Prod.fst <$> (m >>= fun z => pure () >>= fun ex₂ =>
          pure (z.1, z.2.1, ex₂))) gs), Inv y.1.2 y.2) ∧
    (∀ y ∈ support (runG fig qep cfg (Prod.map id Prod.fst <$> m) gs), Inv y.1.2 y.2) := by
  constructor
  · intro y hy
    simp only [runG, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq,
      simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; exact hm z hz
  · intro y hy
    rw [runG, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy; exact hm z hz

variable {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  {P : Params PQ (BitVec 512)} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private def wrapHaltedOracle (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (base : QueryImpl (unifSpec + SMSpec PQ ℓ) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ))) :
    QueryImpl (unifSpec + SMSpec PQ ℓ)
      (StateT (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ)) :=
  let TrM := StateT (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ)
  let liftB {α : Type} (m : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α) : TrM α :=
    StateT.mk fun (sC, tr) => (fun (a, sC') => (a, (sC', tr))) <$> m.run sC
  let c : QueryImpl unifSpec TrM := fun n => liftB (base (.inl n))
  let i₁ : QueryImpl ((Party × Plain ℓ × Option (BitVec 512)) →ₒ Option Bytes) TrM :=
    fun ⟨Q, m, r⟩ => StateT.mk fun st => semSendHookHalted P K Dh encPt encT lam qep st Q m none r
  let i₂ : QueryImpl ((Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) →ₒ Option Bytes) TrM :=
    fun ⟨Q, m₀, m₁, r⟩ => StateT.mk fun st =>
      semSendHookHalted P K Dh encPt encT lam qep st Q m₀ (some m₁) r
  let i₃ : QueryImpl ((Party × Bytes) →ₒ Option (RecvResult (Plain ℓ))) TrM :=
    fun ⟨Q, w⟩ => StateT.mk fun (sC, tr) => do
      let j? := sC.base.honest.reverse.findIdx?
        (fun wc => wc.1 == (w : List (BitVec 8)) && Party.senderOf wc.2.1.1 == Q.other)
      let (res, sC') ← (base (.inr (.inl (.inl (.inr (Q, w)))))).run sC
      let tr' := match res, j? with
        | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
        | _, _ => tr
      return (res, (sC', tr'))
  let i₄ : QueryImpl ((Party × Bytes) →ₒ Option (RecvResult (Plain ℓ))) TrM :=
    fun q => liftB (base (.inr (.inl (.inr q))))
  let i₅ : QueryImpl (Party →ₒ Option (GhostState PQ)) TrM := fun q => liftB (base (.inr (.inr q)))
  HAdd.hAdd c (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅)

private def simFig8OracleTGDedupHalted (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none) :=
  wrapHaltedOracle P K Dh encPt encT lam qep
    (simFig8OracleTGDedup (PQC := BitVec 512) (ℓ := ℓ) P Dh encPt encT decT lam qep B B_skip?)

private def simFig8OracleTGHalted (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B : ℕ) (B_skip? : Option ℕ := none) :=
  wrapHaltedOracle P K Dh encPt encT lam qep
    (simFig8OracleTG (PQC := BitVec 512) (ℓ := ℓ) P Dh encPt encT decT lam qep B B_skip?)

private def simFig8ClampOfHalted (P : Params PQ (BitVec 512))
    (O : QueryImpl (unifSpec + SMSpec PQ ℓ)
      (StateT (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ)))
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    Fig8Comp Pt ℓ Bool := do
  let pqrKey ← (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) : Fig8Comp Pt ℓ (BitVec 256))
  (simulateQ O A).run'
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), initKemFailTrack P.C.F pqrKey)

private theorem sm_run_simFig8ClampOfHalted_eq_of_inv
    (fig : Fig8Scheme Pt ℓ) (qep : ℕ) (cfg : Fig8Cfg ℓ) (b : Bool)
    (O₁ O₂ : QueryImpl (unifSpec + SMSpec PQ ℓ)
      (StateT (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ)))
    (hinl₁ : ∀ n sC tr gs,
      runG fig qep cfg ((O₁ (.inl n)).run (sC, tr)) gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, (sC, tr)), gs)))
    (hinl₂ : ∀ n sC tr gs,
      runG fig qep cfg ((O₂ (.inl n)).run (sC, tr)) gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, (sC, tr)), gs)))
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (Inv : ℕ → SimSt PQ Pt ℓ → Fig8G Pt ℓ → Prop)
    (hinit : ∀ (k : BitVec 256 × BitVec 256) (pqrKey : BitVec 256),
      Inv q (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
        (CryptoGames.SM.initState fig k b))
    (hstepEq : ∀ m t sC tr gs, Inv (m + 1) sC gs →
      runG fig qep cfg ((O₁ (.inr t)).run (sC, tr)) gs =
        runG fig qep cfg ((O₂ (.inr t)).run (sC, tr)) gs)
    (hstepInv : ∀ m t sC tr gs, Inv (m + 1) sC gs →
      ∀ x ∈ support (runG fig qep cfg ((O₂ (.inr t)).run (sC, tr)) gs), Inv m x.1.2.1 x.2) :
    CryptoGames.SM.run fig 3 (qep + 1) cfg b (simFig8ClampOfHalted P O₁ A) =
      CryptoGames.SM.run fig 3 (qep + 1) cfg b (simFig8ClampOfHalted P O₂ A) := by
  have hqP := (makesAtMostQueries_iff_isGameQuery A q).mp hq
  unfold CryptoGames.SM.run simFig8ClampOfHalted; refine bind_congr fun k => ?_
  change runG fig qep cfg _ (CryptoGames.SM.initState fig k b) =
    runG fig qep cfg _ (CryptoGames.SM.initState fig k b)
  simp only [runG, simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc,
    pure_bind, StateT.run'_eq, simulateQ_map, StateT.run_map]
  refine bind_congr fun pqrKey => congrArg (Functor.map (Prod.map Prod.fst id)) ?_
  exact simulateQ_runner_eq_of_inv (fig8GameImpl fig qep cfg) O₁ O₂
    (fun n st gs => hinl₁ n st.1 st.2 gs) (fun n st gs => hinl₂ n st.1 st.2 gs)
    (fun m st gs => Inv m st.1 gs) (fun m t st gs h => hstepEq m t st.1 st.2 gs h)
    (fun m t st gs h => hstepInv m t st.1 st.2 gs h) A q hqP
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), initKemFailTrack P.C.F pqrKey)
    (CryptoGames.SM.initState fig k b) (hinit k pqrKey)

private theorem semSendHookHalted_mem_elim {qep : ℕ} {cfg : Fig8Cfg ℓ}
    {sC : SimSt PQ Pt ℓ} {tr : KemFailTrackState P.C.F} {gs : Fig8G Pt ℓ}
    {Q : Party} {m₀ : Plain ℓ} {chal : Option (Plain ℓ)} {r : Option (BitVec 512)}
    {out₁ sC₁ tr₁ gs₁}
    (hx : ((out₁, sC₁, tr₁), gs₁) ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
      (semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m₀ chal r) gs))
    {R : Prop} (hKeep : sC₁ = sC → gs₁ = gs → R)
    (hStep : ∀ s₁ rc pq' pub (res : Option (Fig8C Pt)),
      sC.base.mir.epMgmt 3 qep Q r.isSome = some s₁ →
      (match chal with
       | none => (res, gs₁) ∈ support ((CryptoGames.SM.transmitImpl
           (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) (Q, (pub, m₀), rc)).run gs)
       | some m₁ => (res, gs₁) ∈ support ((CryptoGames.SM.challImpl
           (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg (Q, (pub, m₀), (pub, m₁), rc)).run gs)) →
      (res = none → sC₁ = sC → R) ∧
      (∀ c, res = some c →
        let pn := if s₁.epoch Q ≠ sC.base.mir.epoch Q then
          BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
        let rec' : Record (Plain ℓ) (List (BitVec 8)) :=
          ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m₀, toWire c⟩
        sC₁.base = { sC.base with
          mir := s₁.record 3 Q () rec' chal.isSome,
          pq := Function.update sC.base.pq Q pq',
          pn := Function.update sC.base.pn Q pn,
          honest := (toWire c, c) :: sC.base.honest } →
        sC₁.kept = Function.update sC.kept Q
          (Kept.send (fig := lFig8P ℓ P Dh encPt encT lam) (sC.kept Q)) →
        R)) : R := by
  let fig := lFig8P ℓ P Dh encPt encT lam
  have hLift : ∀ {α β : Type} (p : ProbComp α) (k : α → Fig8Comp Pt ℓ β) {x},
      x ∈ support (runG fig qep cfg ((liftM p : Fig8Comp Pt ℓ α) >>= k) gs) →
      ∃ a, x ∈ support (runG fig qep cfg (k a) gs) := by
    intro α β p k x h
    dsimp only [runG] at h ⊢
    rw [simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc] at h
    simp only [pure_bind, mem_support_bind_iff] at h
    exact ⟨h.choose, h.choose_spec.2⟩
  have hDrawRq : ∀ {β : Type} (p512 : ProbComp (BitVec 512)) (k : BitVec 512 → Fig8Comp Pt ℓ β) {x},
      x ∈ support (runG fig qep cfg
        ((match r with | some rq => pure rq | none => (liftM p512 : Fig8Comp Pt ℓ _)) >>= k) gs) →
      ∃ rq, x ∈ support (runG fig qep cfg (k rq) gs) := by
    intro β p512 k x h
    cases r with
    | none => exact hLift p512 k h
    | some rq₀ => dsimp only [runG] at h ⊢; rw [pure_bind] at h; exact ⟨rq₀, h⟩
  have hDrawRc : ∀ {β : Type} (p256 : ProbComp (BitVec 256)) (k : Option (BitVec 256) → Fig8Comp Pt ℓ β) {x},
      x ∈ support (runG fig qep cfg
        ((match r with | some _ => some <$> (liftM p256 : Fig8Comp Pt ℓ _) | none => pure none) >>= k) gs) →
      ∃ rc, x ∈ support (runG fig qep cfg (k rc) gs) := by
    intro β p256 k x h
    cases r with
    | none => dsimp only [runG] at h ⊢; rw [pure_bind] at h; exact ⟨none, h⟩
    | some _ =>
      dsimp only [runG] at h ⊢; rw [bind_map_left] at h
      obtain ⟨rc₀, h⟩ := hLift p256 _ h; exact ⟨some rc₀, h⟩
  have hKeep' : ∀ {a : Option Bytes} {tr₀ : KemFailTrackState P.C.F},
      ((out₁, sC₁, tr₁), gs₁) ∈ support (runG fig qep cfg (pure (a, sC, tr₀)) gs) → R := by
    intro a tr₀ h
    rcases mem_sim_pure_fst h with ⟨hs, rfl⟩
    exact hKeep hs rfl
  rw [semSendHookHalted_eq] at hx
  by_cases href : (sC.base.stopped || sC.base.mir.win || !noBobSendInEpoch0 sC.base.mir Q) = true <;>
    simp only [href, ↓reduceIte, Bool.false_eq_true] at hx
  · exact hKeep' hx
  · rcases hep : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁ <;> simp only [hep] at hx
    · exact hKeep' hx
    · by_cases hch : (chal.isSome && !s₁.safeCh 3 Q) = true <;>
        simp only [hch, ↓reduceIte, Bool.false_eq_true] at hx
      · exact hKeep' hx
      · obtain ⟨rq, hx⟩ := hDrawRq ($ᵗ BitVec 512) _ hx
        by_cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome = true <;>
          simp only [hcand, ↓reduceIte, Bool.false_eq_true] at hx
        · exact hKeep' hx
        · obtain ⟨rc, hx⟩ := hDrawRc ($ᵗ BitVec 256) _ hx
          rcases hmk : mkPub (P := P) sC.base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;>
            simp only [hmk] at hx
          · exact hKeep' hx
          · rcases chal with _ | m₁ <;>
              (simp only [runG, simulateQ_bind, StateT.run_bind,
                 simulateQ_fig8GameImpl_transmitQuery, simulateQ_fig8GameImpl_challQuery,
                 mem_support_bind_iff] at hx
               obtain ⟨⟨res, gs'⟩, hq, hEq⟩ := hx
               rcases res with _ | c <;> rcases mem_sim_pure_fst hEq with ⟨hs, rfl⟩
               · exact (hStep s₁ rc pq' pub none hep hq).1 rfl hs
               · exact (hStep s₁ rc pq' pub (some c) hep hq).2 c rfl
                   (congrArg LibsignalToModularSchemeSimState.base hs)
                   (congrArg LibsignalToModularSchemeSimState.kept hs))

private theorem wrapHaltedOracle_step_inv {qep : ℕ} {cfg : Fig8Cfg ℓ}
    (base : QueryImpl (unifSpec + SMSpec PQ ℓ) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ)))
    (InvPost : SimSt PQ Pt ℓ → Fig8G Pt ℓ → Prop)
    (t : (SMSpec PQ ℓ).Domain) (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ)
    (hSend : ∀ Q m₀ chal r, ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m₀ chal r) gs),
      InvPost x.1.2.1 x.2)
    (hDel : ∀ Q w y, y ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        ((base (.inr (.inl (.inl (.inr (Q, w)))))).run sC) gs) → InvPost y.1.2 y.2)
    (hInj : ∀ Q w y, y ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        ((base (.inr (.inl (.inr (Q, w))))).run sC) gs) → InvPost y.1.2 y.2)
    (hCorr : ∀ Q y, y ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        ((base (.inr (.inr Q))).run sC) gs) → InvPost y.1.2 y.2) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        ((wrapHaltedOracle P K Dh encPt encT lam qep base (.inr t)).run (sC, tr)) gs),
      InvPost x.1.2.1 x.2 := by
  intro x hx
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hSend Q m₀ none r x hx
  · exact hSend Q m₀ (some m₁) r x hx
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr] at hx
    rw [stateT_mk_run] at hx
    simp only [runG, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact hDel Q w y hy
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr] at hx
    rw [stateT_mk_run, runG, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact hInj Q w y hy
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inr] at hx
    rw [stateT_mk_run, runG, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact hCorr Q y hy

private theorem semSendHookHalted_sanInv {q m qep : ℕ} {cfg : Fig8Cfg ℓ}
    (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (hInv : SanInv q (m + 1) sC gs) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m₀ chal r) gs),
      SanInv q m x.1.2.1 x.2 := by
  rintro ⟨⟨out₁, sC₁, tr₁⟩, gs₁⟩ hx; have hInv0 := hInv.mono (Nat.le_succ m)
  refine semSendHookHalted_mem_elim hx (fun hs hg => hs ▸ hg ▸ hInv0) fun s₁ rc pq' pub res _ hq => ?_
  have hG : GameSanInv q m gs₁ ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
    cases chal with
    | none => exact gameSanInv_transmitImpl hInv.hgame hq
    | some _ => exact gameSanInv_challImpl hInv.hgame hq
  refine ⟨fun _ hs => hs ▸ ⟨hG.1, hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩,
    fun c hres hbase hk => ⟨hG.1, fun R => ?_, ?_, fun wc hwc => ?_⟩⟩
  · rw [hk]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      exact (keptInv_send (hInv.hkept R)).mono (Nat.mul_le_mul_left 25000 (by omega))
    · simp only [Function.update_of_ne hR]; exact hInv0.hkept R
  · rw [hbase]; exact hInv0.hchains
  · rw [hbase] at hwc; rcases List.mem_cons.mp hwc with rfl | hwc
    · exact hG.2 c hres
    · exact hInv0.hhonest wc hwc

private theorem wrapHaltedOracle_inl (fig : Fig8Scheme Pt ℓ) (qep : ℕ) (cfg : Fig8Cfg ℓ)
    (base : QueryImpl (unifSpec + SMSpec PQ ℓ) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ)))
    (hbase : ∀ n, base (.inl n) = StateT.lift (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)))
    (n : ℕ) (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ) :
    runG fig qep cfg ((wrapHaltedOracle P K Dh encPt encT lam qep base (.inl n)).run (sC, tr)) gs =
      (query (spec := unifSpec) n >>= fun u => pure ((u, (sC, tr)), gs)) := by
  change runG fig qep cfg ((fun (a, sC') => (a, (sC', tr))) <$> (base (.inl n)).run sC) gs = _
  rw [hbase n]; exact simulateQ_fig8GameImpl_inl_halted fig qep cfg n sC tr gs

private theorem wrapHaltedOracle_step_eq (qep : ℕ)
    (base₁ base₂ : QueryImpl (unifSpec + SMSpec PQ ℓ) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ)))
    (t : (SMSpec PQ ℓ).Domain) (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (hDel : ∀ Q w, (base₁ (.inr (.inl (.inl (.inr (Q, w)))))).run sC =
      (base₂ (.inr (.inl (.inl (.inr (Q, w)))))).run sC)
    (hInj : ∀ Q w, (base₁ (.inr (.inl (.inr (Q, w))))).run sC =
      (base₂ (.inr (.inl (.inr (Q, w))))).run sC)
    (hCorr : ∀ Q, (base₁ (.inr (.inr Q))).run sC = (base₂ (.inr (.inr Q))).run sC) :
    (wrapHaltedOracle P K Dh encPt encT lam qep base₁ (.inr t)).run (sC, tr) =
      (wrapHaltedOracle P K Dh encPt encT lam qep base₂ (.inr t)).run (sC, tr) := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr]
    rw [stateT_mk_run, stateT_mk_run, hDel Q w]
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr]
    rw [stateT_mk_run, stateT_mk_run, hInj Q w]
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inr]
    rw [stateT_mk_run, stateT_mk_run, hCorr Q]

private theorem sm_run_simFig8ClampSanHalted_eq_tgDedup (qep B T Kc Bsk : ℕ)
    (cfg : Fig8Cfg ℓ) (b : Bool) {q : ℕ}
    {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q) (hT : 25000 * q ≤ T) (hKc : 25001 * q ≤ Kc) :
    CryptoGames.SM.run (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg b
      (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg b (simFig8ClampOfHalted P
      (simFig8OracleTGDedupHalted P K Dh encPt encT decT lam qep B (some Bsk)) A) := by
  let fig := lFig8P ℓ P Dh encPt encT lam
  let baseSan := simFig8OracleSan (PQC := BitVec 512) (ℓ := ℓ) P Dh encPt encT decT lam qep B T Kc Bsk
  let baseDed := simFig8OracleTGDedup (PQC := BitVec 512) (ℓ := ℓ) P Dh encPt encT decT lam qep B (some Bsk)
  change CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampOfHalted P (wrapHaltedOracle P K Dh encPt encT lam qep baseSan) A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampOfHalted P (wrapHaltedOracle P K Dh encPt encT lam qep baseDed) A)
  refine sm_run_simFig8ClampOfHalted_eq_of_inv fig qep cfg b
    (wrapHaltedOracle P K Dh encPt encT lam qep baseSan)
    (wrapHaltedOracle P K Dh encPt encT lam qep baseDed)
    (wrapHaltedOracle_inl fig qep cfg baseSan fun _ => rfl)
    (wrapHaltedOracle_inl fig qep cfg baseDed fun _ => rfl)
    hq (SanInv q) (fun k pqrKey => sanInv_init P Dh encPt encT lam q k pqrKey b) ?_ ?_
  · intro m t sC tr gs hInv; have hm1 : m + 1 ≤ q := hInv.hgame.hm
    exact congrArg (fun m => runG fig qep cfg m gs) (wrapHaltedOracle_step_eq qep baseSan baseDed t sC tr
      (fun Q w => congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
        idSem qep (.inl (.inr (Q, w))) sC () (by omega) hInv.hkept (by omega)
        fun R g hg => by have := hInv.hchains R g hg; omega))
      (fun Q w => congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT decT lam
        idSem qep (.inr (Q, w)) sC () (by omega) hInv.hkept (by omega)
        fun R g hg => by have := hInv.hchains R g hg; omega))
      (fun Q => semCorrHookTGB_idHook_eq_semCorrHookTGDedup P Dh encT Bsk sC Q))
  · intro m t sC tr gs hInv
    exact wrapHaltedOracle_step_inv _ (SanInv q m) t sC tr gs
      (fun Q m₀ chal r => semSendHookHalted_sanInv sC tr gs Q m₀ chal r hInv)
      (fun Q w y hy => by
        dsimp only [baseDed, simFig8OracleTGDedup] at hy; rw [stateT_mk_run] at hy
        exact (mem_sim_recv_dedup_elim (semRecvHook_sanInv_gen
          (fig8SanRunner P Dh encPt encT lam qep q cfg) P Dh encPt encT decT lam sC () gs Q w true hInv)).1 y hy)
      (fun Q w y hy => by
        dsimp only [baseDed, simFig8OracleTGDedup] at hy; rw [stateT_mk_run] at hy
        exact (mem_sim_recv_dedup_elim (semRecvHook_sanInv_gen
          (fig8SanRunner P Dh encPt encT lam qep q cfg) P Dh encPt encT decT lam sC () gs Q w false hInv)).2 y hy)
      (fun Q y hy => semCorrHookTGDedup_sanInv P Dh encPt encT lam (some Bsk) cfg sC gs Q hInv y hy)

private theorem semSendHookHalted_simStateCCanon (qep : ℕ)
    (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        semSendHookHalted P K Dh encPt encT lam qep (simStateCCanon sC, tr) Q m₀ chal r =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m₀ chal r := by
  have hidem : ∀ (a : Option Bytes) (tr₀ : KemFailTrackState P.C.F),
      Prod.map id (Prod.map simStateCCanon id) <$>
        (pure (a, ({ sC with base := { sC.base with mir := canonComp sC.base.mir } }, tr₀)) :
          Fig8Comp Pt ℓ _) =
      Prod.map id (Prod.map simStateCCanon id) <$> pure (a, (sC, tr₀)) := fun _ _ => by
    simp only [map_pure, Prod.map_apply, id_eq]
    exact congrArg pure (congrArg _ (Prod.ext (simStateCCanon_idem sC) rfl))
  rw [semSendHookHalted_eq, semSendHookHalted_eq]; dsimp only [simStateCCanon, simStateCanon]
  by_cases href : (sC.base.stopped || sC.base.mir.win || !noBobSendInEpoch0 sC.base.mir Q) = true
  · have href' : (sC.base.stopped || (canonComp sC.base.mir).win ||
        !noBobSendInEpoch0 (canonComp sC.base.mir) Q) = true := href
    simp only [href, href', ↓reduceIte]; exact hidem none tr
  · have href' : ¬ (sC.base.stopped || (canonComp sC.base.mir).win ||
        !noBobSendInEpoch0 (canonComp sC.base.mir) Q) = true := href
    simp only [href, href', Bool.false_eq_true, ↓reduceIte,
      (canonComp_epMgmt sC.base.mir 3 qep Q r.isSome).symm]
    rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | sR
    · simp only [Option.map_none]; exact hidem none tr
    · simp only [Option.map_some, show (canonComp sR).safeCh 3 Q = sR.safeCh 3 Q from rfl]
      by_cases hch : (chal.isSome && !sR.safeCh 3 Q) = true
      · simp only [hch, ↓reduceIte]; exact hidem none tr
      · simp only [hch, Bool.false_eq_true, ↓reduceIte, map_bind]; refine bind_congr fun rq => ?_
        by_cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome = true
        · simp only [hcand, ↓reduceIte]; exact hidem none _
        · simp only [hcand, Bool.false_eq_true, ↓reduceIte, map_bind]; refine bind_congr fun rc => ?_
          simp only [show mkPub (P := P) { sC.base with mir := canonComp sC.base.mir } Q rq _ =
              mkPub (P := P) sC.base Q rq _ from rfl,
            show (canonComp sR).epoch = sR.epoch from rfl, show (canonComp sR).idx = sR.idx from rfl,
            show (canonComp sC.base.mir).epoch = sC.base.mir.epoch from rfl,
            show (canonComp sC.base.mir).idx = sC.base.mir.idx from rfl]
          rcases mkPub (P := P) sC.base Q rq
              (if sR.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
          · exact hidem none _
          · simp only [map_bind]; refine bind_congr fun res => ?_
            rcases res with _ | c
            · exact hidem none _
            · simp only [map_pure, Prod.map_apply, id_eq]; congr 2; refine Prod.ext ?_ rfl
              unfold simStateCCanon simStateCanon; dsimp only
              rw [(canonComp_record sR 3 Q ()
                ⟨⟨Q, sR.epoch Q, sR.idx Q + 1⟩, m₀, toWire c⟩ chal.isSome).symm]

private theorem wrapHaltedOracle_simStateCCanon (qep : ℕ)
    (base₁ base₂ : QueryImpl (unifSpec + SMSpec PQ ℓ) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ)))
    (hbase : ∀ t sC,
      Prod.map id simStateCCanon <$> (base₁ t).run sC =
        Prod.map id simStateCCanon <$> (base₂ t).run (simStateCCanon sC))
    (q : (unifSpec + SMSpec PQ ℓ).Domain) (s : SimSt PQ Pt ℓ × KemFailTrackState P.C.F) :
    Prod.map id (Prod.map simStateCCanon id) <$>
        (wrapHaltedOracle P K Dh encPt encT lam qep base₁ q).run s =
      Prod.map id (Prod.map simStateCCanon id) <$>
        (wrapHaltedOracle P K Dh encPt encT lam qep base₂ q).run (Prod.map simStateCCanon id s) := by
  rcases s with ⟨sC, tr⟩
  have hlift : ∀ {α : Type} (m₁ m₂ : Fig8Comp Pt ℓ (α × SimSt PQ Pt ℓ)),
      Prod.map id simStateCCanon <$> m₁ = Prod.map id simStateCCanon <$> m₂ →
      Prod.map id (Prod.map simStateCCanon id) <$> ((fun (a, sC') => (a, (sC', tr))) <$> m₁) =
        Prod.map id (Prod.map simStateCCanon id) <$> ((fun (a, sC') => (a, (sC', tr))) <$> m₂) := by
    intro α m₁ m₂ hm
    have hc : ∀ (m : Fig8Comp Pt ℓ (α × SimSt PQ Pt ℓ)),
        Prod.map id (Prod.map simStateCCanon id) <$> ((fun (a, sC') => (a, (sC', tr))) <$> m) =
          (fun (a, sC') => (a, (sC', tr))) <$> (Prod.map id simStateCCanon <$> m) :=
      fun _ => by simp only [Functor.map_map]; rfl
    rw [hc, hc, hm]
  rcases q with n | ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hlift _ _ (hbase (.inl n) sC)
  · exact (semSendHookHalted_simStateCCanon qep sC tr Q m₀ none r).symm
  · exact (semSendHookHalted_simStateCCanon qep sC tr Q m₀ (some m₁) r).symm
  · dsimp only [wrapHaltedOracle, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr,
      Prod.map_apply, id_eq]; rw [stateT_mk_run, stateT_mk_run]; dsimp only
    rw [show (simStateCCanon sC).base.honest = sC.base.honest from rfl]
    generalize sC.base.honest.reverse.findIdx?
      (fun wc => wc.1 == (w : List (BitVec 8)) && Party.senderOf wc.2.1.1 == Q.other) = j?
    let f : Option (RecvResult (Plain ℓ)) × SimSt PQ Pt ℓ →
        Option (RecvResult (Plain ℓ)) × (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) := fun x =>
      (x.1, (x.2, match x.1, j? with
        | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j | _, _ => tr))
    have h1 := congrArg (f <$> ·) (hbase (.inr (.inl (.inl (.inr (Q, w))))) sC)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map, id_eq] at h1
    rw [map_bind, map_bind]
    refine (bind_congr fun ⟨res, _⟩ => ?_).trans (h1.trans (bind_congr fun ⟨res, _⟩ => ?_)) <;>
      (simp only [map_pure, Prod.map_apply, id_eq, f]
       rcases res with _ | r
       · cases j? <;> rfl
       · cases r <;> cases j? <;> rfl)
  · exact hlift _ _ (hbase (.inr (.inl (.inr (Q, w)))) sC)
  · exact hlift _ _ (hbase (.inr (.inr Q)) sC)

private theorem simFig8ClampOfHalted_tgDedup_eq_tg (qep B : ℕ) (B_skip? : Option ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    simFig8ClampOfHalted P (simFig8OracleTGDedupHalted P K Dh encPt encT decT lam qep B B_skip?) A =
    simFig8ClampOfHalted P (simFig8OracleTGHalted P K Dh encPt encT decT lam qep B B_skip?) A := by
  unfold simFig8ClampOfHalted
  have hcomm : ∀ {t : (SMSpec PQ ℓ).Domain}
      (oa : Fig8Comp Pt ℓ ((SMSpec PQ ℓ).Range t × (SimSt PQ Pt ℓ × Unit))),
      Prod.map id simStateCCanon <$> (Prod.map id Prod.fst <$> oa) =
        Prod.map id Prod.fst <$> (Prod.map id (Prod.map simStateCCanon id) <$> oa) :=
    fun _ => by simp [Functor.map_map, Prod.map]
  refine bind_congr fun pqrKey => run'_simulateQ_eq_of_idem_proj
    (simFig8OracleTGDedupHalted P K Dh encPt encT decT lam qep B B_skip?)
    (simFig8OracleTGHalted P K Dh encPt encT decT lam qep B B_skip?)
    (Prod.map (simStateCCanon (PQ := PQ) (Pt := Pt) (ℓ := ℓ))
      (id : KemFailTrackState P.C.F → KemFailTrackState P.C.F)) ?_ ?_ A rfl <;>
    (intro q s; refine wrapHaltedOracle_simStateCCanon qep _ _ (fun t sC₀ => ?_) q s
     rcases t with n | (t₀ | Q)
     · simp [simFig8OracleTGDedup, simFig8OracleTG, StateT.run_lift, Prod.map, simStateCCanon_idem]
     · first
       | exact (hcomm _).trans ((congrArg (Functor.map (Prod.map id Prod.fst))
           (semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam idSem qep B (.inl t₀) sC₀ ())).trans (hcomm _).symm)
       | exact (hcomm _).trans ((congrArg (Functor.map (Prod.map id Prod.fst))
           (semHandleHook_simStateCCanon' P Dh encPt encT decT lam idSem qep B (.inl t₀) sC₀ ())).trans (hcomm _).symm)
     · first
       | exact (semCorrHookTG_canon_both P Dh encT B_skip? sC₀ Q).1
       | exact (semCorrHookTG_canon_both P Dh encT B_skip? sC₀ Q).2)

private theorem liftC_idHook_run {α : Type} (x : Fig8Comp Pt ℓ α) (sC : SimSt PQ Pt ℓ) :
    (liftC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (H := idHook) x).run sC =
      (x >>= fun a => pure (a, sC)) := rfl

private theorem semCorrHookTG_simImpl_eq {q m qep Bsk : ℕ} {cfg : Fig8Cfg ℓ}
    (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ) (Q : Party)
    (hBsk : 25000 * q ≤ Bsk) (hg : GameSanInv q (m + 1) gs) :
    runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
      ((fun (a, sC') => (a, (sC', tr))) <$>
        semCorrHookTG (PQC := BitVec 512) P Dh encT (some Bsk) sC Q) gs =
    runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
      ((fun (a, sC') => (a, (sC', tr))) <$>
        (guardC (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q)).run sC) gs := by
  by_cases hstop : sC.base.stopped = true
  · unfold semCorrHookTG guardC; simp [hstop]
  · rw [show (guardC (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q)).run sC =
        (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q).run sC by unfold guardC; simp [hstop]]
    unfold runG semCorrHookTG simCorrC
    simp only [hstop, Bool.false_or, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases href : (sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
        inReceiveOnlyEpoch sC.base.mir Q || !noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
    · simp only [href, ↓reduceIte, StateT.run_pure, map_pure, simulateQ_pure]
    · simp only [href, Bool.false_eq_true, ↓reduceIte, liftC_idHook_run, bind_assoc, pure_bind,
        map_bind, simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_corrQuery]
      refine bind_congr_of_forall_mem_support _ fun ⟨res, gs'⟩ hcr => ?_
      obtain ⟨_, hst_eq⟩ := gameSanInv_corrImpl hg hcr
      rcases res with _ | fig8st
      · simp
      · have hst0 := hst_eq fig8st rfl
        have htrunc : fig8StTruncSkOpt (some Bsk) fig8st = fig8st :=
          fig8StTruncSkOpt_eq_self (some Bsk) fig8st fun Bs hBs t₀ v hv => by
            injection hBs with hBs; subst hBs; rw [hst0] at hv
            exact Nat.le_trans ((hg.hparty Q).2 t₀ v hv)
              (Nat.le_trans (Nat.mul_le_mul_left 25000 (Nat.sub_le q (m + 1))) hBsk)
        dsimp only [Option.map]
        simp only [htrunc, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          map_pure, simulateQ_pure]
        cases fig8st.γ <;> rfl

private structure TGInv {PQ Pt : Type} {ℓ : ℕ} (q B m : ℕ)
    (sC : SimSt PQ Pt ℓ) (gs : Fig8G Pt ℓ) : Prop where
  hgame : GameSanInv q m gs
  htcur : ∀ R : Party, (gs.st R).tcur + m + 1 ≤ B
  hbase : SimBaseClampInv B m sC.base

private theorem TGInv.mono {q B m₁ m₂ : ℕ} {sC : SimSt PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (h : TGInv q B m₂ sC gs) (hle : m₁ ≤ m₂) : TGInv q B m₁ sC gs where
  hgame := h.hgame.mono hle
  htcur R := by have := h.htcur R; omega
  hbase := {
    hep R := by have := h.hbase.hep R; omega
    htrans r hr := by have := h.hbase.htrans r hr; omega
    hch R g hg := by have := h.hbase.hch R g hg; omega
    hhonest wc hwc := by have := h.hbase.hhonest wc hwc; exact ⟨by omega, by omega⟩ }

private theorem tgInv_init (q B : ℕ) (hqB : q + 2 ≤ B)
    (k : BitVec 256 × BitVec 256) (pqrKey : BitVec 256) (b : Bool) :
    TGInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) q B q
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      (CryptoGames.SM.initState (lFig8P ℓ P Dh encPt encT lam) k b) where
  hgame := gameSanInv_init Dh encPt P.C P.codec encT (idOfP P) lam q k b
  htcur R := by
    have ht0 : ((CryptoGames.SM.initState (lFig8P ℓ P Dh encPt encT lam) k b).st R).tcur = 0 := by
      cases R <;> rfl
    rw [ht0]; omega
  hbase := {
    hep _ := by dsimp [initSimC, initSim]; omega
    htrans _ hr := nomatch hr
    hch R g hg := by cases R <;> simp [initSimC, initSim] at hg; subst hg; dsimp; omega
    hhonest _ hwc := nomatch hwc }

private theorem sendImpl_tcur_epoch {qep B m : ℕ} {cfg : Fig8Cfg ℓ}
    {gs gs' : Fig8G Pt ℓ} {Q : Party} {m₀ : LibsignalMsgPublicPart × Plain ℓ}
    {chal : Option (LibsignalMsgPublicPart × Plain ℓ)}
    {rc : Option (BitVec 256)} {res : Option (Fig8C Pt)}
    (htcur : ∀ R : Party, (gs.st R).tcur + (m + 1) + 1 ≤ B)
    (hmem : (res, gs') ∈ support (match chal with
      | none => (CryptoGames.SM.transmitImpl (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) (Q, m₀, rc)).run gs
      | some m₁ => (CryptoGames.SM.challImpl (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs)) :
    (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧ (∀ c, res = some c → c.1.1 + m + 1 ≤ B) := by
  have htcur0 : ∀ R : Party, (gs.st R).tcur + m + 1 ≤ B := fun R => by have := htcur R; omega
  have hNone : (res, gs') ∈ support ((pure none : StateT (Fig8G Pt ℓ) ProbComp _).run gs) →
      (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧ (∀ c, res = some c → c.1.1 + m + 1 ≤ B) :=
    fun h => by rcases mem_st_pure h with ⟨rfl, rfl⟩; exact ⟨htcur0, fun _ hc => nomatch hc⟩
  have hRec : ∀ {s₁ : Fig8G Pt ℓ} {msg : LibsignalMsgPublicPart × Plain ℓ} {coins : BitVec 256}
      {bad isCh : Bool}, gs.epMgmt 3 (qep + 1) Q bad = some s₁ →
      res = some ((lFig8P ℓ P Dh encPt encT lam).send (s₁.st Q) msg coins).2 →
      gs' = s₁.record 3 Q ((lFig8P ℓ P Dh encPt encT lam).send (s₁.st Q) msg coins).1
        ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, msg,
          ((lFig8P ℓ P Dh encPt encT lam).send (s₁.st Q) msg coins).2⟩ isCh →
      (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧ (∀ c, res = some c → c.1.1 + m + 1 ≤ B) := by
    intro s₁ msg coins bad isCh hep hr hg; subst hr; subst hg
    obtain ⟨_, _, hst_eq⟩ := epMgmt_epoch_trans gs s₁ 3 (qep + 1) Q bad hep
    obtain ⟨hst_le, hc_le, _⟩ :=
      lFig8_send_bounds_skip P.C P.codec Dh encPt encT (idOfP P) lam (s₁.st Q) msg coins
    have hQ := htcur Q; rw [← hst_eq] at hQ
    refine ⟨fun R => ?_, fun c hc => by injection hc with h; subst h; dsimp only [lFig8P]; omega⟩
    dsimp only [GameState.record]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]; dsimp only [lFig8P]; omega
    · simp only [Function.update_of_ne hR, hst_eq]; have := htcur R; omega
  rcases chal with _ | m₁ <;>
    (dsimp only [CryptoGames.SM.transmitImpl, CryptoGames.SM.challImpl] at hmem
     by_cases hw : gs.win = true <;>
       simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
     · exact hNone hmem
     · simp only [stateT_liftProb_run, bind_assoc, pure_bind, mem_support_bind_iff] at hmem
       obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
       rcases hep : gs.epMgmt 3 (qep + 1) Q bad with _ | s₁ <;> simp only [hep] at hmem
       · exact hNone hmem
       · first
         | (rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hRec hep rfl rfl)
         | (by_cases hch : (!(s₁.safeCh 3 Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true <;>
              simp only [hch, ↓reduceIte, Bool.false_eq_true] at hmem
            · exact hNone hmem
            · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hRec hep rfl rfl))

private theorem recvImpl_tcur_epoch {qep B m : ℕ} {cfg : Fig8Cfg ℓ}
    {gs gs' : Fig8G Pt ℓ} {Q : Party} {c : Fig8C Pt} (isDel : Bool)
    {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (htcur : ∀ R : Party, (gs.st R).tcur + (m + 1) + 1 ≤ B)
    (hmem : (res, gs') ∈ support (if isDel then
      (CryptoGames.SM.deliverImpl (lFig8P ℓ P Dh encPt encT lam) cfg (Q, c)).run gs
    else (CryptoGames.SM.injectImpl (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg (Q, c)).run gs)) :
    (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧
      (∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B) := by
  have htcur0 : ∀ R : Party, (gs.st R).tcur + m + 1 ≤ B := fun R => by have := htcur R; omega
  have hPure : ∀ {a : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))},
      (res, gs') ∈ support ((pure a : StateT (Fig8G Pt ℓ) ProbComp _).run gs) →
      (∀ t i pm, a ≠ some (.accepted t i pm)) →
      (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧
        (∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B) :=
    fun h ha => by
      rcases mem_st_pure h with ⟨rfl, rfl⟩
      exact ⟨htcur0, fun t i pm hr => absurd hr (ha t i pm)⟩
  have hSetWin : ∀ {a : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))},
      (res, gs') ∈ support ((set { gs with win := true } >>= fun _ =>
        (pure a : StateT (Fig8G Pt ℓ) ProbComp _)).run gs) →
      (∀ t i pm, a ≠ some (.accepted t i pm)) →
      (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧
        (∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B) :=
    fun h ha => by
      rcases mem_st_set_pure h with ⟨rfl, rfl⟩
      exact ⟨htcur0, fun t i pm hr => absurd hr (ha t i pm)⟩
  have hAcc : ∀ {st' : Fig8St Pt} {t i : ℕ} {pm} (pos : CryptoGames.SM.Pos),
      (lFig8P ℓ P Dh encPt encT lam).receive (gs.st Q) c = some (st', t, i, pm) →
      ∀ {pm'}, res = some (.accepted t i pm') → gs'.st = (gs.accept Q st' pos).st →
      (∀ R : Party, (gs'.st R).tcur + m + 1 ≤ B) ∧
        (∀ t' i' pm'', res = some (.accepted t' i' pm'') → t' + m + 1 ≤ B) := by
    intro st' t i pm pos hrcv pm' hr hg; subst hr; rw [hg]
    obtain ⟨_, _, ht_le, hst'_le, _⟩ :=
      lFig8_receive_bounds_skip P.C P.codec Dh encPt encT (idOfP P) lam (gs.st Q) st' c t i pm hrcv
    have hQ := htcur Q
    refine ⟨fun R => ?_, fun _ _ _ hr => by injection hr with hr; injection hr with rfl _ _; omega⟩
    dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hR]; have := htcur R; omega
  cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem; unfold CryptoGames.SM.injectImpl at hmem
    by_cases href : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true <;>
      simp only [href, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · exact hPure hmem (fun _ _ _ h => nomatch h)
    · rcases hrcv : (lFig8P ℓ P Dh encPt encT lam).receive (gs.st Q) c with _ | ⟨st', t, i, pm⟩ <;>
        simp only [hrcv] at hmem
      · exact hPure hmem (fun _ _ _ h => nomatch h)
      · split_ifs at hmem
        · exact hPure hmem (fun _ _ _ h => nomatch h)
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hAcc ⟨Q.other, t, i⟩ hrcv rfl rfl
        · exact hSetWin hmem (fun _ _ _ h => nomatch h)
        · exact hPure hmem (fun _ _ _ h => nomatch h)
  · simp only [↓reduceIte] at hmem; unfold CryptoGames.SM.deliverImpl at hmem
    by_cases hw : gs.win = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · exact hPure hmem (fun _ _ _ h => nomatch h)
    · rcases hin : gs.inTransit Q.other c with _ | rec₀ <;> simp only [hin] at hmem
      · exact hPure hmem (fun _ _ _ h => nomatch h)
      · rcases hrcv : (lFig8P ℓ P Dh encPt encT lam).receive (gs.st Q) c with _ | ⟨st', t, i, pm⟩ <;>
          simp only [hrcv] at hmem
        · split_ifs at hmem
          · exact hSetWin hmem (fun _ _ _ h => nomatch h)
          · exact hPure hmem (fun _ _ _ h => nomatch h)
        · split_ifs at hmem <;> (rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact hAcc rec₀.pos hrcv rfl rfl)

private theorem onAcceptPure_clampInv_local {qep B m : ℕ}
    (Q : Party) (w : Bytes) (isDel : Bool) (t i : ℕ) (msg : Plain ℓ)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (st : SimState PQ Pt ℓ)
    (hInv : SimBaseClampInv B m st) (ht : t + m + 1 ≤ B) :
    SimBaseClampInv B m (onAcceptPure qep Q w isDel t i msg ci? Tpk pq' st).2 := by
  have hacc : ∀ (pos : CryptoGames.SM.Pos), pos.epoch + m + 1 ≤ B →
      SimBaseClampInv B m { st with
        chains := Function.update st.chains Q (match ci? with
          | some ci => (st.chains Q).modify ci (·.accept i)
          | none => pushChain (st.chains Q) (GhostChain.accept ⟨some Tpk, t, 0, []⟩ i)),
        pq := Function.update st.pq Q pq', unackA := st.unackA && Q != Party.A,
        mir := st.mir.accept Q () pos } := fun pos hpos => {
    hep R := by
      dsimp only [GameState.accept, GameState.delete]; have := hInv.hep R
      by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hR]; omega
    htrans r hr := hInv.htrans r (List.mem_of_mem_filter hr)
    hch R g' hg' := by
      dsimp only at hg'; by_cases hR : R = Q
      · subst hR; simp only [Function.update_self] at hg'
        rcases ci? with _ | ci
        · rcases List.mem_append.mp (List.mem_of_mem_drop hg') with hmem | hmem
          · exact hInv.hch R g' hmem
          · rw [List.mem_singleton] at hmem; subst hmem; unfold GhostChain.accept; split_ifs <;> exact ht
        · exact modify_mem_inv (P := fun g => g.epoch + m + 1 ≤ B) (hInv.hch R)
            (fun g hg => by unfold GhostChain.accept; split_ifs <;> exact hg) g' hg'
      · simp only [Function.update_of_ne hR] at hg'; exact hInv.hch R g' hg'
    hhonest := hInv.hhonest }
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
    · exact hInv
    · exact hacc ⟨Q.other, t, i⟩ ht
    · exact ⟨hInv.hep, hInv.htrans, hInv.hch, hInv.hhonest⟩
  · simp only [↓reduceIte]
    rcases hin : st.mir.inTransit Q.other w with _ | r
    · exact hInv
    · exact hacc r.pos (hInv.htrans r (List.mem_of_find?_eq_some hin))

private theorem predictReceiveWithSnapshots_epoch_eq
    (sC : SimSt PQ Pt ℓ) (Q : Party) (w : Bytes)
    (c c' : Fig8C Pt) {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (h : predictReceiveWithSnapshots (fig := lFig8P ℓ P Dh encPt encT lam)
      (fs := lFSP (Pt := Pt) ℓ P encT) P sC Q w c c' = some (some (t, i, pm))) :
    t = c'.1.1 := by
  unfold predictReceiveWithSnapshots predictReceive at h; dsimp only [Option.orElse] at h
  rcases hk : Kept.eval (fig := lFig8P ℓ P Dh encPt encT lam) (fs := lFSP (Pt := Pt) ℓ P encT)
      c' (sC.kept Q) with _ | r <;> rw [hk] at h
  · rcases hs : sentEval (fs := lFSP (Pt := Pt) ℓ P encT) sC.sent c c' with _ | r' <;> rw [hs] at h
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, hkdec⟩ := h
      unfold kDecryptFig8 at hkdec; split at hkdec <;> simp at hkdec; exact hkdec.1.symm
    · injection h with hr'; subst hr'; unfold sentEval at hs
      simp only [Option.map_eq_some_iff] at hs; obtain ⟨_, _, _, _, hx⟩ := hs
      exact (Prod.mk.inj hx).1.symm
  · injection h with hr; subst hr; unfold Kept.eval at hk
    rcases hfull : (sC.kept Q).full with _ | st <;> rw [hfull] at hk
    · simp only [Option.map_eq_some_iff] at hk; obtain ⟨_, _, _, _, hx⟩ := hk
      exact (Prod.mk.inj hx).1.symm
    · injection hk with hk; obtain ⟨⟨st', t', i', pm'⟩, hrcv, h2⟩ := Option.map_eq_some_iff.mp hk
      rcases Prod.mk.inj h2 with ⟨rfl, _⟩
      exact (lFig8_receive_bounds_skip P.C P.codec Dh encPt encT (idOfP P) lam st st' c' t' i' pm' hrcv).1

private theorem semSendHookHalted_tgInv {q B m qep : ℕ} {cfg : Fig8Cfg ℓ}
    (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512))
    (hqB : q + 2 ≤ B) (hInv : TGInv q B (m + 1) sC gs) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semSendHookHalted P K Dh encPt encT lam qep (sC, tr) Q m₀ chal r) gs),
      TGInv q B m x.1.2.1 x.2 := by
  rintro ⟨⟨out₁, sC₁, tr₁⟩, gs₁⟩ hx
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  refine semSendHookHalted_mem_elim hx (fun hs hg => hs ▸ hg ▸ hInv0) fun s₁ rc pq' pub res hep hq => ?_
  have hG : (GameSanInv q m gs₁ ∧ ∀ c, res = some c → c.2.1 ≤ q - m) ∧
      ((∀ R, (gs₁.st R).tcur + m + 1 ≤ B) ∧ ∀ c, res = some c → c.1.1 + m + 1 ≤ B) := by
    cases chal with
    | none => exact ⟨gameSanInv_transmitImpl hInv.hgame hq,
        sendImpl_tcur_epoch (cfg := cfg) (chal := none) hInv.htcur hq⟩
    | some m₁ => exact ⟨gameSanInv_challImpl hInv.hgame hq,
        sendImpl_tcur_epoch (cfg := cfg) (chal := some (pub, m₁)) hInv.htcur hq⟩
  obtain ⟨hs₁_ep, hs₁_tr, _⟩ := epMgmt_epoch_trans _ _ _ _ _ _ hep
  refine ⟨fun _ hs => hs ▸ ⟨hG.1.1, hG.2.1, hInv0.hbase⟩, fun c hres hbase _ =>
    ⟨hG.1.1, hG.2.1, ?_⟩⟩
  rw [hbase]; exact {
    hep R := by dsimp only [GameState.record]; have := hs₁_ep R; have := hInv.hbase.hep R; omega
    htrans rec₀ hr := by
      dsimp only [GameState.record] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · dsimp only; have := hs₁_ep Q; have := hInv.hbase.hep Q; omega
      · rw [hs₁_tr] at hr; exact hInv0.hbase.htrans rec₀ hr
    hch := hInv0.hbase.hch
    hhonest wc hwc := by
      rcases List.mem_cons.mp hwc with rfl | hwc
      · dsimp only; exact ⟨hG.2.2 c hres, by have := hG.1.2 c hres; omega⟩
      · exact hInv0.hbase.hhonest wc hwc }

private theorem semFwdAnswerHook_tgInv {q B m qep : ℕ} {cfg : Fig8Cfg ℓ}
    (gs : Fig8G Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) gs) (htcur : ∀ R : Party, (gs.st R).tcur + (m + 1) + 1 ≤ B)
    (sC' : SimSt PQ Pt ℓ) (hbase0 : SimBaseClampInv B m sC'.base)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semFwdAnswerHook P Dh encPt encT lam idSem qep sC' () Q w isDel ci? Tpk pq' c') gs),
      TGInv q B m x.1.2.1 x.2 := by
  have hAns : ∀ (res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))),
      (∀ t i pm, res = some (.accepted t i pm) → t + m + 1 ≤ B) →
      SimBaseClampInv B m (onAnswerPure qep Q w isDel ci? Tpk pq' res sC'.base).2 := fun res hr => by
    rcases res with _ | (_ | ⟨t, i, pm⟩)
    · exact hbase0
    · exact hbase0
    · exact onAcceptPure_clampInv_local Q w isDel t i ((pm.map (·.2)).getD default) ci? Tpk pq'
        sC'.base hbase0 (hr t i pm rfl)
  rintro ⟨⟨_, sC₁, _⟩, gs₁⟩ hx; unfold runG semFwdAnswerHook at hx; dsimp only at hx
  split_ifs at hx <;>
    (simp only [idSem, fig8IdSemHook, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
       simulateQ_fig8GameImpl_deliverQuery, simulateQ_fig8GameImpl_injectQuery,
       mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure,
       Set.mem_singleton_iff, Prod.mk.injEq] at hx
     obtain ⟨⟨res, gs'⟩, hq, ⟨_, rfl, _⟩, rfl⟩ := hx)
  · exact ⟨(gameSanInv_deliverImpl hg hq).1, (recvImpl_tcur_epoch (qep := qep) true htcur hq).1,
      hAns res (recvImpl_tcur_epoch (qep := qep) true htcur hq).2⟩
  · exact ⟨(gameSanInv_injectImpl hg hq).1, (recvImpl_tcur_epoch false htcur hq).1,
      hAns res (recvImpl_tcur_epoch false htcur hq).2⟩

private theorem semFwdHook_tgInv {q B m qep : ℕ} {cfg : Fig8Cfg ℓ}
    (gs : Fig8G Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) gs) (htcur : ∀ R : Party, (gs.st R).tcur + (m + 1) + 1 ≤ B)
    (sC' : SimSt PQ Pt ℓ) (hbase0 : SimBaseClampInv B m sC'.base)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (hc : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    (ht_c' : c'.1.1 + m + 1 ≤ B) (hi_c' : c'.2.1 ≤ B) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semFwdHook P Dh encPt encT lam idSem qep B sC' () Q w isDel ci? Tpk pq' hc c') gs),
      TGInv q B m x.1.2.1 x.2 := by
  let fig := lFig8P ℓ P Dh encPt encT lam
  rintro ⟨⟨out₁, sC₁, u₁⟩, gs₁⟩ hx; dsimp only; unfold semFwdHook at hx
  rcases hc with _ | c
  · exact semFwdAnswerHook_tgInv gs Q w isDel hg htcur sC' hbase0 ci? Tpk pq' c' ⟨⟨out₁, sC₁, u₁⟩, gs₁⟩ hx
  · dsimp only at hx; split at hx
    · rw [evalCKClamp_eq_evalCK P Dh encPt encT lam B sC' Q w c c' (by omega) hi_c'] at hx
      dsimp only at hx
      rcases hev : predictReceiveWithSnapshots (fig := fig) (fs := lFSP (Pt := Pt) ℓ P encT)
          P sC' Q w c c' with _ | r <;> rw [hev] at hx
      · dsimp only [idSem, fig8IdSemHook] at hx; rw [pure_bind] at hx
        rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩
        exact ⟨hg.mono (Nat.le_succ m), fun R => by have := htcur R; omega, hbase0⟩
      · unfold semResyncHook at hx; rcases r with _ | ⟨t_r, i_r, pub_r, m_r⟩
        · rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩
          exact ⟨hg.mono (Nat.le_succ m), fun R => by have := htcur R; omega, hbase0⟩
        · dsimp only [runG, idSem, fig8IdSemHook] at hx
          simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
            simulateQ_fig8GameImpl_deliverQuery, mem_support_bind_iff] at hx
          obtain ⟨⟨res, gs'⟩, hdl, hx⟩ := hx
          obtain ⟨hg', -⟩ := gameSanInv_deliverImpl hg hdl
          obtain ⟨htcur', -⟩ := recvImpl_tcur_epoch (qep := qep) true htcur hdl
          rcases res with _ | (_ | ⟨t', i', pm'⟩) <;> (rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩)
          · exact ⟨hg', htcur', hbase0⟩
          · exact ⟨hg', htcur', hbase0⟩
          · have ht_eq := predictReceiveWithSnapshots_epoch_eq sC' Q w c c' hev
            exact ⟨hg', htcur', onAcceptPure_clampInv_local Q w true t_r i_r m_r ci? Tpk pq'
              sC'.base hbase0 (by omega)⟩
    · exact semFwdAnswerHook_tgInv gs Q w isDel hg htcur sC' hbase0 ci? Tpk pq' c' ⟨⟨out₁, sC₁, u₁⟩, gs₁⟩ hx

private theorem semRecvHook_tgInv {q B m qep : ℕ} {cfg : Fig8Cfg ℓ}
    (sC : SimSt PQ Pt ℓ) (gs : Fig8G Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool)
    (h232 : 2 ^ 32 ≤ B) (hInv : TGInv q B (m + 1) sC gs) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semRecvHook P Dh encPt encT decT lam idSem qep B sC () Q w isDel) gs),
      TGInv q B m x.1.2.1 x.2 := by
  let fig := lFig8P ℓ P Dh encPt encT lam
  have hInv0 := hInv.mono (Nat.le_succ m)
  let sC_amb : SimSt PQ Pt ℓ :=
    { sC with base :=
        if inReceiveOnlyEpoch sC.base.mir Q ||
          (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        then { sC.base with amb := sC.base.amb + 1 } else sC.base }
  have hAmb_base : SimBaseClampInv B m sC_amb.base := by
    dsimp only [sC_amb]; split_ifs
    · exact ⟨hInv0.hbase.hep, hInv0.hbase.htrans, hInv0.hbase.hch, hInv0.hbase.hhonest⟩
    · exact hInv0.hbase
  have hmkC : ∀ {lct : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
      (t : ℕ) (T : Option Pt), lct.1 ≤ B → t + m + 1 ≤ B →
      let c' := match (sC.base.honest.find? fun wc =>
          wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd with
        | some c => if c.2.2.2 = lct.2.2 then c else ((t, T), lct)
        | none => ((t, T), lct)
      c'.1.1 + m + 1 ≤ B ∧ c'.2.1 ≤ B := fun {lct} t T hlct ht_le => by
    rcases hhc : (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd with _ | c <;> rw [hhc]
    · exact ⟨ht_le, hlct⟩
    · obtain ⟨wc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hhc
      have hwc := hInv.hbase.hhonest wc (List.mem_of_find?_eq_some hfind)
      dsimp only; split_ifs
      · exact ⟨by have := hwc.1; omega, by have := hwc.2; omega⟩
      · exact ⟨ht_le, hlct⟩
  refine semRecvHook_elim P Dh encPt encT decT lam idSem qep B sC () Q w isDel
    (fun m' => ∀ x ∈ support (runG fig qep cfg m' gs), TGInv q B m x.1.2.1 x.2)
    (fun _ ⟨⟨_, _, _⟩, _⟩ hx => by rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact hInv0)
    (fun _ ⟨⟨_, _, _⟩, _⟩ hx => by
      rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hInv0.hgame, hInv0.htcur, hAmb_base⟩)
    (fun pq' i pk T₀ lct hp _ ⟨⟨_, _, _⟩, _⟩ hx => by
      change _ ∈ support (runG fig qep cfg (semFwdEvictHook P Dh encPt encT lam idSem qep
        sC_amb () Q w isDel pk pq' _) gs) at hx
      unfold semFwdEvictHook at hx
      by_cases hev2 : (isDel && !sC_amb.base.mir.safeInj 3) = true <;>
        simp only [hev2, ↓reduceIte, Bool.false_eq_true] at hx
      · dsimp only [idSem, fig8IdSemHook] at hx; rw [pure_bind] at hx
        rcases mem_sim_pure_fst hx with ⟨rfl, rfl⟩; exact ⟨hInv0.hgame, hInv0.htcur, hAmb_base⟩
      · exact semFwdAnswerHook_tgInv gs Q w isDel hInv.hgame hInv.htcur sC_amb hAmb_base none pk pq' _ _ hx)
    (fun pq' i pk T₀ lct hp _ => by
      obtain ⟨_, -, _, hlct_i, hi_le⟩ :=
        simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk (some T₀) lct hp
      obtain ⟨ht_c', hi_c'⟩ := hmkC (lct := lct) (sC.base.mir.epoch Q + 1) (some T₀) (by omega)
        (by have := hInv.hbase.hep Q; omega)
      exact semFwdHook_tgInv gs Q w isDel hInv.hgame hInv.htcur sC_amb hAmb_base none pk pq' _ _ ht_c' hi_c')
    (fun pq' i pk T? lct ci hp hidx _ => by
      obtain ⟨_, -, _, hlct_i, hi_le⟩ :=
        simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk T? lct hp
      obtain ⟨ht_c', hi_c'⟩ := hmkC (lct := lct) ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).epoch T? (by omega)
        (by have := hInv.hbase.hch Q _ (getD_mem_of_findIdx?_eq_some ⟨none, 0, 0, []⟩ hidx); omega)
      exact semFwdHook_tgInv gs Q w isDel hInv.hgame hInv.htcur sC hInv0.hbase (some ci) pk pq' _ _ ht_c' hi_c')

private theorem semCorrHookTG_tgInv {q B m qep : ℕ} (B_skip? : Option ℕ) {cfg : Fig8Cfg ℓ}
    (sC : SimSt PQ Pt ℓ) (gs : Fig8G Pt ℓ) (Q : Party) (hInv : TGInv q B (m + 1) sC gs) :
    ∀ x ∈ support (runG (lFig8P ℓ P Dh encPt encT lam) qep cfg
        (semCorrHookTG (PQC := BitVec 512) P Dh encT B_skip? sC Q) gs),
      TGInv q B m x.1.2 x.2 := by
  rintro ⟨⟨_, sC₁⟩, gs₁⟩ hx; have hInv0 := hInv.mono (Nat.le_succ m); unfold semCorrHookTG at hx
  by_cases href : (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
      inReceiveOnlyEpoch sC.base.mir Q || !noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true <;>
    simp only [href, ↓reduceIte, Bool.false_eq_true] at hx
  · rcases mem_sim_pure hx with ⟨_, rfl, rfl⟩; exact hInv0
  · simp only [runG, simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_corrQuery,
      mem_support_bind_iff] at hx
    obtain ⟨⟨res, gs'⟩, hcr, hx⟩ := hx; obtain ⟨hg', -⟩ := gameSanInv_corrImpl hInv.hgame hcr
    have htcur' : ∀ R, (gs'.st R).tcur + m + 1 ≤ B := by
      unfold CryptoGames.SM.corrImpl at hcr; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hcr
      split_ifs at hcr
      · rcases mem_st_pure hcr with ⟨_, rfl⟩; exact hInv0.htcur
      · rcases mem_st_set_pure hcr with ⟨_, rfl⟩; exact fun R => hInv0.htcur R
    rcases res with _ | fig8st <;> (rcases mem_sim_pure hx with ⟨_, rfl, rfl⟩)
    · exact ⟨hg', htcur', hInv0.hbase⟩
    · refine ⟨hg', htcur', {
        hep := hInv0.hbase.hep, htrans := hInv0.hbase.htrans, hhonest := hInv0.hbase.hhonest
        hch R g' hg' := by
          dsimp only at hg'; split_ifs at hg'
          · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg'
            · exact hInv0.hbase.hch R g' hg'
            · by_cases hR : R = .A
              · subst hR; simp only [Function.update_self, List.mem_map] at hg'
                obtain ⟨g₀, hg₀, rfl⟩ := hg'; split_ifs <;> exact hInv0.hbase.hch .A g₀ hg₀
              · simp only [Function.update_of_ne hR] at hg'; exact hInv0.hbase.hch R g' hg'
          · exact hInv0.hbase.hch R g' hg' }⟩

private theorem simFig8OracleTGHalted_step_eq_simImpl {q B m qep Bsk : ℕ} {cfg : Fig8Cfg ℓ}
    (t : (SMSpec PQ ℓ).Domain) (sC : SimSt PQ Pt ℓ) (tr : KemFailTrackState P.C.F) (gs : Fig8G Pt ℓ)
    (h232 : 2 ^ 32 ≤ B) (hBsk : 25000 * q ≤ Bsk) (hInv : TGInv q B (m + 1) sC gs) :
    let fig := lFig8P ℓ P Dh encPt encT lam
    let fs := lFSP (Pt := Pt) ℓ P encT
    runG fig qep cfg ((simFig8OracleTGHalted P K Dh encPt encT decT lam qep B (some Bsk) (.inr t)).run (sC, tr)) gs =
    runG fig qep cfg ((simImplCTrackHalted P K encT decT qep fig fs idHook Dh (.inr t)).run (sC, tr)) gs := by
  intro fig fs; have hInv0 := hInv.mono (Nat.le_succ m)
  have hMapLift : ∀ {α : Type} (m : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α),
      ((do let p ← get; let r ← StateT.lift (m.run p.1); set (r.2, p.2); pure r.1 :
          StateT (SimSt PQ Pt ℓ × KemFailTrackState P.C.F) (Fig8Comp Pt ℓ) α)).run (sC, tr) =
        (fun (a, sC') => (a, (sC', tr))) <$> m.run sC := fun m => by
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      StateT.run_lift, pure_bind, bind_assoc, map_eq_bind_pure_comp]
    exact bind_congr fun ⟨_, _⟩ => rfl
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · rfl
  · rfl
  · have hrcv := semRecvHook_idHook_eq P Dh encPt encT decT lam qep B sC Q w true h232
      (by have := hInv0.hbase.hep Q; omega) (fun g hg => by have := hInv0.hbase.hch Q g hg; omega)
    let k : Option (RecvResult (Plain ℓ)) → KemFailTrackState P.C.F := fun res =>
      match res, sC.base.honest.reverse.findIdx?
          (fun wc => wc.1 == (w : List (BitVec 8)) && Party.senderOf wc.2.1.1 == Q.other) with
      | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j | _, _ => tr
    have hL : (simFig8OracleTGHalted P K Dh encPt encT decT lam qep B (some Bsk)
          (.inr (.inl (.inl (.inr (Q, w)))))).run (sC, tr) =
        ((Prod.map id Prod.fst <$> semRecvHook P Dh encPt encT decT lam idSem qep B sC () Q w true) >>=
          fun x => pure (x.1, (x.2, k x.1))) := by
      dsimp only [simFig8OracleTGHalted, wrapHaltedOracle, simFig8OracleTG,
        HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr]
      rw [stateT_mk_run, stateT_mk_run]
      change (Prod.map id Prod.fst <$> (semRecvHook P Dh encPt encT decT lam idSem qep B sC () Q w true >>=
        fun y => pure () >>= fun ex₂ => pure (y.1, y.2.1, ex₂))) >>= _ = _
      simp only [pure_bind, map_bind, bind_map_left, map_pure, bind_assoc, Prod.map_apply, id_eq]
      refine bind_congr fun ⟨res, _, _⟩ => ?_
      dsimp only [k, Prod.map]
      generalize sC.base.honest.reverse.findIdx? _ = j?
      rcases res with _ | (_ | _) <;> cases j? <;> rfl
    have hR : (simImplCTrackHalted P K encT decT qep fig fs idHook Dh
          (.inr (.inl (.inl (.inr (Q, w)))))).run (sC, tr) =
        ((guardC (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep)
            (fig := fig) (fs := fs) (H := idHook) Q w true)).run sC >>=
          fun x => pure (x.1, (x.2, k x.1))) := by
      dsimp only [simImplCTrackHalted, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim_inl, Sum.elim_inr]
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_lift, pure_bind, bind_assoc]
      refine bind_congr fun ⟨res, sC'⟩ => ?_
      dsimp only [k]
      generalize sC.base.honest.reverse.findIdx? _ = j?
      rcases res with _ | r
      · cases j? <;> simp
      · cases r <;> cases j? <;> simp
    rw [hL, hR, hrcv]
  · have hrcv := semRecvHook_idHook_eq P Dh encPt encT decT lam qep B sC Q w false h232
      (by have := hInv0.hbase.hep Q; omega) (fun g hg => by have := hInv0.hbase.hch Q g hg; omega)
    have hR : (simImplCTrackHalted P K encT decT qep fig fs idHook Dh (.inr (.inl (.inr (Q, w))))).run
        (sC, tr) = (fun (a, sC') => (a, (sC', tr))) <$>
          (guardC (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep)
            (fig := fig) (fs := fs) (H := idHook) Q w false)).run sC := hMapLift _
    rw [hR, ← hrcv]; rfl
  · have hR : (simImplCTrackHalted P K encT decT qep fig fs idHook Dh (.inr (.inr Q))).run (sC, tr) =
        (fun (a, sC') => (a, (sC', tr))) <$>
          (guardC (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q)).run sC := hMapLift _
    rw [hR]; exact semCorrHookTG_simImpl_eq sC tr gs Q hBsk hInv.hgame

private theorem sm_run_simFig8ClampTGHalted_eq (qep B Bsk : ℕ) (cfg : Fig8Cfg ℓ) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B) (hBsk : 25000 * q ≤ Bsk) :
    CryptoGames.SM.run (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg b
      (simFig8ClampOfHalted P (simFig8OracleTGHalted P K Dh encPt encT decT lam qep B (some Bsk)) A) =
    CryptoGames.SM.run (lFig8P ℓ P Dh encPt encT lam) 3 (qep + 1) cfg b
      (libsignalToModularSchemeSimHalted P K ℓ Dh encPt encT decT (idOfP P) lam qep A) := by
  let fig := lFig8P ℓ P Dh encPt encT lam; let fs := lFSP (Pt := Pt) ℓ P encT
  change _ = CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampOfHalted P (simImplCTrackHalted P K encT decT qep fig fs idHook Dh) A)
  have hinl₂ : ∀ n sC tr gs,
      runG fig qep cfg ((simImplCTrackHalted P K encT decT qep fig fs idHook Dh (.inl n)).run (sC, tr)) gs =
      (query (spec := unifSpec) n >>= fun u => pure ((u, (sC, tr)), gs)) := fun n sC tr gs => by
    have h : (simImplCTrackHalted P K encT decT qep fig fs idHook Dh (.inl n)).run (sC, tr) =
        (liftM ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, (sC, tr))) :
          Fig8Comp Pt ℓ _) := by
      change ((liftM (query (spec := unifSpec) n : ProbComp _) : Fig8Comp Pt ℓ _) >>=
        fun u => pure (u, (sC, tr))) = _
      rw [liftM_bind]; exact bind_congr fun _ => rfl
    rw [runG, h, simulateQ_fig8GameImpl_liftProb, bind_assoc]; exact bind_congr fun _ => by simp
  refine sm_run_simFig8ClampOfHalted_eq_of_inv fig qep cfg b
    (simFig8OracleTGHalted P K Dh encPt encT decT lam qep B (some Bsk))
    (simImplCTrackHalted P K encT decT qep fig fs idHook Dh)
    (fun n sC tr gs => simulateQ_fig8GameImpl_inl_halted fig qep cfg n sC tr gs) hinl₂ hq (TGInv q B)
    (fun k pqrKey => tgInv_init q B hqB k pqrKey b)
    (fun m t sC tr gs hInv => simFig8OracleTGHalted_step_eq_simImpl t sC tr gs h232 hBsk hInv)
    (fun m t sC tr gs hInv x hx => ?_)
  rw [← simFig8OracleTGHalted_step_eq_simImpl t sC tr gs h232 hBsk hInv] at hx
  exact wrapHaltedOracle_step_inv _ (TGInv q B m) t sC tr gs
    (fun Q m₀ chal r => semSendHookHalted_tgInv sC tr gs Q m₀ chal r hqB hInv)
    (fun Q w y hy => by
      dsimp only [simFig8OracleTG] at hy; rw [stateT_mk_run] at hy
      exact (mem_sim_recv_dedup_elim (semRecvHook_tgInv sC gs Q w true h232 hInv)).1 y hy)
    (fun Q w y hy => by
      dsimp only [simFig8OracleTG] at hy; rw [stateT_mk_run] at hy
      exact (mem_sim_recv_dedup_elim (semRecvHook_tgInv sC gs Q w false h232 hInv)).2 y hy)
    (fun Q y hy => semCorrHookTG_tgInv (some Bsk) sC gs Q hInv y hy) x hx

end HaltedPrivate

public section

theorem sm_run_simFig8ClampSanHalted_eq {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (libsignalToModularSchemeSimHalted P K ℓ Dh encPt encT decT idOf lam qep A) := by
  have hid_eq : (fun R : Party => if R == Party.A then P.idA else P.idB) = idOf := funext hid
  subst hid_eq
  exact ((sm_run_simFig8ClampSanHalted_eq_tgDedup qep B T Kc Bsk cfg b hq (by omega) (by omega)).trans
    (congrArg _ (simFig8ClampOfHalted_tgDedup_eq_tg qep B (some Bsk) A))).trans
    (sm_run_simFig8ClampTGHalted_eq qep B Bsk cfg b hq h232 hqB hBsk)

theorem simFig8ClampSanHalted_sm_game_eq {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.game fig 3 (qep + 1) cfg
      (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.game fig 3 (qep + 1) cfg
      (libsignalToModularSchemeSimHalted P K ℓ Dh encPt encT decT idOf lam qep A) := by
  unfold CryptoGames.SM.game
  exact bind_congr fun b => by
    dsimp only
    rw [sm_run_simFig8ClampSanHalted_eq P K Dh encPt encT decT idOf hid lam qep B T Kc Bsk cfg b
      hq h232 hqB hT hKc hBsk]

theorem simFig8ClampSanHalted_simCNoneWinEvent_eq {PQ Pt : Type} [Inhabited PQ]
    [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    simCNoneWinEventHalted P K ℓ Dh encPt encT decT idOf lam qep A =
    (do
      let b ← $ᵗ Bool
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let (_, s) ← CryptoGames.SM.run fig 3 (qep + 1) CryptoGames.SM.Config.h1 b
        (simFig8ClampSanHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A)
      return s.win) := by
  unfold simCNoneWinEventHalted
  exact bind_congr fun b => by
    dsimp only
    rw [sm_run_simFig8ClampSanHalted_eq P K Dh encPt encT decT idOf hid lam qep B T Kc Bsk
      CryptoGames.SM.Config.h1 b hq h232 hqB hT hKc hBsk]

end

end Computational.Proofs.Game.PromotedCostedReds.SimFig8HaltedCoupling
