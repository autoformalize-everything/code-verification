/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Eval
import Computational.Proofs.ReductionDsl.SpkHop2Red
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Tracker-Halted Promoted `CostedReduction`s for Hop 2

Constructs the tracker-halted `CostedReduction` witnesses `spkHop2PrgProgHalted` and
`spkHop2PrfProgHalted` over `atomicSessionOps` for Hop 2 of the leaked-SPK hybrid chain.
Proves `GRedBounded` bounds and exact evaluation agreement with `hop2PrgRedKTrackHalted` and
`hop2PrfRedKTrackHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Iface Expr Comp CostedReduction bits reductionSizeBudget
  atomicSig atomicSessionOps atomicSamplers coinOnlyIface extractPtPrfIface atomicPrfIface
  e2eSessionCodec BV256 PtT GhostStT PlainT B recvResultT smQT smRT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSessionOps_sizeHonest atomicSamplers_sizeHonest)
open _root_.CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (extractPRF)
open CryptoGames.SM (Adversary GameState MakesAtMostQueries)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState KeyPair SessionState
  currentVersion)
open CryptoGames.Ratchet.LibsignalSim (kemTrackEnc)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes Hop2Aux Hop2Comp Hop2Hyb hop2Unif paramsIdsWithSpqr
  spkSwapHybridCount SpkSwapPrgHybridProg evalSpkSwapPrgHybrid
  SpkSwapPrfHybridProg evalSpkSwapPrfHybrid spkTier1Budget spkTier2Budget spkHopBudget)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds gRedBounded_select_spkHopBudget_tier1First)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack initKemFailTrack)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drCrArmC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessSpqrKemOp wk1Comp wk1Comp_eval coinE2EIface liftCompCoins)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_bind
  wk1Comp_size liftCompCoins_size_le e2eSessionCodec_rdec_liftVal_smRenc
  eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries
  dummyBoolSessionRed dummyBoolSessionRed_totalQueries)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness (KemTrackDeliverInv)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (listNthOptB
  b64Take48ToB32E kemTrackDeliverAtomicE kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (hop2ChallTy
  Hop2Mode Hop2EvalSpec Hop2AuxBounded prgCoinMode prgLiftedMode prfOracleMode
  prgLiftedMode_evalSpec prfOracleMode_evalSpec compCoinToPrf compCoinToPrf_wk1Comp
  compCoinToPrf_eval_eq_liftM queries_coinOnly_zero redCoinToPrf eval_redCoinToPrf
  stS stGs stAux stChall stMk auxBad draw256Coin_eval hop2DlArmC size_hop2DlArmC
  hop2IjArmC size_hop2IjArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2HaltedStTy
  hstBase hstSessionTr hstTr hstWires hstMk hop2InitBodyTrackC hop2InitPrfTrackC
  queries_hop2InitPrfTrackC size_hop2InitBodyTrackC_le size_hop2InitPrfTrackC_le
  hop2InitTrackImpl hop2InitBodyTrackC_eval_and_inv findHonestWireIdxE size_findHonestWireIdxE
  trPreE2EC chPreE2EC sendPostE2EC hop2SendAfterPreTrackC hop2StepTrackC
  queries_hop2StepTrackC compCoinToPrf_hop2StepTrackC size_trPreE2EC size_chPreE2EC size_sendPostE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Eval (kemBridgeToRef
  kemSessionBridgeToRef hop2BridgeHaltedEnc hop2StepTrackC_eval_and_inv)
open Computational.Proofs.E2E.HaltedSpkDefs (hop2ImplTrackHalted hop2GameTrackHalted
  hop2PrgRedKTrackHalted hop2PrfRedKTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight (
  session_cost_le_spkTier1Budget q_add_eleven_le_spkTier1Budget
  max_hop2StepTrackC_cost_le_tier1 cost_hop2InitBodyTrackC_tight cost_hop2InitPrfTrackC_tight)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step (
  spkHop2PrgProgHaltedTier2 spkHop2PrgProgHaltedTier2_gRedBounded_of_le
  spkHop2PrfProgHaltedTier2 spkHop2PrfProgHaltedTier2_gRedBounded_of_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Eval (
  spkHop2PrgProgHaltedTier2_eval spkHop2PrfProgHaltedTier2_eval)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)

/-! ## Step size bounds -/

section StepSize

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem size_kemOnDeliverPostAtomicE_le (L : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) :
    (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L qBE jOptE rrOptE trE).size ≤
      qBE.size + jOptE.size + rrOptE.size + trE.size + 2 * bits L + 350 := by
  have hb : bits 0 = 1 ∧ bits 1 = 1 ∧ bits 3 = 2 := by decide
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  have hspqr : ∀ (o : _root_.ReductionDsl.AtomicSpqrKemOp),
      (AOps).opSize (.inr o) = 0 := fun _ => rfl
  dsimp only [kemOnDeliverPostAtomicE, kemTrackDeliverAtomicE, listNthOptB, b64Take48ToB32E,
    SimFig8State.eLet, SimFig8State.sOpPure, SimFig8State.sOpSpqr, sessPureOp, sessSpqrKemOp]
  simp only [Expr.size, hop, hspqr, _root_.ReductionDsl.AtomicPureOp.opSize,
    List.length_cons, List.length_nil, Expr.v0, Expr.v1, Expr.v2, Expr.v3, hb.1, hb.2.1, hb.2.2]
  bound_solve

private theorem size_hop2SendAfterPreTrackC_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (q : ℕ) (isChall : Bool) :
    (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall).size ≤
      181000 + 18 * bits q + bits (q + 1) := by
  have hpost := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)).trans
    (Nat.mul_le_mul_left 9 (size_sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall))
  rdsl_ub! keeping [wk1Comp, liftCompCoins, Hop2Mode.embedCoin,
      KemFailTrackDslBase.stepKemFailSendPairC]
    using [hpost, KemFailTrackDslBase.stepKemFailSendPairC_size_le,
      Hop2Mode.embedCoin_size M, wk1Comp_size]

theorem size_hop2StepTrackC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (q qep k : ℕ) :
    (hop2StepTrackC C K Dh encPt encT decT lam M q qep k).size ≤
      7540000 + 450 * bits q + 2 * bits (q + 1) + 36 * bits qep +
        45 * bits (qep + 1) + 6 * bits k := by
  let CoinI := coinOnlyIface ℓ Pt
  let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
  have htr := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep)).trans
    (Nat.mul_le_mul_left 9 (size_trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep))
  have hch := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep)).trans
    (Nat.mul_le_mul_left 9 (size_chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep))
  have hcr := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (drCrArmC (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))).trans
    (Nat.mul_le_mul_left 9 (by
      simpa only [Expr.size, Expr.v0] using
        drCrArmC_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
          (decT := decT) (encT := encT) (I := coinE2EIface CoinI) q
          (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0)))
  dsimp only [hop2StepTrackC, CoinI, tCr] at htr hch hcr ⊢
  simp only [Comp.size, M.embedCoin_size, wk1Comp_size]
  rdsl_ub [hstBase, hstSessionTr, hstTr, hstWires, hstMk, stS, stGs, stAux, stChall, stMk]
    using [htr, hch, hcr,
      size_hop2SendAfterPreTrackC_le C K Dh encPt encT decT lam M q false,
      size_hop2SendAfterPreTrackC_le C K Dh encPt encT decT lam M q true,
      size_findHonestWireIdxE C K Dh encPt encT decT lam q,
      size_hop2DlArmC C K Dh encPt encT decT lam M q k,
      size_kemOnDeliverPostAtomicE_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q,
      size_hop2IjArmC C K Dh encPt encT decT lam M q qep k]

end StepSize

/-! ## Tracker-halted Hop-2 reductions -/
section Hop2TrackReductions

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Parameterized `CostedReduction` for `hop2GameTrackHalted` over any `Hop2Mode`. -/
@[expose] def hop2GameTrackRed {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I)
    (q qep k : ℕ) :
    CostedReduction AOps I
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt)) .unit .bool .bool where
  σ := hop2HaltedStTy ℓ Pt
  init := M.embedCoin (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
  handle := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k
  finish := .ret (auxBad (stAux C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v0)))

theorem redCoinToPrf_hop2GameTrackRed_prgCoinMode (q qep k : ℕ) :
    redCoinToPrf (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
      (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k) =
    hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k := by
  dsimp only [redCoinToPrf, hop2GameTrackRed]; rw [compCoinToPrf_hop2StepTrackC]; rfl

private def flattenStateT {S₁ S₂ : Type} {M : Type → Type} [Monad M] {α : Type}
    (m : StateT S₁ (StateT S₂ M) α) : StateT (S₁ × S₂) M α :=
  StateT.mk fun s => (m.run s.1).run s.2 >>= fun z => pure (z.1.1, (z.1.2, z.2))

private theorem simulateQ_flattenStateT {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {S₁ S₂ α : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (impl : QueryImpl ospec (StateT S₁ (StateT S₂ M)))
    (oa : OracleComp ospec α) (s₁ : S₁) (s₂ : S₂) :
    (simulateQ (fun q => flattenStateT (impl q)) oa).run (s₁, s₂) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (((simulateQ impl oa).run s₁).run s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure _ => simp [flattenStateT]
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_eq, StateT.run_bind, flattenStateT, StateT.run_mk,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact bind_congr fun z => by
      simpa only [flattenStateT, map_eq_bind_pure_comp, Function.comp_def] using ih z.1.1 z.1.2 z.2

private def hop2InitBridgeTrackImpl (k : ℕ) (sc : BitVec 256 × (BitVec 256 × BitVec 256)) :
    Hop2Comp Pt (Unit × ((GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes)) := do
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : Hop2Comp Pt Bool)
  let ck0 ← hop2Unif (Pt := Pt)
  let x ← hop2Unif (Pt := Pt)
  let alice ← hop2Unif (Pt := Pt)
  let pqr ← hop2Unif (Pt := Pt)
  let u1 ← hop2Unif (Pt := Pt)
  let ck1 := if k = 0 then sc.2.2 else u1
  let I0 := Dh.dh x (Dh.dh alice Dh.base)
  let sessA := ((SessionState.new currentVersion P.idA P.idB 0
    (P.spqr.init .a2b pqr)).addReceiverChain (KeyPair.generate P.C x).publicKey ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate P.C alice) ⟨ck1, 0⟩
  let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
  let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
  let aux0 : Hop2Aux Pt :=
    { made := [((0, I0), ck1)], idx := fun Q => match Q with | .A => some 1 | .B => some 0
      coins := fun Q => match Q with | .A => alice | .B => x }
  return ((), ((initSt, aux0), (initKemFailTrack C.F pqr, [])))

theorem hop2GameTrackRed_eval
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) :
    (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M q qep k).eval
      (fun _ => A) (s, chall) =
    hop2GameTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ A := by
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let TrackS := KemFailSessionTrack P.C.F Bytes
  let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let so : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
        KemFailSessionTrack C.F Bytes) (Hop2Comp Pt)) :=
    fun q' => flattenStateT (hop2ImplTrackHalted (ℓ := ℓ) P K Dh encT decT qep s hyb q')
  let enc := hop2BridgeHaltedEnc C (ℓ := ℓ) (Pt := Pt) s chall
  let Inv : ℕ → (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes → Prop :=
    fun m gat => m ≤ q ∧ SmReachBounded C K (q - m) gat.1.1 ∧ Hop2AuxBounded (q - m) gat.1.2 ∧
      KemTrackDeliverInv C.F K (q - m) (kemTrackEnc (kemBridgeToRef gat.2.1)) ∧ gat.2.2.length ≤ q - m
  have hinitBoth := hop2InitBodyTrackC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k s chall
  have hsim := eval_eq_simulateQ_of_enc
    (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M q qep k) enc Inv
    (hop2InitBridgeTrackImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k) so
    (fun gat _ => (pure gat.1.2.bad : Hop2Comp Pt Bool)) q (s, chall)
    (by
      dsimp only [hop2GameTrackRed]; rw [hM.embedCoin_eq, hinitBoth.1]
      dsimp only [hop2InitTrackImpl, hop2InitBridgeTrackImpl, enc]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl)
    (fun r hr => by
      dsimp only [hop2InitBridgeTrackImpl] at hr
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨b, hb, ck0, hck0, x, hx, alice, halice, pqr, hpqr, u1, hu1, hrEq⟩
      have hrRef : (r.1, (r.2.1, kemSessionBridgeToRef r.2.2)) ∈ support
          (hop2InitTrackImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall)) := by
        rw [hrEq]; dsimp only [hop2InitTrackImpl]
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
        exact ⟨b, hb, ck0, hck0, x, hx, alice, halice, pqr, hpqr, u1, hu1, rfl⟩
      exact ⟨Nat.le_refl q, by rw [Nat.sub_self]; exact hinitBoth.2 _ hrRef⟩)
    (fun u ⟨ga, trS⟩ => by
      let trS' : TrackS := trS
      change (flattenStateT (hop2ImplTrackHalted (ℓ := ℓ) P K Dh encT decT qep s hyb (.inl u))).run (ga, trS') =
        (StateT.lift ((extractPtPrfIface ℓ Pt).fwdU u)).run (ga, trS')
      dsimp only [flattenStateT, hop2ImplTrackHalted, extractPtPrfIface, atomicPrfIface]
      simp only [StateT.run_mk, StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]; rfl)
    (fun m sq ⟨⟨st, aux⟩, ⟨tr, honestWires⟩⟩ hgat => by
      have hstep := hop2StepTrackC_eval_and_inv C K Dh encPt encT decT idA idB lam M hM
        q (q - (m + 1)) qep k s chall st aux tr honestWires sq
        (hgat.2.1.mono (by bound_solve)) hgat.2.1 (hgat.2.2.1.mono (by bound_solve)) hgat.2.2.1
        (hgat.2.2.2.1.mono (by bound_solve)) hgat.2.2.2.1
        (Nat.le_trans hgat.2.2.2.2 (by bound_solve)) hgat.2.2.2.2
      refine ⟨?_, fun r hr => ?_⟩
      · change ((hop2StepTrackC C K Dh encPt encT decT lam M q qep k).eval
            (.cons (enc ((st, aux), (tr, honestWires))) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) >>=
            fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) =
          Prod.map id enc <$> (so (.inr sq)).run ((st, aux), (tr, honestWires))
        rw [hstep.1]
        let mStep : Hop2Comp Pt (((CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
            (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt)) × TrackS) :=
          ((hop2ImplTrackHalted (ℓ := ℓ) P K Dh encT decT qep s hyb (.inr sq)).run (st, aux)).run (tr, honestWires)
        change (((fun out => (AtomicSessionBridge.liftVal (Pt := Pt)
              (E2E.Dsl.DrSessionSimBookkeeping.smRenc (ℓ := ℓ) (stT := .base .ghostSt) id sq out.1.1),
              hop2BridgeHaltedEnc C (ℓ := ℓ) (Pt := Pt) s chall (out.1.2, out.2))) <$> mStep) >>=
            fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) =
          Prod.map id enc <$> (mStep >>= fun z => pure (z.1.1, (z.1.2, z.2)))
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact bind_congr fun out => congrArg pure (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq out.1.1) rfl)
      · dsimp only [so, flattenStateT] at hr
        simp only [StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨z, hz, rfl⟩
        have hz' := hstep.2 z hz
        have heq : q - (m + 1) + 1 = q - m := by bound_solve
        exact ⟨by bound_solve, heq ▸ hz'.1, heq ▸ hz'.2.1, heq ▸ hz'.2.2.1, heq ▸ hz'.2.2.2⟩)
    (fun _ _ _ => rfl)
    (fun {_ _} _ _ hn => ⟨by bound_solve, hn.2.1.mono (by bound_solve), hn.2.2.1.mono (by bound_solve),
      hn.2.2.2.1.mono (by bound_solve), Nat.le_trans hn.2.2.2.2 (by bound_solve)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; dsimp only [hop2GameTrackHalted, hop2InitBridgeTrackImpl]; simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun x =>
    bind_congr fun alice => bind_congr fun pqr => bind_congr fun u1 => ?_
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with
        | .A => ⟨.A, (((SessionState.new currentVersion P.idA P.idB 0
            (P.spqr.init .a2b pqr)).addReceiverChain (KeyPair.generate P.C x).publicKey ⟨ck0, 0⟩).setSenderChain
            (KeyPair.generate P.C alice) ⟨if k = 0 then chall.2 else u1, 0⟩).setUnacknowledgedPreKeyMessage, 0, [0]⟩
        | .B => P.initB ⟨0, ck0, x, alice, pqr⟩, b := b }
  let aux0 : Hop2Aux Pt :=
    { made := [((0, Dh.dh x (Dh.dh alice Dh.base)), if k = 0 then chall.2 else u1)]
      idx := fun Q => match Q with | .A => some 1 | .B => some 0
      coins := fun Q => match Q with | .A => alice | .B => x }
  let tr₀ : TrackS := (initKemFailTrack P.C.F pqr, [])
  change ((simulateQ (fun q' => flattenStateT (hop2ImplTrackHalted (ℓ := ℓ) P K Dh encT decT qep s hyb q')) A).run
        ((initSt, aux0), tr₀) >>= fun z => pure z.2.1.2.bad) =
      (((simulateQ (hop2ImplTrackHalted (ℓ := ℓ) P K Dh encT decT qep s hyb) A).run (initSt, aux0)).run tr₀ >>=
        fun z => pure z.1.2.2.bad)
  rw [simulateQ_flattenStateT]; simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]

private theorem tier1_gRedBounded_ite {ι : Type} {T : OracleSpec.{0, 0} ι} (I : Iface ASig T)
    (hSamp : ReductionDsl.SampSizeHonest I.smp)
    (hio : ReductionDsl.IoHonest AOps I (e2eSessionCodec ℓ Pt)) (hu : I.uCost = 1) (inT : Ty ASig)
    (R : CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) inT .unit .bool .bool)
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q qep k Q : ℕ) (hqep : qep ≤ q + 10)
    (hi : ℓ < 10 ^ 6 ∧ k < 16 → R.init.cost ≤ 70100)
    (hh : ℓ < 10 ^ 6 ∧ k < 16 → max 1 (R.handle.cost + 16) ≤ 5560000 + 1010 * q + 64 * bits qep)
    (hf : ℓ < 10 ^ 6 ∧ k < 16 → R.finish.cost ≤ 100)
    (hsi : ℓ < 10 ^ 6 ∧ k < 16 → R.init.size ≤ 6100)
    (hsh : ℓ < 10 ^ 6 ∧ k < 16 → R.handle.size ≤
      7540000 + 450 * bits q + 2 * bits (q + 1) + 36 * bits qep + 45 * bits (qep + 1) + 6 * bits k)
    (hsf : ℓ < 10 ^ 6 ∧ k < 16 → R.finish.size ≤ 100)
    (hqR : ℓ < 10 ^ 6 ∧ k < 16 → R.totalQueries wq ws q ≤ Q) :
    GRedBounded (if ℓ < 10 ^ 6 ∧ k < 16 then R else dummyBoolSessionRed I inT)
      wq ws q Q (spkTier1Budget q qep) := by
  have hqB := q_add_eleven_le_spkTier1Budget q qep
  have hrb : (7550000 : ℕ) ≤ reductionSizeBudget := by decide
  refine gRedBounded_of_bounds _ wq ws q Q (spkTier1Budget q qep) ?_ ?_ ?_
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    hSamp (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam) hio
  · split_ifs with hg
    · have hmul := Nat.mul_le_mul_left q (hh hg)
      have h1 := hi hg; have h2 := hf hg
      have hbud := session_cost_le_spkTier1Budget q qep 70100 100 5560000 1010 64
        (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [CostedReduction.totalCost]; rw [hu]; bound_solve
    · have hbud := session_cost_le_spkTier1Budget q qep 3 3 24 0 0
        (by decide) (by decide) (by decide) (by decide) (by decide)
      dsimp only [dummyBoolSessionRed, CostedReduction.totalCost, Comp.cost, Expr.cost]
      rw [hu, show max 1 (1 + (1 + 1 + 1) + 1 + 1 + 1 + 1 + 16) = 24 by decide]; bound_solve
  · split_ifs with hg
    · have hbk : bits k ≤ 4 := (bits_mono (by bound_solve : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
      have hbq := bits_mono (by bound_solve : q ≤ spkTier1Budget q qep)
      have hbq1 := bits_mono (by bound_solve : q + 1 ≤ spkTier1Budget q qep)
      have hbqep := bits_mono (by bound_solve : qep ≤ spkTier1Budget q qep)
      have hbqep1 := bits_mono (by bound_solve : qep + 1 ≤ spkTier1Budget q qep)
      have h1 := hsi hg; have h2 := hsh hg; have h3 := hsf hg
      dsimp only [CostedReduction.size]; bound_solve
    · exact (SessionProgCommon.dummyBoolSessionRed_size_le _ _).trans (Nat.le_add_right _ _)
  · split_ifs with hg
    · exact hqR hg
    · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le _

private theorem inj_of_dec (hdec : ∀ T, decT (encT T) = some T) : Function.Injective encT :=
  fun a b h => by have ha := hdec a; rw [h, hdec b] at ha; exact (Option.some.inj ha).symm

@[expose] def spkHop2PrgProgHaltedReal (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k

@[expose] def spkHop2PrgProgHaltedTier1 (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then
    spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt))

private theorem spkHop2PrgProgHaltedTier1_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
      (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrgRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encPt encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; bound_solve
  funext chall; dsimp only [evalSpkSwapPrgHybrid]; unfold spkHop2PrgProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte, spkHop2PrgProgHaltedReal]
  rw [eval_redCoinToPrf
      (hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k)
      (fun I => pure ((extractPRF C.F encPt).tag chall.1 I)) (fun _ => A) (s, chall),
    redCoinToPrf_hop2GameTrackRed_prgCoinMode C K Dh encPt encT decT idA idB lam q qep k,
    hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      prgLiftedMode_evalSpec q qep k s chall A hA]; rfl

/-- Tracker-halted `CostedReduction` for `hop2PrgRedKTrackHalted`, branching on `spkTier1Budget` vs
`spkTier2Budget`. -/
@[expose] def spkHop2PrgProgHalted (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then
    spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else
    spkHop2PrgProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k

abbrev hop2PrgRedKHalted := @spkHop2PrgProgHalted

theorem spkHop2PrgProgHalted_gRedBounded_tight (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (spkHop2PrgProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      Empty.elim (fun _ => 0) q 0 (spkHopBudget q qep ℓ) :=
  gRedBounded_select_spkHopBudget_tier1First
    (spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
    (spkHop2PrgProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
    Empty.elim (fun _ => 0) q 0 qep ℓ
    (tier1_gRedBounded_ite C K Dh encPt encT decT lam (coinOnlyIface ℓ Pt)
      (atomicSamplers_sizeHonest ℓ Pt)
      (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam) rfl _ _
      Empty.elim (fun _ => 0) q qep k 0 hqep
      (fun _ => (cost_hop2InitBodyTrackC_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).trans (by decide))
      (fun hg => max_hop2StepTrackC_cost_le_tier1 (ℓ := ℓ) C K Dh encPt encT decT lam prgCoinMode q qep k (Nat.le_refl qep) hg.1 hg.2)
      (fun _ => by simp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, Comp.cost, auxBad, stAux, hstBase, Expr.cost, Expr.v0]; decide)
      (fun _ => (size_hop2InitBodyTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).trans (by decide))
      (fun _ => size_hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prgCoinMode q qep k)
      (fun _ => by simp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, Comp.size, auxBad, stAux, hstBase, Expr.size, Expr.v0]; decide)
      (fun _ => by simp [spkHop2PrgProgHaltedReal, hop2GameTrackRed, CostedReduction.totalQueries, queries_coinOnly_zero]))
    (spkHop2PrgProgHaltedTier2_gRedBounded_of_le C K Dh encPt encT decT idA idB lam ℓ q qep k hqep (Nat.le_refl qep))

theorem spkHop2PrgProgHalted_eval_of_inj (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hinj : Function.Injective encT) (hk : k < spkSwapHybridCount)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
      (spkHop2PrgProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrgRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encPt encT decT qep s k A := by
  unfold spkHop2PrgProgHalted; split_ifs
  · exact spkHop2PrgProgHaltedTier1_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hk hA hℓ
  · exact spkHop2PrgProgHaltedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hinj hk hA hℓ

theorem spkHop2PrgProgHalted_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < spkSwapHybridCount)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
      (spkHop2PrgProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrgRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encPt encT decT qep s k A :=
  spkHop2PrgProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q qep k s A
    (inj_of_dec encT decT hdec) hk hA hℓ

@[expose] def spkHop2PrfProgHaltedReal (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam where
  σ := hop2HaltedStTy ℓ Pt
  init := hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k
  handle := hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k
  finish := .ret (auxBad (stAux C K Dh encPt encT decT lam (hstBase C K Dh encPt encT decT lam .v0)))

@[expose] def spkHop2PrfProgHaltedTier1 (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then
    spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

private theorem spkHop2PrfProgHaltedTier1_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
      (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrfRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; bound_solve
  dsimp only [evalSpkSwapPrfHybrid]; unfold spkHop2PrfProgHaltedTier1
  simp only [hℓ, hk16, and_self, ↓reduceIte]
  let RG := hop2GameTrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k
  have hinit : (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).eval
      (.cons s .nil) = (hop2Unif (Pt := Pt) >>= fun r => hop2Unif (Pt := Pt) >>= fun c =>
        RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfTrackC, RG, hop2GameTrackRed, prfOracleMode, compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]
    simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, wk1Comp_eval]; rfl
  dsimp only [CostedReduction.eval, spkHop2PrfProgHaltedReal, RG, hop2GameTrackRed] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold hop2PrfRedKTrackHalted
  exact bind_congr fun r => bind_congr fun c =>
    hop2GameTrackRed_eval C K Dh encPt encT decT idA idB lam
      (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      prfOracleMode_evalSpec q qep k s (r, c) A hA

/-- Tracker-halted `CostedReduction` for `hop2PrfRedKTrackHalted`, branching on `spkTier1Budget` vs
`spkTier2Budget`. -/
@[expose] def spkHop2PrfProgHalted (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then
    spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else
    spkHop2PrfProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k

abbrev hop2PrfRedKHalted := @spkHop2PrfProgHalted

theorem spkHop2PrfProgHalted_gRedBounded_tight (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (spkHop2PrfProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      (fun _ => 1) (fun _ => 0) q q (spkHopBudget q qep ℓ) :=
  gRedBounded_select_spkHopBudget_tier1First
    (spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
    (spkHop2PrfProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
    (fun _ => 1) (fun _ => 0) q q qep ℓ
    (tier1_gRedBounded_ite C K Dh encPt encT decT lam (extractPtPrfIface ℓ Pt)
      (atomicSamplers_sizeHonest ℓ Pt)
      (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam) rfl _ _
      (fun _ => 1) (fun _ => 0) q qep k q hqep
      (fun _ => cost_hop2InitPrfTrackC_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
      (fun hg => max_hop2StepTrackC_cost_le_tier1 (ℓ := ℓ) C K Dh encPt encT decT lam prfOracleMode q qep k (Nat.le_refl qep) hg.1 hg.2)
      (fun _ => by simp only [spkHop2PrfProgHaltedReal, Comp.cost, auxBad, stAux, hstBase, Expr.cost, Expr.v0]; decide)
      (fun _ => (size_hop2InitPrfTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).trans (by decide))
      (fun _ => size_hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prfOracleMode q qep k)
      (fun _ => by simp only [spkHop2PrfProgHaltedReal, Comp.size, auxBad, stAux, hstBase, Expr.size, Expr.v0]; decide)
      (fun _ => by
        have hstep := queries_hop2StepTrackC (ℓ := ℓ) C K Dh encPt encT decT lam
          (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k
        dsimp only [prfOracleMode] at hstep
        have hmul := Nat.mul_le_mul_left q hstep
        simp only [spkHop2PrfProgHaltedReal, CostedReduction.totalQueries, queries_hop2InitPrfTrackC,
          Comp.queries] at hmul ⊢
        rw [Nat.zero_add, Nat.add_zero]; exact hmul.trans (by rw [Nat.mul_one])))
    (spkHop2PrfProgHaltedTier2_gRedBounded_of_le C K Dh encPt encT decT idA idB lam ℓ q qep k hqep (Nat.le_refl qep))

theorem spkHop2PrfProgHalted_eval_of_inj (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hinj : Function.Injective encT) (hk : k < spkSwapHybridCount)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
      (spkHop2PrfProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrfRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s k A := by
  unfold spkHop2PrfProgHalted; split_ifs
  · exact spkHop2PrfProgHaltedTier1_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hk hA hℓ
  · exact spkHop2PrfProgHaltedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A hinj hk hA hℓ

theorem spkHop2PrfProgHalted_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < spkSwapHybridCount)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
      (spkHop2PrfProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
    hop2PrfRedKTrackHalted (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
      K ℓ Dh encT decT qep s k A :=
  spkHop2PrfProgHalted_eval_of_inj C K Dh encPt encT decT idA idB lam ℓ q qep k s A
    (inj_of_dec encT decT hdec) hk hA hℓ

end Hop2TrackReductions

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
