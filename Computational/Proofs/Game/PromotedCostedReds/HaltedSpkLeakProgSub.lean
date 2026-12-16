/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Tracker-Halted `spkLeakRed` Combinators and Cost/Size Bounds

Defines the `ReductionDsl` state encodings, initializer `spkInitHaltedC`, unified send/challenge
handler `spkSendOrChallHaltedC`, and deliver handler `spkDlArmHaltedC` over `atomicSessionOps`,
together with query, cost, and size bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Samplers Iface Expr Comp
  UniformSamplerTag bits atomicSig atomicSessionOps atomicSamplers atomicPrfIface
  extractPtPrfIface BV256 BV512 U32 U64 PtT PK GhostStT PlainT B smQT smRT recvResultT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (Pos Record RecvResult GameState partyEnc posTy posEnc orE boolEq otherE pGet pSet)
open CryptoGames.LibsignalSession (Crypto ShaCompress IdentityKey PublicKey GhostState)
open CryptoGames.Ratchet.LibsignalSim (SimKemFailTrack)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes configRefuseEarlyBobCorr)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open Computational.Proofs.E2E.Dsl.SmReachInv (dedupComp)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendC_queries drSendC_cost)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsEnc e2eGsSt e2eGsB
  e2eGsWin e2eGsEpoch e2eGsIdx smRWireE eval_smRWireE cost_smRWireE
  e2eSendOKE eval_e2eSendOKE cost_e2eSendOKE_le
  e2eEpMgmtE eval_e2eEpMgmtE cost_e2eEpMgmtE_le
  e2eSafeChE eval_e2eSafeChE cost_e2eSafeChE_le
  e2eRecordE eval_e2eRecordE cost_e2eRecordE_le)
open Computational.Proofs.E2E.Dsl.DrSessionSim (mkE2ECoinSamplers
  e2eSamIfNec512C e2eSamIfNec512C_queries_zero
  e2eSamIfNec512C_cost drCrArmC drCrArmC_queries drCrArmC_cost)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
  (drSendC_spqr_size_le drCrArmC_size_le size_smRWireE_le
   size_e2eSendOKE_le size_e2eEpMgmtE_le size_e2eSafeChE_le size_e2eRecordE_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (zeroPqxdhPrims sessPureOp sessSpqrKemOp cost_sessPureOp
   atomicDraw256 atomicDraw256_cost
   liftTy liftVal liftExpr liftExpr_cost
   wk1Expr wk1Expr_cost wk1Comp wk1Comp_queries wk1Comp_cost
   coinE2EIface coinE2ESamplers liftCompCoins liftCompCoins_queries_zero liftCompCoins_cost)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (letE_eval liftExpr_size_le liftCompCoins_size_le wk1Expr_size wk1Comp_size)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (spkInitGsE2EE cost_spkInitGsE2EE size_spkInitGsE2EE
   sGroupOp cost_sGroupOp size_sGroupOp atomicDraw256_size
   spkDlArmC spkDlArmC_queries spkDlArmC_cost_tier1 spkDlArmC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
  (sessionEmbed kemTrackT kemTrackAtomicEnc
   initKemFailTrackE initKemFailTrackE_cost_le initKemFailTrackE_size_le
   stepKemFailSendC stepKemFailSendC_queries_zero stepKemFailSendC_cost_le stepKemFailSendC_size_le
   kemOnDeliverPostE kemOnDeliverPostE_cost_le kemOnDeliverPostE_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
  (liftExpr_cost_exact liftCompCoins_cost_exact noKemKeyGenComp_drSendC)

/-! ## State encodings and wire lookup -/

section StateProjections

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt := 0)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose, reducible] def kemSessTrackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) .bool))

@[expose, reducible] def spkBaseStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))

/-- Combined `spkLeakRedRInProgHalted` state type pairing `(s, gs)` with `(tr, honestWires)`. -/
@[expose, reducible] def spkHaltedStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (spkBaseStTy ℓ Pt) (kemSessTrackT ℓ Pt)

/-- Reverse index search in `honestWires` matching `honestWires.reverse.findIdx?` when
`honestWires.length ≤ q`. -/
@[expose] def findRevHonestWiresIdxE (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) : Expr AOps Γ (.opt .nat) :=
  .letE (.pair wiresE (.pair qBE wE))
    (.fst (.foldrB q (.fst .v0) (.pair .none (.nat 0))
      (let qOther := otherE (.fst (.snd .v2))
       let eqW := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v2)))
       let matched := Expr.and eqW (boolEq (.snd .v0) qOther)
       let nextOpt := Expr.caseOpt (.fst .v1) (.ite matched (.some (.snd .v1)) .none) (.some .v0)
       .pair nextOpt (.add (.snd .v1) (.nat 1)))))

private def stepRevIdx {α : Type} (p : α → Bool) (x : α) (acc : Option ℕ × ℕ) : Option ℕ × ℕ :=
  (acc.1.or (if p x then some acc.2 else none), acc.2 + 1)

private theorem foldl_stepRevIdx_some {α : Type} (p : α → Bool) :
    ∀ (ys : List α) (i k : ℕ),
      (ys.foldl (fun acc x => stepRevIdx p x acc) (some i, k)).1 = some i
  | [], _, _ => rfl
  | _ :: rest, i, k => foldl_stepRevIdx_some p rest i (k + 1)

private theorem foldl_stepRevIdx_none {α : Type} (p : α → Bool) :
    ∀ (ys : List α) (k : ℕ),
      (ys.foldl (fun acc x => stepRevIdx p x acc) (none, k)).1 = (ys.findIdx? p).map (· + k)
  | [], _ => rfl
  | y :: rest, k => by
    rw [List.findIdx?_cons, List.foldl_cons]
    cases hp : p y
    · rw [show stepRevIdx p y (none, k) = (none, k + 1) by simp [stepRevIdx, hp],
        foldl_stepRevIdx_none p rest (k + 1)]
      rcases rest.findIdx? p with _ | m
      · rfl
      · simp only [Option.map_some]; exact congrArg some (by dsimp only; bound_solve)
    · rw [show stepRevIdx p y (none, k) = (some k, k + 1) by simp [stepRevIdx, hp],
        foldl_stepRevIdx_some p rest k (k + 1)]; simp

private theorem foldr_eq_foldl_rev {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), xs.foldr f z = xs.reverse.foldl (fun acc x => f x acc) z
  | [], _ => rfl
  | x :: rest, z => by
    rw [List.foldr_cons, foldr_eq_foldl_rev f rest z,
      List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem findRevHonestWiresIdxE_eval (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (ρ : Env Γ)
    (honestWires : List (Bytes × Party)) (Q : Party) (w : Bytes)
    (hLen : honestWires.length ≤ q)
    (hwires : wiresE.eval ρ = honestWires.map fun wp => (wp.1, partyEnc wp.2))
    (hq : qBE.eval ρ = partyEnc Q) (hw : wE.eval ρ = w) :
    (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE).eval ρ =
      honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) := by
  unfold findRevHonestWiresIdxE; rw [letE_eval]
  have htake : (honestWires.map fun wp => (wp.1, partyEnc wp.2)).take q =
      honestWires.map fun wp => (wp.1, partyEnc wp.2) := List.take_of_length_le (by simpa using hLen)
  simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, hwires, hq, hw, htake, List.foldr_map]
  have hfold : (honestWires.foldr (stepRevIdx (fun wp : Bytes × Party => wp.1 == w && wp.2 == Q.other))
      (none, 0)).1 = honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) := by
    rw [foldr_eq_foldl_rev, foldl_stepRevIdx_none]
    rcases honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with _ | _ <;> simp
  rw [← hfold]; congr 1; congr 1; funext wp acc
  rw [show (AOps).eval (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (wp.1, w) = (wp.1 == w) from rfl,
    CryptoGames.SM.boolEq_eval]
  rcases wp with ⟨_, _ | _⟩ <;> cases Q <;> rcases acc with ⟨_ | k, cnt⟩ <;>
    simp [stepRevIdx, otherE, partyEnc, Party.other, Expr.eval]

theorem findRevHonestWiresIdxE_cost (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) :
    (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE).cost ≤
      wiresE.cost + qBE.cost + wE.cost + 125 * q + 20 := by
  have hop : (AOps).cost (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
  rdsl_ub [findRevHonestWiresIdxE, boolEq, otherE, sessPureOp] using [hop]

theorem findRevHonestWiresIdxE_size (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) :
    (findRevHonestWiresIdxE C K Dh encPt encT decT lam q wiresE qBE wE).size ≤
      wiresE.size + qBE.size + wE.size + bits q + 60 := by
  have hop : ∀ (o : _root_.ReductionDsl.AtomicPureOp),
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  rdsl_ub [findRevHonestWiresIdxE, boolEq, otherE, sessPureOp,
      _root_.ReductionDsl.AtomicPureOp.opSize]
    using [hop]

end StateProjections

/-! ## Initializer and pure send helpers -/

section InitAndSendHelpers

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt := 0)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EB32" => CryptoVerification.E2E.Costed.B 32
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCC" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
local notation "emb" => sessionEmbed ℓ Pt C K Dh encPt encT decT lam

/-- Tracker-halted `spkLeakRed` initializer over `atomicSessionOps`. -/
@[expose] def spkInitHaltedC :
    Comp AOps PrfI [BV256] (.prod .unit (spkHaltedStTy ℓ Pt)) :=
  .bind (Comp.sample (I := PrfI) UniformSamplerTag.bool .unit)
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind (atomicDraw256 (I := PrfI) rfl)
          (.bind
            (Comp.query (I := PrfI) ()
              (sGroupOp .ptDh (.pair .v4 (sGroupOp .ptDh (.pair .v1 (sGroupOp .ptBase .unit))))))
            (let sE : Expr AOps _ BV256 := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
             let gsE : Expr AOps _ (liftTy (Pt := Pt) (e2eGsTy ℓ)) :=
               .letE
                 (.pair .v4 (.pair sE (.pair (sGroupOp .rootExpandPrg .v0) (.pair .v3 (.pair .v2 .v1)))))
                 (wk1Expr (liftE
                   (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
             .ret (.pair .unit (.pair (.pair sE gsE) (.pair (initKemFailTrackE emb .v1) .nil))))))))

theorem spkInitHaltedC_queries :
    (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkInitHaltedC, atomicDraw256, Comp.queries]

theorem spkInitHaltedC_cost_tier1 :
    (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).cost ≤ 70000 := by
  have hgs := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) rfl).trans
    (cost_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hq : (PrfI).qCost () = 3 := rfl
  have hs : (PrfI).smp.sCost UniformSamplerTag.bool = 1 := rfl
  rdsl_ub [spkInitHaltedC, _root_.ReductionDsl.AtomicGroupOp.cost]
    using [hgs, hq, hs, initKemFailTrackE_cost_le, cost_sGroupOp, atomicDraw256_cost, wk1Expr_cost]

theorem spkInitHaltedC_size_le :
    (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).size ≤ 6000 := by
  have hgs := (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)).trans
    (Nat.mul_le_mul_left 9 (size_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))
  rdsl_ub [spkInitHaltedC]
    using [hgs, initKemFailTrackE_size_le, size_sGroupOp, atomicDraw256_size, wk1Expr_size]

@[expose] def sendGate1E2EE : Expr EOps [.prod (e2eGsTy ℓ) .bool] .bool :=
  orE (.not (e2eSendOKE (.fst .v0) (.snd .v0))) (e2eGsWin (.fst .v0))

theorem cost_sendGate1E2EE :
    (sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 250 := by
  rdsl_ub [sendGate1E2EE, orE, e2eGsWin] using [cost_e2eSendOKE_le]

theorem size_sendGate1E2EE :
    (sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 50 := by
  rdsl_ub [sendGate1E2EE, orE, e2eGsWin] using [size_e2eSendOKE_le]

theorem eval_sendGate1E2EE (st : Gs) (party : Party) :
    (sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval
      (.cons (e2eGsEnc st, partyEnc party) .nil) =
    (!(configRefuseEarlyBobCorr decT encT).sendOK st party || st.win) := by
  let ρ0 : Env [.prod (e2eGsTy ℓ) .bool] := .cons (e2eGsEnc st, partyEnc party) .nil
  dsimp only [sendGate1E2EE]; rw [CryptoGames.SM.orE_eval]
  change (!(e2eSendOKE (ℓ := ℓ) (O' := EOps) (.fst .v0) (.snd .v0)).eval ρ0 ||
    (e2eGsWin (.fst (Expr.v0 (O := EOps)))).eval ρ0) = _
  rw [eval_e2eSendOKE (ℓ := ℓ) (Pt := Pt) (O' := EOps) decT encT (.fst .v0) (.snd .v0) ρ0 st party rfl rfl]
  rfl

@[expose] def sendGate2E2EE (qep : ℕ) :
    Expr EOps [.prod (e2eGsTy ℓ) (.prod .bool (.prod .bool .bool))] (.opt (e2eGsTy ℓ)) :=
  .caseOpt (e2eEpMgmtE 3 qep (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
    .none (.ite (.and (.fst (.snd .v1)) (.not (e2eSafeChE 3 .v0 (.fst (.snd (.snd .v1)))))) .none (.some .v0))

theorem cost_sendGate2E2EE (qep : ℕ) :
    (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep).cost ≤
      600 + bits qep + bits (qep + 1) := by
  rdsl_ub [sendGate2E2EE] using [cost_e2eEpMgmtE_le, cost_e2eSafeChE_le]

theorem size_sendGate2E2EE (qep : ℕ) :
    (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep).size ≤
      700 + 2 * bits qep := by
  rdsl_ub [sendGate2E2EE] using [size_e2eEpMgmtE_le, size_e2eSafeChE_le]

theorem eval_sendGate2E2EE (qep : ℕ) (st : Gs) (isChall : Bool) (party : Party) (bad : Bool) :
    (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep).eval
      (.cons (e2eGsEnc st, (isChall, (partyEnc party, bad))) .nil) =
    match st.epMgmt 3 qep party bad with
    | none => none
    | some s₁ => if isChall && !(s₁.safeCh 3 party) then none else some (e2eGsEnc s₁) := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod .bool .bool))
  let ρ0 : Env [t0] := .cons (e2eGsEnc st, (isChall, (partyEnc party, bad))) .nil
  have hep := eval_e2eEpMgmtE (ℓ := ℓ) (O' := EOps) 3 qep
    (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) ρ0 st party rfl rfl
  conv_lhs => unfold sendGate2E2EE Expr.eval
  rw [show (e2eEpMgmtE 3 qep (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))).eval
      (Env.cons (t := t0) (e2eGsEnc st, (isChall, (partyEnc party, bad))) .nil) =
      Option.map e2eGsEnc (st.epMgmt 3 qep party bad) from hep]
  cases st.epMgmt 3 qep party bad with
  | none => rfl
  | some s₁ =>
    let ρ1 : Env [e2eGsTy ℓ, t0] := .cons (e2eGsEnc s₁) ρ0
    dsimp only [Option.map]; rw [CryptoGames.SM.ite_eval]
    change (if isChall && !(e2eSafeChE (ℓ := ℓ) (O' := EOps) 3 .v0 (.fst (.snd (.snd .v1)))).eval ρ1
      then none else some (e2eGsEnc s₁)) = _
    rw [eval_e2eSafeChE (ℓ := ℓ) (O' := EOps) 3 .v0 (.fst (.snd (.snd .v1))) ρ1 s₁ party rfl rfl]

@[expose] def sendPrepInE2EE :
    Expr EOps
      [.prod (e2eGsTy ℓ) (.prod (e2eGsTy ℓ) (.prod .bool (.prod .bool (.prod EPlainT EPlainT))))]
      (.prod EGhostStT EPlainT) :=
  .pair (pGet (e2eGsSt (.fst (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))
    (.ite (.and (.fst (.snd (.snd .v0))) (e2eGsB (.fst .v0)))
      (.snd (.snd (.snd (.snd (.snd .v0))))) (.fst (.snd (.snd (.snd (.snd .v0))))))

theorem cost_sendPrepInE2EE :
    (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 80 := by
  simp only [sendPrepInE2EE, pGet, e2eGsSt, e2eGsB, Expr.cost, Expr.v0]; bound_solve

theorem size_sendPrepInE2EE :
    (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 80 := by
  simp only [sendPrepInE2EE, pGet, e2eGsSt, e2eGsB, Expr.size, Expr.v0]; bound_solve

theorem eval_sendPrepInE2EE (st s₁ : Gs) (isChall : Bool) (party : Party) (m0 m1 : Plain ℓ) :
    (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval
      (.cons (e2eGsEnc st, (e2eGsEnc s₁, (isChall, (partyEnc party, (m0, m1))))) .nil) =
    (s₁.st party, if isChall && st.b then m1 else m0) := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod (e2eGsTy ℓ) (.prod .bool (.prod .bool (.prod EPlainT EPlainT))))
  let ρ0 : Env [t0] := .cons (e2eGsEnc st, (e2eGsEnc s₁, (isChall, (partyEnc party, (m0, m1))))) .nil
  change ((pGet (e2eGsSt (.fst (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))).eval ρ0,
    if isChall && st.b then m1 else m0) = _
  rw [CryptoGames.SM.pGet_eval (O' := EOps)
    (e2eGsSt (.fst (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) ρ0 s₁.st party rfl rfl]

@[expose] def sendPostE2EE (q : ℕ) :
    Expr EOps
      [.prod (e2eGsTy ℓ) (.prod (e2eGsTy ℓ) (.prod .bool (.prod .bool
        (.prod EPlainT (.prod EPlainT (.prod EGhostStT EB32))))))]
      (.prod EsmRT (e2eGsTy ℓ)) :=
  let s1 := Expr.fst (.snd .v0)
  let isChall := Expr.fst (.snd (.snd .v0))
  let p := Expr.fst (.snd (.snd (.snd .v0)))
  let m0 := Expr.fst (.snd (.snd (.snd (.snd .v0))))
  let m1 := Expr.fst (.snd (.snd (.snd (.snd (.snd .v0)))))
  let st' := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
  let ct' := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
  let mSend := Expr.ite (.and isChall (e2eGsB (.fst .v0))) m1 m0
  let posE : Expr EOps _ posTy :=
    .pair p (.pair (pGet (e2eGsEpoch s1) p) (.add (pGet (e2eGsIdx s1) p) (.nat 1)))
  .pair (smRWireE (.some ct')) (e2eRecordE q 3 s1 p st' posE mSend ct' isChall)

theorem cost_sendPostE2EE (q : ℕ) :
    (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).cost ≤
      500 + 250 * q := by
  rdsl_ub [sendPostE2EE, pGet, e2eGsB, e2eGsEpoch, e2eGsIdx] using [cost_e2eRecordE_le, cost_smRWireE]

theorem size_sendPostE2EE (q : ℕ) :
    (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).size ≤
      760 + 2 * bits q := by
  rdsl_ub [sendPostE2EE, pGet, e2eGsB, e2eGsEpoch, e2eGsIdx] using [size_e2eRecordE_le, size_smRWireE_le]

theorem eval_sendPostE2EE (q : ℕ) (st s₁ : Gs) (isChall : Bool) (party : Party)
    (m0 m1 : Plain ℓ) (st' : GhostState Bytes) (ct' : Bytes)
    (htr : s₁.trans.length ≤ q) (hcp : (dedupComp s₁.comp).length ≤ q) :
    (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).eval
      (.cons (e2eGsEnc st, (e2eGsEnc s₁, (isChall, (partyEnc party, (m0, (m1, (st', ct'))))))) .nil) =
    let mSend := if isChall && st.b then m1 else m0
    ((some ct', (none, none)),
     e2eGsEnc (s₁.record 3 party st' ⟨⟨party, s₁.epoch party, s₁.idx party + 1⟩, mSend, ct'⟩ isChall)) := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod (e2eGsTy ℓ) (.prod .bool (.prod .bool
    (.prod EPlainT (.prod EPlainT (.prod EGhostStT EB32))))))
  let ρ0 : Env [t0] :=
    .cons (e2eGsEnc st, (e2eGsEnc s₁, (isChall, (partyEnc party, (m0, (m1, (st', ct'))))))) .nil
  let s1 : Expr EOps [t0] (e2eGsTy ℓ) := .fst (.snd .v0)
  let p : Expr EOps [t0] .bool := .fst (.snd (.snd (.snd .v0)))
  let posE : Expr EOps [t0] posTy :=
    .pair p (.pair (pGet (e2eGsEpoch s1) p) (.add (pGet (e2eGsIdx s1) p) (.nat 1)))
  have hpos : posE.eval ρ0 = posEnc ⟨party, s₁.epoch party, s₁.idx party + 1⟩ := by
    change (partyEnc party, ((pGet (e2eGsEpoch s1) p).eval ρ0, (pGet (e2eGsIdx s1) p).eval ρ0 + 1)) = _
    rw [CryptoGames.SM.pGet_eval (t := .nat) (O' := EOps) (e2eGsEpoch s1) p ρ0 s₁.epoch party rfl rfl,
      CryptoGames.SM.pGet_eval (t := .nat) (O' := EOps) (e2eGsIdx s1) p ρ0 s₁.idx party rfl rfl]; rfl
  change ((some ct', (none, none)),
    (e2eRecordE q 3 s1 p (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) posE
      (.ite (.and (.fst (.snd (.snd .v0))) (e2eGsB (.fst .v0)))
        (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) (.fst (.snd (.snd (.snd (.snd .v0))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.fst (.snd (.snd .v0)))).eval ρ0) = _
  rw [eval_e2eRecordE (ℓ := ℓ) (O' := EOps) q 3 s1 p _ posE _ _ _
    ρ0 s₁ party ⟨party, s₁.epoch party, s₁.idx party + 1⟩ htr hcp rfl rfl hpos]; rfl

/-! ## Send/challenge and deliver handlers -/

@[expose, reducible] def sendOrChallArgT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.prod .bool (.prod (PlainT (ℓ := ℓ) (Pt := Pt))
    (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (.opt (BV512 (ℓ := ℓ) (Pt := Pt))))))

/-- Unified tracker-halted `transmit`/`chall` handler over `atomicSessionOps` and `PrfI`. -/
@[expose] def spkSendOrChallHaltedC (q qep : ℕ) :
    Comp AOps PrfI [.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)]
      (.prod (smRT GhostStT) (spkHaltedStTy ℓ Pt)) :=
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI
  let noneAns {Γ : List (Ty ASig)} : Expr AOps Γ (smRT GhostStT) := .pair .none (.pair .none .none)
  let gate1A := Expr.letE (.pair (.snd (.fst (.fst .v0))) (.fst (.snd (.snd .v0))))
    (wk1Expr (liftE (sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .ite gate1A
    (.ret (.pair noneAns (.fst .v0)))
    (.bind (.ret (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.bind (wk1Comp (liftCC (e2eSamIfNec512C coins (.v0 : Expr EOps [.opt EBV512] (.opt EBV512)))))
        (let gate2A : Expr AOps _ (.opt (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
           .letE (.pair (.snd (.fst (.fst .v2))) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.snd .v0))))
             (wk1Expr (liftE (sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep)))
         .caseOpt gate2A
           (.ret (.pair noneAns (.fst .v2)))
           (.bind (stepKemFailSendC emb q (I := PrfI) (.fst (.snd (.fst .v3))) (.fst (.snd (.snd .v3))) (.fst .v1))
             (let stH4 := Expr.fst .v4
              let arg4 := Expr.snd .v4
              .ite (.fst .v0)
                (.ret (.pair noneAns (.pair (.fst stH4) (.pair (.snd .v0) (.snd (.snd stH4))))))
                (let prepInA : Expr AOps _ (.prod GhostStT PlainT) :=
                   .letE (.pair (.snd (.fst stH4)) (.pair .v1 (.pair (.fst arg4) (.pair (.fst (.snd arg4))
                     (.pair (.fst (.snd (.snd arg4))) (.fst (.snd (.snd (.snd arg4)))))))))
                     (wk1Expr (liftE (sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
                 .bind (.ret (.pair (.fst prepInA) (.pair (.snd prepInA) (.fst .v2))))
                   (.bind
                     (wk1Comp (liftCC (drSendC hooks (coinE2EIface PrfI)
                       (.v0 : Expr EOps [.prod EGhostStT (.prod EPlainT EBV512)] _))))
                     (let vRoot6 : Expr AOps _ (.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)) :=
                        .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
                      let arg6 := Expr.snd vRoot6
                      let postA :=
                        Expr.letE
                          (.pair (.snd (.fst (.fst vRoot6))) (.pair .v3 (.pair (.fst arg6) (.pair (.fst (.snd arg6))
                            (.pair (.fst (.snd (.snd arg6))) (.pair (.fst (.snd (.snd (.snd arg6)))) .v0))))))
                          (wk1Expr (liftE (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
                      let vRoot7 : Expr AOps _ (.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)) :=
                        .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
                      .ret
                        (.letE postA
                          (.pair (.fst .v0)
                            (.pair (.pair (.fst (.fst (.fst vRoot7))) (.snd .v0))
                              (.pair (.snd .v3)
                                (.cons (.pair (.snd .v1) (.fst (.snd (.snd vRoot7))))
                                  (.snd (.snd (.fst vRoot7))))))))))))))))

theorem spkSendOrChallHaltedC_queries_zero (q qep : ℕ) :
    (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  simp [spkSendOrChallHaltedC, wk1Comp_queries, liftCompCoins_queries_zero,
    stepKemFailSendC_queries_zero, Comp.queries]

private theorem liftCompCoins_drSendC_cost_le :
    (liftCC (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
        (Γ := [.prod EGhostStT (.prod EPlainT EBV512)]) .v0)).cost ≤
      1 + 67810 + 10 * (ℓ / 32 + 1) :=
  ((liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl _
    (by rw [noKemKeyGenComp_drSendC]; rfl)).trans
    (drSendC_cost _ _ .v0)).trans (by simp [Expr.v0, Expr.cost])

theorem spkSendOrChallHaltedC_cost_tier1 (q qep : ℕ) :
    (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).cost ≤
      1300000 + 10 * (ℓ / 32 + 1) + 310 * q + 32 * bits qep + 32 * bits (qep + 1) := by
  have liftEC : ∀ {Γ t} (e : Expr EOps Γ t) {b : ℕ}, e.cost ≤ b → (liftE e).cost ≤ 32 * b :=
    fun {_ _} e {_} hb => (liftExpr_cost e).trans (Nat.mul_le_mul_left 32 hb)
  have hg1 := liftEC _ (cost_sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hg2 := liftEC _ (cost_sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep)
  have hprep := liftEC _ (cost_sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hpost := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) rfl).trans
    (cost_sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
  have hsam := (liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (e2eSamIfNec512C (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI)
      (.v0 : Expr EOps [.opt EBV512] _))).trans
    (Nat.mul_le_mul_left 32 (e2eSamIfNec512C_cost _ _))
  rdsl_ub [spkSendOrChallHaltedC]
    using [hg1, hsam, hg2, stepKemFailSendC_cost_le, hprep, liftCompCoins_drSendC_cost_le,
      hpost, wk1Comp_cost, wk1Expr_cost]

theorem spkSendOrChallHaltedC_size_le (q qep : ℕ) :
    (spkSendOrChallHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).size ≤
      200000 + 18 * bits q + 18 * bits qep + bits (q + 1) := by
  have liftES : ∀ {Γ t} (e : Expr EOps Γ t) {b : ℕ}, e.size ≤ b → (liftE e).size ≤ 9 * b :=
    fun {_ _} e {_} hb => (liftExpr_size_le e).trans (Nat.mul_le_mul_left 9 hb)
  have hg1 := liftES _ (size_sendGate1E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hg2 := liftES _ (size_sendGate2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) qep)
  have hprep := liftES _ (size_sendPrepInE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hpost := liftES _ (size_sendPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
  have hsam := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (e2eSamIfNec512C (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI)
      (.v0 : Expr EOps [.opt EBV512] _))).trans
    (Nat.mul_le_mul_left 9 (show _ ≤ 20 by
      simp [e2eSamIfNec512C, coinE2ESamplers, mkE2ECoinSamplers, Comp.size, Expr.size, Expr.v0]))
  have hdr := (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface PrfI)
      (.v0 : Expr EOps [.prod EGhostStT (.prod EPlainT EBV512)] _))).trans
    (Nat.mul_le_mul_left 9 (by
      simpa only [Expr.size, Expr.v0] using drSendC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims)
        (C := C) (K := K) (decT := decT) (encT := encT) (coinE2EIface PrfI)
        (.v0 : Expr EOps [.prod EGhostStT (.prod EPlainT EBV512)] _)))
  rdsl_ub [spkSendOrChallHaltedC]
    using [hg1, hsam, hg2, stepKemFailSendC_size_le, hprep, hdr, hpost, wk1Comp_size, wk1Expr_size]

/-- Tracker-updating `.dl` (`deliverSpkTrackHalted`) handler over `atomicSessionOps` and `PrfI`. -/
@[expose] def spkDlArmHaltedC (q : ℕ) :
    Comp AOps PrfI [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))]
      (.prod (smRT GhostStT) (spkHaltedStTy ℓ Pt)) :=
  .bind (.ret (findRevHonestWiresIdxE C K Dh encPt encT decT lam q
      (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0))))
    (.bind (.ret (.pair (.fst (.fst (.fst .v1))) (.pair (.snd (.fst (.fst .v1))) (.snd .v1))))
      (.bind (wk1Comp (spkDlArmC C K Dh encPt encT decT lam q))
        (let tr' := kemOnDeliverPostE emb q (.fst (.snd .v3)) .v2 (.fst (.snd (.fst .v0)))
           (.fst (.snd (.fst .v3)))
         .ret (.pair (.fst .v0) (.pair (.snd .v0) (.pair tr' (.snd (.snd (.fst .v3)))))))))

theorem spkDlArmHaltedC_queries (q : ℕ) :
    (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkDlArmHaltedC, wk1Comp_queries, spkDlArmC_queries, Comp.queries]

theorem spkDlArmHaltedC_cost_tier1 (q : ℕ) :
    (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).cost ≤
      5120000 + 9 * (ℓ / 32 + 1) + 670 * q := by
  rdsl_ub [spkDlArmHaltedC]
    using [findRevHonestWiresIdxE_cost, spkDlArmC_cost_tier1, kemOnDeliverPostE_cost_le, wk1Comp_cost]

theorem spkDlArmHaltedC_size_le (q : ℕ) :
    (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).size ≤
      765000 + 54 * bits q := by
  rdsl_ub [spkDlArmHaltedC]
    using [findRevHonestWiresIdxE_size, spkDlArmC_size_le, kemOnDeliverPostE_size_le, wk1Comp_size]

end InitAndSendHelpers

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
