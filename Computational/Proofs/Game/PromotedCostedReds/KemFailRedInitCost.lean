/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State

/-!
# Cost Bounds for `KemFailRedInit`

Proves static `.cost` bounds for `initSimCAtomicE` and `initKemTrackAtomicE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost

open _root_.ReductionDsl (Ty Expr bits atomicSig atomicSessionOps B BV256
  AtomicPureOp AtomicSpqrKemOp)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_zero cost_eLet)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (cost_initSimCE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (
  initSimCAtomicE initV1BraidStAtomicE initKemTrackAtomicE)

section CostAndDescBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
theorem initSimCAtomicE_cost {Γ : List (Ty ASig)} (pqrKeyE : Expr AOps Γ BV256) :
    (initSimCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) pqrKeyE).cost ≤ pqrKeyE.cost + 520 := by
  let pqA : Expr AOps (BV256 :: Γ) (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero))
  let pqB : Expr AOps (BV256 :: Γ) (B 32) :=
    sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))
  have hc := cost_initSimCE pqA pqB
  have hcA : pqA.cost = 213 := rfl
  have hcB : pqB.cost = 213 := rfl
  dsimp only [initSimCAtomicE]
  rw [cost_eLet]
  dsimp only [pqA, pqB] at hc hcA hcB
  omega

omit [SampleableType Pt] in
theorem initKemTrackAtomicE_cost {Γ : List (Ty ASig)} (pqrKeyE : Expr AOps Γ BV256) :
    (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) pqrKeyE).cost ≤ pqrKeyE.cost + 3500 := by
  have hb0 : bits 0 = 1 := bits_zero
  have h32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have h_pure (o : AtomicPureOp) :
      (AOps).cost (Sum.inl (Sum.inl (Sum.inl (Sum.inl o)))) = o.cost ℓ := rfl
  have h_spqr (o : AtomicSpqrKemOp) : (AOps).cost (Sum.inr o) = o.cost := rfl
  dsimp only [initKemTrackAtomicE, initV1BraidStAtomicE]
  rw [cost_eLet]
  simp only [Expr.cost, h_pure, h_spqr, AtomicPureOp.cost, AtomicSpqrKemOp.cost,
    hb0, h32, List.length_nil]
  omega

end CostAndDescBounds

end Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
