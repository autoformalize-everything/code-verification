/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.Ratchet.LibsignalSimDF
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SessionCostedBase

/-!
# Outer Loop, Cost, and Program-Size Bounds for `SimDeliverForge`

Assembles single-session `simDeliverForge` costed reduction programs from a single-query step
computation and bounds their execution cost, query count, and syntactic description bit-length
(`atomicDFRedDescBits`).-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Expr Comp GameCodec CostedReduction bits reductionSizeBudget
  isGameQuery atomicSig atomicSamplers atomicSessionOps fig8SmIfaceDF e2eSessionCodec
  B PB BV128 BV256 U64 PK PlainT PtT GhostStT smQT smRT fig8CtT
  fig8HdrT fsRecvStT lctT wireSaltCtT)
open _root_.CryptoGames.SM (posTy)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM.Construction.DeliverForge (specDF MakesAtMostQueriesDF)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget ratchetCostBudget_pos GRedBounded)
open _root_.CryptoVerification.E2E.Costed (gRedBounded_of_bounds)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_mul_le)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSamplers_sizeHonest atomicSessionOps_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (sessPureOp sessSpqrKemOp atomicDraw256 atomicDraw256_cost atomicDraw256_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (session_cost_le_ratchetCostBudget dummyBoolSessionRed
   dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
  (atomicSortDescBits atomicTyDescBits varIdx atomicPureOpDescBits
   atomicSessionOpDescBits atomicExprDescBits atomicCompDescBits
   descBitBudget ratchetDescBudget)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (simRecT ghostChainT initSimMirE keptUnknownE initSimCE cost_initSimCE
   two_mul_expr_size_le_atomicExprDescBits two_mul_comp_size_le_atomicCompDescBits)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullT atomicTyDescBits_dfFullT simDeliverForgeInitC simDeliverForgeFinishC
   simDeliverForgeProgOfStep)

export Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullT dfFullEnc dfFullDec dfFullDec_dfFullEnc atomicTyDescBits_dfFullT)
export Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeInitImpl simDeliverForgeInitC simDeliverForgeInitC_eval
   simDeliverForgeFinishC simDeliverForgeFinishC_eval)
export Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeProgOfStep simDeliverForgeProgOfStep_eval_san
   simDeliverForgeProgOfStep_eval_sanQ)

abbrev SimDeliverForgeRedProg (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) : Type :=
  CostedReduction
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fig8SmIfaceDF ℓ Pt)
    (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool

section LoopAndCost

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFStep" => Comp AOps (fig8SmIfaceDF ℓ Pt)
  [dfFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfFullT ℓ Pt))

theorem simDeliverForgeInitC_queries_zero (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 := by
  simp [simDeliverForgeInitC, Comp.queries, atomicDraw256_queries_zero]

theorem simDeliverForgeInitC_cost_le :
    (simDeliverForgeInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 610 := by
  let pqA : Expr AOps [BV256, .unit] (B 32) := sessSpqrKemOp .spqrV1InitOp (.pair (.bool true) (.var .zero))
  let pqB : Expr AOps [BV256, .unit] (B 32) := sessSpqrKemOp .spqrV1InitOp (.pair (.bool false) (.var .zero))
  have hc := cost_initSimCE pqA pqB
  have hcA : pqA.cost = 213 := rfl
  have hcB : pqB.cost = 213 := rfl
  have hdraw := atomicDraw256_cost (ℓ := ℓ) (Pt := Pt) (O := AOps) (I := fig8SmIfaceDF ℓ Pt) (Γ := [.unit]) rfl
  dsimp only [simDeliverForgeInitC, Comp.cost, Expr.cost]
  dsimp only [pqA, pqB] at hc hcA hcB; rw [hdraw]; omega

theorem simDeliverForgeFinishC_queries_zero (w : (fig8SmIfaceDF ℓ Pt).Tag → ℕ) :
    (simDeliverForgeFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries w (fun _ => 0) = 0 := rfl

theorem simDeliverForgeFinishC_cost_le :
    (simDeliverForgeFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 4 := by
  simp [simDeliverForgeFinishC, Comp.cost, Expr.cost]

theorem simDeliverForgeProgOfStep_totalQueries_le (q : ℕ) (step : DFStep)
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  unfold simDeliverForgeProgOfStep; split_ifs with hℓ
  · simp only [CostedReduction.totalQueries, simDeliverForgeInitC_queries_zero,
      simDeliverForgeFinishC_queries_zero, zero_add, add_zero]
    exact (Nat.mul_le_mul_left q hstep_q).trans (by omega)
  · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le q

theorem simDeliverForgeProgOfStep_totalCost_le (qep q : ℕ) (step : DFStep)
    (hstep_c : ℓ < 10 ^ 6 → step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1)) :
    (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step).totalCost q ≤
      ratchetCostBudget q (qep + 1) := by
  unfold simDeliverForgeProgOfStep; split_ifs with hℓ
  · have hi := simDeliverForgeInitC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := hstep_c hℓ
    have hmul := Nat.mul_le_mul_left q (show max 1 (step.cost + 16) ≤
      199000020 + 100000000 * q + 4096 * bits (qep + 1) by omega)
    exact (show CostedReduction.totalCost _ q ≤
        610 + q * (199000020 + 100000000 * q + 4096 * bits (qep + 1)) + 4 by
      dsimp only [CostedReduction.totalCost]; omega).trans
      (session_cost_le_ratchetCostBudget q (qep + 1)
        610 4 199000020 100000000 4096 (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact dummyBoolSessionRed_totalCost_le (fig8SmIfaceDF ℓ Pt) rfl .unit q (qep + 1)

theorem simDeliverForgeProgOfStep_makesAtMostQueriesDF (q : ℕ) (step : DFStep)
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    MakesAtMostQueriesDF
      ((simDeliverForgeProgOfStep C K Dh encPt encT decT lam step).eval (fun _ => A) ()) q := by
  rw [CryptoGames.Ratchet.LibsignalSim.makesAtMostQueriesDF_iff_isGameQuery]
  have h := CostedReduction.queryBound_eval
    (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step)
    (isGameQuery (G := specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)))
    (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun n => by simp [isGameQuery, OracleComp.isQueryBoundP_query_iff])
    (fun _ => A) q (fun _ => SessionProgCommon.isQueryBoundP_of_makesAtMostQueries hq) ()
  exact h.mono (simDeliverForgeProgOfStep_totalQueries_le C K Dh encPt encT decT lam q step hstep_q)

end LoopAndCost

section DescBits

/-- Total syntactic description bit-length of a session-level `CostedReduction` over
`atomicSessionOps` and `fig8SmIfaceDF` (charging `8` bits per sampler and oracle tag). -/
@[expose] def atomicDFRedDescBits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {GC : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIfaceDF ℓ Pt) G GC rIn aIn aOut out) : ℕ :=
  atomicTyDescBits R.σ + atomicTyDescBits rIn + atomicTyDescBits aIn +
    atomicTyDescBits aOut + atomicTyDescBits out +
    (atomicTyDescBits GC.Q + atomicTyDescBits GC.R) +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.init +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.handle +
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.finish

private theorem simDeliverForgeInitC_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (simDeliverForgeInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 2500 := by
  have hb0 : bits 0 = 1 := by decide
  have hb32 : bits ((32 : ℕ+) : ℕ) = 6 := by decide
  dsimp only [simDeliverForgeInitC, atomicDraw256, initSimCE, initSimMirE, keptUnknownE,
    sessPureOp, sessSpqrKemOp, simRecT, ghostChainT, posTy, PlainT, PK,
    B, PB, fig8CtT, fig8HdrT, fsRecvStT, lctT, wireSaltCtT, BV128, U64,
    BV256, PtT, varIdx, atomicCompDescBits, atomicExprDescBits, atomicSessionOpDescBits,
    atomicPureOpDescBits, atomicTyDescBits, atomicSortDescBits]
  rw [hb0, hb32]; omega

private theorem simDeliverForgeFinishC_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
      (simDeliverForgeFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ≤ 50 := by
  have hb1 : bits 1 = 1 := by decide
  dsimp only [simDeliverForgeFinishC, varIdx, atomicCompDescBits, atomicExprDescBits]
  rw [hb1]; omega

private theorem e2eCodec_descBits_le (ℓ : ℕ) (Pt : Type) :
    atomicTyDescBits (e2eSessionCodec ℓ Pt).Q ≤ 200 ∧
      atomicTyDescBits (e2eSessionCodec ℓ Pt).R ≤ 200 := by
  have hb32 : bits ((32 : ℕ+) : ℕ) = 6 := by decide
  refine ⟨?_, ?_⟩
  · dsimp only [e2eSessionCodec, smQT, B, atomicTyDescBits, atomicSortDescBits]; rw [hb32]; omega
  · dsimp only [e2eSessionCodec, smRT, atomicTyDescBits, atomicSortDescBits]; omega

theorem simDeliverForgeProgOfStep_descBits_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfFullT ℓ Pt)))
    (hstep_d : ℓ < 10 ^ 6 →
      atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1))) :
    atomicDFRedDescBits (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step) ≤
      ratchetDescBudget q (qep + 1) := by
  obtain ⟨hcodecQ, hcodecR⟩ := e2eCodec_descBits_le ℓ Pt
  have hu : atomicTyDescBits (.unit : Ty (atomicSig ℓ Pt)) = 4 := rfl
  have hb : atomicTyDescBits (.bool : Ty (atomicSig ℓ Pt)) = 4 := rfl
  unfold simDeliverForgeProgOfStep; split_ifs with hℓ
  · unfold atomicDFRedDescBits ratchetDescBudget descBitBudget
    have hσ := atomicTyDescBits_dfFullT ℓ Pt
    have hi := simDeliverForgeInitC_descBits_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishC_descBits_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hs := hstep_d hℓ
    dsimp only at hcodecQ hcodecR hi hf hs ⊢; omega
  · unfold atomicDFRedDescBits ratchetDescBudget descBitBudget
    have hsig : atomicTyDescBits
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIfaceDF ℓ Pt) .unit).σ = 4 := rfl
    have hh : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIfaceDF ℓ Pt) .unit).handle ≤ 300 := by
      have hb32 : bits ((32 : ℕ+) : ℕ) = 6 := by decide
      dsimp only [dummyBoolSessionRed, e2eSessionCodec, smRT,
        atomicCompDescBits, atomicExprDescBits, atomicTyDescBits, atomicSortDescBits]
      rw [hb32]; omega
    have hi : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIfaceDF ℓ Pt) .unit).init ≤ 50 := by
      dsimp only [dummyBoolSessionRed, atomicCompDescBits, atomicExprDescBits]; omega
    have hf : atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8)
        (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (fig8SmIfaceDF ℓ Pt) .unit).finish ≤ 50 := by
      dsimp only [dummyBoolSessionRed, atomicCompDescBits, atomicExprDescBits]; omega
    omega

theorem two_mul_atomicSessionOps_opSize_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    2 * (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).opSize o ≤
      atomicSessionOpDescBits o := by
  rcases o with (((o | (_ | _)) | _) | (_ | _)) | _
  · cases o <;>
      dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
        _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.Ops.sum, Sum.elim, _root_.ReductionDsl.AtomicPureOp.opSize,
        atomicSessionOpDescBits, KemFailRedLoopAndCost.atomicPureOpDescBits] <;> omega
  all_goals dsimp only [atomicSessionOps, _root_.ReductionDsl.atomicFig8Ops,
    _root_.ReductionDsl.atomicFsOps, _root_.ReductionDsl.Ops.sum, Sum.elim,
    atomicSessionOpDescBits]; omega

theorem simDeliverForgeProgOfStep_gRedBounded {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (step : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfFullT ℓ Pt)))
    (hstep_q : step.queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hstep_c : ℓ < 10 ^ 6 → step.cost ≤ 199000000 + 100000000 * q + 4096 * bits (qep + 1))
    (hstep_d : ℓ < 10 ^ 6 →
      atomicCompDescBits atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) step ≤
        2 ^ 21 + 2 ^ 13 * bits (ratchetCostBudget q (qep + 1) + (qep + 1)))
    (hqep : qep ≤ q + 10) :
    GRedBounded (simDeliverForgeProgOfStep C K Dh encPt encT decT lam step)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) := by
  refine gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1))
    (simDeliverForgeProgOfStep_totalCost_le C K Dh encPt encT decT lam qep q step hstep_c)
    ?_ (simDeliverForgeProgOfStep_totalQueries_le C K Dh encPt encT decT lam q step hstep_q)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (atomicSamplers_sizeHonest ℓ Pt) (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.fig8SmIfaceDF_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
  set R := simDeliverForgeProgOfStep C K Dh encPt encT decT lam step
  have h2R : 2 * R.size ≤ atomicDFRedDescBits R := by
    unfold CostedReduction.size atomicDFRedDescBits
    have := two_mul_comp_size_le_atomicCompDescBits (I := fig8SmIfaceDF ℓ Pt)
      atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.init two_mul_atomicSessionOps_opSize_le
    have := two_mul_comp_size_le_atomicCompDescBits (I := fig8SmIfaceDF ℓ Pt)
      atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.handle two_mul_atomicSessionOps_opSize_le
    have := two_mul_comp_size_le_atomicCompDescBits (I := fig8SmIfaceDF ℓ Pt)
      atomicSessionOpDescBits (fun _ => 8) (fun _ => 8) R.finish two_mul_atomicSessionOps_opSize_le
    omega
  have h2 := h2R.trans (simDeliverForgeProgOfStep_descBits_le C K Dh encPt encT decT lam qep q step hstep_d)
  dsimp only [ratchetDescBudget, descBitBudget] at h2
  set B := ratchetCostBudget q (qep + 1)
  have hBpos : 16777216 * (q + 1) ≤ B := ratchetCostBudget_pos q (qep + 1)
  have hbits : bits (B + (qep + 1)) ≤ 3 + bits B := by
    have := bits_mono (show B + (qep + 1) ≤ 4 * B by omega)
    have := bits_mul_le 4 B
    have : bits 4 = 3 := by decide
    omega
  have : 2 ^ 22 + 3 * 2 ^ 12 ≤ reductionSizeBudget := by decide
  omega

end DescBits

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase
