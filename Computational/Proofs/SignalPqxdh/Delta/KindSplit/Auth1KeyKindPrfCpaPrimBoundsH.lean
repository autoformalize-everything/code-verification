/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.AtomicLift
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhSessionSplit
import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline

/-!
# Structural primitive caps for the hoisted one-key Auth `ck`, `mk`, `int`, and `cpa` programs

Route B (i): `IsQueryBoundP` caps at `primQueryBudget` for the hoisted programs
`prfCk1KeyKindProgH`, `prfMsgKeys1KeyKindProgH`, `prfHmac1KeyKindProgH` (single-stage, against a
`b`-bounded Auth adversary) and `aeadCpa1KeyKindProgH` (stage-wise, fuel `b.q_total`, default
`false`), from the per-arm H prim-query bounds in `AuthCoreKCostH` / `AuthCoreKCostCpaH`.
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH

public section

set_option autoImplicit false

open OracleComp (IsQueryBoundP isQueryBoundP_query_iff)
open _root_.ReductionDsl (CostedReduction)
open _root_.SignalPqxdh (Setup QueryBudget AuthAdversary BoundedAdv PrimBaseSpec isPrimQuery₀
  isPrimQuery prfMsgKeysSpec prfHmacSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (primQueryBudget authPrimIfacePrimQueryWeight
  authChalIfacePrimQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfCk1KeyKindProgH prfMsgKeys1KeyKindProgH prfHmac1KeyKindProgH
  aeadCpa1KeyKindProgH cpaKindInitC cpaKindHandlePreC cpaKindChDoneC cpaKindResumeC
  cpaKindHandlePostC cpaKindFinishC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowInitC_queries shadowFstC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH (
  prfCkKindInitC_queries_prim_le prfCkKindHandleC_queries_prim_le prfCkKindFinishC_queries_prim_le
  prfMkKindInitC_queries_prim_le prfMkKindHandleC_queries_prim_le prfMkKindFinishC_queries_prim_le
  prfHmacKindInitC_queries_prim_le prfHmacKindHandleC_queries_prim_le
  prfHmacKindFinishC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH (
  cpaKindInitC_queries_prim_le cpaKindHandlePreC_queries_prim_le cpaKindChDoneC_queries_prim_le
  cpaKindResumeC_queries_prim_le cpaKindHandlePostC_queries_prim_le cpaKindFinishC_queries_prim_le)
open SignalPqxdh.Security.ReductionDsl.AuthHs (authAdv_gameBound)

/-! ## Total prim-query bounds -/

theorem prfCk1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hI := prfCkKindInitC_queries_prim_le S b
  have hH := prfCkKindHandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hF := prfCkKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  dsimp only [prfCk1KeyKindProgH, CostedReduction.totalQueries]
  simp only [shadowInitC_queries, shadowFstC_queries]
  unfold primQueryBudget
  nlinarith

theorem prfMsgKeys1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hI := prfMkKindInitC_queries_prim_le S b
  have hH := prfMkKindHandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hF := prfMkKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  dsimp only [prfMsgKeys1KeyKindProgH, CostedReduction.totalQueries]
  simp only [shadowInitC_queries, shadowFstC_queries]
  unfold primQueryBudget
  nlinarith

theorem prfHmac1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).totalQueries authChalIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hI := prfHmacKindInitC_queries_prim_le S b
  have hH := prfHmacKindHandleC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hF := prfHmacKindFinishC_queries_prim_le (AuthKindFuels.ofBudget S b)
  dsimp only [prfHmac1KeyKindProgH, CostedReduction.totalQueries]
  simp only [shadowInitC_queries, shadowFstC_queries]
  unfold primQueryBudget
  nlinarith

theorem aeadCpa1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (aeadCpa1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hInit := cpaKindInitC_queries_prim_le S b
  have hPre := cpaKindHandlePreC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hPost := cpaKindHandlePostC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hDone := cpaKindChDoneC_queries_prim_le
  have hRes := cpaKindResumeC_queries_prim_le S
  have hFin := cpaKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  dsimp only [aeadCpa1KeyKindProgH, _root_.ReductionDsl.TwoStageCostedReduction.totalQueries]
  simp only [shadowInitC_queries, shadowFstC_queries]
  unfold primQueryBudget
  have hMaxH : max ((cpaKindHandlePreC S (AuthKindFuels.ofBudget S b)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((cpaKindHandlePostC S (AuthKindFuels.ofBudget S b)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤
      40 + 30 * S.N_dh + 12 * S.N_sess_tot := max_le hPre hPost
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  have hMaxDR : max (cpaKindChDoneC.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
      ((cpaKindResumeC S).queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight) ≤ 3 :=
    max_le (by omega) hRes
  nlinarith

/-! ## Side conditions -/

theorem authPrim_hw : ∀ (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote),
    isPrimQuery₀ (pqAuthPrimIface.enc g x) = true → 1 ≤ authPrimIfacePrimQueryWeight g :=
  fun _ _ _ => Nat.le_refl 1

theorem authPrim_hU (n : ℕ) :
    (pqAuthPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
  (isQueryBoundP_query_iff (spec := PrimBaseSpec)
    (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h => by cases h)

theorem prfMk_hw : ∀ (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote),
    isPrimQuery (pqPrfMkIface.enc g x) = true → 1 ≤ authChalIfacePrimQueryWeight g := by
  intro g x hx
  rcases g with t | c
  · simp [authChalIfacePrimQueryWeight]
  · simp [isPrimQuery] at hx

theorem prfMk_hU (n : ℕ) :
    (pqPrfMkIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec)
    (.inl (.inl n))) : OracleComp (PrimBaseSpec + prfMsgKeysSpec) _)
    (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isPrimQuery]

theorem prfHmac_hw : ∀ (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote),
    isPrimQuery (pqPrfHmacIface.enc g x) = true → 1 ≤ authChalIfacePrimQueryWeight g := by
  intro g x hx
  rcases g with t | c
  · simp [authChalIfacePrimQueryWeight]
  · simp [isPrimQuery] at hx

theorem prfHmac_hU (n : ℕ) :
    (pqPrfHmacIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery q = true) 0 := by
  change IsQueryBoundP (liftM (OracleSpec.query (spec := PrimBaseSpec + prfHmacSpec)
    (.inl (.inl n))) : OracleComp (PrimBaseSpec + prfHmacSpec) _)
    (fun qr => isPrimQuery qr = true) 0
  rw [isQueryBoundP_query_iff]; simp [isPrimQuery]

/-! ## Structural primitive caps -/

theorem prfCk1KeyKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (x) :
    ((prfCk1KeyKindProgH S b).eval (fun _ => A.1.run) x).IsQueryBoundP
      (fun q => isPrimQuery₀ q = true) (primQueryBudget S b) :=
  ((prfCk1KeyKindProgH S b).queryBound_eval (fun q => isPrimQuery₀ q = true)
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight authPrim_hw authPrim_hU
    (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) x).mono
    (prfCk1KeyKindProgH_q_prim S b)

theorem prfMsgKeys1KeyKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (x) :
    ((prfMsgKeys1KeyKindProgH S b).eval (fun _ => A.1.run) x).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) :=
  ((prfMsgKeys1KeyKindProgH S b).queryBound_eval (fun q => isPrimQuery q = true)
    authChalIfacePrimQueryWeight samplerZeroQueryWeight prfMk_hw prfMk_hU
    (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) x).mono
    (prfMsgKeys1KeyKindProgH_q_prim S b)

theorem prfHmac1KeyKindProgH_primBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (x) :
    ((prfHmac1KeyKindProgH S b).eval (fun _ => A.1.run) x).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) :=
  ((prfHmac1KeyKindProgH S b).queryBound_eval (fun q => isPrimQuery q = true)
    authChalIfacePrimQueryWeight samplerZeroQueryWeight prfHmac_hw prfHmac_hU
    (fun _ => A.1.run) b.q_total (authAdv_gameBound S b A) x).mono
    (prfHmac1KeyKindProgH_q_prim S b)

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
