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
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline

/-!
# Structural primitive caps for the hoisted one-key Auth `shcr` program

Stage-wise `isPrimQuery₀` caps at `primQueryBudget` for `shcrAuth1KeyKindProgH`, mirroring
`Auth1KeyKindShcrBounds.pqxdhAuth1KeyKind_shcr_bounded` (route B (i)). The hoisted arms share the
per-arm prim-query bounds of the original program (`AuthCoreKCostShcrH`/`AuthCoreKCostShcrPostH`).
-/

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH

public section

set_option autoImplicit false

open OracleComp (IsQueryBoundP isQueryBoundP_query_iff)
open _root_.SignalPqxdh (Setup QueryBudget AuthAdversary BoundedAdv PrimBaseSpec isPrimQuery₀)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security (primQueryBudget authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  shcrKindInitC shcrKindHandlePreC shcrKindChDoneC shcrKindResumeC shcrKindHandlePostC
  shcrKindFinishC shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost (ofBudget_K_on_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH (
  shcrKindInitC_queries_prim_le shcrKindHandlePreC_queries_prim_le
  shcrKindChDoneC_queries_prim_le shcrKindFinishC_queries_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH (
  shcrKindResumeC_queries_prim_le shcrKindHandlePostC_queries_prim_le)

theorem shcrAuth1KeyKindProgH_q_prim (S : Setup) (b : QueryBudget) :
    (shcrAuth1KeyKindProgH S b).totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight
      b.q_total ≤ primQueryBudget S b := by
  have hInit := shcrKindInitC_queries_prim_le S b
  have hPre := shcrKindHandlePreC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hPost := shcrKindHandlePostC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hDone := shcrKindChDoneC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hRes := shcrKindResumeC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hFin := shcrKindFinishC_queries_prim_le S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := ofBudget_K_on_le S b
  change (shcrKindInitC S b).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight +
      b.q_total * max
        ((shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      max
        ((shcrKindChDoneC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight)
        ((shcrKindResumeC S (AuthKindFuels.ofBudget S b)).queries
          authPrimIfacePrimQueryWeight samplerZeroQueryWeight) +
      (shcrKindFinishC S (AuthKindFuels.ofBudget S b)).queries
        authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤
    16 * (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12)
  generalize (shcrKindInitC S b).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qInit at hInit ⊢
  generalize (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPre at hPre ⊢
  generalize (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qPost at hPost ⊢
  generalize (shcrKindChDoneC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qDone at hDone ⊢
  generalize (shcrKindResumeC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qRes at hRes ⊢
  generalize (shcrKindFinishC S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight = qFin at hFin ⊢
  have hMaxH : max qPre qPost ≤ 40 + 30 * S.N_dh := by omega
  have hMulH := Nat.mul_le_mul_left b.q_total hMaxH
  have hMaxDR : max qDone qRes ≤ 20 := by omega
  nlinarith

end

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
