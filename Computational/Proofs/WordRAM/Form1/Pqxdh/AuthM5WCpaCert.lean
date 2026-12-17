/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim

/-!
# Closed Audit-M5 Word-RAM Certificate for `Auth.cpa` (`AuthM5WCpaCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Closes **Arm 9 (`AuthM5CpaCert`)** for the Audit-M5 two-stage AEAD IND-CPA reduction
`aeadCpaM5_1KeyKindProg` (`authM5CpaCert_closed (S : Setup) : AuthM5CpaCert S`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert

open _root_.SignalPqxdh (Setup authSpec)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetMid)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa
  (aeadCpaM5_1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHRefine
  (aeadCpaM5_1KeyKindProgH_eval1_elim aeadCpaM5_1KeyKindProgH_eval2_elim liftM5Cpa)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (cpaM5H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthElimClosed (runEqD2_of_primElim0_forget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (authM5_cpa_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (au_cpaM5_fuels_ok
  authM5CpaRed authM5CpaRed_of_ge64 authM5Cpa_rawStats authM5Cpa_tight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5CpaCert authM5_res2_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaSim (auCpaM5_chainHonest_closed
  auCpaM5_hChooseLen auCpaM5_kernelSim2Q_closed auCpaM5_queryCap_closed)

/-- **Closed Audit-M5 Arm 9 (`cpa`)**: `aeadCpaM5_1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5CpaCert_closed (S : Setup) : AuthM5CpaCert S where
  red := authM5CpaRed S
  tight b w n hs := authM5Cpa_tight hs
  res b w n hs := by
    rw [authM5CpaRed_of_ge64 S b hs.1.1 n]
    obtain ⟨h1, h2, h3, h4⟩ := au_cpaM5_fuels_ok S b hs
    obtain ⟨hCh, hHon⟩ := auCpaM5_chainHonest_closed S b hs
    exact authM5_res2_of_raw (authM5Cpa_rawStats hs)
      ⟨h1, h2, h3, h4, hCh, hHon, (auCpaM5_queryCap_closed S b hs).queryCaps⟩
  adv_eq b w n hs A hFit P hP hSpqr :=
    authM5_cpa_adv_eq hs.1 (aeadCpaM5_1KeyKindProg S b) (aeadCpaM5_1KeyKindProgH S b)
      (cpaM5H_inRange S b) (aeadCpaM5_1KeyKindProgH_q_prim S b) hP hSpqr
      (auCpaM5_hChooseLen hFit P)
      (auCpaM5_kernelSim2Q_closed S b hs A hFit)
      (runEqD2_of_primElim0_forget P (fun _ => True)
        (forgetMid (G := authSpec S) id (liftM5Cpa P))
        _ _ _ _
        (aeadCpaM5_1KeyKindProgH_eval1_elim S b P (fun _ => A.1.run) () b.q_total false)
        (fun m y => aeadCpaM5_1KeyKindProgH_eval2_elim S b P m y b.q_total false))

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert
