/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Node-budget (`compNB`) proofs for two-stage Auth handlers (`PqMFNodesAuth2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2

open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNB_bind compNB_caseOpt)
open Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1 (compNB_shadowArmC compNB_shadowFstC
  compNB_shadowInitC compNB_shadowBindC compNB_shadowBind2C compNB_liftAuthPrim1
  compNB_dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH aeadCpa1KeyKindProgH shcrKindInitC shcrKindHandlePreC shcrKindHandlePostC
   shcrKindResumeC cpaRecvArmC cpaKindHandlePreC cpaKindHandlePostC)

local macro "nb_rfl" : tactic => `(tactic| as_aux_lemma => kernel_rfl)
local macro "nb_lift1" k:term : tactic =>
  `(tactic| exact compNB_liftAuthPrim1 (K := $k) (Ke := 30) (by nb_rfl) (by nb_rfl))
local macro "nb_bl1" k1:term "," k2:term "," kl:term : tactic =>
  `(tactic| exact compNB_bind (K1 := $k1) (K2 := $k2) (by nb_lift1 $kl) (by nb_rfl))
local macro "nb_disp12" ks:term "," ko:term "," out:tacticSeq "," m1:tacticSeq "," m2:tacticSeq : tactic => `(tactic| (
  refine compNB_dispatchAuthQ $ks $ko rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · $out
  · $out
  · $out
  · $out
  · $m1
  · $m1
  · $m2
  · $m2
  · $out
  · $out
  · $out
  · $out))

theorem shcrAH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 2000 (shcrAuth1KeyKindProgH S b).init = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindInitC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
  refine compNB_bind (K1 := 1900) (K2 := 99) ?_ (by nb_rfl)
  split <;> nb_rfl

theorem shcrAH_handlePre_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  nb_disp12 6000, 36000, nb_rfl,
    (refine compNB_bind (K1 := 14965) (K2 := 21034) (by nb_lift1 14930) ?_
     refine compNB_caseOpt (K0 := 10) (K1 := 20923) (K2 := 100) rfl ?_ (by nb_rfl)
     exact compNB_bind (K1 := 20912) (K2 := 10) (by nb_bl1 16911, 4000, 16876) (by nb_rfl)),
    (exact compNB_bind (K1 := 35989) (K2 := 10) (by nb_bl1 31988, 4000, 31953) (by nb_rfl))

theorem shcrAH_chDone_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 500 (shcrAuth1KeyKindProgH S b).chDone = true := by nb_rfl

theorem shcrAH_resume_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 24000 (shcrAuth1KeyKindProgH S b).resume = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]; nb_bl1 19999, 4000, 19964

theorem shcrAH_handlePost_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  nb_disp12 6000, 36000, nb_rfl, nb_bl1 31999, 4000, 31964, nb_bl1 31999, 4000, 31964

theorem shcrAH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 500 (shcrAuth1KeyKindProgH S b).finish = true := by nb_rfl

theorem cpaH_init_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10 + 10) (aeadCpa1KeyKindProgH S b).init = true := by
  simp only [aeadCpa1KeyKindProgH]; exact compNB_shadowInitC (by nb_rfl) rfl

theorem cpaH_chDone_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (500 + 10) (aeadCpa1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpa1KeyKindProgH]; exact compNB_shadowFstC (by nb_rfl)

theorem cpaH_resume_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB 5000 (aeadCpa1KeyKindProgH S b).resume = true := by nb_rfl

theorem cpaH_finish_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (1000 + 10) (aeadCpa1KeyKindProgH S b).finish = true := by
  simp only [aeadCpa1KeyKindProgH]; exact compNB_shadowFstC (by nb_rfl)

theorem cpaH_handlePre_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpa1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePreC]
  nb_disp12 6000, 36000,
    (exact compNB_bind (K1 := 5989) (K2 := 10) (compNB_shadowArmC (K := 5969) (by nb_rfl)) (by nb_rfl)),
    (refine compNB_bind (K1 := 10) (K2 := 35989) (by nb_rfl) ?_
     refine compNB_bind (K1 := 10) (K2 := 35978) (by nb_rfl) ?_
     nb_bl1 30977, 5000, 30942),
    (refine compNB_bind (K1 := 35989) (K2 := 10) ?_ (by nb_rfl); unfold cpaRecvArmC
     exact compNB_shadowBind2C (K1 := 30959) (K2 := 4000) (K3 := 1000) (by nb_lift1 30924) (by nb_rfl) (by nb_rfl))

theorem cpaH_handlePost_nb (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compNB (8 * 6000 + 4 * 36000 + 35) (aeadCpa1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePostC]
  nb_disp12 6000, 36000,
    (exact compNB_shadowArmC (K := 5980) (by nb_rfl)),
    (exact compNB_shadowBindC (K1 := 31970) (K2 := 4000) (by nb_lift1 31935) (by nb_rfl)),
    (unfold cpaRecvArmC
     exact compNB_shadowBind2C (K1 := 30970) (K2 := 4000) (K3 := 1000) (by nb_lift1 30935) (by nb_rfl) (by nb_rfl))

end Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2
