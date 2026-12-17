/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred  -- proof-setup: allow-public-import compatibility re-export shim for cross-sibling importers

/-!
# Compatibility Re-Export Shim (`SimFig8QPredSend51`)

**Not trusted.** Re-exports the shared `liftSessReC`/`compQFit`/`sessChalQPred` combinators and
`simFig8HaltedStepSendC_qpred`/`simFig8StepCorrC_qpred` from `SessRestRegimeSimQPred`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SimFig8QPredSend51

export SessRestRegimeSimQPred (
  callSub1C_qFree_qpred callSub1C_qpred compQFit_congr compQFit_mono compQFit_renameM)
export SessRestRegimeSimQPred (
  liftSessReC_bind_sessOK_qpred liftSessReC_bind_uncond_qpred liftSessReC_caseOpt_qFree_qpred
  liftSessReC_caseOpt_qpred liftSessReC_ite_qpred_uncond)
export SessRestRegimeSimQPred (
  liftSessReC_qpred_of_queriesIn liftSessReC_qpred_of_queriesIn_false
  liftSessReC_query_qFree_qpred liftSessReC_ret_bind_qFree_qpred liftSessReE_qpred)
export SessRestRegimeSimQPred (
  queriesIn_liftCompEmpty_loc sessChalQPred sessOK_qFree_with_eq
  simFig8HaltedStepSendC_qpred simFig8StepCorrC_qpred)

end Computational.Proofs.WordRAM.Session.SimFig8QPredSend51
