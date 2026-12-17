/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compOpsB` in the statements)
public import Computational.Proofs.WordRAM.Compile.SitesBudgetV
-- proof-setup: allow-public-import (the kind program in the statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
-- proof-setup: allow-public-import (`opBlobB` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqBlobOps
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-! # `compOpsB (opBlobB 2)` for `a1g2KindProg` -/

public section

namespace Computational.Proofs.WordRAM.Compile.PqOpsBlobA1g2

open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK
  (a1g2KindInit a1g2KindProg)
open PqBlobOps (opBlobB)
open SitesBudgetV (compOpsB)

theorem a1g2_blob_init (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (a1g2KindProg S b).init = true := by
  simp only [a1g2KindProg, a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals as_aux_lemma => kernel_rfl

theorem a1g2_blob_finish (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (a1g2KindProg S b).finish = true := by kernel_rfl

end Computational.Proofs.WordRAM.Compile.PqOpsBlobA1g2
