/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2QueryCaps

/-!
# `KeyInd` `sig` & `gdh` `Res1ForAbstract.queryCaps` Seam (`PqCanonKiQueryCaps`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps

export PqCanonQueryCaps (
  restrictAssoc
  assocPred
  wireQueriesWithin_true
)

export KiV2QueryCaps (
  simulateQ_coin_bind_isQueryBoundP_iff
  QBLe
  CompStructTrans
  compTrans_qble
  redTrans_eval_isQueryBoundP
)

export KiV2QueryCaps (
  reSampR_eval_isQueryBoundP
  res1_assoc_queryCaps_of_kernelSim1_q
  pqAuthSigAndDdhIface_dec_surj
  canonKiTruncQuery_qble
  canonKiTruncR_eval_isQueryBoundP
)

export KiV2QueryCaps (
  ki_tSig_queryCaps_of_kernelSim1
  ki_tGdh_queryCaps_of_kernelSim1
)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
