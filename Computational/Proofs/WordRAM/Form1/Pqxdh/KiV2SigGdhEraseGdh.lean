/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase  -- proof-setup: allow-public-import

/-!
# Split `eraseLoopsC` & `compLoopCapsP` Normal-Form Lemmas (`gdh`) (`KiV2SigGdhEraseGdh`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh

open _root_.SignalPqxdh (Setup)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels)
open KiV2SigGdhDXBase (capsAccNoOpkL capsAccOpkL compLoopCapsP eraseLoopsC kiF0 kiS0)

theorem erase_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    eraseLoopsC (gdhKindInitiateSessLegH S f opk) =
      eraseLoopsC (gdhKindInitiateSessLegH kiS0 kiF0 opk) := by cases opk <;> rfl

theorem caps_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    let d := min f.kOn S.N_dh
    compLoopCapsP (gdhKindInitiateSessLegH S f opk) =
      [f.kOn, f.kOn, d, d, d, f.kOn, f.kOn, f.kOn, d, d, f.kOn, f.kFg,
        d, d, d, f.kOn, d, min f.kOn S.N_sess_tot, d] := by cases opk <;> rfl

theorem erase_gdhAccOpk (S : Setup) (f : KeyIndKFuels) :
    eraseLoopsC (gdhKindAcceptOpkSessLegH S f) =
      eraseLoopsC (gdhKindAcceptOpkSessLegH kiS0 kiF0) := rfl

theorem erase_gdhAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    eraseLoopsC (gdhKindAcceptNoOpkSessLegH S f) =
      eraseLoopsC (gdhKindAcceptNoOpkSessLegH kiS0 kiF0) := rfl

theorem caps_gdhAccOpk (S : Setup) (f : KeyIndKFuels) :
    compLoopCapsP (gdhKindAcceptOpkSessLegH S f) = capsAccOpkL S f := rfl

theorem caps_gdhAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    compLoopCapsP (gdhKindAcceptNoOpkSessLegH S f) = capsAccNoOpkL S f := rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh
