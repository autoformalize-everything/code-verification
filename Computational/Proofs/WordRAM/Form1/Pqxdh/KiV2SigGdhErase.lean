/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase  -- proof-setup: allow-public-import

/-!
# Split `eraseLoopsC` & `compLoopCapsP` Normal-Form Lemmas (`ro` + `sig`) (`KiV2SigGdhErase`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase

open _root_.SignalPqxdh (Setup)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (KeyIndKFuels gdhLift1Key roParsedPostPosShadowAtomicC roParsedShadowAtomicC roRawFallbackShadowAtomicC)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open KiV2SigGdhDXBase (capsAccNoOpkL capsAccOpkL compLoopCapsP eraseLoopsC kiF0 kiS0)

theorem erase_roRaw (f : KeyIndKFuels) :
    eraseLoopsC (roRawFallbackShadowAtomicC gdhLift1Key f) =
      eraseLoopsC (roRawFallbackShadowAtomicC gdhLift1Key kiF0) := rfl

theorem erase_roPost (f : KeyIndKFuels) :
    eraseLoopsC (roParsedPostPosShadowAtomicC gdhLift1Key f) =
      eraseLoopsC (roParsedPostPosShadowAtomicC gdhLift1Key kiF0) := rfl

theorem erase_ro (f : KeyIndKFuels) :
    eraseLoopsC (roParsedShadowAtomicC gdhLift1Key f) =
      eraseLoopsC (roParsedShadowAtomicC gdhLift1Key kiF0) := by
  unfold roParsedShadowAtomicC SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.runAt3
  simp only [eraseLoopsC, PqCanonKiShcrCerts.eraseLoopsC_compRename, erase_roRaw f, erase_roPost f]

theorem caps_roRaw (f : KeyIndKFuels) :
    compLoopCapsP (roRawFallbackShadowAtomicC gdhLift1Key f) =
      [avlHeightCap f.kAvl, avlHeightCap f.kAvl] := rfl

theorem caps_roPost (f : KeyIndKFuels) :
    compLoopCapsP (roParsedPostPosShadowAtomicC gdhLift1Key f) =
      [avlHeightCap f.kAvl, f.kOn, avlHeightCap f.kAvl] := rfl

theorem erase_sigIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    eraseLoopsC (sigKindInitiateSessLegH S f opk) =
      eraseLoopsC (sigKindInitiateSessLegH kiS0 kiF0 opk) := by cases opk <;> rfl

theorem caps_sigIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    let d := min f.kOn S.N_dh
    compLoopCapsP (sigKindInitiateSessLegH S f opk) =
      [d, f.kOn, f.kOn, f.kOn, f.kOn, d, d, d, f.kOn, f.kOn, f.kOn, d, d, f.kOn, f.kFg,
        d, d, d, f.kOn, d, min f.kOn S.N_sess_tot, d] := by cases opk <;> rfl

theorem erase_sigAccOpk (S : Setup) (f : KeyIndKFuels) :
    eraseLoopsC (sigKindAcceptOpkSessLegH S f) =
      eraseLoopsC (sigKindAcceptOpkSessLegH kiS0 kiF0) := rfl

theorem erase_sigAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    eraseLoopsC (sigKindAcceptNoOpkSessLegH S f) =
      eraseLoopsC (sigKindAcceptNoOpkSessLegH kiS0 kiF0) := rfl

theorem caps_sigAccOpk (S : Setup) (f : KeyIndKFuels) :
    compLoopCapsP (sigKindAcceptOpkSessLegH S f) = capsAccOpkL S f := rfl

theorem caps_sigAccNoOpk (S : Setup) (f : KeyIndKFuels) :
    compLoopCapsP (sigKindAcceptNoOpkSessLegH S f) = capsAccNoOpkL S f := rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase
