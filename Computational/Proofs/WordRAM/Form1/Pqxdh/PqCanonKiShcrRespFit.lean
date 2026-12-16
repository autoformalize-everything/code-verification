/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import

/-!
# Phase Equation Facade & Native Output Serializer Bounds (`PqCanonKiShcrRespFit`)

Untrusted proof module (`std3` axioms only). Exposes the 6 phase unfolding equalities for
`canonKiShcrHR2` and lightweight serializer time bounds for `pbSer` and `keyIndRSer`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (keyIndCoreFuels
  shcrKindChDoneC shcrKindFinishC)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1 clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (RespLeaf
  keyIndRdec_encode_len_le_of_respLeaf pbSer_time_le_any)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_time_le pbSer)
open ReductionDsl (pqKeyIndCodec)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit

open _root_.ReductionDsl (pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindInitC)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (keyIndCoreFuels shcrKindChDoneC shcrKindFinishC)

theorem canonKiShcrHR2_init_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).init =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase1 (shcr1KeyKindInitC S b)))) := rfl

theorem canonKiShcrHR2_pre_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePre =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePreCH S b))) := rfl

theorem canonKiShcrHR2_cd_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).chDone =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC shcrKindChDoneC)) := rfl

theorem canonKiShcrHR2_res_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).resume =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b)))) := rfl

theorem canonKiShcrHR2_post_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).handlePost =
      reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (shcr1KeyKindHandlePostCH S b))) := rfl

theorem canonKiShcrHR2_fin_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).finish =
      reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcrKindFinishC (keyIndCoreFuels S b).M_on)))) := rfl

theorem kiShcr_pbSer_time_le (w : ℕ) {π : List Bool} (hπ : π.length ≤ 1)
    {c : Bytes} (hc : c.length ≤ 118077) : 30 + (pbSer w 1568 π).time c ≤ 26000000 := by
  have := pbSer_time_le_any w 1568 hπ c
  omega

theorem kiShcr_rSer_time_le {S : Setup} (w : ℕ) {π : List Bool} (hπ : π.length ≤ 1)
    (t : KeyIndQuery S) {r : ((pqKeyIndCodec S).R).denote}
    (hno : NoDhSecretsKeyInd r) (hB : LeafAll (RespLeaf 14563) ((pqKeyIndCodec S).R) r) :
    30 + (keyIndRSer w π).time r ≤ 110000000 := by
  have h1 := keyIndRSer_time_le w (hπ.trans (by decide)) t hno
  have h2 := keyIndRdec_encode_len_le_of_respLeaf t hno hB
  rw [show max 1568 14563 = 14563 by decide] at h2
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit
