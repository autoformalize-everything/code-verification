/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts  -- proof-setup: allow-public-import

/-!
# Split Kernel-Reduced `evalCompDXG` Certificates (`KiV2ShcrCerts3`)

Untrusted proof module (`std3` axioms only). Isolates `cert_roArm2`, `cert_tryPause`,
`cert_resume`, and `cert_finish` so `PqCanonKiShcrCerts` stays `<= 60s` and `< 4.5 GB` RSS.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (initQTy pauseTy)
open SignalPqxdh.AtomicLift (embedTy mapComp tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (shcrActiveGenSpkLeg shcrKindFinishC shcrRevSessLeg shcrTestLeg)
open AuthMkSimDynXEval (BLin)
open PqCanonKiShcrCerts (bytesBot canonX certPairOK certPairOK_congr_cXP csResume csTryPause
  erase_resume2G erase_roArm2G kiPauseShp kiS0 legCertOK legCertOK_congr polyFin polyResume
  polyRo polyTryPause resume2G roArm2G rShpHon rShpRaw stShpHon stShpRaw tryPauseBody)
open WireIso (pqPrimToAuthC)

theorem cert_genSpk (S : Setup) (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrActiveGenSpkLeg S M) = true := by
  rw [legCertOK_congr _ (shcrActiveGenSpkLeg S M) (shcrActiveGenSpkLeg kiS0 0) rfl]
  decide +kernel

theorem cert_test (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrTestLeg M) = true := by
  rw [legCertOK_congr _ (shcrTestLeg M) (shcrTestLeg 0) rfl]
  decide +kernel

theorem cert_revSess (M : ℕ) :
    legCertOK [.kOn, .kOn, .kOn, .kOn] (shcrRevSessLeg M) = true := by
  rw [legCertOK_congr _ (shcrRevSessLeg M) (shcrRevSessLeg 0) rfl]
  decide +kernel

theorem cert_roArm2 (K : ℕ) :
    certPairOK [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpRaw .nil))
      (.cons (⟨0, 1⟩ : BLin) (.cons stShpHon .nil)) (rShpRaw _, stShpRaw) (rShpHon _, stShpHon)
      polyRo (canonX (pqPrimToAuthC (roArm2G K))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_roArm2G K)]
  decide +kernel

theorem cert_tryPause (S : Setup) (M : ℕ) (opk : Bool) :
    certPairOK (t := .opt (embedTy pauseTy)) csTryPause
      (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (.cons stShpHon.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil))
      (kiPauseShp 14563) (kiPauseShp 64) polyTryPause
      (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd (tryPauseBody S M opk)))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ (mapComp tlPrimKeyInd (tryPauseBody S M opk))
    (mapComp tlPrimKeyInd (tryPauseBody kiS0 0 opk)) (by cases opk <;> rfl)]
  cases opk <;> decide +kernel

theorem cert_resume (S : Setup) (M K : ℕ) :
    certPairOK csResume
      (.cons stShpRaw (.cons (kiPauseShp 14563) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (.cons stShpHon (.cons (kiPauseShp 64) (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) polyResume
      (canonX (pqPrimToAuthC (resume2G S M K))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ _ _ (erase_resume2G S M K)]
  decide +kernel

theorem cert_finish (M : ℕ) :
    certPairOK [.kOn]
      (.cons stShpRaw (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (.cons stShpHon (.cons () (.cons ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (⟨1568, 1⟩ : BLin) (⟨1568, 1⟩ : BLin) polyFin
      (canonX (pqPrimToAuthC (shcrKindFinishC M))) = true := by
  rw [certPairOK_congr_cXP _ _ _ _ _ _ (shcrKindFinishC M) (shcrKindFinishC 0) rfl]
  decide +kernel

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3
