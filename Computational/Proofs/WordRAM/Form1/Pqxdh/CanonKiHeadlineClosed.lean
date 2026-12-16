/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline

/-!
# Closed `KeyInd` Word-RAM Headlines & Lemma 1a (`CanonKiHeadlineClosed`)

Untrusted proof module (`std3` axioms only). Combines unconditional T-arm `sig`/`gdh` closers
with `shcr` closers to discharge `Form1KeyIndForAbstract` and `PqxdhKeyIndAbstractδAt`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiFuelsT (KeyIndCanonExecHypsT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  KeyIndQueryCapHypsT KeyIndSimHoleHypsT canonKeyIndHeadlineRedsT
  form1KeyIndForAbstract_35_of_leavesT form1KeyIndForAbstract_of_leavesT
  keyIndCanonExecHypsT_of_leaves pqxdhKeyIndAbstractδAt_35_of_leavesT
  pqxdhKeyIndAbstractδ_of_leavesT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2QueryCaps (ki_tGdh_queryCaps_of_kernelSim1
  ki_tSig_queryCaps_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhClose (keyIndGdhCHT_closed
  keyIndSigCHT_closed keyIndSimHoleHypsT_of_shcr_closed kiTGdh_kernelSim1_closed
  kiTSig_kernelSim1_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline (kiShcrCH_closedT
  kiShcrQC_closedT kiShcr_shcr_kernel_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (keyIndAdvOK_of_clampBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (Form1KeyIndForAbstract)
open SignalPqxdh (Setup)
open SignalPqxdh.Security.Abstract (PqxdhKeyIndAbstractδAt)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed


theorem keyIndChainHonestHypsT_closed (S : Setup) : KeyIndChainHonestHypsT S where
  sig := keyIndSigCHT_closed S
  gdh := keyIndGdhCHT_closed S
  shcr := kiShcrCH_closedT S

theorem keyIndQueryCapHypsT_closed (S : Setup) : KeyIndQueryCapHypsT S where
  sig b w n hs _ := ⟨fun pk hpkHon hpkEnc oa hAGB hAdvOK =>
    ki_tSig_queryCaps_of_kernelSim1 S b (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n).sig
      (fun pk' hpkHon' _ oa' hAGB' hAdvB =>
        kiTSig_kernelSim1_closed hs ⟨⟨oa'⟩, hAdvB⟩ hAGB'.2.2 pk' hpkHon')
      pk hpkHon hpkEnc oa hAGB (keyIndAdvOK_of_clampBudget hAdvOK)⟩
  gdh b w n hs hb := ⟨fun uv huvHon huvEnc oa hAGB hAdvOK =>
    ki_tGdh_queryCaps_of_kernelSim1 S b (by have := hs.1.1; omega)
      (canonKeyIndHeadlineRedsT S b w n).gdh
      (fun ⟨U, V⟩ huvHon' _ oa' hAGB' hAdvB =>
        kiTGdh_kernelSim1_closed hs hb ⟨⟨oa'⟩, hAdvB⟩ hAGB'.2.2 U V huvHon')
      uv huvHon huvEnc oa hAGB (keyIndAdvOK_of_clampBudget hAdvOK)⟩
  shcr := kiShcrQC_closedT S

theorem keyIndSimHoleHypsT_closed (S : Setup) : KeyIndSimHoleHypsT S :=
  keyIndSimHoleHypsT_of_shcr_closed (kiShcr_shcr_kernel_closed S)

def keyIndCanonExecHypsT_closed (S : Setup) : KeyIndCanonExecHypsT S :=
  keyIndCanonExecHypsT_of_leaves
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

theorem form1KeyIndForAbstract_35_closed (S : Setup) : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_35_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

theorem form1KeyIndForAbstract_closed (S : Setup) : Form1KeyIndForAbstract (2 ^ 35) S :=
  form1KeyIndForAbstract_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

theorem pqxdhKeyIndAbstractδAt_35_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

theorem pqxdhKeyIndAbstractδ_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδ_of_leavesT
    (keyIndChainHonestHypsT_closed S)
    (keyIndQueryCapHypsT_closed S)
    (keyIndSimHoleHypsT_closed S)

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
