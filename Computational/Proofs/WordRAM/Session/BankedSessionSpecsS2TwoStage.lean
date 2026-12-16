/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMCore -- proof-setup: allow-public-import RAMWordWindow and RAMWidthOK appear in exported theorem signature
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionRAMTimeMax appears in exported theorem signature
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in exported theorem signature
import Computational.Proofs.WordRAM.Session.SessionTouchedClose

/-!
# Bank Headroom Seam for Slice `s2` Two-Stage `Fs` Reductions (`BankedSessionSpecsS2TwoStage`)

**Not trusted.** Preserves `s2TwoStage_bank_headroom` imported by `AutoSessBankedS2TwoStage`;
all four two-stage `Fs` closures live in `BankedRegimeS2TwoStage`.
-/

set_option autoImplicit false

open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open MainSecurity (RAMWidthOK RAMWordWindow)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose
  (sessionBankSize sessionRAMTimeMax_four_mul_lt_bankSize)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage

public section

theorem s2TwoStage_bank_headroom {ℓ w n_red qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    4 * (2 * sessionRAMTimeMax ℓ qep q n_red + n_red + 2) < bankSz w := by
  change 4 * (2 * sessionRAMTimeMax ℓ qep q n_red + n_red + 2) < sessionBankSize w
  exact sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW

end

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage
