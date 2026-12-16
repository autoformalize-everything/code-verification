/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import re-exports Asym router certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import re-exports Subst router certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import re-exports Gen router certificates
public import Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA  -- proof-setup: allow-public-import re-exports EncDec/Receive/TrCh router certificates
public import Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB  -- proof-setup: allow-public-import re-exports Dl/Ij/Pub router certificates

/-!
# SR-10 Multi-Session Router Query Certificates (`RouterQuerySessOK`)

**Not trusted.** Re-export facade for the SR-10 multi-session FS-AEAD router verification suite,
preserving all 177 public declarations of `RouterQuerySessOK` verbatim across the 9 `<540s`
step-family modules (`Asym`, `Subst`, `Gen`, `EncDec`, `Receive`, `TrCh`, `Dl`, `Ij`, `Pub`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOK

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (
  ShieldLe
  hybHsShp
  AeadKDecSessOK
  aeadKDecParseScrutExpr
  aeadKDecSomeBodyExpr
)

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (
  aeadKDecParseBudget
  aeadKDecSomeWork
  aeadKDecExpr_joint_sessOK
  aeadRDecOfKdBudget
  slotKeyBudget
)

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (
  slotSaltEncBudget
  slotSaltDecOfKdBudget
  slotOtccaOfKdBudget
  slotOtccaAsymBudget
  HybHsAtomTy
)

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (
  HybRecAtomTy
  findInTransitAtomE
  anyInTransitAtomE
  findInTransitAsymBudget
  anyInTransitAsymBudget
)

namespace ShieldLe
export Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym.ShieldLe (
  mk
  out
)
end ShieldLe

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (
  aeadREncBudget
  sampleIdeal_initE
  sampleIdeal_appE
  sampleIdeal_u64E
  sampleIdeal_lHdrBody0
)

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (
  sampleIdealBudget
)

export Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (
  prgGenOpBudget
  genStepKcBudget
  genUpToBudget
  chainFromBudget
  senderKeyBudget
)

namespace SessOK
export Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen.SessOK (
  liftReE_fst
  liftReE_ite_notQFree
)
end SessOK

namespace HybSessInv
export Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen.HybSessInv (
  mono
)
end HybSessInv

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA (
  encIdxRealBudget
  encIdxSlotBudget
  decIdxSlotOfKdBudget
  receiveRealOfKdBudget
  receiveSlotOfKdBudget
)

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsA (
  realTrStepBudget
  slotTrStepBudget
)

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB (
  eqPlainBudget
  realDlStepOfKdBudget
  slotDlStepOfKdBudget
  realIjStepOfKdBudget
  slotIjStepOfKdBudget
)

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB (
  routerHooks_sound_of_sessWireAnsA_le
  baseSampBounds_sessDynKit
  RouterBoundedInv
  routerBoundedInv_init
  lPubZeroBudget
)

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB (
  LocalRouterIn
  LocalRouterOut
  routerQueryLocalBudgetOfKd
  routerQueryMacroBudgetOfKd
  RouterIn
)

export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB (
  RouterOut
  routerQueryMacro_sessOK
  routerQueryCert_of_hooks_kd
  routerQueryCert_conseq
)

namespace FsMultiRouterBudget
export Computational.Proofs.WordRAM.Session.SessRestRegimeRouterStepsB.FsMultiRouterBudget (
  mono_K
)
end FsMultiRouterBudget

end Computational.Proofs.WordRAM.Session.RouterQuerySessOK
