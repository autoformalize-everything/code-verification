/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenAIRfl  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqBlobOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas  -- proof-setup: allow-public-import

/-!
# `opBlobB 2` / `opLinB` dispatch helpers (`PqOpsLinKeyIndInit`)

Provides `opBlobB_opLinB` and `compOpsB_dispatch` for 14-way `dispatchKeyIndQ`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit

open _root_.ReductionDsl (Ty Expr Comp Iface pqAtomicSig pqAtomicOps pqKeyIndCodec)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_rename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)

/-- The leaf-block filter is stronger than op-linearity. -/
theorem opBlobB_opLinB : ∀ o, opBlobB 2 o = true → opLinB o = true := by
  intro o h; cases o <;> simp_all [opBlobB, opLinB]

/-- `compOpsB` through the 14-way `dispatchKeyIndQ`: the `compRename` weakenings are
op-preserving, so only the scrutinee and the unweakened arms are checked. -/
theorem compOpsB_dispatch {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)}
    {R : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprOpsB p qE = true) (h1 : compOpsB p a1 = true) (h2 : compOpsB p a2 = true)
    (h3 : compOpsB p a3 = true) (h4 : compOpsB p a4 = true) (h5 : compOpsB p a5 = true)
    (h6 : compOpsB p a6 = true) (h7 : compOpsB p a7 = true) (h8 : compOpsB p a8 = true)
    (h9 : compOpsB p a9 = true) (h10 : compOpsB p a10 = true) (h11 : compOpsB p a11 = true)
    (h12 : compOpsB p a12 = true) (h13 : compOpsB p a13 = true) (h14 : compOpsB p a14 = true) :
    compOpsB p (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp [dispatchKeyIndQ, compOpsB, compOpsB_rename, Expr.v0, exprOpsB, *]

end Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
