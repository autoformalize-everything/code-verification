/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SigResid1SH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# Concrete glue of the hoisted sig handler arms (`SigAssemblyH`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKindGenSpkLegH sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open ReductionDsl (pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (QueryBudget Setup)

namespace Computational.Proofs.WordRAM.Compile.SigAssemblyH

open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.SigAssembly (sok_liftNoFg sok_liftSess)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy S1ARS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (finPairToNatE initPayToNatE accPayToNatE)

sig_sok_arm initOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true)
sig_sok_arm initNoOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false)
sig_sok_arm accOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b))
sig_sok_arm accNoOpkSOKH (.prod sig1KeyActiveStTy fgSessCtrTy) _ _
  (sigKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b))
sig_sok_arm genSpkSOKH sig1KeyActiveStTy (.prod .nat .nat) S1ARS
  (sigKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn)

sig_assembly_arm sig_arm_c3H sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
    (sigKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn))
  genSpkSOKH

sig_assembly_arm sig_arm_c5H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0)
    (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true))
  initOpkSOKH

sig_assembly_arm sig_arm_c6H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0)
    (sigKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false))
  initNoOpkSOKH

sig_assembly_arm sig_arm_c7H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0)
    (sigKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accOpkSOKH

sig_assembly_arm sig_arm_c8H sig1KeyActiveKindStTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0)
    (sigKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accNoOpkSOKH

end Computational.Proofs.WordRAM.Compile.SigAssemblyH
