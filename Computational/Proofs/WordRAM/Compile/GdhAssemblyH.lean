/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.GdhResid1SH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SigAssembly  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-! # Concrete glue of the 14 hoisted gdh handler arms (`GdhAssemblyH`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GdhAssemblyH

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Ty pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Costed (PB)
open _root_.SignalPqxdh.LegacyCosted (sidT B)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd
  (keyIndRespTy corruptB registerGdhB revealB revealSpkB testB wrapBase2 wrapSim2)
open NatRangeUnif (Shp.unif caps_of_le unif_mono)
open SigArmPrelude (SigArmHyp)
open SigAssembly (sok_liftNoFg sok_liftSess)
open NatRange (Shp)
open NatRangeCut (SOK sok_ret)
open MacroWord.Ser (sEnc)
open Interface (AnsPred)
open NatRangePq (pqOpHooks)
open NatRangeHooks (genIfHooks)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm gdh1KeyActiveKindStateTy gdhKindInitPrinLeg
   gdhKindGenOpkLeg gdhKindRoArm gdhWrapDelegNoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (gdhKindGenSpkLegH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE)

sig_sok_arm initPrinSOKG gdh1KeyActiveStateTy .nat (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm corruptSOKG gdh1KeyActiveStateTy .nat (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u))
sig_sok_arm genOpkSOKG gdh1KeyActiveStateTy (.prod .nat (.prod .nat .nat)) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindGenOpkLeg (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm testSOKG gdh1KeyActiveStateTy sidT (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm revealSOKG gdh1KeyActiveStateTy sidT (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm registerSOKG gdh1KeyActiveStateTy (B 32) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk))
sig_sok_arm revealSpkSOKG gdh1KeyActiveStateTy (.prod .nat .nat) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x))
sig_sok_arm genSpkSOKG gdh1KeyActiveStateTy (.prod .nat .nat) (.prod keyIndRespTy gdh1KeyActiveStateTy)
  (gdhKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm initOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true)
sig_sok_arm initNoOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false)
sig_sok_arm accOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b))
sig_sok_arm accNoOpkSOKG (.prod gdh1KeyActiveStateTy fgSessCtrTy) _ _
  (gdhKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b))

sig_assembly_arm gdh_arm_c1 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (gdhKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn))
  initPrinSOKG
sig_assembly_arm gdh_arm_c2 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u)))
  corruptSOKG
sig_assembly_arm gdh_arm_c3 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) (gdhKindGenSpkLegH (keyIndKFuelsOfBudget S b).kOn))
  genSpkSOKG
sig_assembly_arm gdh_arm_c4 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (gdhKindGenOpkLeg (keyIndKFuelsOfBudget S b).kOn))
  genOpkSOKG
sig_assembly_arm gdh_arm_c5 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0) (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) true))
  initOpkSOKG
sig_assembly_arm gdh_arm_c6 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0) (gdhKindInitiateSessLegH S (keyIndKFuelsOfBudget S b) false))
  initNoOpkSOKG
sig_assembly_arm gdh_arm_c7 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0) (gdhKindAcceptOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accOpkSOKG
sig_assembly_arm gdh_arm_c8 gdh1KeyActiveKindStateTy sok_liftSess
  (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0) (gdhKindAcceptNoOpkSessLegH S (keyIndKFuelsOfBudget S b)))
  accNoOpkSOKG
sig_assembly_arm gdh_arm_c9 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  testSOKG
sig_sok_ro_arm gdh_arm_c10 gdh1KeyActiveKindStateTy (gdhKindRoArm S (keyIndKFuelsOfBudget S b))

theorem gdh_arm_c11 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ) (hH : (pqOpHooks cap).Sound sEnc)
    (q : Shp (pqKeyIndCodec S).Q) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk Ty.unit) (.cons (Shp.unif cap Bk Nk gdh1KeyActiveKindStateTy) (.cons q .nil)))
      (.ret (.pair atomicRNoneE .v1))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R gdh1KeyActiveKindStateTy)) := by
  refine sok_ret (pqOpHooks cap) hH ?_ ?_
  · have h' := h; cases h'; sig_sexpr h cap Bm Nm
  · refine ⟨?_, unif_mono cap h.hm (by omega) (by omega) _⟩
    have h' := h; cases h'; sig_sexpr h cap Bm Nm

sig_assembly_arm gdh_arm_c12 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  revealSOKG
sig_assembly_arm gdh_arm_c13 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S .v0
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk)))
  registerSOKG
sig_assembly_arm gdh_arm_c14 gdh1KeyActiveKindStateTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x)))
  revealSpkSOKG

abbrev gdhσA (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ : Nat) (k : Nat) :
    Shp gdh1KeyActiveKindStateTy :=
  Shp.unif cap (Bk0 + k * δ) (Nk0 + k * δ) gdh1KeyActiveKindStateTy

end Computational.Proofs.WordRAM.Compile.GdhAssemblyH
