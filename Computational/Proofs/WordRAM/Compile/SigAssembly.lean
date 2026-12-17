/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`liftSigDdh*` and `KeyInd1KeyKindProgs` in statements)
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
-- proof-setup: allow-public-import (`sEnc` in statements)
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
-- proof-setup: allow-public-import (`SigArmHyp` in statements)
public import Computational.Proofs.WordRAM.Compile.SigArmPrelude
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# Concrete glue of the 14 sig handler arms (`SigAssembly`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy sigKindInitPrinLeg sigKindRoArm
   sigWrapGdh2NoFgLeg)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open ReductionDsl (Comp Expr Ty pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Security.ReductionDsl.KeyInd
  (PT corruptB genOpkGdh2B keyIndRespTy registerGdhB revealB revealSpkB testB wrapBase2 wrapSim2)

namespace Computational.Proofs.WordRAM.Compile.SigAssembly

open Computational.Proofs.WordRAM.Compile.SigArmPrelude (SigArmHyp)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv aExpr OpHooks Sat Shp Caps le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ret sok_runAt2)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlSigDdhKeyInd finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy S1ARS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (fgShadowAtomicTy fgSessCtrTy keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (atomicRNoneE finPairToNatE finTripleToNatE)
open SignalPqxdh.Costed (PB)

section
variable {w : Nat} {A : AnsPred pqSigAndDdhIface}

theorem sok_liftNoFg (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc) (S : Setup)
    {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)}
    {sP : Shp PayAtomic} {s1 s1' : Shp (embedTy stTy)} {s2 s2' : Shp fgShadowAtomicTy}
    {q : Shp (pqKeyIndCodec S).Q} (sB : Shp (embedTy qPayTy)) {r : Shp (pqKeyIndCodec S).R}
    (hb : (aExpr w H (.cons sP (.cons (s1, s2) (.cons q .nil))) payE).2)
    (hlb : Shp.Le _ (aExpr w H (.cons sP (.cons (s1, s2) (.cons q .nil))) payE).1 sB)
    (hcA : Caps w _ s1) (hcB : Caps w _ sB) (hcU : Caps w (embedTy (.prod keyIndRespTy stTy)) (r, s1'))
    (hm : SOK w sEnc A (.cons s1 (.cons sB .nil)) (mapComp tlSigDdhKeyInd arm)
      (show Shp (embedTy (.prod keyIndRespTy stTy)) from (r, s1')))
    (h2 : Shp.Le _ s2 s2') :
    SOK w sEnc A (.cons sP (.cons (s1, s2) (.cons q .nil))) (liftSigDdhNoFgArm S payE arm)
      (show Shp (.prod (pqKeyIndCodec S).R (.prod (embedTy stTy) fgShadowAtomicTy)) from (r, (s1', s2'))) :=
  sok_bind _ (sok_runAt2 H hH s1 sB trivial (le_refl _ _) hcA hb hlb hcB hm) hcU
    (sok_ret H hH ⟨trivial, trivial, trivial⟩ ⟨le_refl _ _, le_refl _ _, h2⟩)

theorem sok_liftSess (H : OpHooks pqAtomicOps) (hH : H.Sound sEnc) (S : Setup)
    {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))}
    {sP : Shp PayAtomic} {s1 s1' : Shp (embedTy stTy)} {s2 s2' : Shp fgShadowAtomicTy}
    {q : Shp (pqKeyIndCodec S).Q} (sB : Shp (embedTy qPayTy)) {r : Shp (pqKeyIndCodec S).R}
    (hb : (aExpr w H (.cons sP (.cons (s1, s2) (.cons q .nil))) payE).2)
    (hlb : Shp.Le _ (aExpr w H (.cons sP (.cons (s1, s2) (.cons q .nil))) payE).1 sB)
    (hcA : Caps w (embedTy (.prod stTy fgSessCtrTy)) (s1, (s2.1, s2.2.1))) (hcB : Caps w _ sB)
    (hcU : Caps w (embedTy (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) (r, (s1', (s2'.1, s2'.2.1))))
    (hm : SOK w sEnc A
      (.cons (show Shp (embedTy (.prod stTy fgSessCtrTy)) from (s1, (s2.1, s2.2.1))) (.cons sB .nil))
      (mapComp tlSigDdhKeyInd arm)
      (show Shp (embedTy (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) from (r, (s1', (s2'.1, s2'.2.1)))))
    (h2 : Shp.Le _ s2.2.2 s2'.2.2) :
    SOK w sEnc A (.cons sP (.cons (s1, s2) (.cons q .nil))) (liftSigDdhSessArm S payE arm)
      (show Shp (.prod (pqKeyIndCodec S).R (.prod (embedTy stTy) fgShadowAtomicTy)) from (r, (s1', s2'))) :=
  sok_bind _ (sok_runAt2 H hH _ sB ⟨trivial, trivial, trivial⟩ (le_refl _ _) hcA hb hlb hcB hm) hcU
    (sok_ret H hH ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨le_refl _ _, le_refl _ _, le_refl _ _, le_refl _ _, h2⟩)

end

sig_sok_arm initPrinSOK sig1KeyActiveStTy .nat S1ARS (sigKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn)
sig_sok_arm corruptSOK sig1KeyActiveStTy .nat S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u))
sig_sok_arm genOpkSOK sig1KeyActiveStTy (.prod .nat (.prod .nat .nat)) S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B (keyIndKFuelsOfBudget S b).kOn pa sm bSt x))
sig_sok_arm testSOK sig1KeyActiveStTy _root_.SignalPqxdh.LegacyCosted.sidT S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm revealSOK sig1KeyActiveStTy _root_.SignalPqxdh.LegacyCosted.sidT S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid))
sig_sok_arm registerSOK sig1KeyActiveStTy (_root_.SignalPqxdh.LegacyCosted.B 32) S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))
sig_sok_arm revealSpkSOK sig1KeyActiveStTy (.prod .nat .nat) S1ARS
  (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x))

sig_assembly_arm sig_arm_c1 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0) (sigKindInitPrinLeg (keyIndKFuelsOfBudget S b).kOn))
  initPrinSOK

sig_assembly_arm sig_arm_c2 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (aop (.finVal S.N_id) .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB (keyIndKFuelsOfBudget S b).kOn bSt u)))
  corruptSOK

sig_assembly_arm sig_arm_c4 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B (keyIndKFuelsOfBudget S b).kOn pa sm bSt x)))
  genOpkSOK

sig_assembly_arm sig_arm_c9 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  testSOK

sig_sok_ro_arm sig_arm_c10 sig1KeyActiveKindStTy (sigKindRoArm S (keyIndKFuelsOfBudget S b))

/-- Arm `c11` in its dispatch-branch context at state shape `unif Bk Nk`. -/
theorem sig_arm_c11 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bk Nk δ Bm Nm Kio : Nat) (A : AnsPred pqSigAndDdhIface)
    (h : SigArmHyp w cap B_A S b Bk Nk Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 1024 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (q : Shp (pqKeyIndCodec S).Q) :
    SOK w sEnc A (.cons (Shp.unif cap Bk Nk ReductionDsl.Ty.unit) (.cons (Shp.unif cap Bk Nk sig1KeyActiveKindStTy) (.cons q .nil)))
      (.ret (.pair atomicRNoneE .v1))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod (pqKeyIndCodec S).R sig1KeyActiveKindStTy)) := by
  refine sok_ret (pqOpHooks cap) hH ?_ ?_
  · have h' := h; cases h'; sig_sexpr h cap Bm Nm
  · refine ⟨?_, unif_mono cap h.hm (by omega) (by omega) _⟩
    have h' := h; cases h'; sig_sexpr h cap Bm Nm

sig_assembly_arm sig_arm_c12 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB (keyIndKFuelsOfBudget S b).kOn bSt sid)))
  revealSOK

sig_assembly_arm sig_arm_c13 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S .v0
    (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk)))
  registerSOK

sig_assembly_arm sig_arm_c14 sig1KeyActiveKindStTy sok_liftNoFg
  (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB (keyIndKFuelsOfBudget S b).kOn bSt x)))
  revealSpkSOK

end Computational.Proofs.WordRAM.Compile.SigAssembly
