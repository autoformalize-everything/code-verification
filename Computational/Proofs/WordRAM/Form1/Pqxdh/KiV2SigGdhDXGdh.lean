/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh

/-! # Whole-Arm `Gdh` `decide +kernel` DX Certificates (`KiV2SigGdhDXGdh`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (corruptB registerGdhB revealB revealSpkB
  testB wrapBase2 wrapSim2)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdhKindGenOpkLeg
  gdhKindInitPrinLeg gdhWrapDelegNoFgLeg)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (gdhKindAcceptNoOpkSessLegH
  gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH gdhKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key liftGdhAtomic)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open AuthMkSimDynXEval (BLin)
open KiV2SigGdhCerts (kiAF)
open KiV2SigGdhDXBase
  (KiArmCert accQRawShp compLoopCapsP compLoopCaps_mapG compLoopCaps_mapL declShp fgShp
    gdh1Shp initQRawShp kiArmCert_mk kiCertOK_mapG kiCertOK_mapL kiF0 kiS0
    liftGdhComp_eq_liftGdhToSigDdh mapG mapL noUnsupB_of_erase paShp polyFin polyOn
    respShp simShp)
open KiV2SigGdhEraseGdh
  (caps_gdhAccNoOpk caps_gdhAccOpk caps_gdhIni erase_gdhAccNoOpk erase_gdhAccOpk erase_gdhIni)
open WireIso (pqSigDdhToAuthC)

local macro "mkGdhArm" nm:ident sh:term:max cs:term:max fn:term:max : command =>
  `(theorem $nm (f : KeyIndKFuels) :
      KiArmCert (.cons gdh1Shp (.cons $sh .nil)) (respShp, gdh1Shp) polyOn (kiAF f) f.kOff (mapL ($fn f.kOn)) := by
    refine kiArmCert_mk $cs (kiCertOK_mapL false (c := $fn f.kOn) (c0 := $fn 0) rfl (by decide +kernel)) ?_
    rw [compLoopCaps_mapL _ rfl]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩)

mkGdhArm arm_gdhInitP none [.kOn] gdhKindInitPrinLeg
mkGdhArm arm_gdhCorrupt none [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB M bSt u))
mkGdhArm arm_gdhSpk (none, none) (List.replicate 4 .kOn) gdhKindGenSpkLegH
mkGdhArm arm_gdhOpk (none, (none, none)) [.kOn] gdhKindGenOpkLeg

set_option maxRecDepth 4096 in
theorem arm_gdhIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    KiArmCert (.cons (gdh1Shp, fgShp) (.cons initQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
      (kiAF f) f.kOff (mapL (gdhKindInitiateSessLegH S f opk)) := by
  refine kiArmCert_mk (List.replicate 11 .kOn ++ [.kRo] ++ List.replicate 7 .kOn)
    (kiCertOK_mapL true (c := gdhKindInitiateSessLegH S f opk)
      (c0 := gdhKindInitiateSessLegH kiS0 kiF0 opk)
      (erase_gdhIni S f opk) (by cases opk <;> decide +kernel)) ?_
  rw [compLoopCaps_mapL _ (noUnsupB_of_erase (erase_gdhIni S f opk) (by cases opk <;> decide +kernel)), caps_gdhIni]
  repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩

local macro "mkGdhSess" nm:ident cs:term:max fn:term:max her:ident hcp:ident : command =>
  `(set_option maxRecDepth 4096 in
    theorem $nm (S : Setup) (f : KeyIndKFuels) :
        KiArmCert (.cons (gdh1Shp, fgShp) (.cons accQRawShp .nil)) (respShp, (gdh1Shp, fgShp)) polyOn
          (kiAF f) f.kOff (mapL ($fn S f)) := by
      refine kiArmCert_mk $cs (kiCertOK_mapL true (c := $fn S f) (c0 := $fn kiS0 kiF0) ($her S f) (by decide +kernel)) ?_
      rw [compLoopCaps_mapL _ (noUnsupB_of_erase ($her S f) (by decide +kernel)), ($hcp)]
      repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩)

mkGdhSess arm_gdhAccNoOpk (List.replicate 6 .kOn ++ [.kRo, .kOn, .kOn])
  gdhKindAcceptNoOpkSessLegH erase_gdhAccNoOpk caps_gdhAccNoOpk
mkGdhSess arm_gdhAccOpk (List.replicate 7 .kOn ++ [.kRo, .kOn, .kOn, .kOn, .kRo, .kOn, .kOn, .kOn])
  gdhKindAcceptOpkSessLegH erase_gdhAccOpk caps_gdhAccOpk

mkGdhArm arm_gdhTest (declShp 32 1568 _) (List.replicate 6 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB M bSt sid))
mkGdhArm arm_gdhReveal (declShp 32 1568 _) (List.replicate 4 .kOn)
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB M bSt sid))

theorem arm_gdhReg (f : KeyIndKFuels) :
    KiArmCert (.cons gdh1Shp (.cons (⟨116508, 0⟩ : BLin) .nil)) (respShp, gdh1Shp) polyOn
      (kiAF f) f.kOff
      (mapL (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) := by
  refine kiArmCert_mk (guard := true) [] (by decide +kernel) ?_
  rw [compLoopCaps_mapL _ rfl]
  trivial

mkGdhArm arm_gdhRevSpk (none, none) [.kOn, .kOn]
  (fun M => gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB M bSt x))

set_option maxRecDepth 4096 in
theorem arm_gdhFin (S : Setup) (f : KeyIndKFuels) :
    KiArmCert (.cons (paShp, simShp) (.cons () .nil)) (⟨32, 0⟩ : BLin) polyFin (kiAF f)
      (f.kOn + f.kOff) (pqSigDdhToAuthC (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))) := by
  dsimp only [liftGdhAtomic, gdhLift1Key]
  rw [liftGdhComp_eq_liftGdhToSigDdh]
  change KiArmCert _ _ _ _ _ (mapG (gdhFinishKH S f))
  refine kiArmCert_mk ([.kDh, .kDh] ++ List.replicate 6 .kOn ++ List.replicate 6 .kDh)
    (kiCertOK_mapG false (c := gdhFinishKH S f) (c0 := gdhFinishKH kiS0 kiF0)
      rfl (by decide +kernel)) ?_
  let d := min f.kOn S.N_dh
  let s := min f.kOn S.N_sess_tot
  rw [compLoopCaps_mapG _ rfl,
    show compLoopCapsP (gdhFinishKH S f) =
      [f.kOff, f.kOff, d, d, d, f.kOn, s, d, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff, f.kOff] from rfl]
  repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩ |
    refine ⟨Nat.le_add_left _ _, ?_⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh
