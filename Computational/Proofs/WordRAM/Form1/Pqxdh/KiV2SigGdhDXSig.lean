/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase

/-! # Whole-Arm `Sig` `decide +kernel` DX Certificates (`KiV2SigGdhDXSig`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXSig

open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (corruptB genOpkGdh2B registerGdhB revealB
  revealSpkB testB wrapBase2 wrapSim2)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (sig1KeyKindBaseFinish
  sigKindInitPrinLeg sigWrapGdh2NoFgLeg)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (sigKindAcceptNoOpkSessLegH
  sigKindAcceptOpkSessLegH sigKindGenSpkLegH sigKindInitiateSessLegH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels)
open AuthMkSimDynXEval (BLin)
open KiV2SigGdhCerts (kiAF)
open KiV2SigGdhDXBase
  (KiArmCert accQRawShp compLoopCaps_mapL declShp fgShp initQRawShp kiArmCert_mk
    kiCertOK_mapL kiF0 kiS0 mapL noUnsupB_of_erase polyFin polyOn respShp sig1Shp)
open KiV2SigGdhErase
  (caps_sigAccNoOpk caps_sigAccOpk caps_sigIni erase_sigAccNoOpk erase_sigAccOpk erase_sigIni)

local macro "mkSigArm" nm:ident sh:term:max cs:term:max fn:term:max : command =>
  `(theorem $nm (f : KeyIndKFuels) :
      KiArmCert (.cons sig1Shp (.cons $sh .nil)) (respShp, sig1Shp) polyOn (kiAF f) f.kOff (mapL ($fn f.kOn)) := by
    refine kiArmCert_mk $cs (kiCertOK_mapL false (c := $fn f.kOn) (c0 := $fn 0) rfl (by decide +kernel)) ?_
    rw [compLoopCaps_mapL _ rfl]
    repeat first | exact trivial | refine ⟨le_rfl, ?_⟩)

mkSigArm arm_sigInitP none [.kOn] sigKindInitPrinLeg
mkSigArm arm_sigCorrupt none [.kOn, .kOn]
  (fun M => sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB M bSt u))
mkSigArm arm_sigSpk (none, none) [.kOn, .kOn, .kOn, .kOn] sigKindGenSpkLegH
mkSigArm arm_sigOpk (none, (none, none)) [.kOn]
  (fun M => sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B M pa sm bSt x))

set_option maxRecDepth 4096 in
theorem arm_sigIni (S : Setup) (f : KeyIndKFuels) (opk : Bool) :
    KiArmCert (.cons (sig1Shp, fgShp) (.cons initQRawShp .nil)) (respShp, (sig1Shp, fgShp)) polyOn
      (kiAF f) f.kOff (mapL (sigKindInitiateSessLegH S f opk)) := by
  refine kiArmCert_mk (List.replicate 14 .kOn ++ [.kRo] ++ List.replicate 7 .kOn)
    (kiCertOK_mapL true (c := sigKindInitiateSessLegH S f opk)
      (c0 := sigKindInitiateSessLegH kiS0 kiF0 opk)
      (erase_sigIni S f opk) (by cases opk <;> decide +kernel)) ?_
  rw [compLoopCaps_mapL _ (noUnsupB_of_erase (erase_sigIni S f opk) (by cases opk <;> decide +kernel)), caps_sigIni]
  repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩

local macro "mkSigSess" nm:ident cs:term:max fn:term:max her:ident hcp:ident : command =>
  `(set_option maxRecDepth 4096 in
    theorem $nm (S : Setup) (f : KeyIndKFuels) :
        KiArmCert (.cons (sig1Shp, fgShp) (.cons accQRawShp .nil)) (respShp, (sig1Shp, fgShp)) polyOn
          (kiAF f) f.kOff (mapL ($fn S f)) := by
      refine kiArmCert_mk $cs (kiCertOK_mapL true (c := $fn S f) (c0 := $fn kiS0 kiF0) ($her S f) (by decide +kernel)) ?_
      rw [compLoopCaps_mapL _ (noUnsupB_of_erase ($her S f) (by decide +kernel)), ($hcp)]
      repeat first | exact trivial | refine ⟨le_rfl, ?_⟩ | refine ⟨Nat.min_le_left _ _, ?_⟩)

mkSigSess arm_sigAccNoOpk (List.replicate 6 .kOn ++ [.kRo, .kOn, .kOn])
  sigKindAcceptNoOpkSessLegH erase_sigAccNoOpk caps_sigAccNoOpk
mkSigSess arm_sigAccOpk (List.replicate 7 .kOn ++ [.kRo, .kOn, .kOn, .kOn, .kRo, .kOn, .kOn, .kOn])
  sigKindAcceptOpkSessLegH erase_sigAccOpk caps_sigAccOpk

mkSigArm arm_sigTest (declShp 32 1568 _) (List.replicate 6 .kOn)
  (fun M => sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB M bSt sid))
mkSigArm arm_sigReveal (declShp 32 1568 _) (List.replicate 4 .kOn)
  (fun M => sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB M bSt sid))

theorem arm_sigReg (f : KeyIndKFuels) :
    KiArmCert (.cons sig1Shp (.cons (⟨116508, 0⟩ : BLin) .nil)) (respShp, sig1Shp) polyOn
      (kiAF f) f.kOff
      (mapL (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) := by
  refine kiArmCert_mk (guard := true) [] (by decide +kernel) ?_
  rw [compLoopCaps_mapL _ rfl]
  trivial

mkSigArm arm_sigRevSpk (none, none) [.kOn, .kOn]
  (fun M => sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB M bSt x))

theorem arm_sigFin :
    KiArmCert (.cons sig1Shp (.cons () .nil)) (⟨1569, 0⟩, ⟨64, 0⟩) polyFin
      ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 0 (mapL sig1KeyKindBaseFinish) := by
  refine kiArmCert_mk (guard := true) [] (by decide +kernel) ?_
  rw [compLoopCaps_mapL _ rfl]
  trivial

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXSig
