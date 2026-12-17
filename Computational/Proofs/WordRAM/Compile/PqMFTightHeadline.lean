/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhRecvCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5GdhSendCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCert
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineClosed
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.PqxdhLink2Witness

/-!
# Tightened Unconditional PQXDH Lemma 1 Standalone Headlines (`D_ki = 2 ^ 27`, `D_auth = 2 ^ 30`)

Untrusted, proofs only (`std3` axioms only). Assembles Lemma 1a (`KeyInd` at `2 ^ 27`) and
Lemma 1b (`Auth` at `2 ^ 30`, Audit-M5 10-arm split).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightHeadline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security (keyIndKindCounts wellFormedδ_pqxdhCorrect)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδAt PqxdhAuth1KeyAbstractδAt
  PqxdhCorrectAndSecureAbstractδAt PqxdhKeyIndAbstractδAt)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open PqMFTightLink (TightCert1 TightCert2 gdh_link_tight mkKeyIndCtx shcr_link_tight sig_link_tight)
open PqMFTightRawKeyInd (keyInd_gdh_rawStats keyInd_shcr_rawStats keyInd_sig_rawStats)
open Form1.Pqxdh.AbstractBridge (allGameQueriesFit_of_extGameAdvRAM le_inSecGapDh le_inSecGapSig
  le_inSecKemShCr pqxdhKeyIndAdvantageBoundActiveδ_mono spqrOutBoundedLinear_of_abstract
  unboundedSide_of_abstract)
open Form1.Pqxdh.Assembly (KeyIndReds)
open Form1.Pqxdh.AuthM5GdhRecvCert (authM5GdhRecvCert_closed)
open Form1.Pqxdh.AuthM5GdhSendCert (authM5GdhSendCert_closed)
open Form1.Pqxdh.AuthM5SigShcrCert (authM5ShcrCert_closed authM5SigCert_closed)
open Form1.Pqxdh.AuthM5WCpaCert (authM5CpaCert_closed)
open Form1.Pqxdh.AuthM5WIntCert (authM5IntCert_closed)
open Form1.Pqxdh.AuthM5WInterface (pqxdhAuth1KeyAbstractδAt_30_of_10arms)
open Form1.Pqxdh.AuthM5WPrfCert (authM5CkRecvCert_closed authM5CkSendCert_closed
  authM5MkRecvCert_closed authM5MkSendCert_closed)
open Form1.Pqxdh.CanonKiCompInst (keyIndAdvLinkSpqr_of_canonKernelSimHT)
open Form1.Pqxdh.CanonKiHeadlineClosed (keyIndCanonExecHypsT_closed)
open Form1.Pqxdh.CanonKiResT (clampBoundedAdvKeyIndT clampKeyIndFamilyT
  clampKeyIndFamilyT_securityδ)
open Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le)
open Form1.Pqxdh.PqCanonRes (clampBudget clampBudget_idem gdhPrimQueryBudget_clampBudget
  gdhQueryBudget_clampBudget keyIndAdvOK_clampBudget keyIndBudgetClamped_clampBudget
  keyIndKindCounts_clampBudget pqxdhRAMTimeSplit_clampBudget_ki res1ForAbstract_of_canonArm1
  res2ForAbstract_of_canonArm2 two_pow_18_le_keyIndNIO unboundedSide_clampBudget)
open Form1.Pqxdh.UnboundedAssembly (KeyIndAdvLinkSpqr Res1ForAbstract Res2ForAbstract)
open Link.PqxdhLink2Witness (link2ExecSound)

private theorem res1_unclamp_ki {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT} [BitCodec G.Domain]
    [∀ t : G.Domain, BitCodec (G.Range t)] [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO numClasses : ℕ}
    {ansW honestIn honestW ps caps wire R}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res1ForAbstract (G := G) (W := W) (T := T) (In := In) (Out := Out)
      (numClasses := numClasses) D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) ansW honestIn honestW ps caps wire R (advOK (clampBudget b))) :
    Res1ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ansW honestIn honestW ps caps
      wire R (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, hRest⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, hRest⟩, hHR,
    fun x hHx hx oa hB hOK => hQC x hHx hx oa hB (hAdv oa hOK)⟩

private theorem res2_unclamp_ki {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_prim : ℕ}
    {honestIn₁ honestIn₂ wire R chOK}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res2ForAbstract (G := G) (T := T) (In₁ := In₁) (Ch := Ch) (In₂ := In₂) (Out := Out)
      D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) honestIn₁ honestIn₂ q_prim wire R chOK (advOK (clampBudget b))) :
    Res2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) honestIn₁ honestIn₂ q_prim wire R
      chOK (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, hRest⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, hRest⟩, hHR,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => hQC x₁ x₂ hx₁ hx₂ oa hB (hAdv oa hOK)⟩

theorem pqxdhKeyIndAbstractδAt_27_closed (S : Setup) : PqxdhKeyIndAbstractδAt (2 ^ 27) S := by
  let H := (keyIndCanonExecHypsT_closed S).toPhaseHyps
  intro hS P hP hSpqr δ hδ b w n T_A D_A _nIO hw hn hnMax hOK hDA A hA
  let b' := clampBudget b
  have hUnb' := unboundedSide_clampBudget (unboundedSide_of_abstract hS hw hn hnMax hOK)
  have hb := keyIndBudgetClamped_clampBudget b
  have ctx := mkKeyIndCtx hP hSpqr hw hn hnMax hOK hDA A hA
  have hRawSig := keyInd_sig_rawStats hUnb' (H.fuels b' w n)
  have hRawGdh := keyInd_gdh_rawStats hUnb' (H.fuels b' w n)
  have hRawShcr := keyInd_shcr_rawStats hUnb' (H.fuels b' w n)
  have hSigOK := (res1_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.sig_phase b' w n hUnb' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawSig.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok_sig _
  have hGdhOK := (res1_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.gdh_phase b' w n hUnb' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1 le_rfl (by rw [hRawGdh.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok_gdh _
  have hShcrOK := (res2_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) (by
    have hArm := H.shcr_phase b' w n hUnb' hb; rw [clampBudget_idem b] at hArm
    exact res2ForAbstract_of_canonArm2 le_rfl (by rw [hRawShcr.r_eq]; decide)
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm)).ok
  obtain ⟨_, hSigB, hSigR, hSigLe⟩ := sig_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc := 21) hRawSig natFieldBits_two_pow_20_le) hSigOK
  obtain ⟨_, hGdhB, hGdhR, hGdhLe⟩ := gdh_link_tight ctx
    (TightCert1.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc := 21) hRawGdh natFieldBits_two_pow_20_le) hGdhOK
  obtain ⟨_, hShcrB, hShcrR, hShcrLe⟩ := shcr_link_tight (link2ExecSound S) ctx
    (TightCert2.of_raw (D_tight := 2 ^ 27) (nfbN₀ := 44) (K_pc1 := 20) (K_pc2 := 20) hRawShcr natFieldBits_two_pow_20_le) hShcrOK
  have hL := keyIndAdvLinkSpqr_of_canonKernelSimHT hUnb'.1
    (H.kernel_sim b' w n hUnb' hb (clampBoundedAdvKeyIndT A) (allGameQueriesFit_of_extGameAdvRAM hA))
    P hP (spqrOutBoundedLinear_of_abstract hSpqr)
  dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hL
  rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b] at hL
  have hBound := clampKeyIndFamilyT_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S) P hP δ hδ b A
  dsimp only [clampKeyIndFamilyT] at hBound; rw [← hL.1, ← hL.2.1, ← hL.2.2] at hBound
  exact hBound.trans (pqxdhKeyIndAdvantageBoundActiveδ_mono
    (hSigLe.trans (le_inSecGapSig hSigB hSigR))
    (hShcrLe.trans (le_inSecKemShCr hShcrB hShcrR))
    (hGdhLe.trans (le_inSecGapDh hGdhB hGdhR)))

theorem pqxdhAuth1KeyAbstractδAt_30_closed (S : Setup) : PqxdhAuth1KeyAbstractδAt (2 ^ 30) S :=
  pqxdhAuth1KeyAbstractδAt_30_of_10arms (authM5SigCert_closed S) (authM5ShcrCert_closed S)
    (authM5GdhSendCert_closed S) (authM5GdhRecvCert_closed S) (authM5CkSendCert_closed S)
    (authM5CkRecvCert_closed S) (authM5MkSendCert_closed S) (authM5MkRecvCert_closed S)
    (authM5CpaCert_closed S) (authM5IntCert_closed S)

theorem pqxdhAbstractδAt_27_30_closed (S : Setup) : PqxdhAbstractδAt (2 ^ 27) (2 ^ 30) S :=
  ⟨pqxdhKeyIndAbstractδAt_27_closed S, pqxdhAuth1KeyAbstractδAt_30_closed S⟩

theorem pqxdhCorrectAndSecureAbstractδAt_27_30_closed :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 27) (2 ^ 30) :=
  fun P S => ⟨wellFormedδ_pqxdhCorrect P, pqxdhAbstractδAt_27_30_closed S⟩

end Computational.Proofs.WordRAM.Compile.PqMFTightHeadline
