/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Close
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.PqAnsBridge

/-!
# Closed Audit-M5 Word-RAM Certificates for `Auth.sig` and `Auth.shcr` (`AuthM5SigShcrCert`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Re-exports `authM5SigCert_closed` (`AuthSigV2Close`) and closes `authM5ShcrCert_closed`
(`PqCanonAuthShcrSim`), closing **2 / 10** Audit-M5 Word-RAM arms:
- `authM5SigCert_closed (S : Setup) : AuthM5SigCert S`
- `authM5ShcrCert_closed (S : Setup) : AuthM5ShcrCert S`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert2)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (auth_shcr_rawStats)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WInterface (AuthM5ShcrCert AuthM5SigCert
  authM5_res2_of_raw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (auBg1 authAns_shcr_adv_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrSim
  (authShcrCH_closed authShcrQC_closed authShcr_kernelSim2Q_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (au_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthHeadlineReds canonAuthHeadlineReds_of_ge64 canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (auBg1_le_auPTagCapG authAnsCap
  spqrOutBounded2_2pow17_of_linear)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

/-- **Closed Audit-M5 Arm 1 (`sig`)**: `a1s2KindProg` Word-RAM certificate (`0` open hypotheses). -/
def authM5SigCert_closed (S : Setup) : AuthM5SigCert S :=
  AuthSigV2Close.authM5SigCert_closed S

/-- **Closed Audit-M5 Arm 2 (`shcr`)**: `shcrAuth1KeyKindProg` Word-RAM certificate
(`0` open hypotheses). -/
def authM5ShcrCert_closed (S : Setup) : AuthM5ShcrCert S where
  red b w n := (canonAuthHeadlineReds S b w n).shcr
  tight b w n hs := by
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n]
    exact TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23)
      (auth_shcr_rawStats hs (canonAuthHeadlineFuels S b n)) natFieldBits_two_pow_22_le
  res b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_shcr_fuels_ok S b hs (canonAuthSplitNums S b)
      (canonAuthSplitOK S b).shcr
    have hCH := (authShcrCH_closed S).ok b w n hs
    have hQC := (authShcrQC_closed S).ok b w n hs
    rw [canonAuthHeadlineReds_of_ge64 S b hs.1.1 n] at hCH hQC ⊢
    exact authM5_res2_of_raw (auth_shcr_rawStats hs (canonAuthHeadlineFuels S b n))
      ⟨h1, h2, h3, h4, hCH.chain_halts, hCH.honestResp, hQC.queryCaps⟩
  adv_eq b w n hs A hFit P hP hSpqr := by
    have hw0 : 0 < w := by have := hs.1.1; omega
    have hPrim : ∀ g x y,
        (@BitCodec.encode _ ((_root_.SignalPqxdh.Costed.pqAuthPrimIface.cod g).wordCodec 1) y).length ≤
          auBg1 authAnsCap g →
        nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) g x y :=
      fun g _ y hy => le_trans
        (pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
        (auBg1_le_auPTagCapG authAnsCap g)
    exact authAns_shcr_adv_eq hw0 (by decide) (by decide) (by decide) (by decide) hPrim hP
      (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
      (fun pk sk hkp => authShcr_kernelSim2Q_closed hs hw0 A hFit rfl pk sk hkp P hP)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5SigShcrCert
