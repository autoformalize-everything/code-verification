/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported theorems
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.DynSimCaps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
import Computational.Proofs.WordRAM.Session.SimQCCaps
import Computational.Proofs.WordRAM.Session.SimStaticCaps

/-!
# Closed `simFig8` / `simDeliverForge` static caps (`SimStaticSums`, `#22`)

**Not trusted.** Closes `SessStaticOK` for the `simFig8` and `simDeliverForge`
fields of `dynSessionRAMRedsTight` by combining `SimStaticCaps`, `DynSimCaps`,
`SimDynCodeSums`, and `SimQCCaps`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface fig8SmIface fig8SmIfaceDF)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynSimCaps (dynSimDeliverForge_lifted_opWK
  dynSimDeliverForge_redOps_sessSmallHmac dynSimFig8_lifted_opWK
  dynSimFig8_redOps_sessSmallHmac)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (dynSimDeliverForge_lifted_sums
  dynSimFig8_lifted_sums)
open Computational.Proofs.WordRAM.Session.SimQCCaps (qcSimDF_caps qcSimF8_caps)
open Computational.Proofs.WordRAM.Session.SimStaticCaps (compileDynOuterSessRed_split_static)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

namespace Computational.Proofs.WordRAM.Session.SimStaticSums

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- **`simFig8` static cap, fully closed**. -/
theorem dynSessionRAMRedsTight_simFig8_static_closed
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessStaticOK
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simFig8 := by
  have hf := dynSimFig8_lifted_opWK (Pt := Pt) C K Dh encPt encT decT lam hℓ
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0) qep q
  have hS := dynSimFig8_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW
  exact compileDynOuterSessRed_split_static (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) _ _
    (dynSimFig8_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    ⟨(compOps_reSampC _ _ _).1 hf.1, (compOps_reSampC _ _ _).1 hf.2.1,
      (compOps_reSampC _ _ _).1 hf.2.2⟩
    hS.1 hS.2 (qcSimF8_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)

/-- **`simDeliverForge` static cap, fully closed**. -/
theorem dynSessionRAMRedsTight_simDeliverForge_static_closed
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessStaticOK
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        hop2PrgParams hop2PrfParams xSFig8).simDeliverForge := by
  have hf := dynSimDeliverForge_lifted_opWK (Pt := Pt) C K Dh encPt encT decT lam hℓ
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0) qep q
  have hS := dynSimDeliverForge_lifted_sums C K Dh encPt encT decT lam qep q hWin hℓ hW
  exact compileDynOuterSessRed_split_static (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) _ _
    (dynSimDeliverForge_redOps_sessSmallHmac C K Dh encPt encT decT lam qep q)
    ⟨(compOps_reSampC _ _ _).1 hf.1, (compOps_reSampC _ _ _).1 hf.2.1,
      (compOps_reSampC _ _ _).1 hf.2.2⟩
    hS.1 hS.2 (qcSimDF_caps (qep := qep) hWin hℓ hW hPt C K Dh encPt encT decT lam)

end Computational.Proofs.WordRAM.Session.SimStaticSums
