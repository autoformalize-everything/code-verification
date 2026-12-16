/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import KeyInd1KeyHndlAdvantage appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import KeyIndHndlMPrimRAMWithin, InSecKeyInd1KeyHndlMPrim appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import pqxdhHndlKeyIndMPrimBoundδ appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import pqxdhRAMTimeMin appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in public signatures
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc

/-!
# Mode-3 HNDL `MPrim` Handshake Bridge (`HndlMode3MPrimLink`)

Reuses `CompileKemCca` and `CompileHkdfPrf` directly at decoupled `(n_ki, nIO)` satisfying
`hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO`, links both reductions through `HndlLink1MPrim`,
and combines with `ActiveHops4.compCliHndl_le_active` to prove `keyInd1KeyHndlMPrim_le_bound`
and `inSecKeyInd1KeyHndlMPrim_le_bound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink

open scoped ENNReal
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (BoundedAdv CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyIndAdversary
  QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhDescH pqxdhHndlKeyIndAdvantageBoundActiveδ
  pqxdhHndlKeyIndBoundActive pqxdhTimeH ramWireMin)
open _root_.SignalPqxdh.Hndl (HkdfPrf KemIndCca hndlKeyIndAnsBound)
open CryptoVerification.E2E.Abstract (ModelPrimBundle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_20_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  keyIndBoundedAdv_advGameBounded pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.Hndl.CompCli.Defs (KeyInd1KeyHndlAdvantage)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4 (compCliHndl_le_active)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (dslHkdfPrfAdv dslKemCcaAdv)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileKemCca (hndlKemCcaTransducer
  hndlKemCcaTransducer_rawStats kemCcaAdvOf_eq_dslKemCcaAdv kemHndlRes1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileHkdfPrf (hkdfPrfAdvOf_eq_dslHkdfPrfAdv
  hkdfPrfHndlRes1 hndlHkdfPrfTransducer hndlHkdfPrfTransducer_rawStats)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (InSecKeyInd1KeyHndlMPrim
  KeyIndHndlMPrimRAMWithin)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (pqxdhHndlKeyIndMPrimBoundδ)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HndlMPrimCert1)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrim (hndlLink1MPrim_hkdfPrf
  hndlLink1MPrim_kemCca)

private theorem pqxdhHndlKeyIndAdvantageBoundActiveδ_mono (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞)
    {eCca₁ eCca₂ ePrf₁ ePrf₂ eShcr₁ eShcr₂ : ℝ≥0∞}
    (h1 : eCca₁ ≤ eCca₂) (h2 : ePrf₁ ≤ ePrf₂) (h3 : eShcr₁ ≤ eShcr₂) :
    pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₁ ePrf₁ eShcr₁ ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca₂ ePrf₂ eShcr₂ := by
  unfold pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive
  dsimp only
  gcongr

/-- **Pointwise Mode-3 `MPrim` HNDL handshake bridge:** every `(w, n_ki, T_B, D_B, b, cAdvK)`-bounded
Word-RAM `KeyInd` adversary `B` with `MPrimGA ℓ Pt` oracle access has
`KeyInd1KeyHndlAdvantage S MP.P B.1` bounded directly by `pqxdhHndlKeyIndMPrimBoundδ`
(zero Gap-DH / X25519 / XEdDSA / ROM / `KemShCr` terms). -/
theorem keyInd1KeyHndlMPrim_le_bound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget} {δ : ℝ≥0∞}
    {w n_ki nIO T_B D_B cAdvK : ℕ}
    (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hδ : KemDeltaCorrect MP.P δ)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total)
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hB : KeyIndHndlMPrimRAMWithin ℓ Pt S MP w n_ki T_B D_B b cAdvK B.1.run) :
    KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      pqxdhHndlKeyIndMPrimBoundδ ℓ Pt S MP b δ w
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH (2 ^ 27) D_B) cAdvK := by
  have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n_ki B.1.run :=
    keyIndBoundedAdv_advGameBounded B hB.2
  have hnAnsLe : hndlKeyIndAnsBound S b 0 ≤ nIO := by omega
  have hAct : KeyInd1KeyHndlAdvantage S MP.P B.1 ≤
      pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on δ
        (KemIndCca MP.P (dslKemCcaAdv S b true true false B.1))
        (HkdfPrf MP.P (dslHkdfPrfAdv S b true true false B.1)) 0 :=
    compCliHndl_le_active hP hδ B
  have hRawCca := hndlKemCcaTransducer_rawStats S b true true false (n := n_ki) hWin hOK
  have hCertCca : HndlMPrimCert1 (2 ^ 27)
      (hndlKemCcaTransducer S b true true false hWin n_ki nIO) :=
    ⟨2 ^ 20, 44, 14000, 245000, 31000, 7500000, 75, 78, hRawCca, by decide,
      natFieldBits_two_pow_20_le, by decide, by decide⟩
  have hResCca := kemHndlRes1 S b true true false 0 hS hWin hnKiMin hnKiIO hnAnsIO hOK
  have hCcaEq := kemCcaAdvOf_eq_dslKemCcaAdv S MP.P b hP hSpqr true true false hS hWin
    hnKiMin hnKiIO hnAnsIO hOK B hAdvBnd
  have hCcaLe := hndlLink1MPrim_kemCca hPt hP hSpqr hWin hDB hnKiMin hnKiIO hnAnsLe hIOLt hBank16
    hcAdvK hFuelFit (hndlKemCcaTransducer S b true true false hWin n_ki nIO) hCertCca
    (hRawCca.qrys_le.trans (by decide)) hResCca B hB
  have hRawPrf := hndlHkdfPrfTransducer_rawStats S b true true false (n := n_ki) hWin hOK
  have hCertPrf : HndlMPrimCert1 (2 ^ 27)
      (hndlHkdfPrfTransducer S b true true false hWin n_ki nIO) :=
    ⟨2 ^ 20, 44, 14000, 268000, 31000, 7800000, 84, 87, hRawPrf, by decide,
      natFieldBits_two_pow_20_le, by decide, by decide⟩
  have hResPrf := hkdfPrfHndlRes1 S b true true false 0 hS hWin hnKiMin hnKiIO hnAnsIO hOK
  have hPrfEq := hkdfPrfAdvOf_eq_dslHkdfPrfAdv S MP.P b hP hSpqr true true false hS hWin
    hnKiMin hnKiIO hnAnsIO hOK B hAdvBnd
  have hPrfLe := hndlLink1MPrim_hkdfPrf hPt hP hSpqr hWin hDB hnKiMin hnKiIO hnAnsLe hIOLt hBank16
    hcAdvK hFuelFit (hndlHkdfPrfTransducer S b true true false hWin n_ki nIO) hCertPrf
    (hRawPrf.qrys_le.trans (by decide)) hResPrf B hB
  rw [hCcaEq] at hCcaLe
  rw [hPrfEq] at hPrfLe
  exact hAct.trans (pqxdhHndlKeyIndAdvantageBoundActiveδ_mono S b.q_on δ hCcaLe hPrfLe le_rfl)

/-- **Supremum Mode-3 `MPrim` HNDL handshake bridge (`InSecKeyInd1KeyHndlMPrim → pqxdhHndlKeyIndMPrimBoundδ`):**
discharges `HndlKindBase.InSecKeyInd1KeyHndlMPrim` unconditionally into `pqxdhHndlKeyIndMPrimBoundδ`. -/
theorem inSecKeyInd1KeyHndlMPrim_le_bound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt} {b : QueryBudget} {δ : ℝ≥0∞}
    {w n_ki nIO T_B D_B cAdvK : ℕ}
    (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hδ : KemDeltaCorrect MP.P δ)
    (hWin : RAMWordWindow w) (hDB : Fits w D_B)
    (hnKiMin : ramWireMin ≤ n_ki) (hnKiIO : n_ki ≤ nIO)
    (hnAnsIO : hndlKeyIndAnsBound S b 0 + 2 ^ 18 ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro nIO) nIO)
    (hIOLt : 8 * nIO + 1024 < bankSz w)
    (hBank16 : 16 * (min (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b b.q_ro nIO) + nIO + 2) < bankSz w)
    (hcAdvK : cAdvK < bankSz w)
    (hFuelFit : Fits w b.q_total) :
    InSecKeyInd1KeyHndlMPrim ℓ Pt S MP w n_ki T_B D_B b cAdvK ≤
      pqxdhHndlKeyIndMPrimBoundδ ℓ Pt S MP b δ w
        (2 * pqxdhTimeH S b b.q_ro T_B nIO + 512 * cAdvK)
        (pqxdhDescH (2 ^ 27) D_B) cAdvK :=
  iSup₂_le fun B hB =>
    keyInd1KeyHndlMPrim_le_bound hS hPt hP hSpqr hδ hWin hDB hnKiMin hnKiIO hnAnsIO hOK
      hIOLt hBank16 hcAdvK hFuelFit B hB

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink
