/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic  -- proof-setup: allow-public-import DFFig8Static / dynSessionRAMRedsTight appear in the exported structure and theorem
public import Computational.Proofs.WordRAM.Session.SimStaticSums  -- proof-setup: allow-public-import SessStaticOK (generic) appears in the exported structure
import Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK
import Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
import Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic

/-!
# `_static` assembly for `dynSessionRAMRedsTight` (#22)

**Not trusted.** Collects the static program-size caps (`SessStaticOK` / `SessStaticOK2`) of all
`34 / 34` fields of `dynSessionRAMRedsTight` in `dynSessionRAMRedsTight_static`.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoGames.CKA (DHFun)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (SessionRAMReds fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)

namespace Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll

open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (DFFig8Static SessStaticOK2
  dynSessionRAMRedsTight_dfFig8Static)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (SessStaticOK)
open Computational.Proofs.WordRAM.Session.SimStaticSums
  (dynSessionRAMRedsTight_simDeliverForge_static_closed dynSessionRAMRedsTight_simFig8_static_closed)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeStaticOK (hop2PrgK_sessStaticOK
  hop2PrfK_sessStaticOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK (dynEpoch0Red_sessStaticOK
  spkLeakRedU_sessStaticOK spkLeak_sessStaticOK)
open Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK (dynUniformStartRed_sessStaticOK)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)

/-- **Outer-DF + `fig8` + `sim` static caps (19 / 34 fields)** of a `SessionRAMReds`. -/
structure DFFig8SimStatic (qep q : ℕ) (R : SessionRAMReds) : Prop where
  dfFig8 : DFFig8Static qep q R
  simFig8 : SessStaticOK R.simFig8
  simDeliverForge : SessStaticOK R.simDeliverForge

/-- **`spk` static caps** except `spkLeakRedU` (`spkLeakRed`; `hop2PrgRedK`, `hop2PrfRedK` for
`j < spkSwapHybridCount`). -/
structure SpkStatic (R : SessionRAMReds) : Prop where
  spkLeakRed : SessStaticOK R.spk.spkLeakRed
  hop2PrgRedK : ∀ j < spkSwapHybridCount, SessStaticOK (R.spk.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, SessStaticOK (R.spk.hop2PrfRedK j)

/-- **`fs` static caps (9 fields)** at the admissible slot range `m < 2 * (fsQ q + maxForwardJumps + 2)`
(2-stage fields via `SessStaticOK2`). -/
structure FsStatic (q : ℕ) (R : SessionRAMReds) : Prop where
  pubRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.pubRed
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (R.fs.prgRedZero m)
  multiRed : ∀ la : Bool, SessStaticOK2 (R.fs.multiRed la)
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    DynSessionRAMRedsTightStatic.SessStaticOK (R.fs.slotSaltRed m)
  lSaltRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.lSaltRed
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    DynSessionRAMRedsTightStatic.SessStaticOK (R.fs.slotWireRed m)
  lWireRed : DynSessionRAMRedsTightStatic.SessStaticOK R.fs.lWireRed
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (R.fs.prgRedAuth m)
  multiRedAuth : ∀ la : Bool, SessStaticOK2 (R.fs.multiRedAuth la)

/-- **All 34 static caps** of a `SessionRAMReds` (`#22` `_static`). -/
structure SessRAMRedsStatic (qep q : ℕ) (R : SessionRAMReds) : Prop where
  dfFig8Sim : DFFig8SimStatic qep q R
  spk : SpkStatic R
  spkLeakRedU : SessStaticOK R.spk.spkLeakRedU
  fs : FsStatic q R
  epoch0Red : SessStaticOK R.epoch0Red
  uniformStartRed : SessStaticOK R.uniformStartRed

/-- **All `34 / 34` `_static` caps of `dynSessionRAMRedsTight`, fully closed** (default tight hop-2
params). -/
theorem dynSessionRAMRedsTight_static {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (xSFig8 : ℕ) :
    SessRAMRedsStatic qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
        (xSFig8 := xSFig8)) :=
  let hFs := dynFsCompiledReds_static (ℓ := ℓ) (Pt := Pt) C encT w hw0 n qep q hWin hℓ hW hPt
  { dfFig8Sim :=
      { dfFig8 := dynSessionRAMRedsTight_dfFig8Static hWin hℓ hW hPt C K Dh encPt encT decT lam
          hw0 _ _ xSFig8
        simFig8 := dynSessionRAMRedsTight_simFig8_static_closed hWin hℓ hW hPt C K Dh encPt encT
          decT lam hw0 _ _ xSFig8
        simDeliverForge := dynSessionRAMRedsTight_simDeliverForge_static_closed hWin hℓ hW hPt
          C K Dh encPt encT decT lam hw0 _ _ xSFig8 }
    spk :=
      { spkLeakRed := spkLeak_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
        hop2PrgRedK := fun _ hj =>
          hop2PrgK_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj
        hop2PrfRedK := fun _ hj =>
          hop2PrfK_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 hj }
    spkLeakRedU := spkLeakRedU_sessStaticOK hWin hℓ hPt C K Dh encPt encT decT lam hw0
    fs := ⟨hFs.1, hFs.2.1, hFs.2.2.1, hFs.2.2.2.1, hFs.2.2.2.2.1, hFs.2.2.2.2.2.1,
      hFs.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.2⟩
    epoch0Red := dynEpoch0Red_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
    uniformStartRed := dynUniformStartRed_sessStaticOK hWin hW hℓ hPt C K Dh encPt encT decT lam hw0 }

end Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
