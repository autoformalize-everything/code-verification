/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic  -- proof-setup: allow-public-import SessStaticOK and SessStaticOK2 appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
import Computational.Proofs.WordRAM.Session.TightAdviceBudget
import Computational.Proofs.WordRAM.Session.TightAdviceS2

/-!
# Static code-size caps for `dynFsCompiledReds` (#22, `fs` 9 / 9 fields)

**Not trusted.** Derives `SessStaticOK` / `SessStaticOK2` across all 9 fields of
`DynIdsTransducers.dynFsCompiledReds` directly from the tighter `SessChainBudget.tight36` bounds in
`TightAdviceS2.dynFsCompiledReds_tight36`.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec OracleRAMTransducer TwoStageRAMTransducer RAMWidthOK RAMWordWindow)

namespace Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic

open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic
  (SessStaticOK SessStaticOK2)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget
  (Red1StaticCap Red2StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceS2 (dynFsCompiledReds_tight36)

private theorem sessStaticOK_of_xs {T : OracleRAMTransducer}
    (h : Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L T) :
    SessStaticOK T :=
  ⟨h.1.trans (by decide), h.2.trans (by decide)⟩

private theorem sessStaticOK2_of_s {T : TwoStageRAMTransducer}
    (h : Red2StaticCap SessChainBudget.tight36.tierS_B SessChainBudget.tight36.tierS_L T) :
    SessStaticOK2 T :=
  ⟨h.1.trans (by decide), h.2.trans (by decide)⟩

/-- **All 9 / 9 `fs` static code-size caps (`SessStaticOK` / `SessStaticOK2`)** of
`dynFsCompiledReds`, under the headline-dischargeable session premises `RAMWordWindow w`,
`ℓ < 10 ^ 6`, `RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n`, and `ptBitsOf Pt ≤ 512`. -/
theorem dynFsCompiledReds_static {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    SessStaticOK F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedZero m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotSaltRed m)) ∧
    SessStaticOK F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK (F.slotWireRed m)) ∧
    SessStaticOK F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), SessStaticOK2 (F.prgRedAuth m)) ∧
    (∀ la : Bool, SessStaticOK2 (F.multiRedAuth la)) :=
  let h := dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt
  ⟨sessStaticOK_of_xs h.1,
   fun m hm => sessStaticOK2_of_s (h.2.1 m hm),
   fun la => sessStaticOK2_of_s (h.2.2.1 la),
   fun m hm => sessStaticOK_of_xs (h.2.2.2.1 m hm),
   sessStaticOK_of_xs h.2.2.2.2.1,
   fun m hm => sessStaticOK_of_xs (h.2.2.2.2.2.1 m hm),
   sessStaticOK_of_xs h.2.2.2.2.2.2.1,
   fun m hm => sessStaticOK2_of_s (h.2.2.2.2.2.2.2.1 m hm),
   fun la => sessStaticOK2_of_s (h.2.2.2.2.2.2.2.2 la)⟩

end Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
