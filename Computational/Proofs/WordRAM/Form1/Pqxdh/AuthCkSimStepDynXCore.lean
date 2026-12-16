/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.Layout

/-!
# Shared `pqAuthPrimIface` `dynX` Hooks (`AuthCkSimStepDynXCore`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Retains `auCkSOut`, `bcapQCk`, and `bcapQCk_ok` for downstream KeyInd `dynX` callers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (authPTagDomSer flatSer fmTagDom_flat fmTagIdx
  fmTagIdx_encode_len_le pqAuthPrimQuerySer ptagDom_flat ptagIdx ptagIdx_encode_len_le regQ_ge_13)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.eval BShp BShpOK
  FuelPoly FuelPoly.const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (bcapS flatBits_le)

/-- Sampler hook: charge `6`; index draws `≤ N`. -/
@[expose] def auCkSOut : (s : pqAuthPrimIface.smp.Samp) → BShp (pqAuthPrimIface.smp.sDom s) →
    Option (FuelPoly × BShp (pqAuthPrimIface.smp.sTy s))
  | .bool, _ => some (FuelPoly.const 6, ())
  | .index N, _ => some (FuelPoly.const 6, some ⟨N, 0⟩)
  | .base _, _ => some (FuelPoly.const 6, (⟨0, 0⟩ : BLin))

/-- Cap on the query bit length: `≤ 12` tag-index bits + structural domain bits. -/
@[expose] def bcapQCk (g : pqAuthPrimIface.Tag) (sh : BShp (pqAuthPrimIface.dom g)) : Option BLin :=
  (bcapS _ sh).map fun b => ⟨b.c + 12, b.kq⟩

theorem bcapQCk_ok {w : ℕ} (hw0 : 0 < w) (L : ℕ) (g : pqAuthPrimIface.Tag)
    (sh : BShp (pqAuthPrimIface.dom g)) (b : BLin) (x : (pqAuthPrimIface.dom g).denote)
    (hb : bcapQCk g sh = some b) (hx : BShpOK L _ sh x) :
    (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length ≤ b.eval L := by
  rw [← (pqAuthPrimQuerySer hw0).bits_eq g x]
  simp only [bcapQCk, Option.map_eq_some_iff] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  show ((authPTagDomSer (w := w) regQ_ge_13 g).bits x).length ≤ _
  rcases g with p | p
  · have hp := ptagIdx_encode_len_le p
    have hf := flatBits_le (w := w) regQ_ge_13 L _ (ptagDom_flat p) [] sh a x ha hx
    show (BitCodec.encode (ptagIdx p) ++
      (flatSer (w := w) regQ_ge_13 _ (ptagDom_flat p) []).bits x).length ≤ _
    simp only [List.length_append, BLin.eval] at hf ⊢
    omega
  · have hp := fmTagIdx_encode_len_le p
    have hf := flatBits_le (w := w) regQ_ge_13 L _ (fmTagDom_flat p) [] sh a x ha hx
    show (BitCodec.encode (fmTagIdx p) ++
      (flatSer (w := w) regQ_ge_13 _ (fmTagDom_flat p) []).bits x).length ≤ _
    simp only [List.length_append, BLin.eval] at hf ⊢
    omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore
