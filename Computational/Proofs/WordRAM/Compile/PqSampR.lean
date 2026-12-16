/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import

/-! # Macro-free PQ control-hole code on the re-sampled interface (`PqSampR`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqSampR

open OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Iface Samplers pqAtomicSig pqAtomicOps atomicSig AtomicBaseUnif)
open CompCompile (ExtCodeC)
open PqQueryTight (pqQueryTagCodeT)
open PqQueryInst (TagCode)
open ExtAssembleC (SampL concreteExtCodeC)
open UnifSampRand (unifSamplersR unifSampCodeR_L)
open UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicCaps atomicCaps_length_le)

/-- Re-implemented (word-by-word) PQ samplers (`reSampI` of `atomicBaseSamplers 0 Empty`). -/
abbrev pqSampR (w : Nat) (hw : 0 < w) : Samplers pqAtomicSig :=
  unifSamplersR AtomicBaseUnif.cost (atomicBaseRand 0 Empty w hw)

/-- `SampL C` for `atomicSampCodeR` at `64 ≤ w`, `47 ≤ C`. -/
theorem atomicSampCodeR_L64 {ℓ : Nat} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {C w : Nat} (hw : 64 ≤ w) (hC : 47 ≤ C)
    (hI : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampL C (atomicSampCodeR w (by omega) hI) :=
  unifSampCodeR_L _ (by omega)
    (fun b => by
      have := atomicCaps_length_le (w := w) (k := 8) (by omega) (by omega) b
      show 4 * (atomicCaps w b).length + 15 ≤ C; omega) hI

/-- Per-tag tight PQ control-hole `ExtCodeC`, macro-free sampler (twin of `pqECTg`). -/
@[expose] def pqECTgR {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (w : Nat)
    (hw : 0 < w) (hI : I.smp = pqSampR w hw) (tc : TagCode I.Tag) (Bg : I.Tag → Nat) :
    ExtCodeC pqAtomicOps I :=
  concreteExtCodeC (atomicSampCodeR w hw hI)
    (Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight w
      (fun g => pqQueryTagCodeT I w (Bg g) tc.enc g))

end Computational.Proofs.WordRAM.Compile.PqSampR
