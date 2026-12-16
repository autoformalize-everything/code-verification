/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns  -- proof-setup: allow-public-import

/-! # Static Phase Abbreviations & `compLen`/`compReq` Invariance (`PqCanonKiGdhPhase`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase

open _root_.MainSecurity (wordsFor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)

abbrev kiGdhFB (w n : Nat) : Nat := wordsFor w (keyIndNIO n) + 2
abbrev kiGdhHB (w n : Nat) : Nat := kiGdhFB w n + 3 + 2000000
abbrev kiGdhEC (w : Nat) (hw : 0 < w) := pqECNatAuthSigDdhG w hw (2 ^ 15)

theorem four_mul_two_pow_15 : 4 * 2 ^ 15 = keyIndAnsCap := by decide

export PqCanonSimHoles (compLen_pqECNatReSampG_eq compReq_pqECNatReSampG_eq
  compLen_pqECNatAuthSigDdhG_eq compReq_pqECNatAuthSigDdhG_eq)

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
