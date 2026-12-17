/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-! # Phase glue code size (`CodeSizePhase`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizePhase

open _root_.MainSecurity (RAMInstr)
open Interface (numRegs regHp)
open CodeSizeCompile (SmallP)
open Phase (stStoreCode pairLoadCode serPreCode serPostCode finLoadCode)

theorem sp_stStore {N FB : Nat} (h : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (stStoreCode FB) := by
  simp only [stStoreCode]; sp_tac
theorem sp_pairLoad {N dst : Nat} (h : dst ≤ N) (h1 : 1 ≤ N) : SmallP N (pairLoadCode dst) := by
  simp only [pairLoadCode]; sp_tac
theorem sp_serPre {N : Nat} : SmallP N serPreCode := by simp only [serPreCode]; sp_tac
theorem sp_serPost {N w : Nat} (h : w ≤ N) : SmallP N (serPostCode w) := by
  simp only [serPostCode]; sp_tac
theorem sp_finLoad {N dst : Nat} (h : dst ≤ N) : SmallP N (finLoadCode dst) := by
  simp only [finLoadCode]; sp_tac
theorem sp_heapBase {N HB : Nat} (h : HB ≤ N) :
    SmallP N [(RAMInstr.const regHp HB : RAMInstr numRegs)] := by sp_tac

end Computational.Proofs.WordRAM.Compile.CodeSizePhase
