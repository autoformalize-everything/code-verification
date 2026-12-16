/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper

import ProofLib.Pure.Bytes
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers

/-!
# Cell-Level V4 `.erased` Load/Store Helpers for `std::__tree` Machine Proofs

Provides zero-overhead `Shallow`-backed `ptsTo` cell stepping lemmas for 8-byte pointer cells
(`ptsTo addr .full (Arm64.leBytes64 v)`) and 1-byte color cells (`ptsTo addr .full [b]` /
`ptsToUninit addr 1`), shared across `RbTreeBalanceWp`, `RbTreeRemoveRotWp`,
`RbTreeRemoveFixupWp`, and `RbTreeRemoveWp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

section CellStepRules

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp}

/-- Load a 64-bit little-endian pointer directly from `ptsTo addr dq (Arm64.leBytes64 v) ∗ R`. -/
theorem wpOps_load_u64_le {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsTo addr dq (Arm64.leBytes64 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsTo addr dq (Arm64.leBytes64 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k :=
  wpOps_load_u64_cell hAddr hCont

/-- Load a single byte directly from `ptsTo addr dq [b] ∗ R`. -/
theorem wpOps_load_u8_byte {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {b : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsTo addr dq [b] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsTo addr dq [b] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  wpOps_load_u8_slice (idx := 0) (by simpa [BitVec.add_zero] using hAddr) (Nat.le_refl 1) rfl hCont

/-- Store a single byte into `ptsToUninit addr 1 ∗ R`. -/
theorem wpOps_store_u8_uninit_byte {addrVar valVar : VarId}
    {addr : BitVec 64} {v : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 v)
    (hCont : (ptsTo addr .full [v] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 1 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k :=
  wpOps_store_u8_uninit hAddr hVal hCont

/-- Overwrite a 64-bit `Arm64.leBytes64 old` cell in place with `Arm64.leBytes64 v`. -/
theorem wpOps_store_u64_le {addrVar valVar : VarId}
    {addr old v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsTo addr .full (Arm64.leBytes64 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full (Arm64.leBytes64 old) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_u64_full (AtomSep.Pure.leBytes64_length old) hAddr hVal hCont

/-- Overwrite a 1-byte `[old]` cell in place with `[v]`. -/
theorem wpOps_store_u8_byte {addrVar valVar : VarId}
    {addr : BitVec 64} {old v : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 v)
    (hCont : (ptsTo addr .full [v] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full [old] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k :=
  wpOps_store_u8_full rfl hAddr hVal hCont

/-- Enter a block `blkId` and reduce its ops/term directly from `hBlk : fn.blocks[blkId]? = some blk`. -/
theorem wpBlockTerm_step_eq {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_enter hBlk hBody

end CellStepRules

end VerifiedLibraries.Libcxx

end
