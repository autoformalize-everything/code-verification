/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.V4.Arm64RawSimd
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64CallConv
public import ProofLib.Arm64.V4.Arm64Syscall
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64RulesAlu
public import ProofLib.Arm64.V4.Arm64RulesFlags
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64RulesCtrl
public import ProofLib.Arm64.V4.Arm64RulesSimdStruct
public import ProofLib.Arm64.V4.Arm64RulesSimdMem
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64Cert1

/-!
# AArch64 ProofLib V4 Backend Umbrella (`ProofLib.Arm64.V4`)

- **Layer / Role**: AArch64 ProofLib V4 backend umbrella (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Exports**:
  - `ProofLib.Arm64.V4.Arm64Loc`: tracked AArch64 locations (`X0..X30`, `SP`, `V0..V31`,
    exploded `Bool` flags `FlagN`/`FlagZ`/`FlagC`/`FlagV`), static type map, and state projections.
  - `ProofLib.Arm64.V4.Arm64Raw`: pure-only `Arm64Raw` island table and `IsaIslandSpec` with
    `FEAT_DIT` `RawTiming` classification (`.ditSafe`, `.leakInputs`, `.varTime`) and
    `ditSafe_ctTrace?` soundness.
  - `ProofLib.Arm64.V4.Arm64CallConv`: data-driven `CallConv` / `CallConvTable` profiles
    (AAPCS64, `sret`, outline atomics, custom assembly kernels) and multi-SP-adjust
    `PrologueShape` scanning/validation.
  - `ProofLib.Arm64.V4.Arm64Syscall`: 5-part Linux AArch64 `SyscallContract` (`x8` nr,
    `x0..x5` args, `x0` ret, killed locs, `tpidr_el0` preservation).
  - `ProofLib.Arm64.V4.Arm64V4Arch`: concrete `ProofLib.V4.V4Arch AtomSep.SepProp` instance
    over `ExecAtEff`/`WpAtEff` and `ProofLib.Effects` in both `.erased` and `.traced` modes.
  - `ProofLib.Arm64.V4.Arm64L0Machine`: concrete `L0Machine` (`arm64L0Machine`),
    `IslandMachineBridge` (`arm64IslandMachineBridge`), dual-mode single-step WP bridges,
    and shared 16-condition-code evaluator (`arm64CondOps`).
  - `ProofLib.Arm64.V4.Arm64Rules{Alu,Flags,Mem,Ctrl}` & `ProofLib.Arm64.V4.Arm64Rules`:
    decidable AArch64 `L0 → L1` instruction/block lowering checkers and `BlockSimOk` proofs
    (ALU, shifts, bitfields, move-wide, `MUL`/`UDIV`/`SDIV`, exploded flags, `SBCS` carry-polarity
    bridge, branchless `CSEL`/`CCMP`, loads/stores, `LDP`/`STP`, `LDXR`/`STXR`, fused
    `ADRP`+`ADD` → `symAddr`, multi-SP prologues, `[sp + imm]` spill demotion, `MRS TPIDR_EL0`,
    pure `Arm64Raw` islands, `SVC #0` syscalls, branches, and `BL`/`BLR`/tail-call rules).
  - `ProofLib.Arm64.V4.Arm64Cert1`: concrete `L1BlockChecker` (`arm64L1BlockChecker`) and
    whole-function Cert 1 soundness theorems (`arm64_l0ToL1_sound_of_check_{fuel,acyclic}` and
    sharded `arm64_l0ToL1_sound_of_blocks_{fuel,acyclic}`) in both `.erased` and `.traced` modes.
-/
