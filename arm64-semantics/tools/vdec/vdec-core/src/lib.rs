// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` ISA-neutral verified decompiler core (`vdec-core`).
//!
//! Provides the shared, ISA-agnostic foundation for verified raising across target
//! architectures (zero target-ISA dependencies):
//!
//! - [`ir`]: ProofLib V4 Core IR (`W`, `MemW`, `Ty`, `Val`, exploded `bool` flags,
//!   fixed-polarity `adc`/`sbb`, total `CorePureOp`, `Op::Assert`, `Op::StoreExcl`,
//!   whitelisted `Op::Syscall`, pure-only table-driven `Op::IsaRaw` with `RawTiming`,
//!   and flat block-argument `V4Fn`).
//! - [`leak`]: Pluggable constant-time / effect-channel model (`LeakModel::Erased` vs.
//!   `LeakModel::Traced`, `LeakEvent`, and leakage-preservation checks).
//! - [`cfg`]: Control-flow graph, Cooper-Harvey-Kennedy dominators, natural loops,
//!   Hecht-Ullman reducibility, and automatic cutpoint selection.
//! - [`liveness`]: Generic backward location liveness (with first-class location kills)
//!   and canonical SSA block-argument construction.
//! - [`call_conv`]: Data-driven `CallConv` representation, priority-layered inference,
//!   and multi-SP-adjust prologue metadata.
//! - [`origins`]: Legible origin-hint analysis for shallow `OriginMem` framing and
//!   constant-time public-address offset checks.
//! - [`passes`]: Canonical `L2` raising passes (`ExplodedFlagCmpFusion`,
//!   `PartialRegInsertFold`, `RodataConstFold`, `AlgebraicSimplify`, CT-safe
//!   `DeadCodeElim` and `StoreCoalesce`) with certificate hint recording.
//! - [`sharding`]: Instruction-weighted balanced block sharding and balanced tree folding.
//! - [`isa`]: Target-ISA frontend traits (`IsaFrontend`, `InsnEffect`, `MachCfg`,
//!   `LowerCtx`) supporting multi-effect single-instruction splitting, exploded flags,
//!   and 1-block self-loop expansion, plus the generic `lift_with_frontend` driver.
//! - [`emit_v4`]: Frozen-contract Lean 4 emitters for Cert 1 (`L0+L1` sharded) and
//!   Cert 2 (`L2` composed + legible origin hints).

pub mod call_conv;
pub mod cfg;
pub mod emit_v4;
pub mod ir;
pub mod isa;
pub mod leak;
pub mod liveness;
pub mod origins;
pub mod passes;
pub mod sharding;
