// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` AArch64 architectural locations (`Arm64Loc`) with exploded `bool` flags.
//!
//! Zero `IsaFlags` aggregate: NZCV condition flags live as four independent `Ty::Bool`
//! locations (`FlagN`, `FlagZ`, `FlagC`, `FlagV`).

use crate::decode::Reg;
use serde::{Deserialize, Serialize};
use vdec_core::ir::{Ty, W};

/// Tracked AArch64 architectural state locations for ProofLib V4.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Arm64Loc {
    /// General-purpose 64-bit register `x0..x30`.
    X(u8),
    /// 128-bit FP/SIMD vector register `v0..v31`.
    V(u8),
    /// Stack pointer `sp`.
    Sp,
    /// Exploded PSTATE negative flag (`N : Bool`).
    FlagN,
    /// Exploded PSTATE zero flag (`Z : Bool`).
    FlagZ,
    /// Exploded PSTATE carry flag (`C : Bool`).
    FlagC,
    /// Exploded PSTATE overflow flag (`V : Bool`).
    FlagV,
}

impl Arm64Loc {
    pub const ALL_FLAGS: [Arm64Loc; 4] = [
        Arm64Loc::FlagN,
        Arm64Loc::FlagZ,
        Arm64Loc::FlagC,
        Arm64Loc::FlagV,
    ];

    pub const fn ty(self) -> Ty {
        match self {
            Arm64Loc::X(_) | Arm64Loc::Sp => Ty::Int(W::W64),
            Arm64Loc::V(_) => Ty::V128,
            Arm64Loc::FlagN | Arm64Loc::FlagZ | Arm64Loc::FlagC | Arm64Loc::FlagV => Ty::Bool,
        }
    }

    pub fn lean_name(self) -> String {
        match self {
            Arm64Loc::X(n) => format!("x{}", n),
            Arm64Loc::V(n) => format!("v{}", n),
            Arm64Loc::Sp => "sp".to_string(),
            Arm64Loc::FlagN => "flagN".to_string(),
            Arm64Loc::FlagZ => "flagZ".to_string(),
            Arm64Loc::FlagC => "flagC".to_string(),
            Arm64Loc::FlagV => "flagV".to_string(),
        }
    }

    /// Convert a decoded [`Reg`] to an [`Arm64Loc`], returning `None` for `Xzr`.
    pub const fn from_reg(r: Reg) -> Option<Self> {
        match r {
            Reg::Gpr(n) => Some(Arm64Loc::X(n)),
            Reg::Sp => Some(Arm64Loc::Sp),
            Reg::Xzr => None,
        }
    }

    /// All architectural locations tracked by V4 (x0..x30, v0..v31, sp, NZCV).
    pub fn all_tracked() -> Vec<Arm64Loc> {
        let mut out = Vec::with_capacity(68);
        for i in 0..=30 {
            out.push(Arm64Loc::X(i));
        }
        for i in 0..=31 {
            out.push(Arm64Loc::V(i));
        }
        out.push(Arm64Loc::Sp);
        out.extend_from_slice(&Self::ALL_FLAGS);
        out
    }

    /// Standard AAPCS64 callee-preserved locations (`x19..x29`, `v8..v15`, `sp`).
    pub fn aapcs64_preserved() -> Vec<Arm64Loc> {
        let mut out = Vec::with_capacity(20);
        for i in 19..=29 {
            out.push(Arm64Loc::X(i));
        }
        for i in 8..=15 {
            out.push(Arm64Loc::V(i));
        }
        out.push(Arm64Loc::Sp);
        out
    }
}
