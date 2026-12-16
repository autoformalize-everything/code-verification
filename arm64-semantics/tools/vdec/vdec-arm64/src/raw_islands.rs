// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Pure-only `Arm64Raw` island table with `FEAT_DIT` `RawTiming` classification.
//!
//! Mirrors `ProofLib/Arm64/V4/Arm64Raw.lean`: every island entry is strictly pure (zero memory
//! access, zero control flow) and declares `(RawEffect, RawTiming, arg_tys, ret_tys)`:
//! - `RawTiming::DitSafe`: crypto (`aese`/`aesd`/`aesmc`/`aesimc`/`pmull64`/`sha256h`),
//!   constant-time integer SIMD (`cnt`), and high multiplies (`smulh`/`umulh`).
//! - `RawTiming::LeakInputs`: non-DIT integer SIMD (`sqadd` 16B).
//! - `RawTiming::VarTime`: floating-point divide/sqrt (`fdiv`/`fsqrt`), admissible under
//!   `LeakModel::Erased` and fail-closed under `LeakModel::Traced`.

use crate::loc::Arm64Loc;
use vdec_core::ir::{RawEffect, RawId, RawOpSpec, RawTiming, Ty, W};

/// Canonical `RawId` numbering (`0..11`) matching `ProofLib.Arm64.V4.Arm64RawId`.
#[repr(u32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arm64RawId {
    Aese = 0,
    Aesd = 1,
    Aesmc = 2,
    Aesimc = 3,
    Pmull64 = 4,
    Sha256h = 5,
    SimdCnt16B = 6,
    FdivF64 = 7,
    FsqrtF64 = 8,
    Smulh = 9,
    Umulh = 10,
    SimdSqadd16B = 11,
}

impl Arm64RawId {
    pub const fn id(self) -> RawId {
        self as RawId
    }
}

/// Complete pure-only `Arm64Raw` table matching `IsaIslandSpec.table`.
pub fn arm64_raw_island_table() -> Vec<RawOpSpec> {
    vec![
        RawOpSpec {
            id: Arm64RawId::Aese.id(),
            name: "arm64.aese".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Aesd.id(),
            name: "arm64.aesd".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Aesmc.id(),
            name: "arm64.aesmc".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Aesimc.id(),
            name: "arm64.aesimc".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Pmull64.id(),
            name: "arm64.pmull64".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Sha256h.id(),
            name: "arm64.sha256h".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::SimdCnt16B.id(),
            name: "arm64.cnt_16b".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::FdivF64.id(),
            name: "arm64.fdiv_f64".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::VarTime,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::FsqrtF64.id(),
            name: "arm64.fsqrt_f64".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::VarTime,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        RawOpSpec {
            id: Arm64RawId::Smulh.id(),
            name: "arm64.smulh".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::Int(W::W64), Ty::Int(W::W64)],
            ret_tys: vec![Ty::Int(W::W64)],
        },
        RawOpSpec {
            id: Arm64RawId::Umulh.id(),
            name: "arm64.umulh".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::Int(W::W64), Ty::Int(W::W64)],
            ret_tys: vec![Ty::Int(W::W64)],
        },
        RawOpSpec {
            id: Arm64RawId::SimdSqadd16B.id(),
            name: "arm64.sqadd_16b".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::LeakInputs,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
    ]
}

/// Classify a raw 32-bit AArch64 instruction word as a pure `Arm64Raw` island
/// `(raw_id, read_locs, write_locs)` matching `ProofLib.Arm64.V4.arm64RawClassify`.
pub fn classify_arm64_raw_word(w: u32) -> Option<(RawId, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    let rd = (w & 0x1f) as u8;
    let rn = ((w >> 5) & 0x1f) as u8;
    let rm = ((w >> 16) & 0x1f) as u8;

    // AESE Vd.16B, Vn.16B: 0x4e28_4800 (mask 0xffff_fc00)
    if (w & 0xffff_fc00) == 0x4e28_4800 {
        return Some((
            Arm64RawId::Aese.id(),
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // AESD Vd.16B, Vn.16B: 0x4e28_5800
    if (w & 0xffff_fc00) == 0x4e28_5800 {
        return Some((
            Arm64RawId::Aesd.id(),
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // AESMC Vd.16B, Vn.16B: 0x4e28_6800
    if (w & 0xffff_fc00) == 0x4e28_6800 {
        return Some((
            Arm64RawId::Aesmc.id(),
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // AESIMC Vd.16B, Vn.16B: 0x4e28_7800
    if (w & 0xffff_fc00) == 0x4e28_7800 {
        return Some((
            Arm64RawId::Aesimc.id(),
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // PMULL Vd.1Q, Vn.1D, Vm.1D (Q=0, size=11): 0x0ee0_e000 (mask 0xffe0_fc00)
    if (w & 0xffe0_fc00) == 0x0ee0_e000 {
        return Some((
            Arm64RawId::Pmull64.id(),
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // SHA256H Qd, Qn, Vm.4S (opcode=4): 0x5e00_4000 (mask 0xffe0_fc00)
    if (w & 0xffe0_fc00) == 0x5e00_4000 {
        return Some((
            Arm64RawId::Sha256h.id(),
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // CNT Vd.16B, Vn.16B (Q=1, U=0, size=00, opcode=00101): 0x4e20_5800 (mask 0xffff_fc00)
    if (w & 0xffff_fc00) == 0x4e20_5800 {
        return Some((
            Arm64RawId::SimdCnt16B.id(),
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // SQADD Vd.16B, Vn.16B, Vm.16B (Q=1, U=0, size=00, opcode=00001): 0x4e20_0c00 (mask 0xffe0_fc00)
    if (w & 0xffe0_fc00) == 0x4e20_0c00 {
        return Some((
            Arm64RawId::SimdSqadd16B.id(),
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // FDIV Dd, Dn, Dm: 0x1e60_1800 (mask 0xffe0_fc00)
    if (w & 0xffe0_fc00) == 0x1e60_1800 {
        return Some((
            Arm64RawId::FdivF64.id(),
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // FSQRT Dd, Dn: 0x1e61_c000 (mask 0xffff_fc00)
    if (w & 0xffff_fc00) == 0x1e61_c000 {
        return Some((
            Arm64RawId::FsqrtF64.id(),
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    None
}

// ============================================================================
// Parameterized pure AArch64 scalar-bitcast & AdvSIMD RawId families
// (mirroring `ProofLib/Arm64/V4/Arm64RawSimd.lean`, strictly disjoint from 0..11)
// ============================================================================

/// Scalar-to-V128 bitcast `RawId`s (`0x100..=0x103`, `PureDet`, `DitSafe`).
pub const RAW_ID_V128_FROM_U8: RawId = 0x100;
pub const RAW_ID_V128_FROM_U16: RawId = 0x101;
pub const RAW_ID_V128_FROM_U32: RawId = 0x102;
pub const RAW_ID_V128_FROM_U64: RawId = 0x103;

/// V128-to-scalar bitcast `RawId`s (`0x104..=0x107`, `PureDet`, `DitSafe`).
pub const RAW_ID_V128_TO_U8: RawId = 0x104;
pub const RAW_ID_V128_TO_U16: RawId = 0x105;
pub const RAW_ID_V128_TO_U32: RawId = 0x106;
pub const RAW_ID_V128_TO_U64: RawId = 0x107;

/// Bitwise GPR <-> V-reg `FmovGprVec` `RawId`s (`0x110..=0x115`, `PureDet`, `VarTime`).
pub const RAW_ID_FMOV_W_S: RawId = 0x110;
pub const RAW_ID_FMOV_X_D: RawId = 0x111;
pub const RAW_ID_FMOV_X_D1: RawId = 0x112;
pub const RAW_ID_FMOV_S_W: RawId = 0x113;
pub const RAW_ID_FMOV_D_X: RawId = 0x114;
pub const RAW_ID_FMOV_D1_X: RawId = 0x115;
/// Scalar FP register-to-register `FMOV Sd, Sn` / `FMOV Dd, Dn` (`0x116..=0x117`, `PureDet`, `VarTime`).
pub const RAW_ID_FMOV_S_S: RawId = 0x116;
pub const RAW_ID_FMOV_D_D: RawId = 0x117;
/// Low-64-bit `D8..D15` preservation op across `.call26` calls (`0x118`, `PureUndef`, `DitSafe`).
pub const RAW_ID_PRESERVE_LOW64: RawId = 0x118;

/// Scalar IEEE-754 FP arithmetic, conversion, rounding, and compare `RawId`s (`PureDet`, `VarTime`),
/// mirroring `ProofLib/Arm64/V4/Arm64RawSimd.lean`.
pub const RAW_ID_FNEG_F64: RawId = 0x119;
pub const RAW_ID_UCVTF_F32_U32: RawId = 0x11c;
pub const RAW_ID_UCVTF_F32_U64: RawId = 0x11d;
pub const RAW_ID_UCVTF_F64_U32: RawId = 0x11e;
pub const RAW_ID_UCVTF_F64_U64: RawId = 0x11f;
pub const RAW_ID_FMUL_F32: RawId = 0x120;
pub const RAW_ID_FMUL_F64: RawId = 0x121;
pub const RAW_ID_FNEG_F32: RawId = 0x122;
pub const RAW_ID_FADD_F64: RawId = 0x123;
pub const RAW_ID_FSUB_F64: RawId = 0x124;
pub const RAW_ID_SCVTF_F64_S32: RawId = 0x125;
pub const RAW_ID_SCVTF_F64_S64: RawId = 0x126;
pub const RAW_ID_FMOV_ZERO: RawId = 0x127;
pub const RAW_ID_FMOV_D1_ZERO: RawId = 0x128;
pub const RAW_ID_FABS_F32: RawId = 0x129;
pub const RAW_ID_FABS_F64: RawId = 0x12a;
pub const RAW_ID_FSQRT_F32: RawId = 0x12b;
pub const RAW_ID_FCVT_F64_F32: RawId = 0x12c;
pub const RAW_ID_FCVT_F32_F64: RawId = 0x12d;
pub const RAW_ID_SCVTF_F32_S32: RawId = 0x12e;
pub const RAW_ID_SCVTF_F32_S64: RawId = 0x12f;
pub const RAW_ID_FCVT_INT_F64_BASE: RawId = 0x140;
pub const RAW_ID_FRINT_F64_BASE: RawId = 0x150;
pub const RAW_ID_FCMP_F64_BASE: RawId = 0x158;
pub const RAW_ID_FP2_OP_BASE: RawId = 0x160;
pub const RAW_ID_FP3_OP_BASE: RawId = 0x180;
pub const RAW_ID_FCVTA_BASE: RawId = 0x188;
pub const RAW_ID_FCVT_INT_F32_BASE: RawId = 0x190;
pub const RAW_ID_FRINT_F32_BASE: RawId = 0x1a0;
pub const RAW_ID_FCMP_F32_BASE: RawId = 0x1a8;
pub const RAW_ID_FABD_F32: RawId = 0x1ac;
pub const RAW_ID_FABD_F64: RawId = 0x1ad;
pub const RAW_ID_SIMD_INT_TO_FP_SCALAR_BASE: RawId = 0x1b0;
pub const RAW_ID_SIMD_FP_TO_INT_SCALAR_BASE: RawId = 0x1b4;
pub const RAW_ID_FP_FIXED_TO_F64_BASE: RawId = 0xc00;
pub const RAW_ID_FCVTZ_FIXED_F64_BASE: RawId = 0xd00;
pub const RAW_ID_FMOV_IMM_BASE: RawId = 0xe00;
pub const RAW_ID_FP_FIXED_TO_F32_BASE: RawId = 0x1800;
pub const RAW_ID_FCVTZ_FIXED_F32_BASE: RawId = 0x1900;
pub const RAW_ID_FCCMP_BASE: RawId = 0x2000;

/// `LD1R` scalar-to-vector lane replication `RawId`s (`0x130..=0x137`, `PureDet`, `DitSafe`).
pub const RAW_ID_SIMD_REPLICATE_BASE: RawId = 0x130;

/// Base tags for parameterized AdvSIMD `RawId` families (pairwise bit-disjoint).
pub const RAW_ID_SIMD_THREE_SAME_BASE: RawId = 0x200;
pub const RAW_ID_SIMD_TWO_REG_MISC_BASE: RawId = 0x400;
pub const RAW_ID_SIMD_ACROSS_LANES_BASE: RawId = 0x600;
pub const RAW_ID_SIMD_PERMUTE_BASE: RawId = 0x800;
pub const RAW_ID_SIMD_EXT_BASE: RawId = 0x840;
pub const RAW_ID_SIMD_ADDP_SCALAR: RawId = 0x860;
pub const RAW_ID_SIMD_TBL_BASE: RawId = 0x880;
pub const RAW_ID_SIMD_DUP_SCALAR_BASE: RawId = 0x8a0;
pub const RAW_ID_CRYPTO_SHA2_REG_BASE: RawId = 0x8c0;
pub const RAW_ID_CRYPTO_SHA3_REG_BASE: RawId = 0x8e0;
pub const RAW_ID_CRYPTO_SHA512_REG2: RawId = 0x8e8;
pub const RAW_ID_CRYPTO_SHA512_REG3_BASE: RawId = 0x8ec;
pub const RAW_ID_SIMD_THREE_DIFF_BASE: RawId = 0x900;
pub const RAW_ID_SIMD_LANE_INSERT_BASE: RawId = 0xa00;
pub const RAW_ID_SIMD_LANE_EXTRACT_BASE: RawId = 0xa40;
pub const RAW_ID_SIMD_DEINTERLEAVE_BASE: RawId = 0xb00;
pub const RAW_ID_SIMD_INTERLEAVE_BASE: RawId = 0xb80;
pub const RAW_ID_SIMD_INS_DUP_BASE: RawId = 0x1000;
/// Bit 14 tag (`0x4000..=0x7fff`) so all 14 payload bits `(q:1, op:1, immh:4, immb:3, opcode:5)`
/// are strictly non-overlapping.
pub const RAW_ID_SIMD_IMM_SHIFT_BASE: RawId = 0x4000;
/// Bit 15 tag (`0x8000..=0xbfff`) for AdvSIMD read-modify-write modified-immediate (`ORR`/`BIC`).
pub const RAW_ID_SIMD_MOD_IMM_RMW_BASE: RawId = 0x8000;

/// Zero-extending scalar-to-`V128` bitcast spec (`0x100..=0x103`) for scalar SIMD loads.
pub fn v128_from_scalar_spec(w: W) -> RawOpSpec {
    let (id, name) = match w {
        W::W8 => (RAW_ID_V128_FROM_U8, "arm64.v128_from_u8"),
        W::W16 => (RAW_ID_V128_FROM_U16, "arm64.v128_from_u16"),
        W::W32 => (RAW_ID_V128_FROM_U32, "arm64.v128_from_u32"),
        W::W64 => (RAW_ID_V128_FROM_U64, "arm64.v128_from_u64"),
    };
    RawOpSpec {
        id,
        name: name.to_string(),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::Int(w)],
        ret_tys: vec![Ty::V128],
    }
}

/// Low-bits `V128`-to-scalar bitcast spec (`0x104..=0x107`) for scalar SIMD stores.
pub fn v128_to_scalar_spec(w: W) -> RawOpSpec {
    let (id, name) = match w {
        W::W8 => (RAW_ID_V128_TO_U8, "arm64.v128_to_u8"),
        W::W16 => (RAW_ID_V128_TO_U16, "arm64.v128_to_u16"),
        W::W32 => (RAW_ID_V128_TO_U32, "arm64.v128_to_u32"),
        W::W64 => (RAW_ID_V128_TO_U64, "arm64.v128_to_u64"),
    };
    RawOpSpec {
        id,
        name: name.to_string(),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::V128],
        ret_tys: vec![Ty::Int(w)],
    }
}

/// Bitwise GPR <-> V-reg `FmovGprVec` (`opcode ∈ {6, 7}`, only when the GPR operand `< 31`).
pub fn fmov_gpr_vec_spec(
    sf: bool,
    ftype: u8,
    rmode: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    match (opcode, sf, ftype, rmode) {
        (6, false, 0, 0) if rd < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_W_S,
                name: "arm64.fmov_w_s".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::Int(W::W64)],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::X(rd)],
        )),
        (6, true, 1, 0) if rd < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_X_D,
                name: "arm64.fmov_x_d".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::Int(W::W64)],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::X(rd)],
        )),
        (6, true, 2, 1) if rd < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_X_D1,
                name: "arm64.fmov_x_d1".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::Int(W::W64)],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::X(rd)],
        )),
        (7, false, 0, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_S_W,
                name: "arm64.fmov_s_w".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (7, true, 1, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_D_X,
                name: "arm64.fmov_d_x".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (7, true, 2, 1) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_D1_X,
                name: "arm64.fmov_d1_x".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128, Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rd), Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (7, false, 0, 0) | (7, true, 1, 0) if rn == 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_ZERO,
                name: "arm64.fmov_zero".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![],
                ret_tys: vec![Ty::V128],
            },
            vec![],
            vec![Arm64Loc::V(rd)],
        )),
        (7, true, 2, 1) if rn == 31 => Some((
            RawOpSpec {
                id: RAW_ID_FMOV_D1_ZERO,
                name: "arm64.fmov_d1_zero".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rd)],
            vec![Arm64Loc::V(rd)],
        )),
        (3, false, 0, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_UCVTF_F32_U32,
                name: "arm64.ucvtf_f32_u32".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (3, true, 0, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_UCVTF_F32_U64,
                name: "arm64.ucvtf_f32_u64".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (3, false, 1, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_UCVTF_F64_U32,
                name: "arm64.ucvtf_f64_u32".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (3, true, 1, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_UCVTF_F64_U64,
                name: "arm64.ucvtf_f64_u64".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (2, false, 0, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_SCVTF_F32_S32,
                name: "arm64.scvtf_f32_s32".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (2, true, 0, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_SCVTF_F32_S64,
                name: "arm64.scvtf_f32_s64".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (2, false, 1, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_SCVTF_F64_S32,
                name: "arm64.scvtf_f64_s32".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (2, true, 1, 0) if rn < 31 => Some((
            RawOpSpec {
                id: RAW_ID_SCVTF_F64_S64,
                name: "arm64.scvtf_f64_s64".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        )),
        (0 | 1, _, 0 | 1, _) if rd < 31 => {
            let unsigned = opcode == 1;
            let is_f64 = ftype == 1;
            let rm_tag = match rmode & 3 {
                0 => "n",
                1 => "p",
                2 => "m",
                _ => "z",
            };
            let sign_tag = if unsigned { "u" } else { "s" };
            let w_tag = if sf { "64" } else { "32" };
            let f_tag = if is_f64 { "f64" } else { "f32" };
            let base = if is_f64 {
                RAW_ID_FCVT_INT_F64_BASE
            } else {
                RAW_ID_FCVT_INT_F32_BASE
            };
            let id = base
                | ((sf as u32) << 3)
                | ((unsigned as u32) << 2)
                | ((rmode & 3) as u32);
            Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.fcvt{rm_tag}{sign_tag}_{w_tag}_{f_tag}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![Ty::V128],
                    ret_tys: vec![Ty::Int(W::W64)],
                },
                vec![Arm64Loc::V(rn)],
                vec![Arm64Loc::X(rd)],
            ))
        }
        (4 | 5, _, 0 | 1, 0) if rd < 31 => {
            let unsigned = opcode == 5;
            let is_f64 = ftype == 1;
            let sign_tag = if unsigned { "u" } else { "s" };
            let w_tag = if sf { "64" } else { "32" };
            let f_tag = if is_f64 { "f64" } else { "f32" };
            let id = RAW_ID_FCVTA_BASE
                | ((is_f64 as u32) << 2)
                | ((sf as u32) << 1)
                | (unsigned as u32);
            Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.fcvta{sign_tag}_{w_tag}_{f_tag}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![Ty::V128],
                    ret_tys: vec![Ty::Int(W::W64)],
                },
                vec![Arm64Loc::V(rn)],
                vec![Arm64Loc::X(rd)],
            ))
        }
        _ => None,
    }
}

/// Classify a 32-bit scalar IEEE-754 FP instruction word (excluding `fmov` reg-reg handled by
/// `FmovReg`, `fdiv`/`fsqrt` handled by `classify_arm64_raw_word`, and `FmovGprVec` handled by
/// `fmov_gpr_vec_spec`) into a dynamic `.varTime` `RawOpSpec` matching `Arm64RawSimd`.
pub fn classify_arm64_fp_word(w: u32) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    let rd = (w & 0x1f) as u8;
    let rn = ((w >> 5) & 0x1f) as u8;
    let rm = ((w >> 16) & 0x1f) as u8;

    // 42. `fpDataProc1`: `00011110:ftype:1:opcode:10000:Rn:Rd`
    if (w & 0xff20_7c00) == 0x1e20_4000 {
        let ftype = ((w >> 22) & 0x3) as u8;
        let opcode = ((w >> 15) & 0x3f) as u8;
        let single_op = match (opcode, ftype) {
            (0b000001, 0) => Some((RAW_ID_FABS_F32, "arm64.fabs_f32".to_string())),
            (0b000001, 1) => Some((RAW_ID_FABS_F64, "arm64.fabs_f64".to_string())),
            (0b000010, 0) => Some((RAW_ID_FNEG_F32, "arm64.fneg_f32".to_string())),
            (0b000010, 1) => Some((RAW_ID_FNEG_F64, "arm64.fneg_f64".to_string())),
            (0b000011, 0) => Some((RAW_ID_FSQRT_F32, "arm64.fsqrt_f32".to_string())),
            (0b000101, 0) => Some((RAW_ID_FCVT_F64_F32, "arm64.fcvt_f64_f32".to_string())),
            (0b000100, 1) => Some((RAW_ID_FCVT_F32_F64, "arm64.fcvt_f32_f64".to_string())),
            (opc, 0 | 1) if (opc >> 3) == 1 && (opc & 7) != 5 => {
                let opc3 = opc & 7;
                let suffix = match opc3 {
                    0 => "n",
                    1 => "p",
                    2 => "m",
                    3 => "z",
                    4 => "a",
                    6 => "x",
                    _ => "i",
                };
                let (base, f_tag) = if ftype == 0 {
                    (RAW_ID_FRINT_F32_BASE, "f32")
                } else {
                    (RAW_ID_FRINT_F64_BASE, "f64")
                };
                Some((base | (opc3 as u32), format!("arm64.frint{suffix}_{f_tag}")))
            }
            _ => None,
        };
        if let Some((id, name)) = single_op {
            return Some((
                RawOpSpec {
                    id,
                    name,
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![Ty::V128],
                    ret_tys: vec![Ty::V128],
                },
                vec![Arm64Loc::V(rn)],
                vec![Arm64Loc::V(rd)],
            ));
        }
        return None;
    }

    // 43. `fpDataProc2`: `00011110:ftype:1:Rm:opcode:10:Rn:Rd`
    if (w & 0xff20_0c00) == 0x1e20_0800 {
        let ftype = ((w >> 22) & 0x3) as u8;
        let opcode = ((w >> 12) & 0xf) as u8;
        let (id, name) = match (ftype, opcode) {
            (0, 0) => (RAW_ID_FMUL_F32, "arm64.fmul_f32".to_string()),
            (1, 0) => (RAW_ID_FMUL_F64, "arm64.fmul_f64".to_string()),
            (1, 1) => return None, // legacy ID 7 (`fdivF64`)
            (1, 2) => (RAW_ID_FADD_F64, "arm64.fadd_f64".to_string()),
            (1, 3) => (RAW_ID_FSUB_F64, "arm64.fsub_f64".to_string()),
            (0 | 1, opc) if opc <= 8 => {
                let mnem = match opc {
                    1 => "fdiv",
                    2 => "fadd",
                    3 => "fsub",
                    4 => "fmax",
                    5 => "fmin",
                    6 => "fmaxnm",
                    7 => "fminnm",
                    8 => "fnmul",
                    _ => return None,
                };
                let f_tag = if ftype == 1 { "f64" } else { "f32" };
                let id = RAW_ID_FP2_OP_BASE | ((ftype as u32) << 4) | (opc as u32);
                (id, format!("arm64.{mnem}_{f_tag}"))
            }
            _ => return None,
        };
        return Some((
            RawOpSpec {
                id,
                name,
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }

    // 44. `fpCompare`: `00011110:ftype:1:Rm:op:1000:Rn:opcode2`
    if (w & 0xff20_3c00) == 0x1e20_2000 {
        let ftype = ((w >> 22) & 0x3) as u8;
        let op = ((w >> 14) & 0x3) as u8;
        let opcode2 = rd;
        if (ftype == 0 || ftype == 1)
            && op == 0
            && matches!(opcode2, 0b00000 | 0b01000 | 0b10000 | 0b11000)
        {
            let with_zero = ((opcode2 >> 3) & 1) != 0;
            let signal_nan = ((opcode2 >> 4) & 1) != 0;
            let (base, f_tag) = if ftype == 0 {
                (RAW_ID_FCMP_F32_BASE, "f32")
            } else {
                (RAW_ID_FCMP_F64_BASE, "f64")
            };
            let id = base | ((with_zero as u32) << 1) | (signal_nan as u32);
            let stem = match (with_zero, signal_nan) {
                (false, false) => "fcmp",
                (false, true) => "fcmpe",
                (true, false) => "fcmp_zero",
                (true, true) => "fcmpe_zero",
            };
            let (arg_tys, reads) = if with_zero {
                (vec![Ty::V128], vec![Arm64Loc::V(rn)])
            } else {
                (
                    vec![Ty::V128, Ty::V128],
                    vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
                )
            };
            return Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.{stem}_{f_tag}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys,
                    ret_tys: vec![Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool],
                },
                reads,
                Arm64Loc::ALL_FLAGS.to_vec(),
            ));
        }
        return None;
    }

    // 45. `fpImm`: `00011110:ftype:1:imm8:100:00000:Rd`
    if (w & 0xff20_1fe0) == 0x1e20_1000 {
        let ftype = ((w >> 22) & 0x3) as u8;
        if ftype == 0 || ftype == 1 {
            let imm8 = ((w >> 13) & 0xff) as u8;
            let f_tag = if ftype == 1 { "f64" } else { "f32" };
            let id = RAW_ID_FMOV_IMM_BASE | ((ftype as u32) << 8) | (imm8 as u32);
            return Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.fmov_imm_{f_tag}_{imm8:02x}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![],
                    ret_tys: vec![Ty::V128],
                },
                vec![],
                vec![Arm64Loc::V(rd)],
            ));
        }
        return None;
    }

    // 46. `fpCondCompare`: `00011110:ftype:1:Rm:cond:01:Rn:op:nzcv`
    if (w & 0xff20_0c00) == 0x1e20_0400 {
        let ftype = ((w >> 22) & 0x3) as u8;
        if ftype == 0 || ftype == 1 {
            let cond = ((w >> 12) & 0xf) as u8;
            let op = ((w >> 4) & 1) != 0;
            let nzcv = (w & 0xf) as u8;
            let mnem = if op { "fccmpe" } else { "fccmp" };
            let f_tag = if ftype == 1 { "f64" } else { "f32" };
            let id = RAW_ID_FCCMP_BASE
                | ((ftype as u32) << 9)
                | ((cond as u32) << 5)
                | ((op as u32) << 4)
                | (nzcv as u32);
            return Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.{mnem}_{f_tag}_c{cond}_z{nzcv}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![Ty::V128, Ty::V128, Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool],
                    ret_tys: vec![Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool],
                },
                vec![
                    Arm64Loc::V(rn),
                    Arm64Loc::V(rm),
                    Arm64Loc::FlagN,
                    Arm64Loc::FlagZ,
                    Arm64Loc::FlagC,
                    Arm64Loc::FlagV,
                ],
                Arm64Loc::ALL_FLAGS.to_vec(),
            ));
        }
        return None;
    }

    // 48. `fpDataProc3`: `00011111:ftype:o1:Rm:o0:Ra:Rn:Rd`
    if (w & 0xff00_0000) == 0x1f00_0000 {
        let ftype = ((w >> 22) & 0x3) as u8;
        if ftype == 0 || ftype == 1 {
            let o1 = ((w >> 21) & 1) != 0;
            let o0 = ((w >> 15) & 1) != 0;
            let ra = ((w >> 10) & 0x1f) as u8;
            let mnem = match (o1, o0) {
                (false, false) => "fmadd",
                (false, true) => "fmsub",
                (true, false) => "fnmadd",
                (true, true) => "fnmsub",
            };
            let f_tag = if ftype == 1 { "f64" } else { "f32" };
            let id = RAW_ID_FP3_OP_BASE
                | ((ftype as u32) << 2)
                | ((o1 as u32) << 1)
                | (o0 as u32);
            return Some((
                RawOpSpec {
                    id,
                    name: format!("arm64.{mnem}_{f_tag}"),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::VarTime,
                    arg_tys: vec![Ty::V128, Ty::V128, Ty::V128],
                    ret_tys: vec![Ty::V128],
                },
                vec![Arm64Loc::V(rn), Arm64Loc::V(rm), Arm64Loc::V(ra)],
                vec![Arm64Loc::V(rd)],
            ));
        }
        return None;
    }

    // 49. `fpFixedConv`: `sf:0011110:ftype:0:rmode:opcode:scale:Rn:Rd`
    if (w & 0x7f20_0000) == 0x1e00_0000 {
        let sf = ((w >> 31) & 1) != 0;
        let ftype = ((w >> 22) & 0x3) as u8;
        let rmode = ((w >> 19) & 0x3) as u8;
        let opcode = ((w >> 16) & 0x7) as u8;
        let scale = ((w >> 10) & 0x3f) as u8;
        if (ftype == 0 || ftype == 1) && (sf || scale >= 32) {
            let fbits = 64 - scale;
            let f_tag = if ftype == 1 { "f64" } else { "f32" };
            if rmode == 0 && (opcode == 2 || opcode == 3) && rn < 31 {
                let unsigned = opcode == 3;
                let base = if ftype == 1 {
                    RAW_ID_FP_FIXED_TO_F64_BASE
                } else {
                    RAW_ID_FP_FIXED_TO_F32_BASE
                };
                let id = base
                    | ((sf as u32) << 7)
                    | ((unsigned as u32) << 6)
                    | (scale as u32);
                let mnem = if unsigned { "ucvtf" } else { "scvtf" };
                let w_tag = if sf { "64" } else { "32" };
                return Some((
                    RawOpSpec {
                        id,
                        name: format!("arm64.{mnem}_fixed_{f_tag}_{w_tag}_f{fbits}"),
                        effect: RawEffect::PureDet,
                        timing: RawTiming::VarTime,
                        arg_tys: vec![Ty::Int(W::W64)],
                        ret_tys: vec![Ty::V128],
                    },
                    vec![Arm64Loc::X(rn)],
                    vec![Arm64Loc::V(rd)],
                ));
            }
            if rmode == 3 && (opcode == 0 || opcode == 1) && rd < 31 {
                let unsigned = opcode == 1;
                let base = if ftype == 1 {
                    RAW_ID_FCVTZ_FIXED_F64_BASE
                } else {
                    RAW_ID_FCVTZ_FIXED_F32_BASE
                };
                let id = base
                    | ((sf as u32) << 7)
                    | ((unsigned as u32) << 6)
                    | (scale as u32);
                let mnem = if unsigned { "fcvtzu" } else { "fcvtzs" };
                let w_tag = if sf { "64" } else { "32" };
                return Some((
                    RawOpSpec {
                        id,
                        name: format!("arm64.{mnem}_fixed_{w_tag}_{f_tag}_f{fbits}"),
                        effect: RawEffect::PureDet,
                        timing: RawTiming::VarTime,
                        arg_tys: vec![Ty::V128],
                        ret_tys: vec![Ty::Int(W::W64)],
                    },
                    vec![Arm64Loc::V(rn)],
                    vec![Arm64Loc::X(rd)],
                ));
            }
        }
        return None;
    }

    // 35f. `simdFabdScalar`: `01111110:1:sz:1:Rm:110101:Rn:Rd`
    if (w & 0xffa0_fc00) == 0x7ea0_d400 {
        let is64 = ((w >> 22) & 1) != 0;
        let (id, name) = if is64 {
            (RAW_ID_FABD_F64, "arm64.fabd_f64")
        } else {
            (RAW_ID_FABD_F32, "arm64.fabd_f32")
        };
        return Some((
            RawOpSpec {
                id,
                name: name.to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
            vec![Arm64Loc::V(rd)],
        ));
    }

    // 35g. `simdIntToFpScalar`: `01:U:11110:0:sz:10000:11101:10:Rn:Rd`
    if (w & 0xdfbf_fc00) == 0x5e21_d800 {
        let unsigned = ((w >> 29) & 1) != 0;
        let is64 = ((w >> 22) & 1) != 0;
        let id = RAW_ID_SIMD_INT_TO_FP_SCALAR_BASE | ((unsigned as u32) << 1) | (is64 as u32);
        let mnem = if unsigned { "ucvtf" } else { "scvtf" };
        let f_tag = if is64 { "f64" } else { "f32" };
        return Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_{mnem}_scalar_{f_tag}"),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }

    // 35h. `simdFpToIntScalar`: `01:U:11110:1:sz:10000:11011:10:Rn:Rd`
    if (w & 0xdfbf_fc00) == 0x5ea1_b800 {
        let unsigned = ((w >> 29) & 1) != 0;
        let is64 = ((w >> 22) & 1) != 0;
        let id = RAW_ID_SIMD_FP_TO_INT_SCALAR_BASE | ((unsigned as u32) << 1) | (is64 as u32);
        let mnem = if unsigned { "fcvtzu" } else { "fcvtzs" };
        let f_tag = if is64 { "f64" } else { "f32" };
        return Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_{mnem}_scalar_{f_tag}"),
                effect: RawEffect::PureDet,
                timing: RawTiming::VarTime,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }

    None
}

/// Parameterized `SimdThreeSame` `RawId` (`0x200..=0x3ff`).
pub const fn simd_three_same_raw_id(q: bool, u: bool, size: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_THREE_SAME_BASE
        | ((q as u32) << 8)
        | ((u as u32) << 7)
        | (((size & 0x3) as u32) << 5)
        | ((opcode & 0x1f) as u32)
}

/// Non-faulting `SimdThreeSame` island spec (excludes `SimdSqadd16B` ID 11).
pub fn simd_three_same_spec(
    q: bool,
    u: bool,
    size: u8,
    rm: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    // Do not shadow canonical `SimdSqadd16B` (`RawId = 11`).
    if q && !u && size == 0 && opcode == 1 {
        return None;
    }
    let admitted = match opcode {
        3 => true,
        5 => u && size < 3,
        6 | 7 | 8 | 16 | 17 => !(size == 3 && !q),
        12 | 13 => size < 3,
        18 | 20 | 21 => size < 3,
        19 => (!u && size < 3) || (u && size == 0),
        22 => size == 1 || size == 2,
        23 => !u && !(size == 3 && !q),
        _ => false,
    };
    if !admitted {
        return None;
    }
    let timing = if !(opcode == 1
        || (opcode == 2 && size != 3)
        || opcode == 5
        || opcode == 9
        || opcode == 11)
    {
        RawTiming::DitSafe
    } else {
        RawTiming::LeakInputs
    };
    let is_three_arg_rd_first = (opcode == 3 && u && size >= 1) || opcode == 18;
    let is_leak_inputs_three_arg = opcode == 5;
    let (arg_tys, reads) = if is_three_arg_rd_first {
        (
            vec![Ty::V128, Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
        )
    } else if is_leak_inputs_three_arg {
        (
            vec![Ty::V128, Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm), Arm64Loc::V(rd)],
        )
    } else {
        (
            vec![Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
        )
    };
    let id = simd_three_same_raw_id(q, u, size, opcode);
    let name = format!(
        "arm64.simd3s_op{opcode}_q{}_u{}_s{size}",
        q as u8, u as u8
    );
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing,
            arg_tys,
            ret_tys: vec![Ty::V128],
        },
        reads,
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdTwoRegMisc` `RawId` (`0x400..=0x5ff`).
pub const fn simd_two_reg_misc_raw_id(q: bool, u: bool, size: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_TWO_REG_MISC_BASE
        | ((q as u32) << 8)
        | ((u as u32) << 7)
        | (((size & 0x3) as u32) << 5)
        | ((opcode & 0x1f) as u32)
}

/// Non-faulting `SimdTwoRegMisc` island spec (excludes `SimdCnt16B` ID 6).
pub fn simd_two_reg_misc_spec(
    q: bool,
    u: bool,
    size: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    // Do not shadow canonical `SimdCnt16B` (`RawId = 6`).
    if q && !u && size == 0 && opcode == 5 {
        return None;
    }
    let admitted = match opcode {
        0 => (!u && size < 3) || (u && size < 2),
        1 => !u && size == 0,
        5 => size == 0 && ((!q && !u) || u),
        8 | 9 | 11 => !(size == 3 && !q),
        10 => !u && !(size == 3 && !q),
        15 => (size & 2) != 0 && !(size == 3 && !q),
        18 => !u && size < 3,
        _ => false,
    };
    if !admitted {
        return None;
    }
    let timing = if opcode == 15 && (size & 2) != 0 {
        RawTiming::VarTime
    } else {
        RawTiming::DitSafe
    };
    let reads_rd = q && opcode == 18;
    let id = simd_two_reg_misc_raw_id(q, u, size, opcode);
    let name = format!(
        "arm64.simd2m_op{opcode}_q{}_u{}_s{size}",
        q as u8, u as u8
    );
    let (arg_tys, reads) = if reads_rd {
        (
            vec![Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
        )
    } else {
        (vec![Ty::V128], vec![Arm64Loc::V(rn)])
    };
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing,
            arg_tys,
            ret_tys: vec![Ty::V128],
        },
        reads,
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdAcrossLanes` `RawId` (`0x600..=0x7ff`).
pub const fn simd_across_lanes_raw_id(q: bool, u: bool, size: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_ACROSS_LANES_BASE
        | ((q as u32) << 8)
        | ((u as u32) << 7)
        | (((size & 0x3) as u32) << 5)
        | ((opcode & 0x1f) as u32)
}

/// Non-faulting `SimdAcrossLanes` island spec (`SADDLV/UADDLV`, `SMAXV/UMAXV`, `SMINV/UMINV`, `ADDV`).
pub fn simd_across_lanes_spec(
    q: bool,
    u: bool,
    size: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if size >= 3 || (size == 2 && !q) {
        return None;
    }
    let admitted = matches!(opcode, 3 | 10 | 26) || (opcode == 27 && !u);
    if !admitted {
        return None;
    }
    let id = simd_across_lanes_raw_id(q, u, size, opcode);
    let name = format!(
        "arm64.simd_across_op{opcode}_q{}_u{}_s{size}",
        q as u8, u as u8
    );
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rn)],
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdPermute` `RawId` (`0x800..=0x83f`).
pub const fn simd_permute_raw_id(q: bool, size: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_PERMUTE_BASE
        | ((q as u32) << 5)
        | (((size & 0x3) as u32) << 3)
        | ((opcode & 0x7) as u32)
}

/// Non-faulting `SimdPermute` island spec (`UZP1`/`TRN1`/`ZIP1`/`UZP2`/`TRN2`/`ZIP2`).
pub fn simd_permute_spec(
    q: bool,
    size: u8,
    rm: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if !matches!(opcode, 1 | 2 | 3 | 5 | 6 | 7) || (size == 3 && !q) {
        return None;
    }
    let id = simd_permute_raw_id(q, size, opcode);
    let name = format!("arm64.simd_perm_op{opcode}_q{}_s{size}", q as u8);
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdExt` `RawId` (`0x840..=0x85f`).
pub const fn simd_ext_raw_id(q: bool, imm4: u8) -> RawId {
    RAW_ID_SIMD_EXT_BASE | ((q as u32) << 4) | ((imm4 & 0xf) as u32)
}

/// Non-faulting `SimdExt` island spec (`EXT Vd.<8B|16B>, Vn, Vm, #imm4`).
pub fn simd_ext_spec(
    q: bool,
    rm: u8,
    imm4: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if !q && imm4 >= 8 {
        return None;
    }
    let id = simd_ext_raw_id(q, imm4);
    let name = format!("arm64.simd_ext_q{}_i{imm4}", q as u8);
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128, Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
        vec![Arm64Loc::V(rd)],
    ))
}

/// Scalar pairwise `ADDP Dd, Vn.2D` island spec (`0x860`).
pub fn simd_addp_scalar_spec(rn: u8, rd: u8) -> (RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>) {
    (
        RawOpSpec {
            id: RAW_ID_SIMD_ADDP_SCALAR,
            name: "arm64.simd_addp_scalar".to_string(),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rn)],
        vec![Arm64Loc::V(rd)],
    )
}

/// Parameterized `SimdTbl` `RawId` (`0x880..=0x88f`).
pub const fn simd_tbl_raw_id(q: bool, len: u8, is_tbx: bool) -> RawId {
    RAW_ID_SIMD_TBL_BASE | ((q as u32) << 3) | (((len & 0x3) as u32) << 1) | (is_tbx as u32)
}

/// `TBL`/`TBX` island spec (`0x880..=0x88f`).
pub fn simd_tbl_spec(
    q: bool,
    rm: u8,
    len: u8,
    is_tbx: bool,
    rn: u8,
    rd: u8,
) -> (RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>) {
    let n_tbl = (len & 0x3) + 1;
    let mut reads = Vec::with_capacity((if is_tbx { 1 } else { 0 }) + n_tbl as usize + 1);
    if is_tbx {
        reads.push(Arm64Loc::V(rd));
    }
    for i in 0..n_tbl {
        reads.push(Arm64Loc::V((rn + i) % 32));
    }
    reads.push(Arm64Loc::V(rm));
    let id = simd_tbl_raw_id(q, len, is_tbx);
    let mnem = if is_tbx { "tbx" } else { "tbl" };
    let name = format!("arm64.simd_{mnem}_q{}_len{}", q as u8, len & 0x3);
    (
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128; reads.len()],
            ret_tys: vec![Ty::V128],
        },
        reads,
        vec![Arm64Loc::V(rd)],
    )
}

/// Parameterized `SimdInsDup` `RawId` (`0x1000..=0x17ff`).
pub const fn simd_ins_dup_raw_id(q: bool, op: bool, imm5: u8, imm4: u8) -> RawId {
    RAW_ID_SIMD_INS_DUP_BASE
        | ((q as u32) << 10)
        | ((op as u32) << 9)
        | (((imm5 & 0x1f) as u32) << 4)
        | ((imm4 & 0xf) as u32)
}

/// Element bit-width (`8`, `16`, `32`, `64`) and destination lane index for `SimdInsDup`.
pub const fn simd_ins_dup_lane_info(imm5: u8) -> Option<(u32, u32)> {
    if (imm5 & 0x0f) == 0 {
        return None;
    }
    let esize = if (imm5 & 1) == 1 {
        8
    } else if (imm5 & 3) == 2 {
        16
    } else if (imm5 & 7) == 4 {
        32
    } else {
        64
    };
    let shift = match esize {
        8 => 1,
        16 => 2,
        32 => 3,
        _ => 4,
    };
    Some((esize, (imm5 >> shift) as u32))
}

/// Non-faulting `SimdInsDup` island spec (`0x1000..=0x17ff`), requiring GPR `< 31` for GPR
/// variants (`rn == 31` / `rd == 31` are handled directly as pure core ops/no-ops in `frontend`).
pub fn simd_ins_dup_spec(
    q: bool,
    op: bool,
    imm5: u8,
    imm4: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    let (esize, _) = simd_ins_dup_lane_info(imm5)?;
    let id = simd_ins_dup_raw_id(q, op, imm5, imm4);
    if !op && imm4 == 0 && !(esize == 64 && !q) {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_dup_elem_q{}_i5_{imm5}", q as u8),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ))
    } else if !op && imm4 == 1 && !(esize == 64 && !q) && rn < 31 {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_dup_gpr_q{}_i5_{imm5}", q as u8),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        ))
    } else if q && !op && imm4 == 3 && rn < 31 {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_ins_gpr_i5_{imm5}"),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128, Ty::Int(W::W64)],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rd), Arm64Loc::X(rn)],
            vec![Arm64Loc::V(rd)],
        ))
    } else if !op && imm4 == 7 && ((q && esize == 64) || (!q && esize < 64)) && rd < 31 {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_umov_q{}_i5_{imm5}", q as u8),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::Int(W::W64)],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::X(rd)],
        ))
    } else if !op && imm4 == 5 && ((q && esize < 64) || (!q && esize < 32)) && rd < 31 {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_smov_q{}_i5_{imm5}", q as u8),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128],
                ret_tys: vec![Ty::Int(W::W64)],
            },
            vec![Arm64Loc::V(rn)],
            vec![Arm64Loc::X(rd)],
        ))
    } else if q && op {
        Some((
            RawOpSpec {
                id,
                name: format!("arm64.simd_ins_elem_i5_{imm5}_i4_{imm4}"),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ))
    } else {
        None
    }
}

/// Parameterized `SimdImmShift` (`immh != 0`) `RawId` (`0x4000..=0x7fff`).
pub const fn simd_imm_shift_raw_id(q: bool, op: bool, immh: u8, immb: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_IMM_SHIFT_BASE
        | ((q as u32) << 13)
        | ((op as u32) << 12)
        | (((immh & 0xf) as u32) << 8)
        | (((immb & 0x7) as u32) << 5)
        | ((opcode & 0x1f) as u32)
}

/// Non-faulting `SimdImmShift` (`immh != 0`) island spec:
/// `SHL`, `SSHR`, `USHR`, `SSRA`, `USRA`, `SHRN`/`SHRN2`, `SLI`, `SRI`, `USHLL`/`SSHLL` (+2).
pub fn simd_imm_shift_spec(
    q: bool,
    op: bool,
    immh: u8,
    immb: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if immh == 0 {
        return None;
    }
    let immh_hi = (immh & 0x8) != 0;
    let accum = match (op, opcode) {
        // SHL (`!op, 10`), SSHR (`!op, 0`), USHR (`op, 0`), SRSHR (`!op, 4`), URSHR (`op, 4`)
        (false, 10) | (false, 0) | (true, 0) | (false, 4) | (true, 4) if !(immh_hi && !q) => false,
        // SSRA (`!op, 2`), USRA (`op, 2`), SRSRA (`!op, 6`), URSRA (`op, 6`), SLI (`op, 10`), SRI (`op, 8`)
        (false, 2) | (true, 2) | (false, 6) | (true, 6) | (true, 10) | (true, 8)
            if !(immh_hi && !q) =>
        {
            true
        }
        // SHRN/SHRN2 (`!op, 16`), RSHRN/RSHRN2 (`!op, 17`)
        (false, 16) | (false, 17) if !immh_hi => q,
        // SSHLL (`!op, 20`) / USHLL (`op, 20`) (+2)
        (false, 20) | (true, 20) if !immh_hi => false,
        _ => return None,
    };
    let id = simd_imm_shift_raw_id(q, op, immh, immb, opcode);
    let name = format!(
        "arm64.simd_shf_op{opcode}_q{}_u{}_h{immh}_b{immb}",
        q as u8, op as u8
    );
    let (arg_tys, reads) = if accum {
        (
            vec![Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
        )
    } else {
        (vec![Ty::V128], vec![Arm64Loc::V(rn)])
    };
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys,
            ret_tys: vec![Ty::V128],
        },
        reads,
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized read-modify-write AdvSIMD modified immediate `RawId` (`0x8000..=0xbfff`).
pub const fn simd_mod_imm_rmw_raw_id(q: bool, op: bool, cmode: u8, imm8: u8) -> RawId {
    RAW_ID_SIMD_MOD_IMM_RMW_BASE
        | ((q as u32) << 13)
        | ((op as u32) << 12)
        | (((cmode & 0xf) as u32) << 8)
        | (imm8 as u32)
}

/// Read-modify-write AdvSIMD modified-immediate (`ORR`/`BIC` vector immediate, `immh == 0`).
pub fn simd_mod_imm_rmw_spec(
    q: bool,
    op: bool,
    immb: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if (opcode & 1) != 0 {
        return None;
    }
    let cmode = (opcode >> 1) & 0xf;
    if !((cmode & 0b1001) == 0b0001 || (cmode & 0b1101) == 0b1001) {
        return None;
    }
    let imm8 = ((immb & 0x7) << 5) | (rn & 0x1f);
    let id = simd_mod_imm_rmw_raw_id(q, op, cmode, imm8);
    let mnem = if op { "bic_imm" } else { "orr_imm" };
    let name = format!("arm64.simd_{mnem}_q{}_c{cmode}_i{imm8}", q as u8);
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rd)],
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdDupScalar` `RawId` (`0x8a0..=0x8bf`).
pub const fn simd_dup_scalar_raw_id(imm5: u8) -> RawId {
    RAW_ID_SIMD_DUP_SCALAR_BASE | ((imm5 & 0x1f) as u32)
}

/// Non-faulting `SimdDupScalar` island spec (`DUP/MOV <V><d>, <Vn>.<T>[<index>]`).
pub fn simd_dup_scalar_spec(
    imm5: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if (imm5 & 0x0f) == 0 {
        return None;
    }
    let id = simd_dup_scalar_raw_id(imm5);
    Some((
        RawOpSpec {
            id,
            name: format!("arm64.simd_dup_scalar_i5_{imm5}"),
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys: vec![Ty::V128],
            ret_tys: vec![Ty::V128],
        },
        vec![Arm64Loc::V(rn)],
        vec![Arm64Loc::V(rd)],
    ))
}

/// Parameterized `SimdThreeDiff` `RawId` (`0x900..=0x9ff`).
pub const fn simd_three_diff_raw_id(q: bool, u: bool, size: u8, opcode: u8) -> RawId {
    RAW_ID_SIMD_THREE_DIFF_BASE
        | ((q as u32) << 7)
        | ((u as u32) << 6)
        | (((size & 0x3) as u32) << 4)
        | ((opcode & 0xf) as u32)
}

/// Non-faulting `SimdThreeDiff` island spec matching `Arm64.validSimdThreeDiff`.
pub fn simd_three_diff_spec(
    q: bool,
    u: bool,
    size: u8,
    rm: u8,
    opcode: u8,
    rn: u8,
    rd: u8,
) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    if size >= 3 || !(opcode <= 8 || opcode == 10 || opcode == 12) {
        return None;
    }
    let reads_rd = (q && (opcode == 4 || opcode == 6)) || matches!(opcode, 5 | 8 | 10);
    let (arg_tys, reads) = if reads_rd {
        (
            vec![Ty::V128, Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
        )
    } else {
        (
            vec![Ty::V128, Ty::V128],
            vec![Arm64Loc::V(rn), Arm64Loc::V(rm)],
        )
    };
    let id = simd_three_diff_raw_id(q, u, size, opcode);
    let name = format!(
        "arm64.simd3d_op{opcode}_q{}_u{}_s{size}",
        q as u8, u as u8
    );
    Some((
        RawOpSpec {
            id,
            name,
            effect: RawEffect::PureDet,
            timing: RawTiming::DitSafe,
            arg_tys,
            ret_tys: vec![Ty::V128],
        },
        reads,
        vec![Arm64Loc::V(rd)],
    ))
}

/// Classify a 32-bit AArch64 `FEAT_SHA1`/`FEAT_SHA256`/`FEAT_SHA512`/`FEAT_SHA3` instruction word
/// (excluding legacy `SHA256H` `RawId = 5`, handled by `classify_arm64_raw_word`) into a dynamic
/// `.ditSafe` `RawOpSpec` matching `Arm64RawSimd` (`0x8c0..=0x8ef`).
pub fn classify_arm64_crypto_word(w: u32) -> Option<(RawOpSpec, Vec<Arm64Loc>, Vec<Arm64Loc>)> {
    let rd = (w & 0x1f) as u8;
    let rn = ((w >> 5) & 0x1f) as u8;
    let rm = ((w >> 16) & 0x1f) as u8;

    // 41c. `cryptoSha2Reg`: `01011110:00101000:0:opcode:10:Rn:Rd`, `opcode ∈ {0, 1, 2}`
    if (w & 0xfffe_0c00) == 0x5e28_0800 {
        let opcode = ((w >> 12) & 0x1f) as u8;
        if opcode <= 2 {
            let name = match opcode {
                0 => "arm64.sha1h",
                1 => "arm64.sha1su1",
                _ => "arm64.sha256su0",
            };
            let (arg_tys, reads) = if opcode == 0 {
                (vec![Ty::V128], vec![Arm64Loc::V(rn)])
            } else {
                (vec![Ty::V128, Ty::V128], vec![Arm64Loc::V(rd), Arm64Loc::V(rn)])
            };
            return Some((
                RawOpSpec {
                    id: RAW_ID_CRYPTO_SHA2_REG_BASE | (opcode as u32),
                    name: name.to_string(),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::DitSafe,
                    arg_tys,
                    ret_tys: vec![Ty::V128],
                },
                reads,
                vec![Arm64Loc::V(rd)],
            ));
        }
    }
    // 41d. `cryptoSha3Reg`: `01011110:000:Rm:0:opcode:00:Rn:Rd`, `opcode ∈ {0..3, 5, 6}`
    if (w & 0xffe0_8c00) == 0x5e00_0000 {
        let opcode = ((w >> 12) & 0x7) as u8;
        if opcode != 4 && opcode != 7 {
            let name = match opcode {
                0 => "arm64.sha1c",
                1 => "arm64.sha1p",
                2 => "arm64.sha1m",
                3 => "arm64.sha1su0",
                5 => "arm64.sha256h2",
                _ => "arm64.sha256su1",
            };
            return Some((
                RawOpSpec {
                    id: RAW_ID_CRYPTO_SHA3_REG_BASE | (opcode as u32),
                    name: name.to_string(),
                    effect: RawEffect::PureDet,
                    timing: RawTiming::DitSafe,
                    arg_tys: vec![Ty::V128, Ty::V128, Ty::V128],
                    ret_tys: vec![Ty::V128],
                },
                vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
                vec![Arm64Loc::V(rd)],
            ));
        }
    }
    // 41e. `cryptoSha512Reg2`: `SHA512SU0` (`11001110:11000000:100000:Rn:Rd`)
    if (w & 0xffff_fc00) == 0xcec0_8000 {
        return Some((
            RawOpSpec {
                id: RAW_ID_CRYPTO_SHA512_REG2,
                name: "arm64.sha512su0".to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys: vec![Ty::V128, Ty::V128],
                ret_tys: vec![Ty::V128],
            },
            vec![Arm64Loc::V(rd), Arm64Loc::V(rn)],
            vec![Arm64Loc::V(rd)],
        ));
    }
    // 41f. `cryptoSha512Reg3`: `11001110:011:Rm:1:000:opcode:Rn:Rd`
    if (w & 0xffe0_f000) == 0xce60_8000 {
        let opcode = ((w >> 10) & 0x3) as u8;
        let name = match opcode {
            0 => "arm64.sha512h",
            1 => "arm64.sha512h2",
            2 => "arm64.sha512su1",
            _ => "arm64.rax1",
        };
        let (arg_tys, reads) = if opcode == 3 {
            (vec![Ty::V128, Ty::V128], vec![Arm64Loc::V(rn), Arm64Loc::V(rm)])
        } else {
            (
                vec![Ty::V128, Ty::V128, Ty::V128],
                vec![Arm64Loc::V(rd), Arm64Loc::V(rn), Arm64Loc::V(rm)],
            )
        };
        return Some((
            RawOpSpec {
                id: RAW_ID_CRYPTO_SHA512_REG3_BASE | (opcode as u32),
                name: name.to_string(),
                effect: RawEffect::PureDet,
                timing: RawTiming::DitSafe,
                arg_tys,
                ret_tys: vec![Ty::V128],
            },
            reads,
            vec![Arm64Loc::V(rd)],
        ));
    }
    None
}

fn w_to_idx(w: W) -> u32 {
    match w {
        W::W8 => 0,
        W::W16 => 1,
        W::W32 => 2,
        W::W64 => 3,
    }
}

/// `LD1R` scalar-to-vector lane replication spec (`0x130..=0x137`).
pub fn simd_replicate_spec(q: bool, size: u8) -> RawOpSpec {
    let w = match size & 3 {
        0 => W::W8,
        1 => W::W16,
        2 => W::W32,
        _ => W::W64,
    };
    let id = RAW_ID_SIMD_REPLICATE_BASE | ((q as u32) << 2) | ((size & 3) as u32);
    RawOpSpec {
        id,
        name: format!("arm64.simd_rep_q{}_s{}", q as u8, size & 3),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::Int(w)],
        ret_tys: vec![Ty::V128],
    }
}

/// Single-lane insert spec (`0xa00..=0xa3f`) for `LD1` single-structure lane loads.
pub fn simd_lane_insert_spec(w: W, idx: u8) -> RawOpSpec {
    let id = RAW_ID_SIMD_LANE_INSERT_BASE | (w_to_idx(w) << 4) | ((idx & 0xf) as u32);
    RawOpSpec {
        id,
        name: format!("arm64.simd_lane_ins_w{}_i{}", w.bits(), idx & 0xf),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::V128, Ty::Int(w)],
        ret_tys: vec![Ty::V128],
    }
}

/// Single-lane extract spec (`0xa40..=0xa7f`) for `ST1` single-structure lane stores.
pub fn simd_lane_extract_spec(w: W, idx: u8) -> RawOpSpec {
    let id = RAW_ID_SIMD_LANE_EXTRACT_BASE | (w_to_idx(w) << 4) | ((idx & 0xf) as u32);
    RawOpSpec {
        id,
        name: format!("arm64.simd_lane_ext_w{}_i{}", w.bits(), idx & 0xf),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::V128],
        ret_tys: vec![Ty::Int(w)],
    }
}

/// Multi-structure deinterleave spec (`0xb00..=0xb7f`) for `LD2`/`LD3`/`LD4`.
pub fn simd_deinterleave_spec(q: bool, size: u8, selem: u8, reg_idx: u8) -> RawOpSpec {
    let selem_sub2 = (selem.saturating_sub(2)) & 3;
    let id = RAW_ID_SIMD_DEINTERLEAVE_BASE
        | ((q as u32) << 6)
        | (((size & 3) as u32) << 4)
        | ((selem_sub2 as u32) << 2)
        | ((reg_idx & 3) as u32);
    RawOpSpec {
        id,
        name: format!(
            "arm64.simd_deint_q{}_s{}_n{selem}_r{reg_idx}",
            q as u8,
            size & 3
        ),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::V128; selem as usize],
        ret_tys: vec![Ty::V128],
    }
}

/// Multi-structure interleave spec (`0xb80..=0xbff`) for `ST2`/`ST3`/`ST4`.
pub fn simd_interleave_spec(q: bool, size: u8, selem: u8, chunk_idx: u8) -> RawOpSpec {
    let selem_sub2 = (selem.saturating_sub(2)) & 3;
    let id = RAW_ID_SIMD_INTERLEAVE_BASE
        | ((q as u32) << 6)
        | (((size & 3) as u32) << 4)
        | ((selem_sub2 as u32) << 2)
        | ((chunk_idx & 3) as u32);
    RawOpSpec {
        id,
        name: format!(
            "arm64.simd_int_q{}_s{}_n{selem}_c{chunk_idx}",
            q as u8,
            size & 3
        ),
        effect: RawEffect::PureDet,
        timing: RawTiming::DitSafe,
        arg_tys: vec![Ty::V128; selem as usize],
        ret_tys: vec![Ty::V128],
    }
}
