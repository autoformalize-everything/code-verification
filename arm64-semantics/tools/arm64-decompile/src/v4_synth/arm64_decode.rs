// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Exact AArch64 32-bit machine instruction decoder (matching `Arm64/Trusted/ISA/Decode.lean`),
//! ELF static relocation word patcher (`reloc_expected_word` + relaxable-pair predicates), and
//! `*BinPlacement.lean` decision-tree parser/evaluator (`PlacementTree` / `LinkPlacement`).

use std::collections::HashMap;

use anyhow::{Result, bail};

use super::ir::{AtomId, MemW, TargetRef, W};

// ============================================================================
// Bit-extraction & Sign-Extension Helpers
// ============================================================================

#[inline]
const fn bit(w: u32, pos: u32) -> bool {
    ((w >> pos) & 1) != 0
}

#[inline]
const fn bits(w: u32, lo: u32, len: u32) -> u32 {
    (w >> lo) & ((1u32 << len) - 1)
}

#[inline]
const fn sign_extend_u64(val: u32, width: u32) -> u64 {
    let shift = 64 - width;
    (((val as u64) << shift) as i64 >> shift) as u64
}

/// Read a little-endian 32-bit instruction word at `off`.
#[inline]
pub fn word32_le(bytes: &[u8], off: usize) -> Option<u32> {
    if off + 4 > bytes.len() {
        return None;
    }
    Some(u32::from_le_bytes([
        bytes[off],
        bytes[off + 1],
        bytes[off + 2],
        bytes[off + 3],
    ]))
}

// ============================================================================
// AArch64 Instruction AST (`Arm64/Trusted/ISA/Syntax.lean`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegWidth {
    W32,
    W64,
}

impl RegWidth {
    #[inline]
    pub const fn of_bool(sf: bool) -> Self {
        if sf { RegWidth::W64 } else { RegWidth::W32 }
    }

    #[inline]
    pub const fn to_w(self) -> W {
        match self {
            RegWidth::W32 => W::W32,
            RegWidth::W64 => W::W64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MemWidth {
    B8,
    H16,
    W32,
    X64,
}

impl MemWidth {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 3 {
            0 => MemWidth::B8,
            1 => MemWidth::H16,
            2 => MemWidth::W32,
            _ => MemWidth::X64,
        }
    }

    #[inline]
    pub const fn bytes(self) -> usize {
        match self {
            MemWidth::B8 => 1,
            MemWidth::H16 => 2,
            MemWidth::W32 => 4,
            MemWidth::X64 => 8,
        }
    }

    #[inline]
    pub const fn to_w(self) -> W {
        match self {
            MemWidth::B8 => W::W8,
            MemWidth::H16 => W::W16,
            MemWidth::W32 => W::W32,
            MemWidth::X64 => W::W64,
        }
    }

    #[inline]
    pub const fn to_mem_w(self) -> MemW {
        match self {
            MemWidth::B8 => MemW::W8,
            MemWidth::H16 => MemW::W16,
            MemWidth::W32 => MemW::W32,
            MemWidth::X64 => MemW::W64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SimdMemSize {
    B8,
    H16,
    S32,
    D64,
    Q128,
}

impl SimdMemSize {
    #[inline]
    pub const fn bytes(self) -> usize {
        match self {
            SimdMemSize::B8 => 1,
            SimdMemSize::H16 => 2,
            SimdMemSize::S32 => 4,
            SimdMemSize::D64 => 8,
            SimdMemSize::Q128 => 16,
        }
    }

    #[inline]
    pub const fn to_mem_w(self) -> MemW {
        match self {
            SimdMemSize::B8 => MemW::W8,
            SimdMemSize::H16 => MemW::W16,
            SimdMemSize::S32 => MemW::W32,
            SimdMemSize::D64 => MemW::W64,
            SimdMemSize::Q128 => MemW::W128,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShiftType {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

impl ShiftType {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 3 {
            0 => ShiftType::Lsl,
            1 => ShiftType::Lsr,
            2 => ShiftType::Asr,
            _ => ShiftType::Ror,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExtendType {
    Uxtb,
    Uxth,
    Uxtw,
    Uxtx,
    Sxtb,
    Sxth,
    Sxtw,
    Sxtx,
}

impl ExtendType {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 7 {
            0 => ExtendType::Uxtb,
            1 => ExtendType::Uxth,
            2 => ExtendType::Uxtw,
            3 => ExtendType::Uxtx,
            4 => ExtendType::Sxtb,
            5 => ExtendType::Sxth,
            6 => ExtendType::Sxtw,
            _ => ExtendType::Sxtx,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CondCode {
    Eq,
    Ne,
    Cs,
    Cc,
    Mi,
    Pl,
    Vs,
    Vc,
    Hi,
    Ls,
    Ge,
    Lt,
    Gt,
    Le,
    Al,
    Nv,
}

impl CondCode {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 0xf {
            0x0 => CondCode::Eq,
            0x1 => CondCode::Ne,
            0x2 => CondCode::Cs,
            0x3 => CondCode::Cc,
            0x4 => CondCode::Mi,
            0x5 => CondCode::Pl,
            0x6 => CondCode::Vs,
            0x7 => CondCode::Vc,
            0x8 => CondCode::Hi,
            0x9 => CondCode::Ls,
            0xa => CondCode::Ge,
            0xb => CondCode::Lt,
            0xc => CondCode::Gt,
            0xd => CondCode::Le,
            0xe => CondCode::Al,
            _ => CondCode::Nv,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Reg {
    Gpr(u8),
    Sp,
    Xzr,
}

impl Reg {
    #[inline]
    pub const fn from_zr_bits(b: u8) -> Self {
        let b = b & 0x1f;
        if b == 31 { Reg::Xzr } else { Reg::Gpr(b) }
    }

    #[inline]
    pub const fn from_sp_bits(b: u8) -> Self {
        let b = b & 0x1f;
        if b == 31 { Reg::Sp } else { Reg::Gpr(b) }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AddrMode {
    Offset(Reg, u64),
    UnscaledOffset(Reg, u64),
    PreIndex(Reg, u64),
    PostIndex(Reg, u64),
    RegOffset(Reg, Reg, ExtendType, usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AddSubOp {
    Add,
    Adds,
    Sub,
    Subs,
}

impl AddSubOp {
    #[inline]
    pub const fn of_bits(is_sub: bool, set_flags: bool) -> Self {
        match (is_sub, set_flags) {
            (false, false) => AddSubOp::Add,
            (false, true) => AddSubOp::Adds,
            (true, false) => AddSubOp::Sub,
            (true, true) => AddSubOp::Subs,
        }
    }

    #[inline]
    pub const fn sets_flags(self) -> bool {
        matches!(self, AddSubOp::Adds | AddSubOp::Subs)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LogicalOp {
    And,
    Bic,
    Orr,
    Orn,
    Eor,
    Eon,
    Ands,
    Bics,
}

impl LogicalOp {
    #[inline]
    pub const fn of_bits(opc: u32, n_bit: bool) -> Self {
        match (opc & 3, n_bit) {
            (0, false) => LogicalOp::And,
            (0, true) => LogicalOp::Bic,
            (1, false) => LogicalOp::Orr,
            (1, true) => LogicalOp::Orn,
            (2, false) => LogicalOp::Eor,
            (2, true) => LogicalOp::Eon,
            (_, false) => LogicalOp::Ands,
            (_, true) => LogicalOp::Bics,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MoveWideOp {
    Movn,
    Movz,
    Movk,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BitfieldOp {
    Sbfm,
    Bfm,
    Ubfm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CondSelectOp {
    Csel,
    Csinc,
    Csinv,
    Csneg,
}

impl CondSelectOp {
    #[inline]
    pub const fn of_bits(op_bit: bool, o2_bit: bool) -> Self {
        match (op_bit, o2_bit) {
            (false, false) => CondSelectOp::Csel,
            (false, true) => CondSelectOp::Csinc,
            (true, false) => CondSelectOp::Csinv,
            (true, true) => CondSelectOp::Csneg,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc1Op {
    Rbit,
    Rev16,
    Rev32,
    Rev,
    Clz,
    Cls,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc2Op {
    Udiv,
    Sdiv,
    Lslv,
    Lsrv,
    Asrv,
    Rorv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DataProc3Op {
    Madd,
    Msub,
    Smaddl,
    Smsubl,
    Umaddl,
    Umsubl,
    Smulh,
    Umulh,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AtomicOp {
    Add,
    Clr,
    Eor,
    Set,
    Smax,
    Smin,
    Umax,
    Umin,
    Swp,
}

impl AtomicOp {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 7 {
            0 => AtomicOp::Add,
            1 => AtomicOp::Clr,
            2 => AtomicOp::Eor,
            3 => AtomicOp::Set,
            4 => AtomicOp::Smax,
            5 => AtomicOp::Smin,
            6 => AtomicOp::Umax,
            _ => AtomicOp::Umin,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AesOp {
    Aese,
    Aesd,
    Aesmc,
    Aesimc,
}

impl AesOp {
    #[inline]
    pub const fn of_bits(b: u32) -> Self {
        match b & 3 {
            0 => AesOp::Aese,
            1 => AesOp::Aesd,
            2 => AesOp::Aesmc,
            _ => AesOp::Aesimc,
        }
    }
}

/// Decoded AArch64 A64 instruction matching `Arm64.Instr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Instr {
    // Data processing (immediate)
    Adr {
        page: bool,
        rd: Reg,
        offset: u64,
    },
    AddSubImm {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        imm12: u16,
        shift12: bool,
    },
    LogicalImm {
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        mask: u64,
    },
    MoveWide {
        w: RegWidth,
        op: MoveWideOp,
        rd: Reg,
        imm16: u16,
        hw: usize,
    },
    Bitfield {
        w: RegWidth,
        op: BitfieldOp,
        rd: Reg,
        rn: Reg,
        immr: usize,
        imms: usize,
    },
    Extr {
        w: RegWidth,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        lsb: usize,
    },

    // Branches, Exception Generation, System
    B {
        offset: u64,
    },
    Bl {
        offset: u64,
    },
    BCond {
        cond: CondCode,
        offset: u64,
    },
    Cbz {
        w: RegWidth,
        is_non_zero: bool,
        rt: Reg,
        offset: u64,
    },
    Tbz {
        w: RegWidth,
        is_non_zero: bool,
        rt: Reg,
        bit: usize,
        offset: u64,
    },
    Br {
        rn: Reg,
    },
    Blr {
        rn: Reg,
    },
    Ret {
        rn: Reg,
    },
    Nop,
    Hint {
        imm7: u8,
    },
    Udf {
        imm16: u16,
    },
    DcZva {
        rt: Reg,
    },
    System {
        is_brk: bool,
        imm16: u16,
    },
    SysReg {
        is_read: bool,
        sysreg: u16,
        rt: Reg,
    },
    Barrier {
        crm: u8,
        op2: u8,
    },
    MsrDitImm {
        imm4: u8,
    },

    // Data processing (register)
    LogicalShift {
        w: RegWidth,
        op: LogicalOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        shift: ShiftType,
        amount: usize,
    },
    AddSubShift {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        shift: ShiftType,
        amount: usize,
    },
    AddSubExt {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ext: ExtendType,
        amount: usize,
    },
    AddSubCarry {
        w: RegWidth,
        op: AddSubOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    CondCompareReg {
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        rm: Reg,
        nzcv: u8,
        cond: CondCode,
    },
    CondCompareImm {
        w: RegWidth,
        is_sub: bool,
        rn: Reg,
        imm5: u8,
        nzcv: u8,
        cond: CondCode,
    },
    CondSelect {
        w: RegWidth,
        op: CondSelectOp,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        cond: CondCode,
    },
    DataProc1 {
        w: RegWidth,
        op: DataProc1Op,
        rd: Reg,
        rn: Reg,
    },
    Crc32 {
        is_c: bool,
        sz: MemWidth,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    DataProc2 {
        w: RegWidth,
        op: DataProc2Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
    },
    DataProc3 {
        w: RegWidth,
        op: DataProc3Op,
        rd: Reg,
        rn: Reg,
        rm: Reg,
        ra: Reg,
    },

    // Loads and Stores
    Ldr {
        w: RegWidth,
        sz: MemWidth,
        signed: bool,
        rt: Reg,
        addr: AddrMode,
    },
    Str {
        sz: MemWidth,
        rt: Reg,
        addr: AddrMode,
    },
    Ldp {
        w: RegWidth,
        signed: bool,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    },
    Stp {
        w: RegWidth,
        rt1: Reg,
        rt2: Reg,
        addr: AddrMode,
    },
    Ldnp {
        sz: MemWidth,
        rn: Reg,
        rt: Reg,
        rt2: Reg,
        offset: u64,
    },
    Stnp {
        sz: MemWidth,
        rn: Reg,
        rt: Reg,
        rt2: Reg,
        offset: u64,
    },
    LdrLit {
        w: RegWidth,
        signed: bool,
        rt: Reg,
        offset: u64,
    },
    Prfm {
        prfop: u8,
        addr: AddrMode,
    },
    PrfmLit {
        prfop: u8,
        offset: u64,
    },
    LdrSimdLit {
        sz: SimdMemSize,
        vt: u8,
        offset: u64,
    },

    // Atomics / Exclusives / Acquire-Release
    LdarStlr {
        sz: MemWidth,
        is_load: bool,
        rn: Reg,
        rt: Reg,
    },
    Ldxr {
        sz: MemWidth,
        acq: bool,
        rn: Reg,
        rt: Reg,
    },
    Stxr {
        sz: MemWidth,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    Ldxp {
        sz: MemWidth,
        acq: bool,
        rn: Reg,
        rt: Reg,
        rt2: Reg,
    },
    Stxp {
        sz: MemWidth,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
        rt2: Reg,
    },
    Cas {
        sz: MemWidth,
        acq: bool,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    Casp {
        sz: MemWidth,
        acq: bool,
        rel: bool,
        rs: Reg,
        rs2: Reg,
        rn: Reg,
        rt: Reg,
        rt2: Reg,
    },
    AtomicRmw {
        op: AtomicOp,
        sz: MemWidth,
        acq: bool,
        rel: bool,
        rs: Reg,
        rn: Reg,
        rt: Reg,
    },
    Ldapr {
        sz: MemWidth,
        rn: Reg,
        rt: Reg,
    },
    LdapurStlur {
        sz: MemWidth,
        opc: u8,
        rn: Reg,
        rt: Reg,
        offset: u64,
    },

    // SIMD/FP Loads and Stores
    LdrSimd {
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    },
    StrSimd {
        sz: SimdMemSize,
        vt: u8,
        addr: AddrMode,
    },
    LdpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    },
    StpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        addr: AddrMode,
    },
    LdnpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        rn: Reg,
        offset: u64,
    },
    StnpSimd {
        sz: SimdMemSize,
        vt1: u8,
        vt2: u8,
        rn: Reg,
        offset: u64,
    },
    SimdLdSt1Multi {
        is_load: bool,
        q: bool,
        size: u8,
        nreg: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    SimdLdStMulti {
        is_load: bool,
        q: bool,
        size: u8,
        selem: usize,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },
    SimdLdReplicate {
        selem: usize,
        q: bool,
        size: u8,
        rn: Reg,
        post_idx: bool,
        rm: u8,
        vt: u8,
    },

    // Crypto, SIMD, & Scalar Floating-Point
    Aes {
        op: AesOp,
        rd: u8,
        rn: u8,
    },
    FmovGprVec {
        sf: bool,
        ftype: u8,
        rmode: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdImmShift {
        q: bool,
        op: bool,
        immh: u8,
        immb: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdTbl {
        q: bool,
        rm: u8,
        len: u8,
        is_tbx: bool,
        rn: u8,
        rd: u8,
    },
    SimdAddpScalar {
        rn: u8,
        rd: u8,
    },
    SimdFabdScalar {
        is64: bool,
        rm: u8,
        rn: u8,
        rd: u8,
    },
    SimdIntToFpScalar {
        unsigned: bool,
        is64: bool,
        rn: u8,
        rd: u8,
    },
    SimdFpToIntScalar {
        unsigned: bool,
        is64: bool,
        rn: u8,
        rd: u8,
    },
    SimdInsDup {
        q: bool,
        op: bool,
        imm5: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    },
    SimdThreeSame {
        q: bool,
        u: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdTwoRegMisc {
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdAcrossLanes {
        q: bool,
        u: bool,
        size: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdPermute {
        q: bool,
        size: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    SimdExt {
        q: bool,
        rm: u8,
        imm4: u8,
        rn: u8,
        rd: u8,
    },
    SimdPmull {
        q: bool,
        is_64: bool,
        rm: u8,
        rn: u8,
        rd: u8,
    },
    CryptoSha3Reg {
        opcode: u8,
        rm: u8,
        rn: u8,
        rd: u8,
    },
    FpDataProc1 {
        ftype: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    FpDataProc2 {
        ftype: u8,
        rm: u8,
        opcode: u8,
        rn: u8,
        rd: u8,
    },
    FpCompare {
        ftype: u8,
        rm: u8,
        op: u8,
        rn: u8,
        opcode2: u8,
    },
    FpImm {
        ftype: u8,
        imm8: u8,
        rd: u8,
    },
    FpCondCompare {
        ftype: u8,
        rm: u8,
        cond: u8,
        rn: u8,
        op: bool,
        nzcv: u8,
    },
    FpCondSelect {
        ftype: u8,
        rm: u8,
        cond: u8,
        rn: u8,
        rd: u8,
    },
    FpDataProc3 {
        ftype: u8,
        o1: bool,
        rm: u8,
        o0: bool,
        ra: u8,
        rn: u8,
        rd: u8,
    },
    FpFixedConv {
        sf: bool,
        ftype: u8,
        rmode: u8,
        opcode: u8,
        scale: u8,
        rn: u8,
        rd: u8,
    },
}

// ============================================================================
// DecodeBitMasks & Load/Store Sub-Decoders (`Arm64/Trusted/ISA/Decode.lean`)
// ============================================================================

fn decode_bit_masks_levels(imm_n: bool, imms: u8) -> u8 {
    if imm_n {
        63
    } else if (imms & (1 << 5)) == 0 {
        31
    } else if (imms & (1 << 4)) == 0 {
        15
    } else if (imms & (1 << 3)) == 0 {
        7
    } else if (imms & (1 << 2)) == 0 {
        3
    } else if (imms & (1 << 1)) == 0 {
        1
    } else {
        0
    }
}

/// ARM `DecodeBitMasks` matching `Arm64.decodeBitMasks`.
pub fn decode_bit_masks(imm_n: bool, imms: u8, immr: u8) -> Option<u64> {
    let imms = imms & 0x3f;
    let immr = immr & 0x3f;
    let levels = decode_bit_masks_levels(imm_n, imms);
    let s = imms & levels;
    if s == levels || (immr & (!levels & 0x3f)) != 0 {
        return None;
    }
    let r = immr & levels;
    let elem_ones: u64 = (2u64.wrapping_shl(s as u32)).wrapping_sub(1);
    let elem_mask: u64 = (2u64.wrapping_shl(levels as u32)).wrapping_sub(1);
    let elem_rotated: u64 = if r == 0 {
        elem_ones
    } else {
        let shl_amt = ((levels.wrapping_sub(r)).wrapping_add(1)) & 0x3f;
        ((elem_ones >> (r as u32)) | (elem_ones.wrapping_shl(shl_amt as u32))) & elem_mask
    };
    let r2 = if levels <= 1 {
        elem_rotated | (elem_rotated << 2)
    } else {
        elem_rotated
    };
    let r4 = if levels <= 3 { r2 | (r2 << 4) } else { r2 };
    let r8 = if levels <= 7 { r4 | (r4 << 8) } else { r4 };
    let r16 = if levels <= 15 { r8 | (r8 << 16) } else { r8 };
    let res = if levels <= 31 {
        r16 | (r16 << 32)
    } else {
        r16
    };
    Some(res)
}

/// Construct a GPR single-register load/store matching `Arm64.mkLoadStoreInst`.
pub fn mk_load_store_inst(size_bits: u32, opc: u32, rt: Reg, addr: AddrMode) -> Option<Instr> {
    Some(match (size_bits, opc) {
        (0, 0) => Instr::Str {
            sz: MemWidth::B8,
            rt,
            addr,
        },
        (0, 1) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::B8,
            signed: false,
            rt,
            addr,
        },
        (0, 2) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::B8,
            signed: true,
            rt,
            addr,
        },
        (0, 3) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::B8,
            signed: true,
            rt,
            addr,
        },
        (1, 0) => Instr::Str {
            sz: MemWidth::H16,
            rt,
            addr,
        },
        (1, 1) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::H16,
            signed: false,
            rt,
            addr,
        },
        (1, 2) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::H16,
            signed: true,
            rt,
            addr,
        },
        (1, 3) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::H16,
            signed: true,
            rt,
            addr,
        },
        (2, 0) => Instr::Str {
            sz: MemWidth::W32,
            rt,
            addr,
        },
        (2, 1) => Instr::Ldr {
            w: RegWidth::W32,
            sz: MemWidth::W32,
            signed: false,
            rt,
            addr,
        },
        (2, 2) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::W32,
            signed: true,
            rt,
            addr,
        },
        (3, 0) => Instr::Str {
            sz: MemWidth::X64,
            rt,
            addr,
        },
        (3, 1) => Instr::Ldr {
            w: RegWidth::W64,
            sz: MemWidth::X64,
            signed: false,
            rt,
            addr,
        },
        _ => return None,
    })
}

/// Decode SIMD/FP single-register load/store `(is_load, sz, scale)` matching
/// `Arm64.decodeSimdLoadStoreType`.
pub fn decode_simd_load_store_type(size_bits: u32, opc: u32) -> Option<(bool, SimdMemSize, usize)> {
    Some(match (size_bits, opc) {
        (0, 0) => (false, SimdMemSize::B8, 0),
        (0, 1) => (true, SimdMemSize::B8, 0),
        (0, 2) => (false, SimdMemSize::Q128, 4),
        (0, 3) => (true, SimdMemSize::Q128, 4),
        (1, 0) => (false, SimdMemSize::H16, 1),
        (1, 1) => (true, SimdMemSize::H16, 1),
        (2, 0) => (false, SimdMemSize::S32, 2),
        (2, 1) => (true, SimdMemSize::S32, 2),
        (3, 0) => (false, SimdMemSize::D64, 3),
        (3, 1) => (true, SimdMemSize::D64, 3),
        _ => return None,
    })
}

/// Decode a `.ldst*Lo12` relocated load/store template word with immediate offset `imm_off`,
/// matching `ProofLib.Core.Lo12Reloc.decodeLo12MemWord?`.
pub fn decode_lo12_mem_word(scale: usize, w0: u32, imm_off: u64) -> Option<Instr> {
    let hdr = w0 & 0xffc0_0000;
    let rn = Reg::from_sp_bits(bits(w0, 5, 5) as u8);
    let rt_bits = bits(w0, 0, 5) as u8;
    let addr = AddrMode::Offset(rn, imm_off);
    if (hdr & 0x3f00_0000) == 0x3900_0000 && ((hdr >> 30) as usize) == scale && hdr != 0xf980_0000 {
        let opc = (hdr >> 22) & 3;
        mk_load_store_inst(scale as u32, opc, Reg::from_zr_bits(rt_bits), addr)
    } else if (hdr & 0x3f00_0000) == 0x3d00_0000 {
        let size_bits = hdr >> 30;
        let opc = (hdr >> 22) & 3;
        let (is_load, sz, dec_scale) = decode_simd_load_store_type(size_bits, opc)?;
        if dec_scale != scale {
            return None;
        }
        if is_load {
            Some(Instr::LdrSimd {
                sz,
                vt: rt_bits,
                addr,
            })
        } else {
            Some(Instr::StrSimd {
                sz,
                vt: rt_bits,
                addr,
            })
        }
    } else {
        None
    }
}

/// Exact AArch64 32-bit instruction decoder matching `Arm64/Trusted/ISA/Decode.lean`.
pub fn decode(w: u32) -> Option<Instr> {
    let sf = bit(w, 31);
    let width = RegWidth::of_bool(sf);

    // 1. NOP
    if w == 0xd503_201f {
        Some(Instr::Nop)
    }
    // 2. Exception Generation: SVC #imm16 / BRK #imm16
    else if (w & 0xffe0_001f) == 0xd400_0001 {
        Some(Instr::System {
            is_brk: false,
            imm16: bits(w, 5, 16) as u16,
        })
    } else if (w & 0xffe0_001f) == 0xd420_0000 {
        Some(Instr::System {
            is_brk: true,
            imm16: bits(w, 5, 16) as u16,
        })
    }
    // 2b. HINT #imm7
    else if (w & 0xffff_f01f) == 0xd503_201f {
        Some(Instr::Hint {
            imm7: bits(w, 5, 7) as u8,
        })
    }
    // 2c. UDF #imm16 (w != 0)
    else if (w & 0xffff_0000) == 0 && w != 0 {
        Some(Instr::Udf {
            imm16: (w & 0xffff) as u16,
        })
    }
    // 2d. DC ZVA, Xt
    else if (w & 0xffff_ffe0) == 0xd50b_7420 {
        Some(Instr::DcZva {
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
        })
    }
    // 3. PC-rel. addressing: ADR / ADRP
    else if (w & 0x1f00_0000) == 0x1000_0000 {
        let page = bit(w, 31);
        let immlo = bits(w, 29, 2);
        let immhi = bits(w, 5, 19);
        let imm21 = (immhi << 2) | immlo;
        let sext = sign_extend_u64(imm21, 21);
        let offset = if page { sext << 12 } else { sext };
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        Some(Instr::Adr { page, rd, offset })
    }
    // 4. Add/subtract (immediate)
    else if (w & 0x1f80_0000) == 0x1100_0000 {
        let op = AddSubOp::of_bits(bit(w, 30), bit(w, 29));
        let shift12 = bit(w, 22);
        let imm12 = bits(w, 10, 12) as u16;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let rd_bits = bits(w, 0, 5) as u8;
        let rd = if op.sets_flags() {
            Reg::from_zr_bits(rd_bits)
        } else {
            Reg::from_sp_bits(rd_bits)
        };
        Some(Instr::AddSubImm {
            w: width,
            op,
            rd,
            rn,
            imm12,
            shift12,
        })
    }
    // 5. Logical (immediate)
    else if (w & 0x1f80_0000) == 0x1200_0000 {
        let opc = bits(w, 29, 2);
        let imm_n = bit(w, 22);
        let immr = bits(w, 16, 6) as u8;
        let imms = bits(w, 10, 6) as u8;
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd_bits = bits(w, 0, 5) as u8;
        if !sf && imm_n {
            return None;
        }
        let mask = decode_bit_masks(imm_n, imms, immr)?;
        let op = LogicalOp::of_bits(opc, false);
        let rd = if opc == 3 {
            Reg::from_zr_bits(rd_bits)
        } else {
            Reg::from_sp_bits(rd_bits)
        };
        Some(Instr::LogicalImm {
            w: width,
            op,
            rd,
            rn,
            mask,
        })
    }
    // 6. Move wide (immediate)
    else if (w & 0x1f80_0000) == 0x1280_0000 {
        let opc = bits(w, 29, 2);
        let hw_bits = bits(w, 21, 2) as usize;
        let imm16 = bits(w, 5, 16) as u16;
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if !sf && hw_bits >= 2 {
            return None;
        }
        let op = match opc {
            0 => MoveWideOp::Movn,
            2 => MoveWideOp::Movz,
            3 => MoveWideOp::Movk,
            _ => return None,
        };
        Some(Instr::MoveWide {
            w: width,
            op,
            rd,
            imm16,
            hw: hw_bits * 16,
        })
    }
    // 7. Bitfield: SBFM / BFM / UBFM (incl. BFXIL)
    else if (w & 0x1f80_0000) == 0x1300_0000 {
        let opc = bits(w, 29, 2);
        let n_bit = bit(w, 22);
        let immr = bits(w, 16, 6) as usize;
        let imms = bits(w, 10, 6) as usize;
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if sf != n_bit || (!sf && (immr >= 32 || imms >= 32)) {
            return None;
        }
        let op = match opc {
            0 => BitfieldOp::Sbfm,
            1 => BitfieldOp::Bfm,
            2 => BitfieldOp::Ubfm,
            _ => return None,
        };
        Some(Instr::Bitfield {
            w: width,
            op,
            rd,
            rn,
            immr,
            imms,
        })
    }
    // 8. Extract (EXTR)
    else if (w & 0x7f80_0000) == 0x1380_0000 {
        let n_bit = bit(w, 22);
        let o0 = bit(w, 21);
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let imms = bits(w, 10, 6) as usize;
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if sf != n_bit || o0 || (!sf && imms >= 32) {
            return None;
        }
        Some(Instr::Extr {
            w: width,
            rd,
            rn,
            rm,
            lsb: imms,
        })
    }
    // 9. Unconditional branch (immediate): B / BL
    else if (w & 0x7c00_0000) == 0x1400_0000 {
        let is_bl = bit(w, 31);
        let offset = sign_extend_u64(bits(w, 0, 26), 26) << 2;
        if is_bl {
            Some(Instr::Bl { offset })
        } else {
            Some(Instr::B { offset })
        }
    }
    // 10. Compare and branch: CBZ / CBNZ
    else if (w & 0x7e00_0000) == 0x3400_0000 {
        let is_non_zero = bit(w, 24);
        let offset = sign_extend_u64(bits(w, 5, 19), 19) << 2;
        let rt = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        Some(Instr::Cbz {
            w: width,
            is_non_zero,
            rt,
            offset,
        })
    }
    // 11. Test and branch: TBZ / TBNZ
    else if (w & 0x7e00_0000) == 0x3600_0000 {
        let b5 = bit(w, 31);
        let is_non_zero = bit(w, 24);
        let b40 = bits(w, 19, 5) as usize;
        let bit_pos = if b5 { 32 } else { 0 } + b40;
        let offset = sign_extend_u64(bits(w, 5, 14), 14) << 2;
        let tbz_w = if b5 { RegWidth::W64 } else { RegWidth::W32 };
        let rt = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        Some(Instr::Tbz {
            w: tbz_w,
            is_non_zero,
            rt,
            bit: bit_pos,
            offset,
        })
    }
    // 12. Conditional branch: B.cond
    else if (w & 0xff00_0010) == 0x5400_0000 {
        let offset = sign_extend_u64(bits(w, 5, 19), 19) << 2;
        let cond = CondCode::of_bits(bits(w, 0, 4));
        Some(Instr::BCond { cond, offset })
    }
    // 13. Unconditional branch (register): BR / BLR / RET
    else if (w & 0xff9f_fc1f) == 0xd61f_0000 {
        let opc = bits(w, 21, 2);
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        match opc {
            0 => Some(Instr::Br { rn }),
            1 => Some(Instr::Blr { rn }),
            2 => Some(Instr::Ret { rn }),
            _ => None,
        }
    }
    // 14. Logical (shifted register)
    else if (w & 0x1f00_0000) == 0x0a00_0000 {
        let opc = bits(w, 29, 2);
        let shift = ShiftType::of_bits(bits(w, 22, 2));
        let n_bit = bit(w, 21);
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let imm6 = bits(w, 10, 6) as usize;
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if !sf && imm6 >= 32 {
            return None;
        }
        Some(Instr::LogicalShift {
            w: width,
            op: LogicalOp::of_bits(opc, n_bit),
            rd,
            rn,
            rm,
            shift,
            amount: imm6,
        })
    }
    // 15. Add/subtract (shifted register)
    else if (w & 0x1f20_0000) == 0x0b00_0000 {
        let op = AddSubOp::of_bits(bit(w, 30), bit(w, 29));
        let shift_bits = bits(w, 22, 2);
        if shift_bits == 3 {
            return None;
        }
        let shift = ShiftType::of_bits(shift_bits);
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let imm6 = bits(w, 10, 6) as usize;
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if !sf && imm6 >= 32 {
            return None;
        }
        Some(Instr::AddSubShift {
            w: width,
            op,
            rd,
            rn,
            rm,
            shift,
            amount: imm6,
        })
    }
    // 16. Add/subtract (extended register)
    else if (w & 0x1fe0_0000) == 0x0b20_0000 {
        let op = AddSubOp::of_bits(bit(w, 30), bit(w, 29));
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let opt_bits = bits(w, 13, 3);
        let imm3 = bits(w, 10, 3) as usize;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let rd_bits = bits(w, 0, 5) as u8;
        if imm3 > 4 {
            return None;
        }
        let ext = ExtendType::of_bits(opt_bits);
        let rd = if op.sets_flags() {
            Reg::from_zr_bits(rd_bits)
        } else {
            Reg::from_sp_bits(rd_bits)
        };
        Some(Instr::AddSubExt {
            w: width,
            op,
            rd,
            rn,
            rm,
            ext,
            amount: imm3,
        })
    }
    // 17. Add/subtract (with carry)
    else if (w & 0x1fe0_fc00) == 0x1a00_0000 {
        let op = AddSubOp::of_bits(bit(w, 30), bit(w, 29));
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        Some(Instr::AddSubCarry {
            w: width,
            op,
            rd,
            rn,
            rm,
        })
    }
    // 18. Conditional compare (register / immediate)
    else if (w & 0x3fe0_0410) == 0x3a40_0000 {
        let is_sub = bit(w, 30);
        let is_imm = bit(w, 11);
        let rm_or_imm = bits(w, 16, 5) as u8;
        let cond = CondCode::of_bits(bits(w, 12, 4));
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let nzcv = bits(w, 0, 4) as u8;
        if is_imm {
            Some(Instr::CondCompareImm {
                w: width,
                is_sub,
                rn,
                imm5: rm_or_imm,
                nzcv,
                cond,
            })
        } else {
            Some(Instr::CondCompareReg {
                w: width,
                is_sub,
                rn,
                rm: Reg::from_zr_bits(rm_or_imm),
                nzcv,
                cond,
            })
        }
    }
    // 19. Conditional select
    else if (w & 0x3fe0_0800) == 0x1a80_0000 {
        let op = CondSelectOp::of_bits(bit(w, 30), bit(w, 10));
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let cond = CondCode::of_bits(bits(w, 12, 4));
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        Some(Instr::CondSelect {
            w: width,
            op,
            rd,
            rn,
            rm,
            cond,
        })
    }
    // 20. Data-processing (1 source)
    else if (w & 0x7fff_0000) == 0x5ac0_0000 {
        let opcode = bits(w, 10, 6);
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        match opcode {
            0 => Some(Instr::DataProc1 {
                w: width,
                op: DataProc1Op::Rbit,
                rd,
                rn,
            }),
            1 => Some(Instr::DataProc1 {
                w: width,
                op: DataProc1Op::Rev16,
                rd,
                rn,
            }),
            2 => {
                if sf {
                    Some(Instr::DataProc1 {
                        w: RegWidth::W64,
                        op: DataProc1Op::Rev32,
                        rd,
                        rn,
                    })
                } else {
                    Some(Instr::DataProc1 {
                        w: RegWidth::W32,
                        op: DataProc1Op::Rev,
                        rd,
                        rn,
                    })
                }
            }
            3 => {
                if sf {
                    Some(Instr::DataProc1 {
                        w: RegWidth::W64,
                        op: DataProc1Op::Rev,
                        rd,
                        rn,
                    })
                } else {
                    None
                }
            }
            4 => Some(Instr::DataProc1 {
                w: width,
                op: DataProc1Op::Clz,
                rd,
                rn,
            }),
            5 => Some(Instr::DataProc1 {
                w: width,
                op: DataProc1Op::Cls,
                rd,
                rn,
            }),
            _ => None,
        }
    }
    // 20b. CRC32{C}{B,H,W,X}
    else if (w & 0x7fe0_e000) == 0x1ac0_4000 {
        let sz_bits = bits(w, 10, 2);
        if sf != (sz_bits == 3) {
            return None;
        }
        Some(Instr::Crc32 {
            is_c: bit(w, 12),
            sz: MemWidth::of_bits(sz_bits),
            rd: Reg::from_zr_bits(bits(w, 0, 5) as u8),
            rn: Reg::from_zr_bits(bits(w, 5, 5) as u8),
            rm: Reg::from_zr_bits(bits(w, 16, 5) as u8),
        })
    }
    // 21. Data-processing (2 source)
    else if (w & 0x7fe0_0000) == 0x1ac0_0000 {
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let opcode = bits(w, 10, 6);
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        let op = match opcode {
            2 => DataProc2Op::Udiv,
            3 => DataProc2Op::Sdiv,
            8 => DataProc2Op::Lslv,
            9 => DataProc2Op::Lsrv,
            10 => DataProc2Op::Asrv,
            11 => DataProc2Op::Rorv,
            _ => return None,
        };
        Some(Instr::DataProc2 {
            w: width,
            op,
            rd,
            rn,
            rm,
        })
    }
    // 22. Data-processing (3 source)
    else if (w & 0x7f00_0000) == 0x1b00_0000 {
        let op31 = bits(w, 21, 3);
        let o0 = bit(w, 15);
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let ra_bits = bits(w, 10, 5) as u8;
        let ra = Reg::from_zr_bits(ra_bits);
        let rn = Reg::from_zr_bits(bits(w, 5, 5) as u8);
        let rd = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        match (sf, op31, o0) {
            (_, 0, false) => Some(Instr::DataProc3 {
                w: width,
                op: DataProc3Op::Madd,
                rd,
                rn,
                rm,
                ra,
            }),
            (_, 0, true) => Some(Instr::DataProc3 {
                w: width,
                op: DataProc3Op::Msub,
                rd,
                rn,
                rm,
                ra,
            }),
            (true, 1, false) => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Smaddl,
                rd,
                rn,
                rm,
                ra,
            }),
            (true, 1, true) => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Smsubl,
                rd,
                rn,
                rm,
                ra,
            }),
            (true, 2, false) if ra_bits == 31 => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Smulh,
                rd,
                rn,
                rm,
                ra: Reg::Xzr,
            }),
            (true, 5, false) => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Umaddl,
                rd,
                rn,
                rm,
                ra,
            }),
            (true, 5, true) => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Umsubl,
                rd,
                rn,
                rm,
                ra,
            }),
            (true, 6, false) if ra_bits == 31 => Some(Instr::DataProc3 {
                w: RegWidth::W64,
                op: DataProc3Op::Umulh,
                rd,
                rn,
                rm,
                ra: Reg::Xzr,
            }),
            _ => None,
        }
    }
    // 22b. LDNP / STNP
    else if (w & 0x7f80_0000) == 0x2800_0000 {
        let is64 = bit(w, 31);
        let scale = if is64 { 3 } else { 2 };
        let sz = if is64 { MemWidth::X64 } else { MemWidth::W32 };
        let offset = sign_extend_u64(bits(w, 15, 7), 7) << scale;
        let t2_bits = bits(w, 10, 5) as u8;
        let n_bits = bits(w, 5, 5) as u8;
        let t_bits = bits(w, 0, 5) as u8;
        let rn = Reg::from_sp_bits(n_bits);
        let rt = Reg::from_zr_bits(t_bits);
        let rt2 = Reg::from_zr_bits(t2_bits);
        if bit(w, 22) {
            if t_bits == t2_bits {
                None
            } else {
                Some(Instr::Ldnp {
                    sz,
                    rn,
                    rt,
                    rt2,
                    offset,
                })
            }
        } else {
            Some(Instr::Stnp {
                sz,
                rn,
                rt,
                rt2,
                offset,
            })
        }
    }
    // 23. LDP / LDPSW / STP
    else if (w & 0x3e00_0000) == 0x2800_0000 {
        let opc = bits(w, 30, 2);
        let mode_bits = bits(w, 23, 2);
        let is_load = bit(w, 22);
        let rt2_bits = bits(w, 10, 5) as u8;
        let rn_bits = bits(w, 5, 5) as u8;
        let rt1_bits = bits(w, 0, 5) as u8;
        let scale = if opc == 2 { 3 } else { 2 };
        let offset = sign_extend_u64(bits(w, 15, 7), 7) << scale;
        let rn = Reg::from_sp_bits(rn_bits);
        let rt1 = Reg::from_zr_bits(rt1_bits);
        let rt2 = Reg::from_zr_bits(rt2_bits);
        let addr = match mode_bits {
            1 => AddrMode::PostIndex(rn, offset),
            2 => AddrMode::Offset(rn, offset),
            3 => AddrMode::PreIndex(rn, offset),
            _ => return None,
        };
        let wb_overlap =
            (mode_bits == 1 || mode_bits == 3) && rn_bits != 31 && (rt1_bits == rn_bits || rt2_bits == rn_bits);
        let load_pair_overlap = is_load && rt1_bits == rt2_bits;
        if wb_overlap || load_pair_overlap {
            return None;
        }
        match (opc, is_load) {
            (0, true) => Some(Instr::Ldp {
                w: RegWidth::W32,
                signed: false,
                rt1,
                rt2,
                addr,
            }),
            (0, false) => Some(Instr::Stp {
                w: RegWidth::W32,
                rt1,
                rt2,
                addr,
            }),
            (1, true) => Some(Instr::Ldp {
                w: RegWidth::W64,
                signed: true,
                rt1,
                rt2,
                addr,
            }),
            (2, true) => Some(Instr::Ldp {
                w: RegWidth::W64,
                signed: false,
                rt1,
                rt2,
                addr,
            }),
            (2, false) => Some(Instr::Stp {
                w: RegWidth::W64,
                rt1,
                rt2,
                addr,
            }),
            _ => None,
        }
    }
    // 23b. PRFM unsigned immediate
    else if (w & 0xffc0_0000) == 0xf980_0000 {
        let offset = (bits(w, 10, 12) as u64) << 3;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        Some(Instr::Prfm {
            prfop: bits(w, 0, 5) as u8,
            addr: AddrMode::Offset(rn, offset),
        })
    }
    // 23c. PRFUM / PRFM reg-offset
    else if (w & 0xffe0_0c00) == 0xf880_0000 {
        let offset = sign_extend_u64(bits(w, 12, 9), 9);
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        Some(Instr::Prfm {
            prfop: bits(w, 0, 5) as u8,
            addr: AddrMode::UnscaledOffset(rn, offset),
        })
    } else if (w & 0xffe0_0c00) == 0xf8a0_0800 {
        let ext_bits = bits(w, 13, 3);
        if (ext_bits & 2) == 0 {
            return None;
        }
        let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
        let ext = ExtendType::of_bits(ext_bits);
        let amount = if bit(w, 12) { 3 } else { 0 };
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        Some(Instr::Prfm {
            prfop: bits(w, 0, 5) as u8,
            addr: AddrMode::RegOffset(rn, rm, ext, amount),
        })
    }
    // 23d. LSE Atomic RMW / SWP / LDAPR
    else if (w & 0x3f20_0c00) == 0x3820_0000 {
        let sz = MemWidth::of_bits(bits(w, 30, 2));
        let acq = bit(w, 23);
        let rel = bit(w, 22);
        let rs_bits = bits(w, 16, 5) as u8;
        let o3 = bit(w, 15);
        let opc = bits(w, 12, 3);
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let rt = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        if !o3 {
            Some(Instr::AtomicRmw {
                op: AtomicOp::of_bits(opc),
                sz,
                acq,
                rel,
                rs: Reg::from_zr_bits(rs_bits),
                rn,
                rt,
            })
        } else if opc == 0 {
            Some(Instr::AtomicRmw {
                op: AtomicOp::Swp,
                sz,
                acq,
                rel,
                rs: Reg::from_zr_bits(rs_bits),
                rn,
                rt,
            })
        } else if opc == 4 && acq && !rel && rs_bits == 31 {
            Some(Instr::Ldapr { sz, rn, rt })
        } else {
            None
        }
    }
    // 23e. LDAPUR* / STLUR*
    else if (w & 0x3f20_0c00) == 0x1900_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        if (size_bits == 3 && (opc & 2) != 0) || (size_bits == 2 && opc == 3) {
            return None;
        }
        Some(Instr::LdapurStlur {
            sz: MemWidth::of_bits(size_bits),
            opc: opc as u8,
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
            offset: sign_extend_u64(bits(w, 12, 9), 9),
        })
    }
    // 24. Load/store register (unsigned immediate)
    else if (w & 0x3f00_0000) == 0x3900_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let offset = (bits(w, 10, 12) as u64) << size_bits;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let rt = Reg::from_zr_bits(bits(w, 0, 5) as u8);
        mk_load_store_inst(size_bits, opc, rt, AddrMode::Offset(rn, offset))
    }
    // 25. Load/store register (unscaled / pre-index / post-index / reg-offset)
    else if (w & 0x3f00_0000) == 0x3800_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let rn_bits = bits(w, 5, 5) as u8;
        let rt_bits = bits(w, 0, 5) as u8;
        let rn = Reg::from_sp_bits(rn_bits);
        let rt = Reg::from_zr_bits(rt_bits);
        if !bit(w, 21) {
            let offset = sign_extend_u64(bits(w, 12, 9), 9);
            let mode2 = bits(w, 10, 2);
            let wb_overlap = (mode2 == 1 || mode2 == 3) && rn_bits != 31 && rt_bits == rn_bits;
            if wb_overlap {
                return None;
            }
            match mode2 {
                0 => mk_load_store_inst(size_bits, opc, rt, AddrMode::UnscaledOffset(rn, offset)),
                1 => mk_load_store_inst(size_bits, opc, rt, AddrMode::PostIndex(rn, offset)),
                3 => mk_load_store_inst(size_bits, opc, rt, AddrMode::PreIndex(rn, offset)),
                _ => None,
            }
        } else if bits(w, 10, 2) == 2 {
            let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
            let ext_bits = bits(w, 13, 3);
            let ext = ExtendType::of_bits(ext_bits);
            let s_bit = bit(w, 12);
            if (ext_bits & 2) == 0 || (size_bits == 0 && s_bit) {
                return None;
            }
            let amount = if s_bit { size_bits as usize } else { 0 };
            mk_load_store_inst(size_bits, opc, rt, AddrMode::RegOffset(rn, rm, ext, amount))
        } else {
            None
        }
    }
    // 25b. Load register (literal)
    else if (w & 0x3f00_0000) == 0x1800_0000 {
        let opc = bits(w, 30, 2);
        let offset = sign_extend_u64(bits(w, 5, 19), 19) << 2;
        let rt_bits = bits(w, 0, 5) as u8;
        let rt = Reg::from_zr_bits(rt_bits);
        match opc {
            0 => Some(Instr::LdrLit {
                w: RegWidth::W32,
                signed: false,
                rt,
                offset,
            }),
            1 => Some(Instr::LdrLit {
                w: RegWidth::W64,
                signed: false,
                rt,
                offset,
            }),
            2 => Some(Instr::LdrLit {
                w: RegWidth::W64,
                signed: true,
                rt,
                offset,
            }),
            _ => Some(Instr::PrfmLit {
                prfop: rt_bits,
                offset,
            }),
        }
    }
    // 25c. SIMD/FP PC-relative literal load
    else if (w & 0x3f00_0000) == 0x1c00_0000 {
        let offset = sign_extend_u64(bits(w, 5, 19), 19) << 2;
        let vt = bits(w, 0, 5) as u8;
        let sz = match bits(w, 30, 2) {
            0 => SimdMemSize::S32,
            1 => SimdMemSize::D64,
            2 => SimdMemSize::Q128,
            _ => return None,
        };
        Some(Instr::LdrSimdLit { sz, vt, offset })
    }
    // 26a. LDAR / STLR
    else if (w & 0x3fbf_fc00) == 0x089f_fc00 {
        Some(Instr::LdarStlr {
            sz: MemWidth::of_bits(bits(w, 30, 2)),
            is_load: bit(w, 22),
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
        })
    }
    // 26b. LDXR / LDAXR
    else if (w & 0x3fff_7c00) == 0x085f_7c00 {
        Some(Instr::Ldxr {
            sz: MemWidth::of_bits(bits(w, 30, 2)),
            acq: bit(w, 15),
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
        })
    }
    // 26c. STXR / STLXR
    else if (w & 0x3fe0_7c00) == 0x0800_7c00 {
        let rs_bits = bits(w, 16, 5) as u8;
        let rn_bits = bits(w, 5, 5) as u8;
        let rt_bits = bits(w, 0, 5) as u8;
        if rs_bits == rt_bits || (rs_bits == rn_bits && rn_bits != 31) {
            return None;
        }
        Some(Instr::Stxr {
            sz: MemWidth::of_bits(bits(w, 30, 2)),
            rel: bit(w, 15),
            rs: Reg::from_zr_bits(rs_bits),
            rn: Reg::from_sp_bits(rn_bits),
            rt: Reg::from_zr_bits(rt_bits),
        })
    }
    // 26d. LDXP / LDAXP
    else if (w & 0xbfff_0000) == 0x887f_0000 {
        let sz = if bit(w, 30) {
            MemWidth::X64
        } else {
            MemWidth::W32
        };
        let t2_bits = bits(w, 10, 5) as u8;
        let t_bits = bits(w, 0, 5) as u8;
        if t_bits == t2_bits {
            return None;
        }
        Some(Instr::Ldxp {
            sz,
            acq: bit(w, 15),
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(t_bits),
            rt2: Reg::from_zr_bits(t2_bits),
        })
    }
    // 26e. STXP / STLXP
    else if (w & 0xbfe0_0000) == 0x8820_0000 {
        let s_bits = bits(w, 16, 5) as u8;
        let t2_bits = bits(w, 10, 5) as u8;
        let n_bits = bits(w, 5, 5) as u8;
        let t_bits = bits(w, 0, 5) as u8;
        if s_bits == t_bits || s_bits == t2_bits || (s_bits == n_bits && n_bits != 31) {
            return None;
        }
        let sz = if bit(w, 30) {
            MemWidth::X64
        } else {
            MemWidth::W32
        };
        Some(Instr::Stxp {
            sz,
            rel: bit(w, 15),
            rs: Reg::from_zr_bits(s_bits),
            rn: Reg::from_sp_bits(n_bits),
            rt: Reg::from_zr_bits(t_bits),
            rt2: Reg::from_zr_bits(t2_bits),
        })
    }
    // 26f. CAS{A}{L}{B,H}
    else if (w & 0x3fa0_7c00) == 0x08a0_7c00 {
        Some(Instr::Cas {
            sz: MemWidth::of_bits(bits(w, 30, 2)),
            acq: bit(w, 22),
            rel: bit(w, 15),
            rs: Reg::from_zr_bits(bits(w, 16, 5) as u8),
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
        })
    }
    // 26g. CASP{A}{L}
    else if (w & 0xbfa0_7c00) == 0x0820_7c00 {
        let s_bits = bits(w, 16, 5) as u8;
        let t_bits = bits(w, 0, 5) as u8;
        if (s_bits & 1) != 0 || (t_bits & 1) != 0 {
            return None;
        }
        let sz = if bit(w, 30) {
            MemWidth::X64
        } else {
            MemWidth::W32
        };
        Some(Instr::Casp {
            sz,
            acq: bit(w, 22),
            rel: bit(w, 15),
            rs: Reg::from_zr_bits(s_bits),
            rs2: Reg::from_zr_bits((s_bits + 1) & 0x1f),
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            rt: Reg::from_zr_bits(t_bits),
            rt2: Reg::from_zr_bits((t_bits + 1) & 0x1f),
        })
    }
    // 27. MRS / MSR
    else if (w & 0xffd0_0000) == 0xd510_0000 {
        Some(Instr::SysReg {
            is_read: bit(w, 21),
            sysreg: bits(w, 5, 15) as u16,
            rt: Reg::from_zr_bits(bits(w, 0, 5) as u8),
        })
    }
    // 28. Barrier (DMB / DSB / ISB / CLREX)
    else if (w & 0xffff_f01f) == 0xd503_301f {
        let op2 = bits(w, 5, 3) as u8;
        if matches!(op2, 2 | 4 | 5 | 6) {
            Some(Instr::Barrier {
                crm: bits(w, 8, 4) as u8,
                op2,
            })
        } else {
            None
        }
    }
    // 28a. MSR DIT, #imm4
    else if (w & 0xffff_f0ff) == 0xd503_405f {
        Some(Instr::MsrDitImm {
            imm4: bits(w, 8, 4) as u8,
        })
    }
    // 28b. SIMD LDNP / STNP
    else if (w & 0x3f80_0000) == 0x2c00_0000 {
        let (sz, scale) = match bits(w, 30, 2) {
            0 => (SimdMemSize::S32, 2),
            1 => (SimdMemSize::D64, 3),
            2 => (SimdMemSize::Q128, 4),
            _ => return None,
        };
        let offset = sign_extend_u64(bits(w, 15, 7), 7) << scale;
        let vt2 = bits(w, 10, 5) as u8;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let vt1 = bits(w, 0, 5) as u8;
        if bit(w, 22) {
            if vt1 == vt2 {
                None
            } else {
                Some(Instr::LdnpSimd {
                    sz,
                    vt1,
                    vt2,
                    rn,
                    offset,
                })
            }
        } else {
            Some(Instr::StnpSimd {
                sz,
                vt1,
                vt2,
                rn,
                offset,
            })
        }
    }
    // 29. SIMD LDP / STP
    else if (w & 0x3e00_0000) == 0x2c00_0000 {
        let (sz, scale) = match bits(w, 30, 2) {
            0 => (SimdMemSize::S32, 2),
            1 => (SimdMemSize::D64, 3),
            2 => (SimdMemSize::Q128, 4),
            _ => return None,
        };
        let mode_bits = bits(w, 23, 2);
        let is_load = bit(w, 22);
        let offset = sign_extend_u64(bits(w, 15, 7), 7) << scale;
        let vt2 = bits(w, 10, 5) as u8;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let vt1 = bits(w, 0, 5) as u8;
        let addr = match mode_bits {
            1 => AddrMode::PostIndex(rn, offset),
            2 => AddrMode::Offset(rn, offset),
            3 => AddrMode::PreIndex(rn, offset),
            _ => return None,
        };
        if is_load {
            if vt1 == vt2 {
                None
            } else {
                Some(Instr::LdpSimd { sz, vt1, vt2, addr })
            }
        } else {
            Some(Instr::StpSimd { sz, vt1, vt2, addr })
        }
    }
    // 30. SIMD LDR / STR (unsigned immediate)
    else if (w & 0x3f00_0000) == 0x3d00_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let (is_load, sz, scale) = decode_simd_load_store_type(size_bits, opc)?;
        let offset = (bits(w, 10, 12) as u64) << scale;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let vt = bits(w, 0, 5) as u8;
        let addr = AddrMode::Offset(rn, offset);
        if is_load {
            Some(Instr::LdrSimd { sz, vt, addr })
        } else {
            Some(Instr::StrSimd { sz, vt, addr })
        }
    }
    // 31. SIMD LDR / STR (unscaled / pre-index / post-index / reg-offset)
    else if (w & 0x3f00_0000) == 0x3c00_0000 {
        let size_bits = bits(w, 30, 2);
        let opc = bits(w, 22, 2);
        let (is_load, sz, scale) = decode_simd_load_store_type(size_bits, opc)?;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let vt = bits(w, 0, 5) as u8;
        let addr = if !bit(w, 21) {
            let offset = sign_extend_u64(bits(w, 12, 9), 9);
            match bits(w, 10, 2) {
                0 => AddrMode::UnscaledOffset(rn, offset),
                1 => AddrMode::PostIndex(rn, offset),
                3 => AddrMode::PreIndex(rn, offset),
                _ => return None,
            }
        } else if bits(w, 10, 2) == 2 {
            let rm = Reg::from_zr_bits(bits(w, 16, 5) as u8);
            let ext_bits = bits(w, 13, 3);
            let ext = ExtendType::of_bits(ext_bits);
            let s_bit = bit(w, 12);
            if (ext_bits & 2) == 0 || (scale == 0 && s_bit) {
                return None;
            }
            let amount = if s_bit { scale } else { 0 };
            AddrMode::RegOffset(rn, rm, ext, amount)
        } else {
            return None;
        };
        if is_load {
            Some(Instr::LdrSimd { sz, vt, addr })
        } else {
            Some(Instr::StrSimd { sz, vt, addr })
        }
    }
    // 31b. SIMD LD1-LD4 / ST1-ST4 (multiple structures)
    else if (w & 0xbfbf_0000) == 0x0c00_0000 || (w & 0xbfa0_0000) == 0x0c80_0000 {
        let is_load = bit(w, 22);
        let q = bit(w, 30);
        let size = bits(w, 10, 2) as u8;
        let rn = Reg::from_sp_bits(bits(w, 5, 5) as u8);
        let post_idx = bit(w, 23);
        let rm = bits(w, 16, 5) as u8;
        let vt = bits(w, 0, 5) as u8;
        match bits(w, 12, 4) {
            7 => Some(Instr::SimdLdSt1Multi {
                is_load,
                q,
                size,
                nreg: 1,
                rn,
                post_idx,
                rm,
                vt,
            }),
            10 => Some(Instr::SimdLdSt1Multi {
                is_load,
                q,
                size,
                nreg: 2,
                rn,
                post_idx,
                rm,
                vt,
            }),
            6 => Some(Instr::SimdLdSt1Multi {
                is_load,
                q,
                size,
                nreg: 3,
                rn,
                post_idx,
                rm,
                vt,
            }),
            2 => Some(Instr::SimdLdSt1Multi {
                is_load,
                q,
                size,
                nreg: 4,
                rn,
                post_idx,
                rm,
                vt,
            }),
            8 if !(size == 3 && !q) => Some(Instr::SimdLdStMulti {
                is_load,
                q,
                size,
                selem: 2,
                rn,
                post_idx,
                rm,
                vt,
            }),
            4 if !(size == 3 && !q) => Some(Instr::SimdLdStMulti {
                is_load,
                q,
                size,
                selem: 3,
                rn,
                post_idx,
                rm,
                vt,
            }),
            0 if !(size == 3 && !q) => Some(Instr::SimdLdStMulti {
                is_load,
                q,
                size,
                selem: 4,
                rn,
                post_idx,
                rm,
                vt,
            }),
            _ => None,
        }
    }
    // 31c. SIMD LD1R-LD4R
    else if (w & 0xbfdf_d000) == 0x0d40_c000 || (w & 0xbfc0_d000) == 0x0dc0_c000 {
        let selem = match (bit(w, 13), bit(w, 21)) {
            (false, false) => 1,
            (false, true) => 2,
            (true, false) => 3,
            (true, true) => 4,
        };
        Some(Instr::SimdLdReplicate {
            selem,
            q: bit(w, 30),
            size: bits(w, 10, 2) as u8,
            rn: Reg::from_sp_bits(bits(w, 5, 5) as u8),
            post_idx: bit(w, 23),
            rm: bits(w, 16, 5) as u8,
            vt: bits(w, 0, 5) as u8,
        })
    }
    // 33. AES
    else if (w & 0xffff_cc00) == 0x4e28_4800 {
        Some(Instr::Aes {
            op: AesOp::of_bits(bits(w, 12, 2)),
            rd: bits(w, 0, 5) as u8,
            rn: bits(w, 5, 5) as u8,
        })
    }
    // 34. FMOV / UCVTF / FCVT (GPR <-> SIMD/FP scalar)
    else if (w & 0x7f20_fc00) == 0x1e20_0000 {
        Some(Instr::FmovGprVec {
            sf: bit(w, 31),
            ftype: bits(w, 22, 2) as u8,
            rmode: bits(w, 19, 2) as u8,
            opcode: bits(w, 16, 3) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35. SIMD Modified Immediate & Shift by Immediate
    else if (w & 0x9f80_0400) == 0x0f00_0400 {
        Some(Instr::SimdImmShift {
            q: bit(w, 30),
            op: bit(w, 29),
            immh: bits(w, 19, 4) as u8,
            immb: bits(w, 16, 3) as u8,
            opcode: bits(w, 11, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35b. SIMD TBL / TBX
    else if (w & 0xbfe0_8c00) == 0x0e00_0000 {
        Some(Instr::SimdTbl {
            q: bit(w, 30),
            rm: bits(w, 16, 5) as u8,
            len: bits(w, 13, 2) as u8,
            is_tbx: bit(w, 12),
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35c. SIMD scalar ADDP Dd, Vn.2D
    else if (w & 0xffff_fc00) == 0x5ef1_b800 {
        Some(Instr::SimdAddpScalar {
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35f. SIMD scalar FABD Sd, Sn, Sm / Dd, Dn, Dm
    else if (w & 0xffa0_fc00) == 0x7ea0_d400 {
        Some(Instr::SimdFabdScalar {
            is64: bit(w, 22),
            rm: bits(w, 16, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35g. SIMD scalar SCVTF / UCVTF Sd, Sn / Dd, Dn
    else if (w & 0xdfbf_fc00) == 0x5e21_d800 {
        Some(Instr::SimdIntToFpScalar {
            unsigned: bit(w, 29),
            is64: bit(w, 22),
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 35h. SIMD scalar FCVTZS / FCVTZU Sd, Sn / Dd, Dn
    else if (w & 0xdfbf_fc00) == 0x5ea1_b800 {
        Some(Instr::SimdFpToIntScalar {
            unsigned: bit(w, 29),
            is64: bit(w, 22),
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 36. SIMD Copy / DUP / INS / UMOV / SMOV
    else if (w & 0x9fe0_8400) == 0x0e00_0400 {
        Some(Instr::SimdInsDup {
            q: bit(w, 30),
            op: bit(w, 29),
            imm5: bits(w, 16, 5) as u8,
            imm4: bits(w, 11, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 37. SIMD Three Same
    else if (w & 0x9f20_0400) == 0x0e20_0400 {
        Some(Instr::SimdThreeSame {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            opcode: bits(w, 11, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 38. SIMD Two-Reg Misc
    else if (w & 0x9f3e_0c00) == 0x0e20_0800 {
        Some(Instr::SimdTwoRegMisc {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            opcode: bits(w, 12, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 39. SIMD Across Lanes
    else if (w & 0x9f3e_0c00) == 0x0e30_0800 {
        Some(Instr::SimdAcrossLanes {
            q: bit(w, 30),
            u: bit(w, 29),
            size: bits(w, 22, 2) as u8,
            opcode: bits(w, 12, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 40. SIMD Permute
    else if (w & 0xbf20_8c00) == 0x0e00_0800 {
        Some(Instr::SimdPermute {
            q: bit(w, 30),
            size: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            opcode: bits(w, 12, 3) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 41. SIMD Extract (EXT)
    else if (w & 0xbfe0_8400) == 0x2e00_0000 {
        Some(Instr::SimdExt {
            q: bit(w, 30),
            rm: bits(w, 16, 5) as u8,
            imm4: bits(w, 11, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 41b. SIMD PMULL / PMULL2
    else if (w & 0xbf20_fc00) == 0x0e20_e000 {
        let size = bits(w, 22, 2);
        if size == 0 || size == 3 {
            Some(Instr::SimdPmull {
                q: bit(w, 30),
                is_64: size == 3,
                rm: bits(w, 16, 5) as u8,
                rn: bits(w, 5, 5) as u8,
                rd: bits(w, 0, 5) as u8,
            })
        } else {
            None
        }
    }
    // 41d. Crypto SHA1/SHA256 3-register
    else if (w & 0xffe0_8c00) == 0x5e00_0000 {
        let opcode = bits(w, 12, 3) as u8;
        if opcode != 7 {
            Some(Instr::CryptoSha3Reg {
                opcode,
                rm: bits(w, 16, 5) as u8,
                rn: bits(w, 5, 5) as u8,
                rd: bits(w, 0, 5) as u8,
            })
        } else {
            None
        }
    }
    // 42. Scalar FP Data-Processing (1 source)
    else if (w & 0xff20_7c00) == 0x1e20_4000 {
        Some(Instr::FpDataProc1 {
            ftype: bits(w, 22, 2) as u8,
            opcode: bits(w, 15, 6) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 43. Scalar FP Data-Processing (2 source)
    else if (w & 0xff20_0c00) == 0x1e20_0800 {
        Some(Instr::FpDataProc2 {
            ftype: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            opcode: bits(w, 12, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 44. Scalar FP Compare
    else if (w & 0xff20_3c00) == 0x1e20_2000 {
        Some(Instr::FpCompare {
            ftype: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            op: bits(w, 14, 2) as u8,
            rn: bits(w, 5, 5) as u8,
            opcode2: bits(w, 0, 5) as u8,
        })
    }
    // 45. Scalar FP Immediate
    else if (w & 0xff20_1fe0) == 0x1e20_1000 {
        Some(Instr::FpImm {
            ftype: bits(w, 22, 2) as u8,
            imm8: bits(w, 13, 8) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 46. Scalar FP Conditional Compare
    else if (w & 0xff20_0c00) == 0x1e20_0400 {
        Some(Instr::FpCondCompare {
            ftype: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            cond: bits(w, 12, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            op: bit(w, 4),
            nzcv: bits(w, 0, 4) as u8,
        })
    }
    // 47. Scalar FP Conditional Select (FCSEL)
    else if (w & 0xff20_0c00) == 0x1e20_0c00 {
        Some(Instr::FpCondSelect {
            ftype: bits(w, 22, 2) as u8,
            rm: bits(w, 16, 5) as u8,
            cond: bits(w, 12, 4) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 48. Scalar FP Data-Processing (3 source)
    else if (w & 0xff00_0000) == 0x1f00_0000 {
        Some(Instr::FpDataProc3 {
            ftype: bits(w, 22, 2) as u8,
            o1: bit(w, 21),
            rm: bits(w, 16, 5) as u8,
            o0: bit(w, 15),
            ra: bits(w, 10, 5) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    }
    // 49. Scalar FP Fixed-Point Conversion
    else if (w & 0x7f20_0000) == 0x1e00_0000 {
        Some(Instr::FpFixedConv {
            sf: bit(w, 31),
            ftype: bits(w, 22, 2) as u8,
            rmode: bits(w, 19, 2) as u8,
            opcode: bits(w, 16, 3) as u8,
            scale: bits(w, 10, 6) as u8,
            rn: bits(w, 5, 5) as u8,
            rd: bits(w, 0, 5) as u8,
        })
    } else {
        None
    }
}

// ============================================================================
// Relocation Kinds, Patching, & Relaxable-Pair Predicates
// ============================================================================

/// AArch64 static ELF relocation kind (`Arm64.Obj.RelocKind`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RelocKind {
    Call26,
    Jump26,
    AdrpHi21,
    AdrpHi21Nc,
    AddLo12,
    Ldst8Lo12,
    Ldst16Lo12,
    Ldst32Lo12,
    Ldst64Lo12,
    Ldst128Lo12,
    Condbr19,
    Tstbr14,
    LdPrelLo19,
    AdrPrelLo21,
    Prel32,
    Abs64,
    Abs32,
    AdrGotPage,
    Ld64GotLo12Nc,
    TlsieAdrGottprelPage21,
    TlsieLd64GottprelLo12Nc,
    TlsdescAdrPage21,
    TlsdescLd64Lo12,
    TlsdescAddLo12,
    TlsdescCall,
    TlsleAddTprelHi12,
    TlsleAddTprelLo12,
    TlsleAddTprelLo12Nc,
    TlsleLdst8TprelLo12Nc,
    TlsleLdst16TprelLo12Nc,
    TlsleLdst32TprelLo12Nc,
    TlsleLdst64TprelLo12Nc,
    TlsleLdst128TprelLo12Nc,
    TlsleMovwTprelG1,
    TlsleMovwTprelG1Nc,
    TlsleMovwTprelG0,
    TlsleMovwTprelG0Nc,
}

impl RelocKind {
    pub fn lo12_scale(self) -> Option<usize> {
        match self {
            RelocKind::Ldst8Lo12 => Some(0),
            RelocKind::Ldst16Lo12 => Some(1),
            RelocKind::Ldst32Lo12 => Some(2),
            RelocKind::Ldst64Lo12 => Some(3),
            RelocKind::Ldst128Lo12 => Some(4),
            _ => None,
        }
    }

    pub fn from_lean_name(s: &str) -> Option<Self> {
        let s = s.strip_prefix('.').unwrap_or(s);
        Some(match s {
            "call26" => RelocKind::Call26,
            "jump26" => RelocKind::Jump26,
            "adrpHi21" => RelocKind::AdrpHi21,
            "adrpHi21Nc" => RelocKind::AdrpHi21Nc,
            "addLo12" => RelocKind::AddLo12,
            "ldst8Lo12" => RelocKind::Ldst8Lo12,
            "ldst16Lo12" => RelocKind::Ldst16Lo12,
            "ldst32Lo12" => RelocKind::Ldst32Lo12,
            "ldst64Lo12" => RelocKind::Ldst64Lo12,
            "ldst128Lo12" => RelocKind::Ldst128Lo12,
            "condbr19" => RelocKind::Condbr19,
            "tstbr14" => RelocKind::Tstbr14,
            "ldPrelLo19" => RelocKind::LdPrelLo19,
            "adrPrelLo21" => RelocKind::AdrPrelLo21,
            "prel32" => RelocKind::Prel32,
            "abs64" => RelocKind::Abs64,
            "abs32" => RelocKind::Abs32,
            "adrGotPage" => RelocKind::AdrGotPage,
            "ld64GotLo12Nc" => RelocKind::Ld64GotLo12Nc,
            "tlsieAdrGottprelPage21" => RelocKind::TlsieAdrGottprelPage21,
            "tlsieLd64GottprelLo12Nc" => RelocKind::TlsieLd64GottprelLo12Nc,
            "tlsdescAdrPage21" => RelocKind::TlsdescAdrPage21,
            "tlsdescLd64Lo12" => RelocKind::TlsdescLd64Lo12,
            "tlsdescAddLo12" => RelocKind::TlsdescAddLo12,
            "tlsdescCall" => RelocKind::TlsdescCall,
            "tlsleAddTprelHi12" => RelocKind::TlsleAddTprelHi12,
            "tlsleAddTprelLo12" => RelocKind::TlsleAddTprelLo12,
            "tlsleAddTprelLo12Nc" => RelocKind::TlsleAddTprelLo12Nc,
            "tlsleLdst8TprelLo12Nc" => RelocKind::TlsleLdst8TprelLo12Nc,
            "tlsleLdst16TprelLo12Nc" => RelocKind::TlsleLdst16TprelLo12Nc,
            "tlsleLdst32TprelLo12Nc" => RelocKind::TlsleLdst32TprelLo12Nc,
            "tlsleLdst64TprelLo12Nc" => RelocKind::TlsleLdst64TprelLo12Nc,
            "tlsleLdst128TprelLo12Nc" => RelocKind::TlsleLdst128TprelLo12Nc,
            "tlsleMovwTprelG1" => RelocKind::TlsleMovwTprelG1,
            "tlsleMovwTprelG1Nc" => RelocKind::TlsleMovwTprelG1Nc,
            "tlsleMovwTprelG0" => RelocKind::TlsleMovwTprelG0,
            "tlsleMovwTprelG0Nc" => RelocKind::TlsleMovwTprelG0Nc,
            _ => return None,
        })
    }
}

/// One relocation site inside a `CodeAtom` (`AtomSep.ObjLink.RelocSite`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocSite {
    pub offset: usize,
    pub kind: RelocKind,
    pub target: TargetRef,
    pub addend: i64,
}

#[inline]
pub const fn page_of(addr: u64) -> u64 {
    addr & 0xffff_ffff_ffff_f000
}

#[inline]
pub const fn in_signed(d: u64, lo: i128, hi: i128) -> bool {
    let s = (d as i64) as i128;
    s >= lo && s < hi
}

#[inline]
pub const fn branch_in_range_bv(place: u64, target: u64) -> bool {
    let d = target.wrapping_sub(place);
    (d & 3) == 0 && in_signed(d, -(1i128 << 27), 1i128 << 27)
}

#[inline]
pub const fn adrp_in_range_bv(place: u64, target: u64) -> bool {
    let pg = page_of(target).wrapping_sub(page_of(place));
    in_signed(pg, -(1i128 << 32), 1i128 << 32)
}

#[inline]
pub const fn lo12_aligned_bv(scale: usize, target: u64) -> bool {
    let mask = match scale {
        0 => 0,
        1 => 1,
        2 => 3,
        3 => 7,
        _ => 15,
    };
    (target & mask) == 0
}

#[inline]
pub const fn branch_word(w: u32, place: u64, target: u64) -> u32 {
    let imm26 = ((target.wrapping_sub(place) >> 2) as u32) & 0x03ff_ffff;
    (w & 0xfc00_0000) | imm26
}

#[inline]
pub const fn adrp_word(w: u32, place: u64, target: u64) -> u32 {
    let pg_off = page_of(target).wrapping_sub(page_of(place));
    let immlo = ((pg_off >> 12) as u32) & 0x3;
    let immhi = ((pg_off >> 14) as u32) & 0x7_ffff;
    (w & 0x9f00_001f) | (immlo << 29) | (immhi << 5)
}

#[inline]
pub const fn lo12_word(scale: usize, w: u32, target: u64) -> u32 {
    let imm12 = (((target & 0xfff) >> scale) as u32) & 0xfff;
    (w & 0xffc0_03ff) | (imm12 << 10)
}

#[inline]
pub const fn is_adrp_word(w: u32) -> bool {
    (w & 0x9f00_0000) == 0x9000_0000
}

#[inline]
pub const fn is_add_imm64_word(w: u32) -> bool {
    (w & 0xffc0_0000) == 0x9100_0000
}

#[inline]
pub const fn is_ldr64_unsigned_word(w: u32) -> bool {
    (w & 0xffc0_0000) == 0xf940_0000
}

pub fn reloc_site_at(relocs: &[RelocSite], off: usize) -> Option<&RelocSite> {
    relocs.iter().find(|r| r.offset == off)
}

pub fn relaxable_adrp_add_at<'a>(
    bytes: &[u8],
    relocs: &'a [RelocSite],
    off: usize,
) -> Option<(u32, &'a RelocSite)> {
    let r1 = reloc_site_at(relocs, off)?;
    let r2 = reloc_site_at(relocs, off + 4)?;
    if r1.kind != RelocKind::AdrpHi21
        || r2.kind != RelocKind::AddLo12
        || r1.target != r2.target
        || r1.addend != r2.addend
    {
        return None;
    }
    let w0 = word32_le(bytes, off)?;
    let w1 = word32_le(bytes, off + 4)?;
    let rd = w0 & 0x1f;
    if is_adrp_word(w0)
        && is_add_imm64_word(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

pub fn relaxable_got_pair_at<'a>(
    bytes: &[u8],
    relocs: &'a [RelocSite],
    off: usize,
) -> Option<(u32, &'a RelocSite)> {
    let r1 = reloc_site_at(relocs, off)?;
    let r2 = reloc_site_at(relocs, off + 4)?;
    if r1.kind != RelocKind::AdrGotPage
        || r2.kind != RelocKind::Ld64GotLo12Nc
        || r1.addend != 0
        || r2.addend != 0
        || r1.target != r2.target
    {
        return None;
    }
    let w0 = word32_le(bytes, off)?;
    let w1 = word32_le(bytes, off + 4)?;
    let rd = w0 & 0x1f;
    if is_adrp_word(w0)
        && is_ldr64_unsigned_word(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

pub fn relaxable_tls_ie_pair_at<'a>(
    bytes: &[u8],
    relocs: &'a [RelocSite],
    off: usize,
) -> Option<(u32, &'a RelocSite)> {
    let r1 = reloc_site_at(relocs, off)?;
    let r2 = reloc_site_at(relocs, off + 4)?;
    if r1.kind != RelocKind::TlsieAdrGottprelPage21
        || r2.kind != RelocKind::TlsieLd64GottprelLo12Nc
        || r1.addend != 0
        || r2.addend != 0
        || r1.target != r2.target
    {
        return None;
    }
    let w0 = word32_le(bytes, off)?;
    let w1 = word32_le(bytes, off + 4)?;
    let rd = w0 & 0x1f;
    if is_adrp_word(w0)
        && is_ldr64_unsigned_word(w1)
        && rd == (w1 & 0x1f)
        && rd == ((w1 >> 5) & 0x1f)
        && rd != 0x1f
    {
        Some((rd, r1))
    } else {
        None
    }
}

pub fn is_standalone_reloc_offset(bytes: &[u8], relocs: &[RelocSite], off: usize) -> bool {
    let starts_here = relaxable_adrp_add_at(bytes, relocs, off).is_some()
        || relaxable_got_pair_at(bytes, relocs, off).is_some()
        || relaxable_tls_ie_pair_at(bytes, relocs, off).is_some();
    if starts_here {
        return false;
    }
    if off >= 4 {
        let prev = off - 4;
        if relaxable_adrp_add_at(bytes, relocs, prev).is_some()
            || relaxable_got_pair_at(bytes, relocs, prev).is_some()
            || relaxable_tls_ie_pair_at(bytes, relocs, prev).is_some()
        {
            return false;
        }
    }
    true
}

pub fn tls_desc_seq_at<'a>(relocs: &'a [RelocSite], off: usize) -> Option<&'a RelocSite> {
    let r0 = reloc_site_at(relocs, off)?;
    let r1 = reloc_site_at(relocs, off + 4)?;
    let r2 = reloc_site_at(relocs, off + 8)?;
    let r3 = reloc_site_at(relocs, off + 12)?;
    if r0.kind == RelocKind::TlsdescAdrPage21
        && r1.kind == RelocKind::TlsdescLd64Lo12
        && r2.kind == RelocKind::TlsdescAddLo12
        && r3.kind == RelocKind::TlsdescCall
        && r1.target == r0.target
        && r1.addend == r0.addend
    {
        Some(r0)
    } else {
        None
    }
}

/// Concrete ELF relocation word patcher matching `relocExpectedWord?`.
pub fn reloc_expected_word(
    atom_id: &AtomId,
    pl: &LinkPlacement,
    pc: u64,
    off: usize,
    w0: u32,
    r: &RelocSite,
) -> Option<u32> {
    let t = pl.resolve_target(&r.target, r.addend);
    match r.kind {
        RelocKind::Call26 | RelocKind::Jump26 => {
            if pl.is_undef_weak_target(&r.target) {
                return None;
            }
            let dest = pl.veneer_at(atom_id, off).unwrap_or(t);
            if branch_in_range_bv(pc, dest) {
                Some(branch_word(w0, pc, dest))
            } else {
                None
            }
        }
        RelocKind::AdrpHi21 => {
            if adrp_in_range_bv(pc, t) {
                Some(adrp_word(w0, pc, t))
            } else {
                None
            }
        }
        RelocKind::AdrpHi21Nc => Some(adrp_word(w0, pc, t)),
        RelocKind::AddLo12 | RelocKind::Ldst8Lo12 => Some(lo12_word(0, w0, t)),
        RelocKind::Ldst16Lo12 => {
            if lo12_aligned_bv(1, t) {
                Some(lo12_word(1, w0, t))
            } else {
                None
            }
        }
        RelocKind::Ldst32Lo12 => {
            if lo12_aligned_bv(2, t) {
                Some(lo12_word(2, w0, t))
            } else {
                None
            }
        }
        RelocKind::Ldst64Lo12 => {
            if lo12_aligned_bv(3, t) {
                Some(lo12_word(3, w0, t))
            } else {
                None
            }
        }
        RelocKind::Ldst128Lo12 => {
            if lo12_aligned_bv(4, t) {
                Some(lo12_word(4, w0, t))
            } else {
                None
            }
        }
        RelocKind::AdrGotPage => {
            let g = pl.got_slot_addr(&r.target);
            if adrp_in_range_bv(pc, g) {
                Some(adrp_word(w0, pc, g))
            } else {
                None
            }
        }
        RelocKind::Ld64GotLo12Nc => {
            let g = pl.got_slot_addr(&r.target);
            if lo12_aligned_bv(3, g) {
                Some(lo12_word(3, w0, g))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Decode a concrete ELF instruction word at `off` under `pl`, matching `concreteInsnAt?`.
pub fn concrete_insn_at(
    atom_id: &AtomId,
    bytes: &[u8],
    relocs: &[RelocSite],
    pl: &LinkPlacement,
    off: usize,
) -> Option<Instr> {
    if off % 4 != 0 || off + 4 > bytes.len() {
        return None;
    }
    let w0 = word32_le(bytes, off)?;
    match reloc_site_at(relocs, off) {
        None => decode(w0),
        Some(r) => {
            if is_standalone_reloc_offset(bytes, relocs, off) {
                let pc = pl.atom_addr(atom_id).wrapping_add(off as u64);
                let w_exp = reloc_expected_word(atom_id, pl, pc, off, w0, r)?;
                decode(w_exp)
            } else {
                None
            }
        }
    }
}

// ============================================================================
// `*BinPlacement.lean` Decision-Tree Parser & Evaluator (`PlacementTree`)
// ============================================================================

/// Leaf value returned by a `*BinPlacement.lean` lookup tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlacementVal {
    Bv64(u64),
    SomeBv64(u64),
    NoneBv64,
    Bool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BytesExpr {
    Var(String),
    Tail(Box<BytesExpr>),
    Drop4(Box<BytesExpr>),
    Drop16(Box<BytesExpr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NatExpr {
    Var(String),
    Hcode(BytesExpr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlacementCond {
    BoolVar(String),
    NatBeq(NatExpr, u64),
    NatBle(NatExpr, u64),
    EqBytes(BytesExpr, Vec<u8>),
    And(Box<PlacementCond>, Box<PlacementCond>),
}

/// Parsed decision-tree AST for one `_<p>_pl_*Bytes` function in `*BinPlacement.lean`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlacementTree {
    WithNat {
        expr: NatExpr,
        var: String,
        body: Box<PlacementTree>,
    },
    WithU8 {
        expr: BytesExpr,
        var: String,
        body: Box<PlacementTree>,
    },
    MatchPfx {
        var: String,
        prefix: Vec<u8>,
        k_var: String,
        body: Box<PlacementTree>,
        fallback: Box<PlacementTree>,
    },
    Bif {
        cond: PlacementCond,
        then_br: Box<PlacementTree>,
        else_br: Box<PlacementTree>,
    },
    Leaf(PlacementVal),
}

struct EvalEnv<'a> {
    nats: HashMap<String, u64>,
    bytes: HashMap<String, &'a [u8]>,
    bools: HashMap<String, bool>,
}

impl<'a> EvalEnv<'a> {
    fn eval_bytes(&self, expr: &BytesExpr) -> &'a [u8] {
        match expr {
            BytesExpr::Var(name) => self.bytes.get(name).copied().unwrap_or(&[]),
            BytesExpr::Tail(inner) => {
                let s = self.eval_bytes(inner);
                s.get(1..).unwrap_or(&[])
            }
            BytesExpr::Drop4(inner) => {
                let s = self.eval_bytes(inner);
                s.get(4..).unwrap_or(&[])
            }
            BytesExpr::Drop16(inner) => {
                let s = self.eval_bytes(inner);
                s.get(16..).unwrap_or(&[])
            }
        }
    }

    fn eval_nat(&self, expr: &NatExpr) -> u64 {
        match expr {
            NatExpr::Var(name) => self.nats.get(name).copied().unwrap_or(0),
            NatExpr::Hcode(bexpr) => {
                let s = self.eval_bytes(bexpr);
                if s.is_empty() { 0 } else { s[0] as u64 + 1 }
            }
        }
    }

    fn eval_cond(&self, cond: &PlacementCond) -> bool {
        match cond {
            PlacementCond::BoolVar(name) => self.bools.get(name).copied().unwrap_or(false),
            PlacementCond::NatBeq(ne, k) => self.eval_nat(ne) == *k,
            PlacementCond::NatBle(ne, k) => self.eval_nat(ne) <= *k,
            PlacementCond::EqBytes(be, target) => self.eval_bytes(be) == target.as_slice(),
            PlacementCond::And(a, b) => self.eval_cond(a) && self.eval_cond(b),
        }
    }

    fn eval_tree(&mut self, tree: &PlacementTree) -> PlacementVal {
        match tree {
            PlacementTree::WithNat { expr, var, body } => {
                let v = self.eval_nat(expr);
                let prev = self.nats.insert(var.clone(), v);
                let res = self.eval_tree(body);
                match prev {
                    Some(old) => {
                        self.nats.insert(var.clone(), old);
                    }
                    None => {
                        self.nats.remove(var);
                    }
                }
                res
            }
            PlacementTree::WithU8 { expr, var, body } => {
                let s = self.eval_bytes(expr);
                let prev = self.bytes.insert(var.clone(), s);
                let res = self.eval_tree(body);
                match prev {
                    Some(old) => {
                        self.bytes.insert(var.clone(), old);
                    }
                    None => {
                        self.bytes.remove(var);
                    }
                }
                res
            }
            PlacementTree::MatchPfx {
                var,
                prefix,
                k_var,
                body,
                fallback,
            } => {
                let s = self.bytes.get(var).copied().unwrap_or(&[]);
                if let Some(rest) = s.strip_prefix(prefix.as_slice()) {
                    let prev = self.bytes.insert(k_var.clone(), rest);
                    let res = self.eval_tree(body);
                    match prev {
                        Some(old) => {
                            self.bytes.insert(k_var.clone(), old);
                        }
                        None => {
                            self.bytes.remove(k_var);
                        }
                    }
                    res
                } else {
                    self.eval_tree(fallback)
                }
            }
            PlacementTree::Bif {
                cond,
                then_br,
                else_br,
            } => {
                if self.eval_cond(cond) {
                    self.eval_tree(then_br)
                } else {
                    self.eval_tree(else_br)
                }
            }
            PlacementTree::Leaf(val) => *val,
        }
    }
}

impl PlacementTree {
    /// Parse a single `_<p>_pl_*Bytes` function body from Lean 4 syntax.
    pub fn parse(body: &str) -> Result<Self> {
        let tokens = tokenize_placement(body)?;
        let mut p = PlacementParser {
            tokens: &tokens,
            pos: 0,
        };
        let tree = p.parse_expr()?;
        if p.pos != p.tokens.len() {
            bail!(
                "unexpected trailing token `{}` in placement tree",
                p.tokens[p.pos]
            );
        }
        Ok(tree)
    }

    /// Evaluate the tree under explicit parameter bindings.
    pub fn eval<'a>(
        &self,
        nats: &[(&str, u64)],
        bytes: &[(&str, &'a [u8])],
        bools: &[(&str, bool)],
    ) -> PlacementVal {
        let mut env = EvalEnv {
            nats: nats.iter().map(|(k, v)| ((*k).to_string(), *v)).collect(),
            bytes: bytes.iter().map(|(k, v)| ((*k).to_string(), *v)).collect(),
            bools: bools.iter().map(|(k, v)| ((*k).to_string(), *v)).collect(),
        };
        env.eval_tree(self)
    }
}

fn tokenize_placement(src: &str) -> Result<Vec<String>> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Skip Lean `-- ...` line comments.
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if matches!(b, b'(' | b')' | b'[' | b']' | b',') {
            out.push((b as char).to_string());
            i += 1;
            continue;
        }
        if b == b'=' && i + 1 < bytes.len() && bytes[i + 1] == b'>' {
            out.push("=>".to_string());
            i += 2;
            continue;
        }
        if b == b'&' && i + 1 < bytes.len() && bytes[i + 1] == b'&' {
            out.push("&&".to_string());
            i += 2;
            continue;
        }
        // Dot-prefixed suffix `.tail` after `)`
        if b == b'.' && src[i..].starts_with(".tail") {
            let after = i + 5;
            if after >= bytes.len()
                || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_')
            {
                out.push(".tail".to_string());
                i = after;
                continue;
            }
        }
        // Identifier / dotted path / numeric or BitVec literal (`0x123#64`, `0#64`, `Nat.beq`, `_foo.tail`)
        let start = i;
        while i < bytes.len() {
            let c = bytes[i];
            if c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.' | b'#') {
                i += 1;
            } else {
                break;
            }
        }
        if i == start {
            bail!(
                "unexpected character `{}` in placement tree at offset {i}",
                b as char
            );
        }
        out.push(src[start..i].to_string());
    }
    Ok(out)
}

struct PlacementParser<'a> {
    tokens: &'a [String],
    pos: usize,
}

impl<'a> PlacementParser<'a> {
    fn peek(&self) -> Option<&'a str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<&'a str> {
        let tok = self
            .tokens
            .get(self.pos)
            .ok_or_else(|| anyhow::anyhow!("unexpected end of placement tree"))?;
        self.pos += 1;
        Ok(tok.as_str())
    }

    fn expect(&mut self, want: &str) -> Result<()> {
        let got = self.next()?;
        if got != want {
            bail!("expected `{want}`, got `{got}` in placement tree");
        }
        Ok(())
    }

    fn parse_u64_lit(s: &str) -> Result<u64> {
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            Ok(u64::from_str_radix(hex, 16)?)
        } else {
            Ok(s.parse::<u64>()?)
        }
    }

    fn parse_bv64_lit(s: &str) -> Result<u64> {
        let num = s
            .strip_suffix("#64")
            .ok_or_else(|| anyhow::anyhow!("expected BitVec 64 literal ending in `#64`, got `{s}`"))?;
        Self::parse_u64_lit(num)
    }

    fn parse_byte_list(&mut self) -> Result<Vec<u8>> {
        self.expect("[")?;
        let mut out = Vec::new();
        if self.peek() == Some("]") {
            self.next()?;
            return Ok(out);
        }
        loop {
            let tok = self.next()?;
            let v = Self::parse_u64_lit(tok)?;
            if v > 255 {
                bail!("byte value `{v}` out of range 0..=255");
            }
            out.push(v as u8);
            match self.peek() {
                Some(",") => {
                    self.next()?;
                }
                Some("]") => {
                    self.next()?;
                    break;
                }
                other => bail!("expected `,` or `]` in byte list, got `{other:?}`"),
            }
        }
        Ok(out)
    }

    fn split_tail_ident(tok: &str) -> BytesExpr {
        if let Some(base) = tok.strip_suffix(".tail") {
            BytesExpr::Tail(Box::new(Self::split_tail_ident(base)))
        } else {
            BytesExpr::Var(tok.to_string())
        }
    }

    fn parse_bytes_expr(&mut self) -> Result<BytesExpr> {
        let mut base = if self.peek() == Some("(") {
            self.next()?;
            let inner = self.parse_bytes_expr()?;
            self.expect(")")?;
            inner
        } else {
            let tok = self.next()?;
            if tok.ends_with("_pl_d4") {
                let inner = self.parse_bytes_expr()?;
                BytesExpr::Drop4(Box::new(inner))
            } else if tok.ends_with("_pl_d16") {
                let inner = self.parse_bytes_expr()?;
                BytesExpr::Drop16(Box::new(inner))
            } else {
                Self::split_tail_ident(tok)
            }
        };
        while self.peek() == Some(".tail") {
            self.next()?;
            base = BytesExpr::Tail(Box::new(base));
        }
        Ok(base)
    }

    fn parse_nat_expr(&mut self) -> Result<NatExpr> {
        if self.peek() == Some("(") {
            self.next()?;
            let inner = self.parse_nat_expr()?;
            self.expect(")")?;
            return Ok(inner);
        }
        let tok = self.next()?;
        if tok.ends_with("_pl_hcode") {
            let be = self.parse_bytes_expr()?;
            Ok(NatExpr::Hcode(be))
        } else {
            Ok(NatExpr::Var(tok.to_string()))
        }
    }

    fn parse_cond_atom(&mut self) -> Result<PlacementCond> {
        let tok = self.next()?;
        if tok == "Nat.beq" {
            let lhs = self.parse_nat_expr()?;
            let rhs = Self::parse_u64_lit(self.next()?)?;
            Ok(PlacementCond::NatBeq(lhs, rhs))
        } else if tok == "Nat.ble" {
            let lhs = self.parse_nat_expr()?;
            let rhs = Self::parse_u64_lit(self.next()?)?;
            Ok(PlacementCond::NatBle(lhs, rhs))
        } else if tok.ends_with("_pl_eqBytes") {
            let be = self.parse_bytes_expr()?;
            let bs = self.parse_byte_list()?;
            Ok(PlacementCond::EqBytes(be, bs))
        } else {
            Ok(PlacementCond::BoolVar(tok.to_string()))
        }
    }

    fn parse_cond(&mut self) -> Result<PlacementCond> {
        let mut lhs = self.parse_cond_atom()?;
        while self.peek() == Some("&&") {
            self.next()?;
            let rhs = self.parse_cond_atom()?;
            lhs = PlacementCond::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_expr(&mut self) -> Result<PlacementTree> {
        if self.peek() == Some("(") {
            self.next()?;
            let inner = self.parse_expr()?;
            self.expect(")")?;
            return Ok(inner);
        }
        let tok = self.next()?;
        if tok.ends_with("_pl_withNat") {
            let expr = self.parse_nat_expr()?;
            self.expect("fun")?;
            let var = self.next()?.to_string();
            self.expect("=>")?;
            let body = Box::new(self.parse_expr()?);
            Ok(PlacementTree::WithNat { expr, var, body })
        } else if tok.ends_with("_pl_withU8") {
            let expr = self.parse_bytes_expr()?;
            self.expect("fun")?;
            let var = self.next()?.to_string();
            self.expect("=>")?;
            let body = Box::new(self.parse_expr()?);
            Ok(PlacementTree::WithU8 { expr, var, body })
        } else if tok.ends_with("_pl_matchPfx") {
            let var = self.next()?.to_string();
            let prefix = self.parse_byte_list()?;
            self.expect("(")?;
            self.expect("fun")?;
            let k_var = self.next()?.to_string();
            self.expect("=>")?;
            let body = Box::new(self.parse_expr()?);
            self.expect(")")?;
            let fallback = Box::new(self.parse_expr()?);
            Ok(PlacementTree::MatchPfx {
                var,
                prefix,
                k_var,
                body,
                fallback,
            })
        } else if tok == "bif" {
            let cond = self.parse_cond()?;
            self.expect("then")?;
            let then_br = Box::new(self.parse_expr()?);
            self.expect("else")?;
            let else_br = Box::new(self.parse_expr()?);
            Ok(PlacementTree::Bif {
                cond,
                then_br,
                else_br,
            })
        } else if tok == "some" {
            let v = Self::parse_bv64_lit(self.next()?)?;
            Ok(PlacementTree::Leaf(PlacementVal::SomeBv64(v)))
        } else if tok == "none" {
            Ok(PlacementTree::Leaf(PlacementVal::NoneBv64))
        } else if tok == "true" {
            Ok(PlacementTree::Leaf(PlacementVal::Bool(true)))
        } else if tok == "false" {
            Ok(PlacementTree::Leaf(PlacementVal::Bool(false)))
        } else if tok.ends_with("#64") {
            let v = Self::parse_bv64_lit(tok)?;
            Ok(PlacementTree::Leaf(PlacementVal::Bv64(v)))
        } else {
            bail!("unexpected token `{tok}` in placement tree")
        }
    }
}

/// Evaluated concrete ELF placement witness parsed from `*BinPlacement.lean` (or constructed
/// directly for unit tests).
#[derive(Debug, Clone, Default)]
pub struct LinkPlacement {
    pub atom_addr_tree: Option<PlacementTree>,
    pub sym_addr_tree: Option<PlacementTree>,
    pub undef_weak_tree: Option<PlacementTree>,
    pub got_slot_atom_tree: Option<PlacementTree>,
    pub got_slot_sym_tree: Option<PlacementTree>,
    pub tls_desc_slot_atom_tree: Option<PlacementTree>,
    pub tls_desc_slot_sym_tree: Option<PlacementTree>,
    pub veneer_at_tree: Option<PlacementTree>,

    // Optional direct overrides (convenient for tests or synthetic placements).
    pub atom_addr_map: HashMap<AtomId, u64>,
    pub sym_addr_map: HashMap<String, u64>,
    pub undef_weak_set: HashMap<String, bool>,
    pub got_slot_map: HashMap<TargetRef, u64>,
    pub tls_desc_slot_map: HashMap<TargetRef, u64>,
    pub veneer_at_map: HashMap<(AtomId, usize), u64>,
}

fn is_top_level_decl_line(line: &str) -> bool {
    let trimmed = line.trim_start();
    if trimmed.is_empty() {
        return false;
    }
    // Only non-indented lines start a new top-level declaration.
    line.len() == trimmed.len()
        && (trimmed.starts_with("@[")
            || trimmed.starts_with("def ")
            || trimmed.starts_with("private ")
            || trimmed.starts_with("theorem ")
            || trimmed.starts_with("end ")
            || trimmed.starts_with("namespace ")
            || trimmed.starts_with("public "))
}

fn extract_pl_def_body(src: &str, suffix: &str) -> Option<String> {
    let lines: Vec<&str> = src.lines().collect();
    let needle = format!("_pl_{suffix}");
    let mut start_idx = None;
    for (i, line) in lines.iter().enumerate() {
        if line.contains(&needle) && line.contains("def ") && line.contains(":=") {
            start_idx = Some(i);
            break;
        }
    }
    let idx = start_idx?;
    let mut body = String::new();
    if let Some((_, after_assign)) = lines[idx].split_once(":=") {
        if !after_assign.trim().is_empty() {
            body.push_str(after_assign);
            body.push('\n');
        }
    }
    for &line in &lines[idx + 1..] {
        if is_top_level_decl_line(line) {
            break;
        }
        if line.trim().is_empty() && !body.trim().is_empty() {
            break;
        }
        body.push_str(line);
        body.push('\n');
    }
    Some(body)
}

impl LinkPlacement {
    /// Parse all `_<p>_pl_*Bytes` decision-tree definitions from a `*BinPlacement.lean` file.
    pub fn parse_from_lean(src: &str) -> Result<Self> {
        let mut pl = Self::default();
        if let Some(body) = extract_pl_def_body(src, "atomAddrBytes") {
            pl.atom_addr_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "symAddrBytes") {
            pl.sym_addr_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "undefWeakBytes") {
            pl.undef_weak_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "gotSlotAtomBytes") {
            pl.got_slot_atom_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "gotSlotSymBytes") {
            pl.got_slot_sym_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "tlsDescSlotAtomBytes") {
            pl.tls_desc_slot_atom_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "tlsDescSlotSymBytes") {
            pl.tls_desc_slot_sym_tree = Some(PlacementTree::parse(&body)?);
        }
        if let Some(body) = extract_pl_def_body(src, "veneerAtBytes") {
            pl.veneer_at_tree = Some(PlacementTree::parse(&body)?);
        }
        Ok(pl)
    }

    pub fn atom_addr(&self, id: &AtomId) -> u64 {
        if let Some(&v) = self.atom_addr_map.get(id) {
            return v;
        }
        if let Some(ref tree) = self.atom_addr_tree {
            if let PlacementVal::Bv64(v) = tree.eval(
                &[("idx", id.idx as u64)],
                &[("unitBytes", id.unit.as_bytes())],
                &[],
            ) {
                return v;
            }
        }
        0
    }

    pub fn sym_addr(&self, name: &str) -> u64 {
        if let Some(&v) = self.sym_addr_map.get(name) {
            return v;
        }
        if let Some(ref tree) = self.sym_addr_tree {
            if let PlacementVal::Bv64(v) = tree.eval(&[], &[("nameBytes", name.as_bytes())], &[]) {
                return v;
            }
        }
        0
    }

    pub fn undef_weak(&self, name: &str) -> bool {
        if let Some(&b) = self.undef_weak_set.get(name) {
            return b;
        }
        if let Some(ref tree) = self.undef_weak_tree {
            if let PlacementVal::Bool(b) = tree.eval(&[], &[("nameBytes", name.as_bytes())], &[]) {
                return b;
            }
        }
        false
    }

    pub fn got_slot_addr(&self, target: &TargetRef) -> u64 {
        if let Some(&v) = self.got_slot_map.get(target) {
            return v;
        }
        match target {
            TargetRef::Atom { id, sec_off } => {
                if let Some(ref tree) = self.got_slot_atom_tree {
                    if let PlacementVal::Bv64(v) = tree.eval(
                        &[("secOff", *sec_off as u64), ("idx", id.idx as u64)],
                        &[("unitBytes", id.unit.as_bytes())],
                        &[],
                    ) {
                        return v;
                    }
                }
            }
            TargetRef::Sym { name, weak } => {
                if let Some(ref tree) = self.got_slot_sym_tree {
                    if let PlacementVal::Bv64(v) =
                        tree.eval(&[], &[("nameBytes", name.as_bytes())], &[("weak", *weak)])
                    {
                        return v;
                    }
                }
            }
        }
        0
    }

    pub fn tls_desc_slot_addr(&self, target: &TargetRef) -> u64 {
        if let Some(&v) = self.tls_desc_slot_map.get(target) {
            return v;
        }
        match target {
            TargetRef::Atom { id, sec_off } => {
                if let Some(ref tree) = self.tls_desc_slot_atom_tree {
                    if let PlacementVal::Bv64(v) = tree.eval(
                        &[("secOff", *sec_off as u64), ("idx", id.idx as u64)],
                        &[("unitBytes", id.unit.as_bytes())],
                        &[],
                    ) {
                        return v;
                    }
                }
            }
            TargetRef::Sym { name, weak } => {
                if let Some(ref tree) = self.tls_desc_slot_sym_tree {
                    if let PlacementVal::Bv64(v) =
                        tree.eval(&[], &[("nameBytes", name.as_bytes())], &[("weak", *weak)])
                    {
                        return v;
                    }
                }
            }
        }
        0
    }

    pub fn veneer_at(&self, id: &AtomId, off: usize) -> Option<u64> {
        if let Some(&v) = self.veneer_at_map.get(&(id.clone(), off)) {
            return Some(v);
        }
        if let Some(ref tree) = self.veneer_at_tree {
            match tree.eval(
                &[("off", off as u64), ("idx", id.idx as u64)],
                &[("unitBytes", id.unit.as_bytes())],
                &[],
            ) {
                PlacementVal::SomeBv64(v) => return Some(v),
                PlacementVal::NoneBv64 => return None,
                _ => {}
            }
        }
        None
    }

    pub fn target_base(&self, target: &TargetRef) -> u64 {
        match target {
            TargetRef::Atom { id, sec_off } => self.atom_addr(id).wrapping_add(*sec_off as u64),
            TargetRef::Sym { name, .. } => self.sym_addr(name),
        }
    }

    pub fn resolve_target(&self, target: &TargetRef, addend: i64) -> u64 {
        self.target_base(target).wrapping_add(addend as u64)
    }

    pub fn is_undef_weak_target(&self, target: &TargetRef) -> bool {
        match target {
            TargetRef::Sym { name, weak: true } => self.undef_weak(name),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_core_alu_branch_bfxil_and_atomics() {
        // NOP: 0xd503201f
        assert_eq!(decode(0xd503_201f), Some(Instr::Nop));
        // SVC #0: 0xd4000001
        assert_eq!(
            decode(0xd400_0001),
            Some(Instr::System {
                is_brk: false,
                imm16: 0
            })
        );
        // UDF #0 MUST decode to None (zero padding fails closed); UDF #1 decodes to Some(Udf(1)).
        assert_eq!(decode(0x0000_0000), None);
        assert_eq!(decode(0x0000_0001), Some(Instr::Udf { imm16: 1 }));

        // BFXIL w0, w1, #0, #8 -> BFM W32 rd=0 rn=1 immr=0 imms=7
        // sf=0, opc=01, 100110, N=0, immr=0, imms=7, rn=1, rd=0 -> 0x33001c20
        assert_eq!(
            decode(0x3300_1c20),
            Some(Instr::Bitfield {
                w: RegWidth::W32,
                op: BitfieldOp::Bfm,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                immr: 0,
                imms: 7,
            })
        );

        // AND x0, x1, #0xff -> sf=1, opc=00, 100100, N=1, immr=0, imms=7, rn=1, rd=0 -> 0x92401c20
        assert_eq!(
            decode(0x9240_1c20),
            Some(Instr::LogicalImm {
                w: RegWidth::W64,
                op: LogicalOp::And,
                rd: Reg::Gpr(0),
                rn: Reg::Gpr(1),
                mask: 0xff,
            })
        );

        // LDADDAL x2, x0, [x1]: size=11, 111000, A=1, R=1, 1, rs=2, o3=0, opc=000, 00, rn=1, rt=0
        // 0xf8e20020
        assert_eq!(
            decode(0xf8e2_0020),
            Some(Instr::AtomicRmw {
                op: AtomicOp::Add,
                sz: MemWidth::X64,
                acq: true,
                rel: true,
                rs: Reg::Gpr(2),
                rn: Reg::Gpr(1),
                rt: Reg::Gpr(0),
            })
        );

        // CASAL x2, x0, [x1]: size=11, 001000, 1, L=1, 1, rs=2, o0=1, 11111, rn=1, rt=0 -> 0xc8e2fc20
        assert_eq!(
            decode(0xc8e2_fc20),
            Some(Instr::Cas {
                sz: MemWidth::X64,
                acq: true,
                rel: true,
                rs: Reg::Gpr(2),
                rn: Reg::Gpr(1),
                rt: Reg::Gpr(0),
            })
        );

        // RET (x30): 0xd65f03c0
        assert_eq!(decode(0xd65f_03c0), Some(Instr::Ret { rn: Reg::Gpr(30) }));
    }

    #[test]
    fn decode_fp64_and_simd_raw_islands() {
        // FDIV d0, d1, d2 (ftype=01, rm=2, opcode=0001, rn=1, rd=0): 0x1e621820
        assert_eq!(
            decode(0x1e62_1820),
            Some(Instr::FpDataProc2 {
                ftype: 1,
                rm: 2,
                opcode: 1,
                rn: 1,
                rd: 0,
            })
        );
        // FSQRT d0, d1 (ftype=01, opcode=000011, rn=1, rd=0): 0x1e61c020
        assert_eq!(
            decode(0x1e61_c020),
            Some(Instr::FpDataProc1 {
                ftype: 1,
                opcode: 3,
                rn: 1,
                rd: 0,
            })
        );
        // FMOV x0, d1 (sf=1, ftype=01, rmode=00, opcode=110, rn=1, rd=0): 0x9e660020
        assert_eq!(
            decode(0x9e66_0020),
            Some(Instr::FmovGprVec {
                sf: true,
                ftype: 1,
                rmode: 0,
                opcode: 6,
                rn: 1,
                rd: 0,
            })
        );
        // FMOV d0, x1 (sf=1, ftype=01, rmode=00, opcode=111, rn=1, rd=0): 0x9e670020
        assert_eq!(
            decode(0x9e67_0020),
            Some(Instr::FmovGprVec {
                sf: true,
                ftype: 1,
                rmode: 0,
                opcode: 7,
                rn: 1,
                rd: 0,
            })
        );
        // CNT v0.16b, v1.16b (q=1, u=0, size=00, opcode=00101, rn=1, rd=0): 0x4e205820
        assert_eq!(
            decode(0x4e20_5820),
            Some(Instr::SimdTwoRegMisc {
                q: true,
                u: false,
                size: 0,
                opcode: 5,
                rn: 1,
                rd: 0,
            })
        );
        // FCSEL d0, d1, d2, eq (ftype=01, rm=2, cond=0, rn=1, rd=0): 0x1e620c20
        assert_eq!(
            decode(0x1e62_0c20),
            Some(Instr::FpCondSelect {
                ftype: 1,
                rm: 2,
                cond: 0,
                rn: 1,
                rd: 0,
            })
        );
    }

    #[test]
    fn placement_tree_parses_and_evaluates_all_forms() {
        let sample = r#"
@[expose] def _demo_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  _demo_pl_withNat idx fun _idx =>
  bif Nat.ble _idx 1 then
    bif Nat.beq _idx 1 then
      _demo_pl_withU8 unitBytes fun _u0 =>
      _demo_pl_matchPfx _u0 [102, 111, 111] (fun _bs0 =>
        _demo_pl_withNat (_demo_pl_hcode _bs0) fun _c0 =>
        bif Nat.beq _c0 0 then 0x401000#64 else 0#64
      ) 0#64
    else 0#64
  else
    bif Nat.beq _idx 5 then
      _demo_pl_withU8 unitBytes fun _u0 =>
      bif _demo_pl_eqBytes _u0 [98, 97, 114] then 0x402000#64 else 0#64
    else 0#64

@[expose] def _demo_pl_symAddrBytes (nameBytes : List UInt8) : BitVec 64 :=
  _demo_pl_withU8 nameBytes fun _s0 =>
  _demo_pl_withU8 ((_demo_pl_d4 (_s0)).tail) fun _bs0 =>
  _demo_pl_withNat (_demo_pl_hcode _bs0) fun _c0 =>
  bif Nat.beq _c0 121 then
    _demo_pl_withU8 _bs0.tail fun _bt0 =>
    bif Nat.beq (_demo_pl_hcode _bt0) 103 && Nat.beq (_demo_pl_hcode _bt0.tail) 111 then 0x500100#64 else 0#64
  else 0#64

@[expose] def _demo_pl_undefWeakBytes (nameBytes : List UInt8) : Bool :=
  _demo_pl_withU8 nameBytes fun _w0 =>
  bif _demo_pl_eqBytes _w0 [119, 107] then true else false

@[expose] def _demo_pl_gotSlotSymBytes (weak : Bool) (nameBytes : List UInt8) : BitVec 64 :=
  bif weak then 0#64
  else
    _demo_pl_withU8 nameBytes fun _gs0 =>
    bif _demo_pl_eqBytes _gs0 [103] then 0x600008#64 else 0#64

@[expose] def _demo_pl_veneerAtBytes (off idx : Nat) (unitBytes : List UInt8) : Option (BitVec 64) :=
  _demo_pl_withNat off fun _voff =>
  bif Nat.beq _voff 12 then
    _demo_pl_withNat idx fun _idx =>
    bif Nat.beq _idx 1 then
      _demo_pl_withU8 unitBytes fun _vu0 =>
      bif _demo_pl_eqBytes _vu0 [102, 111, 111] then some 0x409000#64 else none
    else none
  else none
"#;

        let pl = LinkPlacement::parse_from_lean(sample).expect("parse sample placement");
        assert_eq!(pl.atom_addr(&AtomId::new("foo", 1)), 0x40_1000);
        assert_eq!(pl.atom_addr(&AtomId::new("bar", 5)), 0x40_2000);
        assert_eq!(pl.atom_addr(&AtomId::new("baz", 5)), 0);

        // Skips 5 bytes ("abcde"), checks byte 5 == 'x' (120 -> code 121), then 'f' (102 -> 103) and 'n' (110 -> 111).
        assert_eq!(pl.sym_addr("abcdexfn_long_suffix"), 0x50_0100);
        assert_eq!(pl.sym_addr("abcdexzz"), 0);

        assert!(pl.undef_weak("wk"));
        assert!(!pl.undef_weak("strong"));

        assert_eq!(
            pl.got_slot_addr(&TargetRef::Sym {
                name: "g".to_string(),
                weak: false
            }),
            0x60_0008
        );
        assert_eq!(
            pl.got_slot_addr(&TargetRef::Sym {
                name: "g".to_string(),
                weak: true
            }),
            0
        );

        assert_eq!(pl.veneer_at(&AtomId::new("foo", 1), 12), Some(0x40_9000));
        assert_eq!(pl.veneer_at(&AtomId::new("foo", 1), 16), None);

        // Test `reloc_expected_word` for `BL` using veneer redirect at off=12.
        let bl_reloc = RelocSite {
            offset: 12,
            kind: RelocKind::Call26,
            target: TargetRef::Sym {
                name: "abcdexfn_long_suffix".to_string(),
                weak: false,
            },
            addend: 0,
        };
        let pc = 0x40_100c;
        let patched = reloc_expected_word(&AtomId::new("foo", 1), &pl, pc, 12, 0x9400_0000, &bl_reloc)
            .expect("patched BL");
        let decoded = decode(patched).expect("decode patched BL");
        assert_eq!(
            decoded,
            Instr::Bl {
                offset: 0x40_9000u64.wrapping_sub(pc)
            }
        );
    }
}
