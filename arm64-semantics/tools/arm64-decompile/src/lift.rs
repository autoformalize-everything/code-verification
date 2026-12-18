// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! LowIR AST types (`PureOp`, `Op`, `Cond`, `Term`, `ParamTy`, `BasicBlock`, `IrFn`)
//! matching `ProofLib/VDec/IR/Syntax.lean`.

use crate::decode::{AtomicOp, CondCode, MemWidth};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureOp {
    Const32(u32),
    Const64(u64),
    Const128(u128),
    AllocaAddr(usize, i64),
    /// Low word of entry SP plus a signed byte offset. The entry SP is stored
    /// after the real allocas in the address environment.
    EntrySp32(usize, i64),
    SymAddr(usize, i64),
    Add32,
    Add64,
    Sub32,
    Sub64,
    Adc32,
    Adc64,
    Sbc32,
    Sbc64,
    Mul32,
    Mul64,
    Madd32,
    Madd64,
    Msub32,
    Msub64,
    Umaddl,
    Umsubl,
    Smaddl,
    Smsubl,
    Umulh,
    Smulh,
    Udiv32,
    Udiv64,
    Sdiv32,
    Sdiv64,
    AddFlags32,
    AddFlags64,
    SubFlags32,
    SubFlags64,
    AdcFlags32,
    AdcFlags64,
    SbcFlags32,
    SbcFlags64,
    And32,
    And64,
    Or32,
    Or64,
    Xor32,
    Xor64,
    Bic32,
    Bic64,
    Orn32,
    Orn64,
    Eon32,
    Eon64,
    Not32,
    Not64,
    AndFlags32,
    AndFlags64,
    Shl32,
    Shl64,
    Lsr32,
    Lsr64,
    Asr32,
    Asr64,
    Ror32,
    Ror64,
    Shl32Imm(u8),
    Shl64Imm(u8),
    Lsr32Imm(u8),
    Lsr64Imm(u8),
    Asr32Imm(u8),
    Asr64Imm(u8),
    Ubfm32(u8, u8),
    Ubfm64(u8, u8),
    Sbfm32(u8, u8),
    Sbfm64(u8, u8),
    Bfm32(u8, u8),
    Bfm64(u8, u8),
    Extr32(u8),
    Extr64(u8),
    Rbit32,
    Rbit64,
    Rev32,
    Rev64,
    Rev16_32,
    Rev16_64,
    Rev32_64,
    Clz32,
    Clz64,
    Cls32,
    Cls64,
    Zext32to64,
    Sext32to64,
    Trunc64to32,
    Zext8to32,
    Zext16to32,
    Sext8to32,
    Sext16to32,
    Zext8to64,
    Zext16to64,
    Sext8to64,
    Sext16to64,
    Csel32(CondCode),
    Csel64(CondCode),
    Csinc32(CondCode),
    Csinc64(CondCode),
    Csinv32(CondCode),
    Csinv64(CondCode),
    Csneg32(CondCode),
    Csneg64(CondCode),
    Ccmp32(CondCode, u8),
    Ccmp64(CondCode, u8),
    Ccmn32(CondCode, u8),
    Ccmn64(CondCode, u8),
    Dup8b,
    Cmeq8b,
    CmltZero8b,
    Umaxv8b,
    Fmov64FromD,
    Fmov32FromS,
    FmovDFrom64,
    FmovSFrom32,
    Fmov64FromHiD,
    FmovHiDFrom64,
    IntToFp {
        src_vec: bool,
        src64: bool,
        dst64: bool,
        unsigned: bool,
        fbits: u8,
    },
    FmulElem {
        is64: bool,
        index: u8,
    },
    FpDataProc1 {
        ftype: u8,
        opcode: u8,
    },
    FpDataProc2 {
        ftype: u8,
        opcode: u8,
    },
    SimdThreeSame {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdTwoRegMisc {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdImmShift {
        q: bool,
        op: bool,
        immh: u8,
        immb: u8,
        opc: u8,
    },
    SimdModImmRmw {
        q: bool,
        op: bool,
        immb: u8,
        opc: u8,
        rn: u8,
    },
    SimdInsDup {
        q: bool,
        op: bool,
        imm5: u8,
        imm4: u8,
    },
    SimdAcrossLanes {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdPermute {
        q: bool,
        size: u8,
        opc: u8,
    },
    SimdExt {
        q: bool,
        imm4: u8,
    },
    SimdTbl {
        q: bool,
        len: u8,
        is_tbx: bool,
    },
    SimdThreeDiff {
        q: bool,
        u: bool,
        size: u8,
        opc: u8,
    },
    SimdDupScalar {
        imm5: u8,
    },
    SimdAddpScalar,
    SimdShlScalar {
        shift: u8,
    },
    SimdPmull {
        q: bool,
        is64: bool,
    },
    SimdReplicate {
        q: bool,
        w: MemWidth,
    },
    SimdSetLane {
        esize: usize,
        idx: usize,
    },
    SimdGetLane {
        esize: usize,
        idx: usize,
    },
    SimdDeinterleave {
        q: bool,
        size: u8,
        selem: usize,
        s_idx: usize,
    },
    SimdInterleave {
        q: bool,
        size: u8,
        selem: usize,
        k: usize,
    },
    SimdLd4rLane {
        q: bool,
        size: u8,
        s: usize,
    },
    SimdPackSingle {
        w: MemWidth,
        idx: usize,
    },
    SimdSetLaneFromChunk {
        w: MemWidth,
        idx: usize,
        s: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    Pure(PureOp, Vec<usize>),
    Undef64,
    Load {
        width: MemWidth,
        signed: bool,
        out64: bool,
        addr: usize,
    },
    LoadD {
        addr: usize,
    },
    LoadQ {
        addr: usize,
    },
    LoadPair64 {
        addr: usize,
    },
    LoadPairQ {
        addr: usize,
    },
    LoadVecN {
        q: bool,
        n: usize,
        addr: usize,
    },
    Store {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    StoreD {
        addr: usize,
        val: usize,
    },
    StoreQ {
        addr: usize,
        val: usize,
    },
    StorePair64 {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StorePairQ {
        addr: usize,
        val1: usize,
        val2: usize,
    },
    StoreVecN {
        q: bool,
        addr: usize,
        vals: Vec<usize>,
    },
    LoadAtomic {
        width: MemWidth,
        out64: bool,
        addr: usize,
    },
    StoreAtomic {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    AtomicRmw {
        op: AtomicOp,
        width: MemWidth,
        out64: bool,
        addr: usize,
        val: usize,
    },
    Cas {
        width: MemWidth,
        out64: bool,
        addr: usize,
        cmp: usize,
        new_val: usize,
    },
    Stxr {
        width: MemWidth,
        addr: usize,
        val: usize,
    },
    Call {
        sym: usize,
        args: Vec<usize>,
        ret_count: usize,
        vret_count: usize,
    },
    CallIndirect {
        target: usize,
        args: Vec<usize>,
        ret_count: usize,
        is_sret: bool,
        varg_count: usize,
        vret_count: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cond {
    Flags(CondCode, usize),
    EqZero32(usize),
    NeZero32(usize),
    EqZero64(usize),
    NeZero64(usize),
    BitZero64(usize, u8),
    BitOne64(usize, u8),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Jump {
        target: usize,
        args: Vec<usize>,
    },
    CondBr {
        cond: Cond,
        t_bid: usize,
        t_args: Vec<usize>,
        f_bid: usize,
        f_args: Vec<usize>,
    },
    Ret(Vec<usize>),
    TailCall {
        sym_id: usize,
        args: Vec<usize>,
    },
    CallNoRet {
        sym: usize,
        args: Vec<usize>,
    },
    TailCallIndirect {
        target: usize,
        args: Vec<usize>,
        varg_count: usize,
        vret_count: usize,
    },
    Switch {
        scrut: usize,
        cases: Vec<(u64, usize, Vec<usize>)>,
    },
    Unreachable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamTy {
    I32,
    I64,
    V128,
    Flags,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BasicBlock {
    pub id: usize,
    pub params: Vec<ParamTy>,
    pub ops: Vec<Op>,
    pub term: Term,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrFn {
    pub entry: usize,
    pub params: Vec<ParamTy>,
    pub ret_tys: Vec<ParamTy>,
    pub allocas: Vec<usize>,
    pub blocks: Vec<BasicBlock>,
}
