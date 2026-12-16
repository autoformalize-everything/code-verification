// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Real QEMU AArch64 SVE / SVE2 differential validation harness (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates the trusted Lean ARMv9 SVE/SVE2 ISA semantics in
//!   `Arm64/Trusted/ISA/Sve*.lean` against real `qemu-aarch64` execution at multiple architectural
//!   vector lengths, including `VL=16B` [128-bit], `VL=32B` [256-bit], and non-power-of-2
//!   `VL=48B` [384-bit]).
//! - **Purpose:** Compiles a tiny freestanding AArch64 SVE2 ELF runner stub once per run, streams
//!   assembled SVE/SVE2 test cases into a single `qemu-aarch64 -cpu max,sve-default-vector-length=<VL>`
//!   process per vector length, runs the exact same JSON test cases through `diff_eval --eval-sve`,
//!   and compares all post-state GPRs (`X0..X29`), `SP`, `NZCV`, `FPSR`, scalable vectors
//!   (`Z0..Z31`), predicates (`P0..P15`), `FFR`, and watched memory ranges bit-for-bit.
//!
//! # Key Types & Functions
//! - [`SveTestCase`], [`SveTestResult`]: JSON wire schema shared with `Arm64.Testing.Harness.SveEvalCli`.
//! - [`QemuSveRunner`]: Persistent freestanding AArch64 SVE2 stub compiler and batch QEMU executor.
//! - [`build_sve_diff_suite`]: Comprehensive SVE/SVE2 test suite covering integer ALU, bitwise,
//!   shifts, multiplies, widening/narrowing/DSP, compares, permutes, reductions, contiguous/
//!   interleaved/broadcast/gather/scatter/first-fault/non-fault memory, FFR, floating-point, and
//!   NEON-after-SVE upper-`Z` zeroing at both `VL=16B` and `VL=32B`.
//! - [`run_sve_differential_validation`]: End-to-end Lean vs QEMU differential runner (`--sve-diff`).

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, anyhow, bail};
use serde::{Deserialize, Serialize};
use tempfile::TempDir;

use crate::assembler::LlvmAssembler;
use crate::ensure_diff_eval_bin;

/// Fixed RX code page mapped identically in Lean `SveEvalCli` and the QEMU stub.
pub const SVE_CODE_BASE: u64 = 0x0010_0000;
/// Fixed 64 KiB RW data scratch page (`0x200000..0x210000`; `0x210000` is unmapped).
pub const SVE_DATA_BASE: u64 = 0x0020_0000;
/// Fixed 64 KiB RW stack page (`0x300000..0x310000`).
pub const SVE_STACK_BASE: u64 = 0x0030_0000;
/// Initial 16-byte-aligned stack pointer inside the stack page.
pub const SVE_INIT_SP: u64 = 0x0030_8000;
/// Modeled `FPSR` bitmask matching `Arm64.fpsrMask`.
const FPSR_MASK: u32 = 0x0800_009f;

const REQ_MAGIC: u32 = 0x5356_4531; // "SVE1"
const RES_MAGIC: u32 = 0x5245_5331; // "RES1"

/// Shared JSON test case consumed by `diff_eval --eval-sve` and [`QemuSveRunner`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SveTestCase {
    pub name: String,
    pub vl_bytes: u16,
    pub words: Vec<u32>,
    pub gprs: Vec<(u8, u64)>,
    pub zregs: Vec<(u8, String)>,
    pub pregs: Vec<(u8, String)>,
    pub ffr: String,
    pub nzcv: u8,
    pub mem_init: Vec<(u64, String)>,
    pub mem_watch: Vec<(u64, u32)>,
}

/// Shared JSON post-state returned by `diff_eval --eval-sve` and [`QemuSveRunner`].
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct SveTestResult {
    pub name: String,
    pub vl_bytes: u16,
    pub gprs: Vec<String>,
    pub sp: String,
    pub nzcv: u8,
    pub fpsr: u32,
    pub zregs: Vec<String>,
    pub pregs: Vec<String>,
    pub ffr: String,
    pub mem_out: Vec<String>,
    pub error: Option<String>,
}

/// Encode bytes as a lowercase hex string (no `0x` prefix; byte 0 first).
pub fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Decode a lowercase/uppercase hex byte string into bytes (padded/truncated to `expected_len` if given).
pub fn hex_to_bytes(hex: &str, expected_len: Option<usize>) -> Result<Vec<u8>> {
    let s = hex.trim();
    let s = s
        .strip_prefix("0x")
        .or_else(|| s.strip_prefix("0X"))
        .unwrap_or(s);
    if !s.len().is_multiple_of(2) {
        bail!("odd-length hex string `{hex}`");
    }
    let mut out = Vec::with_capacity(expected_len.unwrap_or(s.len() / 2));
    for chunk in s.as_bytes().chunks_exact(2) {
        let hi = (chunk[0] as char)
            .to_digit(16)
            .ok_or_else(|| anyhow!("invalid hex digit in `{hex}`"))?;
        let lo = (chunk[1] as char)
            .to_digit(16)
            .ok_or_else(|| anyhow!("invalid hex digit in `{hex}`"))?;
        out.push(((hi << 4) | lo) as u8);
    }
    if let Some(len) = expected_len {
        out.resize(len, 0);
    }
    Ok(out)
}

fn format_u64_hex(v: u64) -> String {
    format!("0x{v:016x}")
}

/// Freestanding AArch64 C loop executed inside `qemu-aarch64`.
/// Zero external headers or libc dependencies; communicates via raw Linux AArch64 syscalls.
const STUB_C_SRC: &str = r#"
typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;
typedef long int64_t;

#define SYS_read       63
#define SYS_write      64
#define SYS_exit_group 94
#define SYS_munmap     215
#define SYS_mmap       222
#define SYS_mprotect   226

#define PROT_READ      1
#define PROT_WRITE     2
#define PROT_EXEC      4
#define MAP_PRIVATE    0x02
#define MAP_FIXED      0x10
#define MAP_ANONYMOUS  0x20

#define CODE_BASE      0x00100000UL
#define DATA_BASE      0x00200000UL
#define GUARD_BASE     0x00210000UL
#define STACK_BASE     0x00300000UL
#define INIT_SP        0x00308000UL
#define REGION_SIZE    0x00010000UL

#define REQ_MAGIC      0x53564531U
#define RES_MAGIC      0x52455331U
#define MAX_VL         256U
#define MAX_PL         32U
#define MAX_WATCH      64U

typedef struct {
    uint64_t gprs[30];
    uint64_t sp;
    uint32_t nzcv;
    uint32_t fpsr;
    uint8_t *zregs;
    uint8_t *pregs;
    uint8_t *ffr;
} SveCtx;

_Static_assert(__builtin_offsetof(SveCtx, sp) == 240, "sp offset");
_Static_assert(__builtin_offsetof(SveCtx, nzcv) == 248, "nzcv offset");
_Static_assert(__builtin_offsetof(SveCtx, fpsr) == 252, "fpsr offset");
_Static_assert(__builtin_offsetof(SveCtx, zregs) == 256, "zregs offset");
_Static_assert(__builtin_offsetof(SveCtx, pregs) == 264, "pregs offset");
_Static_assert(__builtin_offsetof(SveCtx, ffr) == 272, "ffr offset");

extern void run_sve_snippet(SveCtx *ctx);
extern uint64_t query_vl_bytes(void);

static inline int64_t sys3(uint64_t num, uint64_t a0, uint64_t a1, uint64_t a2) {
    register uint64_t x8 __asm__("x8") = num;
    register uint64_t x0 __asm__("x0") = a0;
    register uint64_t x1 __asm__("x1") = a1;
    register uint64_t x2 __asm__("x2") = a2;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory");
    return (int64_t)x0;
}

static inline int64_t sys6(
    uint64_t num, uint64_t a0, uint64_t a1, uint64_t a2,
    uint64_t a3, uint64_t a4, uint64_t a5
) {
    register uint64_t x8 __asm__("x8") = num;
    register uint64_t x0 __asm__("x0") = a0;
    register uint64_t x1 __asm__("x1") = a1;
    register uint64_t x2 __asm__("x2") = a2;
    register uint64_t x3 __asm__("x3") = a3;
    register uint64_t x4 __asm__("x4") = a4;
    register uint64_t x5 __asm__("x5") = a5;
    __asm__ volatile("svc #0"
        : "+r"(x0)
        : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8)
        : "memory");
    return (int64_t)x0;
}

static void die(uint64_t code) {
    sys3(SYS_exit_group, code, 0, 0);
    for (;;) {}
}

void *memset(void *dst, int c, uint64_t n) {
    volatile uint8_t *p = (volatile uint8_t *)dst;
    uint8_t v = (uint8_t)c;
    for (uint64_t i = 0; i < n; ++i) {
        p[i] = v;
    }
    return dst;
}

void *memcpy(void *dst, const void *src, uint64_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const volatile uint8_t *s = (const volatile uint8_t *)src;
    for (uint64_t i = 0; i < n; ++i) {
        d[i] = s[i];
    }
    return dst;
}

static void zero_region64(uint64_t base, uint64_t len) {
    volatile uint64_t *p = (volatile uint64_t *)base;
    uint64_t words = len >> 3;
    for (uint64_t i = 0; i < words; ++i) {
        p[i] = 0;
    }
}

static int read_exact(void *buf, uint64_t len) {
    uint8_t *p = (uint8_t *)buf;
    uint64_t off = 0;
    while (off < len) {
        int64_t r = sys3(SYS_read, 0, (uint64_t)(p + off), len - off);
        if (r <= 0) {
            return 0;
        }
        off += (uint64_t)r;
    }
    return 1;
}

static void write_all(const void *buf, uint64_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    uint64_t off = 0;
    while (off < len) {
        int64_t r = sys3(SYS_write, 1, (uint64_t)(p + off), len - off);
        if (r <= 0) {
            die(11);
        }
        off += (uint64_t)r;
    }
}

static int in_rw_region(uint64_t addr, uint64_t len) {
    if (addr >= DATA_BASE && addr <= DATA_BASE + REGION_SIZE && len <= (DATA_BASE + REGION_SIZE - addr)) {
        return 1;
    }
    if (addr >= STACK_BASE && addr <= STACK_BASE + REGION_SIZE && len <= (STACK_BASE + REGION_SIZE - addr)) {
        return 1;
    }
    return 0;
}

static uint8_t g_zregs[32 * MAX_VL] __attribute__((aligned(64)));
static uint8_t g_pregs[16 * MAX_PL] __attribute__((aligned(64)));
static uint8_t g_ffr[MAX_PL] __attribute__((aligned(64)));
static uint32_t g_code_buf[REGION_SIZE / 4] __attribute__((aligned(16)));
static uint64_t g_watch_addr[MAX_WATCH];
static uint32_t g_watch_len[MAX_WATCH];
static uint8_t g_io_scratch[REGION_SIZE];

void stub_main(void) {
    uint32_t vl_bytes = (uint32_t)query_vl_bytes();
    uint32_t pl_bytes = vl_bytes / 8U;
    if (vl_bytes < 16U || vl_bytes > MAX_VL || (vl_bytes % 16U) != 0U) {
        die(2);
    }

    int64_t m_code = sys6(SYS_mmap, CODE_BASE, REGION_SIZE, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, (uint64_t)-1, 0);
    if ((uint64_t)m_code != CODE_BASE) die(3);

    int64_t m_data = sys6(SYS_mmap, DATA_BASE, REGION_SIZE, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, (uint64_t)-1, 0);
    if ((uint64_t)m_data != DATA_BASE) die(4);

    int64_t m_stack = sys6(SYS_mmap, STACK_BASE, REGION_SIZE, PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, (uint64_t)-1, 0);
    if ((uint64_t)m_stack != STACK_BASE) die(5);

    /* Ensure the guard region immediately after DATA_BASE is unmapped for LDFF1/LDNF1 tests. */
    sys3(SYS_munmap, GUARD_BASE, REGION_SIZE, 0);

    /* Handshake: report active VL in bytes. */
    write_all(&vl_bytes, sizeof(vl_bytes));

    uint32_t prev_words = 0;
    for (;;) {
        uint32_t magic = 0;
        if (!read_exact(&magic, sizeof(magic))) {
            break;
        }
        if (magic == 0U) {
            break;
        }
        if (magic != REQ_MAGIC) {
            die(6);
        }

        uint32_t num_words = 0;
        if (!read_exact(&num_words, sizeof(num_words))) die(7);
        if (num_words == 0U || num_words > (REGION_SIZE / 4U)) die(8);
        if (!read_exact(g_code_buf, (uint64_t)num_words * 4ULL)) die(9);

        SveCtx ctx;
        ctx.sp = INIT_SP;
        ctx.fpsr = 0;
        ctx.zregs = g_zregs;
        ctx.pregs = g_pregs;
        ctx.ffr = g_ffr;

        if (!read_exact(&ctx.nzcv, sizeof(ctx.nzcv))) die(10);
        if (!read_exact(ctx.gprs, sizeof(ctx.gprs))) die(12);
        if (!read_exact(g_zregs, 32ULL * (uint64_t)vl_bytes)) die(13);
        if (!read_exact(g_pregs, 16ULL * (uint64_t)pl_bytes)) die(14);
        if (!read_exact(g_ffr, (uint64_t)pl_bytes)) die(15);

        zero_region64(DATA_BASE, REGION_SIZE);
        zero_region64(STACK_BASE, REGION_SIZE);

        uint32_t num_mem_init = 0;
        if (!read_exact(&num_mem_init, sizeof(num_mem_init))) die(16);
        for (uint32_t i = 0; i < num_mem_init; ++i) {
            uint64_t addr = 0;
            uint32_t len = 0;
            if (!read_exact(&addr, sizeof(addr))) die(17);
            if (!read_exact(&len, sizeof(len))) die(18);
            if (len > REGION_SIZE || !in_rw_region(addr, len)) die(19);
            if (len > 0U) {
                if (!read_exact(g_io_scratch, len)) die(20);
                memcpy((void *)addr, g_io_scratch, len);
            }
        }

        uint32_t num_mem_watch = 0;
        if (!read_exact(&num_mem_watch, sizeof(num_mem_watch))) die(21);
        if (num_mem_watch > MAX_WATCH) die(22);
        for (uint32_t i = 0; i < num_mem_watch; ++i) {
            if (!read_exact(&g_watch_addr[i], sizeof(uint64_t))) die(23);
            if (!read_exact(&g_watch_len[i], sizeof(uint32_t))) die(24);
            if (g_watch_len[i] > REGION_SIZE || !in_rw_region(g_watch_addr[i], g_watch_len[i])) {
                die(25);
            }
        }

        /* Toggle RW -> RX on the code page so QEMU invalidates cached TBs at CODE_BASE. */
        if (sys3(SYS_mprotect, CODE_BASE, REGION_SIZE, PROT_READ | PROT_WRITE) != 0) die(26);
        uint32_t clear_words = prev_words > num_words ? prev_words : num_words;
        volatile uint32_t *code_dst = (volatile uint32_t *)CODE_BASE;
        for (uint32_t i = 0; i < num_words; ++i) {
            code_dst[i] = g_code_buf[i];
        }
        for (uint32_t i = num_words; i < clear_words; ++i) {
            code_dst[i] = 0;
        }
        prev_words = num_words;
        if (sys3(SYS_mprotect, CODE_BASE, REGION_SIZE, PROT_READ | PROT_EXEC) != 0) die(27);

        run_sve_snippet(&ctx);

        uint32_t out_magic = RES_MAGIC;
        write_all(&out_magic, sizeof(out_magic));
        write_all(ctx.gprs, sizeof(ctx.gprs));
        write_all(&ctx.sp, sizeof(ctx.sp));
        write_all(&ctx.nzcv, sizeof(ctx.nzcv));
        write_all(&ctx.fpsr, sizeof(ctx.fpsr));
        write_all(g_zregs, 32ULL * (uint64_t)vl_bytes);
        write_all(g_pregs, 16ULL * (uint64_t)pl_bytes);
        write_all(g_ffr, (uint64_t)pl_bytes);
        for (uint32_t i = 0; i < num_mem_watch; ++i) {
            if (g_watch_len[i] > 0U) {
                memcpy(g_io_scratch, (const void *)g_watch_addr[i], g_watch_len[i]);
                write_all(g_io_scratch, g_watch_len[i]);
            }
        }
    }

    die(0);
}
"#;

/// Freestanding AArch64 SVE2 trampoline saving/restoring ALL architectural state (`X0..X29`,
/// `SP`, `NZCV`, `FPCR`, `FPSR`, `Z0..Z31`, `P0..P15`, `FFR`) with zero clobbered registers.
const TRAMPOLINE_S_SRC: &str = r#"
.text
.balign 16

.global _start
_start:
    bl stub_main
    mov x0, #0
    mov x8, #94
    svc #0
    b .

.global query_vl_bytes
query_vl_bytes:
    rdvl x0, #1
    ret

.global run_sve_snippet
run_sve_snippet:
    adrp x9, HOST_SAVE
    add  x9, x9, :lo12:HOST_SAVE
    stp  x19, x20, [x9, #0]
    stp  x21, x22, [x9, #16]
    stp  x23, x24, [x9, #32]
    stp  x25, x26, [x9, #48]
    stp  x27, x28, [x9, #64]
    stp  x29, x30, [x9, #80]
    mov  x10, sp
    str  x10, [x9, #96]
    stp  d8,  d9,  [x9, #104]
    stp  d10, d11, [x9, #120]
    stp  d12, d13, [x9, #136]
    stp  d14, d15, [x9, #152]

    adrp x9, CTX_PTR
    add  x9, x9, :lo12:CTX_PTR
    str  x0, [x9]

    msr  fpcr, xzr
    msr  fpsr, xzr

    /* Load FFR first (uses p0 as scratch before loading P0..P15). */
    ldr  x1, [x0, #272]
    ldr  p0, [x1]
    wrffr p0.b

    /* Load P0..P15. */
    ldr  x1, [x0, #264]
    ldr  p0,  [x1, #0,  mul vl]
    ldr  p1,  [x1, #1,  mul vl]
    ldr  p2,  [x1, #2,  mul vl]
    ldr  p3,  [x1, #3,  mul vl]
    ldr  p4,  [x1, #4,  mul vl]
    ldr  p5,  [x1, #5,  mul vl]
    ldr  p6,  [x1, #6,  mul vl]
    ldr  p7,  [x1, #7,  mul vl]
    ldr  p8,  [x1, #8,  mul vl]
    ldr  p9,  [x1, #9,  mul vl]
    ldr  p10, [x1, #10, mul vl]
    ldr  p11, [x1, #11, mul vl]
    ldr  p12, [x1, #12, mul vl]
    ldr  p13, [x1, #13, mul vl]
    ldr  p14, [x1, #14, mul vl]
    ldr  p15, [x1, #15, mul vl]

    /* Load Z0..Z31. */
    ldr  x1, [x0, #256]
    ldr  z0,  [x1, #0,  mul vl]
    ldr  z1,  [x1, #1,  mul vl]
    ldr  z2,  [x1, #2,  mul vl]
    ldr  z3,  [x1, #3,  mul vl]
    ldr  z4,  [x1, #4,  mul vl]
    ldr  z5,  [x1, #5,  mul vl]
    ldr  z6,  [x1, #6,  mul vl]
    ldr  z7,  [x1, #7,  mul vl]
    ldr  z8,  [x1, #8,  mul vl]
    ldr  z9,  [x1, #9,  mul vl]
    ldr  z10, [x1, #10, mul vl]
    ldr  z11, [x1, #11, mul vl]
    ldr  z12, [x1, #12, mul vl]
    ldr  z13, [x1, #13, mul vl]
    ldr  z14, [x1, #14, mul vl]
    ldr  z15, [x1, #15, mul vl]
    ldr  z16, [x1, #16, mul vl]
    ldr  z17, [x1, #17, mul vl]
    ldr  z18, [x1, #18, mul vl]
    ldr  z19, [x1, #19, mul vl]
    ldr  z20, [x1, #20, mul vl]
    ldr  z21, [x1, #21, mul vl]
    ldr  z22, [x1, #22, mul vl]
    ldr  z23, [x1, #23, mul vl]
    ldr  z24, [x1, #24, mul vl]
    ldr  z25, [x1, #25, mul vl]
    ldr  z26, [x1, #26, mul vl]
    ldr  z27, [x1, #27, mul vl]
    ldr  z28, [x1, #28, mul vl]
    ldr  z29, [x1, #29, mul vl]
    ldr  z30, [x1, #30, mul vl]
    ldr  z31, [x1, #31, mul vl]

    /* Load NZCV and guest SP. */
    ldr  w1, [x0, #248]
    lsl  x1, x1, #28
    msr  nzcv, x1
    ldr  x1, [x0, #240]
    mov  sp, x1

    /* Set X30 to return trampoline, load X0..X29 without clobbering any GPR, and jump to 0x100000. */
    adr  x30, .Lreturn_trampoline
    mov  x29, x0
    ldp  x0,  x1,  [x29, #0]
    ldp  x2,  x3,  [x29, #16]
    ldp  x4,  x5,  [x29, #32]
    ldp  x6,  x7,  [x29, #48]
    ldp  x8,  x9,  [x29, #64]
    ldp  x10, x11, [x29, #80]
    ldp  x12, x13, [x29, #96]
    ldp  x14, x15, [x29, #112]
    ldp  x16, x17, [x29, #128]
    ldp  x18, x19, [x29, #144]
    ldp  x20, x21, [x29, #160]
    ldp  x22, x23, [x29, #176]
    ldp  x24, x25, [x29, #192]
    ldp  x26, x27, [x29, #208]
    ldr  x28, [x29, #224]
    ldr  x29, [x29, #232]
    b    sve_code_entry

.balign 16
.Lreturn_trampoline:
    /* X30 is free upon `ret` return; use it as ctx pointer without touching flags or X0..X29. */
    adrp x30, CTX_PTR
    add  x30, x30, :lo12:CTX_PTR
    ldr  x30, [x30]
    stp  x0,  x1,  [x30, #0]
    stp  x2,  x3,  [x30, #16]
    stp  x4,  x5,  [x30, #32]
    stp  x6,  x7,  [x30, #48]
    stp  x8,  x9,  [x30, #64]
    stp  x10, x11, [x30, #80]
    stp  x12, x13, [x30, #96]
    stp  x14, x15, [x30, #112]
    stp  x16, x17, [x30, #128]
    stp  x18, x19, [x30, #144]
    stp  x20, x21, [x30, #160]
    stp  x22, x23, [x30, #176]
    stp  x24, x25, [x30, #192]
    stp  x26, x27, [x30, #208]
    stp  x28, x29, [x30, #224]

    mov  x0, sp
    str  x0, [x30, #240]
    mrs  x0, nzcv
    lsr  x0, x0, #28
    and  w0, w0, #0xf
    str  w0, [x30, #248]
    mrs  x0, fpsr
    str  w0, [x30, #252]

    /* Save Z0..Z31. */
    ldr  x1, [x30, #256]
    str  z0,  [x1, #0,  mul vl]
    str  z1,  [x1, #1,  mul vl]
    str  z2,  [x1, #2,  mul vl]
    str  z3,  [x1, #3,  mul vl]
    str  z4,  [x1, #4,  mul vl]
    str  z5,  [x1, #5,  mul vl]
    str  z6,  [x1, #6,  mul vl]
    str  z7,  [x1, #7,  mul vl]
    str  z8,  [x1, #8,  mul vl]
    str  z9,  [x1, #9,  mul vl]
    str  z10, [x1, #10, mul vl]
    str  z11, [x1, #11, mul vl]
    str  z12, [x1, #12, mul vl]
    str  z13, [x1, #13, mul vl]
    str  z14, [x1, #14, mul vl]
    str  z15, [x1, #15, mul vl]
    str  z16, [x1, #16, mul vl]
    str  z17, [x1, #17, mul vl]
    str  z18, [x1, #18, mul vl]
    str  z19, [x1, #19, mul vl]
    str  z20, [x1, #20, mul vl]
    str  z21, [x1, #21, mul vl]
    str  z22, [x1, #22, mul vl]
    str  z23, [x1, #23, mul vl]
    str  z24, [x1, #24, mul vl]
    str  z25, [x1, #25, mul vl]
    str  z26, [x1, #26, mul vl]
    str  z27, [x1, #27, mul vl]
    str  z28, [x1, #28, mul vl]
    str  z29, [x1, #29, mul vl]
    str  z30, [x1, #30, mul vl]
    str  z31, [x1, #31, mul vl]

    /* Save P0..P15, then read and save FFR (after saving P0). */
    ldr  x1, [x30, #264]
    str  p0,  [x1, #0,  mul vl]
    str  p1,  [x1, #1,  mul vl]
    str  p2,  [x1, #2,  mul vl]
    str  p3,  [x1, #3,  mul vl]
    str  p4,  [x1, #4,  mul vl]
    str  p5,  [x1, #5,  mul vl]
    str  p6,  [x1, #6,  mul vl]
    str  p7,  [x1, #7,  mul vl]
    str  p8,  [x1, #8,  mul vl]
    str  p9,  [x1, #9,  mul vl]
    str  p10, [x1, #10, mul vl]
    str  p11, [x1, #11, mul vl]
    str  p12, [x1, #12, mul vl]
    str  p13, [x1, #13, mul vl]
    str  p14, [x1, #14, mul vl]
    str  p15, [x1, #15, mul vl]

    ldr  x1, [x30, #272]
    rdffr p0.b
    str  p0, [x1]

    /* Restore host callee-saved registers and stack pointer. */
    adrp x9, HOST_SAVE
    add  x9, x9, :lo12:HOST_SAVE
    ldr  x10, [x9, #96]
    mov  sp, x10
    ldp  d8,  d9,  [x9, #104]
    ldp  d10, d11, [x9, #120]
    ldp  d12, d13, [x9, #136]
    ldp  d14, d15, [x9, #152]
    ldp  x19, x20, [x9, #0]
    ldp  x21, x22, [x9, #16]
    ldp  x23, x24, [x9, #32]
    ldp  x25, x26, [x9, #48]
    ldp  x27, x28, [x9, #64]
    ldp  x29, x30, [x9, #80]
    ret

.bss
.balign 16
HOST_SAVE:
    .skip 176
.balign 8
CTX_PTR:
    .skip 8
"#;

const STUB_LD_SRC: &str = r#"
sve_code_entry = 0x00100000;
SECTIONS {
    . = 0x01000000;
    .text : { *(.text*) }
    . = ALIGN(0x1000);
    .rodata : { *(.rodata*) }
    . = ALIGN(0x1000);
    .data : { *(.data*) }
    .bss : { *(.bss*) *(COMMON) }
    /DISCARD/ : { *(.comment) *(.note.*) *(.eh_frame*) }
}
"#;

/// Compiled freestanding AArch64 SVE2 QEMU runner holding the ephemeral ELF stub.
pub struct QemuSveRunner {
    _tmp: TempDir,
    stub_elf: PathBuf,
    qemu_bin: PathBuf,
}

impl QemuSveRunner {
    /// Discover `qemu-aarch64`, `clang`, and `ld.lld` and compile the freestanding SVE2 stub ELF.
    pub fn build() -> Result<Self> {
        let qemu_bin = which::which("qemu-aarch64")
            .context("`qemu-aarch64` not found in PATH (required for SVE/SVE2 validation)")?;
        let clang_bin = which::which("clang")
            .context("`clang` not found in PATH (required to compile freestanding SVE2 stub)")?;
        let lld_bin = which::which("ld.lld")
            .context("`ld.lld` not found in PATH (required to link freestanding SVE2 stub)")?;

        let tmp = tempfile::tempdir().context("failed to create temp dir for QEMU SVE2 stub")?;
        let c_path = tmp.path().join("stub.c");
        let s_path = tmp.path().join("trampoline.S");
        let ld_path = tmp.path().join("stub.ld");
        let c_obj = tmp.path().join("stub.o");
        let s_obj = tmp.path().join("trampoline.o");
        let stub_elf = tmp.path().join("sve_stub");

        fs::write(&c_path, STUB_C_SRC)?;
        fs::write(&s_path, TRAMPOLINE_S_SRC)?;
        fs::write(&ld_path, STUB_LD_SRC)?;

        let out_c = Command::new(&clang_bin)
            .args([
                "--target=aarch64-linux-gnu",
                "-march=armv9-a+sve2",
                "-O2",
                "-ffreestanding",
                "-fno-stack-protector",
                "-fno-builtin",
                "-fno-asynchronous-unwind-tables",
                "-fno-unwind-tables",
                "-c",
            ])
            .arg(&c_path)
            .arg("-o")
            .arg(&c_obj)
            .output()
            .context("failed to invoke `clang` on stub.c")?;
        if !out_c.status.success() {
            bail!(
                "`clang` failed compiling stub.c ({}):\n{}",
                out_c.status,
                String::from_utf8_lossy(&out_c.stderr)
            );
        }

        let out_s = Command::new(&clang_bin)
            .args(["--target=aarch64-linux-gnu", "-march=armv9-a+sve2", "-c"])
            .arg(&s_path)
            .arg("-o")
            .arg(&s_obj)
            .output()
            .context("failed to invoke `clang` on trampoline.S")?;
        if !out_s.status.success() {
            bail!(
                "`clang` failed assembling trampoline.S ({}):\n{}",
                out_s.status,
                String::from_utf8_lossy(&out_s.stderr)
            );
        }

        let out_ld = Command::new(&lld_bin)
            .args(["-static", "-nostdlib", "-e", "_start", "-T"])
            .arg(&ld_path)
            .arg("-o")
            .arg(&stub_elf)
            .arg(&c_obj)
            .arg(&s_obj)
            .output()
            .context("failed to invoke `ld.lld` for freestanding SVE2 stub")?;
        if !out_ld.status.success() {
            bail!(
                "`ld.lld` failed linking freestanding SVE2 stub ({}):\n{}",
                out_ld.status,
                String::from_utf8_lossy(&out_ld.stderr)
            );
        }

        Ok(Self {
            _tmp: tmp,
            stub_elf,
            qemu_bin,
        })
    }

    /// Execute a batch of `SveTestCase`s sharing `vl_bytes` in a single `qemu-aarch64` process.
    pub fn run_batch(&self, vl_bytes: u16, cases: &[SveTestCase]) -> Result<Vec<SveTestResult>> {
        if cases.is_empty() {
            return Ok(Vec::new());
        }
        if vl_bytes < 16 || vl_bytes > 256 || !vl_bytes.is_multiple_of(16) {
            bail!("invalid vl_bytes={vl_bytes}");
        }
        let vl = vl_bytes as usize;
        let pl = vl / 8;

        let cpu_arg = format!("max,sve-default-vector-length={vl_bytes}");
        let mut child = Command::new(&self.qemu_bin)
            .args(["-cpu", &cpu_arg])
            .arg(&self.stub_elf)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| format!("failed to spawn `qemu-aarch64 -cpu {cpu_arg}`"))?;

        let mut stdin = child.stdin.take().expect("piped stdin");
        let mut stdout = child.stdout.take().expect("piped stdout");

        // Verify VL handshake from stub.
        let mut vl_buf = [0u8; 4];
        stdout
            .read_exact(&mut vl_buf)
            .context("failed to read VL handshake from QEMU SVE2 stub")?;
        let reported_vl = u32::from_le_bytes(vl_buf);
        if reported_vl != vl_bytes as u32 {
            let _ = child.kill();
            bail!(
                "QEMU SVE2 stub reported VL={reported_vl} bytes, expected {vl_bytes} bytes (-cpu {cpu_arg})"
            );
        }

        let mut results = Vec::with_capacity(cases.len());

        for tc in cases {
            if tc.vl_bytes != vl_bytes {
                let _ = child.kill();
                bail!(
                    "case `{}` has vl_bytes={} in batch with vl_bytes={vl_bytes}",
                    tc.name,
                    tc.vl_bytes
                );
            }

            let mut req = Vec::with_capacity(2048);
            req.extend_from_slice(&REQ_MAGIC.to_le_bytes());
            req.extend_from_slice(&(tc.words.len() as u32).to_le_bytes());
            for &w in &tc.words {
                req.extend_from_slice(&w.to_le_bytes());
            }
            req.extend_from_slice(&(u32::from(tc.nzcv & 0xf)).to_le_bytes());

            let mut gprs = [0u64; 30];
            for &(idx, val) in &tc.gprs {
                if (idx as usize) < 30 {
                    gprs[idx as usize] = val;
                }
            }
            for &v in &gprs {
                req.extend_from_slice(&v.to_le_bytes());
            }

            let mut zregs = vec![0u8; 32 * vl];
            for (idx, hex) in &tc.zregs {
                if (*idx as usize) < 32 {
                    let bytes = hex_to_bytes(hex, Some(vl))?;
                    let base = (*idx as usize) * vl;
                    zregs[base..base + vl].copy_from_slice(&bytes);
                }
            }
            req.extend_from_slice(&zregs);

            let mut pregs = vec![0u8; 16 * pl];
            for (idx, hex) in &tc.pregs {
                if (*idx as usize) < 16 {
                    let bytes = hex_to_bytes(hex, Some(pl))?;
                    let base = (*idx as usize) * pl;
                    pregs[base..base + pl].copy_from_slice(&bytes);
                }
            }
            req.extend_from_slice(&pregs);

            let ffr_bytes = hex_to_bytes(&tc.ffr, Some(pl))?;
            req.extend_from_slice(&ffr_bytes);

            req.extend_from_slice(&(tc.mem_init.len() as u32).to_le_bytes());
            for (addr, hex) in &tc.mem_init {
                let bytes = hex_to_bytes(hex, None)?;
                req.extend_from_slice(&addr.to_le_bytes());
                req.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
                req.extend_from_slice(&bytes);
            }

            req.extend_from_slice(&(tc.mem_watch.len() as u32).to_le_bytes());
            for &(addr, len) in &tc.mem_watch {
                req.extend_from_slice(&addr.to_le_bytes());
                req.extend_from_slice(&len.to_le_bytes());
            }

            stdin
                .write_all(&req)
                .with_context(|| format!("failed writing QEMU request for `{}`", tc.name))?;
            stdin.flush()?;

            let mut hdr = [0u8; 4];
            if let Err(err) = stdout.read_exact(&mut hdr) {
                let output = child.wait_with_output().ok();
                let stderr = output
                    .as_ref()
                    .map(|o| String::from_utf8_lossy(&o.stderr).into_owned())
                    .unwrap_or_default();
                let status = output
                    .as_ref()
                    .map(|o| o.status.to_string())
                    .unwrap_or_else(|| "unknown".into());
                bail!(
                    "QEMU SVE2 stub crashed or exited early on `{}` (VL={vl_bytes}, status={status}): {err}\nstderr: {stderr}",
                    tc.name
                );
            }
            let res_magic = u32::from_le_bytes(hdr);
            if res_magic != RES_MAGIC {
                let _ = child.kill();
                bail!(
                    "unexpected QEMU SVE2 response magic 0x{res_magic:08x} on `{}`",
                    tc.name
                );
            }

            let mut gprs_raw = [0u8; 30 * 8];
            stdout.read_exact(&mut gprs_raw)?;
            let mut gprs_out = Vec::with_capacity(30);
            for chunk in gprs_raw.chunks_exact(8) {
                let v = u64::from_le_bytes(chunk.try_into().unwrap());
                gprs_out.push(format_u64_hex(v));
            }

            let mut sp_raw = [0u8; 8];
            stdout.read_exact(&mut sp_raw)?;
            let sp = format_u64_hex(u64::from_le_bytes(sp_raw));

            let mut nzcv_raw = [0u8; 4];
            stdout.read_exact(&mut nzcv_raw)?;
            let nzcv = (u32::from_le_bytes(nzcv_raw) & 0xf) as u8;

            let mut fpsr_raw = [0u8; 4];
            stdout.read_exact(&mut fpsr_raw)?;
            let fpsr = u32::from_le_bytes(fpsr_raw) & FPSR_MASK;

            let mut z_raw = vec![0u8; 32 * vl];
            stdout.read_exact(&mut z_raw)?;
            let zregs_out: Vec<String> = z_raw.chunks_exact(vl).map(bytes_to_hex).collect();

            let mut p_raw = vec![0u8; 16 * pl];
            stdout.read_exact(&mut p_raw)?;
            let pregs_out: Vec<String> = p_raw.chunks_exact(pl).map(bytes_to_hex).collect();

            let mut ffr_raw = vec![0u8; pl];
            stdout.read_exact(&mut ffr_raw)?;
            let ffr_out = bytes_to_hex(&ffr_raw);

            let mut mem_out = Vec::with_capacity(tc.mem_watch.len());
            for &(_, len) in &tc.mem_watch {
                let mut buf = vec![0u8; len as usize];
                stdout.read_exact(&mut buf)?;
                mem_out.push(bytes_to_hex(&buf));
            }

            results.push(SveTestResult {
                name: tc.name.clone(),
                vl_bytes,
                gprs: gprs_out,
                sp,
                nzcv,
                fpsr,
                zregs: zregs_out,
                pregs: pregs_out,
                ffr: ffr_out,
                mem_out,
                error: None,
            });
        }

        // Send EOF sentinel and wait for clean exit.
        let _ = stdin.write_all(&0u32.to_le_bytes());
        drop(stdin);
        let status = child.wait()?;
        if !status.success() {
            bail!("QEMU SVE2 stub exited with non-zero status {status}");
        }

        Ok(results)
    }
}

/// Evaluate a batch of `SveTestCase`s under Lean `diff_eval --eval-sve`.
pub fn run_lean_sve_batch(
    diff_eval_bin: &Path,
    repo_root: &Path,
    cases: &[SveTestCase],
) -> Result<Vec<SveTestResult>> {
    if cases.is_empty() {
        return Ok(Vec::new());
    }
    let payload = serde_json::to_vec(cases).context("failed to serialize SVE cases to JSON")?;
    let mut child = Command::new(diff_eval_bin)
        .arg("--eval-sve")
        .current_dir(repo_root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("failed to spawn `{} --eval-sve`", diff_eval_bin.display()))?;

    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin.write_all(&payload)?;
    }

    let output = child.wait_with_output()?;
    if !output.status.success() {
        bail!(
            "`diff_eval --eval-sve` failed ({}):\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let results: Vec<SveTestResult> = serde_json::from_slice(&output.stdout)
        .context("failed to parse JSON output from `diff_eval --eval-sve`")?;
    if results.len() != cases.len() {
        bail!(
            "`diff_eval --eval-sve` returned {} results for {} input cases",
            results.len(),
            cases.len()
        );
    }
    Ok(results)
}

/// Compare a Lean post-state against a QEMU post-state, returning human-readable diffs.
pub fn diff_sve_results(lean: &SveTestResult, qemu: &SveTestResult) -> Vec<String> {
    let mut diffs = Vec::new();
    if lean.error != qemu.error {
        diffs.push(format!("error: Lean={:?} vs QEMU={:?}", lean.error, qemu.error));
        return diffs;
    }
    if lean.sp != qemu.sp {
        diffs.push(format!("SP: Lean={} vs QEMU={}", lean.sp, qemu.sp));
    }
    if lean.nzcv != qemu.nzcv {
        diffs.push(format!("NZCV: Lean=0x{:x} vs QEMU=0x{:x}", lean.nzcv, qemu.nzcv));
    }
    if lean.fpsr != qemu.fpsr {
        diffs.push(format!("FPSR: Lean=0x{:08x} vs QEMU=0x{:08x}", lean.fpsr, qemu.fpsr));
    }
    for (i, (l, q)) in lean.gprs.iter().zip(&qemu.gprs).enumerate() {
        if l != q {
            diffs.push(format!("X{i}: Lean={l} vs QEMU={q}"));
        }
    }
    for (i, (l, q)) in lean.zregs.iter().zip(&qemu.zregs).enumerate() {
        if l != q {
            diffs.push(format!("Z{i}: Lean={l} vs QEMU={q}"));
        }
    }
    for (i, (l, q)) in lean.pregs.iter().zip(&qemu.pregs).enumerate() {
        if l != q {
            diffs.push(format!("P{i}: Lean={l} vs QEMU={q}"));
        }
    }
    if lean.ffr != qemu.ffr {
        diffs.push(format!("FFR: Lean={} vs QEMU={}", lean.ffr, qemu.ffr));
    }
    for (i, (l, q)) in lean.mem_out.iter().zip(&qemu.mem_out).enumerate() {
        if l != q {
            diffs.push(format!("mem_watch[{i}]: Lean={l} vs QEMU={q}"));
        }
    }
    diffs
}

// ---------------------------------------------------------------------------
// Comprehensive SVE / SVE2 Test Suite Builder
// ---------------------------------------------------------------------------

/// Deterministic non-zero byte pattern spanning any `vl_bytes` (`16..=256`).
fn pattern_bytes(len: usize, seed: u8, step: u8) -> Vec<u8> {
    (0..len)
        .map(|i| seed.wrapping_add((i as u8).wrapping_mul(step)).wrapping_add(1))
        .collect()
}

/// Build `vl_bytes` from repeating little-endian `u16` lanes with distinct values across all lanes.
fn lanes_u16(vl: usize, vals: &[u16]) -> String {
    let mut out = Vec::with_capacity(vl);
    for i in 0..(vl / 2) {
        let v = vals[i % vals.len()].wrapping_add((i as u16).wrapping_mul(0x0103));
        out.extend_from_slice(&v.to_le_bytes());
    }
    bytes_to_hex(&out)
}

/// Build `vl_bytes` from repeating little-endian `u32` lanes with distinct values across all lanes.
fn lanes_u32(vl: usize, vals: &[u32]) -> String {
    let mut out = Vec::with_capacity(vl);
    for i in 0..(vl / 4) {
        let v = vals[i % vals.len()];
        out.extend_from_slice(&v.to_le_bytes());
    }
    bytes_to_hex(&out)
}

/// Build `vl_bytes` from repeating little-endian `u64` lanes.
fn lanes_u64(vl: usize, vals: &[u64]) -> String {
    let mut out = Vec::with_capacity(vl);
    for i in 0..(vl / 8) {
        let v = vals[i % vals.len()];
        out.extend_from_slice(&v.to_le_bytes());
    }
    bytes_to_hex(&out)
}

/// Build `vl_bytes` from little-endian `f32` lanes.
fn lanes_f32(vl: usize, vals: &[f32]) -> String {
    let mut out = Vec::with_capacity(vl);
    for i in 0..(vl / 4) {
        out.extend_from_slice(&vals[i % vals.len()].to_bits().to_le_bytes());
    }
    bytes_to_hex(&out)
}

/// Build `vl_bytes` from little-endian `f64` lanes.
fn lanes_f64(vl: usize, vals: &[f64]) -> String {
    let mut out = Vec::with_capacity(vl);
    for i in 0..(vl / 8) {
        out.extend_from_slice(&vals[i % vals.len()].to_bits().to_le_bytes());
    }
    bytes_to_hex(&out)
}

/// Build a predicate byte string of length `vl / 8` from repeating byte mask.
fn pred_repeat(vl: usize, pat: &[u8]) -> String {
    let pl = vl / 8;
    let bytes: Vec<u8> = (0..pl).map(|i| pat[i % pat.len()]).collect();
    bytes_to_hex(&bytes)
}

struct RawSveSpec {
    name: String,
    asm: String,
    gprs: Vec<(u8, u64)>,
    zregs: Vec<(u8, String)>,
    pregs: Vec<(u8, String)>,
    ffr: String,
    nzcv: u8,
    mem_init: Vec<(u64, String)>,
    mem_watch: Vec<(u64, u32)>,
}

fn default_zregs(vl: usize) -> Vec<(u8, String)> {
    vec![
        (0, bytes_to_hex(&pattern_bytes(vl, 0x11, 0x07))),
        (1, bytes_to_hex(&pattern_bytes(vl, 0x83, 0x1d))),
        (2, bytes_to_hex(&pattern_bytes(vl, 0x45, 0x2b))),
        (3, bytes_to_hex(&pattern_bytes(vl, 0xc7, 0x39))),
        (4, bytes_to_hex(&pattern_bytes(vl, 0x29, 0x13))),
        (5, bytes_to_hex(&pattern_bytes(vl, 0xfe, 0x05))),
        (6, bytes_to_hex(&pattern_bytes(vl, 0x77, 0x41))),
        (7, bytes_to_hex(&pattern_bytes(vl, 0x00, 0x11))),
    ]
}

fn default_pregs(vl: usize) -> Vec<(u8, String)> {
    vec![
        (0, pred_repeat(vl, &[0xff, 0xff])),       // all true
        (1, pred_repeat(vl, &[0x55, 0xaa])),       // alternating lanes
        (2, pred_repeat(vl, &[0x11, 0x01])),       // sparse .s/.h lanes
        (3, pred_repeat(vl, &[0x0f, 0xf0])),       // half active
    ]
}

fn make_spec(
    name: &str,
    vl: usize,
    asm: &str,
    gprs: Vec<(u8, u64)>,
    zregs: Vec<(u8, String)>,
    pregs: Vec<(u8, String)>,
    mem_init: Vec<(u64, String)>,
    mem_watch: Vec<(u64, u32)>,
) -> RawSveSpec {
    let full_asm = format!("{}\nret", asm.trim());
    RawSveSpec {
        name: format!("{name}/vl{vl}"),
        asm: full_asm,
        gprs,
        zregs,
        pregs,
        ffr: pred_repeat(vl, &[0xff]),
        nzcv: 0,
        mem_init,
        mem_watch,
    }
}

fn build_specs_for_vl(vl: usize) -> Vec<RawSveSpec> {
    let mut specs = Vec::new();
    let dz = || default_zregs(vl);
    let dp = || default_pregs(vl);
    let data256 = bytes_to_hex(&pattern_bytes(256, 0x10, 0x13));

    // =========================================================================
    // Group A: VL / Element Counts / Predicates / While / FFR
    // Covers census: ptrue, addvl, whilelt, whilelo, incb, inch, incw, cnth, cntw, rdvl, not(p)
    // Plus: addpl, pfalse, ptest, cntp, pfirst, pnext, setffr, wrffr, rdffr/rdffrs
    // =========================================================================
    specs.push(make_spec(
        "ctrl/rdvl_addvl_addpl",
        vl,
        "rdvl x0, #1\nrdvl x1, #-3\naddvl x2, sp, #-2\naddvl sp, sp, #-1\naddpl x3, x4, #5",
        vec![(4, 0x1000)],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/cnt_inc_elem",
        vl,
        "cnth x0\ncntw x1\ncntb x2, vl8\ncntd x3, pow2\nincb x4\ninch x5\nincw x6\nincd x7, all, mul #3",
        vec![(4, 10), (5, 20), (6, 30), (7, 40)],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/ptrue_patterns",
        vl,
        "ptrue p0.h, vl8\nptrue p1.h, vl4\nptrue p2.s, vl4\nptrue p3.h\nptrue p4.s, vl2\nptrue p5.b, vl16\nptrues p6.d, all\npfalse p7.b",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/whilelt_whilelo",
        vl,
        "whilelt p0.s, w0, w1\nwhilelt p1.h, wzr, w2\nwhilelt p2.h, x3, x4\nwhilelo p3.h, wzr, w5\nwhilelo p4.s, x6, x7",
        vec![
            (0, 1),
            (1, 6),
            (2, 5),
            (3, 0xffff_ffff_ffff_fffe),
            (4, 3),
            (5, 7),
            (6, 2),
            (7, 9),
        ],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/pred_not_logic_ptest_cntp",
        vl,
        "not p4.b, p0/z, p1.b\nand p5.b, p0/z, p1.b, p3.b\norr p6.b, p0/z, p2.b, p3.b\neor p7.b, p0/z, p1.b, p3.b\nptest p0, p4.b\ncntp x0, p0, p1.h\ncntp x1, p0, p2.s",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/pfirst_pnext",
        vl,
        "pfalse p4.b\npfirst p4.b, p1, p4.b\npnext p4.h, p1, p4.h\npnext p2.s, p0, p2.s",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "ctrl/ffr_set_wr_rd",
        vl,
        "setffr\nrdffr p4.b\nwrffr p1.b\nrdffr p5.b\nrdffr p6.b, p3/z\nrdffrs p7.b, p3/z",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group B: Memory — Spill/Fill, Contiguous, Broadcast, Multi-Structure, Gather/Scatter, LDFF1/LDNF1
    // Covers census: ldr(z), str(z), ld1b, ld1sb, ld1h, ld1sh, ld1w, ld1rsh,
    //                ld2h, ld2w, st1b, st1h, st1w, st2w, st3h, st4h
    // Plus: ldr/str(p), ld1rqw/ld1rqb, ldff1w, ldnf1w, gather/scatter
    // =========================================================================
    specs.push(make_spec(
        "mem/ldr_str_z_p",
        vl,
        "str z0, [x0]\nstr z1, [x0, #1, mul vl]\nldr z4, [x0]\nldr z5, [x0, #1, mul vl]\nstr p1, [x1]\nstr p3, [x1, #2, mul vl]\nldr p6, [x1]\nldr p7, [x1, #2, mul vl]",
        vec![(0, SVE_DATA_BASE), (1, SVE_DATA_BASE + 0x200)],
        dz(),
        dp(),
        vec![],
        vec![(SVE_DATA_BASE, (2 * vl) as u32), (SVE_DATA_BASE + 0x200, (3 * (vl / 8)) as u32)],
    ));

    specs.push(make_spec(
        "mem/ld1w_st1w_contig",
        vl,
        "ld1w { z4.s }, p0/z, [x0]\nld1w { z5.s }, p1/z, [x0, x1, lsl #2]\nst1w { z4.s }, p0, [x2]\nst1w { z5.s }, p3, [x2, x3, lsl #2]",
        vec![
            (0, SVE_DATA_BASE),
            (1, 3),
            (2, SVE_DATA_BASE + 0x200),
            (3, 8),
        ],
        dz(),
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![(SVE_DATA_BASE + 0x200, 96)],
    ));

    specs.push(make_spec(
        "mem/ld1h_ld1sh_st1h_contig",
        vl,
        "ld1h { z4.h }, p0/z, [x0]\nld1h { z5.h }, p1/z, [x0, x1, lsl #1]\nld1h { z6.s }, p0/z, [x0]\nld1h { z7.s }, p1/z, [x0, x1, lsl #1]\nld1sh { z8.s }, p0/z, [x0, x1, lsl #1]\nst1h { z4.h }, p0, [x2]\nst1h { z5.h }, p1, [x2, x3, lsl #1]\nst1h { z6.s }, p0, [x4]\nst1h { z7.s }, p1, [x4, x3, lsl #1]\nst1h { z8.s }, p0, [x4, #1, mul vl]",
        vec![
            (0, SVE_DATA_BASE),
            (1, 5),
            (2, SVE_DATA_BASE + 0x200),
            (3, 16),
            (4, SVE_DATA_BASE + 0x300),
        ],
        dz(),
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![(SVE_DATA_BASE + 0x200, 96), (SVE_DATA_BASE + 0x300, 96)],
    ));

    specs.push(make_spec(
        "mem/ld1b_ld1sb_st1b_contig",
        vl,
        "ld1b { z4.h }, p0/z, [x0]\nld1b { z5.h }, p1/z, [x0, x1]\nld1b { z6.s }, p0/z, [x0, x1]\nld1b { z7.s }, p0/z, [x0, #1, mul vl]\nld1sb { z8.s }, p0/z, [x0]\nld1sb { z9.s }, p1/z, [x0, x1]\nld1sb { z10.h }, p0/z, [x0]\nld1sb { z11.h }, p1/z, [x0, x1]\nst1b { z4.h }, p0, [x2]\nst1b { z5.h }, p1, [x2, x3]\nst1b { z6.s }, p0, [x4, x3]\nst1b { z7.s }, p0, [x4, #1, mul vl]",
        vec![
            (0, SVE_DATA_BASE),
            (1, 7),
            (2, SVE_DATA_BASE + 0x200),
            (3, 32),
            (4, SVE_DATA_BASE + 0x300),
        ],
        dz(),
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![(SVE_DATA_BASE + 0x200, 96), (SVE_DATA_BASE + 0x300, 96)],
    ));

    specs.push(make_spec(
        "mem/ld1rsh_ld1rq",
        vl,
        "ld1rsh { z4.s }, p0/z, [x0, #2]\nld1rsh { z5.s }, p1/z, [x0, #6]\nld1rqw { z6.s }, p0/z, [x0]\nld1rqb { z7.b }, p1/z, [x0, #16]",
        vec![(0, SVE_DATA_BASE)],
        dz(),
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![],
    ));

    specs.push(make_spec(
        "mem/ld2h_ld2w_st2w_st3h_st4h",
        vl,
        "ld2h { z4.h, z5.h }, p0/z, [x0, x1, lsl #1]\nld2w { z6.s, z7.s }, p0/z, [x0]\nst2w { z6.s, z7.s }, p0, [x2]\nst3h { z0.h - z2.h }, p0, [x3]\nst4h { z0.h - z3.h }, p1, [x4]",
        vec![
            (0, SVE_DATA_BASE),
            (1, 4),
            (2, SVE_DATA_BASE + 0x200),
            (3, SVE_DATA_BASE + 0x300),
            (4, SVE_DATA_BASE + 0x400),
        ],
        dz(),
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![
            (SVE_DATA_BASE + 0x200, (2 * vl) as u32),
            (SVE_DATA_BASE + 0x300, (3 * vl) as u32),
            (SVE_DATA_BASE + 0x400, (4 * vl) as u32),
        ],
    ));

    // Gather loads covering all census forms:
    // ld1h {z.d}, p/z, [z.d]; ld1h {z.d}, p/z, [z.d, #imm];
    // ld1sb {z.s}, p/z, [r, z.s, uxtw]; ld1b {z.s}, p/z, [r, z.s, uxtw]; ld1b {z.s}, p/z, [r, z.s, sxtw]
    // Plus ld1w gather!
    specs.push(make_spec(
        "mem/gather_loads",
        vl,
        "ld1h { z4.d }, p0/z, [z10.d]\nld1h { z5.d }, p1/z, [z10.d, #4]\nld1sb { z6.s }, p0/z, [x0, z11.s, uxtw]\nld1b { z7.s }, p1/z, [x0, z11.s, uxtw]\nld1b { z8.s }, p0/z, [x1, z12.s, sxtw]\nld1w { z9.s }, p0/z, [x0, z11.s, uxtw #2]",
        vec![(0, SVE_DATA_BASE), (1, SVE_DATA_BASE + 0x80)],
        vec![
            (
                10,
                lanes_u64(
                    vl,
                    &[
                        SVE_DATA_BASE + 2,
                        SVE_DATA_BASE + 14,
                        SVE_DATA_BASE + 26,
                        SVE_DATA_BASE + 38,
                    ],
                ),
            ),
            (11, lanes_u32(vl, &[0, 3, 7, 11, 2, 5, 9, 13])),
            (
                12,
                lanes_u32(
                    vl,
                    &[
                        (-4i32) as u32,
                        12,
                        (-16i32) as u32,
                        5,
                        (-1i32) as u32,
                        20,
                        (-32i32) as u32,
                        8,
                    ],
                ),
            ),
        ],
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![],
    ));

    // Scatter stores: st1w & st1b (scalar+vec and vec+imm)
    specs.push(make_spec(
        "mem/scatter_stores",
        vl,
        "st1w { z0.s }, p0, [x0, z10.s, uxtw #2]\nst1b { z1.s }, p1, [x1, z11.s, uxtw]\nst1w { z2.d }, p0, [z12.d, #4]\nst1b { z3.d }, p0, [z13.d]",
        vec![(0, SVE_DATA_BASE + 0x200), (1, SVE_DATA_BASE + 0x300)],
        vec![
            (0, bytes_to_hex(&pattern_bytes(vl, 0x31, 0x09))),
            (1, bytes_to_hex(&pattern_bytes(vl, 0xa2, 0x15))),
            (2, bytes_to_hex(&pattern_bytes(vl, 0x55, 0x0b))),
            (3, bytes_to_hex(&pattern_bytes(vl, 0x99, 0x17))),
            (10, lanes_u32(vl, &[0, 2, 4, 6, 1, 3, 5, 7])),
            (11, lanes_u32(vl, &[0, 3, 6, 9, 12, 15, 18, 21])),
            (
                12,
                lanes_u64(
                    vl,
                    &[
                        SVE_DATA_BASE + 0x400,
                        SVE_DATA_BASE + 0x410,
                        SVE_DATA_BASE + 0x420,
                        SVE_DATA_BASE + 0x430,
                    ],
                ),
            ),
            (
                13,
                lanes_u64(
                    vl,
                    &[
                        SVE_DATA_BASE + 0x480,
                        SVE_DATA_BASE + 0x484,
                        SVE_DATA_BASE + 0x488,
                        SVE_DATA_BASE + 0x48c,
                    ],
                ),
            ),
        ],
        dp(),
        vec![],
        vec![
            (SVE_DATA_BASE + 0x200, 64),
            (SVE_DATA_BASE + 0x300, 32),
            (SVE_DATA_BASE + 0x400, 64),
            (SVE_DATA_BASE + 0x480, 32),
        ],
    ));

    // Note: first-fault (`LDFF1*`), non-fault (`LDNF1*`), and first-fault gather loads fail closed
    // in the Lean model (`.Exception "unmodeled nondeterministic SVE load"`) because Arm `MemNF`
    // permits spurious suppression of any element after the first; they are covered by unit
    // conformance tests in `Arm64/Testing/Conformance/SveConformance.lean` rather than QEMU diff.

    // =========================================================================
    // Group C: Integer ALU, Bitwise, Shifts, Multiply-Accumulate, Dot Product
    // Covers census: add, sub, mul, mla, mad, smax, smin, umin, and, orr, lsl, lsr, asr,
    //                neg, abs, sabd, srshr, urhadd, ssra, sdot
    // Plus SVE2: addp, shadd, sqadd, sqshl, sqdmulh
    // =========================================================================
    specs.push(make_spec(
        "arith/add_sub_all_forms",
        vl,
        "add z4.h, z0.h, z1.h\nadd z5.s, z0.s, z1.s\nadd z2.d, z2.d, #42\nadd z0.h, p1/m, z0.h, z3.h\nadd z1.s, z1.s, #17\nsub z7.h, z2.h, z3.h\nsub z8.s, z2.s, z3.s\nsub z3.h, z3.h, #13\nsub z6.s, z6.s, #29",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/mul_mla_mad_all_forms",
        vl,
        "mul z4.s, z0.s, z1.s\nmul z5.s, z0.s, z2.s[0]\nmul z6.s, z0.s, z2.s[1]\nmul z0.h, z0.h, #-7\nmla z1.s, p1/m, z2.s, z3.s\nmla z2.s, z4.s, z3.s[0]\nmla z2.s, z4.s, z3.s[1]\nmla z2.s, z4.s, z3.s[2]\nmla z2.s, z4.s, z3.s[3]\nmad z5.h, p1/m, z6.h, z7.h\nmad z6.s, p3/m, z4.s, z3.s",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/smax_smin_umin_sabd",
        vl,
        "smax z0.h, p1/m, z0.h, z1.h\nsmax z2.s, p3/m, z2.s, z3.s\nsmax z4.s, z4.s, #-12\nsmax z5.h, z5.h, #25\nsmin z1.h, p1/m, z1.h, z3.h\nsmin z3.s, p3/m, z3.s, z6.s\nsmin z6.s, z6.s, #100\numin z7.s, z7.s, #200\nsabd z8.h, p1/m, z8.h, z2.h",
        vec![],
        {
            let mut z = dz();
            z.push((8, lanes_u16(vl, &[0x8000, 0x7fff, 0x0001, 0xfffe])));
            z
        },
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/neg_abs_not_vec",
        vl,
        "neg z0.h, p1/m, z1.h\nneg z2.s, p3/m, z3.s\nabs z4.s, p1/m, z5.s\nnot z6.s, p3/m, z7.s",
        vec![],
        vec![
            (0, lanes_u16(vl, &[0x1111, 0x2222, 0x3333, 0x4444])),
            (1, lanes_u16(vl, &[0x8000, 0x0001, 0xffff, 0x7fff])),
            (2, lanes_u32(vl, &[0xaaaa_bbbb, 0xcccc_dddd])),
            (3, lanes_u32(vl, &[0x8000_0000, 0xffff_ffff, 0x0000_0042, 0x7fff_ffff])),
            (4, lanes_u32(vl, &[0x1234_5678, 0x9abc_def0])),
            (5, lanes_u32(vl, &[0x8000_0000, 0xffff_fffe, 0x0000_0005, 0x8000_0001])),
            (6, lanes_u32(vl, &[0x0f0f_0f0f, 0xf0f0_f0f0])),
            (7, lanes_u32(vl, &[0x1357_9bdf, 0x2468_ace0])),
        ],
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/and_orr_bit_imm",
        vl,
        "and z0.s, z0.s, #0x00ff00ff\nand z1.h, z1.h, #0x0f0f\norr z4.d, z2.d, z3.d\norr z2.d, z2.d, #0x000000ff000000ff\neor z5.d, z0.d, z1.d\nbic z6.d, z3.d, z2.d",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/shifts_lsl_lsr_asr_srshr_ssra",
        vl,
        "lsl z4.s, z0.s, #5\nlsl z5.h, z1.h, #3\nlsr z6.s, z2.s, #7\nlsr z1.h, p1/m, z1.h, z8.h\nasr z7.s, z3.s, #4\nasr z2.s, p1/m, z2.s, z9.s\nsrshr z3.s, p3/m, z3.s, #3\nssra z0.s, z5.s, #4",
        vec![],
        {
            let mut z = dz();
            z.push((8, lanes_u16(vl, &[0, 1, 5, 15, 16, 20, 3, 7])));
            z.push((9, lanes_u32(vl, &[0, 1, 7, 31, 32, 40, 12, 3])));
            z
        },
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/sdot_all_forms",
        vl,
        "sdot z0.d, z1.h, z2.h\nsdot z3.d, z1.h, z2.h[0]\nsdot z4.d, z1.h, z2.h[1]\nsdot z5.s, z1.b, z2.b\nudot z6.s, z1.b, z2.b[2]",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "arith/sve2_halving_sat_pairwise_mulh",
        vl,
        "urhadd z0.s, p1/m, z0.s, z1.s\nshadd z2.h, p3/m, z2.h, z3.h\nsqadd z4.s, z0.s, z1.s\nsqadd z5.h, p1/m, z5.h, z6.h\nsqshl z6.s, p3/m, z6.s, #5\nsqshl z7.h, p1/m, z7.h, z8.h\nsqdmulh z9.s, z0.s, z1.s\naddp z3.s, p0/m, z3.s, z4.s",
        vec![],
        {
            let mut z = dz();
            z.push((8, lanes_u16(vl, &[1, 3, 0xfffe, 12, 0xfff8, 5, 0, 7])));
            z
        },
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group D: Compares, Moves, Movprfx, Sel, Index, Permutes, Tables, Reductions
    // Covers census: mov (all 6 forms), movprfx, sel, index, cmpgt, cmplt, cmpne,
    //                uzp1, uzp2, trn1, trn2
    // Plus: tbl (1 & 2 reg), tbx, zip1/zip2, ext, rev, saddv/uaddv/smaxv/sminv, compact, lasta/lastb
    // =========================================================================
    specs.push(make_spec(
        "move/mov_all_forms_and_movprfx_sel",
        vl,
        "mov z4.s, w0\nmov z5.h, #-19\nmov z6.h, w1\nmov z7.d, z2.d\nmov z8.h, p1/z, #73\nmov z0.h, p1/m, z1.h\nmovprfx z9, z2\nadd z9.s, p1/m, z9.s, z3.s\nmovprfx z10.s, p1/z, z2.s\nabs z10.s, p1/m, z3.s\nmovprfx z11.s, p3/m, z2.s\nneg z11.s, p3/m, z3.s\nsel z12.h, p1, z0.h, z1.h\nsel z13.s, p3, z2.s, z3.s",
        vec![(0, 0x1234_5678), (1, 0xabcd)],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "move/index_and_compares",
        vl,
        "index z4.d, #-5, #7\nindex z5.s, #3, #-2\nindex z6.h, w0, w1\ncmpgt p4.h, p0/z, z0.h, z1.h\ncmplt p5.s, p1/z, z2.s, #-4\ncmpne p6.h, p0/z, z3.h, #0\ncmpeq p7.s, p3/z, z4.s, z5.s",
        vec![(0, 11), (1, 0xffff_fffd)],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "perm/uzp_trn_zip_ext_rev",
        vl,
        "uzp1 z4.h, z0.h, z1.h\nuzp2 z5.h, z0.h, z1.h\ntrn1 z6.s, z0.s, z1.s\ntrn2 z7.s, z0.s, z1.s\ntrn1 z8.d, z2.d, z3.d\ntrn2 z9.d, z2.d, z3.d\nzip1 z10.h, z0.h, z1.h\nzip2 z11.s, z2.s, z3.s\next z0.b, z0.b, z1.b, #5\nrev z12.s, z2.s",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "perm/tbl_tbx_compact_reduce_last",
        vl,
        "tbl z4.b, { z0.b }, z8.b\ntbl z5.b, { z0.b, z1.b }, z9.b\ntbx z6.b, z0.b, z8.b\ncompact z7.s, p1, z2.s\nsaddv d10, p0, z0.h\nuaddv d11, p1, z1.s\nsmaxv s12, p0, z2.s\nsminv s13, p3, z3.s\nlasta w0, p1, z0.s\nlastb w1, p1, z1.h",
        vec![],
        {
            let mut z = dz();
            // Mix in-range and out-of-range table indices across VL=16 and VL=32.
            let idx1: Vec<u8> = (0..vl).map(|i| ((i * 5 + 3) % (vl + 8)) as u8).collect();
            let idx2: Vec<u8> = (0..vl).map(|i| ((i * 7 + 1) % (2 * vl + 8)) as u8).collect();
            z.push((8, bytes_to_hex(&idx1)));
            z.push((9, bytes_to_hex(&idx2)));
            z
        },
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group E: SVE2 Widening, Narrowing, DSP, Bitwise Ternary
    // Covers census: smlalb, smlalt, smullb, smullt, saddwb, saddwt, saba,
    //                sqrshrnb, sqrshrnt, sqxtunb, sqxtnb, sqxtnt
    // Plus SVE2: bsl, eor3, bcax, xar, addhnb, raddhnt
    // =========================================================================
    specs.push(make_spec(
        "sve2/smlalb_smlalt_smullb_smullt",
        vl,
        "smlalb z0.s, z1.h, z2.h[0]\nsmlalb z0.s, z1.h, z2.h[1]\nsmlalb z0.s, z1.h, z2.h[2]\nsmlalb z0.s, z1.h, z2.h[3]\nsmlalb z0.s, z1.h, z2.h[4]\nsmlalb z0.s, z1.h, z2.h[5]\nsmlalt z3.s, z1.h, z2.h[0]\nsmlalt z3.s, z1.h, z2.h[1]\nsmlalt z3.s, z1.h, z2.h[2]\nsmlalt z3.s, z1.h, z2.h[3]\nsmlalt z3.s, z1.h, z2.h[4]\nsmlalt z3.s, z1.h, z2.h[5]\nsmullb z4.s, z1.h, z2.h\nsmullb z5.s, z1.h, z2.h[4]\nsmullt z6.s, z1.h, z2.h\nsmullt z7.s, z1.h, z2.h[4]",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "sve2/saddwb_saddwt_saba",
        vl,
        "saddwb z4.s, z0.s, z1.h\nsaddwt z5.s, z0.s, z1.h\nsaba z2.h, z1.h, z3.h",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "sve2/narrow_sqrshrn_sqxtn_sqxtun_addhn",
        vl,
        "sqrshrnb z4.h, z0.s, #6\nsqrshrnt z4.h, z1.s, #6\nsqxtnb z5.h, z0.s\nsqxtnt z5.h, z1.s\nsqxtunb z6.b, z2.h\nsqxtunt z6.b, z3.h\naddhnb z7.h, z0.s, z1.s\nraddhnt z7.h, z2.s, z3.s",
        vec![],
        vec![
            (0, lanes_u32(vl, &[0x0012_3456, 0x8000_0000, 0x7fff_ffff, 0xffff_ff80, 0x0000_0020, 0xffff_ffe0, 0x007f_ffff, 0xff80_0001])),
            (1, lanes_u32(vl, &[0x0000_07ff, 0xffff_f800, 0x1234_5678, 0xedc0_0000, 0x0001_0000, 0xffff_0000, 0x0000_003f, 0x8000_0001])),
            (2, lanes_u16(vl, &[0x0000, 0x00ff, 0x0100, 0x7fff, 0x8000, 0xffff, 0x007f, 0x0080])),
            (3, lanes_u16(vl, &[0x0042, 0x0200, 0xfff0, 0x00fe, 0x0101, 0x8001, 0x7ffe, 0x0001])),
        ],
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "sve2/bit_ternary_bsl_eor3_bcax_xar",
        vl,
        "bsl z0.d, z0.d, z1.d, z2.d\neor3 z3.d, z3.d, z1.d, z2.d\nbcax z4.d, z4.d, z1.d, z2.d\nxar z5.s, z5.s, z1.s, #7\nxar z6.d, z6.d, z2.d, #19",
        vec![],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group F: SVE Floating-Point
    // fadd, fsub, fmul, fdiv, fmla, fmad, fmin, fmax, fcvt, scvtf, fcvtzs, fcmeq, faddv
    // =========================================================================
    specs.push(make_spec(
        "fp/fadd_fsub_fmul_fdiv_s",
        vl,
        "fadd z4.s, z0.s, z1.s\nfsub z5.s, z0.s, z1.s\nfmul z6.s, z0.s, z1.s\nfdiv z2.s, p0/m, z2.s, z3.s\nfadd z0.s, p1/m, z0.s, #1.0\nfmul z1.s, p1/m, z1.s, #0.5",
        vec![],
        vec![
            (0, lanes_f32(vl, &[1.5, -2.25, 0.0, 100.5, -0.125, 3.75, 42.0, -7.5])),
            (1, lanes_f32(vl, &[0.5, 4.0, -0.0, -50.25, 0.125, 2.0, -10.5, 1.25])),
            (2, lanes_f32(vl, &[9.0, -15.0, 1.0, 7.5, -3.0, 12.0, 0.5, -8.0])),
            (3, lanes_f32(vl, &[3.0, 2.0, 4.0, -2.5, -1.5, 4.0, 2.0, 4.0])),
        ],
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "fp/fmla_fmad_fmin_fmax_s",
        vl,
        "fmla z0.s, p1/m, z1.s, z2.s\nfmad z3.s, p0/m, z1.s, z2.s\nfmin z4.s, p0/m, z4.s, z1.s\nfmax z5.s, p1/m, z5.s, z2.s\nfminnm z6.s, p0/m, z6.s, z1.s\nfmaxnm z7.s, p0/m, z7.s, z2.s",
        vec![],
        vec![
            (0, lanes_f32(vl, &[1.0, -2.0, 0.5, 3.25, -4.5, 0.0, 10.0, -1.5])),
            (1, lanes_f32(vl, &[2.5, -3.0, 4.0, -1.5, 0.25, -0.0, 2.0, 5.0])),
            (2, lanes_f32(vl, &[-1.25, 0.5, 2.0, 4.0, -8.0, 3.0, -0.5, 1.5])),
            (3, lanes_f32(vl, &[0.75, 1.5, -2.5, 3.0, 4.0, -5.0, 6.0, -7.0])),
            (4, lanes_f32(vl, &[3.0, -10.0, 0.0, -1.5, 1.0, 0.0, 5.0, -2.0])),
            (5, lanes_f32(vl, &[-5.0, 2.0, 1.0, 8.0, -1.0, -0.0, 0.25, 9.0])),
            (6, lanes_f32(vl, &[f32::NAN, 2.0, -3.0, 4.0, f32::INFINITY, -1.0, 0.0, 7.0])),
            (7, lanes_f32(vl, &[1.0, f32::NAN, 5.0, -6.0, 2.0, f32::NEG_INFINITY, 0.0, -3.0])),
        ],
        dp(),
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "fp/fcvt_scvtf_fcvtzs_fcmeq_faddv",
        vl,
        "scvtf z4.s, p0/m, z0.s\nfcvtzs z5.s, p0/m, z1.s\nfcvt z6.d, p0/m, z1.s\nfcvt z7.s, p0/m, z2.d\nfcmeq p4.s, p0/z, z1.s, z3.s\nfcmlt p5.s, p0/z, z1.s, #0.0\nfaddv s8, p0, z1.s\nfaddv d9, p0, z2.d",
        vec![],
        vec![
            (0, lanes_u32(vl, &[0, 1, (-1i32) as u32, 42, (-1000i32) as u32, 0x0010_0000, (-7i32) as u32, 12345])),
            (1, lanes_f32(vl, &[1.75, -2.9, 0.0, 3.5, -0.25, 10.5, -4.0, 2.25])),
            (2, lanes_f64(vl, &[1.5, -3.25, 0.5, 12.75])),
            (3, lanes_f32(vl, &[1.75, 2.9, -0.0, 3.5, -0.25, 9.5, -4.0, 2.25])),
        ],
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group G: NEON-after-SVE V/Z Upper-Bit Zeroing (critical at VL=256!)
    // =========================================================================
    specs.push(make_spec(
        "interop/neon_after_sve_z_upper_zeroing",
        vl,
        "add v0.4s, v0.4s, v1.4s\nfadd s2, s2, s3\nldr q4, [x0]\nfmov d5, x1\nadd z6.s, z0.s, z1.s\nadd z7.s, z4.s, z5.s",
        vec![(0, SVE_DATA_BASE), (1, 0x3ff0_0000_0000_0000)],
        vec![
            // All 32 bytes non-zero so VL=256 upper half [255:128] is unmistakably tested!
            (0, bytes_to_hex(&pattern_bytes(vl, 0xa1, 0x03))),
            (1, bytes_to_hex(&pattern_bytes(vl, 0x55, 0x07))),
            (2, lanes_f32(vl, &[1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5, 8.5])),
            (3, lanes_f32(vl, &[0.25, 1.25, 2.25, 3.25, 4.25, 5.25, 6.25, 7.25])),
            (4, bytes_to_hex(&pattern_bytes(vl, 0xee, 0x11))),
            (5, bytes_to_hex(&pattern_bytes(vl, 0xdd, 0x13))),
        ],
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![],
    ));

    // =========================================================================
    // Group H: Subtle ARM ASL Corner Cases & Edge Predicates / Saturating Inc/Dec
    // Regresses PTRUES partial-pattern C flag, WHILELE/WHILELS/WHILEGE/WHILEHS
    // wrap-around boundaries, EORBT/EORTB untouched-lane source (Zd), CLASTA/CLASTB
    // scalar fallback truncation to esize, narrowing FCVTZS sign-extension to 64-bit
    // container, CTERMEQ/CTERMNE (32 & 64-bit), and SQINC*/UQINC*/SQDEC*/UQDEC*.
    // =========================================================================
    specs.push(make_spec(
        "edge/asl_subtle_corners",
        vl,
        "whilele p1.s, w0, w1\ncset x10, cs\nwhilels p2.s, w2, w3\nwhilege p3.s, w4, w5\nwhilehs p4.s, w6, w7\neorbt z0.h, z1.h, z2.h\neortb z3.h, z1.h, z2.h\nclasta w8, p5, w8, z1.b\nclastb w9, p5, w9, z1.h\nfcvtzs z6.s, p6/m, z7.d\nptrues p0.s, vl2",
        vec![
            (0, 0x7fff_ffff),
            (1, 0x7fff_ffff),
            (2, 0xffff_ffff),
            (3, 0xffff_ffff),
            (4, 0x8000_0000),
            (5, 0x8000_0000),
            (6, 0),
            (7, 0),
            (8, 0x1234_5678),
            (9, 0x9abc_def0),
        ],
        vec![
            (0, bytes_to_hex(&pattern_bytes(vl, 0x11, 0x01))),
            (1, bytes_to_hex(&pattern_bytes(vl, 0x22, 0x03))),
            (2, bytes_to_hex(&pattern_bytes(vl, 0x44, 0x05))),
            (3, bytes_to_hex(&pattern_bytes(vl, 0x88, 0x07))),
            (6, bytes_to_hex(&pattern_bytes(vl, 0xaa, 0x01))),
            (7, lanes_f64(vl, &[-1.0, -2.5, 3.0, -0.5, 100.25, -42.75])),
        ],
        vec![
            (5, pred_repeat(vl, &[0x00])),
            (6, pred_repeat(vl, &[0xff])),
        ],
        vec![],
        vec![],
    ));

    specs.push(make_spec(
        "edge/cterm_and_sat_inc_dec",
        vl,
        "ctermeq w0, w1\ncset x10, cs\nctermne w0, w2\ncset x11, cs\nctermeq x3, x4\ncset x12, cs\nctermne x3, x4\ncset x13, cs\nsqincb x5\nuqincb w6\nsqdech x7, all, mul #4\nuqdecw x8\nsqincd x9\nuqdecd w14\nsqincb x15\nuqdecb w16",
        vec![
            (0, 42),
            (1, 42),
            (2, 43),
            (3, 0x1122_3344_5566_7788),
            (4, 0x1122_3344_5566_7789),
            (5, 10),
            (6, 0xffff_fffc),
            (7, 0x8000_0000_0000_0004),
            (8, 2),
            (9, 0x7fff_ffff_ffff_fffe),
            (14, 1),
            (15, 0x7fff_ffff_ffff_fffc),
            (16, 3),
        ],
        dz(),
        dp(),
        vec![],
        vec![],
    ));

    // =========================================================================
    // Group I: Full Final Census Delta (+32 C Elites + +3 Rust SVE2 + BRK* family)
    // =========================================================================
    specs.push(make_spec(
        "delta/sve2_arith_mem_permute_cmp",
        vl,
        "sqadd z0.h, z1.h, z2.h\nuqsub z3.h, z1.h, z2.h\nuqsub z3.h, z3.h, #12\nuqsub z4.b, z1.b, z2.b\nsqrdmulh z5.h, z1.h, z2.h\nsqrdmulh z6.h, z1.h, z2.h[2]\nusra z7.s, z1.s, #4\nsrhadd z0.h, p1/m, z0.h, z2.h\nusqadd z4.b, p1/m, z4.b, z2.b\numulh z8.h, z1.h, z2.h\nsubr z8.h, z8.h, #7\nadr z9.s, [z10.s, z11.s, lsl #2]\nld1rh { z12.h }, p0/z, [x0, #6]\nld1rw { z13.s }, p0/z, [x0, #12]\nld1rd { z14.d }, p1/z, [x0, #16]\nld2b { z15.b, z16.b }, p0/z, [x0, x1]\nld1b { z17.d }, p0/z, [x0, z18.d]\nld1b { z19.d }, p1/z, [z20.d, #5]\nuunpklo z21.h, z1.b\nuunpkhi z22.h, z1.b\nsunpklo z23.s, z2.h\nsunpkhi z24.h, z2.b\next z21.b, z21.b, z22.b, #4\nzip1 z25.h, z1.h, z2.h\neor z25.h, z25.h, #0x00ff\ntbl z26.b, { z1.b }, z27.b\ncmpeq p4.s, p0/z, z10.s, #4\ncmphi p5.b, p0/z, z1.b, z2.b\ncmphs p6.h, p0/z, z1.h, z2.h\nbic p7.b, p0/z, p5.b, p6.b\ncntp x2, p0, p7.b\norv h28, p1, z1.h\nsaddv d29, p0, z2.h\nclastb h30, p1, h30, z2.h\nlasta w3, p1, z2.h\nlslr z22.h, p1/m, z22.h, z2.h\nlsrr z24.h, p1/m, z24.h, z2.h",
        vec![(0, SVE_DATA_BASE), (1, 5)],
        vec![
            (0, bytes_to_hex(&pattern_bytes(vl, 0x11, 0x07))),
            (1, bytes_to_hex(&pattern_bytes(vl, 0x83, 0x1d))),
            (2, bytes_to_hex(&pattern_bytes(vl, 0x45, 0x2b))),
            (7, bytes_to_hex(&pattern_bytes(vl, 0x29, 0x13))),
            (10, lanes_u32(vl, &[4, 8, 12, 4, 20, 4, 28, 32])),
            (11, lanes_u32(vl, &[1, 3, 5, 7, 2, 4, 6, 8])),
            (18, lanes_u64(vl, &[1, 7, 13, 19, 25, 31])),
            (
                20,
                lanes_u64(
                    vl,
                    &[
                        SVE_DATA_BASE + 2,
                        SVE_DATA_BASE + 10,
                        SVE_DATA_BASE + 18,
                        SVE_DATA_BASE + 26,
                        SVE_DATA_BASE + 34,
                        SVE_DATA_BASE + 42,
                    ],
                ),
            ),
            (27, bytes_to_hex(&(0..vl).map(|i| ((i * 3 + 1) % (vl + 4)) as u8).collect::<Vec<u8>>())),
            (30, bytes_to_hex(&pattern_bytes(vl, 0x77, 0x11))),
        ],
        dp(),
        vec![(SVE_DATA_BASE, data256.clone())],
        vec![],
    ));

    specs.push(make_spec(
        "delta/rust_sve2_ternary_and_brk",
        vl,
        "eor3 z0.d, z0.d, z1.d, z2.d\nbsl z3.d, z3.d, z4.d, z5.d\nbrkb p4.b, p0/z, p1.b\nbrkb p5.b, p2/m, p1.b\nbrka p6.b, p0/z, p1.b\nbrkas p7.b, p0/z, p1.b\ncset x10, mi\ncset x11, eq\ncset x12, cs\nbrkbs p8.b, p0/z, p3.b\ncset x13, cs\nbrkpa p9.b, p0/z, p6.b, p1.b\nbrkpb p10.b, p0/z, p6.b, p1.b\nbrkpas p11.b, p0/z, p6.b, p3.b\ncset x14, cs\nbrkpbs p12.b, p0/z, p6.b, p3.b\ncset x15, cs\nbrkn p13.b, p0/z, p6.b, p13.b\nbrkns p14.b, p0/z, p0.b, p14.b",
        vec![],
        dz(),
        vec![
            (0, pred_repeat(vl, &[0xff, 0xff])),
            (1, pred_repeat(vl, &[0x08, 0x20])),
            (2, pred_repeat(vl, &[0x55, 0xaa])),
            (3, pred_repeat(vl, &[0x04, 0x10])),
            (5, pred_repeat(vl, &[0xa5, 0x5a])),
            (13, pred_repeat(vl, &[0x3c, 0xc3])),
            (14, pred_repeat(vl, &[0x0f, 0xf0])),
        ],
        vec![],
        vec![],
    ));

    specs
}

/// Build the complete assembled SVE/SVE2 differential test suite across all requested `vls`
/// (default `[16, 32, 48]`, i.e. VL=128, VL=256, and non-power-of-2 VL=384).
pub fn build_sve_diff_suite(vls: &[u16]) -> Result<Vec<SveTestCase>> {
    let mut raw_specs = Vec::new();
    let mut raw_vls = Vec::new();
    for &vl in vls {
        let specs = build_specs_for_vl(vl as usize);
        raw_vls.extend(std::iter::repeat_n(vl, specs.len()));
        raw_specs.extend(specs);
    }

    let assembler = LlvmAssembler::discover()?;
    let asm_items: Vec<(u64, &str)> = raw_specs
        .iter()
        .map(|s| (SVE_CODE_BASE, s.asm.as_str()))
        .collect();
    let all_words = assembler.assemble_batch(&asm_items)?;

    let mut cases = Vec::with_capacity(raw_specs.len());
    for ((spec, vl_bytes), words) in raw_specs.into_iter().zip(raw_vls).zip(all_words) {
        cases.push(SveTestCase {
            name: spec.name,
            vl_bytes,
            words,
            gprs: spec.gprs,
            zregs: spec.zregs,
            pregs: spec.pregs,
            ffr: spec.ffr,
            nzcv: spec.nzcv,
            mem_init: spec.mem_init,
            mem_watch: spec.mem_watch,
        });
    }
    Ok(cases)
}

/// Run the full Lean vs QEMU SVE/SVE2 differential validation suite across `VL=16B`, `VL=32B`, and
/// non-power-of-2 `VL=48B`.
pub fn run_sve_differential_validation(
    repo_root: &Path,
    explicit_diff_eval_bin: Option<&Path>,
    filter: Option<&str>,
    print_vectors: usize,
) -> Result<bool> {
    let diff_eval_bin = ensure_diff_eval_bin(repo_root, explicit_diff_eval_bin)?;
    let runner = QemuSveRunner::build()?;

    const VLS: &[u16] = &[16, 32, 48];
    let mut suite = build_sve_diff_suite(VLS)?;
    if let Some(pat) = filter {
        suite.retain(|tc| tc.name.contains(pat));
    }

    let total_words: usize = suite.iter().map(|tc| tc.words.len()).sum();
    println!(
        "Running {} SVE/SVE2 differential test cases ({total_words} instruction words) across VL=16B, VL=32B & VL=48B (Lean `diff_eval --eval-sve` vs `qemu-aarch64`)...",
        suite.len()
    );

    let mut ordered_cases = Vec::with_capacity(suite.len());
    let mut qemu_results = Vec::with_capacity(suite.len());
    for &vl in VLS {
        let vl_cases: Vec<SveTestCase> = suite.iter().filter(|c| c.vl_bytes == vl).cloned().collect();
        let vl_qemu = runner.run_batch(vl, &vl_cases)?;
        ordered_cases.extend(vl_cases);
        qemu_results.extend(vl_qemu);
    }

    let lean_results = run_lean_sve_batch(&diff_eval_bin, repo_root, &ordered_cases)?;

    let mut per_vl: Vec<(u16, usize, usize)> = VLS.iter().map(|&vl| (vl, 0, 0)).collect();

    for (idx, ((tc, lean), qemu)) in ordered_cases
        .iter()
        .zip(&lean_results)
        .zip(&qemu_results)
        .enumerate()
    {
        let diffs = diff_sve_results(lean, qemu);
        if idx < print_vectors {
            println!(
                "Vector [{}/{}]: {} (VL={}B, {} words) -> {}",
                idx + 1,
                ordered_cases.len(),
                tc.name,
                tc.vl_bytes,
                tc.words.len(),
                if diffs.is_empty() { "PASS" } else { "FAIL" }
            );
        }
        let slot = per_vl
            .iter_mut()
            .find(|(vl, _, _)| *vl == tc.vl_bytes)
            .expect("vl slot");
        if diffs.is_empty() {
            slot.1 += 1;
        } else {
            slot.2 += 1;
            println!("[FAIL] {} (VL={}B):", tc.name, tc.vl_bytes);
            for d in diffs.iter().take(10) {
                println!("    {d}");
            }
        }
    }

    let passed: usize = per_vl.iter().map(|(_, p, _)| *p).sum();
    let failed: usize = per_vl.iter().map(|(_, _, f)| *f).sum();
    println!("\nSVE/SVE2 Differential Validation Summary (Lean vs QEMU):");
    for (vl, p, f) in &per_vl {
        println!("  VL={vl}B ({}-bit) : passed={p}, failed={f}", (*vl as u32) * 8);
    }
    println!("  Total            : passed={passed}, failed={failed} ({total_words} words)");

    Ok(failed == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qemu_sve_stub_vl16_vl32_vl48() {
        let runner = QemuSveRunner::build().expect("compile freestanding QEMU SVE2 stub");
        let suite =
            build_sve_diff_suite(&[16, 32, 48]).expect("assemble full SVE/SVE2 test suite");
        assert!(
            suite.len() >= 100,
            "expected comprehensive suite across 3 VLs, got {}",
            suite.len()
        );

        let vl16: Vec<SveTestCase> = suite.iter().filter(|c| c.vl_bytes == 16).cloned().collect();
        let vl32: Vec<SveTestCase> = suite.iter().filter(|c| c.vl_bytes == 32).cloned().collect();
        let vl48: Vec<SveTestCase> = suite.iter().filter(|c| c.vl_bytes == 48).cloned().collect();
        assert_eq!(vl16.len(), vl32.len());
        assert_eq!(vl16.len(), vl48.len());

        let res16 = runner
            .run_batch(16, &vl16)
            .expect("run full SVE/SVE2 suite on QEMU VL=16B");
        let res32 = runner
            .run_batch(32, &vl32)
            .expect("run full SVE/SVE2 suite on QEMU VL=32B");
        let res48 = runner
            .run_batch(48, &vl48)
            .expect("run full SVE/SVE2 suite on QEMU VL=48B");
        assert_eq!(res16.len(), vl16.len());
        assert_eq!(res32.len(), vl32.len());
        assert_eq!(res48.len(), vl48.len());

        // Spot-check RDVL returns exact architectural VL (16 vs 32 vs 48) in X0.
        assert_eq!(res16[0].gprs[0], "0x0000000000000010");
        assert_eq!(res32[0].gprs[0], "0x0000000000000020");
        assert_eq!(res48[0].gprs[0], "0x0000000000000030");

        // Spot-check NEON-after-SVE upper-128-bit zeroing at VL=256:
        // Z0[255:128], Z2[255:128], Z4[255:128], Z5[255:128] must be zero, while Z1[255:128] is non-zero.
        let interop32 = res32
            .iter()
            .find(|r| r.name.starts_with("interop/neon_after_sve_z_upper_zeroing"))
            .expect("interop test result");
        assert_eq!(&interop32.zregs[0][32..64], "00000000000000000000000000000000");
        assert_eq!(&interop32.zregs[2][32..64], "00000000000000000000000000000000");
        assert_eq!(&interop32.zregs[4][32..64], "00000000000000000000000000000000");
        assert_eq!(&interop32.zregs[5][32..64], "00000000000000000000000000000000");
        assert_ne!(&interop32.zregs[1][32..64], "00000000000000000000000000000000");
    }
}
