// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Real compiled AArch64 `CodeAtom` lifting, emission, and Lean E2E alignment tests.
//!
//! Exercises `vdec-core` + `vdec-arm64` across verbatim compiled AArch64 machine-code atoms
//! spanning micro (`<100i`) and small (`100-500i`) functions under both `LeakModel::Erased`
//! and `LeakModel::Traced`:
//! 1. `boundCalc` (7i, `.erased`): micro pure scalar arithmetic
//! 2. `windowSlide` (24i, `.traced`, 2 shards): loop CFG + 16-bit loads/stores + balanced sharding
//! 3. `tableZero` (25i, `.erased`): `MOVI v0.2d, #0` + `STP Q0, Q0` 128-bit SIMD zeroing loop
//! 4. `streamEncode` (72i, `.erased`): multi-block CFG + `CCMP` (`CondCompareImm`) + 3 calls + 5-arg ABI
//! 5. `frameResume` (20i, `.traced`): 2-step multi-SP prologue (1184B frame) + calls + noreturn `abort`
//! 6. `encodedPtrDecode` (103i, `.traced`, 3 shards): small 40-block CFG + calls + noreturn `abort` + 3-shard tree
//! 7. `fieldSqrKernel` (71i, `.traced`): crypto loop with `UMULH` `.ditSafe` `Arm64Raw` islands + `EXTR`
//! 8. `errnoSwitch` (86i, `.erased`, 2 shards): 41-block CFG + recovered 122-arm `Term::Switch` jump table
//! 9. `aesGcmDitRound` (8i, `.traced`): `FEAT_DIT` AES + PMULL + SHA256 crypto round (`LDP/STP Q128` + `Arm64Raw`)
//! 10. Verbatim snapshot consistency check with `ProofLib/Arm64/Testing/V4/RealAtomV4Tests.lean`

use std::collections::BTreeMap;
use std::path::PathBuf;
use vdec_arm64::{
    Arm64Loc, Arm64SwitchTable, aapcs64_call_conv, aapcs64_default, aapcs64_from_locs,
    arm64_v4_emit_config, emit_arm64_v4_certs, lift_arm64_v4, lift_arm64_v4_with_jump_tables,
};
use vdec_core::call_conv::{CallConvRegistry, CallConvSource, InferredCallConv};
use vdec_core::ir::{BinOp, CorePureOp, Op, Term, W};
use vdec_core::isa::{RelocInfo, RelocKind, V4LiftConfig};
use vdec_core::leak::{LeakModel, analyze_leak_events};

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

fn extract_private_decls(lean_src: &str, ns: &str) -> String {
    let start_marker = format!("namespace {ns}\n");
    let end_marker = format!("end {ns}");
    let start = lean_src
        .find(&start_marker)
        .unwrap_or_else(|| panic!("missing `{start_marker}` in emitted Lean"))
        + start_marker.len();
    let end = lean_src[start..]
        .find(&end_marker)
        .unwrap_or_else(|| panic!("missing `{end_marker}` in emitted Lean"))
        + start;
    let body = &lean_src[start..end];
    let mut out = String::new();
    for line in body.lines() {
        if line.starts_with("open ") {
            continue;
        }
        let stripped = line
            .replace("@[expose] public def ", "def ")
            .replace("public theorem ", "theorem ");
        out.push_str(&stripped);
        out.push('\n');
    }
    out.trim().to_string()
}

fn register_cc(
    reg: &mut CallConvRegistry<Arm64Loc>,
    sym: &str,
    gpr_args: usize,
    gpr_rets: usize,
    is_noreturn: bool,
) {
    reg.register(
        sym,
        InferredCallConv {
            cc: aapcs64_call_conv(
                format!("aapcs64_{gpr_args}_{gpr_rets}"),
                gpr_args,
                gpr_rets,
                0,
                0,
                false,
            ),
            source: CallConvSource::SameModule,
            is_noreturn,
        },
    );
}

// Verbatim compiled AArch64 machine-code words from real library atoms.
const BOUND_CALC_WORDS: &[u32] = &[
        0x8b403008, 0x8b403908, 0x8b406508, 0x91003508, 0xeb00011f, 0xda9f2100,
        0xd65f03c0,
];

const WINDOW_SLIDE_WORDS: &[u32] = &[
        0xb940840a, 0xf9403c09, 0xb9405008, 0x8b0a052b, 0x2a0803e9, 0xd100096b,
        0x7940016c, 0x6b08018c, 0x1a8c33ec, 0x7100054a, 0x781fe56c, 0x54ffff61,
        0xf940380a, 0x8b08054a, 0xd100094a, 0x7940014b, 0x6b08016b, 0x1a8b33eb,
        0x71000529, 0x781fe54b, 0x54ffff61, 0x52800028, 0xb9174808, 0xd65f03c0,
];

const TABLE_ZERO_WORDS: &[u32] = &[
        0x52801a88, 0x7828681f, 0x91001108, 0xf115311f, 0x54ffffa1, 0xaa1f03e8,
        0x91272009, 0x7828693f, 0x91001108, 0xf101e11f, 0x54ffffa1, 0xaa1f03e8,
        0x912af009, 0x7828693f, 0x91001108, 0xf101311f, 0x54ffffa1, 0x6f00e400,
        0x52800028, 0x5282e309, 0xb9170c1f, 0x7909a808, 0x3ca96800, 0xb917281f,
        0xd65f03c0,
];

const STREAM_ENCODE_WORDS: &[u32] = &[
        0xd102c3ff, 0xf100005f, 0xa90957f6, 0xaa0003f5, 0xfa400864, 0x12800020,
        0xa9077bfd, 0x1a9f07e8, 0xa9085ff8, 0x9101c3fd, 0xa90a4ff4, 0xb40006e1,
        0x370006c8, 0xf9400036, 0xaa0303f4, 0xaa0103f3, 0xb5000055, 0xb5000636,
        0x90000008, 0x91000108, 0x910003e0, 0x2a0403e1, 0xaa0203f7, 0xaa0803e2,
        0x52800e03, 0xf900027f, 0xa904ffff, 0xf90023ff, 0x94000000, 0x350004a0,
        0x2a1f03e8, 0xf9000ff5, 0x52800098, 0xb90023ff, 0xf90003f7, 0x12800017,
        0xb9000bff, 0x34000148, 0xb9400be8, 0x340001c8, 0xf100029f, 0x910003e0,
        0x1a9f0301, 0x94000000, 0x350001c0, 0xb94023e8, 0x35ffff08, 0xeb1702df,
        0x9a9732c8, 0xcb0802d6, 0xb90023e8, 0xb9400be8, 0x35fffe88, 0xeb17029f,
        0x9a973288, 0xcb080294, 0xb9000be8, 0x17ffffef, 0xf9400fe8, 0xcb150108,
        0xf9000268, 0x2a0003f3, 0x910003e0, 0x94000000, 0x7100067f, 0x1a9303e0,
        0xa94a4ff4, 0xa94957f6, 0xa9485ff8, 0xa9477bfd, 0x9102c3ff, 0xd65f03c0,
];

const FRAME_RESUME_WORDS: &[u32] = &[
        0xa9be7bfd, 0xa9014ffc, 0x910003fd, 0xd11203ff, 0xaa0003f3, 0x9109c3e0,
        0x94000000, 0xf9400a63, 0xb50000c3, 0x9109c3e0, 0x910003e1, 0xaa1303e2,
        0x94000000, 0x94000000, 0xf9400e64, 0x9109c3e0, 0x910003e1, 0xaa1303e2,
        0x94000000, 0x94000000,
];

const ENCODED_PTR_DECODE_WORDS: &[u32] = &[
        0xa9bd7bfd, 0xf9000bf5, 0xa9024ff4, 0x910003fd, 0x12000c68, 0xf9400033,
        0x71000d1f, 0x5400014d, 0x7100251f, 0x5400038d, 0x7100291f, 0x54000760,
        0x71002d1f, 0x54000780, 0x7100311f, 0x54000620, 0x14000054, 0x7100051f,
        0x5400018c, 0x340005a8, 0x7100051f, 0x540009e1, 0xaa0103e0, 0xaa0203e1,
        0x2a0303f4, 0xaa0403f5, 0x94000000, 0xaa1503e4, 0x2a1403e3, 0x1400002f,
        0x7100091f, 0x54000480, 0x71000d1f, 0x54000861, 0xaa1303e8, 0xb8404500,
        0x14000027, 0x7100111f, 0x54000340, 0x7100251f, 0x54000781, 0xaa1f03e8,
        0x928000ca, 0xaa1303e9, 0xaa1303eb, 0xeb02017f, 0x540006c0, 0x3840156c,
        0x91001d4a, 0x91000529, 0x9240198d, 0x9aca21ad, 0xaa0801a8, 0x373fff0c,
        0x11001d4b, 0x9280000d, 0xf100e55f, 0x528007ea, 0x9acb21ab, 0xf9000029,
        0x7a4a3180, 0x9a9f816a, 0xaa0a0100, 0x1400000d, 0xaa1303e8, 0xf8408500,
        0x14000009, 0xaa1303e8, 0x78402500, 0x14000006, 0xaa1303e8, 0x78802500,
        0x14000003, 0xaa1303e8, 0xb8804500, 0xf9000028, 0x12001c68, 0x53041908,
        0x7100051f, 0x5400016c, 0x34000088, 0x7100051f, 0x54000241, 0x8b130000,
        0x36380043, 0xf9400000, 0xa9424ff4, 0xf9400bf5, 0xa8c37bfd, 0xd65f03c0,
        0x71000d1f, 0x540000cc, 0x54000121, 0xb40000e4, 0x8b040000, 0x363ffee3,
        0x17fffff5, 0x7100111f, 0x54000040, 0x7100151f, 0x94000000, 0x7100091f,
        0x94000000,
];

const FIELD_SQR_KERNEL_WORDS: &[u32] = &[
        0xd28004d3, 0xd2800274, 0x9b017c05, 0x9bc17c06, 0x9b037c07, 0x9bc37c08,
        0x9b027c0d, 0x9bc27c0e, 0x9b027c2f, 0x9bc27c30, 0xab0d00c6, 0xba0e00e7,
        0x9a1f0210, 0x9b037c49, 0x9bc37c4a, 0x9b037c2d, 0x9bc37c2e, 0xab0f00e7,
        0xba100108, 0x9a1f01ce, 0xab0d0108, 0xba0e0129, 0x9a1f014a, 0x9b007c0b,
        0x9bc07c0d, 0x9b017c2e, 0x9bc17c2f, 0x9b027c50, 0x9bc27c51, 0xab0500a5,
        0xba0600c6, 0xba0700e7, 0xba080108, 0xba090129, 0xba0a014a, 0x9a9f37ec,
        0xab0d00a5, 0xba0e00c6, 0x9b037c6d, 0x9bc37c6e, 0xba0f00e7, 0xba100108,
        0xba110129, 0xba0d014a, 0x9a0e018c, 0x9b087e6d, 0x9bc87e68, 0x9b097e6e,
        0x9bc97e69, 0x9b0a7e6f, 0x9bca7e6a, 0x9b0c7e70, 0x9bcc7e6c, 0xab0d016b,
        0xba0e00a5, 0xba0f00c6, 0xba1000e7, 0x9a9f37ed, 0xab0a00e7, 0x9a0c01ad,
        0xab0700ff, 0x9240f8e7, 0x9a0d01ad, 0x9b0d7e8d, 0xab0d0160, 0xba0800a1,
        0xba0900c2, 0x9a1f00e3, 0xf1000484, 0x54fff7a1, 0xd65f03c0,
];

const ERRNO_SWITCH_WORDS: &[u32] = &[
        0x51000408, 0x7101e51f, 0x54000a48, 0x90000009, 0x91000129, 0x52800440,
        0x1000008a, 0x3868692b, 0x8b0b094a, 0xd61f0140, 0x52800020, 0xd65f03c0,
        0x52800480, 0xd65f03c0, 0x52800500, 0xd65f03c0, 0x528000c0, 0xd65f03c0,
        0x52800260, 0xd65f03c0, 0x528004e0, 0xd65f03c0, 0x52800040, 0xd65f03c0,
        0x52800200, 0xd65f03c0, 0x52800320, 0xd65f03c0, 0x52800060, 0xd65f03c0,
        0x52800160, 0xd65f03c0, 0x528003e0, 0xd65f03c0, 0x52800340, 0xd65f03c0,
        0x52800420, 0xd65f03c0, 0x52800100, 0xd65f03c0, 0x52800380, 0xd65f03c0,
        0x528001c0, 0xd65f03c0, 0x52800180, 0xd65f03c0, 0x528001a0, 0xd65f03c0,
        0x52800120, 0xd65f03c0, 0x528000a0, 0xd65f03c0, 0x528004c0, 0xd65f03c0,
        0x528003c0, 0xd65f03c0, 0x52800460, 0xd65f03c0, 0x52800220, 0xd65f03c0,
        0x52800280, 0xd65f03c0, 0x528001e0, 0xd65f03c0, 0x52800080, 0xd65f03c0,
        0x52800140, 0xd65f03c0, 0x2a1f03e0, 0xd65f03c0, 0x528003a0, 0xd65f03c0,
        0x528000e0, 0xd65f03c0, 0x52800300, 0xd65f03c0, 0x52800360, 0xd65f03c0,
        0x52800400, 0xd65f03c0, 0x52800240, 0xd65f03c0, 0x528002c0, 0xd65f03c0,
        0x52800540, 0xd65f03c0,
];

const ERRNO_SWITCH_ARMS: &[u64] = &[
        0x28, 0x110, 0x150, 0xe0, 0x150, 0x150, 0x2c, 0x150, 0x150, 0x150,
        0xb8, 0xd0, 0x28, 0x150, 0x150, 0xa0, 0xb0, 0x80, 0x150, 0xa8,
        0xf8, 0xf0, 0x38, 0x38, 0x150, 0x118, 0x130, 0x128, 0x68, 0xe8,
        0x138, 0x78, 0x150, 0x150, 0xd8, 0x90, 0x150, 0x30, 0x60, 0x140,
        0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x150, 0x150, 0x150, 0x30, 0x150, 0x150, 0x98, 0xc0, 0x108,
        0xc8, 0x150, 0x40, 0x70, 0x150, 0x150, 0x120, 0x150, 0x150, 0x148,
        0x58, 0x150, 0x100, 0x150, 0x50, 0x48, 0x150, 0x150, 0x150, 0x150,
        0x150, 0x88,
];

// Real AArch64 FEAT_DIT AES + PMULL + SHA256 round kernel:
// `ldp q0, q1, [x0]; aese v0.16b, v1.16b; aesmc v0.16b, v0.16b; pmull v2.1q, v0.1d, v1.1d;
//  sha256h q2, q0, v1.4s; stp q0, q2, [x1]; ret`
const AES_GCM_DIT_ROUND_WORDS: &[u32] = &[
    0xad40_0400, // ldp q0, q1, [x0]
    0x4e28_4820, // aese v0.16b, v1.16b
    0x4e28_6800, // aesmc v0.16b, v0.16b
    0x0ee1_e002, // pmull v2.1q, v0.1d, v1.1d
    0x5e01_4002, // sha256h q2, q0, v1.4s
    0xad00_0820, // stp q0, q2, [x1]
    0xd65f_03c0, // ret
];

fn build_real_atom_lean_module() -> String {
    let mut sections: Vec<(&'static str, String)> = Vec::new();
    let empty_reg = CallConvRegistry::new();

    // 1. `boundCalc` (7i, `.erased`)
    let bound_lifted = lift_arm64_v4(
        "bound_calc",
        &words_to_bytes(BOUND_CALC_WORDS),
        0,
        &[],
        Some(aapcs64_call_conv("boundCalc_cc", 1, 1, 0, 0, false)),
        &empty_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift boundCalc");
    let bound_certs = emit_arm64_v4_certs(
        &bound_lifted,
        &arm64_v4_emit_config("RealAtom.BoundCalc", "boundCalc", LeakModel::Erased, 1, "RealAtom.BoundCalcCert1"),
    );
    sections.push(("boundCalc_cert1", extract_private_decls(bound_certs.cert1_single.as_ref().unwrap(), "RealAtom.BoundCalc")));
    sections.push(("boundCalc_cert2", extract_private_decls(&bound_certs.cert2, "RealAtom.BoundCalc")));

    // 2. `windowSlide` (24i, `.traced`, 2 shards)
    let slide_lifted = lift_arm64_v4(
        "window_slide",
        &words_to_bytes(WINDOW_SLIDE_WORDS),
        0,
        &[],
        Some(aapcs64_call_conv("windowSlide_cc", 1, 0, 0, 0, false)),
        &empty_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift windowSlide");
    assert!(analyze_leak_events(&slide_lifted.l1_fn).ct_admissible());
    let slide_certs = emit_arm64_v4_certs(
        &slide_lifted,
        &arm64_v4_emit_config("RealAtom.WindowSlide", "windowSlide", LeakModel::Traced, 2, "RealAtom.WindowSlideCert1"),
    );
    let slide_sh = slide_certs.cert1_sharded.as_ref().unwrap();
    sections.push(("windowSlide_meta", extract_private_decls(&slide_sh.meta, "RealAtom.WindowSlide")));
    for (i, sh) in slide_sh.shards.iter().enumerate() {
        sections.push((if i == 0 { "windowSlide_shard0" } else { "windowSlide_shard1" }, extract_private_decls(sh, "RealAtom.WindowSlide")));
    }
    sections.push(("windowSlide_top", extract_private_decls(&slide_sh.top, "RealAtom.WindowSlide")));
    sections.push(("windowSlide_cert2", extract_private_decls(&slide_certs.cert2, "RealAtom.WindowSlide")));

    // 3. `tableZero` (25i, `.erased`: `MOVI v0.2d, #0` + `STP Q0, Q0` loop)
    let tzero_lifted = lift_arm64_v4(
        "table_zero",
        &words_to_bytes(TABLE_ZERO_WORDS),
        0,
        &[],
        Some(aapcs64_call_conv("tableZero_cc", 1, 0, 0, 0, false)),
        &empty_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift tableZero");
    assert!(tzero_lifted.l1_fn.blocks.iter().any(|b| b.stmts.iter().any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const128(0), .. }))));
    let tzero_certs = emit_arm64_v4_certs(
        &tzero_lifted,
        &arm64_v4_emit_config("RealAtom.TableZero", "tableZero", LeakModel::Erased, 1, "RealAtom.TableZeroCert1"),
    );
    sections.push(("tableZero_cert1", extract_private_decls(tzero_certs.cert1_single.as_ref().unwrap(), "RealAtom.TableZero")));
    sections.push(("tableZero_cert2", extract_private_decls(&tzero_certs.cert2, "RealAtom.TableZero")));

    // 4. `streamEncode` (72i, `.erased`: `CCMP` + 3 calls + 5-arg ABI)
    let mut enc_reg = CallConvRegistry::new();
    register_cc(&mut enc_reg, "helper_init", 4, 1, false);
    register_cc(&mut enc_reg, "helper_step", 2, 1, false);
    register_cc(&mut enc_reg, "helper_end", 1, 1, false);
    let enc_relocs = vec![
        RelocInfo { offset: 0x48, sym_name: "str_version".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
        RelocInfo { offset: 0x4c, sym_name: "str_version".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
        RelocInfo { offset: 0x70, sym_name: "helper_init".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0xac, sym_name: "helper_step".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0xfc, sym_name: "helper_end".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
    ];
    let enc_lifted = lift_arm64_v4(
        "stream_encode",
        &words_to_bytes(STREAM_ENCODE_WORDS),
        0,
        &enc_relocs,
        Some(aapcs64_call_conv("streamEncode_cc", 5, 1, 0, 0, false)),
        &enc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift streamEncode");
    assert_eq!(enc_lifted.l1_fn.allocas.len(), 1);
    assert_eq!(enc_lifted.l1_fn.allocas[0].size, 112);
    assert!(
        enc_lifted
            .l1_fn
            .blocks
            .iter()
            .all(|b| b.stmts.iter().all(|s| !matches!(s.op, Op::Undef(_))))
    );
    assert!(enc_lifted.l1_fn.blocks.iter().any(|b| b.stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, .. }, .. }
    ))));
    let enc_certs = emit_arm64_v4_certs(
        &enc_lifted,
        &arm64_v4_emit_config("RealAtom.StreamEncode", "streamEncode", LeakModel::Erased, 1, "RealAtom.StreamEncodeCert1"),
    );
    sections.push(("streamEncode_cert1", extract_private_decls(enc_certs.cert1_single.as_ref().unwrap(), "RealAtom.StreamEncode")));
    sections.push(("streamEncode_cert2", extract_private_decls(&enc_certs.cert2, "RealAtom.StreamEncode")));

    // 5. `frameResume` (20i, `.traced`: 2-step multi-SP prologue 1184B + calls + noreturn `abort`)
    let mut res_reg = CallConvRegistry::new();
    register_cc(&mut res_reg, "helper_getcontext", 1, 1, false);
    register_cc(&mut res_reg, "helper_phase2", 2, 1, false);
    register_cc(&mut res_reg, "helper_phase2_forced", 5, 1, false);
    let res_relocs = vec![
        RelocInfo { offset: 0x18, sym_name: "helper_getcontext".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0x30, sym_name: "helper_phase2".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
        RelocInfo { offset: 0x34, sym_name: "abort".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0x48, sym_name: "helper_phase2_forced".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
        RelocInfo { offset: 0x4c, sym_name: "abort".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
    ];
    let res_lifted = lift_arm64_v4(
        "frame_resume",
        &words_to_bytes(FRAME_RESUME_WORDS),
        0,
        &res_relocs,
        Some(aapcs64_call_conv("frameResume_cc", 1, 0, 0, 0, false)),
        &res_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift frameResume");
    assert_eq!(res_lifted.mach_cfg.prologue.sp_adjusts.len(), 2);
    assert_eq!(res_lifted.mach_cfg.prologue.total_frame_size, 1184);
    assert_eq!(res_lifted.l1_fn.allocas.len(), 1);
    assert_eq!(res_lifted.l1_fn.allocas[0].size, 1152);
    assert!(
        res_lifted
            .l1_fn
            .blocks
            .iter()
            .all(|b| b.stmts.iter().all(|s| !matches!(s.op, Op::Undef(_))))
    );
    let res_certs = emit_arm64_v4_certs(
        &res_lifted,
        &arm64_v4_emit_config("RealAtom.FrameResume", "frameResume", LeakModel::Traced, 1, "RealAtom.FrameResumeCert1"),
    );
    sections.push(("frameResume_cert1", extract_private_decls(res_certs.cert1_single.as_ref().unwrap(), "RealAtom.FrameResume")));
    sections.push(("frameResume_cert2", extract_private_decls(&res_certs.cert2, "RealAtom.FrameResume")));

    // 6. `encodedPtrDecode` (103i small atom, `.traced`, 3 shards: 40-block CFG + calls + noreturn `abort`)
    let mut ep_reg = CallConvRegistry::new();
    register_cc(&mut ep_reg, "helper_get_varint", 2, 1, false);
    let ep_relocs = vec![
        RelocInfo { offset: 0x68, sym_name: "helper_get_varint".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0x190, sym_name: "abort".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
        RelocInfo { offset: 0x198, sym_name: "abort".to_string(), addend: 0, is_local_atom: false, kind: RelocKind::Generic },
    ];
    let ep_lifted = lift_arm64_v4(
        "encoded_ptr_decode",
        &words_to_bytes(ENCODED_PTR_DECODE_WORDS),
        0,
        &ep_relocs,
        Some(aapcs64_call_conv("encodedPtrDecode_cc", 5, 1, 0, 0, false)),
        &ep_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift encodedPtrDecode");
    assert_eq!(ep_lifted.l1_fn.blocks.len(), 40);
    assert_eq!(ep_lifted.l1_fn.allocas.len(), 1);
    assert_eq!(ep_lifted.l1_fn.allocas[0].size, 8);
    assert!(
        ep_lifted
            .l1_fn
            .blocks
            .iter()
            .all(|b| b.stmts.iter().all(|s| !matches!(s.op, Op::Undef(_))))
    );
    assert!(
        ep_lifted.block_cert1_hints[1]
            .saved_spills
            .iter()
            .any(|(name, off)| name == "x21" && *off == -32)
    );
    assert!(analyze_leak_events(&ep_lifted.l1_fn).ct_admissible());
    let ep_certs = emit_arm64_v4_certs(
        &ep_lifted,
        &arm64_v4_emit_config("RealAtom.EncodedPtrDecode", "encodedPtrDecode", LeakModel::Traced, 3, "RealAtom.EncodedPtrDecodeCert1"),
    );
    let ep_sh = ep_certs.cert1_sharded.as_ref().unwrap();
    sections.push(("encodedPtrDecode_meta", extract_private_decls(&ep_sh.meta, "RealAtom.EncodedPtrDecode")));
    for (i, sh) in ep_sh.shards.iter().enumerate() {
        let tag = match i {
            0 => "encodedPtrDecode_shard0",
            1 => "encodedPtrDecode_shard1",
            _ => "encodedPtrDecode_shard2",
        };
        sections.push((tag, extract_private_decls(sh, "RealAtom.EncodedPtrDecode")));
    }
    sections.push(("encodedPtrDecode_top", extract_private_decls(&ep_sh.top, "RealAtom.EncodedPtrDecode")));
    sections.push(("encodedPtrDecode_cert2", extract_private_decls(&ep_certs.cert2, "RealAtom.EncodedPtrDecode")));

    // 7. `fieldSqrKernel` (71i, `.traced`: core pure `UMULH` -> `BinOp::MulhU` (0 islands) + `EXTR` + loop)
    let sqr_lifted = lift_arm64_v4(
        "field_sqr_kernel",
        &words_to_bytes(FIELD_SQR_KERNEL_WORDS),
        0,
        &[],
        Some(aapcs64_call_conv("fieldSqrKernel_cc", 5, 2, 0, 0, false)),
        &empty_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift fieldSqrKernel");
    assert!(sqr_lifted.l1_fn.blocks.iter().any(|b| b.stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure { op: CorePureOp::Bin(BinOp::MulhU, W::W64), .. }
    ))));
    assert!(sqr_lifted.l1_fn.blocks.iter().all(|b| b.stmts.iter().all(|s| !matches!(s.op, Op::IsaRaw { .. }))));
    assert!(analyze_leak_events(&sqr_lifted.l1_fn).ct_admissible());
    let sqr_certs = emit_arm64_v4_certs(
        &sqr_lifted,
        &arm64_v4_emit_config("RealAtom.FieldSqrKernel", "fieldSqrKernel", LeakModel::Traced, 1, "RealAtom.FieldSqrKernelCert1"),
    );
    // Verify long-block `auto_max_rec_depth_for_fn` emitted `set_option maxRecDepth`.
    assert!(sqr_certs.cert1_single.as_ref().unwrap().contains("set_option maxRecDepth "));
    sections.push(("fieldSqrKernel_cert1", extract_private_decls(sqr_certs.cert1_single.as_ref().unwrap(), "RealAtom.FieldSqrKernel")));
    sections.push(("fieldSqrKernel_cert2", extract_private_decls(&sqr_certs.cert2, "RealAtom.FieldSqrKernel")));

    // 8. `errnoSwitch` (86i, `.erased`, 2 shards: 41-block CFG + 122-arm `Term::Switch` jump table)
    let sw_relocs = vec![
        RelocInfo { offset: 0xc, sym_name: "switch_rodata".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
        RelocInfo { offset: 0x10, sym_name: "switch_rodata".to_string(), addend: 0, is_local_atom: true, kind: RelocKind::Generic },
    ];
    let mut sw_tables = BTreeMap::new();
    sw_tables.insert(
        0x24u64,
        Arm64SwitchTable {
            idx_loc: Arm64Loc::X(8),
            arms: ERRNO_SWITCH_ARMS.to_vec(),
        },
    );
    let sw_lifted = lift_arm64_v4_with_jump_tables(
        "errno_switch",
        &words_to_bytes(ERRNO_SWITCH_WORDS),
        0,
        &sw_relocs,
        Some(aapcs64_call_conv("errnoSwitch_cc", 1, 1, 0, 0, false)),
        &empty_reg,
        None,
        sw_tables,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift errnoSwitch");
    assert!(sw_lifted.l1_fn.blocks.iter().any(|b| matches!(&b.term, Term::Switch { arms, .. } if arms.len() == 122)));
    let sw_certs = emit_arm64_v4_certs(
        &sw_lifted,
        &arm64_v4_emit_config("RealAtom.ErrnoSwitch", "errnoSwitch", LeakModel::Erased, 2, "RealAtom.ErrnoSwitchCert1"),
    );
    let sw_sh = sw_certs.cert1_sharded.as_ref().unwrap();
    sections.push(("errnoSwitch_meta", extract_private_decls(&sw_sh.meta, "RealAtom.ErrnoSwitch")));
    for (i, sh) in sw_sh.shards.iter().enumerate() {
        sections.push((if i == 0 { "errnoSwitch_shard0" } else { "errnoSwitch_shard1" }, extract_private_decls(sh, "RealAtom.ErrnoSwitch")));
    }
    sections.push(("errnoSwitch_top", extract_private_decls(&sw_sh.top, "RealAtom.ErrnoSwitch")));
    sections.push(("errnoSwitch_cert2", extract_private_decls(&sw_certs.cert2, "RealAtom.ErrnoSwitch")));

    // 9. `aesGcmDitRound` (7i, `.traced`: `LDP/STP Q128` + `AESE`/`AESMC`/`PMULL64`/`SHA256H` `.ditSafe` islands)
    let aes_lifted = lift_arm64_v4(
        "aes_gcm_dit_round",
        &words_to_bytes(AES_GCM_DIT_ROUND_WORDS),
        0,
        &[],
        Some(aapcs64_from_locs(
            "aesGcmDitRound_cc",
            vec![Arm64Loc::X(0), Arm64Loc::X(1)],
            vec![],
        )),
        &empty_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift aesGcmDitRound");
    assert!(analyze_leak_events(&aes_lifted.l1_fn).ct_admissible());
    let aes_certs = emit_arm64_v4_certs(
        &aes_lifted,
        &arm64_v4_emit_config("RealAtom.AesGcmDitRound", "aesGcmDitRound", LeakModel::Traced, 1, "RealAtom.AesGcmDitRoundCert1"),
    );
    sections.push(("aesGcmDitRound_cert1", extract_private_decls(aes_certs.cert1_single.as_ref().unwrap(), "RealAtom.AesGcmDitRound")));
    sections.push(("aesGcmDitRound_cert2", extract_private_decls(&aes_certs.cert2, "RealAtom.AesGcmDitRound")));

    let mut lean = String::new();
    lean.push_str(
        "/-\nCopyright 2026 Google LLC\n\nAll code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0\n\nUnless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and\nlimitations under the License.\n-/\n\nmodule\n\nimport ProofLib.Core.V4.Core.IR\nimport ProofLib.Core.V4.Core.CallConv\nimport ProofLib.Core.V4.L1.Cert1\nimport ProofLib.Core.V4.L2.Raise\nimport ProofLib.Core.V4.WP.Refinement\nimport ProofLib.Core.V4.Shallow.Origins\nimport ProofLib.Arm64.V4\n\n/-!\n# Real-Atom ProofLib V4 E2E Regression Suite (`RealAtomV4Tests`)\n\nAuto-verified verbatim against live `tools/vdec/vdec-arm64` output by\n`tools/vdec/vdec-arm64/tests/v4_real_atoms.rs` (`UPDATE_V4_REAL_ATOM_TESTS=1`).\nCovers micro (`<100i`) and small (`100-500i`) compiled AArch64 atoms under both\n`LeakModel.erased` and `LeakModel.traced`:\n- `V4Fn.wf` on both `L1` and `L2`, single-file and balanced multi-shard Cert 1\n  (`ListForall2.append_zipIdx`), and multi-SP `PrologueShape.isValidArm64`.\n- Multi-block CFGs, calls, noreturn `abort`, loops, recovered 122-arm `Term.switch`,\n  128-bit SIMD zeroing (`MOVI` + `STP Q128`), `CCMP`, and `EXTR`.\n- Composed `L2` raising refinement (`ProofLib.V4.L2.raiseFn_refines`) with both empty\n  and full `arm64RawTableEntries` (`RawTableConsistent arm64V4Arch`), plus strict op-count\n  reduction checks and `.traced` store-coalesce/rodata invariants.\n- `LeakModel.traced` CT checks (`arm64IslandSpec_ditSafe_ctTrace?` on `UMULH`/`AESE`/`AESMC`/\n  `PMULL64`/`SHA256H`, `arm64V4Arch_ditInv_traced`, and fail-closed `.rawVarTime`).\n-/\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 8192\n\nnamespace ProofLib.Arm64.Testing.V4.RealAtomV4Tests\n\nopen ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.Arm64.V4\n\n",
    );

    for (title, body) in &sections {
        lean.push_str(&format!("/-! ### {title} -/\n{body}\n\n"));
    }

    lean.push_str(
        "/-! ### Full `arm64RawTable` Consistency for Composed `L2` Raising -/\n\ndef arm64RawTableEntries : List RawTableEntry := [\n  { id := Arm64RawId.aese.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.aesd.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.aesmc.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.aesimc.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.pmull64.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.sha256h.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.simdCnt16B.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.v128] },\n  { id := Arm64RawId.fdivF64.toRawId, eff := .pureDet, timing := .varTime, retTys := [.v128] },\n  { id := Arm64RawId.fsqrtF64.toRawId, eff := .pureDet, timing := .varTime, retTys := [.v128] },\n  { id := Arm64RawId.smulh.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] },\n  { id := Arm64RawId.umulh.toRawId, eff := .pureDet, timing := .ditSafe, retTys := [.int .w64] },\n  { id := Arm64RawId.simdSqadd16B.toRawId, eff := .pureDet, timing := .leakInputs, retTys := [.v128] }\n]\n\ntheorem arm64RawTableEntries_consistent :\n    RawTableConsistent arm64V4Arch (rawTableLookup arm64RawTableEntries) := by\n  intro id entry hLookup\n  rw [arm64V4Arch_rawTable]\n  match id with\n  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>\n    simpa [rawTableLookup, arm64RawTableEntries, arm64RawTable, Arm64RawId.toRawId,\n      Arm64RawId.ofRawId?] using hLookup\n  | n + 12 =>\n    simp [rawTableLookup, arm64RawTableEntries, Arm64RawId.toRawId] at hLookup\n\ndef arm64L2Hints (lm : LeakModel) : L2Hints :=\n  L2Hints.canonical lm [] arm64RawTableEntries\n\ndef fnOpCount (fn : V4Fn) : Nat :=\n  fn.blocks.foldl (fun acc b => acc + b.ops.length) 0\n\n/-! ### Composed `L2` Raising Refinement (`ProofLib.V4.L2.raiseFn_refines`) -/\n\ntheorem boundCalc_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .erased ctx hPers\n      (raiseFn .erased boundCalc_l1 (arm64L2Hints .erased)) boundCalc_l1 :=\n  raiseFn_refines arm64V4Arch .erased ctx hPers boundCalc_l1 (arm64L2Hints .erased)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem windowSlide_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .traced ctx hPers\n      (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)) windowSlide_l1 :=\n  raiseFn_refines arm64V4Arch .traced ctx hPers windowSlide_l1 (arm64L2Hints .traced)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem windowSlide_l2_raise_wf :\n    (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)).wf arm64RawTable windowSlide_callConvs.sigOf = true := by\n  decide\n\ntheorem windowSlide_l2_raise_shrinks :\n    fnOpCount (raiseFn .traced windowSlide_l1 (arm64L2Hints .traced)) < fnOpCount windowSlide_l1 := by\n  decide\n\ntheorem tableZero_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .erased ctx hPers\n      (raiseFn .erased tableZero_l1 (arm64L2Hints .erased)) tableZero_l1 :=\n  raiseFn_refines arm64V4Arch .erased ctx hPers tableZero_l1 (arm64L2Hints .erased)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem streamEncode_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .erased ctx hPers\n      (raiseFn .erased streamEncode_l1 (arm64L2Hints .erased)) streamEncode_l1 :=\n  raiseFn_refines arm64V4Arch .erased ctx hPers streamEncode_l1 (arm64L2Hints .erased)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem frameResume_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .traced ctx hPers\n      (raiseFn .traced frameResume_l1 (arm64L2Hints .traced)) frameResume_l1 :=\n  raiseFn_refines arm64V4Arch .traced ctx hPers frameResume_l1 (arm64L2Hints .traced)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem encodedPtrDecode_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .traced ctx hPers\n      (raiseFn .traced encodedPtrDecode_l1 (arm64L2Hints .traced)) encodedPtrDecode_l1 :=\n  raiseFn_refines arm64V4Arch .traced ctx hPers encodedPtrDecode_l1 (arm64L2Hints .traced)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem encodedPtrDecode_l2_raise_shrinks :\n    fnOpCount (raiseFn .traced encodedPtrDecode_l1 (arm64L2Hints .traced)) < fnOpCount encodedPtrDecode_l1 := by\n  decide\n\ntheorem fieldSqrKernel_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .traced ctx hPers\n      (raiseFn .traced fieldSqrKernel_l1 (arm64L2Hints .traced)) fieldSqrKernel_l1 :=\n  raiseFn_refines arm64V4Arch .traced ctx hPers fieldSqrKernel_l1 (arm64L2Hints .traced)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem fieldSqrKernel_l2_raise_wf :\n    (raiseFn .traced fieldSqrKernel_l1 (arm64L2Hints .traced)).wf arm64RawTable fieldSqrKernel_callConvs.sigOf = true := by\n  decide\n\ntheorem errnoSwitch_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .erased ctx hPers\n      (raiseFn .erased errnoSwitch_l1 (arm64L2Hints .erased)) errnoSwitch_l1 :=\n  raiseFn_refines arm64V4Arch .erased ctx hPers errnoSwitch_l1 (arm64L2Hints .erased)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem aesGcmDitRound_l2_raise_refines (ctx : AtomSep.SepProp)\n    (hPers : arm64V4Arch.logic.Persistent ctx) :\n    FnRefines arm64V4Arch .traced ctx hPers\n      (raiseFn .traced aesGcmDitRound_l1 (arm64L2Hints .traced)) aesGcmDitRound_l1 :=\n  raiseFn_refines arm64V4Arch .traced ctx hPers aesGcmDitRound_l1 (arm64L2Hints .traced)\n    (rodataCtxOk_nil arm64V4Arch ctx) arm64RawTableEntries_consistent\n\ntheorem aesGcmDitRound_l2_raise_wf :\n    (raiseFn .traced aesGcmDitRound_l1 (arm64L2Hints .traced)).wf arm64RawTable aesGcmDitRound_callConvs.sigOf = true := by\n  decide\n\n/-! ### `LeakModel.traced` CT Invariants & `FEAT_DIT` Island Checks -/\n\ntheorem traced_storeCoalesce_noop_real_atoms :\n    runL2Pass .traced (arm64L2Hints .traced) .storeCoalesce fieldSqrKernel_l1 = fieldSqrKernel_l1 ∧\n    runL2Pass .traced (arm64L2Hints .traced) .storeCoalesce aesGcmDitRound_l1 = aesGcmDitRound_l1 :=\n  ⟨runL2Pass_traced_storeCoalesce _ _, runL2Pass_traced_storeCoalesce _ _⟩\n\ntheorem traced_rodata_noop_real_atoms :\n    runL2Pass .traced (arm64L2Hints .traced) .rodataConstFold encodedPtrDecode_l1 = encodedPtrDecode_l1 ∧\n    runL2Pass .traced (arm64L2Hints .traced) .rodataConstFold frameResume_l1 = frameResume_l1 :=\n  ⟨runL2Pass_traced_rodata _ _, runL2Pass_traced_rodata _ _⟩\n\ntheorem ditSafe_crypto_islands_ctTrace_clean\n    {cfg : Arm64CallCfg} {insn : Arm64.Instr} {r : RawId} {inLocs outLocs : List Arm64Loc}\n    {s s' : Arm64.State} {effs : List (AsmCore.Effect Arm64.RegWidth)}\n    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))\n    (hStep : arm64RawStep cfg insn s s' effs)\n    (hId : r = Arm64RawId.umulh.toRawId ∨ r = Arm64RawId.aese.toRawId ∨\n           r = Arm64RawId.aesmc.toRawId ∨ r = Arm64RawId.pmull64.toRawId ∨\n           r = Arm64RawId.sha256h.toRawId) :\n    AsmCore.ctTrace? effs = some effs := by\n  apply arm64IslandSpec_ditSafe_ctTrace? hCls hStep\n  rcases hId with rfl | rfl | rfl | rfl | rfl <;> rfl\n\ntheorem traced_arch_dit_and_failClosed_varTime :\n    arm64V4Arch.ditInv .traced = AtomSep.ditOwn .discarded true ∧\n    arm64V4Arch.emitLeak .traced (.rawVarTime Arm64RawId.fdivF64.toRawId) = AtomSep.pure False ∧\n    arm64V4Arch.emitLeak .traced (.rawVarTime Arm64RawId.fsqrtF64.toRawId) = AtomSep.pure False :=\n  ⟨arm64V4Arch_ditInv_traced, arm64V4Arch_emitLeak_traced_rawVarTime _,\n   arm64V4Arch_emitLeak_traced_rawVarTime _⟩\n\nend ProofLib.Arm64.Testing.V4.RealAtomV4Tests\n",
    );

    lean
}

#[test]
fn real_atom_v4_new_instructions_lift_and_check_wf() {
    let cc_reg = CallConvRegistry::new();
    // Exercises `extr` (cross-reg + rotate), `ccmp` (imm + reg), `movi`/`mvni`/`fmov imm`,
    // `ldp/stp q128`, `fmov d, d`, `orr v.16b` copy, `eor v.16b` zero, `ins v.d[1], v.d[0]`, `prfm`.
    let words = words_to_bytes(&[
        0xd503_201f, // nop
        0xf980_0000, // prfm pldl1keep, [x0]
        0x93c1_1c02, // extr x2, x0, x1, #7
        0x93c2_4042, // extr x2, x2, x2, #16 (ror)
        0xeb01_001f, // cmp x0, x1
        0xfa43_0844, // ccmp x2, #3, #4, eq
        0xfa41_1840, // ccmp x2, x1, #0, ne
        0x6f00_e400, // movi v0.2d, #0
        0x4f00_0421, // movi v1.4s, #1
        0x6f00_0402, // mvni v2.4s, #0
        0x1e60_4003, // fmov d3, d0
        0x4ea1_1c24, // mov v4.16b, v1.16b (orr)
        0x6e24_1c84, // eor v4.16b, v4.16b, v4.16b
        0x6e18_0420, // ins v0.d[1], v1.d[0]
        0xad00_0400, // stp q0, q1, [x0]
        0xad40_0c02, // ldp q2, q3, [x0]
        0xaa02_03e0, // mov x0, x2
        0xd65f_03c0, // ret
    ]);
    let lifted = lift_arm64_v4(
        "new_insns_smoke",
        &words,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift new_insns_smoke");
    lifted.l1_fn.check_wf().expect("l1 wf");
    lifted.l2_fn.check_wf().expect("l2 wf");
    assert!(analyze_leak_events(&lifted.l1_fn).ct_admissible());
}

#[test]
fn arm64_v4_decode_cfg_and_lower_share_cc_registry_noreturn() {
    // `cbz x0, +16 (-> 0x10); bl callee; mov x0, #42; ret; mov x0, #1; ret`
    let words = words_to_bytes(&[
        0xb400_0080, // 0x00: cbz x0, +16 (-> 0x10)
        0x9400_0000, // 0x04: bl callee (reloc)
        0xd280_0540, // 0x08: mov x0, #42
        0xd65f_03c0, // 0x0c: ret
        0xd280_0020, // 0x10: mov x0, #1
        0xd65f_03c0, // 0x14: ret
    ]);

    // 1. Custom symbol registered as noreturn in `cc_registry` stops CFG at `Term::Unreachable`.
    let mut reg_nr = CallConvRegistry::new();
    register_cc(&mut reg_nr, "my_fatal", 1, 0, true);
    let reloc_custom = vec![RelocInfo {
        offset: 0x04,
        sym_name: "my_fatal".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let lifted_nr = lift_arm64_v4(
        "custom_nr",
        &words,
        0,
        &reloc_custom,
        Some(aapcs64_call_conv("custom_nr_cc", 1, 1, 0, 0, false)),
        &reg_nr,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift custom noreturn");
    lifted_nr.l1_fn.check_wf().expect("custom_nr l1 wf");
    let nr_call_blk = lifted_nr
        .l1_fn
        .blocks
        .iter()
        .find(|b| b.stmts.iter().any(|s| matches!(s.op, Op::Call { .. })))
        .expect("expected call block for my_fatal");
    assert!(
        matches!(nr_call_blk.term, Term::Unreachable),
        "expected Term::Unreachable for cc_registry noreturn symbol, got {:?}",
        nr_call_blk.term
    );
    assert!(
        !nr_call_blk
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(_, 42), .. })),
        "noreturn call block must terminate before post-call mov x0, #42"
    );

    // 2. Builtin noreturn symbol (`abort`) overridden as returning in `cc_registry` keeps fallthrough.
    let mut reg_ret = CallConvRegistry::new();
    register_cc(&mut reg_ret, "abort", 0, 0, false);
    let reloc_abort = vec![RelocInfo {
        offset: 0x04,
        sym_name: "abort".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let lifted_ret = lift_arm64_v4(
        "returning_abort",
        &words,
        0,
        &reloc_abort,
        Some(aapcs64_call_conv("returning_abort_cc", 1, 1, 0, 0, false)),
        &reg_ret,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift returning abort override");
    lifted_ret.l1_fn.check_wf().expect("returning_abort l1 wf");
    let ret_call_blk = lifted_ret
        .l1_fn
        .blocks
        .iter()
        .find(|b| b.stmts.iter().any(|s| matches!(s.op, Op::Call { .. })))
        .expect("expected call block for returning abort");
    assert!(
        matches!(ret_call_blk.term, Term::Ret { .. }),
        "returning override in cc_registry must fall through to Term::Ret, got {:?}",
        ret_call_blk.term
    );
    assert!(
        ret_call_blk
            .stmts
            .iter()
            .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(_, 42), .. })),
        "fallthrough mov x0, #42 after returning override must stay in the call block"
    );
}

#[test]
fn real_atom_v4_lean_test_module_matches_live_vdec_arm64_output() {
    let expected_lean = build_real_atom_lean_module();

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("resolve repo root");
    let lean_test_path = repo_root.join("ProofLib/Arm64/Testing/V4/RealAtomV4Tests.lean");

    if std::env::var_os("UPDATE_V4_REAL_ATOM_TESTS").is_some() {
        std::fs::write(&lean_test_path, &expected_lean)
            .expect("write ProofLib/Arm64/Testing/V4/RealAtomV4Tests.lean");
    }

    let actual_lean = std::fs::read_to_string(&lean_test_path).unwrap_or_else(|e| {
        panic!(
            "failed to read {} ({e}); run with UPDATE_V4_REAL_ATOM_TESTS=1 to regenerate",
            lean_test_path.display()
        )
    });
    assert_eq!(
        actual_lean, expected_lean,
        "ProofLib/Arm64/Testing/V4/RealAtomV4Tests.lean drifted from live vdec-arm64 output;          re-run with UPDATE_V4_REAL_ATOM_TESTS=1 and rebuild in Lean"
    );
}
