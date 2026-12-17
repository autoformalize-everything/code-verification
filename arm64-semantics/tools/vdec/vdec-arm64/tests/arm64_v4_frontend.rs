// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Integration & snapshot tests for `vdec-arm64`:
//! exploded `bool` flags, `sbcs` fixed-polarity `boolNot`, LL/SC `Op::StoreExcl`,
//! `svc #0` -> `Op::Syscall`, `mrs tpidr_el0` -> `TlsBase`, `udf` -> `Term::Unreachable`,
//! multi-SP-adjust prologues, `FEAT_DIT`-tagged pure `Arm64Raw` islands, outline-atomic
//! `CallConv`, and Cert 1 (sharded) / Cert 2 Lean emission.

use vdec_arm64::{
    aapcs64_call_conv, emit_arm64_v4_certs, lift_arm64_v4, outline_atomic_call_conv,
};
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::emit_v4::V4EmitConfig;
use vdec_core::ir::{CorePureOp, Op, Term};
use vdec_core::isa::V4LiftConfig;
use vdec_core::leak::{LeakModel, analyze_leak_events};

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

#[test]
fn arm64_sbcs_inserts_bool_not_and_emits_cert1_cert2() {
    // `subs x2, x0, x1; sbcs x0, x2, x1; csel x0, x0, x1, lt; ret`
    // - `subs x2, x0, x1`   = 0xeb01_0002
    // - `sbcs x0, x2, x1`   = 0xfa01_0040
    // - `csel x0, x0, x1, lt` (cond=0xb) = 0x9a81_b000
    // - `ret`               = 0xd65f_03c0
    let bytes = words_to_bytes(&[0xeb01_0002, 0xfa01_0040, 0x9a81_b000, 0xd65f_03c0]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "sub_borrow_sel",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift subs+sbcs+csel");

    // Verify `sbcs` lowered via `CorePureOp::BoolNot` + fixed-polarity `CorePureOp::Sbb`.
    let stmts = &lifted.l1_fn.blocks[0].stmts;
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::BoolNot, .. })));
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Sbb(_), .. })));
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Select(_), .. })));

    let certs = emit_arm64_v4_certs(
        &lifted,
        &vdec_arm64::arm64_v4_emit_config(
            "MyPkg.Generated.SubBorrowV4",
            "subBorrowSel",
            LeakModel::Traced,
            1,
            "MyPkg.Generated.SubBorrowV4Cert1",
        ),
    );
    let cert1 = certs.cert1_single.expect("single-file Cert 1");
    assert!(cert1.contains("public import ProofLib.Core.V4.Core.IR"));
    assert!(cert1.contains("public import ProofLib.Core.V4.Core.CallConv"));
    assert!(cert1.contains("public import ProofLib.Core.V4.L1.Cert1"));
    assert!(cert1.contains("public import ProofLib.Arm64.V4"));
    assert!(!cert1.contains("public section"));
    assert!(cert1.contains("(.sbb .w64)"));
    assert!(cert1.contains(".boolNot"));
    assert!(cert1.contains("(.select (.int .w64))"));
    assert!(cert1.contains("subBorrowSel_l1.wf arm64RawTable subBorrowSel_callConvs.sigOf = true"));
    assert!(cert1.contains("checkL0L1 subBorrowSel_structuralCheck subBorrowSel_l0 subBorrowSel_l1 = true"));
    assert!(certs.cert2.contains("subBorrowSel_l2.wf arm64RawTable subBorrowSel_callConvs.sigOf = true"));
    assert!(certs.cert2.contains("FnRefines arm64V4Arch .traced ctx hPers subBorrowSel_l2 subBorrowSel_l1"));
}

#[test]
fn arm64_llsc_store_excl_loop_and_multi_sp_prologue() {
    // Multi-SP-adjust prologue + LL/SC atomic increment loop:
    //   0x00: stp x29, x30, [sp, #-16]!  (0xa9bf_7bfd)
    //   0x04: stp x19, x20, [sp, #-16]!  (0xa9bf_53f3)
    //   0x08: sub sp, sp, #32            (0xd100_83ff)
    //   0x0c: ldxr x2, [x0]              (0xc85f_7c02)
    //   0x10: add x2, x2, #1             (0x9100_0442)
    //   0x14: stxr w3, x2, [x0]          (0xc803_7c02)
    //   0x18: cbnz w3, -0x0c (-> 0x0c)   (0x35ff_ffa3)
    //   0x1c: add sp, sp, #32            (0x9100_83ff)
    //   0x20: ldp x19, x20, [sp], #16    (0xa8c1_53f3)
    //   0x24: ldp x29, x30, [sp], #16    (0xa8c1_7bfd)
    //   0x28: mov x0, x2                 (0xaa02_03e0)
    //   0x2c: ret                        (0xd65f_03c0)
    let bytes = words_to_bytes(&[
        0xa9bf_7bfd,
        0xa9bf_53f3,
        0xd100_83ff,
        0xc85f_7c02,
        0x9100_0442,
        0xc803_7c02,
        0x35ff_ffa3,
        0x9100_83ff,
        0xa8c1_53f3,
        0xa8c1_7bfd,
        0xaa02_03e0,
        0xd65f_03c0,
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "atomic_inc",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_1_1", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            param_names: vec![Some("counter_ptr".to_string())],
            ..V4LiftConfig::default()
        },
    )
    .expect("lift multi-SP + LL/SC loop");

    // Multi-SP-adjust prologue detected (3 adjustments totaling 64 bytes).
    assert!(lifted.mach_cfg.prologue.is_multi_sp_adjust());
    assert_eq!(lifted.mach_cfg.prologue.sp_deltas, vec![-16, -16, -32]);
    assert_eq!(lifted.mach_cfg.prologue.total_frame_size, 64);

    // Loop block (block 1) is detected as a cutpoint and contains `Op::StoreExcl`.
    assert!(lifted.cutpoints.loop_headers.contains(&1));
    assert!(lifted.l1_fn.blocks[1]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::StoreExcl { .. })));

    // Sharded Cert 1 emits `Op.storeExcl` and balanced shard tree.
    let certs = emit_arm64_v4_certs(
        &lifted,
        &V4EmitConfig {
            namespace: "MyPkg.Generated.AtomicIncV4".to_string(),
            fn_ident: "atomicInc".to_string(),
            cert1_shards: 2,
            cert1_module_prefix: "MyPkg.Generated.AtomicIncV4Cert1".to_string(),
            ..V4EmitConfig::default()
        },
    );
    let sharded = certs.cert1_sharded.expect("expected 2-shard Cert 1");
    assert_eq!(sharded.shards.len(), 2);
    assert!(sharded.meta.contains("Op.storeExcl .w64 .relaxed"));
    assert!(sharded.meta.contains("spAdjusts := [{ insnOffset := 0, delta := (-16) }, { insnOffset := 1, delta := (-16) }, { insnOffset := 2, delta := (-32) }]"));
    assert!(sharded.meta.contains("totalFrameBytes := 64"));
    assert!(sharded.meta.contains("PrologueShape.isValidArm64 atomicInc_prologue = true"));
    assert!(sharded.top.contains("import MyPkg.Generated.AtomicIncV4Cert1.Shard0"));
    assert!(!sharded.top.contains("public import MyPkg.Generated.AtomicIncV4Cert1.Shard0"));
    assert!(sharded.top.contains("ListForall2.append_zipIdx"));
}

#[test]
fn arm64_tls_syscall_trap_and_raw_timing_islands() {
    // 1. `mrs x0, tpidr_el0` (0xd53b_d040); `movz x8, #64` (0xd280_0808); `svc #0` (0xd400_0001);
    //    `cbz x0, +0x08` (0xb400_0040 -> 0x14); `ret` (0xd65f_03c0); `udf #1` (0x0000_0001)
    let bytes = words_to_bytes(&[
        0xd53b_d040,
        0xd280_0808,
        0xd400_0001,
        0xb400_0040,
        0xd65f_03c0,
        0x0000_0001,
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "sys_tls_check",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_6_1", 6, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift tls+svc+udf");

    let b0 = &lifted.l1_fn.blocks[0].stmts;
    assert!(b0
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::TlsBase, .. })));
    assert!(b0
        .iter()
        .any(|s| matches!(&s.op, Op::Syscall { args, .. } if args.len() == 6)));
    assert!(lifted
        .l1_fn
        .blocks
        .iter()
        .any(|b| matches!(b.term, Term::Unreachable)));

    // 2. Pure `aese` + `aesmc` (`RawTiming::DitSafe`) -> CT admissible.
    //    `aese v0.16b, v1.16b` = 0x4e28_4820, `aesmc v0.16b, v0.16b` = 0x4e28_6800, `ret` = 0xd65f_03c0
    let aes_bytes = words_to_bytes(&[0x4e28_4820, 0x4e28_6800, 0xd65f_03c0]);
    let aes_lifted = lift_arm64_v4(
        "aes_round",
        &aes_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_v2_v1", 0, 0, 2, 1, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift ditSafe aes");
    assert!(analyze_leak_events(&aes_lifted.l2_fn).ct_admissible());

    // 3. Pure `fdiv d0, d0, d1` (`0x1e61_1800`, `RawTiming::VarTime`) -> NOT CT admissible.
    let fdiv_bytes = words_to_bytes(&[0x1e61_1800, 0xd65f_03c0]);
    let fdiv_lifted = lift_arm64_v4(
        "fp_div",
        &fdiv_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_v2_v1", 0, 0, 2, 1, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift varTime fdiv");
    assert!(!analyze_leak_events(&fdiv_lifted.l2_fn).ct_admissible());

    // 4. Outline-atomic `CallConv` preserves `x3..x29` and all `v0..v31`.
    let cas_cc = outline_atomic_call_conv("__aarch64_cas8_acq", 3);
    assert_eq!(cas_cc.arg_locs.len(), 3);
    assert_eq!(cas_cc.ret_locs.len(), 1);
    assert!(cas_cc.preserved_locs.len() >= 59);
}

#[test]
fn arm64_review_regressions_dataproc_clr_ext_adrp_and_call_kills() {
    use vdec_arm64::{Arm64Frontend, Arm64Loc, decode_v4_word};
    use vdec_core::ir::{BinOp, RmwOp, UnOp, W};
    use vdec_core::isa::IsaFrontend;

    // 1. `cls x0, x0` (0xdac0_1400), `rev16 x0, x0` (0xdac0_0400), `rev32 x0, x0` (0xdac0_0800),
    //    `smaddl x0, w0, w1, x2` (0x9b21_0800), `umulh x0, x0, x1` (0x9bc1_7c00),
    //    `add x0, x0, w1, sxtw #2` (0x8b21_c800), `ldr x0, [x0, w1, sxtw #3]` (0xf861_d800),
    //    `ldclr x1, x0, [x2]` (0xf821_1040), `adrp x1, #0` at +0x20 (0x9000_0001), `ret`
    let bytes = words_to_bytes(&[
        0xdac0_1400, // cls x0, x0
        0xdac0_0400, // rev16 x0, x0
        0xdac0_0800, // rev32 x0, x0
        0x9b21_0800, // smaddl x0, w0, w1, x2
        0x9bc1_7c00, // umulh x0, x0, x1
        0x8b21_c800, // add x0, x0, w1, sxtw #2
        0xf861_d800, // ldr x0, [x0, w1, sxtw #3]
        0xf821_1040, // ldclr x1, x0, [x2]
        0xd503_201f, // nop (places adrp at off=0x24)
        0x9000_0001, // adrp x1, #0 (at off=0x24 -> masked to 0x0)
        0xd65f_03c0, // ret
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "regressions",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_3_1", 3, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift review regression instructions");

    let stmts = &lifted.l1_fn.blocks[0].stmts;
    // CLS emits `AShr` + `Xor` + `Clz` + `Sub`.
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Bin(BinOp::AShr, W::W64), .. })));
    // REV32 on W64 uses `Bswap(W32)` + `InsertBits(W64, 32, 32)`.
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Un(UnOp::Bswap, W::W32), .. })));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::InsertBits {
                w: W::W64,
                lo: 32,
                width: 32
            },
            ..
        }
    )));
    // UMULH lowers to pure `CorePureOp::Bin(BinOp::MulhU, W::W64)` with zero islands.
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Bin(BinOp::MulhU, W::W64), .. })));
    assert!(!stmts.iter().any(|s| matches!(s.op, Op::IsaRaw { .. })));
    // SMADDL, AddSubExt SXTW, and RegOffset SXTW emit `Sext(W32 -> W64)`.
    let sext_count = stmts
        .iter()
        .filter(|s| {
            matches!(
                s.op,
                Op::Pure {
                    op: CorePureOp::Sext {
                        src: W::W32,
                        dst: W::W64
                    },
                    ..
                }
            )
        })
        .count();
    assert!(sext_count >= 4, "expected >= 4 Sext(W32->W64), got {sext_count}");
    // LDCLR emits `UnOp::Not` before `RmwAtm(RmwOp::And)`.
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Un(UnOp::Not, W::W64), .. })));
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::RmwAtm { op: RmwOp::And, .. })));
    // Unrelocated ADRP at off=0x24 masks low 12 bits -> 0x0 (not 0x24).
    assert!(!stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(W::W64, 0x24), .. })));
    assert!(stmts
        .iter()
        .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Const(W::W64, 0), .. })));

    // 2. `insn_effect` on `Bl`/`Blr` kills all non-preserved AAPCS64 locs (`X9..X18`, `V0..V7`, `V16..V31`).
    let fe = Arm64Frontend::new();
    let bl = decode_v4_word(0x9400_0000, 0).unwrap();
    let blr = decode_v4_word(0xd63f_0100, 0).unwrap(); // blr x8
    for call_insn in [bl, blr] {
        let eff = fe.insn_effect(&call_insn);
        assert!(eff.kills.contains(&Arm64Loc::X(9)));
        assert!(eff.kills.contains(&Arm64Loc::X(18)));
        assert!(eff.kills.contains(&Arm64Loc::V(0)));
        assert!(eff.kills.contains(&Arm64Loc::V(31)));
        assert!(!eff.kills.contains(&Arm64Loc::X(19)));
        assert!(!eff.kills.contains(&Arm64Loc::V(8)));
    }
}

#[test]
fn arm64_mulh_core_pure_zero_islands() {
    use vdec_core::ir::{BinOp, W};

    // `umulh x2, x0, x1; smulh x0, x2, x1; ret`
    let bytes = words_to_bytes(&[0x9bc1_7c02, 0x9b41_7c40, 0xd65f_03c0]);
    let cc_reg = CallConvRegistry::new();
    for leak_model in [LeakModel::Erased, LeakModel::Traced] {
        let lifted = lift_arm64_v4(
            "mulh_pair",
            &bytes,
            0,
            &[],
            Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift umulh+smulh");
        lifted.l1_fn.check_wf().expect("l1 check_wf");
        lifted.l2_fn.check_wf().expect("l2 check_wf");
        let stmts = &lifted.l1_fn.blocks[0].stmts;
        assert!(stmts
            .iter()
            .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Bin(BinOp::MulhU, W::W64), .. })));
        assert!(stmts
            .iter()
            .any(|s| matches!(s.op, Op::Pure { op: CorePureOp::Bin(BinOp::MulhS, W::W64), .. })));
        assert!(!stmts.iter().any(|s| matches!(s.op, Op::IsaRaw { .. })));
        assert!(analyze_leak_events(&lifted.l2_fn).ct_admissible());
    }
}

#[test]
fn arm64_scalar_simd_mem_and_fmov_gpr_vec() {
    use vdec_arm64::raw_islands::{
        RAW_ID_FMOV_D_X, RAW_ID_FMOV_D1_X, RAW_ID_FMOV_S_W, RAW_ID_FMOV_W_S, RAW_ID_FMOV_X_D,
        RAW_ID_FMOV_X_D1, RAW_ID_V128_FROM_U8, RAW_ID_V128_FROM_U16, RAW_ID_V128_FROM_U32,
        RAW_ID_V128_FROM_U64, RAW_ID_V128_TO_U8, RAW_ID_V128_TO_U16, RAW_ID_V128_TO_U32,
        RAW_ID_V128_TO_U64,
    };

    // Scalar LDR/STR (B8/H16/S32/D64) + LDP/STP (S32/D64)
    let mem_bytes = words_to_bytes(&[
        0x3d40_0000, // ldr b0, [x0]
        0x7d40_0401, // ldr h1, [x0, #2]
        0xbd40_0402, // ldr s2, [x0, #4]
        0xfd40_0403, // ldr d3, [x0, #8]
        0x3d00_0020, // str b0, [x1]
        0x7d00_0421, // str h1, [x1, #2]
        0xbd00_0422, // str s2, [x1, #4]
        0xfd00_0423, // str d3, [x1, #8]
        0x2d42_1404, // ldp s4, s5, [x0, #16]
        0x2d02_1424, // stp s4, s5, [x1, #16]
        0x6d41_1c06, // ldp d6, d7, [x0, #16]
        0x6d01_1c26, // stp d6, d7, [x1, #16]
        0xd65f_03c0, // ret
    ]);
    let cc_reg = CallConvRegistry::new();
    for leak_model in [LeakModel::Erased, LeakModel::Traced] {
        let lifted = lift_arm64_v4(
            "scalar_simd_mem",
            &mem_bytes,
            0,
            &[],
            Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift scalar simd mem");
        lifted.l1_fn.check_wf().expect("l1 check_wf");
        lifted.l2_fn.check_wf().expect("l2 check_wf");
        let raw_ids: Vec<u32> = lifted.l1_fn.blocks[0]
            .stmts
            .iter()
            .filter_map(|s| match s.op {
                Op::IsaRaw { id, .. } => Some(id),
                _ => None,
            })
            .collect();
        for expected in [
            RAW_ID_V128_FROM_U8,
            RAW_ID_V128_FROM_U16,
            RAW_ID_V128_FROM_U32,
            RAW_ID_V128_FROM_U64,
            RAW_ID_V128_TO_U8,
            RAW_ID_V128_TO_U16,
            RAW_ID_V128_TO_U32,
            RAW_ID_V128_TO_U64,
        ] {
            assert!(raw_ids.contains(&expected), "missing bitcast RawId 0x{expected:x}");
        }
    }

    // All 6 FmovGprVec variants (`0x110..=0x115`).
    let fmov_bytes = words_to_bytes(&[
        0x1e26_0000, // fmov w0, s0
        0x9e66_0001, // fmov x1, d0
        0x9eae_0002, // fmov x2, v0.d[1]
        0x1e27_0001, // fmov s1, w0
        0x9e67_0022, // fmov d2, x1
        0x9eaf_0042, // fmov v2.d[1], x2
        0xd65f_03c0, // ret
    ]);
    for leak_model in [LeakModel::Erased, LeakModel::Traced] {
        let lifted = lift_arm64_v4(
            "fmov_gpr_vec_all",
            &fmov_bytes,
            0,
            &[],
            Some(aapcs64_call_conv("cc_0_1_v1_v1", 0, 1, 1, 1, false)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift fmov gpr/vec");
        lifted.l1_fn.check_wf().expect("l1 check_wf");
        lifted.l2_fn.check_wf().expect("l2 check_wf");
        let raw_ids: Vec<u32> = lifted.l1_fn.blocks[0]
            .stmts
            .iter()
            .filter_map(|s| match s.op {
                Op::IsaRaw { id, .. } => Some(id),
                _ => None,
            })
            .collect();
        for expected in [
            RAW_ID_FMOV_W_S,
            RAW_ID_FMOV_X_D,
            RAW_ID_FMOV_X_D1,
            RAW_ID_FMOV_S_W,
            RAW_ID_FMOV_D_X,
            RAW_ID_FMOV_D1_X,
        ] {
            assert!(raw_ids.contains(&expected), "missing fmov RawId 0x{expected:x}");
        }
    }
}

#[test]
fn arm64_parameterized_simd_families_lift_and_wf() {
    use vdec_arm64::raw_islands::{
        RAW_ID_SIMD_ADDP_SCALAR, simd_imm_shift_raw_id,
    };

    let bytes = words_to_bytes(&[
        // SimdThreeSame: AND, BSL (3-arg), BIT (3-arg), BIF (3-arg), UQSUB, CMGT, CMGE, USHL, UMAX, SMIN, ADD, CMEQ, MUL, ADDP
        0x4e21_1c00, // and v0.16b, v0.16b, v1.16b
        0x6e62_1c20, // bsl v0.16b, v1.16b, v2.16b
        0x6ea2_1c20, // bit v0.16b, v1.16b, v2.16b
        0x6ee2_1c20, // bif v0.16b, v1.16b, v2.16b
        0x6e21_2c00, // uqsub v0.16b, v0.16b, v1.16b
        0x4ea1_3400, // cmgt v0.4s, v0.4s, v1.4s
        0x4ea1_3c00, // cmge v0.4s, v0.4s, v1.4s
        0x6ee1_4400, // ushl v0.2d, v0.2d, v1.2d
        0x6e21_6400, // umax v0.16b, v0.16b, v1.16b
        0x4ea1_6c00, // smin v0.4s, v0.4s, v1.4s
        0x4ee1_8400, // add v0.2d, v0.2d, v1.2d
        0x6e21_8c00, // cmeq v0.16b, v0.16b, v1.16b
        0x4ea1_9c00, // mul v0.4s, v0.4s, v1.4s
        0x4ee1_bc00, // addp v0.2d, v0.2d, v1.2d
        // SimdTwoRegMisc: REV64, REV16, CNT.8B, NOT, CMGT#0, CMEQ#0, CMLT#0, ABS
        0x4e20_0800, // rev64 v0.16b, v0.16b
        0x4e20_1800, // rev16 v0.16b, v0.16b
        0x0e20_5800, // cnt v0.8b, v0.8b
        0x6e20_5800, // not v0.16b, v0.16b
        0x4e20_8800, // cmgt v0.16b, v0.16b, #0
        0x4e20_9800, // cmeq v0.16b, v0.16b, #0
        0x4e20_a800, // cmlt v0.16b, v0.16b, #0
        0x4ea0_b800, // abs v0.4s, v0.4s
        // SimdAcrossLanes: UADDLV, UMAXV, SMINV, ADDV
        0x6e30_3800, // uaddlv h0, v0.16b
        0x6e30_a800, // umaxv b0, v0.16b
        0x4e31_a800, // sminv b0, v0.16b
        0x4e31_b800, // addv b0, v0.16b
        // SimdPermute: UZP1, TRN1, ZIP2
        0x4e81_1800, // uzp1 v0.4s, v0.4s, v1.4s
        0x4e81_2800, // trn1 v0.4s, v0.4s, v1.4s
        0x4e81_7800, // zip2 v0.4s, v0.4s, v1.4s
        // SimdExt + SimdAddpScalar
        0x6e01_1800, // ext v0.16b, v0.16b, v1.16b, #3
        0x5ef1_b800, // addp d0, v0.2d
        // SimdTbl: TBL (len=1, 2 table regs + idx) & TBX (len=0, vd + 1 table reg + idx)
        0x4e03_2020, // tbl v0.16b, {v1.16b, v2.16b}, v3.16b
        0x4e02_1020, // tbx v0.16b, {v1.16b}, v2.16b
        // SimdInsDup: DUP elem, DUP gpr, DUP xzr, INS gpr, INS xzr, UMOV, SMOV, INS elem (imm4!=0)
        0x4e05_0420, // dup v0.16b, v1.b[2]
        0x4e08_0c00, // dup v0.2d, x0
        0x4e08_0fe0, // dup v0.2d, xzr
        0x4e18_1c00, // ins v0.d[1], x0
        0x4e18_1fe0, // ins v0.d[1], xzr
        0x4e18_3c00, // umov x0, v0.d[1]
        0x4e0c_2c01, // smov x1, v0.s[1]
        0x6e14_2420, // ins v0.s[2], v1.s[1]
        // SimdImmShift: SHL, USHR, USRA, SHRN (1-arg), SHRN2 (2-arg), SLI, SRI, USHLL, SSHLL
        0x4f43_5400, // shl v0.2d, v0.2d, #3
        0x6f7c_0400, // ushr v0.2d, v0.2d, #4
        0x6f7c_1420, // usra v0.2d, v1.2d, #4
        0x0f1c_8420, // shrn v0.4h, v1.4s, #4
        0x4f1c_8420, // shrn2 v0.8h, v1.4s, #4
        0x6f43_5420, // sli v0.2d, v1.2d, #3
        0x6f7c_4420, // sri v0.2d, v1.2d, #4
        0x2f12_a420, // ushll v0.4s, v1.4h, #2
        0x0f12_a420, // sshll v0.4s, v1.4h, #2
        0xd65f_03c0, // ret
    ]);

    let cc_reg = CallConvRegistry::new();
    for leak_model in [LeakModel::Erased, LeakModel::Traced] {
        let lifted = lift_arm64_v4(
            "simd_all_families",
            &bytes,
            0,
            &[],
            Some(aapcs64_call_conv("cc_x2_v4", 2, 1, 4, 1, false)),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift all parameterized SIMD families");
        lifted.l1_fn.check_wf().expect("l1 check_wf");
        lifted.l2_fn.check_wf().expect("l2 check_wf");

        let shrn_id = simd_imm_shift_raw_id(false, false, 3, 4, 16);
        let shrn2_id = simd_imm_shift_raw_id(true, false, 3, 4, 16);
        assert_ne!(shrn_id, shrn2_id, "SHRN (q=0) and SHRN2 (q=1) must have distinct RawIds");
        assert!(lifted.l1_fn.raw_table.iter().any(|r| r.id == RAW_ID_SIMD_ADDP_SCALAR));
        assert!(lifted.l1_fn.raw_table.iter().any(|r| r.id == shrn_id && r.arg_tys.len() == 1));
        assert!(lifted.l1_fn.raw_table.iter().any(|r| r.id == shrn2_id && r.arg_tys.len() == 2));
    }
}

#[test]
fn arm64_v4_max_block_insns_splits_straight_line_and_derives_sharded_wf() {
    // 10 straight-line instructions: 9 x `add x0, x0, #1` + `ret`.
    let mut words = vec![0x9100_0400u32; 9];
    words.push(0xd65f_03c0); // ret
    let bytes = words_to_bytes(&words);
    let lifted = vdec_arm64::lift_arm64_v4_with_options(
        "straightLineSplit",
        &bytes,
        0,
        &[],
        Some(vdec_arm64::aapcs64_default()),
        &CallConvRegistry::new(),
        None,
        std::collections::BTreeMap::new(),
        3,
        &V4LiftConfig::default(),
    )
    .expect("lift straight-line with max_block_insns=3");
    assert_eq!(lifted.mach_cfg.blocks.len(), 4);
    assert_eq!(lifted.l1_fn.blocks.len(), 4);

    let mut cfg = vdec_arm64::arm64_v4_emit_config(
        "Test.Split",
        "straightLineSplit",
        LeakModel::Erased,
        2,
        "Test.SplitCert1",
    );
    cfg.wf_from_shards = true;
    let certs = emit_arm64_v4_certs(&lifted, &cfg);
    let sharded = certs.cert1_sharded.expect("2-shard Cert 1");
    assert_eq!(sharded.shards.len(), 2);
    assert!(sharded.top.contains("straightLineSplit_all_of_forall2_right"));
    assert!(sharded.top.contains("straightLineSplit_cert1_shards_ok"));
}

#[test]
fn arm64_v4_frame_allocas_sp_alloca_addr_and_single_reg_str_ldr_spills() {
    use vdec_arm64::aapcs64_default;
    use vdec_core::isa::{RelocInfo, RelocKind};

    let cc_reg = CallConvRegistry::new();

    // 1. Frame with local regions below `[sp+0x00..0x30)` and above `[sp+0x48..0x50)` saved slots
    //    `x29, x30` (`[sp+0x30..0x40)`) and single-reg `x19` (`[sp+0x40..0x48)`), plus a body-local
    //    `str x19, [sp, #0x18]` AFTER `x19` is already spilled (must NOT be mistaken for a spill).
    let frame_bytes = words_to_bytes(&[
        0xd101_43ff, // 0x00: sub sp, sp, #0x50 (80)
        0xa903_7bfd, // 0x04: stp x29, x30, [sp, #0x30]
        0xf900_23f3, // 0x08: str x19, [sp, #0x40]
        0x9100_c3fd, // 0x0c: add x29, sp, #0x30
        0xaa00_03f3, // 0x10: mov x19, x0
        0xa900_87e0, // 0x14: stp x0, x1, [sp, #0x08]
        0xf900_0ff3, // 0x18: str x19, [sp, #0x18] (local stack store, NOT a prologue spill)
        0xf940_07e0, // 0x1c: ldr x0, [sp, #0x08]
        0xf940_23f3, // 0x20: ldr x19, [sp, #0x40]
        0xa943_7bfd, // 0x24: ldp x29, x30, [sp, #0x30]
        0x9101_43ff, // 0x28: add sp, sp, #0x50
        0xd65f_03c0, // 0x2c: ret
    ]);
    let lifted = lift_arm64_v4(
        "split_frame_single_str",
        &frame_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift split_frame_single_str");
    lifted.l1_fn.check_wf().expect("l1 wf");
    lifted.l2_fn.check_wf().expect("l2 wf");
    assert_eq!(lifted.l1_fn.allocas.len(), 2);
    assert_eq!(lifted.l1_fn.allocas[0].size, 48);
    assert_eq!(lifted.l1_fn.allocas[0].align, 16);
    assert_eq!(lifted.l1_fn.allocas[1].size, 8);
    assert_eq!(lifted.l1_fn.allocas[1].align, 8);
    assert_eq!(lifted.block_cert1_hints[0].spills.len(), 2);
    assert_eq!(lifted.block_cert1_hints[0].spills[0].offset_from_entry_sp, -80);
    assert_eq!(lifted.block_cert1_hints[0].spills[1].offset_from_entry_sp, -8);

    let stmts = &lifted.l1_fn.blocks[0].stmts;
    assert!(
        stmts.iter().all(|s| !matches!(s.op, Op::Undef(_))),
        "expected zero Op::Undef in frame-bearing function, got {:?}",
        stmts
    );
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::AllocaAddr { slot: 0, off: 48 },
            ..
        }
    )));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::AllocaAddr { slot: 0, off: 8 },
            ..
        }
    )));
    assert!(stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::AllocaAddr { slot: 0, off: 24 },
            ..
        }
    )));
    // 2 stores from `stp x0, x1, [sp, #0x08]` + 1 store from local `str x19, [sp, #0x18]`
    // (the prologue `str x19, [sp, #0x40]` and `stp x29, x30` emit 0 stores).
    let store_count = stmts
        .iter()
        .filter(|s| matches!(s.op, Op::Store { .. }))
        .count();
    assert_eq!(store_count, 3);
    assert!(!lifted.semantic_cert1_checkable);

    // 2. All-saved-regs 16B frame with `mov x29, sp` emits a 0-byte frame-base anchor alloca
    //    so `allocaAddr 0 0` is well-formed and has zero `Op::Undef`.
    let anchor_bytes = words_to_bytes(&[
        0xa9bf_7bfd, // 0x00: stp x29, x30, [sp, #-16]!
        0x9100_03fd, // 0x04: mov x29, sp
        0x9400_0000, // 0x08: bl helper
        0xa8c1_7bfd, // 0x0c: ldp x29, x30, [sp], #16
        0xd65f_03c0, // 0x10: ret
    ]);
    let anchor_relocs = vec![RelocInfo {
        offset: 0x08,
        sym_name: "helper".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::CallOrJump,
    }];
    let anchor = lift_arm64_v4(
        "saved_only_anchor",
        &anchor_bytes,
        0,
        &anchor_relocs,
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift saved_only_anchor");
    anchor.l1_fn.check_wf().expect("anchor l1 wf");
    assert_eq!(anchor.l1_fn.allocas.len(), 1);
    assert_eq!(anchor.l1_fn.allocas[0].size, 0);
    assert_eq!(anchor.l1_fn.allocas[0].align, 16);
    assert!(anchor.block_cert1_hints[0].spills.is_empty());
    assert!(
        anchor.l1_fn.blocks[0]
            .stmts
            .iter()
            .all(|s| !matches!(s.op, Op::Undef(_)))
    );
    assert!(anchor.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::AllocaAddr { slot: 0, off: 0 },
            ..
        }
    )));

    // 3. Pre-indexed / post-indexed single-register LR spill `str x30, [sp, #-16]!` / `ldr x30, [sp], #16`.
    let lr_spill_bytes = words_to_bytes(&[
        0xf81f_0ffe, // 0x00: str x30, [sp, #-16]!
        0x9400_0000, // 0x04: bl helper
        0xf841_07fe, // 0x08: ldr x30, [sp], #16
        0xd65f_03c0, // 0x0c: ret
    ]);
    let lr_relocs = vec![RelocInfo {
        offset: 0x04,
        sym_name: "helper".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::CallOrJump,
    }];
    let lr_lifted = lift_arm64_v4(
        "single_lr_pre_post",
        &lr_spill_bytes,
        0,
        &lr_relocs,
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift single_lr_pre_post");
    lr_lifted.l1_fn.check_wf().expect("lr l1 wf");
    assert_eq!(lr_lifted.l1_fn.allocas.len(), 1);
    assert_eq!(lr_lifted.l1_fn.allocas[0].size, 8);
    assert_eq!(
        lr_lifted.l1_fn.blocks[0]
            .stmts
            .iter()
            .filter(|s| matches!(s.op, Op::Store { .. } | Op::Load { .. }))
            .count(),
        0
    );
}

#[test]
fn arm64_v4_reloc_adrp_add_fusion_and_cert1_checkability() {
    use vdec_arm64::aapcs64_default;
    use vdec_core::isa::{RelocInfo, RelocKind};

    let cc_reg = CallConvRegistry::new();

    // 1. Same-register relocated `ADRP X8 + ADD X8` with non-zero addend fuses into 1 `SymAddr`.
    let same_reg_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0 (reloc table + 24)
        0x9100_0108, // 0x04: add x8, x8, #0 (reloc table + 24)
        0xaa08_03e0, // 0x08: mov x0, x8
        0xd65f_03c0, // 0x0c: ret
    ]);
    let same_relocs = vec![
        RelocInfo {
            offset: 0x00,
            sym_name: "ro_table".to_string(),
            addend: 24,
            is_local_atom: true,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x04,
            sym_name: "ro_table".to_string(),
            addend: 24,
            is_local_atom: true,
            kind: RelocKind::PageLoAdd,
        },
    ];
    let same_lifted = lift_arm64_v4(
        "adrp_add_same_reg",
        &same_reg_bytes,
        0,
        &same_relocs,
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift adrp_add_same_reg");
    same_lifted.l1_fn.check_wf().expect("same_reg l1 wf");
    // 1 op for fused `SymAddr` + 2 ops for `mov x0, x8` (`orr x0, xzr, x8`); zero `add` op.
    assert_eq!(same_lifted.l1_fn.blocks[0].stmts.len(), 3);
    assert!(matches!(
        same_lifted.l1_fn.blocks[0].stmts[0].op,
        Op::Pure {
            op: CorePureOp::SymAddr { sym: 0, addend: 24 },
            ..
        }
    ));
    assert!(same_lifted.l1_fn.blocks[0].stmts.iter().all(|s| !matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Bin(vdec_core::ir::BinOp::Add, _),
            ..
        }
    )));
    assert!(!same_lifted.semantic_cert1_checkable);

    // 2. Cross-register relocated `ADRP X8 + ADD X0, X8` fuses when `x8` is dead afterwards.
    let cross_dead_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0
        0x9100_0100, // 0x04: add x0, x8, #0
        0xd65f_03c0, // 0x08: ret
    ]);
    let cross_dead = lift_arm64_v4(
        "adrp_add_cross_dead",
        &cross_dead_bytes,
        0,
        &same_relocs,
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift adrp_add_cross_dead");
    assert_eq!(cross_dead.l1_fn.blocks[0].stmts.len(), 1);
    assert!(matches!(
        cross_dead.l1_fn.blocks[0].stmts[0].op,
        Op::Pure {
            op: CorePureOp::SymAddr { sym: 0, addend: 24 },
            ..
        }
    ));

    // 3. Cross-register `ADRP X8 + ADD X0, X8` followed by another read of `x8` does NOT fuse
    //    prematurely (no `Op::Undef` introduced on `x8`).
    let cross_live_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0
        0x9100_0100, // 0x04: add x0, x8, #0
        0x9100_4101, // 0x08: add x1, x8, #16
        0x8b01_0000, // 0x0c: add x0, x0, x1
        0xd65f_03c0, // 0x10: ret
    ]);
    let cross_live = lift_arm64_v4(
        "adrp_add_cross_live",
        &cross_live_bytes,
        0,
        &same_relocs,
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift adrp_add_cross_live");
    assert!(
        cross_live.l1_fn.blocks[0]
            .stmts
            .iter()
            .all(|s| !matches!(s.op, Op::Undef(_)))
    );

    // 4. Out-of-block reloc (e.g. from a section reloc table outside this function's CFG)
    //    no longer disqualifies `semantic_cert1_checkable`.
    let dead_reloc_bytes = words_to_bytes(&[
        0x8b01_0000, // 0x00: add x0, x0, x1
        0xd65f_03c0, // 0x04: ret
    ]);
    let dead_relocs = vec![RelocInfo {
        offset: 0x20,
        sym_name: "other_fn_sym".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let dead_reloc_lifted = lift_arm64_v4(
        "dead_reloc_cert1",
        &dead_reloc_bytes,
        0,
        &dead_relocs,
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift dead_reloc_cert1");
    assert!(dead_reloc_lifted.semantic_cert1_checkable);

    // 5. Single-register SIMD `LDR`/`STR` (`Q128` + `D64`) is accepted by `semantic_cert1_checkable`.
    let simd_ls_bytes = words_to_bytes(&[
        0x3dc0_0000, // 0x00: ldr q0, [x0]
        0xfd40_0021, // 0x04: ldr d1, [x1]
        0x3d80_0020, // 0x08: str q0, [x1]
        0xfd00_0801, // 0x0c: str d1, [x0, #16]
        0xd65f_03c0, // 0x10: ret
    ]);
    let simd_ls = lift_arm64_v4(
        "simd_ldr_str_cert1",
        &simd_ls_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_0", 2, 0, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift simd_ldr_str_cert1");
    assert!(simd_ls.semantic_cert1_checkable);

    // 6. Relocated `ADRP X8 + ADD SP, X8` (`rd2 == Reg::Sp`) must NOT fuse into `SymAddr`.
    let adrp_add_sp_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0
        0x9100_011f, // 0x04: add sp, x8, #0 (rd2 == Reg::Sp)
        0xd65f_03c0, // 0x08: ret
    ]);
    let adrp_add_sp = lift_arm64_v4(
        "adrp_add_sp_no_fuse",
        &adrp_add_sp_bytes,
        0,
        &same_relocs,
        Some(aapcs64_call_conv("cc_0_0", 0, 0, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift adrp_add_sp_no_fuse");
    // Unfused: `SymAddr` + `Const(0)` + `Bin(Add)`.
    assert_eq!(adrp_add_sp.l1_fn.blocks[0].stmts.len(), 3);
    assert!(adrp_add_sp.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Bin(vdec_core::ir::BinOp::Add, _),
            ..
        }
    )));
}

#[test]
fn arm64_v4_alloca_region_bounds_multi_slot_and_caller_stack_args() {
    use vdec_arm64::aapcs64_default;

    let cc_reg = CallConvRegistry::new();

    // 1. Split frame (`alloca 0` = [-80, -32) size 48, saved `x29, x30, x19` = [-32, -8),
    //    `alloca 1` = [-8, 0) size 8):
    //    - `[sp, #0x48]` (`ea_off = -8`, width 8) resolves to `AllocaAddr { slot: 1, off: 0 }`.
    //    - `[sp, #0x2c]` (`ea_off = -36`, width 8) straddles into saved `x29` -> NOT `AllocaAddr`.
    //    - `[sp, #0x50]` (`ea_off = 0`, caller stack arg) -> NOT `AllocaAddr`.
    let split_bounds_bytes = words_to_bytes(&[
        0xd101_43ff, // 0x00: sub sp, sp, #0x50 (80)
        0xa903_7bfd, // 0x04: stp x29, x30, [sp, #0x30]
        0xf900_23f3, // 0x08: str x19, [sp, #0x40]
        0xf900_27e0, // 0x0c: str x0, [sp, #0x48]  (in-bounds of slot 1)
        0xf940_27e1, // 0x10: ldr x1, [sp, #0x48]  (in-bounds of slot 1)
        0xf940_23f3, // 0x14: ldr x19, [sp, #0x40]
        0xa943_7bfd, // 0x18: ldp x29, x30, [sp, #0x30]
        0x9101_43ff, // 0x1c: add sp, sp, #0x50
        0x8b01_0000, // 0x20: add x0, x0, x1
        0xd65f_03c0, // 0x24: ret
    ]);
    let split_lifted = lift_arm64_v4(
        "split_slot1_access",
        &split_bounds_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift split_slot1_access");
    split_lifted.l1_fn.check_wf().expect("split_slot1 l1 wf");
    let stmts = &split_lifted.l1_fn.blocks[0].stmts;
    assert!(stmts.iter().all(|s| !matches!(s.op, Op::Undef(_))));
    let slot1_count = stmts
        .iter()
        .filter(|s| {
            matches!(
                s.op,
                Op::Pure {
                    op: CorePureOp::AllocaAddr { slot: 1, off: 0 },
                    ..
                }
            )
        })
        .count();
    assert_eq!(slot1_count, 2, "both [sp, #0x48] ops must target slot 1 off 0");

    // 2. Straddling `[sp, #0x2c]` (8B across [-36, -28)) and caller-stack `[sp, #0x50]` (8B at [0, 8))
    //    must NOT be lowered to `AllocaAddr`.
    let oob_bytes = words_to_bytes(&[
        0xd101_43ff, // 0x00: sub sp, sp, #0x50 (80)
        0xa903_7bfd, // 0x04: stp x29, x30, [sp, #0x30]
        0xf842_c3e0, // 0x08: ldur x0, [sp, #0x2c] (straddles alloca 0 / saved x29)
        0xf940_2be1, // 0x0c: ldr x1, [sp, #0x50]  (caller stack arg, ea_off = 0)
        0xa943_7bfd, // 0x10: ldp x29, x30, [sp, #0x30]
        0x9101_43ff, // 0x14: add sp, sp, #0x50
        0x8b01_0000, // 0x18: add x0, x0, x1
        0xd65f_03c0, // 0x1c: ret
    ]);
    let oob_lifted = lift_arm64_v4(
        "straddle_and_caller_arg",
        &oob_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift straddle_and_caller_arg");
    assert!(
        oob_lifted.l1_fn.blocks[0].stmts.iter().all(|s| !matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::AllocaAddr { .. },
                ..
            }
        )),
        "straddling and caller-stack accesses must not emit AllocaAddr"
    );

    // 3. Saved-only 16B frame that ONLY accesses a caller stack arg `[sp, #16]` (`ea_off = 0`)
    //    must NOT synthesize a spurious 0-byte `AllocaSlot`.
    let caller_arg_only_bytes = words_to_bytes(&[
        0xa9bf_7bfd, // 0x00: stp x29, x30, [sp, #-16]!
        0xf940_0be0, // 0x04: ldr x0, [sp, #16] (caller stack arg, ea_off = 0)
        0xa8c1_7bfd, // 0x08: ldp x29, x30, [sp], #16
        0xd65f_03c0, // 0x0c: ret
    ]);
    let caller_arg_only = lift_arm64_v4(
        "saved_only_caller_arg",
        &caller_arg_only_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift saved_only_caller_arg");
    assert!(
        caller_arg_only.l1_fn.allocas.is_empty(),
        "caller-stack access above entrySp must not synthesize a 0-byte anchor alloca"
    );
}

#[test]
fn arm64_v4_atom_bridge_tail_call_cc_pad_adrp_syms_and_dead_block() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge};
    use vdec_core::call_conv::{CallConvSource, InferredCallConv};
    use vdec_core::emit_v4::AtomBridgeEmitConfig;
    use vdec_core::ir::Term;
    use vdec_core::isa::{FrameChunkSpec, RelocInfo, RelocKind};

    // 1. Tail call `.jump26` resolves callee ccId from `cc_registry` (4-arg caller tail-calling
    //    2-arg callee with zero `Op::Undef`).
    let mut cc_reg = CallConvRegistry::new();
    cc_reg.register(
        "callee_twoAtomId",
        InferredCallConv {
            cc: aapcs64_call_conv("aapcs64_2_1", 2, 1, 0, 0, false),
            source: CallConvSource::SameModule,
            is_noreturn: false,
        },
    );
    let tail_bytes = words_to_bytes(&[
        0x8b02_0000, // 0x00: add x0, x0, x2
        0x8b03_0021, // 0x04: add x1, x1, x3
        0x1400_0000, // 0x08: b callee_two (reloc .jump26)
    ]);
    let tail_relocs = vec![RelocInfo {
        offset: 0x08,
        sym_name: "callee_twoAtomId".to_string(),
        addend: 0,
        is_local_atom: true,
        kind: RelocKind::CallOrJump,
    }];
    let tail_lifted = lift_arm64_v4_atom_bridge(
        "tail_caller",
        &tail_bytes,
        0,
        &tail_relocs,
        Some(aapcs64_call_conv("tail_entry", 4, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift tail_caller");
    assert!(
        tail_lifted.l1_fn.blocks[0]
            .stmts
            .iter()
            .all(|s| !matches!(s.op, Op::Undef(_))),
        "tail call with registered callee cc must not inject Op::Undef"
    );
    match &tail_lifted.l1_fn.blocks[0].term {
        Term::TailCall { sym, cc, args } => {
            assert_eq!(*sym, 0);
            assert_eq!(*cc, 1, "tail call must use interned 2-arg callee ccId");
            assert_eq!(args.len(), 2, "tail call must pass 2 args to 2-arg callee");
        }
        other => panic!("expected Term::TailCall, got {other:?}"),
    }
    assert_eq!(tail_lifted.callee_sites.len(), 1);
    assert!(tail_lifted.callee_sites[0].is_tail);

    // 2. Frame with alignment padding (`sub sp, sp, #64`, `stp x29, x30, [sp, #32]`,
    //    `str x28, [sp, #48]`, unused 8B pad at [-8, 0)), SP-relative local store at [sp, #0],
    //    relocated ADRP+ADD with non-zero addend +4, and dead cold block at 0x28.
    let frame_bytes = words_to_bytes(&[
        0xd101_03ff, // 0x00: sub sp, sp, #64
        0xa902_7bfd, // 0x04: stp x29, x30, [sp, #32]
        0xf900_1bfc, // 0x08: str x28, [sp, #48]
        0xf900_03e0, // 0x0c: str x0, [sp, #0]
        0xb400_00e0, // 0x10: cbz x0, +28 (-> 0x2c dead)
        0x9000_0000, // 0x14: adrp x0, ro_tbl+4
        0x9100_0000, // 0x18: add x0, x0, :lo12:(ro_tbl+4)
        0xf940_1bfc, // 0x1c: ldr x28, [sp, #48]
        0xa942_7bfd, // 0x20: ldp x29, x30, [sp, #32]
        0x9101_03ff, // 0x24: add sp, sp, #64
        0xd65f_03c0, // 0x28: ret
        0xd420_0000, // 0x2c: brk #0 (dead cold block)
    ]);
    let frame_relocs = vec![
        RelocInfo {
            offset: 0x14,
            sym_name: "ro_tblAtomId".to_string(),
            addend: 4,
            is_local_atom: true,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x18,
            sym_name: "ro_tblAtomId".to_string(),
            addend: 4,
            is_local_atom: true,
            kind: RelocKind::PageLoAdd,
        },
    ];
    let frame_lifted = lift_arm64_v4_atom_bridge(
        "frame_syms_dead",
        &frame_bytes,
        0,
        &frame_relocs,
        Some(aapcs64_call_conv("frame_entry", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::from([0x2c]),
        &V4LiftConfig::default(),
    )
    .expect("lift frame_syms_dead");
    assert_eq!(frame_lifted.frame_size, 64);
    assert_eq!(
        frame_lifted.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 32 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Pad(8),
        ]
    );
    assert_eq!(frame_lifted.sym_sites.len(), 1);
    assert_eq!(frame_lifted.sym_sites[0].addend, 4);
    assert!(
        frame_lifted.l1_fn.blocks[1].stmts.iter().any(|s| matches!(
            s.op,
            Op::Pure {
                op: CorePureOp::SymAddr { sym: 0, addend: 0 },
                ..
            }
        )),
        "atom_bridge ADRP+ADD must emit SymAddr with addend 0 (addend carried in Arm64AtomSymDesc)"
    );
    let dead_hint = frame_lifted
        .block_cert1_hints
        .last()
        .expect("dead block hint");
    assert!(dead_hint.dead);
    assert_eq!(dead_hint.sp_offset, -64);
    assert!(dead_hint.free_slots.is_empty());

    let mut target_ref_by_off = BTreeMap::new();
    target_ref_by_off.insert(0x14, ".atom ro_tblAtomId 0".to_string());
    let ab_cfg = AtomBridgeEmitConfig {
        namespace: "Test.V4".to_string(),
        fn_ident: "frameSymsDead".to_string(),
        atom_import: "Test.Atoms".to_string(),
        atom_expr: "frame_syms_deadAtom".to_string(),
        target_ref_by_off,
        ..AtomBridgeEmitConfig::default()
    };
    let emitted = emit_arm64_v4_atom_bridge(&frame_lifted, &ab_cfg);
    let lean = emitted.single.expect("single-file AtomBridge Lean");
    assert!(lean.contains("chunks := [.localAlloca 0 32, .saved, .saved, .saved, .pad 8]"));
    assert!(lean.contains("{ sym := 0, target := .atom ro_tblAtomId 0, addend := (4) }"));
    assert!(lean.contains("dead := true"));
    assert!(lean.contains("AtomSep.ABI.V2.AtomVeneersLoaded"));
    assert!(lean.contains("(fnHi := frameSymsDead_l2) (fnLo := frameSymsDead_l1)"));
    assert!(lean.contains("arm64AtomBridge_abiLowerSoundTermTpidr_syms"));
    assert!(lean.contains("ProofLib.V4.L2.raiseFn_refines_term"));

    // 3. `B.LS` and `B.LE` emit the exact `arm64CondOps` negation-of-HI / negation-of-GT op
    //    sequences (`!(c && !z)` and `!(!z && !(n ^ v))`).
    let ls_le_bytes = words_to_bytes(&[
        0x6b01_001f, // 0x00: cmp w0, w1
        0x5400_0069, // 0x04: b.ls +12 (-> 0x10)
        0x5400_004d, // 0x08: b.le +8  (-> 0x10)
        0xd65f_03c0, // 0x0c: ret
        0xd65f_03c0, // 0x10: ret
    ]);
    let ls_le_lifted = lift_arm64_v4_atom_bridge(
        "ls_le_conds",
        &ls_le_bytes,
        0,
        &[],
        Some(vdec_arm64::aapcs64_default()),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift ls_le_conds");
    // Block 0 ends with B.LS: last 3 ops must be BoolNot, BoolAnd, BoolNot.
    let b0_ops: Vec<&CorePureOp> = ls_le_lifted.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match &s.op {
            Op::Pure { op, .. } => Some(op),
            _ => None,
        })
        .collect();
    let n0 = b0_ops.len();
    assert_eq!(
        &b0_ops[n0 - 3..],
        &[&CorePureOp::BoolNot, &CorePureOp::BoolAnd, &CorePureOp::BoolNot]
    );
    // Block 1 has B.LE: its 5 ops must be BoolNot, BoolXor, BoolNot, BoolAnd, BoolNot.
    let b1_ops: Vec<&CorePureOp> = ls_le_lifted.l1_fn.blocks[1]
        .stmts
        .iter()
        .filter_map(|s| match &s.op {
            Op::Pure { op, .. } => Some(op),
            _ => None,
        })
        .collect();
    assert_eq!(
        b1_ops,
        vec![
            &CorePureOp::BoolNot,
            &CorePureOp::BoolXor,
            &CorePureOp::BoolNot,
            &CorePureOp::BoolAnd,
            &CorePureOp::BoolNot,
        ]
    );
}

#[test]
fn atom_bridge_fp_relative_local_allocas_vs_unused_pad() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::lift_arm64_v4_atom_bridge;
    use vdec_core::isa::FrameChunkSpec;

    let cc_reg = CallConvRegistry::default();

    // 1. Frame pointer (`add x29, sp, #0x10`) accessing both a lower 16-byte gap (`[x29, #-4]`)
    //    and an upper 8-byte gap between saved slots (`[x29, #0x18]`).
    let fp_both_bytes = words_to_bytes(&[
        0xd101_03ff, // sub sp, sp, #0x40
        0xa903_4ff4, // stp x20, x19, [sp, #0x30]
        0xa901_7bfd, // stp x29, x30, [sp, #0x10]
        0x9100_43fd, // add x29, sp, #0x10
        0xf900_13f5, // str x21, [sp, #0x20]
        0x381f_c3bf, // sturb wzr, [x29, #-0x4]   (ea = -52, in [-64, -48))
        0xf900_0fa1, // str x1, [x29, #0x18]      (ea = -24, in [-24, -16))
        0xd100_13a1, // sub x1, x29, #0x4
        0x9100_63a2, // add x2, x29, #0x18
        0xa943_4ff4, // ldp x20, x19, [sp, #0x30]
        0xa941_7bfd, // ldp x29, x30, [sp, #0x10]
        0xf940_13f5, // ldr x21, [sp, #0x20]
        0x9101_03ff, // add sp, sp, #0x40
        0xd65f_03c0, // ret
    ]);
    let fp_both = lift_arm64_v4_atom_bridge(
        "fp_both_gaps",
        &fp_both_bytes,
        0,
        &[],
        Some(vdec_arm64::aapcs64_default()),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift fp_both_gaps");
    assert_eq!(fp_both.frame_size, 64);
    assert_eq!(
        fp_both.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 16 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 1, size: 8 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ]
    );
    assert_eq!(fp_both.l1_fn.allocas.len(), 2);
    assert_eq!(
        (fp_both.l1_fn.allocas[0].size, fp_both.l1_fn.allocas[0].align),
        (16, 16)
    );
    assert_eq!(
        (fp_both.l1_fn.allocas[1].size, fp_both.l1_fn.allocas[1].align),
        (8, 8)
    );

    // 2. Frame pointer set via `mov x29, sp` without any `x29`-relative local access:
    //    the untouched 8-byte gap between saved slots MUST remain `Pad(8)`.
    let unused_pad_bytes = words_to_bytes(&[
        0xa9bc_7bfd, // stp x29, x30, [sp, #-0x40]!
        0xf900_0bf7, // str x23, [sp, #0x10]
        0xa902_57f6, // stp x22, x21, [sp, #0x20]
        0x9100_03fd, // mov x29, sp
        0xa903_4ff4, // stp x20, x19, [sp, #0x30]
        0xa942_57f6, // ldp x22, x21, [sp, #0x20]
        0xf940_0bf7, // ldr x23, [sp, #0x10]
        0xa943_4ff4, // ldp x20, x19, [sp, #0x30]
        0xa8c4_7bfd, // ldp x29, x30, [sp], #0x40
        0xd65f_03c0, // ret
    ]);
    let unused_pad = lift_arm64_v4_atom_bridge(
        "fp_unused_pad",
        &unused_pad_bytes,
        0,
        &[],
        Some(vdec_arm64::aapcs64_default()),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift fp_unused_pad");
    assert_eq!(unused_pad.frame_size, 64);
    assert_eq!(
        unused_pad.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 0 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Pad(8),
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ]
    );
    let unused_lean = vdec_arm64::emit_arm64_v4_atom_bridge(
        &unused_pad,
        &vdec_core::emit_v4::AtomBridgeEmitConfig {
            namespace: "Test.V4".to_string(),
            fn_ident: "fpUnusedPad".to_string(),
            atom_import: "Test.Atoms".to_string(),
            atom_expr: "fp_unused_padAtom".to_string(),
            ..vdec_core::emit_v4::AtomBridgeEmitConfig::default()
        },
    )
    .single
    .expect("single-file AtomBridge Lean");
    assert!(unused_lean.contains("chunks := [.saved, .saved, .saved, .pad 8, .saved, .saved, .saved, .saved]"));
    assert!(unused_lean.contains("allocas := [],"));
}

#[test]
fn arm64_v4_atom_bridge_emit_no_tpidr_and_with_single_and_sharded() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{
        arm64_v4_atom_bridge_emit_config, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge,
    };
    use vdec_core::call_conv::{CallConvRegistry, CallConvSource, InferredCallConv};
    use vdec_core::isa::{RelocInfo, V4LiftConfig};

    let mut cc_reg = CallConvRegistry::new();
    cc_reg.register(
        "helper",
        InferredCallConv {
            cc: vdec_arm64::aapcs64_call_conv("helper_cc", 1, 1, 0, 0, false),
            source: CallConvSource::SameModule,
            is_noreturn: false,
        },
    );

    // 2-block function with local stack frame (32B: 16B local alloca + stp x29, x30),
    // ADRP+ADD symbol ref, BL helper call, and branch.
    let bytes = words_to_bytes(&[
        0xd100_83ff, // 0x00: sub sp, sp, #32
        0xa901_7bfd, // 0x04: stp x29, x30, [sp, #16]
        0xf900_03e0, // 0x08: str x0, [sp]
        0xb400_00a0, // 0x0c: cbz x0, +20 (-> 0x20)
        0x9000_0001, // 0x10: adrp x1, kData
        0x9100_0021, // 0x14: add x1, x1, :lo12:kData
        0x9400_0000, // 0x18: bl helper
        0x1400_0002, // 0x1c: b +8 (-> 0x24)
        0xf940_03e0, // 0x20: ldr x0, [sp]
        0xa941_7bfd, // 0x24: ldp x29, x30, [sp, #16]
        0x9100_83ff, // 0x28: add sp, sp, #32
        0xd65f_03c0, // 0x2c: ret
    ]);
    let relocs = vec![
        RelocInfo {
            offset: 0x10,
            sym_name: "kData".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: Default::default(),
        },
        RelocInfo {
            offset: 0x14,
            sym_name: "kData".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: Default::default(),
        },
        RelocInfo {
            offset: 0x18,
            sym_name: "helper".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: Default::default(),
        },
    ];
    let lifted = lift_arm64_v4_atom_bridge(
        "bridge_demo",
        &bytes,
        0,
        &relocs,
        Some(vdec_arm64::aapcs64_call_conv("entry_cc", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift bridge_demo");

    // 1a. Single-file with L2 + Tpidr + With (`FrameChunksAbLayout` + polymorphic callee stack).
    let mut cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "bridgeDemo",
        "Test.Atoms",
        "bridge_demoAtom",
        1,
        "Test.BridgeDemoV4",
    );
    cfg.emit_with = true;
    cfg.callee_stacks.insert("helper".to_string(), 32);

    let single_tpidr = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("single-file Tpidr+With AtomBridge");
    assert!(!single_tpidr.contains("maxHeartbeats"));
    assert!(single_tpidr.contains("checkArm64Atom (bridge_demoAtom) bridgeDemo_ccTable bridgeDemo_hints bridgeDemo_l1 = true"));
    assert!(single_tpidr.contains("public theorem bridgeDemo_lowerSound\n"));
    assert!(single_tpidr.contains("public theorem bridgeDemo_lowerSoundWith\n"));
    assert!(single_tpidr.contains("FrameChunksAbLayout bridgeDemo_hints.frameSize bridgeDemo_hints.chunks"));
    assert!(single_tpidr.contains("arm64AtomBridge_abiLowerSoundTermTpidrWith"));
    assert!(single_tpidr.contains("Arm64AbiLowerSoundTermTpidrWith.of_refines"));

    // 1b. Single-file with L2 + NoTpidr + With (`checkAtomNoTpidr` + `NoTpidr` / `NoTpidrWith`).
    cfg.no_tpidr = true;
    let single = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("single-file NoTpidr+With AtomBridge");
    assert!(!single.contains("maxHeartbeats"));
    assert!(single.contains("checkAtomNoTpidr (bridge_demoAtom) bridgeDemo_hints = true"));
    assert!(single.contains("public theorem bridgeDemo_lowerSound\n"));
    assert!(single.contains("public theorem bridgeDemo_lowerSoundWith\n"));
    assert!(single.contains("arm64AtomBridge_abiLowerSoundTermNoTpidr"));
    assert!(single.contains("arm64AtomBridge_abiLowerSoundTermNoTpidrWith"));
    assert!(single.contains("Arm64AbiLowerSoundTermNoTpidrWith.of_refines"));

    // 2. Sharded (`shards = 2`) emits sharded `NoTpidr` and `With` in `Top`.
    cfg.shards = 2;
    let sharded = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .sharded
        .expect("sharded AtomBridge");
    assert_eq!(sharded.shards.len(), 2);
    assert!(!sharded.top.contains("maxHeartbeats"));
    assert!(sharded.top.contains("checkAtomNoTpidr (bridge_demoAtom) bridgeDemo_hints = true"));
    assert!(sharded.top.contains("public theorem bridgeDemo_lowerSound\n"));
    assert!(sharded.top.contains("public theorem bridgeDemo_lowerSoundWith\n"));
    assert!(sharded.top.contains("Arm64AbiLowerSoundTermNoTpidrWith.of_refines"));

    // 3. Dead `.jump26` relocation (`has_jump26_reloc = true`) on an atom with local allocas and
    //    live callees must emit `hTailTop`, even when live `callee_sites` has no tail calls.
    cfg.shards = 1;
    cfg.has_jump26_reloc = true;
    let dead_jump_lean = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("single-file with dead jump26");
    assert!(
        dead_jump_lean.contains("(hTailTop : ∀ d ∈ bridgeDemo_hints.callees,"),
        "has_jump26_reloc=true with local allocas and live callees must emit hTailTop hypothesis:\n{dead_jump_lean}"
    );
    assert!(
        dead_jump_lean.contains("(hTailTop := Or.inr (Or.inr hTailTop))"),
        "has_jump26_reloc=true must thread hTailTop into arm64AtomBridge_abiLowerSoundTerm*With"
    );

    // 4. Mixed `.call26` + `.jump26` to the SAME callee in a function with local allocas must
    //    still emit `hTailTop` (not lose tail-call presence during callee deduplication).
    let mixed_bytes = words_to_bytes(&[
        0xd100_83ff, // 0x00: sub sp, sp, #32
        0xa901_7bfd, // 0x04: stp x29, x30, [sp, #16]
        0xf900_03e0, // 0x08: str x0, [sp]
        0xb400_00a0, // 0x0c: cbz x0, +20 (-> 0x20)
        0x9400_0000, // 0x10: bl helper
        0xa941_7bfd, // 0x14: ldp x29, x30, [sp, #16]
        0x9100_83ff, // 0x18: add sp, sp, #32
        0xd65f_03c0, // 0x1c: ret
        0xf940_03e0, // 0x20: ldr x0, [sp]
        0xa941_7bfd, // 0x24: ldp x29, x30, [sp, #16]
        0x9100_83ff, // 0x28: add sp, sp, #32
        0x1400_0000, // 0x2c: b helper (tail call to same callee)
    ]);
    let mixed_relocs = vec![
        RelocInfo {
            offset: 0x10,
            sym_name: "helper".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: Default::default(),
        },
        RelocInfo {
            offset: 0x2c,
            sym_name: "helper".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: Default::default(),
        },
    ];
    let mixed_lifted = lift_arm64_v4_atom_bridge(
        "mixed_call_tail",
        &mixed_bytes,
        0,
        &mixed_relocs,
        Some(vdec_arm64::aapcs64_call_conv("entry_cc", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift mixed_call_tail");
    let mut mixed_cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "mixedCallTail",
        "Test.Atoms",
        "mixed_call_tailAtom",
        1,
        "Test.MixedCallTailV4",
    );
    mixed_cfg.emit_with = true;
    mixed_cfg.no_tpidr = true;
    let mixed_lean = emit_arm64_v4_atom_bridge(&mixed_lifted, &mixed_cfg)
        .single
        .expect("single-file mixed call+tail");
    assert!(
        mixed_lean.contains("(hTailTop : ∀ d ∈ mixedCallTail_hints.callees,"),
        "mixed call26+jump26 to same callee with local allocas must emit hTailTop:\n{mixed_lean}"
    );
    assert!(
        mixed_lean.contains("(hTailTop := Or.inr (Or.inr hTailTop))"),
        "mixed call26+jump26 must pass hTailTop"
    );

    // 5. Leaf atom with local allocas (`callees.is_empty()`) discharges `hTailTop` automatically
    //    via `(fun _ h => nomatch h)` so dead `.jump26` relocations never break elaboration.
    let leaf_alloca_bytes = words_to_bytes(&[
        0xd100_43ff, // 0x00: sub sp, sp, #16
        0xf900_03e0, // 0x04: str x0, [sp]
        0xf940_03e0, // 0x08: ldr x0, [sp]
        0x9100_43ff, // 0x0c: add sp, sp, #16
        0xd65f_03c0, // 0x10: ret
    ]);
    let leaf_lifted = lift_arm64_v4_atom_bridge(
        "leaf_alloca",
        &leaf_alloca_bytes,
        0,
        &[],
        Some(vdec_arm64::aapcs64_call_conv("entry_cc", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift leaf_alloca");
    let mut leaf_cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "leafAlloca",
        "Test.Atoms",
        "leaf_allocaAtom",
        1,
        "Test.LeafAllocaV4",
    );
    leaf_cfg.emit_with = true;
    leaf_cfg.no_tpidr = true;
    leaf_cfg.has_jump26_reloc = true;
    let leaf_lean = emit_arm64_v4_atom_bridge(&leaf_lifted, &leaf_cfg)
        .single
        .expect("single-file leaf alloca");
    assert!(
        leaf_lean.contains("(hTailTop := Or.inr (Or.inr (fun _ h => nomatch h)))"),
        "leaf atom with local allocas must discharge hTailTop via nomatch:\n{leaf_lean}"
    );
    assert!(!leaf_lean.contains("(hTailTop : ∀"));
}

#[test]
fn arm64_v4_atom_bridge_ind_calls_arity_and_no_tpidr() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{
        Arm64IndirectSigs, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge_with_indirect_sigs,
    };
    use vdec_core::emit_v4::AtomBridgeEmitConfig;
    use vdec_core::ir::Term;

    // 1. Two `BLR` calls with distinct per-offset arities:
    //    0x00: stp x29, x30, [sp, #-0x20]!
    //    0x04: stp x20, x19, [sp, #0x10]
    //    0x08: mov x19, x3        ; save 2nd callback fn ptr
    //    0x0c: mov x20, x4        ; save opaque handle
    //    0x10: mov x8, x5         ; 1st callback fn ptr
    //    0x14: blr x8             ; 3 args (x0, x1, x2) -> 1 ret (x0)
    //    0x18: mov x1, x0
    //    0x1c: mov x0, x20
    //    0x20: blr x19            ; 2 args (x0, x1) -> 0 rets
    //    0x24: mov w0, wzr
    //    0x28: ldp x20, x19, [sp, #0x10]
    //    0x2c: ldp x29, x30, [sp], #0x20
    //    0x30: ret
    let blr_bytes = words_to_bytes(&[
        0xa9be_7bfd, // 0x00: stp x29, x30, [sp, #-0x20]!
        0xa901_4ff4, // 0x04: stp x20, x19, [sp, #0x10]
        0xaa03_03f3, // 0x08: mov x19, x3
        0xaa04_03f4, // 0x0c: mov x20, x4
        0xaa05_03e8, // 0x10: mov x8, x5
        0xd63f_0100, // 0x14: blr x8
        0xaa00_03e1, // 0x18: mov x1, x0
        0xaa14_03e0, // 0x1c: mov x0, x20
        0xd63f_0260, // 0x20: blr x19
        0x2a1f_03e0, // 0x24: mov w0, wzr
        0xa941_4ff4, // 0x28: ldp x20, x19, [sp, #0x10]
        0xa8c2_7bfd, // 0x2c: ldp x29, x30, [sp], #0x20
        0xd65f_03c0, // 0x30: ret
    ]);
    let ind_sigs = Arm64IndirectSigs {
        blr_by_off: BTreeMap::from([(0x14, (3, 1)), (0x20, (2, 0))]),
        ..Arm64IndirectSigs::default()
    };
    let lifted = lift_arm64_v4_atom_bridge_with_indirect_sigs(
        "ind_caller",
        &blr_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("ind_entry", 6, 1, 0, 0, false)),
        &CallConvRegistry::new(),
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        ind_sigs,
        &V4LiftConfig::default(),
    )
    .expect("lift ind_caller");

    assert!(
        lifted.l1_fn.blocks[0]
            .stmts
            .iter()
            .all(|s| !matches!(s.op, Op::Undef(_))),
        "custom indirect_sigs arities must avoid Op::Undef"
    );
    assert_eq!(lifted.ind_call_sites.len(), 2);
    assert_eq!(lifted.ind_call_sites[0].offset, 0x14);
    assert!(!lifted.ind_call_sites[0].is_tail);
    assert_eq!(lifted.ind_call_sites[1].offset, 0x20);
    assert!(!lifted.ind_call_sites[1].is_tail);
    assert_ne!(
        lifted.ind_call_sites[0].cc_id,
        lifted.ind_call_sites[1].cc_id
    );

    let call_inds: Vec<(usize, usize)> = lifted.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match &s.op {
            Op::CallInd { args, .. } => Some((args.len(), s.dsts.len())),
            _ => None,
        })
        .collect();
    assert_eq!(call_inds, vec![(3, 1), (2, 0)]);

    // Default (Tpidr) emission with `indCalls` + `hIndCalls`.
    let tpidr_cfg = AtomBridgeEmitConfig {
        namespace: "Test.IndV4".to_string(),
        fn_ident: "indCaller".to_string(),
        atom_import: "Test.Atoms".to_string(),
        atom_expr: "ind_callerAtom".to_string(),
        max_callee_stack: 64,
        ..AtomBridgeEmitConfig::default()
    };
    let tpidr_lean = emit_arm64_v4_atom_bridge(&lifted, &tpidr_cfg)
        .single
        .expect("single-file Tpidr Lean");
    assert!(tpidr_lean.contains("indCalls := ["));
    assert!(tpidr_lean.contains("{ offset := 0x14, ccId := 1, flavor := .sysv, isTail := false }"));
    assert!(tpidr_lean.contains("{ offset := 0x20, ccId := 2, flavor := .sysv, isTail := false }"));
    assert!(tpidr_lean.contains("(hIndCalls : ∀ (desc : Arm64IndCallDesc)"));
    assert!(tpidr_lean.contains("Arm64AbiLowerSoundTermTpidr"));
    assert!(tpidr_lean.contains("(hIndCalls := hIndCalls)"));
    assert!(!tpidr_lean.contains("checkAtomNoTpidr"));

    // `no_tpidr = true` emission targets `Arm64AbiLowerSoundTermNoTpidr`.
    let no_tpidr_cfg = AtomBridgeEmitConfig {
        no_tpidr: true,
        ..tpidr_cfg
    };
    let no_tpidr_lean = emit_arm64_v4_atom_bridge(&lifted, &no_tpidr_cfg)
        .single
        .expect("single-file NoTpidr Lean");
    assert!(no_tpidr_lean.contains("public theorem indCaller_no_tpidr :"));
    assert!(no_tpidr_lean.contains("checkAtomNoTpidr (ind_callerAtom) indCaller_hints = true"));
    assert!(no_tpidr_lean.contains("public theorem indCaller_atom_no_tpidr_ok :"));
    assert!(no_tpidr_lean.contains("checkArm64AtomNoTpidr (ind_callerAtom) indCaller_ccTable indCaller_hints indCaller_l1 = true"));
    assert!(no_tpidr_lean.contains("Bool.and_eq_true_iff.mpr ⟨indCaller_atom_ok, indCaller_no_tpidr⟩"));
    assert!(no_tpidr_lean.contains("Arm64AbiLowerSoundTermNoTpidr"));
    assert!(no_tpidr_lean.contains("arm64AtomBridge_abiLowerSoundTermNoTpidr"));
    assert!(no_tpidr_lean.contains("Arm64AbiLowerSoundTermNoTpidr.of_refines"));
    assert!(no_tpidr_lean.contains("(hIndCalls := hIndCalls)"));

    // 2. Indirect tail call (`BR x2`) with `tail_br_by_off` 2-arg override from a 3-arg caller.
    let br_bytes = words_to_bytes(&[
        0xd61f_0040, // 0x00: br x2
    ]);
    let tail_ind_sigs = Arm64IndirectSigs {
        tail_br_by_off: BTreeMap::from([(0x00, 2)]),
        ..Arm64IndirectSigs::default()
    };
    let tail_lifted = lift_arm64_v4_atom_bridge_with_indirect_sigs(
        "ind_tail",
        &br_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("ind_tail_entry", 3, 1, 0, 0, false)),
        &CallConvRegistry::new(),
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        tail_ind_sigs,
        &V4LiftConfig::default(),
    )
    .expect("lift ind_tail");
    match &tail_lifted.l1_fn.blocks[0].term {
        Term::TailCallInd { cc, args, .. } => {
            assert_eq!(*cc, 1);
            assert_eq!(args.len(), 2);
        }
        other => panic!("expected Term::TailCallInd, got {other:?}"),
    }
    assert_eq!(tail_lifted.ind_call_sites.len(), 1);
    assert!(tail_lifted.ind_call_sites[0].is_tail);
    assert_eq!(tail_lifted.ind_call_sites[0].cc_id, 1);
    let tail_lean = emit_arm64_v4_atom_bridge(
        &tail_lifted,
        &AtomBridgeEmitConfig {
            fn_ident: "indTail".to_string(),
            atom_expr: "ind_tailAtom".to_string(),
            no_tpidr: true,
            ..AtomBridgeEmitConfig::default()
        },
    )
    .single
    .expect("single-file tail br Lean");
    assert!(tail_lean.contains("{ offset := 0x0, ccId := 1, flavor := .sysv, isTail := true }"));
}

#[test]
fn arm64_v4_atom_bridge_standalone_adrp_and_lo12_data_refs() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge};
    use vdec_core::emit_v4::AtomBridgeEmitConfig;
    use vdec_core::ir::{BinOp, MemW, W};
    use vdec_core::isa::{RelocInfo, RelocKind};

    // 1. Standalone `ADRP x8, tbl+48`, interleaved `MOV w1, #7`, then `LDR x0, [x8, :lo12:(tbl+48)]`.
    let ldr_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0 (reloc .adrpHi21 tbl + 48)
        0x5280_00e1, // 0x04: mov w1, #7
        0xf940_0100, // 0x08: ldr x0, [x8] (reloc .ldst64Lo12 tbl + 48)
        0xd65f_03c0, // 0x0c: ret
    ]);
    let ldr_relocs = vec![
        RelocInfo {
            offset: 0x00,
            sym_name: "ro_table".to_string(),
            addend: 48,
            is_local_atom: false,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x08,
            sym_name: "ro_table".to_string(),
            addend: 48,
            is_local_atom: false,
            kind: RelocKind::PageLoMem,
        },
    ];
    let ldr_lifted = lift_arm64_v4_atom_bridge(
        "standalone_adrp_ldr",
        &ldr_bytes,
        0,
        &ldr_relocs,
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &CallConvRegistry::new(),
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift standalone_adrp_ldr");
    ldr_lifted.l1_fn.check_wf().expect("standalone_adrp_ldr l1 wf");

    // ADRP emits 3 ops (SymAddr, Const 0xfffffffffffff000, And), MOV emits 2 ops (Const, Zext),
    // LDR :lo12: emits 5 ops (SymAddr, Const 0xfff, And, Add, Load).
    let stmts = &ldr_lifted.l1_fn.blocks[0].stmts;
    assert_eq!(stmts.len(), 10);
    assert!(matches!(
        stmts[0].op,
        Op::Pure { op: CorePureOp::SymAddr { sym: 0, addend: 48 }, .. }
    ));
    assert!(matches!(
        stmts[1].op,
        Op::Pure { op: CorePureOp::Const(W::W64, 0xffff_ffff_ffff_f000), .. }
    ));
    assert!(matches!(
        stmts[2].op,
        Op::Pure { op: CorePureOp::Bin(BinOp::And, W::W64), .. }
    ));
    assert!(matches!(
        stmts[5].op,
        Op::Pure { op: CorePureOp::SymAddr { sym: 0, addend: 48 }, .. }
    ));
    assert!(matches!(
        stmts[6].op,
        Op::Pure { op: CorePureOp::Const(W::W64, 0xfff), .. }
    ));
    assert!(matches!(
        stmts[7].op,
        Op::Pure { op: CorePureOp::Bin(BinOp::And, W::W64), .. }
    ));
    assert!(matches!(
        stmts[8].op,
        Op::Pure { op: CorePureOp::Bin(BinOp::Add, W::W64), .. }
    ));
    assert!(matches!(stmts[9].op, Op::Load { w: MemW::W64, .. }));
    assert_eq!(ldr_lifted.data_ref_sites.len(), 2);

    let lean = emit_arm64_v4_atom_bridge(
        &ldr_lifted,
        &AtomBridgeEmitConfig {
            fn_ident: "standaloneAdrpLdr".to_string(),
            atom_expr: "standalone_adrp_ldrAtom".to_string(),
            no_tpidr: true,
            ..AtomBridgeEmitConfig::default()
        },
    )
    .single
    .expect("single-file standalone dataRefs Lean");
    assert!(lean.contains("dataRefs := ["));
    assert!(lean.contains("{ sym := 0, target := .sym \"ro_table\" false, addend := (48), symAddend := (48) },"));
    assert!(lean.contains("(hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ standaloneAdrpLdr_hints.dataRefs →"));
    assert!(lean.contains("(hDataRefs := hDataRefs)"));

    // 2. Standalone `ADRP` + interleaved `NOP` + standalone `ADD :lo12:` + `STR wzr, [x9, :lo12:]`.
    let add_str_bytes = words_to_bytes(&[
        0x9000_0008, // 0x00: adrp x8, #0 (reloc .adrpHi21 sym_a + 16)
        0xd503_201f, // 0x04: nop
        0x9100_0100, // 0x08: add x0, x8, #0 (reloc .addLo12 sym_a + 16)
        0x9000_0009, // 0x0c: adrp x9, #0 (reloc .adrpHi21 sym_b + 0)
        0xb900_013f, // 0x10: str wzr, [x9] (reloc .ldst32Lo12 sym_b + 0)
        0xd65f_03c0, // 0x14: ret
    ]);
    let add_str_relocs = vec![
        RelocInfo {
            offset: 0x00,
            sym_name: "sym_a".to_string(),
            addend: 16,
            is_local_atom: false,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x08,
            sym_name: "sym_a".to_string(),
            addend: 16,
            is_local_atom: false,
            kind: RelocKind::PageLoAdd,
        },
        RelocInfo {
            offset: 0x0c,
            sym_name: "sym_b".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::PageHi,
        },
        RelocInfo {
            offset: 0x10,
            sym_name: "sym_b".to_string(),
            addend: 0,
            is_local_atom: false,
            kind: RelocKind::PageLoMem,
        },
    ];
    let add_str_lifted = lift_arm64_v4_atom_bridge(
        "standalone_add_str",
        &add_str_bytes,
        0,
        &add_str_relocs,
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &CallConvRegistry::new(),
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift standalone_add_str");
    add_str_lifted.l1_fn.check_wf().expect("standalone_add_str l1 wf");
    // 3 (adrp) + 0 (nop) + 4 (addLo12) + 3 (adrp) + 6 (4 ea ops + Const W32 0 + Store W32) = 16
    assert_eq!(add_str_lifted.l1_fn.blocks[0].stmts.len(), 16);
    assert!(matches!(
        add_str_lifted.l1_fn.blocks[0].stmts[14].op,
        Op::Pure { op: CorePureOp::Const(W::W32, 0), .. }
    ));
    assert!(matches!(
        add_str_lifted.l1_fn.blocks[0].stmts[15].op,
        Op::Store { w: MemW::W32, .. }
    ));
}

#[test]
fn arm64_extr_matches_alu_extr_ops_order_and_lsb_zero() {
    use vdec_core::ir::{BinOp, W};

    // 1. `extr x0, x1, x2, #13` (`rn != rm, lsb != 0`) -> `[const 13, lshr(m, c13), const 51, shl(n, c51), or(lo, hi)]`
    // 2. `extr x3, x0, x0, #7`  (`rn == rm, lsb != 0`) -> `[const 7, ror(n, c7)]`
    // 3. `extr x0, x1, x3, #0`  (`lsb == 0`)           -> `[const 0, ror(m, c0)]`
    // 4. `ret`
    let bytes = words_to_bytes(&[
        0x93c2_3420, // extr x0, x1, x2, #13
        0x93c0_1c03, // extr x3, x0, x0, #7
        0x93c3_0020, // extr x0, x1, x3, #0
        0xd65f_03c0, // ret
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "extr_cases",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_3_1", 3, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift extr_cases");

    let ops: Vec<&Op> = lifted.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(ops.len(), 9, "expected 5 + 2 + 2 ops, got {ops:?}");

    // `extr x0, x1, x2, #13`: const 13, lshr(x2, c13), const 51, shl(x1, c51), or(lo, hi)
    assert!(matches!(ops[0], Op::Pure { op: CorePureOp::Const(W::W64, 13), args } if args.is_empty()));
    assert!(matches!(ops[1], Op::Pure { op: CorePureOp::Bin(BinOp::LShr, W::W64), args } if args.len() == 2));
    assert!(matches!(ops[2], Op::Pure { op: CorePureOp::Const(W::W64, 51), args } if args.is_empty()));
    assert!(matches!(ops[3], Op::Pure { op: CorePureOp::Bin(BinOp::Shl, W::W64), args } if args.len() == 2));
    let (lo_v, hi_v) = (lifted.l1_fn.blocks[0].stmts[1].dsts[0].0, lifted.l1_fn.blocks[0].stmts[3].dsts[0].0);
    assert!(
        matches!(ops[4], Op::Pure { op: CorePureOp::Bin(BinOp::Or, W::W64), args } if args == &[lo_v, hi_v]),
        "expected or(lo, hi), got {:?}",
        ops[4]
    );

    // `extr x3, x0, x0, #7`: const 7, ror(x0, c7)
    assert!(matches!(ops[5], Op::Pure { op: CorePureOp::Const(W::W64, 7), args } if args.is_empty()));
    assert!(matches!(ops[6], Op::Pure { op: CorePureOp::Bin(BinOp::RotR, W::W64), args } if args.len() == 2));

    // `extr x0, x1, x3, #0`: const 0, ror(x3, c0)
    let x3_v = lifted.l1_fn.blocks[0].stmts[6].dsts[0].0;
    let c0_v = lifted.l1_fn.blocks[0].stmts[7].dsts[0].0;
    assert!(matches!(ops[7], Op::Pure { op: CorePureOp::Const(W::W64, 0), args } if args.is_empty()));
    assert!(
        matches!(ops[8], Op::Pure { op: CorePureOp::Bin(BinOp::RotR, W::W64), args } if args == &[x3_v, c0_v]),
        "expected ror(m, c0) for lsb==0, got {:?}",
        ops[8]
    );
}

#[test]
fn arm64_mixed_saved_local_stp_ldp_both_orders() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::lift_arm64_v4_atom_bridge;
    use vdec_core::ir::{MemW, W};
    use vdec_core::isa::FrameChunkSpec;

    let cc_reg = CallConvRegistry::new();

    // 1. `(saved/x30, local)` order:
    //    sub sp, sp, #32
    //    stp x30, x0, [sp, #16]
    //    ldp x30, x0, [sp, #16]
    //    add sp, sp, #32
    //    ret
    let bytes_sl = words_to_bytes(&[
        0xd100_83ff, // sub sp, sp, #32
        0xa901_03fe, // stp x30, x0, [sp, #16]
        0xa941_03fe, // ldp x30, x0, [sp, #16]
        0x9100_83ff, // add sp, sp, #32
        0xd65f_03c0, // ret
    ]);
    let lifted_sl = lift_arm64_v4_atom_bridge(
        "mixed_sl",
        &bytes_sl,
        0,
        &[],
        Some(aapcs64_call_conv("cc_1_1", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift mixed (saved, local)");
    assert_eq!(lifted_sl.frame_size, 32);
    assert_eq!(
        lifted_sl.frame_chunks,
        vec![
            FrameChunkSpec::Pad(16),
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 0, size: 8 },
        ]
    );
    assert_eq!(lifted_sl.block_cert1_hints[0].free_slots, vec![-16]);
    let ops_sl: Vec<&Op> = lifted_sl.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(ops_sl.len(), 4, "expected alloca+store+alloca+load, got {ops_sl:?}");
    assert!(matches!(ops_sl[0], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 0 }, .. }));
    assert!(matches!(ops_sl[1], Op::Store { w: MemW::W64, .. }));
    assert!(matches!(ops_sl[2], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 0 }, .. }));
    assert!(matches!(ops_sl[3], Op::Load { w: MemW::W64, .. }));

    // 2. `(local, saved/x30)` order:
    //    sub sp, sp, #32
    //    stp x1, x30, [sp, #16]
    //    ldp x0, x30, [sp, #16]
    //    add sp, sp, #32
    //    ret
    let bytes_ls = words_to_bytes(&[
        0xd100_83ff, // sub sp, sp, #32
        0xa901_7be1, // stp x1, x30, [sp, #16]
        0xa941_7be0, // ldp x0, x30, [sp, #16]
        0x9100_83ff, // add sp, sp, #32
        0xd65f_03c0, // ret
    ]);
    let lifted_ls = lift_arm64_v4_atom_bridge(
        "mixed_ls",
        &bytes_ls,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift mixed (local, saved)");
    assert_eq!(lifted_ls.frame_size, 32);
    assert_eq!(
        lifted_ls.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 24 },
            FrameChunkSpec::Saved,
        ]
    );
    assert_eq!(lifted_ls.block_cert1_hints[0].free_slots, vec![-8]);
    let ops_ls: Vec<&Op> = lifted_ls.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(ops_ls.len(), 4, "expected alloca+store+alloca+load, got {ops_ls:?}");
    assert!(matches!(ops_ls[0], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 16 }, .. }));
    assert!(matches!(ops_ls[1], Op::Store { w: MemW::W64, .. }));
    assert!(matches!(ops_ls[2], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 16 }, .. }));
    assert!(matches!(ops_ls[3], Op::Load { w: MemW::W64, .. }));

    // 3. Callee-saved `x19` paired with `xzr` store and ordinary GPR reload:
    //    sub sp, sp, #16
    //    stp x19, xzr, [sp, #0]
    //    ldp x19, x0, [sp, #0]
    //    add sp, sp, #16
    //    ret
    let bytes_xzr = words_to_bytes(&[
        0xd100_43ff, // sub sp, sp, #16
        0xa900_7ff3, // stp x19, xzr, [sp, #0]
        0xa940_03f3, // ldp x19, x0, [sp, #0]
        0x9100_43ff, // add sp, sp, #16
        0xd65f_03c0, // ret
    ]);
    let lifted_xzr = lift_arm64_v4_atom_bridge(
        "mixed_x19_xzr",
        &bytes_xzr,
        0,
        &[],
        Some(aapcs64_call_conv("cc_0_1", 0, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift mixed (x19, xzr)");
    assert_eq!(lifted_xzr.frame_size, 16);
    assert_eq!(
        lifted_xzr.frame_chunks,
        vec![
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 0, size: 8 },
        ]
    );
    assert_eq!(lifted_xzr.block_cert1_hints[0].free_slots, vec![-16]);
    let ops_xzr: Vec<&Op> = lifted_xzr.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(ops_xzr.len(), 5, "expected alloca+const0+store+alloca+load, got {ops_xzr:?}");
    assert!(matches!(ops_xzr[0], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 0 }, .. }));
    assert!(matches!(ops_xzr[1], Op::Pure { op: CorePureOp::Const(W::W64, 0), .. }));
    assert!(matches!(ops_xzr[2], Op::Store { w: MemW::W64, .. }));
    assert!(matches!(ops_xzr[3], Op::Pure { op: CorePureOp::AllocaAddr { slot: 0, off: 0 }, .. }));
    assert!(matches!(ops_xzr[4], Op::Load { w: MemW::W64, .. }));
}

#[test]
fn arm64_bfm_matches_alu_bfm_ops_order_and_cert1() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge};
    use vdec_core::emit_v4::AtomBridgeEmitConfig;
    use vdec_core::ir::{BinOp, W};

    let cc_reg = CallConvRegistry::new();

    // 1. 32-bit `bfi w0, w1, #4, #8` (BFM W32, rd=w0, rn=w1, immr=28, imms=7, s < r):
    //    `0x331c_1c20`, followed by `ret` (`0xd65f_03c0`).
    //    Must read `rd` (w0) BEFORE `rn` (w1) to match `aluBfmOps` (`insertBits` args `[1, 0]`).
    let bfi32_bytes = words_to_bytes(&[0x331c_1c20, 0xd65f_03c0]);
    let bfi32 = lift_arm64_v4_atom_bridge(
        "bfi_w32",
        &bfi32_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift 32-bit BFI");
    assert!(bfi32.semantic_cert1_checkable);
    let bfi32_ops: Vec<&Op> = bfi32.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    // Trunc x0 (base/dst), Trunc x1 (src), InsertBits [base, src], Zext.
    assert_eq!(bfi32_ops.len(), 4, "expected 4 ops for 32-bit BFI, got {bfi32_ops:?}");
    assert!(matches!(
        bfi32_ops[0],
        Op::Pure { op: CorePureOp::Trunc { src: W::W64, dst: W::W32 }, args }
            if args == &[bfi32.l1_fn.blocks[0].params[0].0]
    ));
    assert!(matches!(
        bfi32_ops[1],
        Op::Pure { op: CorePureOp::Trunc { src: W::W64, dst: W::W32 }, args }
            if args == &[bfi32.l1_fn.blocks[0].params[1].0]
    ));
    assert!(matches!(
        bfi32_ops[2],
        Op::Pure { op: CorePureOp::InsertBits { w: W::W32, lo: 4, width: 8 }, args }
            if args == &[bfi32.l1_fn.blocks[0].stmts[0].dsts[0].0, bfi32.l1_fn.blocks[0].stmts[1].dsts[0].0]
    ));
    assert!(matches!(
        bfi32_ops[3],
        Op::Pure { op: CorePureOp::Zext { src: W::W32, dst: W::W64 }, .. }
    ));

    let ab_cfg = AtomBridgeEmitConfig {
        namespace: "Test.V4".to_string(),
        fn_ident: "bfiW32".to_string(),
        atom_import: "Test.Atoms".to_string(),
        atom_expr: "bfi_w32Atom".to_string(),
        ..AtomBridgeEmitConfig::default()
    };
    let bfi32_lean = emit_arm64_v4_atom_bridge(&bfi32, &ab_cfg)
        .single
        .expect("single-file Lean for bfi_w32");
    assert!(
        bfi32_lean.contains("(.insertBits .w32 4 8) [1, 0]"),
        "expected de Bruijn `[1, 0]` matching `aluBfmOps`, got:\n{bfi32_lean}"
    );

    // 2. 32-bit `bfxil w0, w1, #4, #8` (BFM W32, rd=w0, rn=w1, immr=4, imms=11, s >= r):
    //    `0x3304_2c20`, followed by `ret` (`0xd65f_03c0`).
    let bfxil32_bytes = words_to_bytes(&[0x3304_2c20, 0xd65f_03c0]);
    let bfxil32 = lift_arm64_v4_atom_bridge(
        "bfxil_w32",
        &bfxil32_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift 32-bit BFXIL");
    assert!(bfxil32.semantic_cert1_checkable);
    let bfxil32_ops: Vec<&Op> = bfxil32.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(bfxil32_ops.len(), 6, "expected 6 ops for 32-bit BFXIL, got {bfxil32_ops:?}");
    assert!(matches!(bfxil32_ops[3], Op::Pure { op: CorePureOp::Bin(BinOp::LShr, W::W32), .. }));
    assert!(matches!(
        bfxil32_ops[4],
        Op::Pure { op: CorePureOp::InsertBits { w: W::W32, lo: 0, width: 8 }, args }
            if args == &[bfxil32.l1_fn.blocks[0].stmts[0].dsts[0].0, bfxil32.l1_fn.blocks[0].stmts[3].dsts[0].0]
    ));

    // 3. 64-bit `bfi x0, x1, #8, #16` (BFM W64, rd=x0, rn=x1, immr=56, imms=15, s < r):
    //    `0xb378_3c20`, followed by `ret` (`0xd65f_03c0`).
    let bfi64_bytes = words_to_bytes(&[0xb378_3c20, 0xd65f_03c0]);
    let bfi64 = lift_arm64_v4_atom_bridge(
        "bfi_x64",
        &bfi64_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_1", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift 64-bit BFI");
    assert!(bfi64.semantic_cert1_checkable);
    let bfi64_ops: Vec<&Op> = bfi64.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    assert_eq!(bfi64_ops.len(), 1);
    assert!(matches!(
        bfi64_ops[0],
        Op::Pure { op: CorePureOp::InsertBits { w: W::W64, lo: 8, width: 16 }, args }
            if args == &[bfi64.l1_fn.blocks[0].params[0].0, bfi64.l1_fn.blocks[0].params[1].0]
    ));
}

#[test]
fn arm64_atom_bridge_standalone_adrp_and_ldst128_lo12() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge};
    use vdec_core::emit_v4::AtomBridgeEmitConfig;
    use vdec_core::ir::{BinOp, MemW, W};
    use vdec_core::isa::{RelocInfo, RelocKind};

    let cc_reg = CallConvRegistry::new();

    // Non-adjacent `.adrpHi21` + `.ldst128Lo12` load & store:
    //   0x00: adrp x8, vec_const        (0x9000_0008, reloc vec_const)
    //   0x04: add  x0, x0, #1           (0x9100_0400, intervening ALU op)
    //   0x08: ldr  q0, [x8, :lo12:vec_const] (0x3dc0_0100, reloc vec_const)
    //   0x0c: str  q0, [x8, :lo12:vec_const] (0x3d80_0100, reloc vec_const)
    //   0x10: ret                       (0xd65f_03c0)
    let bytes = words_to_bytes(&[
        0x9000_0008,
        0x9100_0400,
        0x3dc0_0100,
        0x3d80_0100,
        0xd65f_03c0,
    ]);
    let relocs = vec![
        RelocInfo {
            offset: 0x00,
            kind: RelocKind::PageHi,
            sym_name: "vec_const".to_string(),
            addend: 0,
            is_local_atom: true,
        },
        RelocInfo {
            offset: 0x08,
            kind: RelocKind::PageLoMem,
            sym_name: "vec_const".to_string(),
            addend: 0,
            is_local_atom: true,
        },
        RelocInfo {
            offset: 0x0c,
            kind: RelocKind::PageLoMem,
            sym_name: "vec_const".to_string(),
            addend: 0,
            is_local_atom: true,
        },
    ];
    let lifted = lift_arm64_v4_atom_bridge(
        "adrp_ldst128_lo12",
        &bytes,
        0,
        &relocs,
        Some(aapcs64_call_conv("cc_1_1", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig::default(),
    )
    .expect("lift standalone ADRP + LDST128_LO12");

    assert_eq!(lifted.data_ref_sites.len(), 3);
    assert!(
        lifted
            .data_ref_sites
            .iter()
            .all(|s| s.sym == 0 && s.addend == 0)
    );

    let ops: Vec<&Op> = lifted.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    // 3 ops (ADRP: symAddr, const pageMask, and)
    // + 2 ops (ADD x0, x0, #1: const 1, add)
    // + 5 ops (LDR q0 lo12: symAddr, const 0xfff, and, add, load w128)
    // + 5 ops (STR q0 lo12: symAddr, const 0xfff, and, add, store w128)
    assert_eq!(ops.len(), 15, "expected 15 ops, got {ops:?}");
    assert!(matches!(ops[0], Op::Pure { op: CorePureOp::SymAddr { sym: 0, addend: 0 }, .. }));
    assert!(matches!(ops[1], Op::Pure { op: CorePureOp::Const(W::W64, 0xfffffffffffff000), .. }));
    assert!(matches!(ops[2], Op::Pure { op: CorePureOp::Bin(BinOp::And, W::W64), .. }));
    assert!(matches!(ops[5], Op::Pure { op: CorePureOp::SymAddr { sym: 0, addend: 0 }, .. }));
    assert!(matches!(ops[6], Op::Pure { op: CorePureOp::Const(W::W64, 0xfff), .. }));
    assert!(matches!(ops[7], Op::Pure { op: CorePureOp::Bin(BinOp::And, W::W64), .. }));
    assert!(matches!(ops[8], Op::Pure { op: CorePureOp::Bin(BinOp::Add, W::W64), .. }));
    assert!(matches!(ops[9], Op::Load { w: MemW::W128, .. }));
    assert!(matches!(ops[14], Op::Store { w: MemW::W128, .. }));

    let mut target_ref_by_off = BTreeMap::new();
    target_ref_by_off.insert(0x00, ".atom vec_constAtomId 0".to_string());
    target_ref_by_off.insert(0x08, ".atom vec_constAtomId 0".to_string());
    target_ref_by_off.insert(0x0c, ".atom vec_constAtomId 0".to_string());
    let ab_cfg = AtomBridgeEmitConfig {
        namespace: "Test.V4".to_string(),
        fn_ident: "adrpLdst128".to_string(),
        atom_import: "Test.Atoms".to_string(),
        atom_expr: "adrp_ldst128Atom".to_string(),
        target_ref_by_off,
        ..AtomBridgeEmitConfig::default()
    };
    let lean = emit_arm64_v4_atom_bridge(&lifted, &ab_cfg)
        .single
        .expect("single-file AtomBridge Lean");
    assert!(lean.contains("dataRefs := ["));
    assert!(lean.contains("Op.load .w128 0"));
    assert!(lean.contains("Op.store .w128 0 4"));
    assert!(lean.contains("(hDataRefs := hDataRefs)"));
}

#[test]
fn arm64_neon_sha2_pure_islands_dit_and_vartime() {
    use vdec_core::ir::RawTiming;

    // Pure NEON & ARMv8.2 SHA-2/SHA-512 DIT-safe islands:
    //   orr v0.4s, #0x01                  = 0x4f00_1420 (mod-imm RMW)
    //   bic v0.4s, #0x01                  = 0x6f00_1420 (mod-imm RMW)
    //   xtn v0.4h, v1.4s                  = 0x0e61_2820
    //   xtn2 v0.8h, v1.4s                 = 0x4e61_2820 (2-arg RMW)
    //   mla v0.4s, v1.4s, v2.4s           = 0x4ea2_9420 (3-arg RMW)
    //   mls v0.4s, v1.4s, v2.4s           = 0x6ea2_9420 (3-arg RMW)
    //   umaxp v0.4s, v1.4s, v2.4s         = 0x6ea2_a420
    //   sqdmulh v0.8h, v1.8h, v2.8h       = 0x4e62_b420
    //   dup d0, v1.d[1]                   = 0x5e18_0420
    //   smull v0.4s, v1.4h, v2.4h         = 0x0e62_c020
    //   smlal v0.4s, v1.4h, v2.4h         = 0x0e62_8020 (3-arg RMW)
    //   addhn v0.4h, v1.4s, v2.4s         = 0x0ea2_4020
    //   uaddw v0.4s, v1.4s, v2.4h         = 0x2e62_1020
    //   sha256su0 v0.4s, v1.4s            = 0x5e28_2820 (2-arg RMW)
    //   sha256h2 q0, q1, v2.4s            = 0x5e02_5020 (3-arg RMW)
    //   sha256su1 v0.4s, v1.4s, v2.4s     = 0x5e02_6020 (3-arg RMW)
    //   sha512h q0, q1, v2.2d             = 0xce62_8020 (3-arg RMW)
    //   sha512h2 q0, q1, v2.2d            = 0xce62_8420 (3-arg RMW)
    //   sha512su0 v0.2d, v1.2d            = 0xcec0_8020 (2-arg RMW)
    //   sha512su1 v0.2d, v1.2d, v2.2d     = 0xce62_8820 (3-arg RMW)
    //   ret                               = 0xd65f_03c0
    let bytes = words_to_bytes(&[
        0x4f00_1420,
        0x6f00_1420,
        0x0e61_2820,
        0x4e61_2820,
        0x4ea2_9420,
        0x6ea2_9420,
        0x6ea2_a420,
        0x4e62_b420,
        0x5e18_0420,
        0x0e62_c020,
        0x0e62_8020,
        0x0ea2_4020,
        0x2e62_1020,
        0x5e28_2820,
        0x5e02_5020,
        0x5e02_6020,
        0xce62_8020,
        0xce62_8420,
        0xcec0_8020,
        0xce62_8820,
        0xd65f_03c0,
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "neon_sha2_dit",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_v3_v1", 0, 0, 3, 1, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift NEON + SHA-2 DIT-safe islands");

    let stmts = &lifted.l1_fn.blocks[0].stmts;
    assert_eq!(stmts.len(), 20, "expected 20 pure island ops, got {}", stmts.len());
    for (idx, stmt) in stmts.iter().enumerate() {
        match &stmt.op {
            Op::IsaRaw { id, .. } => {
                let spec = lifted
                    .l1_fn
                    .raw_table
                    .iter()
                    .find(|s| s.id == *id)
                    .unwrap_or_else(|| panic!("op #{idx}: raw_id {id:#x} missing from raw_table"));
                assert_eq!(
                    spec.timing,
                    RawTiming::DitSafe,
                    "op #{idx} ({}) expected DitSafe, got {:?}",
                    spec.name,
                    spec.timing
                );
            }
            other => panic!("op #{idx} expected Op::IsaRaw, got {other:?}"),
        }
    }
    // Check RMW arities for mod-imm ORR/BIC, XTN2, MLA, SMLAL, SHA256*, SHA512*.
    assert!(matches!(&stmts[0].op, Op::IsaRaw { args, .. } if args.len() == 1));
    assert!(matches!(&stmts[3].op, Op::IsaRaw { args, .. } if args.len() == 2));
    assert!(matches!(&stmts[4].op, Op::IsaRaw { args, .. } if args.len() == 3));
    assert!(matches!(&stmts[10].op, Op::IsaRaw { args, .. } if args.len() == 3));
    assert!(matches!(&stmts[13].op, Op::IsaRaw { args, .. } if args.len() == 2));
    assert!(matches!(&stmts[14].op, Op::IsaRaw { args, .. } if args.len() == 3));
    assert!(matches!(&stmts[16].op, Op::IsaRaw { args, .. } if args.len() == 3));
    assert!(matches!(&stmts[18].op, Op::IsaRaw { args, .. } if args.len() == 2));

    // Vector FP `fneg v0.2d, v1.2d` (0x6ee0_f820) must be tagged `RawTiming::VarTime`.
    let fneg_bytes = words_to_bytes(&[0x6ee0_f820, 0xd65f_03c0]);
    let fneg_lifted = lift_arm64_v4(
        "neon_fneg_vt",
        &fneg_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_v2_v1", 0, 0, 2, 1, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift vector FNEG in erased mode");
    let fneg_stmts = &fneg_lifted.l1_fn.blocks[0].stmts;
    assert_eq!(fneg_stmts.len(), 1);
    let Op::IsaRaw { id: fneg_id, .. } = fneg_stmts[0].op else {
        panic!("expected Op::IsaRaw for FNEG, got {:?}", fneg_stmts[0].op);
    };
    let fneg_spec = fneg_lifted
        .l1_fn
        .raw_table
        .iter()
        .find(|s| s.id == fneg_id)
        .expect("FNEG raw_id in raw_table");
    assert_eq!(fneg_spec.timing, RawTiming::VarTime);
}

#[test]
fn arm64_neon_simd_struct_mem_lifting() {
    use vdec_core::ir::{MemW, RawTiming};

    // AdvSIMD structure memory instructions:
    //   ld1r {v0.4s}, [x0]                          = 0x4d40_c800
    //   ld1r {v1.2d}, [x0], #8                      = 0x4ddf_cc01
    //   ld1  {v0.s}[2], [x0]                        = 0x4d40_8000
    //   st1  {v0.s}[2], [x0]                        = 0x4d00_8000
    //   st1  {v0.h}[3], [x0], #2                    = 0x0d9f_5800 (st1SinglePost)
    //   ld1  {v0.16b, v1.16b, v2.16b}, [x0], #48    = 0x4cdf_6000
    //   st1  {v0.8b, v1.8b}, [x0]                   = 0x0c00_a000
    //   ld2  {v0.8h, v1.8h}, [x0]                   = 0x4c40_8400
    //   ld3  {v0.4s, v1.4s, v2.4s}, [x0], #48       = 0x4cdf_4800
    //   st2  {v0.2d, v1.2d}, [x0]                   = 0x4c00_8c00
    //   st4  {v0.16b, v1.16b, v2.16b, v3.16b}, [x0], #64 = 0x4c9f_0000
    //   ret                                         = 0xd65f_03c0
    let bytes = words_to_bytes(&[
        0x4d40_c800,
        0x4ddf_cc01,
        0x4d40_8000,
        0x4d00_8000,
        0x0d9f_5800,
        0x4cdf_6000,
        0x0c00_a000,
        0x4c40_8400,
        0x4cdf_4800,
        0x4c00_8c00,
        0x4c9f_0000,
        0xd65f_03c0,
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "neon_struct_mem",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_1g_4v_1g", 1, 1, 4, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift AdvSIMD structure memory ops");

    let ops: Vec<&Op> = lifted.l1_fn.blocks[0].stmts.iter().map(|s| &s.op).collect();
    // Verify load/store widths and DitSafe raw helpers across all 5 families.
    assert!(ops.iter().any(|op| matches!(op, Op::Load { w: MemW::W32, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Load { w: MemW::W64, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Load { w: MemW::W128, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Store { w: MemW::W16, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Store { w: MemW::W32, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Store { w: MemW::W64, .. })));
    assert!(ops.iter().any(|op| matches!(op, Op::Store { w: MemW::W128, .. })));
    for op in &ops {
        if let Op::IsaRaw { id, .. } = op {
            let spec = lifted
                .l1_fn
                .raw_table
                .iter()
                .find(|s| s.id == *id)
                .unwrap_or_else(|| panic!("raw_id {id:#x} missing from raw_table"));
            assert_eq!(spec.timing, RawTiming::DitSafe);
        }
    }
    // Verify deinterleave (0xb00..=0xb7f) and interleave (0xb80..=0xbff) raw IDs emitted.
    assert!(ops.iter().any(|op| matches!(op, Op::IsaRaw { id, .. } if (0xb00..=0xb7f).contains(id))));
    assert!(ops.iter().any(|op| matches!(op, Op::IsaRaw { id, .. } if (0xb80..=0xbff).contains(id))));
    // Verify replicate (0x130..=0x137), lane insert (0xa00..=0xa3f), and lane extract (0xa40..=0xa7f).
    assert!(ops.iter().any(|op| matches!(op, Op::IsaRaw { id, .. } if (0x130..=0x137).contains(id))));
    assert!(ops.iter().any(|op| matches!(op, Op::IsaRaw { id, .. } if (0xa00..=0xa3f).contains(id))));
    assert!(ops.iter().any(|op| matches!(op, Op::IsaRaw { id, .. } if (0xa40..=0xa7f).contains(id))));
}

#[test]
fn arm64_scalar_fp64_lifting_and_fcmp_nzcv() {
    use vdec_arm64::lift_arm64_v4_atom_bridge;
    use vdec_arm64::raw_islands::{
        RAW_ID_FADD_F64, RAW_ID_FCMP_F64_BASE, RAW_ID_FCVT_INT_F64_BASE,
        RAW_ID_FCVTZ_FIXED_F64_BASE, RAW_ID_FMUL_F64, RAW_ID_FNEG_F64,
        RAW_ID_FP_FIXED_TO_F64_BASE, RAW_ID_FRINT_F64_BASE, RAW_ID_FSUB_F64,
        RAW_ID_SCVTF_F64_S32, RAW_ID_SCVTF_F64_S64, RAW_ID_UCVTF_F64_U64,
    };
    use vdec_core::ir::{RawTiming, Ty};

    let bytes = words_to_bytes(&[
        0x1e62_0000, // scvtf d0, w0
        0x9e62_0021, // scvtf d1, x1
        0x9e63_0024, // ucvtf d4, x1
        0x9e42_f802, // scvtf d2, x0, #2 (scale = 62)
        0x1e42_f823, // scvtf d3, w1, #2 (scale = 62)
        0x1e61_2800, // fadd d0, d0, d1
        0x1e62_3800, // fsub d0, d0, d2
        0x1e63_0800, // fmul d0, d0, d3
        0x1e61_4000, // fneg d0, d0
        0x1e64_4000, // frintn d0, d0
        0x1e64_c000, // frintp d0, d0
        0x1e65_4000, // frintm d0, d0
        0x1e65_c000, // frintz d0, d0
        0x1e66_4000, // frinta d0, d0
        0x1e67_4000, // frintx d0, d0
        0x1e67_c000, // frinti d0, d0
        0x1e70_0000, // fcvtms w0, d0
        0x9e70_0001, // fcvtms x1, d0
        0x1e78_0002, // fcvtzs w2, d0
        0x9e78_0003, // fcvtzs x3, d0
        0x9e58_f804, // fcvtzs x4, d0, #2 (scale = 62)
        0x1e61_2010, // fcmpe d0, d1
        0x1e60_2008, // fcmp d0, #0.0
        0x1e60_2018, // fcmpe d0, #0.0
        0x1e61_2000, // fcmp d0, d1
        0x5400_006b, // b.lt +12 -> offset 0x70
        0xaa01_03e0, // mov x0, x1
        0xd65f_03c0, // ret
        0xaa03_03e0, // mov x0, x3
        0xd65f_03c0, // ret
    ]);

    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "scalar_fp64_all",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2g_1g", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift scalar f64 pipeline");
    lifted.l1_fn.check_wf().expect("l1 check_wf");
    lifted.l2_fn.check_wf().expect("l2 check_wf");
    // Every scalar FP64 op is VarTime -> NOT CT-admissible in traced mode.
    assert!(!analyze_leak_events(&lifted.l2_fn).ct_admissible());

    let raw_ids: Vec<u32> = lifted.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::IsaRaw { id, .. } => Some(id),
            _ => None,
        })
        .collect();
    for expected in [
        RAW_ID_SCVTF_F64_S32,
        RAW_ID_SCVTF_F64_S64,
        RAW_ID_UCVTF_F64_U64,
        RAW_ID_FP_FIXED_TO_F64_BASE | (1 << 7) | 62, // scvtf d2, x0, #2
        RAW_ID_FP_FIXED_TO_F64_BASE | 62,            // scvtf d3, w1, #2
        RAW_ID_FADD_F64,
        RAW_ID_FSUB_F64,
        RAW_ID_FMUL_F64,
        RAW_ID_FNEG_F64,
        RAW_ID_FRINT_F64_BASE | 0, // frintn
        RAW_ID_FRINT_F64_BASE | 1, // frintp
        RAW_ID_FRINT_F64_BASE | 2, // frintm
        RAW_ID_FRINT_F64_BASE | 3, // frintz
        RAW_ID_FRINT_F64_BASE | 4, // frinta
        RAW_ID_FRINT_F64_BASE | 6, // frintx
        RAW_ID_FRINT_F64_BASE | 7, // frinti
        RAW_ID_FCVT_INT_F64_BASE | 2,            // fcvtms w, d
        RAW_ID_FCVT_INT_F64_BASE | (1 << 3) | 2, // fcvtms x, d
        RAW_ID_FCVT_INT_F64_BASE | 3,            // fcvtzs w, d
        RAW_ID_FCVT_INT_F64_BASE | (1 << 3) | 3, // fcvtzs x, d
        RAW_ID_FCVTZ_FIXED_F64_BASE | (1 << 7) | 62, // fcvtzs x, d, #2
        RAW_ID_FCMP_F64_BASE | 0, // fcmp d0, d1
        RAW_ID_FCMP_F64_BASE | 1, // fcmpe d0, d1
        RAW_ID_FCMP_F64_BASE | 2, // fcmp d0, #0.0
        RAW_ID_FCMP_F64_BASE | 3, // fcmpe d0, #0.0
    ] {
        assert!(
            raw_ids.contains(&expected),
            "missing scalar FP64 RawId 0x{expected:x} in {raw_ids:x?}"
        );
        let spec = lifted
            .l1_fn
            .raw_table
            .iter()
            .find(|s| s.id == expected)
            .unwrap_or_else(|| panic!("RawId 0x{expected:x} missing from raw_table"));
        assert_eq!(spec.timing, RawTiming::VarTime);
    }

    // Verify `fcmp` outputs 4 Bool NZCV flags and `b.lt` lowers to `CondBr`.
    let fcmp_spec = lifted
        .l1_fn
        .raw_table
        .iter()
        .find(|s| s.id == RAW_ID_FCMP_F64_BASE)
        .expect("fcmp spec");
    assert_eq!(fcmp_spec.ret_tys, vec![Ty::Bool, Ty::Bool, Ty::Bool, Ty::Bool]);
    assert!(matches!(lifted.l1_fn.blocks[0].term, Term::CondBr { .. }));

    // AtomBridge direct emission also lifts the FP64 kernel cleanly.
    let bridge = lift_arm64_v4_atom_bridge(
        "scalar_fp64_all",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2g_1g", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        std::collections::BTreeMap::new(),
        0,
        std::collections::BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift scalar f64 atom bridge");
    bridge.l1_fn.check_wf().expect("bridge l1 check_wf");
    bridge.l2_fn.check_wf().expect("bridge l2 check_wf");
}

#[test]
fn arm64_scalar_fp_f32_f64_full_coverage_and_fcsel_fccmp() {
    use vdec_arm64::lift_arm64_v4_atom_bridge;
    use vdec_arm64::raw_islands::{
        RAW_ID_FABD_F32, RAW_ID_FABD_F64, RAW_ID_FABS_F32, RAW_ID_FABS_F64, RAW_ID_FCCMP_BASE,
        RAW_ID_FCMP_F32_BASE, RAW_ID_FCMP_F64_BASE, RAW_ID_FCVT_F32_F64, RAW_ID_FCVT_F64_F32,
        RAW_ID_FCVT_INT_F32_BASE, RAW_ID_FCVTA_BASE, RAW_ID_FCVTZ_FIXED_F32_BASE,
        RAW_ID_FMOV_D1_ZERO, RAW_ID_FMOV_IMM_BASE, RAW_ID_FMOV_ZERO, RAW_ID_FP2_OP_BASE,
        RAW_ID_FP3_OP_BASE, RAW_ID_FP_FIXED_TO_F32_BASE, RAW_ID_FRINT_F32_BASE, RAW_ID_FSQRT_F32,
        RAW_ID_SCVTF_F32_S32, RAW_ID_SCVTF_F32_S64, RAW_ID_SIMD_FP_TO_INT_SCALAR_BASE,
        RAW_ID_SIMD_INT_TO_FP_SCALAR_BASE, RAW_ID_V128_FROM_U32, RAW_ID_V128_FROM_U64,
        RAW_ID_V128_TO_U32, RAW_ID_V128_TO_U64,
    };
    use vdec_core::ir::{CorePureOp, RawTiming, Ty};

    let bytes = words_to_bytes(&[
        // 1. FMOV #imm & FMOV wzr/xzr
        0x1e2e_1000, // fmov s0, #1.0        (0xe70)
        0x1e60_1001, // fmov d1, #2.0        (0xf00)
        0x1e27_03e2, // fmov s2, wzr         (0x127)
        0x9e67_03e3, // fmov d3, xzr         (0x127)
        0x9eaf_03e3, // fmov v3.d[1], xzr    (0x128)
        // 11. SCVTF / UCVTF (F32/F64 & fixed-point)
        0x1e22_0004, // scvtf s4, w0         (0x12e)
        0x9e22_0025, // scvtf s5, x1         (0x12f)
        0x1e02_f006, // scvtf s6, w0, #4     (0x183c)
        // 9, 10, 6. F32 arithmetic, rounding, min/max/fnmul
        0x1e24_2800, // fadd s0, s0, s4      (0x162)
        0x1e25_3800, // fsub s0, s0, s5      (0x163)
        0x1e26_1800, // fdiv s0, s0, s6      (0x161)
        0x1e22_4800, // fmax s0, s0, s2      (0x164)
        0x1e22_5800, // fmin s0, s0, s2      (0x165)
        0x1e22_6800, // fmaxnm s0, s0, s2    (0x166)
        0x1e25_7800, // fminnm s0, s0, s5    (0x167)
        0x1e24_8800, // fnmul s0, s0, s4     (0x168)
        // 5. F32 fused multiply-add
        0x1f04_0800, // fmadd s0, s0, s4, s2  (0x180)
        0x1f05_8800, // fmsub s0, s0, s5, s2  (0x181)
        0x1f24_0800, // fnmadd s0, s0, s4, s2 (0x182)
        0x1f24_8800, // fnmsub s0, s0, s4, s2 (0x183)
        // 7, 9, 11. FABS, FABD, AdvSIMD scalar V->V conv, FSQRT, FRINT* (F32)
        0x1e20_c000, // fabs s0, s0          (0x129)
        0x7ea4_d400, // fabd s0, s0, s4      (0x1ac)
        0x5ea1_b800, // fcvtzs s0, s0        (0x1b4)
        0x5e21_d800, // scvtf s0, s0         (0x1b0)
        0x1e21_c000, // fsqrt s0, s0         (0x12b)
        0x1e24_4000, // frintn s0, s0        (0x1a0)
        0x1e24_c000, // frintp s0, s0        (0x1a1)
        0x1e25_4000, // frintm s0, s0        (0x1a2)
        0x1e25_c000, // frintz s0, s0        (0x1a3)
        0x1e26_4000, // frinta s0, s0        (0x1a4)
        0x1e27_4000, // frintx s0, s0        (0x1a6)
        0x1e27_c000, // frinti s0, s0        (0x1a7)
        // 2, 4, 3. FCMP (F32 reg & zero), FCCMP (F32), FCSEL (F32)
        0x1e20_2008, // fcmp s0, #0.0        (0x1aa)
        0x1e22_2000, // fcmp s0, s2          (0x1a8)
        0x1e24_1400, // fccmp s0, s4, #0, ne (0x2020)
        0x1e22_bc00, // fcsel s0, s0, s2, lt
        // 8, 10, 6, 5, 7, 4, 3. FCVT S->D, F64 max/min/fnmul/fma/fabs/fabd/fccmpe/fcsel/fcvt D->S
        0x1e22_c000, // fcvt d0, s0          (0x12c)
        0x1e61_4800, // fmax d0, d0, d1      (0x174)
        0x1e61_5800, // fmin d0, d0, d1      (0x175)
        0x1e61_6800, // fmaxnm d0, d0, d1    (0x176)
        0x1e63_7800, // fminnm d0, d0, d3    (0x177)
        0x1e61_8800, // fnmul d0, d0, d1     (0x178)
        0x1f41_0c00, // fmadd d0, d0, d1, d3  (0x184)
        0x1f41_8c00, // fmsub d0, d0, d1, d3  (0x185)
        0x1f61_0c00, // fnmadd d0, d0, d1, d3 (0x186)
        0x1f61_8c00, // fnmsub d0, d0, d1, d3 (0x187)
        0x1e60_c000, // fabs d0, d0          (0x12a)
        0x7ee1_d400, // fabd d0, d0, d1      (0x1ad)
        0x7ee1_b800, // fcvtzu d0, d0        (0x1b7)
        0x7e61_d800, // ucvtf d0, d0         (0x1b3)
        0x1e60_2008, // fcmp d0, #0.0        (0x15a)
        0x1e61_a414, // fccmpe d0, d1, #4, ge (0x2354)
        0x1e61_cc00, // fcsel d0, d0, d1, gt
        0x1e62_4000, // fcvt s0, d0          (0x12d)
        // 11. FCVTA*, FCVT{N,P,M,Z}{S,U} (F32), fixed FCVTZS (F32)
        0x1e18_f002, // fcvtzs w2, s0, #4    (0x193c)
        0x1e24_0003, // fcvtas w3, s0        (0x188)
        0x9e65_0004, // fcvtau x4, d0        (0x18f)
        0x5400_006b, // b.lt +12
        0x9e24_0000, // fcvtas x0, s0        (0x18a)
        0xd65f_03c0, // ret
        0x1e38_0000, // fcvtzs w0, s0        (0x193)
        0xd65f_03c0, // ret
    ]);

    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4(
        "scalar_fp_full_f32_f64",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2g_1g", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift full scalar f32/f64 pipeline");
    lifted.l1_fn.check_wf().expect("l1 check_wf");
    lifted.l2_fn.check_wf().expect("l2 check_wf");
    assert!(!analyze_leak_events(&lifted.l2_fn).ct_admissible());

    let all_raw_ids: Vec<u32> = lifted
        .l1_fn
        .blocks
        .iter()
        .flat_map(|b| b.stmts.iter())
        .filter_map(|s| match s.op {
            Op::IsaRaw { id, .. } => Some(id),
            _ => None,
        })
        .collect();
    for expected in [
        RAW_ID_FMOV_IMM_BASE | 0x70,
        RAW_ID_FMOV_IMM_BASE | 0x100,
        RAW_ID_FMOV_ZERO,
        RAW_ID_FMOV_D1_ZERO,
        RAW_ID_SCVTF_F32_S32,
        RAW_ID_SCVTF_F32_S64,
        RAW_ID_FP_FIXED_TO_F32_BASE | 60,
        RAW_ID_FP2_OP_BASE | 1,
        RAW_ID_FP2_OP_BASE | 2,
        RAW_ID_FP2_OP_BASE | 3,
        RAW_ID_FP2_OP_BASE | 4,
        RAW_ID_FP2_OP_BASE | 5,
        RAW_ID_FP2_OP_BASE | 6,
        RAW_ID_FP2_OP_BASE | 7,
        RAW_ID_FP2_OP_BASE | 8,
        RAW_ID_FP2_OP_BASE | 0x14,
        RAW_ID_FP2_OP_BASE | 0x15,
        RAW_ID_FP2_OP_BASE | 0x16,
        RAW_ID_FP2_OP_BASE | 0x17,
        RAW_ID_FP2_OP_BASE | 0x18,
        RAW_ID_FP3_OP_BASE | 0,
        RAW_ID_FP3_OP_BASE | 1,
        RAW_ID_FP3_OP_BASE | 2,
        RAW_ID_FP3_OP_BASE | 3,
        RAW_ID_FP3_OP_BASE | 4,
        RAW_ID_FP3_OP_BASE | 5,
        RAW_ID_FP3_OP_BASE | 6,
        RAW_ID_FP3_OP_BASE | 7,
        RAW_ID_FABS_F32,
        RAW_ID_FABS_F64,
        RAW_ID_FABD_F32,
        RAW_ID_FABD_F64,
        RAW_ID_SIMD_INT_TO_FP_SCALAR_BASE | 0,
        RAW_ID_SIMD_INT_TO_FP_SCALAR_BASE | 3,
        RAW_ID_SIMD_FP_TO_INT_SCALAR_BASE | 0,
        RAW_ID_SIMD_FP_TO_INT_SCALAR_BASE | 3,
        RAW_ID_FSQRT_F32,
        RAW_ID_FRINT_F32_BASE | 0,
        RAW_ID_FRINT_F32_BASE | 1,
        RAW_ID_FRINT_F32_BASE | 2,
        RAW_ID_FRINT_F32_BASE | 3,
        RAW_ID_FRINT_F32_BASE | 4,
        RAW_ID_FRINT_F32_BASE | 6,
        RAW_ID_FRINT_F32_BASE | 7,
        RAW_ID_FCMP_F32_BASE | 0,
        RAW_ID_FCMP_F32_BASE | 2,
        RAW_ID_FCMP_F64_BASE | 2,
        RAW_ID_FCCMP_BASE | (1 << 5),
        RAW_ID_FCCMP_BASE | (1 << 9) | (0xa << 5) | (1 << 4) | 4,
        RAW_ID_FCVT_F64_F32,
        RAW_ID_FCVT_F32_F64,
        RAW_ID_FCVTZ_FIXED_F32_BASE | 60,
        RAW_ID_FCVTA_BASE | 0,
        RAW_ID_FCVTA_BASE | 2,
        RAW_ID_FCVTA_BASE | 7,
        RAW_ID_FCVT_INT_F32_BASE | 3,
    ] {
        assert!(
            all_raw_ids.contains(&expected),
            "missing scalar FP RawId 0x{expected:x} in {all_raw_ids:x?}"
        );
        let spec = lifted
            .l1_fn
            .raw_table
            .iter()
            .find(|s| s.id == expected)
            .unwrap_or_else(|| panic!("RawId 0x{expected:x} missing from raw_table"));
        assert_eq!(spec.timing, RawTiming::VarTime);
    }

    // Verify FCSEL lowered to Select(V128) + zero-upper bitcast pair for both F32 and F64.
    assert!(all_raw_ids.contains(&RAW_ID_V128_TO_U32));
    assert!(all_raw_ids.contains(&RAW_ID_V128_FROM_U32));
    assert!(all_raw_ids.contains(&RAW_ID_V128_TO_U64));
    assert!(all_raw_ids.contains(&RAW_ID_V128_FROM_U64));
    let fcsel_selects = lifted.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter(|s| matches!(s.op, Op::Pure { op: CorePureOp::Select(Ty::V128), .. }))
        .count();
    assert_eq!(fcsel_selects, 2);

    // AtomBridge lifting also succeeds cleanly.
    let bridge = lift_arm64_v4_atom_bridge(
        "scalar_fp_full_f32_f64",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2g_1g", 2, 1, 0, 0, false)),
        &cc_reg,
        None,
        std::collections::BTreeMap::new(),
        0,
        std::collections::BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift full scalar f32/f64 atom bridge");
    bridge.l1_fn.check_wf().expect("bridge l1 check_wf");
    bridge.l2_fn.check_wf().expect("bridge l2 check_wf");
}

#[test]
fn arm64_fcsel_traced_fails_closed_and_erased_cert1_checkable() {
    use vdec_arm64::Arm64Frontend;
    use vdec_core::isa::IsaFrontend;

    let cc_reg = CallConvRegistry::new();
    for (name, fcsel_word) in [
        ("fcsel_f32_only", 0x1e21_0c00u32), // fcsel s0, s0, s1, eq
        ("fcsel_f64_only", 0x1e61_1c00u32), // fcsel d0, d0, d1, ne
    ] {
        let bytes = words_to_bytes(&[
            0xeb01_001f, // cmp x0, x1
            fcsel_word,  // fcsel s0/d0, s0/d0, s1/d1, eq/ne
            0xd65f_03c0, // ret
        ]);
        let cc = aapcs64_call_conv("cc_2g_2v_1v", 2, 0, 2, 1, false);

        // Under LeakModel::Traced, FCSEL fails closed during lowering.
        let traced_res = lift_arm64_v4(
            name,
            &bytes,
            0,
            &[],
            Some(cc.clone()),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: LeakModel::Traced,
                ..V4LiftConfig::default()
            },
        );
        assert!(
            traced_res.is_err(),
            "{name} must fail closed under LeakModel::Traced"
        );

        // Under LeakModel::Erased, FCSEL lifts cleanly and is semantic Cert 1 checkable,
        // while is_semantic_cert1_checkable(..., LeakModel::Traced) still rejects it.
        let erased = lift_arm64_v4(
            name,
            &bytes,
            0,
            &[],
            Some(cc.clone()),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: LeakModel::Erased,
                ..V4LiftConfig::default()
            },
        )
        .expect("FCSEL lifts cleanly under LeakModel::Erased");
        erased.l1_fn.check_wf().expect("l1 check_wf");
        erased.l2_fn.check_wf().expect("l2 check_wf");
        assert!(erased.semantic_cert1_checkable);
        assert!(!Arm64Frontend::new().is_semantic_cert1_checkable(
            &erased.mach_cfg,
            &cc,
            &erased.l1_fn,
            LeakModel::Traced,
        ));
    }
}

#[test]
fn arm64_v4_atom_bridge_preindex_str_d64_prologue_and_preserve_d_regs() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::raw_islands::{RAW_ID_FMOV_S_S, RAW_ID_PRESERVE_LOW64};
    use vdec_arm64::{
        arm64_v4_atom_bridge_emit_config, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge,
    };
    use vdec_core::isa::{FrameChunkSpec, RelocInfo, RelocKind};

    // Pre-index FP callee-save prologue (`str d8, [sp, #-0x30]!`), `fmov s8, s0`,
    // branch into a call block with caller-live `d8` across `bl helper`, then
    // `fmov s0, s8` and post-index epilogue (`ldr d8, [sp], #0x30; ret`).
    let bytes = words_to_bytes(&[
        0xfc1d_0fe8, // +0x00: str d8, [sp, #-0x30]!
        0xa901_7bfd, // +0x04: stp x29, x30, [sp, #0x10]
        0xa902_4ff4, // +0x08: stp x20, x19, [sp, #0x20]
        0x9100_43fd, // +0x0c: add x29, sp, #0x10
        0x1e20_4008, // +0x10: fmov s8, s0
        0xb400_0080, // +0x14: cbz x0, +0x10 (-> +0x24)
        0x9400_0000, // +0x18: bl helper (reloc)
        0x1e20_4100, // +0x1c: fmov s0, s8
        0x1400_0002, // +0x20: b +0x08 (-> +0x28)
        0x1e20_4100, // +0x24: fmov s0, s8
        0xa942_4ff4, // +0x28: ldp x20, x19, [sp, #0x20]
        0xa941_7bfd, // +0x2c: ldp x29, x30, [sp, #0x10]
        0xfc43_07e8, // +0x30: ldr d8, [sp], #0x30
        0xd65f_03c0, // +0x34: ret
    ]);

    let mut cc_reg = CallConvRegistry::new();
    cc_reg.register(
        "helper",
        vdec_core::call_conv::InferredCallConv {
            cc: aapcs64_call_conv("helper_cc", 1, 1, 0, 0, false),
            source: vdec_core::call_conv::CallConvSource::Explicit,
            is_noreturn: false,
        },
    );
    let relocs = vec![RelocInfo {
        offset: 0x18,
        sym_name: "helper".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let entry_cc = aapcs64_call_conv("entry_cc", 1, 1, 1, 1, false);
    let lifted = lift_arm64_v4_atom_bridge(
        "fp_preindex_str_d8",
        &bytes,
        0,
        &relocs,
        Some(entry_cc),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift pre-index str d8 atom bridge");
    lifted.l1_fn.check_wf().expect("l1 check_wf");
    lifted.l2_fn.check_wf().expect("l2 check_wf");

    assert_eq!(lifted.frame_size, 48);
    assert_eq!(
        lifted.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 0 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Pad(8),
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ],
        "str d8, [sp, #-0x30]! must be classified as .saved (not a non-empty .localAlloca)"
    );

    // Every block must be free of Op::Undef, `fmov s*, s*` must emit 0x116, and the call block
    // must emit 0x118 (`preserveLow64`) for caller-live d8.
    let mut saw_fmov_s = false;
    let mut saw_preserve_low64 = false;
    for blk in &lifted.l1_fn.blocks {
        for stmt in &blk.stmts {
            assert!(
                !matches!(stmt.op, Op::Undef(_)),
                "unexpected Op::Undef in block {}",
                blk.id
            );
            if let Op::IsaRaw { id, .. } = stmt.op {
                if id == RAW_ID_FMOV_S_S {
                    saw_fmov_s = true;
                }
                if id == RAW_ID_PRESERVE_LOW64 {
                    saw_preserve_low64 = true;
                }
            }
        }
    }
    assert!(saw_fmov_s, "expected fmov s*, s* to lower to raw 0x116");
    assert!(
        saw_preserve_low64,
        "expected caller-live d8 across BL to emit raw 0x118"
    );

    let cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "fpPreindexStrD8",
        "Test.Atoms",
        "fp_preindex_str_d8Atom",
        1,
        "Test.FpPreindexStrD8V4",
    );
    let emitted = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("emit atom bridge");
    assert!(
        emitted.contains("d64Spills := [(Arm64Loc.v8, (-48))]"),
        "missing d64Spills hint for v8 at -48"
    );
    assert!(
        emitted.contains("preserveDRegs := [8]"),
        "missing preserveDRegs := [8] on callee desc"
    );
    // Blocks carrying `v8` in `d64Spills` must omit `Arm64Loc.v8` from `saved`.
    for line in emitted.lines() {
        if line.contains("d64Spills := [(Arm64Loc.v8, (-48))]") {
            assert!(
                !line.contains("(Arm64Loc.v8, ."),
                "saved map must omit v8 when v8 is in d64Spills: {line}"
            );
        }
    }
}

#[test]
fn arm64_v4_atom_bridge_preindex_stp_d64_and_offset_str_d64_spills() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{
        arm64_v4_atom_bridge_emit_config, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge,
    };
    use vdec_core::isa::FrameChunkSpec;

    // Case A: Pre-index `stp d9, d8, [sp, #-0x70]!` + offset `str d10, [sp, #0x40]` +
    // local stack access at `[sp, #0x10]` + GPR callee saves at `0x50..0x70`.
    let preindex_stp_bytes = words_to_bytes(&[
        0x6db9_23e9, // +0x00: stp d9, d8, [sp, #-0x70]!
        0xfd00_23ea, // +0x04: str d10, [sp, #0x40]
        0xa905_7bfd, // +0x08: stp x29, x30, [sp, #0x50]
        0xa906_4ff4, // +0x0c: stp x20, x19, [sp, #0x60]
        0xf900_0be0, // +0x10: str x0, [sp, #0x10] (local alloca)
        0xb400_0040, // +0x14: cbz x0, +0x08 (-> +0x1c)
        0xf940_0be0, // +0x18: ldr x0, [sp, #0x10]
        0xa946_4ff4, // +0x1c: ldp x20, x19, [sp, #0x60]
        0xa945_7bfd, // +0x20: ldp x29, x30, [sp, #0x50]
        0xfd40_23ea, // +0x24: ldr d10, [sp, #0x40]
        0x6cc7_23e9, // +0x28: ldp d9, d8, [sp], #0x70
        0xd65f_03c0, // +0x2c: ret
    ]);

    let cc_reg = CallConvRegistry::new();
    let entry_cc = aapcs64_call_conv("entry_cc", 1, 1, 0, 0, false);
    let lifted_a = lift_arm64_v4_atom_bridge(
        "fp_preindex_stp_and_offset_str",
        &preindex_stp_bytes,
        0,
        &[],
        Some(entry_cc.clone()),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift pre-index stp d9,d8 + offset str d10");
    lifted_a.l1_fn.check_wf().expect("lifted_a l1 wf");
    lifted_a.l2_fn.check_wf().expect("lifted_a l2 wf");

    assert_eq!(lifted_a.frame_size, 112);
    // Slots: [-112,-96) = d9,d8 (.saved x2), [-96,-48) = localAlloca(48),
    // [-48,-40) = d10 (.saved), [-40,-32) = pad(8), [-32,0) = x29,x30,x20,x19 (.saved x4).
    assert_eq!(
        lifted_a.frame_chunks,
        vec![
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::LocalAlloca { slot: 0, size: 48 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Pad(8),
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ]
    );
    let cfg_a = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "fpPreindexStp",
        "Test.Atoms",
        "fp_preindex_stpAtom",
        1,
        "Test.FpPreindexStpV4",
    );
    let emitted_a = emit_arm64_v4_atom_bridge(&lifted_a, &cfg_a)
        .single
        .expect("emit preindex stp");
    assert!(
        emitted_a.contains(
            "d64Spills := [(Arm64Loc.v8, (-104)), (Arm64Loc.v9, (-112)), (Arm64Loc.v10, (-48))]"
        ),
        "expected v8/v9/v10 in d64Spills"
    );

    // Case B: `sub sp, sp, #0x70` + offset `str d8, [sp, #0x40]` + `stp x29, x30, [sp, #0x48]`.
    // Verifies `str d8, [sp, #0x40]` is classified as `.saved` rather than `.localAlloca`.
    let offset_str_bytes = words_to_bytes(&[
        0xd101_c3ff, // +0x00: sub sp, sp, #0x70
        0xfd00_23e8, // +0x04: str d8, [sp, #0x40]
        0xa904_fbfd, // +0x08: stp x29, x30, [sp, #0x48]
        0xa906_4ff4, // +0x0c: stp x20, x19, [sp, #0x60]
        0xf900_07e0, // +0x10: str x0, [sp, #0x08] (local alloca)
        0xb400_0040, // +0x14: cbz x0, +0x08 (-> +0x1c)
        0xf940_07e0, // +0x18: ldr x0, [sp, #0x08]
        0xa946_4ff4, // +0x1c: ldp x20, x19, [sp, #0x60]
        0xa944_fbfd, // +0x20: ldp x29, x30, [sp, #0x48]
        0xfd40_23e8, // +0x24: ldr d8, [sp, #0x40]
        0x9101_c3ff, // +0x28: add sp, sp, #0x70
        0xd65f_03c0, // +0x2c: ret
    ]);
    let lifted_b = lift_arm64_v4_atom_bridge(
        "fp_offset_str_d8",
        &offset_str_bytes,
        0,
        &[],
        Some(entry_cc),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift sub sp + offset str d8");
    lifted_b.l1_fn.check_wf().expect("lifted_b l1 wf");
    lifted_b.l2_fn.check_wf().expect("lifted_b l2 wf");

    assert_eq!(lifted_b.frame_size, 112);
    // [0x00, 0x40) is LocalAlloca(64); [0x40, 0x48) is d8 (.saved), NOT part of LocalAlloca!
    assert_eq!(
        lifted_b.frame_chunks,
        vec![
            FrameChunkSpec::LocalAlloca { slot: 0, size: 64 },
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
            FrameChunkSpec::Pad(8),
            FrameChunkSpec::Saved,
            FrameChunkSpec::Saved,
        ]
    );
}

#[test]
fn arm64_v4_atom_bridge_undef_x8_across_ldadd8_relax() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{
        arm64_v4_atom_bridge_emit_config, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge,
    };
    use vdec_core::isa::{RelocInfo, RelocKind};

    // Reproduces call-clobbered `x8` across `bl __aarch64_ldadd8_relax` when `x8` is live at
    // a downstream join block (e.g., enum payload/padding word carried from the fast path while
    // the slow path clobbers `x8` via the outline-atomic call and jumps directly to the join).
    let bytes = words_to_bytes(&[
        0xa9be_4ff4, // +0x00: stp x20, x19, [sp, #-0x20]!
        0xa901_7bfd, // +0x04: stp x29, x30, [sp, #0x10]
        0xaa00_03f3, // +0x08: mov x19, x0
        0xaa01_03e8, // +0x0c: mov x8, x1
        0xb400_00a2, // +0x10: cbz x2, +0x14 (-> +0x24 join, x8 defined)
        0xd280_0020, // +0x14: mov x0, #1
        0xaa13_03e1, // +0x18: mov x1, x19
        0x9400_0000, // +0x1c: bl __aarch64_ldadd8_relax (clobbers x8!)
        0x3700_0060, // +0x20: tbnz w0, #0, +0x0c (-> +0x2c exit)
        // +0x24 (join): x8 is live here (defined on fast path, clobbered on slow path)
        0xf900_0268, // +0x24: str x8, [x19]
        0xaa08_03e0, // +0x28: mov x0, x8
        // +0x2c (exit):
        0xa941_7bfd, // +0x2c: ldp x29, x30, [sp, #0x10]
        0xa942_4ff4, // +0x30: ldp x20, x19, [sp], #0x20
        0xd65f_03c0, // +0x34: ret
    ]);

    let mut cc_reg = CallConvRegistry::new();
    cc_reg.register(
        "__aarch64_ldadd8_relax",
        vdec_core::call_conv::InferredCallConv {
            cc: aapcs64_call_conv("ldadd8_cc", 2, 1, 0, 0, false),
            source: vdec_core::call_conv::CallConvSource::Explicit,
            is_noreturn: false,
        },
    );
    let relocs = vec![RelocInfo {
        offset: 0x1c,
        sym_name: "__aarch64_ldadd8_relax".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let entry_cc = aapcs64_call_conv("entry_cc", 3, 1, 0, 0, false);
    let lifted = lift_arm64_v4_atom_bridge(
        "ldadd8_relax_x8_clobber",
        &bytes,
        0,
        &relocs,
        Some(entry_cc),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift ldadd8_relax x8 clobber");
    lifted.l1_fn.check_wf().expect("l1 check_wf");
    lifted.l2_fn.check_wf().expect("l2 check_wf");

    // Verify all Op::Undef ops appear strictly at block entry (never trailing after a call or
    // branch op), and that the split block seeds `undefLocs := [Arm64Loc.x8]`.
    let mut total_undefs = 0usize;
    for blk in &lifted.l1_fn.blocks {
        let mut seen_non_undef = false;
        for stmt in &blk.stmts {
            if matches!(stmt.op, Op::Undef(_)) {
                assert!(
                    !seen_non_undef,
                    "Op::Undef must only appear at block entry (block {})",
                    blk.id
                );
                total_undefs += 1;
            } else {
                seen_non_undef = true;
            }
        }
    }
    assert!(
        total_undefs >= 1,
        "expected at least one block-entry Op::Undef for clobbered x8"
    );

    let cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "ldadd8RelaxX8Clobber",
        "Test.Atoms",
        "ldadd8_relax_x8_clobberAtom",
        1,
        "Test.Ldadd8RelaxX8ClobberV4",
    );
    let emitted = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("emit atom bridge");
    assert!(
        emitted.contains("undefLocs := [Arm64Loc.x8]"),
        "expected block-entry undefLocs := [Arm64Loc.x8] in Arm64AtomHints"
    );

    // Also test same-block post-kill split: `bl __aarch64_ldadd8_relax` followed immediately
    // in the same basic block by a read of clobbered `x8` (`str x8, [x19]`).
    let same_blk_bytes = words_to_bytes(&[
        0xa9be_4ff4, // +0x00: stp x20, x19, [sp, #-0x20]!
        0xa901_7bfd, // +0x04: stp x29, x30, [sp, #0x10]
        0xaa00_03f3, // +0x08: mov x19, x0
        0xd280_0020, // +0x0c: mov x0, #1
        0xaa13_03e1, // +0x10: mov x1, x19
        0x9400_0000, // +0x14: bl __aarch64_ldadd8_relax (clobbers x8)
        0xf900_0268, // +0x18: str x8, [x19] (reads clobbered x8 right after call)
        0xa941_7bfd, // +0x1c: ldp x29, x30, [sp, #0x10]
        0xa942_4ff4, // +0x20: ldp x20, x19, [sp], #0x20
        0xd65f_03c0, // +0x24: ret
    ]);
    let same_blk_relocs = vec![RelocInfo {
        offset: 0x14,
        sym_name: "__aarch64_ldadd8_relax".to_string(),
        addend: 0,
        is_local_atom: false,
        kind: RelocKind::Generic,
    }];
    let lifted_split = lift_arm64_v4_atom_bridge(
        "ldadd8_relax_x8_same_blk",
        &same_blk_bytes,
        0,
        &same_blk_relocs,
        Some(aapcs64_call_conv("entry_cc2", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift same-block post-kill split for x8 across ldadd8_relax");
    lifted_split.l1_fn.check_wf().expect("split l1 check_wf");
    lifted_split.l2_fn.check_wf().expect("split l2 check_wf");
    assert!(
        lifted_split.l1_fn.blocks.len() >= 2,
        "expected post-kill split after bl __aarch64_ldadd8_relax"
    );
    for blk in &lifted_split.l1_fn.blocks {
        let mut seen_non_undef = false;
        for stmt in &blk.stmts {
            if matches!(stmt.op, Op::Undef(_)) {
                assert!(
                    !seen_non_undef,
                    "Op::Undef must only appear at block entry in split block {}",
                    blk.id
                );
            } else {
                seen_non_undef = true;
            }
        }
    }
    let cfg_split = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "ldadd8RelaxX8SameBlk",
        "Test.Atoms",
        "ldadd8_relax_x8_same_blkAtom",
        1,
        "Test.Ldadd8RelaxX8SameBlkV4",
    );
    let emitted_split = emit_arm64_v4_atom_bridge(&lifted_split, &cfg_split)
        .single
        .expect("emit split atom bridge");
    assert!(
        emitted_split.contains("undefLocs := [Arm64Loc.x8]"),
        "expected block-entry undefLocs := [Arm64Loc.x8] after post-kill split"
    );
}

#[test]
fn arm64_v4_atom_bridge_sp_local_scalar_fp_str_ldr_stp_ldp() {
    use std::collections::{BTreeMap, BTreeSet};
    use vdec_arm64::{
        arm64_v4_atom_bridge_emit_config, emit_arm64_v4_atom_bridge, lift_arm64_v4_atom_bridge,
    };

    // Regression test for SP-relative scalar-FP stack spills/reloads across B8/H16/S32/D64/Q128
    // (including `0xbd00_2be0`: `str s0, [sp, #0x28]`) under `v4_atom_bridge = true`.
    let bytes = words_to_bytes(&[
        0xd101_03ff, // sub sp, sp, #0x40
        0xbd00_2be0, // str s0, [sp, #0x28]
        0xbd40_2be0, // ldr s0, [sp, #0x28]
        0x3d00_83e0, // str b0, [sp, #0x20]
        0x3d40_83e1, // ldr b1, [sp, #0x20]
        0x7d00_47e0, // str h0, [sp, #0x22]
        0x7d40_47e1, // ldr h1, [sp, #0x22]
        0xfd00_1be0, // str d0, [sp, #0x30]
        0xfd40_1be1, // ldr d1, [sp, #0x30]
        0x3d80_03e0, // str q0, [sp, #0x00]
        0x3dc0_03e1, // ldr q1, [sp, #0x00]
        0x2d02_07e0, // stp s0, s1, [sp, #0x10]
        0x2d42_07e0, // ldp s0, s1, [sp, #0x10]
        0x6d01_07e0, // stp d0, d1, [sp, #0x10]
        0x6d41_07e0, // ldp d0, d1, [sp, #0x10]
        0x9101_03ff, // add sp, sp, #0x40
        0xd65f_03c0, // ret
    ]);
    let cc_reg = CallConvRegistry::new();
    let lifted = lift_arm64_v4_atom_bridge(
        "sp_scalar_fp_mem",
        &bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_v2_v1", 0, 0, 2, 1, false)),
        &cc_reg,
        None,
        BTreeMap::new(),
        0,
        BTreeSet::new(),
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift SP-relative scalar-FP STR/LDR/STP/LDP");
    lifted.l1_fn.check_wf().expect("l1 check_wf");
    lifted.l2_fn.check_wf().expect("l2 check_wf");

    let cfg = arm64_v4_atom_bridge_emit_config(
        "Test.V4",
        "spScalarFpMem",
        "Test.Atoms",
        "sp_scalar_fp_memAtom",
        1,
        "Test.SpScalarFpMemV4",
    );
    let emitted = emit_arm64_v4_atom_bridge(&lifted, &cfg)
        .single
        .expect("emit atom bridge");
    // `str s0, [sp, #0x28]` lowers to `allocaAddr 0 (40)`, `isaRaw 262`, `store .w32 1 0`.
    assert!(emitted.contains("Op.pure (.allocaAddr 0 (40)) []"), "{emitted}");
    assert!(emitted.contains("Op.isaRaw 262"), "{emitted}");
    assert!(emitted.contains("Op.store .w32 1 0"), "{emitted}");
    // Sibling scalar-FP SP-alloca load (`ldr s0, [sp, #0x28]`) lowers via `load .w32 0` + `isaRaw 258`.
    assert!(emitted.contains("Op.load .w32 0"), "{emitted}");
    assert!(emitted.contains("Op.isaRaw 258 [0]"), "{emitted}");
    // B8/H16/D64 bitcast IDs (`0x100..0x107` = `256..263`) all appear in the emitted L1 IR.
    for rid in 256u32..=263u32 {
        assert!(
            emitted.contains(&format!("Op.isaRaw {rid}")),
            "expected Op.isaRaw {rid} in emitted AtomBridge IR:\n{emitted}"
        );
    }
}
