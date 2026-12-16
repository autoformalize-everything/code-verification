// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` Comprehensive emitter-alignment integration tests for `vdec-arm64` against
//! the landed `ProofLib.Core.V4` and `ProofLib.Arm64.V4` Lean 4 contracts.
//!
//! Covers:
//! 1. ALU & bitfields (`add`, `eor`, `ror`, `ubfx`, `movk`, `rev32`, `clz`, `rbit`)
//! 2. Exploded flags + `SBCS` + branchless `CSEL` under both `.erased` and `.traced`
//! 3. Loads/stores + `OriginMem` mut/immut hint classification
//! 4. Multi-SP-adjust prologue + LL/SC `LDXR`/`STXR` loop + 2-shard balanced Cert 1
//! 5. `FEAT_DIT` pure `Arm64Raw` islands (`.ditSafe`, `.leakInputs`, `.varTime`)
//! 6. `SVC #0` syscall + `MRS TPIDR_EL0` + `UDF` trap
//! 7. 4-block branching diamond + 3-shard recursive balanced `ListForall2.append_zipIdx` tree
//! 8. `CASAL` atomic compare-and-swap (`ordSucc = .acqRel`, `ordFail = .acquire`)
//! 9. Verbatim snapshot consistency check with `ProofLib/Arm64/Testing/V4/EmitterAlignmentTests.lean`

use std::path::PathBuf;
use vdec_arm64::{
    Arm64RawId, aapcs64_call_conv, aapcs64_default, arm64_v4_emit_config, emit_arm64_v4_certs,
    lift_arm64_v4,
};
use vdec_core::call_conv::CallConvRegistry;
use vdec_core::ir::{BinOp, CorePureOp, MemOrder, Op, SyscallId, Term};
use vdec_core::isa::V4LiftConfig;
use vdec_core::leak::{LeakModel, analyze_leak_events};
use vdec_core::origins::OriginKind;

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Extract the declarations inside `namespace ... end ...` from an emitted V4 Lean module
/// (stripping the `open ...` line) so multiple real emitted modules can be verified together
/// inside `ProofLib/Arm64/Testing/V4/EmitterAlignmentTests.lean`.
fn extract_namespace_decls(lean_src: &str, ns: &str) -> String {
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
        out.push_str(line);
        out.push('\n');
    }
    out.trim().to_string()
}

fn lift_all_fixtures() -> (String, Vec<(&'static str, String)>) {
    let cc_reg = CallConvRegistry::new();
    let mut sections: Vec<(&'static str, String)> = Vec::new();

    // 1. ALU & bitfields (default AAPCS64: 2 GPR args -> 1 GPR ret).
    let alu_bytes = words_to_bytes(&[
        0x8b01_0002, // add x2, x0, x1
        0xca01_0042, // eor x2, x2, x1
        0x9ac1_2c42, // ror x2, x2, x1
        0xd344_3c43, // ubfx x3, x2, #4, #12
        0xf2a2_4683, // movk x3, #0x1234, lsl #16
        0xdac0_0863, // rev32 x3, x3
        0xdac0_1060, // clz x0, x3
        0xdac0_0000, // rbit x0, x0
        0x8b03_0000, // add x0, x0, x3
        0xd65f_03c0, // ret
    ]);
    let alu_lifted = lift_arm64_v4(
        "alu_bitfield",
        &alu_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift alu_bitfield");
    let alu_certs = emit_arm64_v4_certs(
        &alu_lifted,
        &arm64_v4_emit_config(
            "AluBitfield",
            "aluBitfield",
            LeakModel::Erased,
            1,
            "AluBitfieldCert1",
        ),
    );
    sections.push((
        "aluBitfield_cert1",
        extract_namespace_decls(alu_certs.cert1_single.as_ref().unwrap(), "AluBitfield"),
    ));
    sections.push((
        "aluBitfield_cert2",
        extract_namespace_decls(&alu_certs.cert2, "AluBitfield"),
    ));

    // 2. Exploded flags + SBCS + branchless CSEL (both `.erased` and `.traced`).
    let sbcs_bytes = words_to_bytes(&[
        0xeb01_0002, // subs x2, x0, x1
        0xfa01_0040, // sbcs x0, x2, x1
        0x9a81_b000, // csel x0, x0, x1, lt
        0xd65f_03c0, // ret
    ]);
    for (lm, ident, ns) in [
        (LeakModel::Erased, "sbcsCselErased", "SbcsCselErased"),
        (LeakModel::Traced, "sbcsCselTraced", "SbcsCselTraced"),
    ] {
        let lifted = lift_arm64_v4(
            ident,
            &sbcs_bytes,
            0,
            &[],
            Some(aapcs64_default()),
            &cc_reg,
            None,
            &V4LiftConfig {
                leak_model: lm,
                ..V4LiftConfig::default()
            },
        )
        .expect("lift sbcs_csel");
        let certs = emit_arm64_v4_certs(
            &lifted,
            &arm64_v4_emit_config(ns, ident, lm, 1, format!("{ns}Cert1")),
        );
        sections.push((
            if lm == LeakModel::Erased {
                "sbcsCselErased_cert1"
            } else {
                "sbcsCselTraced_cert1"
            },
            extract_namespace_decls(certs.cert1_single.as_ref().unwrap(), ns),
        ));
        sections.push((
            if lm == LeakModel::Erased {
                "sbcsCselErased_cert2"
            } else {
                "sbcsCselTraced_cert2"
            },
            extract_namespace_decls(&certs.cert2, ns),
        ));
    }

    // 3. Loads/stores + OriginMem hints (`dst_buf` mutable, `src_buf` immutable).
    let ls_bytes = words_to_bytes(&[
        0xf940_0402, // ldr x2, [x0, #8]
        0xf940_0023, // ldr x3, [x1]
        0x8b03_0042, // add x2, x2, x3
        0xf900_0402, // str x2, [x0, #8]
        0xaa02_03e0, // mov x0, x2
        0xd65f_03c0, // ret
    ]);
    let ls_lifted = lift_arm64_v4(
        "load_store_origins",
        &ls_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            param_names: vec![Some("dst_buf".to_string()), Some("src_buf".to_string())],
            ..V4LiftConfig::default()
        },
    )
    .expect("lift load_store_origins");
    let ls_certs = emit_arm64_v4_certs(
        &ls_lifted,
        &arm64_v4_emit_config(
            "LoadStoreOrigins",
            "loadStoreOrigins",
            LeakModel::Traced,
            1,
            "LoadStoreOriginsCert1",
        ),
    );
    sections.push((
        "loadStoreOrigins_cert1",
        extract_namespace_decls(ls_certs.cert1_single.as_ref().unwrap(), "LoadStoreOrigins"),
    ));
    sections.push((
        "loadStoreOrigins_cert2",
        extract_namespace_decls(&ls_certs.cert2, "LoadStoreOrigins"),
    ));

    // 4. Multi-SP-adjust prologue + LL/SC LDXR/STXR loop (2-shard balanced Cert 1).
    let llsc_bytes = words_to_bytes(&[
        0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
        0xa9bf_53f3, // stp x19, x20, [sp, #-16]!
        0xd100_83ff, // sub sp, sp, #32
        0xc85f_7c02, // ldxr x2, [x0]
        0x9100_0442, // add x2, x2, #1
        0xc803_7c02, // stxr w3, x2, [x0]
        0x35ff_ffa3, // cbnz w3, -0x0c (-> 0x0c)
        0x9100_83ff, // add sp, sp, #32
        0xa8c1_53f3, // ldp x19, x20, [sp], #16
        0xa8c1_7bfd, // ldp x29, x30, [sp], #16
        0xaa02_03e0, // mov x0, x2
        0xd65f_03c0, // ret
    ]);
    let llsc_lifted = lift_arm64_v4(
        "multi_sp_llsc",
        &llsc_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_1_1", 1, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            param_names: vec![Some("counter_ptr".to_string())],
            ..V4LiftConfig::default()
        },
    )
    .expect("lift multi_sp_llsc");
    let llsc_certs = emit_arm64_v4_certs(
        &llsc_lifted,
        &arm64_v4_emit_config(
            "MultiSpLlsc",
            "multiSpLlsc",
            LeakModel::Erased,
            2,
            "MultiSpLlscCert1",
        ),
    );
    let llsc_sharded = llsc_certs.cert1_sharded.as_ref().unwrap();
    sections.push((
        "multiSpLlsc_meta",
        extract_namespace_decls(&llsc_sharded.meta, "MultiSpLlsc"),
    ));
    sections.push((
        "multiSpLlsc_shard0",
        extract_namespace_decls(&llsc_sharded.shards[0], "MultiSpLlsc"),
    ));
    sections.push((
        "multiSpLlsc_shard1",
        extract_namespace_decls(&llsc_sharded.shards[1], "MultiSpLlsc"),
    ));
    sections.push((
        "multiSpLlsc_top",
        extract_namespace_decls(&llsc_sharded.top, "MultiSpLlsc"),
    ));
    sections.push((
        "multiSpLlsc_cert2",
        extract_namespace_decls(&llsc_certs.cert2, "MultiSpLlsc"),
    ));

    // 5a. FEAT_DIT `.ditSafe` pure Arm64Raw islands (`aese`, `aesmc`, `pmull64`, `cnt`).
    let dit_bytes = words_to_bytes(&[
        0x4e28_4820, // aese v0.16b, v1.16b
        0x4e28_6800, // aesmc v0.16b, v0.16b
        0x0ee1_e000, // pmull v0.1q, v0.1d, v1.1d
        0x4e20_5800, // cnt v0.16b, v0.16b
        0xd65f_03c0, // ret
    ]);
    let dit_lifted = lift_arm64_v4(
        "dit_safe_islands",
        &dit_bytes,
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
    .expect("lift dit_safe_islands");
    let dit_certs = emit_arm64_v4_certs(
        &dit_lifted,
        &arm64_v4_emit_config(
            "DitSafeIslands",
            "ditSafeIslands",
            LeakModel::Traced,
            1,
            "DitSafeIslandsCert1",
        ),
    );
    sections.push((
        "ditSafeIslands_cert1",
        extract_namespace_decls(dit_certs.cert1_single.as_ref().unwrap(), "DitSafeIslands"),
    ));
    sections.push((
        "ditSafeIslands_cert2",
        extract_namespace_decls(&dit_certs.cert2, "DitSafeIslands"),
    ));

    // 5b. Non-DIT `.leakInputs` (`sqadd`) & `.varTime` (`fdiv`/`fsqrt`) pure islands.
    let raw_misc_bytes = words_to_bytes(&[
        0x4e21_0c00, // sqadd v0.16b, v0.16b, v1.16b
        0x1e61_1800, // fdiv d0, d0, d1
        0x1e61_c000, // fsqrt d0, d0
        0xd65f_03c0, // ret
    ]);
    let raw_misc_lifted = lift_arm64_v4(
        "raw_misc_islands",
        &raw_misc_bytes,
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
    .expect("lift raw_misc_islands");
    let raw_misc_certs = emit_arm64_v4_certs(
        &raw_misc_lifted,
        &arm64_v4_emit_config(
            "RawMiscIslands",
            "rawMiscIslands",
            LeakModel::Erased,
            1,
            "RawMiscIslandsCert1",
        ),
    );
    sections.push((
        "rawMiscIslands_cert1",
        extract_namespace_decls(
            raw_misc_certs.cert1_single.as_ref().unwrap(),
            "RawMiscIslands",
        ),
    ));
    sections.push((
        "rawMiscIslands_cert2",
        extract_namespace_decls(&raw_misc_certs.cert2, "RawMiscIslands"),
    ));

    // 6. SVC #0 syscall + MRS TPIDR_EL0 + UDF trap.
    let svc_bytes = words_to_bytes(&[
        0xd53b_d040, // mrs x0, tpidr_el0
        0xd280_0808, // movz x8, #64 (SYS_WRITE)
        0xd400_0001, // svc #0
        0xb400_0040, // cbz x0, +0x08 (-> 0x14)
        0xd65f_03c0, // ret
        0x0000_0001, // udf #1
    ]);
    let svc_lifted = lift_arm64_v4(
        "svc_tls_trap",
        &svc_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_6_1", 6, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift svc_tls_trap");
    let svc_certs = emit_arm64_v4_certs(
        &svc_lifted,
        &arm64_v4_emit_config(
            "SvcTlsTrap",
            "svcTlsTrap",
            LeakModel::Erased,
            1,
            "SvcTlsTrapCert1",
        ),
    );
    sections.push((
        "svcTlsTrap_cert1",
        extract_namespace_decls(svc_certs.cert1_single.as_ref().unwrap(), "SvcTlsTrap"),
    ));
    sections.push((
        "svcTlsTrap_cert2",
        extract_namespace_decls(&svc_certs.cert2, "SvcTlsTrap"),
    ));

    // 7. 4-block diamond CFG with 3-shard balanced `ListForall2.append_zipIdx` composition.
    let diamond_bytes = words_to_bytes(&[
        0xeb01_001f, // 0x00: cmp x0, x1
        0x5400_006b, // 0x04: b.lt +0x0c (-> 0x10)
        0x8b01_0000, // 0x08: add x0, x0, x1
        0x1400_0002, // 0x0c: b +0x08 (-> 0x14)
        0xcb00_0020, // 0x10: sub x0, x1, x0
        0x9100_0400, // 0x14: add x0, x0, #1
        0xd65f_03c0, // 0x18: ret
    ]);
    let diamond_lifted = lift_arm64_v4(
        "branch_diamond",
        &diamond_bytes,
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
    .expect("lift branch_diamond");
    let diamond_certs = emit_arm64_v4_certs(
        &diamond_lifted,
        &arm64_v4_emit_config(
            "BranchDiamond",
            "branchDiamond",
            LeakModel::Traced,
            3,
            "BranchDiamondCert1",
        ),
    );
    let diamond_sharded = diamond_certs.cert1_sharded.as_ref().unwrap();
    sections.push((
        "branchDiamond_meta",
        extract_namespace_decls(&diamond_sharded.meta, "BranchDiamond"),
    ));
    for (si, shard) in diamond_sharded.shards.iter().enumerate() {
        let tag = match si {
            0 => "branchDiamond_shard0",
            1 => "branchDiamond_shard1",
            _ => "branchDiamond_shard2",
        };
        sections.push((tag, extract_namespace_decls(shard, "BranchDiamond")));
    }
    sections.push((
        "branchDiamond_top",
        extract_namespace_decls(&diamond_sharded.top, "BranchDiamond"),
    ));
    sections.push((
        "branchDiamond_cert2",
        extract_namespace_decls(&diamond_certs.cert2, "BranchDiamond"),
    ));

    // 8. Atomic compare-and-swap (`casal x0, x1, [x2]`).
    let cas_bytes = words_to_bytes(&[
        0xc8e0_fc41, // casal x0, x1, [x2]
        0xd65f_03c0, // ret
    ]);
    let cas_lifted = lift_arm64_v4(
        "cas_acq_rel",
        &cas_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_3_1", 3, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift cas_acq_rel");
    let cas_certs = emit_arm64_v4_certs(
        &cas_lifted,
        &arm64_v4_emit_config(
            "CasAcqRel",
            "casAcqRel",
            LeakModel::Erased,
            1,
            "CasAcqRelCert1",
        ),
    );
    sections.push((
        "casAcqRel_cert1",
        extract_namespace_decls(cas_certs.cert1_single.as_ref().unwrap(), "CasAcqRel"),
    ));
    sections.push((
        "casAcqRel_cert2",
        extract_namespace_decls(&cas_certs.cert2, "CasAcqRel"),
    ));

    // 9. Acyclic semantic `Arm64Cert1` alignment fixture exercising unsigned `LDRB`, `UBFM`
    //    `LSR`/`LSL`, `CCMP` cond-eval ordering, sub-64-bit `STRB wzr`, 32-bit `TBZ` + 64-bit
    //    `TBNZ` (`arm64TbzOps`), and `SUB/ADD SP` with non-zero `blkSpOff` across branches.
    let tbz_bytes = words_to_bytes(&[
        0xd100_43ff, // 0x00: sub sp, sp, #16
        0x3940_0008, // 0x04: ldrb w8, [x0]
        0x5302_7d09, // 0x08: lsr w9, w8, #2 (ubfm w9, w8, #2, #31)
        0x531e_750a, // 0x0c: lsl w10, w8, #2 (ubfm w10, w8, #30, #29)
        0x7100_053f, // 0x10: cmp w9, #1
        0x7a47_8940, // 0x14: ccmp w10, #7, #0, hi
        0x3900_003f, // 0x18: strb wzr, [x1]
        0x3638_0068, // 0x1c: tbz w8, #7, +0x0c (-> 0x28)
        0x2a09_03e0, // 0x20: mov w0, w9
        0x1400_0005, // 0x24: b +0x14 (-> 0x38)
        0xb700_0068, // 0x28: tbnz x8, #32, +0x0c (-> 0x34)
        0x2a0a_03e0, // 0x2c: mov w0, w10
        0x1400_0002, // 0x30: b +0x08 (-> 0x38)
        0x2a08_03e0, // 0x34: mov w0, w8
        0x9100_43ff, // 0x38: add sp, sp, #16
        0xd65f_03c0, // 0x3c: ret
    ]);
    let tbz_lifted = lift_arm64_v4(
        "tbz_ccmp_ubfm_str",
        &tbz_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift tbz_ccmp_ubfm_str");
    assert!(tbz_lifted.semantic_cert1_checkable);
    let tbz_certs = emit_arm64_v4_certs(
        &tbz_lifted,
        &arm64_v4_emit_config(
            "TbzCcmpUbfmStr",
            "tbzCcmpUbfmStr",
            LeakModel::Erased,
            1,
            "TbzCcmpUbfmStrCert1",
        ),
    );
    sections.push((
        "tbzCcmpUbfmStr_cert1",
        extract_namespace_decls(tbz_certs.cert1_single.as_ref().unwrap(), "TbzCcmpUbfmStr"),
    ));
    sections.push((
        "tbzCcmpUbfmStr_cert2",
        extract_namespace_decls(&tbz_certs.cert2, "TbzCcmpUbfmStr"),
    ));

    // 10. Prologue/epilogue callee-save `STP`/`LDP` lowering (0 IR ops for spills/reloads).
    let frame_bytes = words_to_bytes(&[
        0xa9be_7bfd, // 0x00: stp x29, x30, [sp, #-32]!
        0xa901_53f3, // 0x04: stp x19, x20, [sp, #16]
        0x8b01_0000, // 0x08: add x0, x0, x1
        0xa941_53f3, // 0x0c: ldp x19, x20, [sp, #16]
        0xa8c2_7bfd, // 0x10: ldp x29, x30, [sp], #32
        0xd65f_03c0, // 0x14: ret
    ]);
    let frame_lifted = lift_arm64_v4(
        "frame_prologue_epilogue",
        &frame_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Erased,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift frame_prologue_epilogue");
    assert_eq!(frame_lifted.l1_fn.blocks[0].stmts.len(), 1);
    let frame_certs = emit_arm64_v4_certs(
        &frame_lifted,
        &arm64_v4_emit_config(
            "FramePrologueEpilogue",
            "framePrologueEpilogue",
            LeakModel::Erased,
            1,
            "FramePrologueEpilogueCert1",
        ),
    );
    sections.push((
        "framePrologueEpilogue_cert1",
        extract_namespace_decls(
            frame_certs.cert1_single.as_ref().unwrap(),
            "FramePrologueEpilogue",
        ),
    ));
    sections.push((
        "framePrologueEpilogue_cert2",
        extract_namespace_decls(&frame_certs.cert2, "FramePrologueEpilogue"),
    ));

    // 11. Single-register SIMD `LDR`/`STR` (`Q128` + `D64`) with kernel-checked `Arm64Cert1`.
    let simd_ls_bytes = words_to_bytes(&[
        0x3dc0_0000, // 0x00: ldr q0, [x0]
        0xfd40_0021, // 0x04: ldr d1, [x1]
        0x3d80_0020, // 0x08: str q0, [x1]
        0xfd00_0801, // 0x0c: str d1, [x0, #16]
        0xd65f_03c0, // 0x10: ret
    ]);
    let simd_ls_lifted = lift_arm64_v4(
        "simd_load_store",
        &simd_ls_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_2_0", 2, 0, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            ..V4LiftConfig::default()
        },
    )
    .expect("lift simd_load_store");
    assert!(simd_ls_lifted.semantic_cert1_checkable);
    let simd_ls_certs = emit_arm64_v4_certs(
        &simd_ls_lifted,
        &arm64_v4_emit_config(
            "SimdLoadStore",
            "simdLoadStore",
            LeakModel::Traced,
            1,
            "SimdLoadStoreCert1",
        ),
    );
    sections.push((
        "simdLoadStore_cert1",
        extract_namespace_decls(
            simd_ls_certs.cert1_single.as_ref().unwrap(),
            "SimdLoadStore",
        ),
    ));
    sections.push((
        "simdLoadStore_cert2",
        extract_namespace_decls(&simd_ls_certs.cert2, "SimdLoadStore"),
    ));

    // Build the full Lean module body (verbatim emitted definitions + backend alignment theorems).
    let mut lean = String::from(
        "/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Cert1
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Arm64.V4

/-!
# End-to-End `vdec-arm64` Emitter Alignment Tests (`ProofLib.Arm64.Testing.V4.EmitterAlignmentTests`)

- **Layer / Role**: Untrusted end-to-end emitter-alignment test suite (`Role::Proof`, `0` TCB).
- **Provenance**: Every `*_l0`, `*_prologue`, `*_callConvs`, `*_l1`, `*_l2`, `*_structuralCheck`,
  `*_originHints`, sharded `*_cert1_shard*`, and `*_L1ToL2Refines` declaration below is emitted
  verbatim by `tools/vdec/vdec-arm64` (`emit_arm64_v4_certs`) and drift-checked by
  `tools/vdec/vdec-arm64/tests/v4_emitter_alignment.rs`.
- **Coverage**:
  1. ALU & bitfields (`add`, `eor`, `ror`, `ubfx`, `movk`, `rev32`, `clz`, `rbit`) against
     `arm64DefaultCallConvTable`.
  2. Exploded flags + `SBCS` + branchless `CSEL` under both `LeakModel.erased` and `.traced`.
  3. Loads/stores with legible `ProofLib.V4.Shallow` `OriginMem` hints (`.mut` vs `.immut`).
  4. Multi-SP-adjust prologue (`PrologueShape.isValidArm64`) + LL/SC `Op.storeExcl` loop +
     2-shard balanced `ListForall2.append_zipIdx` Cert 1 composition.
  5. `FEAT_DIT` pure `Arm64Raw` islands (`.ditSafe`, `.leakInputs`, `.varTime`).
  6. `SVC #0` syscall (`arm64SyscallContract`) + `MRS TPIDR_EL0` (`tlsBase`) + `UDF` trap.
  7. 4-block diamond CFG with 3-shard recursive balanced `ListForall2.append_zipIdx` composition.
  8. `CASAL` atomic compare-and-swap (`ordSucc := .acqRel`, `ordFail := .acquire`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.EmitterAlignment

open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.Shallow
open ProofLib.Arm64.V4

",
    );

    for (tag, body) in &sections {
        lean.push_str(&format!("/-! ## Emitted Section: `{tag}` -/\n\n"));
        lean.push_str(body);
        lean.push_str("\n\n");
    }

    lean.push_str(
        "/-! ## Cross-Backend Alignment Assertions (`arm64DefaultCallConvTable`, `arm64RawTable`, `arm64SyscallContract`) -/

/-- Default AAPCS64 functions emitted by `vdec-arm64` also pass `V4Fn.wf` directly against
    `arm64DefaultCallConvTable.sigOf` (not only the per-function emitted `CallConvTable`). -/
private theorem emitted_default_cc_aligns_with_arm64DefaultCallConvTable :
    aluBitfield_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    aluBitfield_l2.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    sbcsCselErased_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    sbcsCselTraced_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    loadStoreOrigins_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true ∧
    branchDiamond_l1.wf arm64RawTable arm64DefaultCallConvTable.sigOf = true := by
  decide

/-- Multi-SP prologue emitted for `multiSpLlsc` matches `Arm64CallConv` invariants. -/
private theorem emitted_multiSpLlsc_prologue_checks :
    multiSpLlsc_prologue.isValidArm64 = true ∧
    multiSpLlsc_prologue.netDelta = -64 ∧
    multiSpLlsc_prologue.totalFrameBytes = 64 ∧
    multiSpLlsc_prologue.spAdjusts.length = 3 := by
  decide

/-- Emitted `OriginMem` hints classify `dst_buf` as `.mut` and `src_buf` as `.immut .discarded`. -/
private theorem emitted_loadStoreOrigins_hints_check :
    loadStoreOrigins_originHints =
      [(0, \"dst_buf\", Kind.mut, none, true),
       (1, \"src_buf\", Kind.immut .discarded, none, true)] := by
  rfl

/-- Emitted `Arm64RawId` numbers match `arm64RawTable` timing classes (`.ditSafe`, `.leakInputs`, `.varTime`). -/
private theorem emitted_arm64RawId_timing_alignment :
    rawTiming? arm64RawTable Arm64RawId.aese.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.aesmc.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.pmull64.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.simdCnt16B.toRawId = some .ditSafe ∧
    rawTiming? arm64RawTable Arm64RawId.simdSqadd16B.toRawId = some .leakInputs ∧
    rawTiming? arm64RawTable Arm64RawId.fdivF64.toRawId = some .varTime ∧
    rawTiming? arm64RawTable Arm64RawId.fsqrtF64.toRawId = some .varTime := by
  decide

/-- Emitted Linux AArch64 `SVC #0` write syscall (`#64`) aligns with `arm64SyscallContract`. -/
private theorem emitted_svc_aligns_with_arm64SyscallContract :
    arm64SyscallContract.whitelist 64#64 = some .write ∧
    arm64SyscallContract.argLocs =
      [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3, Arm64Loc.x4, Arm64Loc.x5] ∧
    arm64SyscallContract.retLoc = Arm64Loc.x0 ∧
    arm64SyscallContract.preservesTlsBase = true :=
  ⟨by decide, rfl, rfl, rfl⟩

/-- Cert 1 & Cert 2 `CertSchema` records match `v4ContractVersion = \"4.0.0\"` and `LeakModel`. -/
private theorem emitted_cert_schemas_check :
    aluBitfield_certSchema = { version := \"4.0.0\", maxMaterializedCerts := 2, leakModel := .erased } ∧
    sbcsCselTraced_certSchema = { version := \"4.0.0\", maxMaterializedCerts := 2, leakModel := .traced } ∧
    branchDiamond_certSchema = { version := \"4.0.0\", maxMaterializedCerts := 2, leakModel := .traced } ∧
    sbcsCselTraced_l2Schema.leakModel = .traced ∧
    aluBitfield_l2Schema.leakModel = .erased :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end semantic `Arm64Cert1` soundness (`arm64_l0ToL1_sound_of_check_acyclic`) on
    verbatim `vdec-arm64` output covering `LDRB`, `UBFM`, `CCMP`, `STRB wzr`, `TBZ`/`TBNZ`,
    and `SUB/ADD SP` (`blkSpOff = -16` across branches). -/
private theorem emitted_tbzCcmpUbfmStr_cert1_sound
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit) (entryArgs : List Val) (tr0)
    (s0 : _root_.Arm64.State) (entryMb : MachBlock _root_.Arm64.Instr)
    (hEntryMb : tbzCcmpUbfmStr_l0_instrs.blocks[tbzCcmpUbfmStr_l0_instrs.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine .erased (arm64CfgCtx .erased tbzCcmpUbfmStr_l0_instrs) ∗
      L1EntryRel arm64L0Machine .erased cfg (aapcs64CallConv 2 1 0 0 false) fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .erased envCtx cfg tbzCcmpUbfmStr_l1 fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine .erased cfg (aapcs64CallConv 2 1 0 0 false) fs post tailPost) :=
  arm64_l0ToL1_sound_of_check_acyclic .erased tbzCcmpUbfmStr_callConvs tbzCcmpUbfmStr_hints
    tbzCcmpUbfmStr_l0_instrs tbzCcmpUbfmStr_l1 (by decide) tbzCcmpUbfmStr_cert1_arm64_ok
    (aapcs64CallConv 2 1 0 0 false) rfl envCtx cfg fs post tailPost onExit entryArgs tr0 s0
    entryMb hEntryMb

/-- End-to-end sharded semantic `Arm64Cert1` soundness (`arm64_l0ToL1_sound_of_blocks_acyclic`)
    on verbatim 3-shard `vdec-arm64` output for `branchDiamond` under `LeakModel.traced`. -/
private theorem emitted_branchDiamond_sharded_cert1_sound
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit) (entryArgs : List Val) (tr0)
    (s0 : _root_.Arm64.State) (entryMb : MachBlock _root_.Arm64.Instr)
    (hEntryMb : branchDiamond_l0_instrs.blocks[branchDiamond_l0_instrs.entry]? = some entryMb) :
    (l1Ctx arm64L0Machine .traced (arm64CfgCtx .traced branchDiamond_l0_instrs) ∗
      L1EntryRel arm64L0Machine .traced cfg (aapcs64CallConv 2 1 0 0 false) fs entryArgs tr0 s0 ∗
      wpFn arm64V4Arch .traced envCtx cfg branchDiamond_l1 fs.ab post tailPost onExit entryArgs) ⊢
    arm64L0Machine.wpAtEff onExit entryMb.addr
      (L1ExitRel arm64L0Machine .traced cfg (aapcs64CallConv 2 1 0 0 false) fs post tailPost) :=
  arm64_l0ToL1_sound_of_blocks_acyclic .traced branchDiamond_callConvs branchDiamond_hints
    branchDiamond_l0_instrs branchDiamond_l1 (by decide) (by decide)
    branchDiamond_cert1_arm64_shards_ok (aapcs64CallConv 2 1 0 0 false) rfl envCtx cfg fs post
    tailPost onExit entryArgs tr0 s0 entryMb hEntryMb

/-- Prologue/epilogue callee-save `STP`/`LDP` emits 0 IR ops for spills/reloads and tracks
    `PrologueShape` + `Arm64BlockHints`. -/
private theorem emitted_framePrologueEpilogue_zero_ops_and_hints :
    framePrologueEpilogue_prologue.isValidArm64 = true ∧
    framePrologueEpilogue_prologue.totalFrameBytes = 32 ∧
    framePrologueEpilogue_l1.blocks[0]!.ops = [Op.pure (.bin .add .w64) [1, 0]] ∧
    tbzCcmpUbfmStr_hints.blkSpOff 0 = 0 ∧
    tbzCcmpUbfmStr_hints.blkSpOff 1 = -16 ∧
    tbzCcmpUbfmStr_hints.blkSpOff 5 = -16 :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

end ProofLib.Arm64.Testing.V4.EmitterAlignment
",
    );

    (lean, sections)
}

#[test]
fn arm64_v4_micro_functions_emit_aligned_ir_and_hygienic_modules() {
    let cc_reg = CallConvRegistry::new();

    // 1. ALU/bitfield: ROR lowers to `.ror`, MOVK/REV32 lower to `.insertBits` with same-width args.
    let alu_bytes = words_to_bytes(&[
        0x8b01_0002, // add x2, x0, x1
        0x9ac1_2c42, // ror x2, x2, x1
        0xf2a2_4683, // movk x3, #0x1234, lsl #16
        0xdac0_0863, // rev32 x3, x3
        0x8b03_0000, // add x0, x0, x3
        0xd65f_03c0, // ret
    ]);
    let alu = lift_arm64_v4(
        "alu_micro",
        &alu_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift alu_micro");
    assert!(alu.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::Pure {
            op: CorePureOp::Bin(BinOp::RotR, _),
            ..
        }
    )));
    let alu_certs = emit_arm64_v4_certs(
        &alu,
        &arm64_v4_emit_config("Test.Alu", "aluMicro", LeakModel::Erased, 1, "Test.AluCert1"),
    );
    let alu_c1 = alu_certs.cert1_single.as_ref().unwrap();
    assert!(alu_c1.starts_with("/-\nCopyright 2026 Google LLC"));
    assert!(alu_c1.contains("\nmodule\n"));
    assert!(!alu_c1.contains("public section"));
    assert!(alu_c1.contains("(.bin .ror .w64)"));
    assert!(alu_c1.contains("(.insertBits .w64 16 16)"));
    assert!(alu_c1.contains("(.insertBits .w64 32 32)"));
    assert!(alu_c1.contains("MachCFG (BitVec 32)"));

    // 2. Loads/stores + OriginMem hints (`dst_buf` mut, `src_buf` immut).
    let ls_bytes = words_to_bytes(&[
        0xf940_0402, // ldr x2, [x0, #8]
        0xf940_0023, // ldr x3, [x1]
        0x8b03_0042, // add x2, x2, x3
        0xf900_0402, // str x2, [x0, #8]
        0xaa02_03e0, // mov x0, x2
        0xd65f_03c0, // ret
    ]);
    let ls = lift_arm64_v4(
        "ls_micro",
        &ls_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig {
            leak_model: LeakModel::Traced,
            param_names: vec![Some("dst_buf".to_string()), Some("src_buf".to_string())],
            ..V4LiftConfig::default()
        },
    )
    .expect("lift ls_micro");
    assert!(ls
        .origin_hints
        .origins
        .iter()
        .any(|o| o.name == "dst_buf" && o.kind == OriginKind::Mut));
    assert!(ls
        .origin_hints
        .origins
        .iter()
        .any(|o| o.name == "src_buf" && o.kind == OriginKind::Immut));

    // 3. FEAT_DIT Arm64Raw islands (`pmull64`, `cnt`, `sqadd`, `fdiv`, `fsqrt`).
    let dit_bytes = words_to_bytes(&[
        0x4e28_4820, // aese
        0x0ee1_e000, // pmull64
        0x4e20_5800, // cnt
        0xd65f_03c0, // ret
    ]);
    let dit = lift_arm64_v4(
        "dit_micro",
        &dit_bytes,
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
    .expect("lift dit_micro");
    assert!(analyze_leak_events(&dit.l2_fn).ct_admissible());
    let raw_ids: Vec<u32> = dit.l1_fn.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s.op {
            Op::IsaRaw { id, .. } => Some(id),
            _ => None,
        })
        .collect();
    assert_eq!(
        raw_ids,
        vec![
            Arm64RawId::Aese.id(),
            Arm64RawId::Pmull64.id(),
            Arm64RawId::SimdCnt16B.id()
        ]
    );

    // 4. Non-DIT `sqadd` maps to `Arm64RawId::SimdSqadd16B = 11` (`.leakInputs`, CT-admissible).
    let sqadd_bytes = words_to_bytes(&[0x4e21_0c00, 0xd65f_03c0]);
    let sqadd = lift_arm64_v4(
        "sqadd_micro",
        &sqadd_bytes,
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
    .expect("lift sqadd_micro");
    assert!(sqadd.l1_fn.blocks[0]
        .stmts
        .iter()
        .any(|s| matches!(s.op, Op::IsaRaw { id, .. } if id == Arm64RawId::SimdSqadd16B.id())));
    assert!(analyze_leak_events(&sqadd.l2_fn).ct_admissible());

    // 5. `CASAL` emits both `ordSucc = .acqRel` and `ordFail = .acquire`.
    let cas_bytes = words_to_bytes(&[0xc8e0_fc41, 0xd65f_03c0]);
    let cas = lift_arm64_v4(
        "cas_micro",
        &cas_bytes,
        0,
        &[],
        Some(aapcs64_call_conv("cc_3_1", 3, 1, 0, 0, false)),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift cas_micro");
    assert!(cas.l1_fn.blocks[0].stmts.iter().any(|s| matches!(
        s.op,
        Op::CasAtm {
            order: MemOrder::AcqRel,
            fail_order: MemOrder::Acquire,
            ..
        }
    )));
    let cas_certs = emit_arm64_v4_certs(
        &cas,
        &arm64_v4_emit_config("Test.Cas", "casMicro", LeakModel::Erased, 1, "Test.CasCert1"),
    );
    assert!(cas_certs
        .cert1_single
        .as_ref()
        .unwrap()
        .contains("Op.casAtm .w64 .acqRel .acquire"));

    // 6. 28-entry Linux AArch64 syscall whitelist matches `Arm64Syscall.lean`.
    assert_eq!(SyscallId::from_linux_arm64_nr(67), Some(SyscallId::Pread64));
    assert_eq!(
        SyscallId::from_linux_arm64_nr(96),
        Some(SyscallId::SetTidAddress)
    );
    assert_eq!(
        SyscallId::from_linux_arm64_nr(123),
        Some(SyscallId::SchedGetaffinity)
    );
    assert_eq!(
        SyscallId::from_linux_arm64_nr(132),
        Some(SyscallId::Sigaltstack)
    );
    assert_eq!(
        SyscallId::from_linux_arm64_nr(134),
        Some(SyscallId::RtSigaction)
    );
    assert_eq!(
        SyscallId::from_linux_arm64_nr(135),
        Some(SyscallId::RtSigprocmask)
    );
    assert_eq!(SyscallId::from_linux_arm64_nr(220), None); // clone
    assert_eq!(SyscallId::from_linux_arm64_nr(221), None); // execve
    assert_eq!(SyscallId::from_linux_arm64_nr(139), None); // rt_sigreturn
    assert_eq!(SyscallId::from_linux_arm64_nr(435), None); // clone3

    // 7. 3-shard balanced Cert 1 on 4-block diamond uses private shard imports + recursive append_zipIdx.
    let diamond_bytes = words_to_bytes(&[
        0xeb01_001f,
        0x5400_006b,
        0x8b01_0000,
        0x1400_0002,
        0xcb00_0020,
        0x9100_0400,
        0xd65f_03c0,
    ]);
    let diamond = lift_arm64_v4(
        "diamond",
        &diamond_bytes,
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
    .expect("lift diamond");
    assert_eq!(diamond.l1_fn.blocks.len(), 4);
    assert!(diamond
        .l1_fn
        .blocks
        .iter()
        .any(|b| matches!(b.term, Term::CondBr { .. })));
    let d_certs = emit_arm64_v4_certs(
        &diamond,
        &arm64_v4_emit_config(
            "Test.Diamond",
            "diamond",
            LeakModel::Traced,
            3,
            "Test.DiamondCert1",
        ),
    );
    let d_sharded = d_certs.cert1_sharded.as_ref().unwrap();
    assert_eq!(d_sharded.shards.len(), 3);
    assert!(d_sharded.top.contains("import Test.DiamondCert1.Shard0"));
    assert!(d_sharded.top.contains("import Test.DiamondCert1.Shard1"));
    assert!(d_sharded.top.contains("import Test.DiamondCert1.Shard2"));
    assert!(!d_sharded.top.contains("public import Test.DiamondCert1.Shard"));
    assert!(d_sharded.top.contains("diamond_cert1_arm64_shards_ok"));
    assert_eq!(
        d_sharded.top.matches("(ListForall2.append_zipIdx ").count(),
        4
    );

    // 8. A non-`Leaf` instruction (`mrs x0, tpidr_el0`) stops prologue scanning instead of
    //    skipping past it and desynchronizing `SpAdjustStep.insn_offset` from `blocks[entry].insns`.
    let non_leaf_prologue_bytes = words_to_bytes(&[
        0xd53b_d040, // 0x00: mrs x0, tpidr_el0 (non-Leaf)
        0xa9bf_7bfd, // 0x04: stp x29, x30, [sp, #-16]!
        0xa8c1_7bfd, // 0x08: ldp x29, x30, [sp], #16
        0xd65f_03c0, // 0x0c: ret
    ]);
    let non_leaf = lift_arm64_v4(
        "non_leaf_prologue",
        &non_leaf_prologue_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift non_leaf_prologue");
    assert!(non_leaf.mach_cfg.prologue.sp_adjusts.is_empty());
    assert_eq!(non_leaf.mach_cfg.prologue.total_frame_size, 0);

    // 9. Transitive frame-state conflict propagation: an asymmetric `sub sp, #16` diamond
    //    followed by a descendant block `add sp, #16; ret` must poison the descendant too
    //    (so `add sp` is NOT elided to 0 ops and `semantic_cert1_checkable == false`).
    let conflict_bytes = words_to_bytes(&[
        0xb400_0040, // 0x00: cbz x0, +0x08 (-> 0x08)
        0xd100_43ff, // 0x04: sub sp, sp, #16
        0x9100_0400, // 0x08: add x0, x0, #1  (merge block: conflicting sp_offset 0 vs -16)
        0x1400_0001, // 0x0c: b +0x04 (-> 0x10)
        0x9100_43ff, // 0x10: add sp, sp, #16 (descendant block of merge)
        0xd65f_03c0, // 0x14: ret
    ]);
    let conflict = lift_arm64_v4(
        "sp_conflict_descendant",
        &conflict_bytes,
        0,
        &[],
        Some(aapcs64_default()),
        &cc_reg,
        None,
        &V4LiftConfig::default(),
    )
    .expect("lift sp_conflict_descendant");
    assert!(!conflict.semantic_cert1_checkable);
    assert!(conflict.block_cert1_hints.iter().all(|h| h.sp_offset == 0));
    let last_blk = conflict.l1_fn.blocks.last().unwrap();
    assert!(
        !last_blk.stmts.is_empty(),
        "descendant block after conflicted merge must not elide `add sp, sp, #16`"
    );

    // 10. Negative semantic Cert 1 gates: unbalanced `SUB SP`, `CLS`, and `MOV SP, X0`
    //     must set `semantic_cert1_checkable = false`.
    for (name, words) in [
        ("unbalanced_sp", vec![0xd100_43ffu32, 0xd65f_03c0]), // sub sp, sp, #16; ret
        ("cls_x0", vec![0xdac0_1400u32, 0xd65f_03c0]),        // cls x0, x0; ret
        ("mov_sp_x0", vec![0x9100_001fu32, 0xd65f_03c0]),     // mov sp, x0 (add sp, x0, #0); ret
    ] {
        let bs = words_to_bytes(&words);
        let lifted = lift_arm64_v4(
            name,
            &bs,
            0,
            &[],
            Some(aapcs64_default()),
            &cc_reg,
            None,
            &V4LiftConfig::default(),
        )
        .expect("lift negative cert1 gate");
        assert!(
            !lifted.semantic_cert1_checkable,
            "expected `semantic_cert1_checkable == false` for `{name}`"
        );
    }
}

#[test]
fn emitter_alignment_lean_test_module_matches_live_vdec_arm64_output() {
    let (expected_lean, _sections) = lift_all_fixtures();

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("resolve repo root");
    let lean_test_path = repo_root.join("ProofLib/Arm64/Testing/V4/EmitterAlignmentTests.lean");

    if std::env::var_os("UPDATE_V4_EMITTER_TESTS").is_some() {
        std::fs::write(&lean_test_path, &expected_lean)
            .expect("write ProofLib/Arm64/Testing/V4/EmitterAlignmentTests.lean");
    }

    let actual_lean = std::fs::read_to_string(&lean_test_path).unwrap_or_else(|e| {
        panic!(
            "failed to read {} ({e}); run with UPDATE_V4_EMITTER_TESTS=1 to regenerate",
            lean_test_path.display()
        )
    });
    assert_eq!(
        actual_lean, expected_lean,
        "ProofLib/Arm64/Testing/V4/EmitterAlignmentTests.lean drifted from live vdec-arm64 output; \
         re-run with UPDATE_V4_EMITTER_TESTS=1 and rebuild in Lean"
    );
}
