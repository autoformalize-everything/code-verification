// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` End-to-end CLI integration tests for `arm64-decompile --v4` backed by
//! `vdec-core` and `vdec-arm64`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct TestDir(PathBuf);

impl TestDir {
    fn new(tag: &str) -> Self {
        static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../target")
            .join(format!("test_v4_cli_{}_{}_{}", tag, std::process::id(), id));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fmt_inline_bytes(words: &[u32]) -> String {
    let mut bytes = Vec::with_capacity(words.len() * 4);
    for &w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    bytes
        .into_iter()
        .map(|b| format!("0x{:02x}#8", b))
        .collect::<Vec<_>>()
        .join(", ")
}

#[test]
fn cli_v4_emits_cert1_and_cert2_for_atoms_file() {
    let dir = TestDir::new("basic");
    let atoms_path = dir.path().join("WidgetAtoms.lean");
    let cert1_path = dir.path().join("WidgetV4Cert1.lean");
    let cert2_path = dir.path().join("WidgetV4Cert2.lean");

    // `subs x2, x0, x1; b.lt +0x08; add x0, x0, #1; ret; sub x0, x1, x0; ret`
    let code = fmt_inline_bytes(&[
        0xeb01_0002, // subs x2, x0, x1
        0x5400_006b, // b.lt +0x0c (-> +0x10)
        0x9100_0400, // add x0, x0, #1
        0xd65f_03c0, // ret
        0xcb00_0020, // sub x0, x1, x0
        0xd65f_03c0, // ret
    ]);

    let atoms_lean = format!(
        "namespace MyPkg.Generated.WidgetAtoms\n\
         def widget_cmpAtomId : ObjAtomId := {{ obj := 0, sec := 1 }}\n\
         def widget_cmpAtom : CodeAtom := {{\n\
           id := widget_cmpAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.WidgetAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "traced",
            "--shards",
            "2",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "widget_cmp",
            "--namespace",
            "MyPkg.Generated.WidgetV4",
            "--fn-name",
            "widgetCmp",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4");

    assert!(
        output.status.success(),
        "arm64-decompile --v4 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let top = fs::read_to_string(&cert1_path).expect("read sharded Cert 1 top");
    let meta = fs::read_to_string(dir.path().join("WidgetV4Cert1/Meta.lean"))
        .expect("read Cert 1 Meta");
    let shard0 = fs::read_to_string(dir.path().join("WidgetV4Cert1/Shard0.lean"))
        .expect("read Cert 1 Shard0");
    let cert2 = fs::read_to_string(&cert2_path).expect("read Cert 2");

    assert!(top.contains("widgetCmp_cert1_shards_ok"));
    assert!(top.contains("widgetCmp_l1_wf"));
    assert!(top.contains("ListForall2.append_zipIdx"));
    assert!(top.contains("public import "));
    assert!(top.contains("WidgetV4Cert1.Meta"));
    assert!(top.contains("\nimport "));
    assert!(top.contains("WidgetV4Cert1.Shard0"));
    assert!(!top.contains("public import MyPkg.Generated.WidgetV4.WidgetV4Cert1.Shard0"));
    assert!(!top.contains("public section"));
    assert!(meta.contains("widgetCmp_l0 : MachCFG (BitVec 32)"));
    assert!(meta.contains("widgetCmp_prologue : PrologueShape"));
    assert!(meta.contains("widgetCmp_callConvs : CallConvTable Arm64Loc"));
    assert!(meta.contains("widgetCmp_l1 : V4Fn"));
    assert!(shard0.contains("WidgetV4Cert1.Meta"));
    assert!(shard0.contains("checkL0L1Slice widgetCmp_structuralCheck widgetCmp_l0 widgetCmp_l1"));
    assert!(cert2.contains("WidgetV4Cert1"));
    assert!(cert2.contains("widgetCmp_l2.wf arm64RawTable widgetCmp_callConvs.sigOf = true"));
    assert!(cert2.contains("FnRefines arm64V4Arch .traced ctx hPers widgetCmp_l2 widgetCmp_l1"));
}

#[test]
fn cli_v4_erased_single_file_emits_hygienic_cert1_and_cert2() {
    let dir = TestDir::new("erased_single");
    let atoms_path = dir.path().join("AluAtoms.lean");
    let cert1_path = dir.path().join("AluV4Cert1.lean");
    let cert2_path = dir.path().join("AluV4Cert2.lean");

    let code = fmt_inline_bytes(&[
        0x8b01_0000, // add x0, x0, x1
        0xd65f_03c0, // ret
    ]);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.AluAtoms\n\
         def alu_addAtomId : ObjAtomId := {{ obj := 0, sec := 1 }}\n\
         def alu_addAtom : CodeAtom := {{\n\
           id := alu_addAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.AluAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "erased",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "alu_add",
            "--namespace",
            "MyPkg.Generated.AluV4",
            "--fn-name",
            "aluAdd",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 erased");

    assert!(
        output.status.success(),
        "arm64-decompile --v4 erased failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let cert1 = fs::read_to_string(&cert1_path).expect("read single-file Cert 1");
    let cert2 = fs::read_to_string(&cert2_path).expect("read Cert 2");

    assert!(cert1.contains("module\n"));
    assert!(cert1.contains("public import ProofLib.Core.V4.Core.IR"));
    assert!(cert1.contains("public import ProofLib.Arm64.V4"));
    assert!(cert1.contains("leakModel := .erased"));
    assert!(cert1.contains("aluAdd_l1.wf arm64RawTable aluAdd_callConvs.sigOf = true"));
    assert!(cert1.contains("checkL0L1 aluAdd_structuralCheck aluAdd_l0 aluAdd_l1 = true"));
    assert!(cert2.contains("FnRefines arm64V4Arch .erased ctx hPers aluAdd_l2 aluAdd_l1"));
    assert!(cert2.contains("FnRefines.refl arm64V4Arch .erased ctx hPers aluAdd_l1"));
}

#[test]
fn cli_v4_infers_multi_arg_abi_and_honors_args_ret_overrides() {
    let dir = TestDir::new("multi_arg_abi");
    let atoms_path = dir.path().join("Sum4Atoms.lean");
    let cert1_path = dir.path().join("Sum4V4Cert1.lean");
    let cert2_path = dir.path().join("Sum4V4Cert2.lean");

    // `add x0, x0, x1; add x0, x0, x2; add x0, x0, x3; ret`
    let code = fmt_inline_bytes(&[
        0x8b01_0000, // add x0, x0, x1
        0x8b02_0000, // add x0, x0, x2
        0x8b03_0000, // add x0, x0, x3
        0xd65f_03c0, // ret
    ]);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.Sum4Atoms\n\
         def sum4AtomId : ObjAtomId := {{ obj := 0, sec := 1 }}\n\
         def sum4Atom : CodeAtom := {{\n\
           id := sum4AtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.Sum4Atoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    // Auto-inferred 4-arg ABI (`x0..x3 -> x0`).
    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "traced",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "sum4",
            "--namespace",
            "MyPkg.Generated.Sum4V4",
            "--fn-name",
            "sum4",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 sum4");
    assert!(
        output.status.success(),
        "arm64-decompile --v4 sum4 failed:\nstderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let cert1 = fs::read_to_string(&cert1_path).expect("read sum4 Cert 1");
    assert!(
        cert1.contains("argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2, Arm64Loc.x3]"),
        "expected inferred 4-arg ABI in Cert 1:\n{cert1}"
    );
    assert!(cert1.contains("retLocs := [Arm64Loc.x0]"));

    // Explicit `--args` and `--ret` override.
    let output_ov = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "sum4",
            "--args",
            "x0,x1,x2,x3",
            "--ret",
            "",
            "--namespace",
            "MyPkg.Generated.Sum4V4",
            "--fn-name",
            "sum4Void",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 sum4 --ret ''");
    assert!(output_ov.status.success());
    let cert1_ov = fs::read_to_string(&cert1_path).expect("read sum4Void Cert 1");
    assert!(cert1_ov.contains("retLocs := []"));
    assert!(cert1_ov.contains("Term.ret []"));
}

#[test]
fn cli_v4_recovers_inline_jump_table_into_term_switch() {
    let dir = TestDir::new("inline_switch");
    let atoms_path = dir.path().join("DispatchAtoms.lean");
    let cert1_path = dir.path().join("DispatchV4Cert1.lean");
    let cert2_path = dir.path().join("DispatchV4Cert2.lean");

    // Inline computed-goto 3-arm switch (each arm is 2 instructions = 8 bytes):
    // 0x00: cmp x0, #2
    // 0x04: b.hi +0x28 (-> 0x2c default)
    // 0x08: adr x9, +0x0c (-> 0x14 arm0)
    // 0x0c: add x9, x9, x0, lsl #3
    // 0x10: br x9
    // 0x14: mov x0, #10; ret
    // 0x1c: mov x0, #20; ret
    // 0x24: mov x0, #30; ret
    // 0x2c: mov x0, #0;  ret
    let code = fmt_inline_bytes(&[
        0xf100_081f, // 0x00: cmp x0, #2
        0x5400_0148, // 0x04: b.hi +0x28 (-> 0x2c)
        0x1000_0069, // 0x08: adr x9, +0x0c (-> 0x14)
        0x8b00_0d29, // 0x0c: add x9, x9, x0, lsl #3
        0xd61f_0120, // 0x10: br x9
        0xd280_0140, // 0x14: mov x0, #10
        0xd65f_03c0, // 0x18: ret
        0xd280_0280, // 0x1c: mov x0, #20
        0xd65f_03c0, // 0x20: ret
        0xd280_03c0, // 0x24: mov x0, #30
        0xd65f_03c0, // 0x28: ret
        0xd280_0000, // 0x2c: mov x0, #0
        0xd65f_03c0, // 0x30: ret
    ]);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.DispatchAtoms\n\
         def dispatchAtomId : ObjAtomId := {{ obj := 0, sec := 1 }}\n\
         def dispatchAtom : CodeAtom := {{\n\
           id := dispatchAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.DispatchAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "erased",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "dispatch",
            "--namespace",
            "MyPkg.Generated.DispatchV4",
            "--fn-name",
            "dispatch",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 dispatch");
    assert!(
        output.status.success(),
        "arm64-decompile --v4 dispatch failed:\nstderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let cert1 = fs::read_to_string(&cert1_path).expect("read dispatch Cert 1");
    assert!(
        cert1.contains("Term.switch "),
        "expected recovered Term.switch in Cert 1:\n{cert1}"
    );
}

#[test]
fn cli_v4_honors_entry_offset_and_noreturn_sym() {
    let dir = TestDir::new("entry_and_noreturn");
    let atoms_path = dir.path().join("EntryNoreturnAtoms.lean");
    let cert1_path = dir.path().join("EntryNoreturnCert1.lean");
    let cert2_path = dir.path().join("EntryNoreturnCert2.lean");

    // Atom 1: switch table starting at `--entry-offset 4` (preceded by `ret` at 0x00).
    let switch_code = fmt_inline_bytes(&[
        0xd65f_03c0, // 0x00: ret (stub before entry_offset)
        0xf100_081f, // 0x04: cmp x0, #2
        0x5400_0148, // 0x08: b.hi +0x28 (-> 0x30)
        0x1000_0069, // 0x0c: adr x9, +0x0c (-> 0x18)
        0x8b00_0d29, // 0x10: add x9, x9, x0, lsl #3
        0xd61f_0120, // 0x14: br x9
        0xd280_0140, // 0x18: mov x0, #10
        0xd65f_03c0, // 0x1c: ret
        0xd280_0280, // 0x20: mov x0, #20
        0xd65f_03c0, // 0x24: ret
        0xd280_03c0, // 0x28: mov x0, #30
        0xd65f_03c0, // 0x2c: ret
        0xd280_0000, // 0x30: mov x0, #0
        0xd65f_03c0, // 0x34: ret
    ]);

    // Atom 2: calls `custom_panic` on nonzero `x0`, followed by unreachable `mov x0, #99; ret`.
    let panic_code = fmt_inline_bytes(&[
        0xb400_0080, // 0x00: cbz x0, +16 (-> 0x10)
        0x9400_0000, // 0x04: bl custom_panic (reloc)
        0xd280_0c60, // 0x08: mov x0, #99 (dead after noreturn call)
        0xd65f_03c0, // 0x0c: ret
        0xd280_0020, // 0x10: mov x0, #1
        0xd65f_03c0, // 0x14: ret
    ]);

    let atoms_lean = format!(
        "namespace MyPkg.Generated.EntryNoreturnAtoms\n\
         def offset_dispatchAtomId : ObjAtomId := {{ obj := 0, sec := 1 }}\n\
         def offset_dispatchAtom : CodeAtom := {{\n\
           id := offset_dispatchAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{switch_code}],\n\
           relocs := []\n\
         }}\n\
         def panic_guardAtomId : ObjAtomId := {{ obj := 0, sec := 2 }}\n\
         def panic_guardAtom : CodeAtom := {{\n\
           id := panic_guardAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{panic_code}],\n\
           relocs := [{{ offset := 4, kind := .call26, target := .sym \"custom_panic\" false, addend := 0 }}]\n\
         }}\n\
         end MyPkg.Generated.EntryNoreturnAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    // 1. Verify `--entry-offset 4` recovers the switch table at 0x14.
    let out_sw = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "erased",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "offset_dispatch",
            "--entry-offset",
            "4",
            "--namespace",
            "MyPkg.Generated.OffsetDispatchV4",
            "--fn-name",
            "offsetDispatch",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 --entry-offset 4");
    assert!(
        out_sw.status.success(),
        "arm64-decompile --v4 --entry-offset 4 failed:\nstderr: {}",
        String::from_utf8_lossy(&out_sw.stderr)
    );
    let cert1_sw = fs::read_to_string(&cert1_path).expect("read offsetDispatch Cert 1");
    assert!(
        cert1_sw.contains("Term.switch "),
        "expected Term.switch with --entry-offset 4:\n{cert1_sw}"
    );

    // 2. Verify `--noreturn-sym custom_panic` terminates the call block with `Term.unreachable`.
    let out_nr = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4",
            "--v4-leak-model",
            "erased",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "panic_guard",
            "--noreturn-sym",
            "custom_panic",
            "--namespace",
            "MyPkg.Generated.PanicGuardV4",
            "--fn-name",
            "panicGuard",
            "--out",
            cert1_path.to_str().unwrap(),
            "--v4-cert2-out",
            cert2_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4 --noreturn-sym custom_panic");
    assert!(
        out_nr.status.success(),
        "arm64-decompile --v4 --noreturn-sym failed:\nstderr: {}",
        String::from_utf8_lossy(&out_nr.stderr)
    );
    let cert1_nr = fs::read_to_string(&cert1_path).expect("read panicGuard Cert 1");
    assert!(
        cert1_nr.contains("Term.unreachable"),
        "expected Term.unreachable for --noreturn-sym custom_panic:\n{cert1_nr}"
    );
    assert!(
        cert1_nr.contains("insns := [0x94000000#32]"),
        "noreturn BL block should terminate immediately without falling through into mov x0, #99:\n{cert1_nr}"
    );
}

#[test]
fn cli_v4_atom_bridge_single_and_sharded_with_tail_call_syms_and_dead_offset() {
    let dir = TestDir::new("atom_bridge_cli");
    let atoms_path = dir.path().join("AbAtoms.lean");
    let single_out = dir.path().join("AbSingleV4.lean");
    let sharded_out = dir.path().join("AbShardedV4.lean");
    let no_l2_out = dir.path().join("AbNoL2V4.lean");

    // 3-block atom:
    // 0x00: cbz x0, +20 (-> 0x14 dead)
    // 0x04: adrp x1, ro_data (reloc .adrpHi21 +4)
    // 0x08: add x1, x1, :lo12:ro_data (reloc .addLo12 +4)
    // 0x0c: add x0, x0, x2
    // 0x10: b tail_target (reloc .jump26, 2-arg callee)
    // 0x14: brk #0 (marked dead via --v4-dead-offset 0x14)
    let code = fmt_inline_bytes(&[
        0xb400_00a0, // 0x00: cbz x0, +20 (-> 0x14)
        0x9000_0001, // 0x04: adrp x1, #0
        0x9100_0021, // 0x08: add x1, x1, #0
        0x8b02_0000, // 0x0c: add x0, x0, x2
        0x1400_0000, // 0x10: b tail_target
        0xd420_0000, // 0x14: brk #0
    ]);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.AbAtoms\n\
         def ro_dataAtomId : AtomId := ⟨\"ab\", 0⟩\n\
         def tail_targetAtomId : AtomId := ⟨\"ab\", 1⟩\n\
         def ab_fnAtomId : AtomId := ⟨\"ab\", 2⟩\n\
         def ab_fnAtom : CodeAtom := {{\n\
           id := ab_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := [\n\
             {{ offset := 0x4, kind := .adrpHi21, target := .atom ro_dataAtomId 0, addend := 4 }},\n\
             {{ offset := 0x8, kind := .addLo12, target := .atom ro_dataAtomId 0, addend := 4 }},\n\
             {{ offset := 0x10, kind := .jump26, target := .atom tail_targetAtomId 0, addend := 0 }}\n\
           ]\n\
         }}\n\
         end MyPkg.Generated.AbAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    // 1. Single-file AtomBridge with L2 enabled by default.
    let out_single = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ab_fn",
            "--args",
            "x0,x1,x2",
            "--ret",
            "x0",
            "--call-sig",
            "atom:tail_targetAtomId:2:1",
            "--v4-max-callee-stack",
            "64",
            "--v4-callee-stack",
            "tail_target:32",
            "--v4-dead-offset",
            "0x14",
            "--namespace",
            "MyPkg.Generated.AbSingleV4",
            "--fn-name",
            "abFn",
            "--out",
            single_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge single");
    assert!(
        out_single.status.success(),
        "single-file --v4-atom-bridge failed:\nstderr: {}",
        String::from_utf8_lossy(&out_single.stderr)
    );
    assert!(
        !dir.path().join("AbSingleV4Cert2.lean").exists(),
        "--v4-atom-bridge must not emit a separate Cert2.lean file"
    );
    let single_lean = fs::read_to_string(&single_out).unwrap();
    assert!(single_lean.contains("public import ProofLib.Arm64.V4.Arm64AtomBridge"));
    assert!(single_lean.contains("public import ProofLib.Core.V4.L2.Raise"));
    assert!(single_lean.contains("checkArm64Atom (ab_fnAtom) abFn_ccTable abFn_hints abFn_l1 = true"));
    assert!(single_lean.contains("Term.tailCall 1 1 ["));
    assert!(single_lean.contains("stackNeed := 32"));
    assert!(single_lean.contains("maxCalleeStack := 64"));
    assert!(single_lean.contains("{ sym := 0, target := .atom ro_dataAtomId 0, addend := (4) }"));
    assert!(single_lean.contains("dead := true"));
    assert!(single_lean.contains("arm64AtomBridge_abiLowerSoundTermTpidr_syms"));
    assert!(single_lean.contains("abFn_l2"));

    // 2. Sharded AtomBridge (`--shards 2`) emits Meta + Shard0 + Shard1 + Top.
    let out_sharded = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--shards",
            "2",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ab_fn",
            "--args",
            "x0,x1,x2",
            "--ret",
            "x0",
            "--call-sig",
            "atom:tail_targetAtomId:2:1",
            "--v4-dead-offset",
            "0x14",
            "--namespace",
            "MyPkg.Generated.AbShardedV4",
            "--fn-name",
            "abFnSharded",
            "--out",
            sharded_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --shards 2");
    assert!(
        out_sharded.status.success(),
        "sharded --v4-atom-bridge failed:\nstderr: {}",
        String::from_utf8_lossy(&out_sharded.stderr)
    );
    let shard_dir = dir.path().join("AbShardedV4");
    let meta = fs::read_to_string(shard_dir.join("Meta.lean")).unwrap();
    let shard0 = fs::read_to_string(shard_dir.join("Shard0.lean")).unwrap();
    let shard1 = fs::read_to_string(shard_dir.join("Shard1.lean")).unwrap();
    let top = fs::read_to_string(&sharded_out).unwrap();
    assert!(meta.contains("abFnSharded_hints"));
    assert!(shard0.contains("checkArm64AtomBlocksSlice (ab_fnAtom)"));
    assert!(shard1.contains("checkArm64AtomBlocksSlice (ab_fnAtom)"));
    assert!(top.contains("checkArm64AtomHeader (ab_fnAtom)"));
    assert!(top.contains("checkArm64Atom_of_header_and_blocks"));
    assert!(top.contains("checkArm64AtomBlocksSlice_append"));

    // 3. `--v4-no-l2` omits `L2.Raise` and proves `<fn>_lowerSound` directly for `<fn>_l1`.
    let out_no_l2 = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--v4-no-l2",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ab_fn",
            "--args",
            "x0,x1,x2",
            "--ret",
            "x0",
            "--call-sig",
            "atom:tail_targetAtomId:2:1",
            "--v4-dead-offset",
            "0x14",
            "--namespace",
            "MyPkg.Generated.AbNoL2V4",
            "--fn-name",
            "abFnL1",
            "--out",
            no_l2_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-no-l2");
    assert!(out_no_l2.status.success());
    let no_l2_lean = fs::read_to_string(&no_l2_out).unwrap();
    assert!(!no_l2_lean.contains("ProofLib.Core.V4.L2.Raise"));
    assert!(!no_l2_lean.contains("abFnL1_l2"));
    assert!(no_l2_lean.contains(".sysv abFnL1_l1 :="));

    // 4. `--v4-no-tpidr --v4-emit-with` emits `checkAtomNoTpidr`, `*_lowerSoundWith`,
    // `*_lowerSoundNoTpidr`, and `*_lowerSoundNoTpidrWith` with zero `maxHeartbeats`.
    let no_tp_out = dir.path().join("AbNoTpidrWithV4.lean");
    let out_no_tp = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--v4-no-tpidr",
            "--v4-emit-with",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ab_fn",
            "--args",
            "x0,x1,x2",
            "--ret",
            "x0",
            "--call-sig",
            "atom:tail_targetAtomId:2:1",
            "--v4-dead-offset",
            "0x14",
            "--namespace",
            "MyPkg.Generated.AbNoTpidrWithV4",
            "--fn-name",
            "abFnNoTp",
            "--out",
            no_tp_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-no-tpidr --v4-emit-with");
    assert!(
        out_no_tp.status.success(),
        "--v4-no-tpidr --v4-emit-with failed:\nstderr: {}",
        String::from_utf8_lossy(&out_no_tp.stderr)
    );
    let no_tp_lean = fs::read_to_string(&no_tp_out).unwrap();
    assert!(!no_tp_lean.contains("maxHeartbeats"));
    assert!(no_tp_lean.contains("checkAtomNoTpidr (ab_fnAtom) abFnNoTp_hints = true"));
    assert!(no_tp_lean.contains("public theorem abFnNoTp_lowerSound\n"));
    assert!(no_tp_lean.contains("Arm64AbiLowerSoundTermNoTpidr"));
    assert!(no_tp_lean.contains("public theorem abFnNoTp_lowerSoundWith\n"));
    assert!(no_tp_lean.contains("Arm64AbiLowerSoundTermNoTpidrWith"));
    assert!(no_tp_lean.contains("FrameChunksAbLayout abFnNoTp_hints.frameSize abFnNoTp_hints.chunks"));
}

#[test]
fn direct_atom_bridge_e2e_lean_modules_match_live_cli_output() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf();
    let e2e_dir = repo_root.join("ProofLib/Arm64/Testing/V4/AtomBridgeDirectEmit");
    let atoms_path = e2e_dir.join("Atoms.lean");
    let dir = TestDir::new("atom_bridge_e2e_drift");
    let out_single = dir.path().join("BridgeDemoSingle.lean");
    let out_sharded = dir.path().join("BridgeDemoSharded.lean");
    let out_tail = dir.path().join("TailWrapSingle.lean");

    let run_cli = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
            .current_dir(&repo_root)
            .args(args)
            .output()
            .expect("run arm64-decompile");
        assert!(
            out.status.success(),
            "arm64-decompile failed:\nstderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_cli(&[
        "--v4-atom-bridge",
        "--v4-no-tpidr",
        "--v4-emit-with",
        "--atoms",
        atoms_path.to_str().unwrap(),
        "--atom",
        "bridgeDemo",
        "--args",
        "x0",
        "--ret",
        "x0",
        "--call-sig",
        "atom:helperAtomId:1:1",
        "--v4-callee-stack",
        "helper:32",
        "--namespace",
        "ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle",
        "--fn-name",
        "bridgeDemo",
        "--out",
        out_single.to_str().unwrap(),
    ]);
    assert_eq!(
        fs::read_to_string(&out_single).unwrap(),
        fs::read_to_string(e2e_dir.join("BridgeDemoSingle.lean")).unwrap(),
        "BridgeDemoSingle.lean drifted from live arm64-decompile --v4-atom-bridge output"
    );

    run_cli(&[
        "--v4-atom-bridge",
        "--v4-no-tpidr",
        "--v4-emit-with",
        "--shards",
        "2",
        "--atoms",
        atoms_path.to_str().unwrap(),
        "--atom",
        "bridgeDemo",
        "--args",
        "x0",
        "--ret",
        "x0",
        "--call-sig",
        "atom:helperAtomId:1:1",
        "--v4-callee-stack",
        "helper:32",
        "--namespace",
        "ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded",
        "--fn-name",
        "bridgeDemoSharded",
        "--out",
        out_sharded.to_str().unwrap(),
    ]);
    // Check all four sharded files (`Meta`, `Shard0`, `Shard1`, and `Top`), normalizing the
    // temp-dir inferred `module_prefix` to the checked-in `ProofLib/...` module path.
    let canon_root = fs::canonicalize(&repo_root).expect("canonicalize repo root");
    let canon_dir = fs::canonicalize(dir.path()).expect("canonicalize temp dir");
    let tmp_prefix = canon_dir
        .strip_prefix(&canon_root)
        .expect("temp dir under repo root")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().replace('-', "_"))
        .collect::<Vec<_>>()
        .join(".");
    let tmp_sharded_prefix = format!("{tmp_prefix}.BridgeDemoSharded");
    let repo_prefix = "ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded";
    let norm = |s: String| s.replace(&tmp_sharded_prefix, repo_prefix);
    assert_eq!(
        norm(fs::read_to_string(dir.path().join("BridgeDemoSharded/Meta.lean")).unwrap()),
        fs::read_to_string(e2e_dir.join("BridgeDemoSharded/Meta.lean")).unwrap(),
        "BridgeDemoSharded/Meta.lean drifted"
    );
    assert_eq!(
        norm(fs::read_to_string(dir.path().join("BridgeDemoSharded/Shard0.lean")).unwrap()),
        fs::read_to_string(e2e_dir.join("BridgeDemoSharded/Shard0.lean")).unwrap(),
        "BridgeDemoSharded/Shard0.lean drifted"
    );
    assert_eq!(
        norm(fs::read_to_string(dir.path().join("BridgeDemoSharded/Shard1.lean")).unwrap()),
        fs::read_to_string(e2e_dir.join("BridgeDemoSharded/Shard1.lean")).unwrap(),
        "BridgeDemoSharded/Shard1.lean drifted"
    );
    assert_eq!(
        norm(fs::read_to_string(&out_sharded).unwrap()),
        fs::read_to_string(e2e_dir.join("BridgeDemoSharded.lean")).unwrap(),
        "BridgeDemoSharded.lean drifted"
    );

    run_cli(&[
        "--v4-atom-bridge",
        "--v4-emit-with",
        "--atoms",
        atoms_path.to_str().unwrap(),
        "--atom",
        "tailWrap",
        "--args",
        "x0,x1,x2",
        "--ret",
        "x0",
        "--call-sig",
        "atom:tailTargetAtomId:2:1",
        "--v4-max-callee-stack",
        "64",
        "--v4-callee-stack",
        "tailTarget:32",
        "--v4-dead-offset",
        "0x14",
        "--namespace",
        "ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle",
        "--fn-name",
        "tailWrap",
        "--out",
        out_tail.to_str().unwrap(),
    ]);
    assert_eq!(
        fs::read_to_string(&out_tail).unwrap(),
        fs::read_to_string(e2e_dir.join("TailWrapSingle.lean")).unwrap(),
        "TailWrapSingle.lean drifted from live arm64-decompile --v4-atom-bridge output"
    );
}

#[test]
fn cli_v4_atom_bridge_indirect_sigs_and_no_tpidr() {
    let dir = TestDir::new("atom_bridge_ind_no_tpidr");
    let atoms_path = dir.path().join("IndAtoms.lean");
    let no_tpidr_out = dir.path().join("IndNoTpidrV4.lean");
    let tpidr_out = dir.path().join("IndTpidrV4.lean");
    let sharded_out = dir.path().join("IndShardedV4.lean");

    // 2-block atom with `ADRP+ADD` symbol ref, 3-arg `BLR x8`, and 2-arg `BLR x19`:
    // 0x00: stp x29, x30, [sp, #-0x20]!
    // 0x04: stp x20, x19, [sp, #0x10]
    // 0x08: mov x19, x3
    // 0x0c: mov x20, x4
    // 0x10: adrp x8, default_alloc
    // 0x14: add x8, x8, :lo12:default_alloc
    // 0x18: blr x8             (3 args -> 1 ret)
    // 0x1c: cbz x0, +16 (-> 0x2c)
    // 0x20: mov x1, x0
    // 0x24: mov x0, x20
    // 0x28: blr x19            (2 args -> 0 rets)
    // 0x2c: ldp x20, x19, [sp, #0x10]
    // 0x30: ldp x29, x30, [sp], #0x20
    // 0x34: ret
    let code = fmt_inline_bytes(&[
        0xa9be_7bfd, // 0x00
        0xa901_4ff4, // 0x04
        0xaa03_03f3, // 0x08
        0xaa04_03f4, // 0x0c
        0x9000_0008, // 0x10
        0x9100_0108, // 0x14
        0xd63f_0100, // 0x18: blr x8
        0xb400_0080, // 0x1c: cbz x0, +16 (-> 0x2c)
        0xaa00_03e1, // 0x20
        0xaa14_03e0, // 0x24
        0xd63f_0260, // 0x28: blr x19
        0xa941_4ff4, // 0x2c
        0xa8c2_7bfd, // 0x30
        0xd65f_03c0, // 0x34
    ]);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.IndAtoms\n\
         def ind_fnAtomId : AtomId := ⟨\"ind\", 0⟩\n\
         def ind_fnAtom : CodeAtom := {{\n\
           id := ind_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := [\n\
             {{ offset := 0x10, kind := .adrpHi21, target := .sym \"default_alloc\" false, addend := 0 }},\n\
             {{ offset := 0x14, kind := .addLo12, target := .sym \"default_alloc\" false, addend := 0 }}\n\
           ]\n\
         }}\n\
         end MyPkg.Generated.IndAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    // 1. Single-file with `--v4-no-tpidr` and per-offset `--indirect-sig`.
    let out_no_tpidr = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--v4-no-tpidr",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ind_fn",
            "--args",
            "x0,x1,x2,x3,x4",
            "--ret",
            "x0",
            "--indirect-sig",
            "0x18:3:1",
            "--indirect-sig",
            "0x28:2:0",
            "--v4-max-callee-stack",
            "128",
            "--namespace",
            "MyPkg.Generated.IndNoTpidrV4",
            "--fn-name",
            "indFn",
            "--out",
            no_tpidr_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-no-tpidr");
    assert!(
        out_no_tpidr.status.success(),
        "failed:\nstderr: {}",
        String::from_utf8_lossy(&out_no_tpidr.stderr)
    );
    let lean = fs::read_to_string(&no_tpidr_out).unwrap();
    assert!(lean.contains("indCalls := ["));
    assert!(lean.contains("{ offset := 0x18, ccId := 1, flavor := .sysv, isTail := false }"));
    assert!(lean.contains("{ offset := 0x28, ccId := 2, flavor := .sysv, isTail := false }"));
    assert!(lean.contains("public theorem indFn_no_tpidr :"));
    assert!(lean.contains("public theorem indFn_atom_no_tpidr_ok :"));
    assert!(lean.contains("Arm64AbiLowerSoundTermNoTpidr"));
    assert!(lean.contains("arm64AtomBridge_abiLowerSoundTermNoTpidr"));
    assert!(lean.contains("(hIndCalls := hIndCalls)"));
    assert!(lean.contains("(hSyms := hSyms)"));

    // 2. Single-file without `--v4-no-tpidr` (default Tpidr mode + `hSyms` + `hIndCalls`).
    let out_tpidr = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ind_fn",
            "--args",
            "x0,x1,x2,x3,x4",
            "--ret",
            "x0",
            "--indirect-sig",
            "0x18:3:1",
            "--indirect-sig",
            "0x28:2:0",
            "--namespace",
            "MyPkg.Generated.IndTpidrV4",
            "--fn-name",
            "indFnTp",
            "--out",
            tpidr_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge (Tpidr)");
    assert!(out_tpidr.status.success());
    let tp_lean = fs::read_to_string(&tpidr_out).unwrap();
    assert!(tp_lean.contains("arm64AtomBridge_abiLowerSoundTermTpidr_syms"));
    assert!(tp_lean.contains("(hIndCalls := hIndCalls)"));
    assert!(!tp_lean.contains("checkAtomNoTpidr"));

    // 3. Sharded (`--shards 2`) with `--v4-no-tpidr` shards `checkAtomNoTpidr` across
    //    `Shard0..Shard(k-1).lean` and composes them in `Top.lean` without `decide +kernel`.
    let out_sharded = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--v4-no-tpidr",
            "--shards",
            "2",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "ind_fn",
            "--args",
            "x0,x1,x2,x3,x4",
            "--ret",
            "x0",
            "--indirect-sig",
            "0x18:3:1",
            "--indirect-sig",
            "0x28:2:0",
            "--namespace",
            "MyPkg.Generated.IndShardedV4",
            "--fn-name",
            "indFnSh",
            "--out",
            sharded_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-no-tpidr --shards 2");
    assert!(out_sharded.status.success());
    let meta = fs::read_to_string(dir.path().join("IndShardedV4/Meta.lean")).unwrap();
    let shard0 = fs::read_to_string(dir.path().join("IndShardedV4/Shard0.lean")).unwrap();
    let shard1 = fs::read_to_string(dir.path().join("IndShardedV4/Shard1.lean")).unwrap();
    let top = fs::read_to_string(&sharded_out).unwrap();
    assert!(meta.contains("indCalls := ["));
    assert!(shard0.contains("public theorem indFnSh_no_tpidr_shard0 :"));
    assert!(shard0.contains("checkAtomNoTpidrBlockInsns (ind_fnAtom)"));
    assert!(shard1.contains("public theorem indFnSh_no_tpidr_shard1 :"));
    assert!(shard1.contains("checkAtomNoTpidrBlockInsns (ind_fnAtom)"));
    assert!(top.contains("private theorem indFnSh_no_tpidr_slice_append"));
    assert!(top.contains("rw [List.take_add, List.drop_drop, Nat.add_comm]"));
    assert!(top.contains("indFnSh_no_tpidr_shard0"));
    assert!(top.contains("indFnSh_no_tpidr_shard1"));
    assert!(top.contains("public theorem indFnSh_no_tpidr :"));
    assert!(top.contains("rw [← hLen, List.drop_zero, List.take_length] at hAll"));
    assert_eq!(
        top.matches("decide +kernel").count(),
        1,
        "sharded Top.lean should only use decide +kernel for atom_header_ok, not checkAtomNoTpidr"
    );
    assert!(top.contains("public theorem indFnSh_atom_no_tpidr_ok :"));
    assert!(top.contains("Arm64AbiLowerSoundTermNoTpidr"));
    assert!(top.contains("(hIndCalls := hIndCalls)"));
}

#[test]
fn cli_config_v4_synth_single_grouped_sharded_and_features() {
    let dir = TestDir::new("config_v4_synth");
    let gen_dir = dir.path().join("Generated");
    fs::create_dir_all(&gen_dir).unwrap();
    let alpha_atoms_path = gen_dir.join("AlphaAtoms.lean");
    let beta_atoms_path = gen_dir.join("BetaAtoms.lean");
    let config_path = dir.path().join("decompile.toml");
    let manifest_path = dir.path().join("out.manifest");

    // 1. `tail_alloc_fn` (AlphaAtoms): frame 48 = [local:0:32, saved:x29, saved:x30],
    //    BL helper_fn @ 0x0c, B tail_fn @ 0x20, plus unreachable cold BL @ 0x24 masked via
    //    `v4_mask_dead_calls = [0x24]`.
    let tail_alloc_code = fmt_inline_bytes(&[
        0xd100_c3ff, // 0x00: sub sp, sp, #48
        0xa902_7bfd, // 0x04: stp x29, x30, [sp, #32]
        0xf900_07e0, // 0x08: str x0, [sp, #8]
        0x9400_0000, // 0x0c: bl helper_fn
        0xf940_07e1, // 0x10: ldr x1, [sp, #8]
        0x8b01_0000, // 0x14: add x0, x0, x1
        0xa942_7bfd, // 0x18: ldp x29, x30, [sp, #32]
        0x9100_c3ff, // 0x1c: add sp, sp, #48
        0x1400_0000, // 0x20: b tail_fn
        0x9400_0000, // 0x24: dead cold bl abort_cold
    ]);

    // 2. `dispatch_fn` (AlphaAtoms): 6-insn jump table (`v4_jump_tables_ext`), `v4_data_refs`,
    //    `v4_ind_callees_ext` (BLR x1 @ 0x2c), and dead block @ 0x50.
    let dispatch_code = fmt_inline_bytes(&[
        0xd100_43ff, // 0x00: sub sp, sp, #16
        0xa900_7bfd, // 0x04: stp x29, x30, [sp]
        0xb400_0240, // 0x08: cbz x0, #0x48 (-> 0x50 dead)
        0x9000_0008, // 0x0c: adrp x8, .rodata.jt
        0x9100_0108, // 0x10: add x8, x8, :lo12:.rodata.jt
        0x7860_5909, // 0x14: ldrh w9, [x8, w0, uxtw #1]
        0x1000_006a, // 0x18: adr x10, #0xc (anchor = 0x24)
        0x8b29_a94a, // 0x1c: add x10, x10, w9, sxth #2
        0xd61f_0140, // 0x20: br x10
        0x9000_0000, // 0x24: adrp x0, g_data
        0x9100_0000, // 0x28: add x0, x0, :lo12:g_data
        0xd63f_0020, // 0x2c: blr x1
        0x1400_0005, // 0x30: b #0x14 (-> 0x44)
        0x9e63_0000, // 0x34: ucvtf d0, x0
        0x1e60_0800, // 0x38: fmul d0, d0, d0
        0x1e61_4000, // 0x3c: fneg d0, d0
        0x9e66_0000, // 0x40: fmov x0, d0
        0xa940_7bfd, // 0x44: ldp x29, x30, [sp]
        0x9100_43ff, // 0x48: add sp, sp, #16
        0xd65f_03c0, // 0x4c: ret
        0xd420_0020, // 0x50: brk #1
    ]);

    // 3. `leaf_add` (AlphaAtoms): simple leaf function grouped with a BetaAtoms CPS function.
    let leaf_code = fmt_inline_bytes(&[
        0x8b01_0000, // add x0, x0, x1
        0xd65f_03c0, // ret
    ]);

    let alpha_lean = format!(
        "namespace MyPkg.Generated.AlphaAtoms\n\
         @[expose] def tail_alloc_fnAtomId : AtomSep.ObjLink.AtomId := ⟨\"alpha.o\", 0⟩\n\
         @[expose] def tail_alloc_fnAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := tail_alloc_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{tail_alloc_code}],\n\
           relocs := [\n\
             {{ offset := 0x0c, kind := .call26, target := .sym \"widget_helper\" false, addend := 0 }},\n\
             {{ offset := 0x20, kind := .jump26, target := .sym \"widget_tail\" false, addend := 0 }},\n\
             {{ offset := 0x24, kind := .call26, target := .sym \"abort_cold\" false, addend := 0 }}\n\
           ]\n\
         }}\n\
         @[expose] def dispatch_fnAtomId : AtomSep.ObjLink.AtomId := ⟨\"alpha.o\", 1⟩\n\
         @[expose] def dispatch_fnAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := dispatch_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{dispatch_code}],\n\
           relocs := [\n\
             {{ offset := 0x0c, kind := .adrpHi21, target := .sym \".rodata.jt\" false, addend := 0 }},\n\
             {{ offset := 0x10, kind := .addLo12, target := .sym \".rodata.jt\" false, addend := 0 }},\n\
             {{ offset := 0x24, kind := .adrpHi21, target := .sym \"g_data\" false, addend := 0 }},\n\
             {{ offset := 0x28, kind := .addLo12, target := .sym \"g_data\" false, addend := 0 }}\n\
           ]\n\
         }}\n\
         @[expose] def leaf_addAtomId : AtomSep.ObjLink.AtomId := ⟨\"alpha.o\", 2⟩\n\
         @[expose] def leaf_addAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := leaf_addAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{leaf_code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.AlphaAtoms\n"
    );
    fs::write(&alpha_atoms_path, alpha_lean).unwrap();

    // 4. `beta_bfxil` (BetaAtoms): 32-bit BFXIL CPS leaf grouped into the same module as `leaf_add`.
    let beta_code = fmt_inline_bytes(&[
        0x3300_1c20, // 0x00: bfxil w0, w1, #0, #8
        0xd65f_03c0, // 0x04: ret
    ]);
    let beta_lean = format!(
        "namespace MyPkg.Generated.BetaAtoms\n\
         @[expose] def beta_bfxilAtomId : AtomSep.ObjLink.AtomId := ⟨\"beta.o\", 0⟩\n\
         @[expose] def beta_bfxilAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := beta_bfxilAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{beta_code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.BetaAtoms\n"
    );
    fs::write(&beta_atoms_path, beta_lean).unwrap();

    let toml_cfg = r#"
base_dir = "."
out_dir = "Generated"
atoms = "Generated/AlphaAtoms.lean"
atom_import = "MyPkg.Generated.AlphaAtoms"
v4_mode = "synth"
v4_module_prefix = "MyPkg"
v4_cc_table = "myCcTable"
v4_cc_entries = [
  { id = 0, gpr_args = 1, gpr_rets = 1, lean_expr = "myCc11" },
  { id = 1, gpr_args = 2, gpr_rets = 1, lean_expr = "myCc21" }
]

[[fn]]
atom = "tail_alloc_fn"
fn_name = "tailAllocFn"
out = "TailAllocV4.lean"
namespace = "MyPkg.Generated.TailAllocV4"
v4_cc_id = 0
v4_frame_size = 48
v4_max_callee_stack = 64
v4_chunks = ["local:0:32", "saved:x29", "saved:x30"]
v4_callees = [{ sym_id = 1, sym = "widget_helper", cc_id = 0, stack_need = 16 }]
v4_tail_alloc_callees = [{ sym_id = 2, sym = "widget_tail", cc_id = 0, stack_need = 32 }]
v4_mask_dead_calls = [0x24]
v4_mask_dead_calls_name = "tailAllocFn_masked"
v4_mask_dead_calls_fn = "maskDeadCallsAtom"
v4_bridge_kind = "tpidr_with_tail_alloc"
v4_expose_chunks = true
v4_expose_callees = true

[[fn]]
atom = "dispatch_fn"
fn_name = "dispatchFn"
out = "DispatchV4.lean"
namespace = "MyPkg.Generated.DispatchV4"
shards = 2
v4_cc_id = 1
v4_frame_size = 16
v4_max_callee_stack = 32
v4_chunks = ["saved:x29", "saved:x30"]
v4_data_refs = [
  { sym_id = 10, target_kind = "sym", target_name = ".rodata.jt", addend = 0 },
  { sym_id = 11, target_kind = "sym", target_name = "g_data", addend = 0 }
]
v4_ind_callees_ext = [{ off = 0x2c, cc_id = 0, stack_need = 16, flavor = "sysv" }]
v4_jump_tables_ext = [{ off = 0x0c, table_sym_id = 10, idx_reg = "w0", base_off = 0x24, arm_offs = [0x24, 0x34] }]
v4_dead_offsets = [0x50]
v4_bridge_kind = "tpidr_with"

[[fn]]
atom = "leaf_add"
fn_name = "leafAdd"
out = "GroupedV4.lean"
namespace = "MyPkg.Generated.GroupedV4"
v4_cc_id = 1
v4_bridge_kind = "no_tpidr"

[[fn]]
atom = "beta_bfxil"
atoms = "Generated/BetaAtoms.lean"
atom_import = "MyPkg.Generated.BetaAtoms"
fn_name = "betaBfxil"
out = "GroupedV4.lean"
namespace = "MyPkg.Generated.GroupedV4"
v4_mode = "cps"
v4_cc_id = 1
"#;
    fs::write(&config_path, toml_cfg).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--config",
            config_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --config (v4_mode = synth)");

    assert!(
        output.status.success(),
        "arm64-decompile --config synth failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // 1. Single-file target with tail_alloc_callees + mask_dead_calls + chunks/callees defs.
    let tail_lean = fs::read_to_string(gen_dir.join("TailAllocV4.lean")).unwrap();
    assert!(tail_lean.contains("module\n"));
    assert!(tail_lean.contains("def tailAllocFn_masked : AtomSep.ObjLink.CodeAtom :="));
    assert!(tail_lean.contains("maskDeadCallsAtom tail_alloc_fnAtom [0x24]"));
    assert!(tail_lean.contains("def tailAllocFn_chunks : List FrameChunk :="));
    assert!(tail_lean.contains("def tailAllocFn_callees : List Arm64AtomCalleeDesc :="));
    assert!(tail_lean.contains("tailAllocCallees :="));
    assert!(tail_lean.contains("public theorem tailAllocFn_lower"));

    // 2. Sharded target (`shards = 2`) with jump_tables_ext + ind_callees_ext + data_refs.
    let disp_meta = fs::read_to_string(gen_dir.join("DispatchV4/Meta.lean")).unwrap();
    let disp_s0 = fs::read_to_string(gen_dir.join("DispatchV4/Shard0.lean")).unwrap();
    let disp_s1 = fs::read_to_string(gen_dir.join("DispatchV4/Shard1.lean")).unwrap();
    let disp_top = fs::read_to_string(gen_dir.join("DispatchV4.lean")).unwrap();
    assert!(disp_meta.contains("jumpTablesExt :="));
    assert!(disp_meta.contains("arms := [2, 3]"));
    assert!(disp_meta.contains("indCalleesExt :="));
    assert!(disp_meta.contains("dataRefs :="));
    assert!(disp_s0.contains("public import MyPkg.Generated.DispatchV4.Meta"));
    assert!(disp_s1.contains("public import MyPkg.Generated.DispatchV4.Meta"));
    assert!(disp_top.contains("import MyPkg.Generated.DispatchV4.Shard0"));
    assert!(disp_top.contains("import MyPkg.Generated.DispatchV4.Shard1"));
    assert!(disp_top.contains("public theorem dispatchFn_lower"));

    // 3. Grouped mixed synth + cps module importing BOTH AlphaAtoms and BetaAtoms.
    let grouped = fs::read_to_string(gen_dir.join("GroupedV4.lean")).unwrap();
    assert!(grouped.contains("public import MyPkg.Generated.AlphaAtoms"));
    assert!(grouped.contains("public import MyPkg.Generated.BetaAtoms"));
    assert!(grouped.contains("public import ProofLib.Arm64.V4.Arm64AtomBridge"));
    assert!(grouped.contains("public import ProofLib.Arm64.V4.Arm64AtomCps"));
    assert!(grouped.contains("public theorem leafAdd_lower"));
    assert!(grouped.contains("public theorem betaBfxil_cert1"));
    assert!(grouped.contains(".insertBits .w32 0 8"));

    // 4. Out-manifest tracks EVERY generated file (single, sharded Meta + Shards + Top, grouped).
    let manifest = fs::read_to_string(&manifest_path).unwrap();
    let lines: Vec<&str> = manifest.lines().collect();
    assert_eq!(
        lines,
        vec![
            "Generated/DispatchV4.lean",
            "Generated/DispatchV4/Meta.lean",
            "Generated/DispatchV4/Shard0.lean",
            "Generated/DispatchV4/Shard1.lean",
            "Generated/GroupedV4.lean",
            "Generated/TailAllocV4.lean",
        ]
    );
}

#[test]
fn cli_config_v4_cps_sharded_invokes_adrp_bfxil_and_sym_stacks() {
    let dir = TestDir::new("config_v4_cps");
    let gen_dir = dir.path().join("Generated");
    fs::create_dir_all(&gen_dir).unwrap();
    let atoms_path = gen_dir.join("CpsAtoms.lean");
    let config_path = dir.path().join("decompile.toml");
    let manifest_path = dir.path().join("out.manifest");

    // 1. `invoke_bfxil_fn`: frame 32 = [saved, saved, local:0:16], normal call + BFXIL + invoke.
    //    0x00: stp x29, x30, [sp, #-32]!  (0xa9be_7bfd)
    //    0x04: mov x29, x1                (0xaa01_03fd)
    //    0x08: bl normal_helper           (0x9400_0000) -> v4_callees (exercises sym_callee_stacks)
    //    0x0c: bfxil w0, w29, #0, #8      (0x3300_1fa0: sf=0,opc=01,100110,N=0,immr=0,imms=7,rn=29,rd=0)
    //    0x10: bl may_throw               (0x9400_0000) -> v4_invokes (norm=0x14, lp=0x20)
    //    0x14: add x0, x0, x29            (0x8b1d_0000)
    //    0x18: ldp x29, x30, [sp], #32    (0xa8c2_7bfd)
    //    0x1c: ret                        (0xd65f_03c0)
    //    0x20: add x0, x1, x29            (0x8b1d_0020)
    //    0x24: ldp x29, x30, [sp], #32    (0xa8c2_7bfd)
    //    0x28: ret                        (0xd65f_03c0)
    let invoke_code = fmt_inline_bytes(&[
        0xa9be_7bfd,
        0xaa01_03fd,
        0x9400_0000,
        0x3300_1fa0,
        0x9400_0000,
        0x8b1d_0000,
        0xa8c2_7bfd,
        0xd65f_03c0,
        0x8b1d_0020,
        0xa8c2_7bfd,
        0xd65f_03c0,
    ]);

    // 2. `entry_off_cps`: entry_offset = 4, dead @ 0, ADRP+ADD @ 4, noreturn CPS call @ 12.
    //    0x00: brk #1
    //    0x04: adrp x0, g_rtti
    //    0x08: add x0, x0, :lo12:g_rtti
    //    0x0c: bl throw_fn
    let noreturn_code = fmt_inline_bytes(&[
        0xd420_0020,
        0x9000_0000,
        0x9100_0000,
        0x9400_0000,
    ]);

    let atoms_lean = format!(
        "namespace MyPkg.Generated.CpsAtoms\n\
         @[expose] def invoke_bfxil_fnAtomId : AtomSep.ObjLink.AtomId := ⟨\"cps.o\", 0⟩\n\
         @[expose] def invoke_bfxil_fnAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := invoke_bfxil_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{invoke_code}],\n\
           relocs := [\n\
             {{ offset := 0x08, kind := .call26, target := .sym \"normal_helper\" false, addend := 0 }},\n\
             {{ offset := 0x10, kind := .call26, target := .sym \"may_throw\" false, addend := 0 }}\n\
           ]\n\
         }}\n\
         @[expose] def entry_off_cpsAtomId : AtomSep.ObjLink.AtomId := ⟨\"cps.o\", 1⟩\n\
         @[expose] def entry_off_cpsAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := entry_off_cpsAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{noreturn_code}],\n\
           relocs := [\n\
             {{ offset := 0x04, kind := .adrpHi21, target := .sym \"g_rtti\" false, addend := 16 }},\n\
             {{ offset := 0x08, kind := .addLo12, target := .sym \"g_rtti\" false, addend := 16 }},\n\
             {{ offset := 0x0c, kind := .call26, target := .sym \"throw_fn\" false, addend := 0 }}\n\
           ]\n\
         }}\n\
         end MyPkg.Generated.CpsAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    let toml_cfg = r#"
base_dir = "."
out_dir = "Generated"
atoms = "Generated/CpsAtoms.lean"
atom_import = "MyPkg.Generated.CpsAtoms"
v4_mode = "cps"
v4_module_prefix = "MyPkg"
v4_cc_table = "cpsCcTable"
v4_cc_entries = [
  { id = 0, gpr_args = 2, gpr_rets = 1, lean_expr = "cpsCc21" },
  { id = 1, gpr_args = 1, gpr_rets = 1, lean_expr = "cpsCc11" },
  { id = 2, gpr_args = 1, invoke = true, lean_expr = "cpsInvCc1" },
  { id = 3, gpr_args = 2, gpr_rets = 0, lean_expr = "cpsThrowCc" }
]

[[fn]]
atom = "invoke_bfxil_fn"
fn_name = "invokeBfxil"
out = "InvokeBfxilV4.lean"
namespace = "MyPkg.Generated.InvokeBfxilV4"
shards = 2
v4_cc_id = 0
v4_frame_size = 32
v4_max_callee_stack = 32
v4_chunks = ["saved:x29", "saved:x30", "local:0:16"]
v4_callees = [{ sym_id = 1, sym = "normal_helper", cc_id = 1, stack_need = 16 }]
v4_invokes = [{ off = 0x10, sym_id = 2, sym = "may_throw", cc_id = 2, lp_off = 0x20 }]
v4_sym_callee_stacks = true

[[fn]]
atom = "entry_off_cps"
fn_name = "entryOffCps"
out = "EntryOffCpsV4.lean"
namespace = "MyPkg.Generated.EntryOffCpsV4"
v4_cc_id = 1
entry_offset = 4
v4_entry_arg_locs = ["x1"]
v4_entry_saved = ["x19:inReg"]
v4_adrp_syms = [{ off = 0x04, sym_id = 7, target_kind = "sym", target_name = "g_rtti", addend = 16 }]
v4_cps_calls = [{ off = 0x0c, sym_id = 9, sym = "throw_fn", cc_id = 3 }]
v4_dead_offsets = [0]
"#;
    fs::write(&config_path, toml_cfg).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--config",
            config_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --config (v4_mode = cps)");

    assert!(
        output.status.success(),
        "arm64-decompile --config cps failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let inv_meta = fs::read_to_string(gen_dir.join("InvokeBfxilV4/Meta.lean")).unwrap();
    let inv_s0 = fs::read_to_string(gen_dir.join("InvokeBfxilV4/Shard0.lean")).unwrap();
    let inv_s1 = fs::read_to_string(gen_dir.join("InvokeBfxilV4/Shard1.lean")).unwrap();
    let inv_top = fs::read_to_string(gen_dir.join("InvokeBfxilV4.lean")).unwrap();
    assert!(inv_meta.contains("invokes :="));
    assert!(inv_meta.contains("lpOff := 32"));
    assert!(inv_meta.contains(".insertBits .w32 0 8"));
    assert!(inv_s0.contains("public import MyPkg.Generated.InvokeBfxilV4.Meta"));
    assert!(inv_s1.contains("public import MyPkg.Generated.InvokeBfxilV4.Meta"));
    assert!(inv_top.contains("public theorem invokeBfxil_cert1"));
    assert!(inv_top.contains("public theorem invokeBfxil_cert1_sym"));
    assert!(inv_top.contains("checkCpsAtom_mapCalleeStacks"));

    let entry_lean = fs::read_to_string(gen_dir.join("EntryOffCpsV4.lean")).unwrap();
    assert!(entry_lean.contains("entryOff := 4"));
    assert!(entry_lean.contains("adrpSyms :="));
    assert!(entry_lean.contains("cpsCalls :="));
    assert!(entry_lean.contains(".symAddr 7 16"));
    assert!(entry_lean.contains("public theorem entryOffCps_cert1"));

    let manifest = fs::read_to_string(&manifest_path).unwrap();
    let lines: Vec<&str> = manifest.lines().collect();
    assert_eq!(
        lines,
        vec![
            "Generated/EntryOffCpsV4.lean",
            "Generated/InvokeBfxilV4.lean",
            "Generated/InvokeBfxilV4/Meta.lean",
            "Generated/InvokeBfxilV4/Shard0.lean",
            "Generated/InvokeBfxilV4/Shard1.lean",
        ]
    );
}

#[test]
fn cli_config_v4_concrete_placement_custom_blocks_init_entry_and_facts() {
    let dir = TestDir::new("config_v4_concrete");
    let gen_dir = dir.path().join("Generated");
    fs::create_dir_all(&gen_dir).unwrap();
    let atoms_path = gen_dir.join("ConcreteAtoms.lean");
    let pl_path = gen_dir.join("DemoBinPlacement.lean");
    let config_path = dir.path().join("decompile.toml");
    let manifest_path = dir.path().join("out.manifest");

    let pl_lean = r#"
namespace MyPkg.Generated.DemoBinPlacement
@[expose] def _demo_pl_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  bif Nat.beq idx 0 then 0x0000000000401000#64
  else bif Nat.beq idx 1 then 0x0000000000401100#64
  else 0#64

@[expose] def _demo_pl_symAddrBytes (nameBytes : List UInt8) : BitVec 64 :=
  bif _demo_pl_eqBytes nameBytes [102, 111, 111] then 0x0000000000402000#64
  else 0#64

@[expose] def _demo_pl_undefWeakBytes (nameBytes : List UInt8) : Bool := false

@[expose] def demoPl : AtomSep.ObjLink.LinkPlacement where
  atomAddr id := _demo_pl_atomAddrBytes id.idx id.unit.toUTF8.toList
  symAddr name := _demo_pl_symAddrBytes name.toUTF8.toList
  undefWeak name := _demo_pl_undefWeakBytes name.toUTF8.toList
  gotSlot _ := 0#64
  veneerAt _ _ := none
end MyPkg.Generated.DemoBinPlacement
"#;
    fs::write(&pl_path, pl_lean).unwrap();

    // 1. `custom_fn`: AndSpNeg16 @ 0 -> next 4, InvokeCall26 @ 4 -> norm 8 / lp 12,
    //    StopAtOff @ 8 (ret x0), lp @ 12: add x0, x0, x1; ret.
    let custom_code = fmt_inline_bytes(&[
        0xd503_201f, // 0x00: placeholder for AndSpNeg16
        0x9400_0000, // 0x04: placeholder for InvokeCall26
        0xd503_201f, // 0x08: placeholder for StopAtOff
        0x8b01_0000, // 0x0c: add x0, x0, x1
        0xd65f_03c0, // 0x10: ret
    ]);

    // 2. `suffix_fn`: mid-function entry at +4 with `v4_init_entry` and `v4_concrete_tail_ind_callees`.
    let suffix_code = fmt_inline_bytes(&[
        0xd503_201f, // 0x00: dead prefix
        0xd61f_0020, // 0x04: br x1
    ]);

    let atoms_lean = format!(
        "namespace MyPkg.Generated.ConcreteAtoms\n\
         @[expose] def custom_fnAtomId : AtomSep.ObjLink.AtomId := ⟨\"demo.o\", 0⟩\n\
         @[expose] def custom_fnAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := custom_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{custom_code}],\n\
           relocs := []\n\
         }}\n\
         @[expose] def suffix_fnAtomId : AtomSep.ObjLink.AtomId := ⟨\"demo.o\", 1⟩\n\
         @[expose] def suffix_fnAtom : AtomSep.ObjLink.CodeAtom := {{\n\
           id := suffix_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{suffix_code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.ConcreteAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    let toml_cfg = r#"
base_dir = "."
out_dir = "Generated"
atoms = "Generated/ConcreteAtoms.lean"
atom_import = "MyPkg.Generated.ConcreteAtoms"
v4_mode = "concrete"
v4_module_prefix = "MyPkg"
v4_concrete_bridge_import = "MyPkg.Proofs.ConcreteBridge"
v4_concrete_placement = "Generated/DemoBinPlacement.lean"
v4_concrete_placement_import = "MyPkg.Generated.DemoBinPlacement"
v4_cc_table = "demoCcTable"
v4_cc_entries = [
  { id = 0, gpr_args = 1, gpr_rets = 1, lean_expr = "demoCc11" },
  { id = 1, gpr_args = 1, gpr_rets = 3, lean_expr = "demoInvCc" }
]
v4_emit_facts = true

[[fn]]
atom = "custom_fn"
fn_name = "customFn"
out = "ConcreteGroupedV4.lean"
namespace = "MyPkg.Generated.ConcreteGroupedV4"
v4_cc_id = 0
v4_frame_size = 0
v4_custom_blocks = [
  { kind = "and_sp_neg16", off = 0, next_off = 4 },
  { kind = "invoke_call26", off = 4, sym_id = 5, cc_id = 1, arg_locs = ["x0"], preserved_locs = [], norm_off = 8, lp_off = 12 },
  { kind = "stop_at_off", off = 8, ret_locs = ["x0"] }
]

[[fn]]
atom = "suffix_fn"
fn_name = "suffixFn"
out = "ConcreteGroupedV4.lean"
namespace = "MyPkg.Generated.ConcreteGroupedV4"
v4_cc_id = 0
v4_frame_size = 16
v4_chunks = ["saved:x29", "saved:x30"]
v4_concrete_tail_ind_callees = [{ off = 4, sym_id = 0, cc_id = 0 }]
v4_dead_offsets = [0]
v4_init_entry = { entry_off = 4, entry_locs = ["x0", "x1"], sp_off = -16, saved = ["x19:inReg"], ret_state = "inReg", free_slots = [-16, -8] }
"#;
    fs::write(&config_path, toml_cfg).unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--config",
            config_path.to_str().unwrap(),
            "--out-manifest",
            manifest_path.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --config (v4_mode = concrete)");

    assert!(
        output.status.success(),
        "arm64-decompile --config concrete failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let lean = fs::read_to_string(gen_dir.join("ConcreteGroupedV4.lean")).unwrap();
    assert!(lean.contains("public import MyPkg.Proofs.ConcreteBridge"));
    assert!(lean.contains("public import MyPkg.Generated.DemoBinPlacement"));
    assert!(lean.contains("public import MyPkg.Generated.ConcreteAtoms"));
    assert!(lean.contains("checkConcreteAtom custom_fnAtom demoPl demoCcTable demoCc11"));
    assert!(lean.contains("customBlocks := [0, 1, 2]"));
    assert!(lean.contains("public theorem customFn_cert1"));
    assert!(lean.contains("public theorem customFn_cert2"));
    assert!(lean.contains("public theorem customFn_facts"));
    assert!(lean.contains("fnHasNoSyscall customFn_l2 = true"));
    assert!(lean.contains("fnHasNonCustomExit customFn_hints customFn_l1 = true"));
    assert!(lean.contains("checkConcreteAtom suffix_fnAtom demoPl demoCcTable demoCc11"));
    assert!(lean.contains("entryOff := 4"));
    assert!(lean.contains("entrySpOff := -16"));
    assert!(lean.contains("public theorem suffixFn_facts"));
    assert!(lean.contains("fnHasTailCall suffixFn_l1 = true"));
    assert!(lean.contains("frameChunksBytes suffixFn_hints.chunks = 16"));

    let manifest = fs::read_to_string(&manifest_path).unwrap();
    assert_eq!(manifest, "Generated/ConcreteGroupedV4.lean\n");
}

#[test]
fn cli_v4_atom_bridge_materialized_l2_sharded_and_no_store_coalesce() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf();
    let atoms_path = repo_root.join("ProofLib/Arm64/Testing/V4/AtomBridgeDirectEmit/Atoms.lean");
    let dir = TestDir::new("atom_bridge_l2_materialize");
    let out_sharded = dir.path().join("MatSharded.lean");

    let out = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .current_dir(&repo_root)
        .args([
            "--v4-atom-bridge",
            "--v4-l2-materialize",
            "--v4-no-l2-store-coalesce",
            "--shards",
            "2",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "bridgeDemo",
            "--args",
            "x0",
            "--ret",
            "x0",
            "--call-sig",
            "atom:helperAtomId:1:1",
            "--v4-callee-stack",
            "helper:32",
            "--namespace",
            "MyPkg.Generated.MatSharded",
            "--fn-name",
            "matDemo",
            "--out",
            out_sharded.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-l2-materialize");
    assert!(
        out.status.success(),
        "arm64-decompile --v4-l2-materialize failed:\nstderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let shard_dir = dir.path().join("MatSharded");
    let meta = fs::read_to_string(shard_dir.join("Meta.lean")).unwrap();
    let shard0 = fs::read_to_string(shard_dir.join("Shard0.lean")).unwrap();
    let shard1 = fs::read_to_string(shard_dir.join("Shard1.lean")).unwrap();
    let top = fs::read_to_string(&out_sharded).unwrap();

    assert!(meta.contains("public import ProofLib.Core.V4.L2.Raise"));
    assert!(meta.contains("@[expose] public def matDemo_l2Hints : ProofLib.V4.L2.L2Hints :="));
    assert!(meta.contains("storeCoalesceEnabled := false"));
    assert!(shard0.contains("@[expose] public def matDemo_l2_blk0 : V4Block :="));
    assert!(shard0.contains("public theorem matDemo_l2_shard0_ok :"));
    assert!(shard1.contains("public theorem matDemo_l2_shard1_ok :"));
    assert!(top.contains("public import "));
    assert!(top.contains("@[expose] public def matDemo_l2 : V4Fn :="));
    assert!(top.contains("public theorem matDemo_l2_checkRaise :"));
    assert!(top.contains("ProofLib.V4.L2.checkRaise_sound_term"));
}

#[test]
fn cli_v4_atom_bridge_default_max_block_insns_splits_and_zero_opts_out() {
    let dir = TestDir::new("atom_bridge_default_block_split");
    let atoms_path = dir.path().join("LongStraightAtoms.lean");
    let default_out = dir.path().join("LongDefaultV4.lean");
    let opt_out = dir.path().join("LongUnlimitedV4.lean");

    // 72-instruction straight-line block: 71× `add x0, x0, #1` (`0x9100_0400`) + `ret` (`0xd65f_03c0`).
    // Exceeds `DEFAULT_V4_ATOM_BRIDGE_MAX_BLOCK_INSNS` (64), so omitted `--v4-max-block-insns`
    // splits it into 2 blocks (64 + 8), while `--v4-max-block-insns 0` keeps 1 block (72).
    let mut words = vec![0x9100_0400u32; 71];
    words.push(0xd65f_03c0u32);
    let code = fmt_inline_bytes(&words);
    let atoms_lean = format!(
        "namespace MyPkg.Generated.LongStraightAtoms\n\
         def long_fnAtomId : AtomId := ⟨\"long\", 0⟩\n\
         def long_fnAtom : CodeAtom := {{\n\
           id := long_fnAtomId,\n\
           align := 4,\n\
           bytes := ByteArray.mk #[{code}],\n\
           relocs := []\n\
         }}\n\
         end MyPkg.Generated.LongStraightAtoms\n"
    );
    fs::write(&atoms_path, atoms_lean).unwrap();

    // 1. Default under `--v4-atom-bridge` (flag omitted) splits at 64 insns -> 2 blocks (64 + 8).
    let out_default = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "long_fn",
            "--args",
            "x0",
            "--ret",
            "x0",
            "--namespace",
            "MyPkg.Generated.LongDefaultV4",
            "--fn-name",
            "longDefault",
            "--out",
            default_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge with default block cap");
    assert!(
        out_default.status.success(),
        "default --v4-atom-bridge failed:\nstderr: {}",
        String::from_utf8_lossy(&out_default.stderr)
    );
    let default_lean = fs::read_to_string(&default_out).unwrap();
    assert!(
        default_lean.contains("insnsLen := 64") && default_lean.contains("insnsLen := 8"),
        "expected default --v4-atom-bridge cap (64) to split 72-insn block into 64 + 8:\n{default_lean}"
    );
    assert!(
        !default_lean.contains("insnsLen := 72"),
        "default --v4-atom-bridge must not leave a 72-insn block unsplit"
    );

    // 2. Explicit `--v4-max-block-insns 0` opts out -> single 72-insn block.
    let out_zero = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--v4-atom-bridge",
            "--v4-max-block-insns",
            "0",
            "--atoms",
            atoms_path.to_str().unwrap(),
            "--atom",
            "long_fn",
            "--args",
            "x0",
            "--ret",
            "x0",
            "--namespace",
            "MyPkg.Generated.LongUnlimitedV4",
            "--fn-name",
            "longUnlimited",
            "--out",
            opt_out.to_str().unwrap(),
        ])
        .output()
        .expect("run arm64-decompile --v4-atom-bridge --v4-max-block-insns 0");
    assert!(
        out_zero.status.success(),
        "explicit --v4-max-block-insns 0 failed:\nstderr: {}",
        String::from_utf8_lossy(&out_zero.stderr)
    );
    let opt_out_lean = fs::read_to_string(&opt_out).unwrap();
    assert!(
        opt_out_lean.contains("insnsLen := 72"),
        "explicit --v4-max-block-insns 0 must keep 72-insn block unsplit:\n{opt_out_lean}"
    );

    // 3. Batch `--config <toml> --v4-atom-bridge`: TOML target with explicit
    // `v4_max_block_insns = 0` (even when `v4_atom_bridge` is omitted/false in TOML)
    // must keep its explicit `0` opt-out, while an omitted target gets the default 64-insn cap.
    let toml_path = dir.path().join("decompile.toml");
    let toml_explicit_zero = dir.path().join("TomlExplicitZeroV4.lean");
    let toml_omitted = dir.path().join("TomlOmittedV4.lean");
    fs::write(
        &toml_path,
        format!(
            "base_dir = \"{}\"\n\
             atoms = \"LongStraightAtoms.lean\"\n\
             out_dir = \".\"\n\
             v4 = true\n\
             \n\
             [[fn]]\n\
             atom = \"long_fn\"\n\
             fn_name = \"tomlExplicitZero\"\n\
             args = [\"x0\"]\n\
             ret = [\"x0\"]\n\
             v4_max_block_insns = 0\n\
             out = \"TomlExplicitZeroV4.lean\"\n\
             \n\
             [[fn]]\n\
             atom = \"long_fn\"\n\
             fn_name = \"tomlOmitted\"\n\
             args = [\"x0\"]\n\
             ret = [\"x0\"]\n\
             out = \"TomlOmittedV4.lean\"\n",
            dir.path().display()
        ),
    )
    .unwrap();
    let out_cfg = Command::new(env!("CARGO_BIN_EXE_arm64-decompile"))
        .args([
            "--config",
            toml_path.to_str().unwrap(),
            "--v4-atom-bridge",
        ])
        .output()
        .expect("run arm64-decompile --config --v4-atom-bridge");
    assert!(
        out_cfg.status.success(),
        "--config --v4-atom-bridge failed:\nstderr: {}",
        String::from_utf8_lossy(&out_cfg.stderr)
    );
    let toml_zero_lean = fs::read_to_string(&toml_explicit_zero).unwrap();
    assert!(
        toml_zero_lean.contains("insnsLen := 72"),
        "TOML explicit `v4_max_block_insns = 0` must not be overridden by CLI `--v4-atom-bridge`:\n{toml_zero_lean}"
    );
    let toml_omitted_lean = fs::read_to_string(&toml_omitted).unwrap();
    assert!(
        toml_omitted_lean.contains("insnsLen := 64") && toml_omitted_lean.contains("insnsLen := 8"),
        "TOML target omitting `v4_max_block_insns` should inherit default 64 under CLI `--v4-atom-bridge`:\n{toml_omitted_lean}"
    );
}
