// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit tests for [`super`] (`trusted_extractor`) (`Role::Test`, `[TEST ONLY]`; not part of the TCB).
//!
//! Covers ELF section classification, relocation-type mapping, alignment and doc comments,
//! extern resolution and collision checks, rendering of `<ObjName>Obj.lean` literals, and
//! `SHT_GROUP` / COMDAT parsing, trimming, rejection, and `ExtractedObj.groups` emission.

use std::path::PathBuf;

use itertools::Itertools;

use super::*;
use crate::trusted_common::{
    ConfiguredExtern, ExternDecl, ExternKind, Extraction, ObjModuleMeta, SecKind,
};
use crate::untrusted_driver::{
    NeededExtern, RlibDef, check_extern_collisions, needed_externs, resolve_externs,
    resolve_externs_with_config,
};

#[test]
fn classifies_sections_by_type_and_flags() {
    let a = elf::SHF_ALLOC as u64;
    let w = elf::SHF_WRITE as u64;
    let x = elf::SHF_EXECINSTR as u64;
    let t = elf::SHF_TLS as u64;
    let ms = (elf::SHF_MERGE | elf::SHF_STRINGS) as u64;
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a | x),
        Some(SecKind::Text)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a | ms),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a | w),
        Some(SecKind::Data)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_NOBITS, a | w),
        Some(SecKind::Bss)
    );
    let relro = |n| SecKind::classify(n, elf::SHT_PROGBITS, a | w);
    assert_eq!(relro(".data.rel.ro"), Some(SecKind::Rodata));
    assert_eq!(relro(".data.rel.ro.local"), Some(SecKind::Rodata));
    assert_eq!(relro(".data.rel.ro._ZN3foo3barE"), Some(SecKind::Rodata));
    assert_eq!(relro(".data.rel"), Some(SecKind::Data));
    assert_eq!(relro(".data.rel.rodata"), Some(SecKind::Data));
    let retain = elf::SHF_GNU_RETAIN as u64;
    assert_eq!(
        SecKind::classify(".init_array", elf::SHT_INIT_ARRAY, a | w),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".init_array", elf::SHT_INIT_ARRAY, a | w | retain),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".fini_array", elf::SHT_FINI_ARRAY, a | w),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a | w | t),
        Some(SecKind::Tdata)
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_NOBITS, a | w | t),
        Some(SecKind::Tbss)
    );
    // Not allocated, COMDAT group flag, writable code, unsupported types.
    assert_eq!(SecKind::classify(".s", elf::SHT_PROGBITS, x), None);
    assert_eq!(
        SecKind::classify(".s", elf::SHT_PROGBITS, a | elf::SHF_GROUP as u64),
        None
    );
    assert_eq!(SecKind::classify(".s", elf::SHT_PROGBITS, a | w | x), None);
    assert_eq!(SecKind::classify(".s", elf::SHT_INIT_ARRAY, a), None);
    assert_eq!(
        SecKind::classify(".s", elf::SHT_INIT_ARRAY, a | w | x),
        None
    );
    assert_eq!(
        SecKind::classify(".s", elf::SHT_INIT_ARRAY, a | w | t),
        None
    );
    assert_eq!(SecKind::classify(".s", elf::SHT_NOBITS, a), None);
    assert_eq!(
        SecKind::classify(".note.gnu.property", elf::SHT_NOTE, a),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify(".note.gnu.property", elf::SHT_NOTE, a | retain),
        Some(SecKind::Rodata)
    );
    assert_eq!(SecKind::classify(".note.nonalloc", elf::SHT_NOTE, 0), None);
    assert_eq!(
        SecKind::classify(".note.writable", elf::SHT_NOTE, a | w),
        None
    );
    assert_eq!(SecKind::classify(".note.exec", elf::SHT_NOTE, a | x), None);
    assert_eq!(SecKind::classify(".note.tls", elf::SHT_NOTE, a | t), None);
    let link_order = elf::SHF_LINK_ORDER as u64;
    assert_eq!(
        SecKind::classify(".kcfi_traps", elf::SHT_PROGBITS, a | link_order),
        Some(SecKind::Rodata)
    );
    assert_eq!(
        SecKind::classify("__patchable_function_entries", elf::SHT_PROGBITS, a | w | link_order),
        Some(SecKind::Data)
    );
    assert_eq!(
        SecKind::classify(".rodata.ordered", elf::SHT_PROGBITS, a | link_order),
        Some(SecKind::Rodata)
    );
}

#[test]
fn reloc_types_map_to_lean_constructors() {
    assert_eq!(RelocType::from_r_type(283), RelocType::Call26);
    assert_eq!(
        RelocType::from_r_type(541).lean_ctor(),
        ".tlsieAdrGottprelPage21"
    );
    assert_eq!(
        RelocType::from_r_type(549).lean_ctor(),
        ".tlsleAddTprelHi12"
    );
    assert_eq!(
        RelocType::from_r_type(551).lean_ctor(),
        ".tlsleAddTprelLo12Nc"
    );
    assert_eq!(RelocType::from_r_type(999).lean_ctor(), "(.other 999)");
    assert!(RelocType::Jump26.is_branch() && !RelocType::AdrGotPage.is_branch());
    assert!(RelocType::TlsleAddTprelHi12.is_tlsle() && RelocType::TlsleAddTprelLo12Nc.is_tlsle());
}

#[test]
fn alignment_and_doc_comments() {
    assert!(check_align(1, "x").is_ok() && check_align(4096, "x").is_ok());
    assert!(check_align(3, "x").is_err() && check_align(8192, "x").is_err());
    assert_eq!(doc_safe("a -/ b /- c"), "a - / b / - c");
    assert_eq!(
        crate::trusted_common::lean_string_lit("a\"b\\c\n"),
        "\"a\\\"b\\\\c\\n\""
    );
}

fn needed(name: &str, types: &[RelocType]) -> NeededExtern {
    NeededExtern {
        raw_name: name.into(),
        name: name.into(),
        ref_types: types.iter().map(|t| t.lean_ctor()).collect(),
        all_branch: types.iter().all(|t| t.is_branch()),
        any_ldst: types.iter().any(|t| t.is_ldst()),
        any_tls: types.iter().any(|t| t.is_tlsie() || t.is_tlsle()),
        all_tls: types.iter().all(|t| t.is_tlsie() || t.is_tlsle()),
        any_branch: types.iter().any(|t| t.is_branch()),
        obj_kinds: [".notype".to_string()].into_iter().collect(),
        max_access_end: types.iter().map(|t| t.access_size()).max().unwrap_or(0),
    }
}

fn def(kind: ExternKind, size: u64) -> RlibDef {
    RlibDef {
        kind,
        size,
        align: 8,
        origin: "libx.rlib(x.o)".into(),
    }
}

#[test]
fn extern_resolution_follows_the_q1_rule() {
    let mut defs = BTreeMap::new();
    defs.insert("data".to_string(), vec![def(ExternKind::Object, 256)]);
    defs.insert("tls".to_string(), vec![def(ExternKind::Tls, 24)]);
    defs.insert(
        "f".to_string(),
        vec![def(ExternKind::Func, 12), def(ExternKind::Func, 12)],
    );
    defs.insert(
        "bad".to_string(),
        vec![def(ExternKind::Func, 12), def(ExternKind::Func, 16)],
    );
    let ok = resolve_externs(
        &[
            needed("memcpy", &[RelocType::Call26, RelocType::Jump26]),
            needed(
                "qsort_cmp",
                &[RelocType::AdrPrelPgHi21, RelocType::AddAbsLo12Nc],
            ),
            needed(
                "ext_data",
                &[RelocType::AdrPrelPgHi21, RelocType::Ldst64AbsLo12Nc],
            ),
            needed("ext_tls", &[RelocType::TlsieAdrGottprelPage21]),
            needed(
                "data",
                &[RelocType::AdrPrelPgHi21, RelocType::Ldst64AbsLo12Nc],
            ),
            needed("tls", &[RelocType::TlsieAdrGottprelPage21]),
            needed("f", &[RelocType::AdrPrelPgHi21, RelocType::AddAbsLo12Nc]),
        ],
        &defs,
    )
    .unwrap();
    let kinds = ok
        .iter()
        .map(|x| (x.name.as_str(), x.kind, x.size))
        .collect_vec();
    assert_eq!(
        kinds,
        [
            ("memcpy", ExternKind::Func, 0),
            ("qsort_cmp", ExternKind::Func, 0),
            ("ext_data", ExternKind::Object, 8),
            ("ext_tls", ExternKind::Tls, 8),
            ("data", ExternKind::Object, 256),
            ("tls", ExternKind::Tls, 24),
            ("f", ExternKind::Func, 12),
        ]
    );
    // Explicit `[[externs]]` override in `translation.toml`.
    let configured = [ConfiguredExtern {
        name: "custom_buf".into(),
        kind: ExternKind::Object,
        size: Some(64),
        align: 16,
    }];
    let custom = resolve_externs_with_config(
        &[needed(
            "custom_buf",
            &[RelocType::AdrPrelPgHi21, RelocType::AddAbsLo12Nc],
        )],
        &BTreeMap::new(),
        &configured,
    )
    .unwrap();
    assert_eq!(
        (custom[0].kind, custom[0].size, custom[0].align),
        (ExternKind::Object, 64, 16)
    );
    // Undersized `[[externs]]` entry (`size < max_access_end`) is rejected.
    let too_small = [ConfiguredExtern {
        name: "small_buf".into(),
        kind: ExternKind::Object,
        size: Some(4),
        align: 8,
    }];
    assert!(
        resolve_externs_with_config(
            &[needed(
                "small_buf",
                &[RelocType::AdrPrelPgHi21, RelocType::Ldst64AbsLo12Nc]
            )],
            &BTreeMap::new(),
            &too_small,
        )
        .is_err()
    );
    // Mixed branch + ldst or mixed tls + non-tls without definition; conflicting definitions; kind mismatch.
    assert!(
        resolve_externs(
            &[needed(
                "nodef",
                &[RelocType::Call26, RelocType::Ldst64AbsLo12Nc]
            )],
            &defs
        )
        .is_err()
    );
    assert!(resolve_externs(&[needed("bad", &[RelocType::Call26])], &defs).is_err());
    assert!(resolve_externs(&[needed("data", &[RelocType::Call26])], &defs).is_err());
    assert!(resolve_externs(&[needed("tls", &[RelocType::AdrGotPage])], &defs).is_err());
    assert!(resolve_externs(&[needed("f", &[RelocType::Ldst8AbsLo12Nc])], &defs).is_err());
}

fn sym(name: &str, kind: SymKind, bind: SymBind, sec: SymSection) -> ObjSymbol {
    ObjSymbol {
        name: name.into(),
        raw_name: format!("raw_{name}"),
        kind,
        bind,
        vis: 0,
        sec,
        value: 0,
        size: 4,
    }
}

fn tiny_object() -> ObjObject {
    let text = ObjSection {
        name: ".text.f".into(),
        sh_type: elf::SHT_PROGBITS,
        sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
        addr: 0,
        align: 4,
        entsize: 0,
        size: 8,
        file_offset: 0x40,
        bytes: vec![0; 8],
        relocs: vec![ObjReloc {
            offset: 4,
            rtype: RelocType::Call26,
            sym: 2,
            addend: -4,
        }],
        elf_index: 3,
    };
    let bss = ObjSection {
        name: ".bss.x".into(),
        sh_type: elf::SHT_NOBITS,
        sh_flags: (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
        addr: 0,
        align: 8,
        entsize: 0,
        size: 16,
        file_offset: 0,
        bytes: vec![],
        relocs: vec![],
        elf_index: 4,
    };
    ObjObject {
        name: "demo".into(),
        sections: vec![text, bss],
        symbols: vec![
            sym("", SymKind::Notype, SymBind::Local, SymSection::Undef),
            sym("f", SymKind::Func, SymBind::Global, SymSection::Sec(0)),
            sym("g", SymKind::Notype, SymBind::Global, SymSection::Undef),
        ],
        groups: vec![],
        elf_bytes: vec![1, 2, 3],
    }
}

#[test]
fn needed_externs_and_collisions() {
    let o = tiny_object();
    let n = needed_externs(std::slice::from_ref(&o)).unwrap();
    assert_eq!(n.len(), 1);
    assert_eq!(n[0].raw_name, "raw_g");
    assert!(n[0].all_branch);
    assert!(check_name_collisions(&[o.clone(), o.clone()]).is_err());
    assert!(check_name_collisions(std::slice::from_ref(&o)).is_ok());
    let clash = ExternDecl {
        name: "f".into(),
        raw_name: "raw_f2".into(),
        kind: ExternKind::Func,
        size: 0,
        align: 1,
        origin: String::new(),
    };
    assert!(check_extern_collisions(std::slice::from_ref(&o), &[clash]).is_err());
}

#[test]
fn renders_extracted_obj_literal() {
    let meta = ObjModuleMeta {
        obj_name: "demo".into(),
        obj_file: PathBuf::from("/out/G/DemoObj.lean"),
        namespace_prefix: "Ns".into(),
        title: "demo".into(),
        license_header: vec!["Header v -/".into()],
    };
    let ex = Extraction {
        objects: vec![tiny_object()],
        externs: vec![],
        provenance: vec![],
    };
    let ((lean_path, out), (bin_path, bin_bytes)) =
        crate::trusted_extractor::emit_extracted_obj_lean_module(&meta, &ex);
    assert_eq!(lean_path, PathBuf::from("/out/G/DemoExtractedObj.lean"));
    assert_eq!(bin_path, PathBuf::from("/out/G/DemoExtractedObj.bin"));
    assert_eq!(bin_bytes.len(), 8);
    assert!(out.contains("Header v - /"));
    assert!(out.contains("public import Arm64.Trusted.Object.Labels"));
    assert!(out.contains("def demoExtractedObjs : List Obj.ExtractedObj :="));
    assert!(out.contains("include_bytes% \"DemoExtractedObj.bin\" 0 8"));
    assert!(out.trim_end().ends_with("end Ns"));
}

#[test]
fn disambiguates_local_v0_global_and_multiversion_extern_collisions() {
    let mk_sym =
        |name: &str, raw_name: &str, kind: SymKind, bind: SymBind, sec: SymSection| -> ObjSymbol {
            ObjSymbol {
                name: name.into(),
                raw_name: raw_name.into(),
                kind,
                bind,
                vis: 0,
                sec,
                value: 0,
                size: 4,
            }
        };

    let fmt_demangled = "<codec::Message as core::fmt::Debug>::fmt";
    let v0_raw_0 = "_RNvXNvXs5_NtCs123_5codec7MessageNtNtCs456_4core3fmt5Debug3fmt";
    let v0_raw_1 = "_RNvXs_NvXs5_NtCs123_5codec7MessageNtNtCs456_4core3fmt5Debug3fmt";
    let v0_raw_2 = "_RNvXs0_NvXs5_NtCs123_5codec7MessageNtNtCs456_4core3fmt5Debug3fmt";

    let hb_demangled = "<hashbrown::raw::Fallibility>::capacity_overflow";
    let hb_raw_015 = "_RNvMNtCsf73KMPtv2x3_9hashbrown3rawNtB2_11Fallibility17capacity_overflow";
    let hb_raw_017 = "_RNvMNtCsjpftf2Xl72v_9hashbrown3rawNtB2_11Fallibility17capacity_overflow";

    let local_dup = "<alloc::raw_vec::RawVecInner>::finish_grow";

    let obj_a = ObjObject {
        name: "crate_a".into(),
        sections: vec![ObjSection {
            elf_index: 1,
            name: ".text".into(),
            sh_type: elf::SHT_PROGBITS,
            sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
            addr: 0,
            align: 4,
            entsize: 0,
            size: 16,
            file_offset: 64,
            bytes: vec![0; 16],
            relocs: vec![
                ObjReloc {
                    offset: 0,
                    rtype: RelocType::Call26,
                    sym: 6,
                    addend: 0,
                },
                ObjReloc {
                    offset: 4,
                    rtype: RelocType::Call26,
                    sym: 7,
                    addend: 0,
                },
            ],
        }],
        symbols: vec![
            mk_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef),
            // Unique local symbol: must keep its original name unchanged.
            mk_sym(
                "unique_local_helper",
                "_RNvCs111_7crate_a19unique_local_helper",
                SymKind::Func,
                SymBind::Local,
                SymSection::Sec(0),
            ),
            // Intra- and cross-object colliding local symbols.
            mk_sym(
                local_dup,
                "_RNvMNtCs222_5alloc7raw_vecNtB2_11RawVecInner11finish_grow",
                SymKind::Func,
                SymBind::Local,
                SymSection::Sec(0),
            ),
            // Intra-crate v0 disambiguated globals.
            mk_sym(
                fmt_demangled,
                v0_raw_0,
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
            ),
            mk_sym(
                fmt_demangled,
                v0_raw_1,
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
            ),
            mk_sym(
                fmt_demangled,
                v0_raw_2,
                SymKind::Func,
                SymBind::Global,
                SymSection::Sec(0),
            ),
            // Multi-version crate externs referenced by relocations.
            mk_sym(
                hb_demangled,
                hb_raw_015,
                SymKind::Func,
                SymBind::Global,
                SymSection::Undef,
            ),
            mk_sym(
                hb_demangled,
                hb_raw_017,
                SymKind::Func,
                SymBind::Global,
                SymSection::Undef,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let obj_b = ObjObject {
        name: "crate_b".into(),
        sections: vec![ObjSection {
            elf_index: 1,
            name: ".text".into(),
            sh_type: elf::SHT_PROGBITS,
            sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
            addr: 0,
            align: 4,
            entsize: 0,
            size: 8,
            file_offset: 64,
            bytes: vec![0; 8],
            relocs: vec![
                ObjReloc {
                    offset: 0,
                    rtype: RelocType::Call26,
                    sym: 2,
                    addend: 0,
                },
                ObjReloc {
                    offset: 4,
                    rtype: RelocType::Call26,
                    sym: 3,
                    addend: 0,
                },
            ],
        }],
        symbols: vec![
            mk_sym("", "", SymKind::Notype, SymBind::Local, SymSection::Undef),
            // Cross-object local collision with `obj_a`.
            mk_sym(
                local_dup,
                "_RNvMNtCs222_5alloc7raw_vecNtB2_11RawVecInner11finish_grow",
                SymKind::Func,
                SymBind::Local,
                SymSection::Sec(0),
            ),
            // Undefined reference to the second v0 global defined in `obj_a`.
            mk_sym(
                fmt_demangled,
                v0_raw_1,
                SymKind::Func,
                SymBind::Global,
                SymSection::Undef,
            ),
            // Undefined reference to `hb_raw_017` (same raw_name as sym 7 in `obj_a`).
            mk_sym(
                hb_demangled,
                hb_raw_017,
                SymKind::Func,
                SymBind::Global,
                SymSection::Undef,
            ),
        ],
        groups: vec![],
        elf_bytes: vec![],
    };

    let mut objects = vec![obj_a, obj_b];
    disambiguate_symbol_names(&mut objects);
    check_name_collisions(&objects).unwrap();

    // Unique local symbol is untouched.
    assert_eq!(objects[0].symbols[1].name, "unique_local_helper");
    // Colliding local symbols are deterministically disambiguated.
    assert_eq!(objects[0].symbols[2].name, format!("{local_dup} [local#1]"));
    assert_eq!(objects[1].symbols[1].name, format!("{local_dup} [local#2]"));

    // v0 globals get distinct names, and `obj_b`'s undef ref to `v0_raw_1` matches `obj_a`'s def.
    assert_eq!(objects[0].symbols[3].name, fmt_demangled);
    assert_eq!(objects[0].symbols[4].name, format!("{fmt_demangled}#1"));
    assert_eq!(objects[0].symbols[5].name, format!("{fmt_demangled}#2"));
    assert_eq!(objects[1].symbols[2].name, format!("{fmt_demangled}#1"));

    // Multi-version externs get distinct names consistently across objects, and `v0_raw_1`
    // is recognized as defined in `obj_a` (so only the two hashbrown symbols are needed externs).
    let needed = needed_externs(&objects).unwrap();
    assert_eq!(needed.len(), 2);
    assert_eq!(needed[0].raw_name, hb_raw_015);
    assert_eq!(needed[0].name, hb_demangled);
    assert_eq!(needed[1].raw_name, hb_raw_017);
    assert_eq!(needed[1].name, format!("{hb_demangled}#1"));
    assert_eq!(objects[1].symbols[3].name, format!("{hb_demangled}#1"));

    let externs = resolve_externs(&needed, &BTreeMap::new()).unwrap();
    check_extern_collisions(&objects, &externs).unwrap();
}

#[test]
fn extracted_obj_emits_raw_names_sections_relocs_and_nobits() {
    use crate::trusted_common::{Extraction, ObjModuleMeta};

    let mut obj = ObjObject {
        name: "sample_crate".into(),
        sections: vec![
            ObjSection {
                name: ".text._ZN6sample3run17h111E".into(),
                sh_type: elf::SHT_PROGBITS,
                sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
                addr: 0,
                align: 4,
                entsize: 0,
                size: 8,
                file_offset: 0,
                bytes: vec![0x00, 0x00, 0x00, 0x94, 0xc0, 0x03, 0x5f, 0xd6],
                relocs: vec![
                    ObjReloc {
                        offset: 0,
                        rtype: RelocType::Call26,
                        sym: 3,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 4,
                        rtype: RelocType::None,
                        sym: 0,
                        addend: 0,
                    },
                    ObjReloc {
                        offset: 4,
                        rtype: RelocType::Other(999),
                        sym: 3,
                        addend: -4,
                    },
                ],
                elf_index: 1,
            },
            ObjSection {
                name: ".data.rel.ro..Lanon.1".into(),
                sh_type: elf::SHT_PROGBITS,
                sh_flags: (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
                addr: 0,
                align: 8,
                entsize: 0,
                size: 8,
                file_offset: 0,
                bytes: vec![1, 2, 3, 4, 5, 6, 7, 8],
                relocs: vec![],
                elf_index: 2,
            },
            ObjSection {
                name: ".bss..LSTORAGE".into(),
                sh_type: elf::SHT_NOBITS,
                sh_flags: (elf::SHF_ALLOC | elf::SHF_WRITE) as u64,
                addr: 0,
                align: 16,
                entsize: 0,
                size: 32,
                file_offset: 0,
                bytes: vec![],
                relocs: vec![],
                elf_index: 3,
            },
        ],
        symbols: vec![
            ObjSymbol {
                name: String::new(),
                raw_name: String::new(),
                kind: SymKind::Notype,
                bind: SymBind::Local,
                vis: 0,
                sec: SymSection::Undef,
                value: 0,
                size: 0,
            },
            ObjSymbol {
                name: "sample::run".into(),
                raw_name: "_ZN6sample3run17h111E".into(),
                kind: SymKind::Func,
                bind: SymBind::Global,
                vis: 0,
                sec: SymSection::Sec(0),
                value: 0,
                size: 8,
            },
            ObjSymbol {
                name: "sample::STORAGE.0".into(),
                raw_name: "_ZN6sample7STORAGE17h222E.0".into(),
                kind: SymKind::Object,
                bind: SymBind::Local,
                vis: 0,
                sec: SymSection::Sec(2),
                value: 0,
                size: 32,
            },
            ObjSymbol {
                name: "memcpy".into(),
                raw_name: "memcpy".into(),
                kind: SymKind::Notype,
                bind: SymBind::Weak,
                vis: 0,
                sec: SymSection::Undef,
                value: 0,
                size: 0,
            },
            ObjSymbol {
                name: "sample.rs".into(),
                raw_name: "sample.rs".into(),
                kind: SymKind::File,
                bind: SymBind::Local,
                vis: 0,
                sec: SymSection::Abs,
                value: 0,
                size: 0,
            },
        ],
        groups: vec![],
        elf_bytes: vec![],
    };
    let mut objs = vec![obj.clone()];
    disambiguate_symbol_names(&mut objs);
    obj = objs.pop().unwrap();
    let ex = Extraction {
        objects: vec![obj],
        externs: vec![],
        provenance: vec![],
    };
    let meta = ObjModuleMeta {
        obj_name: "sample".into(),
        obj_file: std::path::PathBuf::from("CaseStudies/Sample/Generated/SampleObj.lean"),
        namespace_prefix: "CaseStudies.Sample".into(),
        title: "`sample`".into(),
        license_header: vec![],
    };
    let ((lean_path, lean_src), (bin_path, bin_bytes)) = emit_extracted_obj_lean_module(&meta, &ex);
    assert_eq!(
        lean_path,
        std::path::PathBuf::from("CaseStudies/Sample/Generated/SampleExtractedObj.lean")
    );
    assert_eq!(
        bin_path,
        std::path::PathBuf::from("CaseStudies/Sample/Generated/SampleExtractedObj.bin")
    );
    assert_eq!(bin_bytes.len(), 16);
    assert_eq!(
        &bin_bytes[..8],
        &[0x00, 0x00, 0x00, 0x94, 0xc0, 0x03, 0x5f, 0xd6]
    );
    assert_eq!(&bin_bytes[8..16], &[1, 2, 3, 4, 5, 6, 7, 8]);
    assert!(lean_src.contains("public import Arm64.Trusted.Object.Labels"));
    assert!(lean_src.contains("public import Arm64.Trusted.Surface.IncludeBytes"));
    assert!(lean_src.contains("include_bytes% \"SampleExtractedObj.bin\" 0 8"));
    assert!(lean_src.contains("include_bytes% \"SampleExtractedObj.bin\" 8 8"));
    assert!(lean_src.contains("readOnly := false"));
    assert!(lean_src.contains(
        "bytes := [], size := 32, align := 16, isExec := false, readOnly := false, isNobits := true"
    ));
    assert!(lean_src.contains("{ off := 0x0, kind := some .call26, symIdx := 3 }"));
    assert!(lean_src.contains("{ off := 0x4, kind := none, symIdx := 3, addend := -4 }"));
    assert!(lean_src.contains(
        "rawName := \"_ZN6sample7STORAGE17h222E.0\", name := \"sample::STORAGE.0\", sec := .sec 2, value := 0x0, size := 32, kind := .object, bind := .local"
    ));
    assert!(lean_src.contains(
        "rawName := \"memcpy\", name := \"memcpy\", sec := .undef, value := 0x0, size := 0, kind := .other, bind := .weak"
    ));
    assert!(lean_src.contains("rawName := \"sample.rs\", name := \"sample.rs\", sec := .other"));
    assert!(lean_src.contains("  groups := []\n"));
    assert!(
        lean_src
            .contains("def sampleExtractedObjs : List Obj.ExtractedObj := [sampleExtractedObj0]")
    );
}

#[test]
fn extracted_obj_emitter_has_zero_untrusted_edges() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let emitter_src =
        std::fs::read_to_string(manifest_dir.join("src/trusted_extractor/extracted_obj.rs"))
            .unwrap();
    for forbidden in ["untrusted_", "trusted_linker", "link_with_layout"] {
        assert!(
            !emitter_src.contains(forbidden),
            "extracted_obj.rs must not reference `{forbidden}` anywhere"
        );
    }
    let common_src =
        std::fs::read_to_string(manifest_dir.join("src/trusted_common/mod.rs")).unwrap();
    for (idx, line) in common_src.lines().enumerate() {
        let code = line.split("//").next().unwrap_or("");
        for forbidden in ["untrusted_", "trusted_linker", "link_with_layout"] {
            assert!(
                !code.contains(forbidden),
                "trusted_common/mod.rs:{} references `{forbidden}`: {line}",
                idx + 1
            );
        }
    }
}

// ---------------------------------------------------------------------------
// COMDAT section groups (`SHT_GROUP`)
// ---------------------------------------------------------------------------

/// Relocatable AArch64 ELF with a plain `.text` and one `.text.<sig>` section per entry of
/// `comdats`, each in its own `GRP_COMDAT` group whose signature is a weak function `<sig>`
/// (or the section symbol, with an empty `.strtab` name, when `<sig>` is empty).
fn comdat_elf(comdats: &[&str]) -> Vec<u8> {
    use object::write::{Comdat, Object, Symbol, SymbolSection};
    use object::{
        Architecture, BinaryFormat, ComdatKind, Endianness, SectionKind, SymbolFlags, SymbolKind,
        SymbolScope,
    };
    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let text = obj.add_section(Vec::new(), b".text".to_vec(), SectionKind::Text);
    obj.append_section_data(text, &[0xc0, 0x03, 0x5f, 0xd6], 4);
    for sig in comdats {
        let name = format!(".text.{sig}");
        let sec = obj.add_section(Vec::new(), name.into_bytes(), SectionKind::Text);
        obj.append_section_data(sec, &[0xc0, 0x03, 0x5f, 0xd6], 4);
        let symbol = if sig.is_empty() {
            obj.section_symbol(sec)
        } else {
            obj.add_symbol(Symbol {
                name: sig.as_bytes().to_vec(),
                value: 0,
                size: 4,
                kind: SymbolKind::Text,
                scope: SymbolScope::Linkage,
                weak: true,
                section: SymbolSection::Section(sec),
                flags: SymbolFlags::None,
            })
        };
        obj.add_comdat(Comdat { kind: ComdatKind::Any, symbol, sections: vec![sec] });
    }
    obj.write().unwrap()
}

/// File offsets of the `SHT_GROUP` sections' data in `elf`, in section header order.
fn group_data_offsets(elf: &[u8]) -> Vec<usize> {
    let e = parse_elf_rel(elf).unwrap();
    e.sections
        .iter()
        .filter(|sh| sh.sh_type(e.endian) == elf::SHT_GROUP)
        .map(|sh| sh.sh_offset(e.endian) as usize)
        .collect()
}

fn sec_index(o: &ObjObject, name: &str) -> usize {
    o.sections.iter().position(|s| s.name == name).unwrap()
}

#[test]
fn comdat_groups_are_parsed_and_emitted() {
    let o = parse_object("c", comdat_elf(&["foo", "bar"])).unwrap();
    let foo = sec_index(&o, ".text.foo");
    let bar = sec_index(&o, ".text.bar");
    assert_eq!(
        o.groups,
        vec![
            ComdatGroup { signature: "foo".into(), is_comdat: true, sections: vec![foo] },
            ComdatGroup { signature: "bar".into(), is_comdat: true, sections: vec![bar] },
        ]
    );
    let ex = Extraction { objects: vec![o], externs: vec![], provenance: vec![] };
    let meta = ObjModuleMeta {
        obj_name: "c".into(),
        obj_file: PathBuf::from("CaseStudies/C/Generated/CObj.lean"),
        namespace_prefix: "CaseStudies.C".into(),
        title: "`c`".into(),
        license_header: vec![],
    };
    let (src, _) = render_extracted_obj_module(&meta, "CExtractedObj.bin", &ex);
    assert!(src.contains(&format!(
        "  groups := [\n    {{ signature := \"foo\", members := [{foo}] }},\n    \
         {{ signature := \"bar\", members := [{bar}] }}]\n"
    )));
}

#[test]
fn objects_without_groups_emit_empty_groups() {
    let o = parse_object("c", comdat_elf(&[])).unwrap();
    assert!(o.groups.is_empty());
    let ex = Extraction { objects: vec![o], externs: vec![], provenance: vec![] };
    let meta = ObjModuleMeta {
        obj_name: "c".into(),
        obj_file: PathBuf::from("CObj.lean"),
        namespace_prefix: "C".into(),
        title: "`c`".into(),
        license_header: vec![],
    };
    let (src, _) = render_extracted_obj_module(&meta, "CExtractedObj.bin", &ex);
    assert!(src.contains("  groups := []\n"));
}

#[test]
fn trim_keeps_comdat_signature_of_dropped_group() {
    let elf = comdat_elf(&["foo"]);
    let text = {
        let e = parse_elf_rel(&elf).unwrap();
        e.sections
            .enumerate()
            .find(|(_, sh)| section_name(&e, sh).unwrap() == ".text")
            .unwrap()
            .0
            .0
    };
    let trim = Trim { keep: BTreeSet::from([text]), local_suffix: String::new() };
    let o = parse_object_with("c", elf, Some(&trim)).unwrap();
    assert_eq!(o.sections.len(), 1);
    assert_eq!(
        o.groups,
        vec![ComdatGroup { signature: "foo".into(), is_comdat: true, sections: vec![] }]
    );
}

#[test]
fn rejects_unsupported_group_flags() {
    let mut elf = comdat_elf(&["foo"]);
    let off = group_data_offsets(&elf)[0];
    elf[off..off + 4].copy_from_slice(&2u32.to_le_bytes());
    let err = parse_object("c", elf).unwrap_err().to_string();
    assert!(err.contains("unsupported flags"), "{err}");
}

#[test]
fn accepts_non_comdat_group_without_emitting_it() {
    let mut elf = comdat_elf(&["foo"]);
    let off = group_data_offsets(&elf)[0];
    elf[off..off + 4].copy_from_slice(&0u32.to_le_bytes());
    let o = parse_object("c", elf).unwrap();
    assert_eq!(o.groups.len(), 1);
    assert!(!o.groups[0].is_comdat);
    let ex = Extraction { objects: vec![o], externs: vec![], provenance: vec![] };
    let meta = ObjModuleMeta {
        obj_name: "c".into(),
        obj_file: PathBuf::from("CObj.lean"),
        namespace_prefix: "C".into(),
        title: "`c`".into(),
        license_header: vec![],
    };
    let (src, _) = render_extracted_obj_module(&meta, "CExtractedObj.bin", &ex);
    assert!(src.contains("  groups := []\n"));
}

#[test]
fn comdat_group_with_empty_signature_is_kept_as_is() {
    // `lld` keys COMDAT dedup on the raw signature name, including `""`.
    let o = parse_object("c", comdat_elf(&[""])).unwrap();
    assert_eq!(o.groups.len(), 1);
    assert_eq!(o.groups[0].signature, "");
    assert!(o.groups[0].is_comdat);
}

#[test]
fn rejects_section_in_two_groups() {
    let mut elf = comdat_elf(&["foo", "bar"]);
    let offs = group_data_offsets(&elf);
    let first_member: [u8; 4] = elf[offs[0] + 4..offs[0] + 8].try_into().unwrap();
    elf[offs[1] + 4..offs[1] + 8].copy_from_slice(&first_member);
    let err = parse_object("c", elf).unwrap_err().to_string();
    assert!(err.contains("more than one SHT_GROUP"), "{err}");
}

#[test]
fn parse_object_keeps_alloc_note_and_skips_non_alloc_note() {
    // Allocated read-only `SHT_NOTE` sections (such as `.note.gnu.property`, emitted with
    // `-mbranch-protection=standard`) are placed in a read-only `PT_LOAD` segment by the linker
    // and loaded by the OS, so `parse_object` retains them as `SecKind::Rodata`. Non-allocated
    // `SHT_NOTE` sections remain ignored.
    use object::write::{Object, Symbol, SymbolSection};
    use object::{
        Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind, SymbolFlags, SymbolKind,
        SymbolScope,
    };

    let code: Vec<u8> = [0xd503_233fu32, 0xd503_23bfu32, 0xd65f_03c0u32] // paciasp; autiasp; ret
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    // NT_GNU_PROPERTY_TYPE_0 with GNU_PROPERTY_AARCH64_FEATURE_1_AND = BTI | PAC.
    let note: Vec<u8> = [
        4u32,
        16,
        5,
        0x0055_4e47, // namesz, descsz, type, "GNU\0"
        0xc000_0000,
        4,
        3,
        0, // pr_type, pr_datasz, BTI | PAC, padding
    ]
    .iter()
    .flat_map(|w| w.to_le_bytes())
    .collect();

    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let text = obj.add_section(Vec::new(), b".text.entry".to_vec(), SectionKind::Text);
    obj.append_section_data(text, &code, 4);
    obj.add_symbol(Symbol {
        name: b"entry".to_vec(),
        value: 0,
        size: code.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let note_sec = obj.add_section(
        Vec::new(),
        b".note.gnu.property".to_vec(),
        SectionKind::Note,
    );
    obj.section_mut(note_sec).flags = SectionFlags::Elf {
        sh_flags: elf::SHF_ALLOC as u64,
    };
    obj.append_section_data(note_sec, &note, 8);
    let non_alloc_note = obj.add_section(
        Vec::new(),
        b".note.nonalloc".to_vec(),
        SectionKind::Note,
    );
    obj.section_mut(non_alloc_note).flags = SectionFlags::Elf { sh_flags: 0 };
    obj.append_section_data(non_alloc_note, &[1, 2, 3, 4], 4);
    let elf_bytes = obj.write().unwrap();

    // Confirm the raw ELF carries both an allocated and a non-allocated `SHT_NOTE` section.
    let raw = parse_elf_rel(&elf_bytes).unwrap();
    assert!(
        raw.sections.iter().any(|sh| {
            section_name(&raw, sh).unwrap() == ".note.gnu.property"
                && sh.sh_type(raw.endian) == elf::SHT_NOTE
                && (sh.sh_flags(raw.endian) & elf::SHF_ALLOC as u64) != 0
        }),
        "fixture must carry an SHF_ALLOC SHT_NOTE .note.gnu.property section"
    );
    assert!(
        raw.sections.iter().any(|sh| {
            section_name(&raw, sh).unwrap() == ".note.nonalloc"
                && sh.sh_type(raw.endian) == elf::SHT_NOTE
                && (sh.sh_flags(raw.endian) & elf::SHF_ALLOC as u64) == 0
        }),
        "fixture must carry a non-alloc SHT_NOTE .note.nonalloc section"
    );

    let o = parse_object("bti", elf_bytes).unwrap();
    assert_eq!(o.sections.len(), 2);
    assert_eq!(o.sections[0].name, ".text.entry");
    assert_eq!(o.sections[0].bytes, code);
    assert_eq!(o.sections[1].name, ".note.gnu.property");
    assert_eq!(o.sections[1].sh_type, elf::SHT_NOTE);
    assert_eq!(o.sections[1].kind(), Some(SecKind::Rodata));
    assert_eq!(o.sections[1].align, 8);
    assert_eq!(o.sections[1].bytes, note);

    let ex = Extraction { objects: vec![o], externs: vec![], provenance: vec![] };
    let meta = ObjModuleMeta {
        obj_name: "bti".into(),
        obj_file: PathBuf::from("BtiObj.lean"),
        namespace_prefix: "Bti".into(),
        title: "`bti`".into(),
        license_header: vec![],
    };
    let (src, bin) = render_extracted_obj_module(&meta, "BtiExtractedObj.bin", &ex);
    assert!(src.contains("name := \".note.gnu.property\""));
    assert!(src.contains("isExec := false, readOnly := true, isNobits := false"));
    assert!(!src.contains(".note.nonalloc"));
    assert_eq!(&bin[code.len()..], note.as_slice());
}

#[test]
fn parse_object_keeps_alloc_link_order_sections() {
    // Allocated `SHF_LINK_ORDER` sections (e.g. `.kcfi_traps`, `__patchable_function_entries`)
    // are placed into `PT_LOAD` segments by the linker and loaded by the OS, so `parse_object`
    // retains them faithfully without section-name filtering.
    use object::write::{Object, Symbol, SymbolSection};
    use object::{
        Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind, SymbolFlags, SymbolKind,
        SymbolScope,
    };

    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let text = obj.add_section(Vec::new(), b".text.entry".to_vec(), SectionKind::Text);
    let code: [u8; 4] = 0xd65f_03c0u32.to_le_bytes(); // ret
    obj.append_section_data(text, &code, 4);
    obj.add_symbol(Symbol {
        name: b"entry".to_vec(),
        value: 0,
        size: 4,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let traps = obj.add_section(Vec::new(), b".kcfi_traps".to_vec(), SectionKind::ReadOnlyData);
    obj.section_mut(traps).flags = SectionFlags::Elf {
        sh_flags: (elf::SHF_ALLOC | elf::SHF_LINK_ORDER) as u64,
    };
    let trap_bytes: [u8; 4] = [0x00, 0x00, 0x00, 0x00];
    obj.append_section_data(traps, &trap_bytes, 4);

    let pfe = obj.add_section(
        Vec::new(),
        b"__patchable_function_entries".to_vec(),
        SectionKind::Data,
    );
    obj.section_mut(pfe).flags = SectionFlags::Elf {
        sh_flags: (elf::SHF_ALLOC | elf::SHF_WRITE | elf::SHF_LINK_ORDER) as u64,
    };
    let pfe_bytes: [u8; 8] = [0; 8];
    obj.append_section_data(pfe, &pfe_bytes, 8);

    let elf_bytes = obj.write().unwrap();
    let o = parse_object("kcfi_lo", elf_bytes).unwrap();
    assert_eq!(o.sections.len(), 3);
    assert_eq!(o.sections[0].name, ".text.entry");
    assert_eq!(o.sections[1].name, ".kcfi_traps");
    assert_eq!(o.sections[1].kind(), Some(SecKind::Rodata));
    assert_eq!(o.sections[1].bytes, trap_bytes);
    assert_eq!(o.sections[2].name, "__patchable_function_entries");
    assert_eq!(o.sections[2].kind(), Some(SecKind::Data));
    assert_eq!(o.sections[2].bytes, pfe_bytes);
}

#[test]
fn parse_object_skips_gcc_except_table_only_when_allow_exceptions_is_set() {
    use object::write::{Object, Symbol, SymbolSection};
    use object::{
        Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind, SymbolFlags, SymbolKind,
        SymbolScope,
    };

    let mut obj = Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let text = obj.add_section(vec![], b".text.fn".to_vec(), SectionKind::Text);
    obj.append_section_data(text, &0xd65f03c0u32.to_le_bytes(), 4);
    obj.add_symbol(Symbol {
        name: b"entry".to_vec(),
        value: 0,
        size: 4,
        kind: SymbolKind::Text,
        scope: SymbolScope::Linkage,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let lsda = obj.add_section(
        vec![],
        b".gcc_except_table.fn".to_vec(),
        SectionKind::ReadOnlyData,
    );
    obj.section_mut(lsda).flags = SectionFlags::Elf { sh_flags: elf::SHF_ALLOC as u64 };
    obj.append_section_data(lsda, &[0xff, 0xff, 0x01, 0x00], 4);
    let elf_bytes = obj.write().unwrap();

    let err = parse_object("exc", elf_bytes.clone()).unwrap_err().to_string();
    assert!(err.contains(".gcc_except_table.fn"), "{err}");

    let o = parse_object_with_opts("exc", elf_bytes, None, true).unwrap();
    assert_eq!(o.sections.len(), 1);
    assert_eq!(o.sections[0].name, ".text.fn");
}

// ---------------------------------------------------------------------------
// Relocation section formats (`SHT_RELA`, `SHT_CREL`, `SHT_REL`, unknown)
// ---------------------------------------------------------------------------

fn write_uleb128(out: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut byte = (val & 0x7f) as u8;
        val >>= 7;
        if val != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if val == 0 {
            break;
        }
    }
}

fn write_sleb128(out: &mut Vec<u8>, mut val: i64) {
    loop {
        let byte = (val & 0x7f) as u8;
        val >>= 7;
        let done = (val == 0 && (byte & 0x40) == 0) || (val == -1 && (byte & 0x40) != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            break;
        }
    }
}

/// Encode compact ELF relocations (`SHT_CREL`) per the gABI CREL specification.
fn encode_crel(entries: &[(u64, u32, u32, i64)], shift: u8, is_rela: bool) -> Vec<u8> {
    assert!(shift <= 3);
    let mut out = Vec::new();
    let header =
        ((entries.len() as u64) << 3) | if is_rela { 4 } else { 0 } | u64::from(shift);
    write_uleb128(&mut out, header);
    let flag_bits = if is_rela { 3u8 } else { 2u8 };
    let mut cur_off = 0u64;
    let mut cur_sym = 0u32;
    let mut cur_type = 0u32;
    let mut cur_addend = 0i64;
    for &(off, sym, rtype, addend) in entries {
        let raw_delta = off.wrapping_sub(cur_off);
        assert_eq!(raw_delta & ((1u64 << shift) - 1), 0);
        let delta_off = raw_delta >> shift;
        let mut flags = 0u8;
        if sym != cur_sym {
            flags |= 1 << 0;
        }
        if rtype != cur_type {
            flags |= 1 << 1;
        }
        if is_rela && addend != cur_addend {
            flags |= 1 << 2;
        }
        let low_bits = 7 - flag_bits;
        let rem = delta_off >> low_bits;
        let mut first = flags | (((delta_off as u8) << flag_bits) & 0x7f);
        if rem != 0 {
            first |= 0x80;
        }
        out.push(first);
        if rem != 0 {
            write_uleb128(&mut out, rem);
        }
        if flags & (1 << 0) != 0 {
            write_sleb128(&mut out, i64::from(sym.wrapping_sub(cur_sym) as i32));
        }
        if flags & (1 << 1) != 0 {
            write_sleb128(&mut out, i64::from(rtype.wrapping_sub(cur_type) as i32));
        }
        if is_rela && flags & (1 << 2) != 0 {
            write_sleb128(&mut out, addend.wrapping_sub(cur_addend));
        }
        cur_off = off;
        cur_sym = sym;
        cur_type = rtype;
        cur_addend = addend;
    }
    out
}

/// Build a synthetic little-endian ELF64 AArch64 `ET_REL` containing:
/// - sec 1: `.text.entry` (global `entry`, 24 bytes; first 8 bytes carry an implicit addend `8`
///   to exercise issue #8),
/// - sec 2: `.rodata.tbl` (local `tbl`, 32 bytes),
/// - sec 3: `.debug_info` (non-allocated, 16 bytes),
/// - sec 4: custom relocation/info-link section targeting either `.text.entry` (when
///   `target_text` is true) or `.debug_info` (when false),
/// - symbols: 0 = null, 1 = local `tbl` (in `.rodata.tbl`), 2 = global `entry` (in `.text.entry`),
///   3 = undef global `ext_fn`.
fn synthetic_reloc_elf(
    rel_sec_name: &[u8],
    rel_sh_type: u32,
    rel_sh_flags: u64,
    rel_entsize: u64,
    rel_bytes: &[u8],
    target_text: bool,
) -> Vec<u8> {
    use object::write::elf::{FileHeader, SectionHeader, Sym, Writer};

    // `.text.entry`: 24 bytes, embedding an implicit addend of 8 in the first u64 slot.
    let mut text_bytes = vec![0u8; 24];
    text_bytes[0..8].copy_from_slice(&8u64.to_le_bytes());
    let rodata_bytes = vec![0xabu8; 32];
    let debug_bytes = vec![0xcd; 16];

    let mut buf = Vec::new();
    let mut w = Writer::new(Endianness::Little, true, &mut buf);
    w.reserve_file_header();
    w.reserve_null_section_index();

    let text_name = w.add_section_name(b".text.entry");
    let text_idx = w.reserve_section_index();
    let ro_name = w.add_section_name(b".rodata.tbl");
    let ro_idx = w.reserve_section_index();
    let dbg_name = w.add_section_name(b".debug_info");
    let dbg_idx = w.reserve_section_index();
    let rel_name = w.add_section_name(rel_sec_name);
    let _rel_idx = w.reserve_section_index();
    let symtab_idx = w.reserve_symtab_section_index();
    w.reserve_strtab_section_index();
    w.reserve_shstrtab_section_index();

    let tbl_sym_name = w.add_string(b"tbl");
    let entry_sym_name = w.add_string(b"entry");
    let ext_sym_name = w.add_string(b"ext_fn");
    w.reserve_null_symbol_index();
    w.reserve_symbol_index(Some(ro_idx));
    w.reserve_symbol_index(Some(text_idx));
    w.reserve_symbol_index(None);

    let text_off = w.reserve(text_bytes.len(), 4);
    let ro_off = w.reserve(rodata_bytes.len(), 8);
    let dbg_off = w.reserve(debug_bytes.len(), 1);
    let rel_off = w.reserve(rel_bytes.len(), 8);
    w.reserve_symtab();
    w.reserve_strtab();
    w.reserve_shstrtab();
    w.reserve_section_headers();

    w.write_file_header(&FileHeader {
        os_abi: elf::ELFOSABI_NONE,
        abi_version: 0,
        e_type: elf::ET_REL,
        e_machine: elf::EM_AARCH64,
        e_entry: 0,
        e_flags: 0,
    })
    .unwrap();
    w.write_align(4);
    w.write(&text_bytes);
    w.write_align(8);
    w.write(&rodata_bytes);
    w.write(&debug_bytes);
    w.write_align(8);
    w.write(rel_bytes);

    w.write_null_symbol();
    // sym 1: local `tbl` in `.rodata.tbl`
    w.write_symbol(&Sym {
        name: Some(tbl_sym_name),
        section: Some(ro_idx),
        st_info: (elf::STB_LOCAL << 4) | elf::STT_OBJECT,
        st_other: elf::STV_DEFAULT,
        st_shndx: 0,
        st_value: 0,
        st_size: rodata_bytes.len() as u64,
    });
    // sym 2: global `entry` in `.text.entry`
    w.write_symbol(&Sym {
        name: Some(entry_sym_name),
        section: Some(text_idx),
        st_info: (elf::STB_GLOBAL << 4) | elf::STT_FUNC,
        st_other: elf::STV_DEFAULT,
        st_shndx: 0,
        st_value: 0,
        st_size: text_bytes.len() as u64,
    });
    // sym 3: undef global `ext_fn`
    w.write_symbol(&Sym {
        name: Some(ext_sym_name),
        section: None,
        st_info: (elf::STB_GLOBAL << 4) | elf::STT_NOTYPE,
        st_other: elf::STV_DEFAULT,
        st_shndx: elf::SHN_UNDEF,
        st_value: 0,
        st_size: 0,
    });
    w.write_strtab();
    w.write_shstrtab();

    w.write_null_section_header();
    w.write_section_header(&SectionHeader {
        name: Some(text_name),
        sh_type: elf::SHT_PROGBITS,
        sh_flags: (elf::SHF_ALLOC | elf::SHF_EXECINSTR) as u64,
        sh_addr: 0,
        sh_offset: text_off as u64,
        sh_size: text_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 4,
        sh_entsize: 0,
    });
    w.write_section_header(&SectionHeader {
        name: Some(ro_name),
        sh_type: elf::SHT_PROGBITS,
        sh_flags: elf::SHF_ALLOC as u64,
        sh_addr: 0,
        sh_offset: ro_off as u64,
        sh_size: rodata_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 8,
        sh_entsize: 0,
    });
    w.write_section_header(&SectionHeader {
        name: Some(dbg_name),
        sh_type: elf::SHT_PROGBITS,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: dbg_off as u64,
        sh_size: debug_bytes.len() as u64,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 1,
        sh_entsize: 0,
    });
    w.write_section_header(&SectionHeader {
        name: Some(rel_name),
        sh_type: rel_sh_type,
        sh_flags: rel_sh_flags,
        sh_addr: 0,
        sh_offset: rel_off as u64,
        sh_size: rel_bytes.len() as u64,
        sh_link: symtab_idx.0,
        sh_info: if target_text { text_idx.0 } else { dbg_idx.0 },
        sh_addralign: 8,
        sh_entsize: rel_entsize,
    });
    w.write_symtab_section_header(2); // null + 1 local (`tbl`)
    w.write_strtab_section_header();
    w.write_shstrtab_section_header();
    assert_eq!(w.reserved_len(), w.len());
    buf
}

fn encode_rela64(entries: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 24);
    for &(off, sym, rtype, addend) in entries {
        out.extend_from_slice(&off.to_le_bytes());
        let r_info = ((u64::from(sym)) << 32) | u64::from(rtype);
        out.extend_from_slice(&r_info.to_le_bytes());
        out.extend_from_slice(&addend.to_le_bytes());
    }
    out
}

fn encode_rel64(entries: &[(u64, u32, u32)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 16);
    for &(off, sym, rtype) in entries {
        out.extend_from_slice(&off.to_le_bytes());
        let r_info = ((u64::from(sym)) << 32) | u64::from(rtype);
        out.extend_from_slice(&r_info.to_le_bytes());
    }
    out
}

#[test]
fn parse_object_and_closure_decode_sht_crel_explicit_addends() {
    use crate::untrusted_driver::root_section_closure;

    let entries = [
        (0u64, 1u32, elf::R_AARCH64_ADR_PREL_PG_HI21, 16i64),
        (4u64, 1u32, elf::R_AARCH64_ADD_ABS_LO12_NC, -4i64),
        (12u64, 3u32, elf::R_AARCH64_CALL26, 0i64),
    ];
    let rela_elf = synthetic_reloc_elf(
        b".rela.text.entry",
        elf::SHT_RELA,
        elf::SHF_INFO_LINK as u64,
        24,
        &encode_rela64(&entries),
        true,
    );
    let crel_elf = synthetic_reloc_elf(
        b".crel.text.entry",
        elf::SHT_CREL,
        elf::SHF_INFO_LINK as u64,
        1,
        &encode_crel(&entries, 2, true),
        true,
    );

    let obj_rela = parse_object("demo", rela_elf.clone()).unwrap();
    let obj_crel = parse_object("demo", crel_elf.clone()).unwrap();
    assert_eq!(obj_crel.sections, obj_rela.sections);
    assert_eq!(obj_crel.symbols, obj_rela.symbols);
    assert_eq!(
        obj_crel.sections[0].relocs,
        vec![
            ObjReloc {
                offset: 0,
                rtype: RelocType::AdrPrelPgHi21,
                sym: 1,
                addend: 16,
            },
            ObjReloc {
                offset: 4,
                rtype: RelocType::AddAbsLo12Nc,
                sym: 1,
                addend: -4,
            },
            ObjReloc {
                offset: 12,
                rtype: RelocType::Call26,
                sym: 3,
                addend: 0,
            },
        ]
    );

    // `root_section_closure` follows local symbol `tbl` through `SHT_CREL` just like `SHT_RELA`.
    let roots = vec!["entry".to_string()];
    let keep_rela = root_section_closure(&rela_elf, &roots).unwrap();
    let keep_crel = root_section_closure(&crel_elf, &roots).unwrap();
    assert_eq!(keep_crel, keep_rela);
    assert_eq!(keep_crel, BTreeSet::from([1usize, 2usize]));

    // Empty explicit-addend `SHT_CREL` (header `0x04`) decodes cleanly with zero relocs.
    let empty_crel = synthetic_reloc_elf(
        b".crel.text.entry",
        elf::SHT_CREL,
        elf::SHF_INFO_LINK as u64,
        1,
        &encode_crel(&[], 0, true),
        true,
    );
    let obj_empty = parse_object("empty", empty_crel).unwrap();
    assert!(obj_empty.sections[0].relocs.is_empty());
}

#[test]
fn rejects_sht_rel_implicit_addends_fail_closed() {
    use crate::untrusted_driver::root_section_closure;

    // Regression test for implicit `SHT_REL` addends (e.g. `8` stored in `.text.entry[0..8]`):
    // both `parse_object` and `root_section_closure` must fail closed instead of dropping the
    // addend to `0`.
    let rel_bytes = encode_rel64(&[(0, 1, elf::R_AARCH64_ABS64)]);
    let elf_text = synthetic_reloc_elf(
        b".rel.text.entry",
        elf::SHT_REL,
        elf::SHF_INFO_LINK as u64,
        16,
        &rel_bytes,
        true,
    );
    let err = parse_object("rel_bug", elf_text.clone()).unwrap_err().to_string();
    assert!(err.contains("SHT_REL"), "{err}");
    let err_closure = root_section_closure(&elf_text, &["entry".to_string()])
        .unwrap_err()
        .to_string();
    assert!(err_closure.contains("SHT_REL"), "{err_closure}");

    // Also fail closed even when `SHF_INFO_LINK` is omitted on `SHT_REL`.
    let elf_no_flag = synthetic_reloc_elf(
        b".rel.text.entry",
        elf::SHT_REL,
        0,
        16,
        &rel_bytes,
        true,
    );
    assert!(parse_object("rel_noflag", elf_no_flag).is_err());

    // An `SHT_REL` targeting a non-extracted section (`.debug_info`) is still ignored.
    let elf_debug = synthetic_reloc_elf(
        b".rel.debug_info",
        elf::SHT_REL,
        elf::SHF_INFO_LINK as u64,
        16,
        &rel_bytes,
        false,
    );
    let ok = parse_object("rel_dbg", elf_debug).unwrap();
    assert!(ok.sections[0].relocs.is_empty());
}

#[test]
fn rejects_sht_crel_implicit_addends_and_malformed_crel_fail_closed() {
    use crate::untrusted_driver::root_section_closure;

    // Implicit-addend `SHT_CREL` (`is_rela == false`) must fail closed.
    let implicit_crel = encode_crel(&[(0, 1, elf::R_AARCH64_ABS64, 0)], 0, false);
    let elf = synthetic_reloc_elf(
        b".crel.text.entry",
        elf::SHT_CREL,
        elf::SHF_INFO_LINK as u64,
        1,
        &implicit_crel,
        true,
    );
    let err = parse_object("crel_rel", elf.clone()).unwrap_err().to_string();
    assert!(err.contains("SHT_CREL"), "{err}");
    assert!(root_section_closure(&elf, &["entry".to_string()]).is_err());

    // 0-byte `SHT_CREL` fails closed.
    let empty_bytes = synthetic_reloc_elf(
        b".crel.text.entry",
        elf::SHT_CREL,
        elf::SHF_INFO_LINK as u64,
        1,
        &[],
        true,
    );
    assert!(parse_object("crel_empty", empty_bytes).is_err());

    // Absurd header count (`1_000_000_000`) in a tiny section fails closed without OOM.
    let mut bogus_header = Vec::new();
    write_uleb128(&mut bogus_header, (1_000_000_000u64 << 3) | 4);
    bogus_header.extend_from_slice(&[0u8; 4]);
    let bogus_elf = synthetic_reloc_elf(
        b".crel.text.entry",
        elf::SHT_CREL,
        elf::SHF_INFO_LINK as u64,
        1,
        &bogus_header,
        true,
    );
    let err = parse_object("crel_bogus", bogus_elf).unwrap_err().to_string();
    assert!(err.contains("exceeding section size"), "{err}");
}

#[test]
fn rejects_unrecognized_relocation_and_info_link_sections_fail_closed() {
    use crate::untrusted_driver::root_section_closure;

    for (sec_name, sh_type, sh_flags) in [
        (b".relr.text.entry".as_slice(), elf::SHT_RELR, 0u64),
        (
            b".rela.android".as_slice(),
            elf::SHT_ANDROID_RELA,
            elf::SHF_INFO_LINK as u64,
        ),
        (
            b".xrel.text.entry".as_slice(),
            0x4000_0099u32,
            elf::SHF_INFO_LINK as u64,
        ),
    ] {
        let elf = synthetic_reloc_elf(sec_name, sh_type, sh_flags, 1, &[0u8; 8], true);
        let err = parse_object("unk_rel", elf.clone()).unwrap_err().to_string();
        assert!(err.contains("unsupported relocation"), "{err}");
        let err_closure = root_section_closure(&elf, &["entry".to_string()])
            .unwrap_err()
            .to_string();
        assert!(err_closure.contains("unsupported relocation"), "{err_closure}");
    }

    // An unrecognized `SHF_INFO_LINK` section targeting non-extracted `.debug_info` is ignored.
    let elf_dbg = synthetic_reloc_elf(
        b".xrel.debug_info",
        0x4000_0099,
        elf::SHF_INFO_LINK as u64,
        1,
        &[0u8; 8],
        false,
    );
    assert!(parse_object("unk_dbg", elf_dbg).is_ok());
}

#[test]
fn clang_aarch64_sht_crel_matches_sht_rela_end_to_end() {
    use std::process::Command;
    use crate::untrusted_driver::root_section_closure;

    let Ok(clang) = which::which("clang") else {
        eprintln!("skipping clang SHT_CREL fixture test: clang not found");
        return;
    };

    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("sample.c");
    let rela_o = tmp.path().join("sample_rela.o");
    let crel_o = tmp.path().join("sample_crel.o");
    std::fs::write(
        &src,
        "extern int ext_fn(int);\n\
         static const int tbl[8] = {10, 20, 30, 40, 50, 60, 70, 80};\n\
         __attribute__((noinline)) static int helper(int x) {\n\
           return tbl[(x + 2) & 7] + ext_fn(x);\n\
         }\n\
         int entry(int x) { return helper(x) + tbl[3]; }\n",
    )
    .unwrap();

    let common_args = [
        "--target=aarch64-linux-gnu",
        "-O2",
        "-ffunction-sections",
        "-fdata-sections",
        "-c",
    ];
    let st_rela = Command::new(&clang)
        .args(common_args)
        .arg(&src)
        .arg("-o")
        .arg(&rela_o)
        .output()
        .unwrap();
    if !st_rela.status.success() {
        eprintln!(
            "skipping clang SHT_CREL fixture test: clang cannot cross-compile aarch64: {}",
            String::from_utf8_lossy(&st_rela.stderr)
        );
        return;
    }
    let st_crel = Command::new(&clang)
        .args(common_args)
        .args(["-Wa,--crel", "-Wa,--allow-experimental-crel"])
        .arg(&src)
        .arg("-o")
        .arg(&crel_o)
        .output()
        .unwrap();
    if !st_crel.status.success() {
        eprintln!(
            "skipping clang SHT_CREL fixture test: clang does not support -Wa,--crel: {}",
            String::from_utf8_lossy(&st_crel.stderr)
        );
        return;
    }

    let rela_bytes = std::fs::read(&rela_o).unwrap();
    let crel_bytes = std::fs::read(&crel_o).unwrap();

    // Verify the CREL object genuinely uses `SHT_CREL` and has zero `SHT_RELA` sections.
    let raw_crel = parse_elf_rel(&crel_bytes).unwrap();
    assert!(
        raw_crel
            .sections
            .iter()
            .any(|sh| sh.sh_type(raw_crel.endian) == elf::SHT_CREL),
        "clang -Wa,--crel fixture must contain at least one SHT_CREL section"
    );
    assert!(
        raw_crel
            .sections
            .iter()
            .all(|sh| sh.sh_type(raw_crel.endian) != elf::SHT_RELA),
        "clang -Wa,--crel fixture should not contain SHT_RELA sections"
    );

    let obj_rela = parse_object("sample", rela_bytes.clone()).unwrap();
    let obj_crel = parse_object("sample", crel_bytes.clone()).unwrap();
    assert!(
        obj_crel.sections.iter().any(|s| !s.relocs.is_empty()),
        "CREL object must yield non-empty decoded relocations"
    );
    let sec_tuple = |o: &ObjObject| {
        o.sections
            .iter()
            .map(|s| {
                (
                    s.name.clone(),
                    s.sh_type,
                    s.sh_flags,
                    s.size,
                    s.bytes.clone(),
                    s.relocs.clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(sec_tuple(&obj_crel), sec_tuple(&obj_rela));
    assert_eq!(obj_crel.symbols, obj_rela.symbols);

    // `root_section_closure` + trimmed `parse_object_with` must also match identically.
    let roots = vec!["entry".to_string()];
    let keep_rela = root_section_closure(&rela_bytes, &roots).unwrap();
    let keep_crel = root_section_closure(&crel_bytes, &roots).unwrap();
    assert_eq!(keep_crel, keep_rela);
    assert!(
        keep_crel.len() >= 2,
        "closure of `entry` should keep local helper/rodata sections too: {keep_crel:?}"
    );
    let trim_rela = Trim {
        keep: keep_rela,
        local_suffix: " [t]".into(),
    };
    let trim_crel = Trim {
        keep: keep_crel,
        local_suffix: " [t]".into(),
    };
    let trimmed_rela = parse_object_with("sample", rela_bytes, Some(&trim_rela)).unwrap();
    let trimmed_crel = parse_object_with("sample", crel_bytes, Some(&trim_crel)).unwrap();
    assert_eq!(sec_tuple(&trimmed_crel), sec_tuple(&trimmed_rela));
    assert_eq!(trimmed_crel.symbols, trimmed_rela.symbols);
}
