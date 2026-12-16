/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Shared `CodeAtom` Views for Out-of-Source `MuslRust` V4 Synthesis (`MuslAtomViews`)

Tiny derived `CodeAtom` views (sliced prefixes, merged `.init`/`.fini` prolog+epilog, and
per-site relocation-disambiguated views) imported by both the `.gitignore`d synthesized
certificate modules under `VerifiedLibraries.MuslRust.Generated.*` and the placement-generic
lowering wrappers under `VerifiedLibraries.MuslRust.Proofs.V4.*`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open AtomSep.ObjLink VerifiedLibraries.MuslRust

public section

/-- Live 60-byte prefix (`+0x00 .. +0x3c`) of `sigaltstackAtom` carrying only the live `.call26`
    relocation to `__syscall_ret` at `+0x30`. -/
@[expose] def sigaltstackLiveAtom : CodeAtom :=
  { id := sigaltstackAtom.id
    align := sigaltstackAtom.align
    bytes := sigaltstackAtom.bytes.take 60
    relocs := [{ offset := 0x30, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 }] }

/-- Per-site `.call26` disambiguated view of `libc_sigactionAtom` splitting its two `memcpy`
    call sites (`0x138`, `0x1a0`) for independent veneer masking. -/
@[expose] def splitMemcpyReloc (r : RelocSite) : RelocSite :=
  if r.offset == 0x138 then { r with target := .sym "__memcpy_138" false }
  else if r.offset == 0x1a0 then { r with target := .sym "__memcpy_1a0" false }
  else r

/-- Disambiguated `CodeAtom` view of `libc_sigactionAtom`. -/
@[expose] def libcSigactionSplitAtom : CodeAtom :=
  { libc_sigactionAtom with relocs := libc_sigactionAtom.relocs.map splitMemcpyReloc }

/-- Dead-call masked view of `stdio_exitAtom` disambiguating the dead `close_file` call at `0x1c`. -/
@[expose] def stdio_exitNoLoopAtom : CodeAtom :=
  { stdio_exitAtom with
    relocs := stdio_exitAtom.relocs.map fun r =>
      if r.offset == 0x1c then { r with target := .sym "__dead_close_file_1c" false } else r }

/-- Merged 4-instruction `_init` atom (`crti.o` `initAtom` + `crtn.o` `crtn_init_s3Atom`). -/
@[expose] def initMergedAtom : CodeAtom :=
  { id := initAtom.id
    bytes := initAtom.bytes ++ crtn_init_s3Atom.bytes
    relocs := []
    align := initAtom.align }

/-- Merged 4-instruction `_fini` atom (`crti.o` `finiAtom` + `crtn.o` `crtn_fini_s4Atom`). -/
@[expose] def finiMergedAtom : CodeAtom :=
  { id := finiAtom.id
    bytes := finiAtom.bytes ++ crtn_fini_s4Atom.bytes
    relocs := []
    align := finiAtom.align }

/-- Dead-call masked view of `do_initAtom` disambiguating the dead call at `0x30`. -/
@[expose] def doInitLiveAtom : CodeAtom :=
  { do_initAtom with
    relocs := do_initAtom.relocs.map fun r =>
      if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true } else r }

/-- Dead-call masked view of `do_finiAtom` disambiguating dead calls at `0x30`, `0x4c`, `0x64`. -/
@[expose] def doFiniLiveAtom : CodeAtom :=
  { do_finiAtom with
    relocs := do_finiAtom.relocs.map fun r =>
      if r.offset == 0x30 then { r with target := .sym "__dead_0x30" true }
      else if r.offset == 0x4c then { r with target := .sym "__dead_0x4c" true }
      else if r.offset == 0x64 then { r with target := .sym "__dead_0x64" true }
      else r }

/-- Reloc-disambiguated view of `mmapAtom` separating its two dead `___errno_location` call
    sites (`0x7c`, `0x94`). -/
@[expose] def mmapMaskAtom : CodeAtom :=
  { mmapAtom with
    relocs := mmapAtom.relocs.map fun r =>
      if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
      else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
      else r }

end -- public section

end VerifiedLibraries.MuslRust.V4
