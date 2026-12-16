/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Surface.IncludeBytes
import ProofLib.Process.FastElf

/-!
# Stress & Edge-Case Regression Tests for `fastDataBytesSorted` (`ProofLib.Testing.FastDataBytesSortedTest`)

- **Layer / Role**: Untrusted regression test (`ProofLib:Testing`).
- **Purpose**: Exercises `fastDataBytesSorted`, `fastRelocsNonDec`, `fastMatchN`, and
  `fastDataBytesLoop` on:
  1. A `68,000`-byte ROData atom with `4,250` strictly sorted `.abs64` relocations (`16`-byte
     stride), verifying bounded kernel recursion depth (`maxRecDepth 2000`), fast kernel checking,
     low peak RSS (`< 2 GiB`), and negative tamper rejection on both the last relocation and the
     final literal byte.
  2. Edge cases: `.abs32`, `.prel32`, duplicate/overlapping relocation offsets, out-of-bounds
     relocation offsets, a `4,096`-byte strided literal gap (`fastMatchN`), and unsorted
     relocations (`fastDataBytesLoop` fallback).
  3. Strict standard-axiom verification (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false

namespace ProofLib.Testing.FastDataBytesSortedTest

open Arm64 AtomSep.ObjLink

private def hdrBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 0x02#8, 0x01#8, 0x01#8, 0x00#8] ++
  List.replicate 8 0#8 ++
  Arm64.leBytes16 2#16 ++ Arm64.leBytes16 183#16 ++ Arm64.leBytes32 1#32 ++
  Arm64.leBytes64 0x401000#64 ++ Arm64.leBytes64 64#64 ++ Arm64.leBytes64 0#64 ++
  Arm64.leBytes32 0#32 ++ Arm64.leBytes16 64#16 ++ Arm64.leBytes16 56#16 ++
  Arm64.leBytes16 1#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16 ++
  Arm64.leBytes32 1#32 ++ Arm64.leBytes32 4#32 ++
  Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0x400000#64 ++ Arm64.leBytes64 0x400000#64 ++
  Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x40000#64 ++ Arm64.leBytes64 0x1000#64

private def ptLoads : List ParsedPtLoad :=
  [{ pFlags := 4, pOffset := 0, pVaddr := 0x400000, pFilesz := 0x40000, pMemsz := 0x40000 }]

private theorem phdr_valid : ParsedPhdrValid hdrBytes 1 ptLoads :=
  fastParsedPhdrValid_sound (by exact_refl_true)

/-! ## `68,000`-Byte / `4,250`-Relocation Stress Fixture -/

private def prependAtomEntry0 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x01#8 0x11#8 0x22#8 0x33#8 0x44#8 0x55#8 0x66#8 0x77#8 t

private def prependAtomEntry1 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

/-- Target address `0x410000` (addend `0`) followed by 8 literal bytes. -/
private def prependSliceEntry0 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x00#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x01#8 0x11#8 0x22#8 0x33#8 0x44#8 0x55#8 0x66#8 0x77#8 t

/-- Target address `0x410018` (addend `24`) followed by 8 literal bytes. -/
private def prependSliceEntry1 (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x18#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

private def prependSliceEntry1TamperedReloc (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x19#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x78#8 t

private def prependSliceEntry1TamperedLit (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x18#8 0x00#8 0x41#8 0x00#8 0x00#8 0x00#8 0x00#8 0x00#8
    0x02#8 0x12#8 0x23#8 0x34#8 0x45#8 0x56#8 0x67#8 0x79#8 t

private def prependAtomPair  (t : List (BitVec 8)) : List (BitVec 8) := prependAtomEntry0 (prependAtomEntry1 t)
private def prependSlicePair (t : List (BitVec 8)) : List (BitVec 8) := prependSliceEntry0 (prependSliceEntry1 t)

private def prependAtomPairs2    (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPair (prependAtomPair t)
private def prependAtomPairs4    (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs2 (prependAtomPairs2 t)
private def prependAtomPairs8    (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs4 (prependAtomPairs4 t)
private def prependAtomPairs16   (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs8 (prependAtomPairs8 t)
private def prependAtomPairs32   (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs16 (prependAtomPairs16 t)
private def prependAtomPairs64   (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs32 (prependAtomPairs32 t)
private def prependAtomPairs128  (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs64 (prependAtomPairs64 t)
private def prependAtomPairs256  (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs128 (prependAtomPairs128 t)
private def prependAtomPairs512  (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs256 (prependAtomPairs256 t)
private def prependAtomPairs1024 (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs512 (prependAtomPairs512 t)
private def prependAtomPairs2048 (t : List (BitVec 8)) : List (BitVec 8) := prependAtomPairs1024 (prependAtomPairs1024 t)

private def prependSlicePairs2    (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePair (prependSlicePair t)
private def prependSlicePairs4    (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs2 (prependSlicePairs2 t)
private def prependSlicePairs8    (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs4 (prependSlicePairs4 t)
private def prependSlicePairs16   (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs8 (prependSlicePairs8 t)
private def prependSlicePairs32   (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs16 (prependSlicePairs16 t)
private def prependSlicePairs64   (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs32 (prependSlicePairs32 t)
private def prependSlicePairs128  (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs64 (prependSlicePairs64 t)
private def prependSlicePairs256  (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs128 (prependSlicePairs128 t)
private def prependSlicePairs512  (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs256 (prependSlicePairs256 t)
private def prependSlicePairs1024 (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs512 (prependSlicePairs512 t)
private def prependSlicePairs2048 (t : List (BitVec 8)) : List (BitVec 8) := prependSlicePairs1024 (prependSlicePairs1024 t)

private def prependRelocPair (pairIdx : Nat) (tail : List RelocSite) : List RelocSite :=
  { offset := 32 * pairIdx,      kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ::
  { offset := 32 * pairIdx + 16, kind := .abs64, target := .sym "alpha_str" false, addend := 24 } ::
  tail

private def prependRelocPairs2    (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPair s (prependRelocPair (s + 1) t)
private def prependRelocPairs4    (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs2 s (prependRelocPairs2 (s + 2) t)
private def prependRelocPairs8    (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs4 s (prependRelocPairs4 (s + 4) t)
private def prependRelocPairs16   (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs8 s (prependRelocPairs8 (s + 8) t)
private def prependRelocPairs32   (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs16 s (prependRelocPairs16 (s + 16) t)
private def prependRelocPairs64   (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs32 s (prependRelocPairs32 (s + 32) t)
private def prependRelocPairs128  (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs64 s (prependRelocPairs64 (s + 64) t)
private def prependRelocPairs256  (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs128 s (prependRelocPairs128 (s + 128) t)
private def prependRelocPairs512  (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs256 s (prependRelocPairs256 (s + 256) t)
private def prependRelocPairs1024 (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs512 s (prependRelocPairs512 (s + 512) t)
private def prependRelocPairs2048 (s : Nat) (t : List RelocSite) : List RelocSite := prependRelocPairs1024 s (prependRelocPairs1024 (s + 1024) t)

private def build4250Relocs : List RelocSite :=
  prependRelocPairs2048 0
    (prependRelocPairs64 2048
      (prependRelocPairs8 2112
        (prependRelocPairs4 2120
          (prependRelocPair 2124 []))))

private def bigRelocAtomId : AtomId := ⟨"big_reloc_table", 0⟩

/-- `2,125` pairs = `4,250` entries (`68,000` bytes). `2125 = 2048 + 64 + 8 + 4 + 1`. -/
private def bigRelocAtom : ObjDataAtom where
  id := bigRelocAtomId
  debugName := ".rodata.big_reloc_table"
  kind := .rodata
  align := 8
  size := 68000
  bytes := prependAtomPairs2048 (prependAtomPairs64 (prependAtomPairs8 (prependAtomPairs4 (prependAtomPair []))))
  relocs := build4250Relocs

/-- Syntactically distinct grouping (`1024 + 1024 + 64 + 8 + 4 + 1` pairs) so the kernel cannot
    short-circuit via pointer equality. -/
private def bigRelocSlice : List (BitVec 8) :=
  prependSlicePairs1024 (prependSlicePairs1024 (prependSlicePairs64
    (prependSlicePairs8 (prependSlicePairs4 (prependSlicePair [])))))

private def bigRelocSliceTamperedReloc : List (BitVec 8) :=
  prependSlicePairs2048 (prependSlicePairs64 (prependSlicePairs8 (prependSlicePairs4
    (prependSliceEntry0 (prependSliceEntry1TamperedReloc [])))))

private def bigRelocSliceTamperedLit : List (BitVec 8) :=
  prependSlicePairs2048 (prependSlicePairs64 (prependSlicePairs8 (prependSlicePairs4
    (prependSliceEntry0 (prependSliceEntry1TamperedLit [])))))

private def bigRelocPl : LinkPlacement where
  atomAddr id := if id == bigRelocAtomId then 0x402000#64 else 0#64
  symAddr name := if name == "alpha_str" then 0x410000#64 else 0#64

/-! ## Edge-Case Fixtures (`.abs32`, `.prel32`, Duplicate/Overlapped, OOB, Strided Gap, Unsorted) -/

private def prepend16Lit (t : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.IncludeBytes.cons16
    0x01#8 0x23#8 0x45#8 0x67#8 0x89#8 0xab#8 0xcd#8 0xef#8
    0x10#8 0x32#8 0x54#8 0x76#8 0x98#8 0xba#8 0xdc#8 0xfe#8 t

private def prepend32Lit   (t : List (BitVec 8)) : List (BitVec 8) := prepend16Lit (prepend16Lit t)
private def prepend64Lit   (t : List (BitVec 8)) : List (BitVec 8) := prepend32Lit (prepend32Lit t)
private def prepend128Lit  (t : List (BitVec 8)) : List (BitVec 8) := prepend64Lit (prepend64Lit t)
private def prepend256Lit  (t : List (BitVec 8)) : List (BitVec 8) := prepend128Lit (prepend128Lit t)
private def prepend512Lit  (t : List (BitVec 8)) : List (BitVec 8) := prepend256Lit (prepend256Lit t)
private def prepend1024Lit (t : List (BitVec 8)) : List (BitVec 8) := prepend512Lit (prepend512Lit t)
private def prepend2048Lit (t : List (BitVec 8)) : List (BitVec 8) := prepend1024Lit (prepend1024Lit t)
private def prepend4096Lit (t : List (BitVec 8)) : List (BitVec 8) := prepend2048Lit (prepend2048Lit t)

private def mixedRelocAtomId : AtomId := ⟨"mixed_reloc_table", 0⟩

private def mixedRelocAtom : ObjDataAtom where
  id := mixedRelocAtomId
  debugName := ".rodata.mixed_reloc_table"
  kind := .rodata
  align := 8
  size := 4128
  bytes := List.replicate 8 0#8 ++ prepend4096Lit (List.replicate 24 0xaa#8)
  relocs :=
    [ { offset := 0, kind := .abs32, target := .sym "alpha_str" false, addend := 4 }
    , { offset := 0, kind := .abs64, target := .sym "alpha_str" false, addend := 99 }
    , { offset := 4, kind := .prel32, target := .sym "alpha_str" false, addend := 0 }
    , { offset := 4104, kind := .abs64, target := .sym "alpha_str" false, addend := 16 }
    , { offset := 4108, kind := .abs32, target := .sym "alpha_str" false, addend := 0 }
    , { offset := 4200, kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ]

private def mixedRelocSlice : List (BitVec 8) :=
  Arm64.leBytes32 0x00410004#32 ++
  Arm64.leBytes32 ((0x410000#64 - (0x402000#64 + 4#64)).setWidth 32) ++
  prepend4096Lit (Arm64.leBytes64 0x410010#64 ++ List.replicate 16 0xaa#8)

private def mixedRelocPl : LinkPlacement where
  atomAddr id := if id == mixedRelocAtomId then 0x402000#64 else 0#64
  symAddr name := if name == "alpha_str" then 0x410000#64 else 0#64

private def unsortedRelocAtom : ObjDataAtom where
  id := mixedRelocAtomId
  debugName := ".rodata.unsorted_reloc"
  kind := .rodata
  align := 8
  size := 24
  bytes := List.replicate 24 0x5a#8
  relocs :=
    [ { offset := 16, kind := .abs64, target := .sym "alpha_str" false, addend := 8 }
    , { offset := 0, kind := .abs64, target := .sym "alpha_str" false, addend := 0 } ]

private def unsortedRelocSlice : List (BitVec 8) :=
  Arm64.leBytes64 0x410000#64 ++ List.replicate 8 0x5a#8 ++ Arm64.leBytes64 0x410008#64

section
set_option maxRecDepth 2000

/-- Positive stress regression test: a `68,000`-byte ROData atom with `4,250` strictly sorted
    `.abs64` relocations verifies via `fastCheckRODataAtomWithLoads_sound` at `maxRecDepth 2000`. -/
theorem big_reloc_68k_4250_with_loads_ok :
    checkPhdrSliceRODataAtom hdrBytes 0x2000 bigRelocAtom bigRelocPl bigRelocSlice = true := by
  exact fastCheckRODataAtomWithLoads_sound phdr_valid (by exact_refl_true)

/-- Negative regression test: tampering the last `.abs64` relocation (entry `4,249`) is rejected. -/
theorem big_reloc_68k_4250_tampered_reloc_rejected :
    (!fastCheckRODataAtomWithLoads ptLoads 0x2000 bigRelocAtom bigRelocPl
      bigRelocSliceTamperedReloc) = true := by
  exact_refl_true

/-- Negative regression test: tampering the final literal byte (index `67,999`) is rejected. -/
theorem big_reloc_68k_4250_tampered_lit_rejected :
    (!fastCheckRODataAtomWithLoads ptLoads 0x2000 bigRelocAtom bigRelocPl
      bigRelocSliceTamperedLit) = true := by
  exact_refl_true

/-- Positive edge-case test: `.abs32`, `.prel32`, duplicate/overlapped relocs, out-of-bounds
    reloc, and a `4,096`-byte strided literal gap all verify via `fastDataBytesSorted`. -/
theorem mixed_reloc_edge_cases_ok :
    checkPhdrSliceRODataAtom hdrBytes 0x2000 mixedRelocAtom mixedRelocPl mixedRelocSlice = true := by
  exact fastCheckRODataAtomWithLoads_sound phdr_valid (by exact_refl_true)

/-- Positive fallback test: unsorted relocations verify via `fastDataBytesLoop`. -/
theorem unsorted_reloc_fallback_ok :
    dataAtomRealizesSlice unsortedRelocAtom mixedRelocPl unsortedRelocSlice = true := by
  exact fastDataAtomRealizesSlice_sound (by exact_refl_true)

end

/--
info: '_private.ProofLib.Testing.FastDataBytesSortedTest.0.ProofLib.Testing.FastDataBytesSortedTest.big_reloc_68k_4250_with_loads_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms big_reloc_68k_4250_with_loads_ok

/-- info: 'AtomSep.ObjLink.fastDataAtomRealizesSlice_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastDataAtomRealizesSlice_sound

/-- info: 'AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastCheckPhdrSliceRODataAtom_sound

/-- info: 'AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AtomSep.ObjLink.fastCheckRODataAtomWithLoads_sound

end ProofLib.Testing.FastDataBytesSortedTest
