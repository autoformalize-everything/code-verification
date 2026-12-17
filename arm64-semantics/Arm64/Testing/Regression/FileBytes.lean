/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Surface.FileBytes
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Unit Tests for `file_bytes%`

Tests that `file_bytes% "path" sha256 "<hex>"` splices exact `List (BitVec 8)` values across
empty files, sub-word tails (`< 8` bytes), non-8-aligned edge-byte fixtures (`0x00`, `0xFF`,
invalid UTF-8 sequences), all 256 byte values (`0x00..0xFF`), exact 4 KiB chunk boundaries
(`4097 = 4096 + 1`), multi-chunk ELF binaries (`7,496` B and `372,040` B under default
`maxRecDepth`), computable/noncomputable/unexposed/private definitions, and rejects invalid
keywords or SHA-256 mismatches.
-/

@[expose] public section

namespace Testing.FileBytes

/-! ## Empty, Sub-Word, Edge-Byte, and Non-Aligned Fixtures -/

example :
    file_bytes% "fixtures/file_bytes_empty.fixture"
      sha256 "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" =
    ([] : List (BitVec 8)) := rfl

example :
    file_bytes% "fixtures/file_bytes_3.fixture"
      sha256 "5240672d7b51756b829ad0ef8d9468b7a078afa2f410484fd3892dab47becb72" =
    [0x00#8, 0x80#8, 0xff#8] := rfl

/-- Uppercase SHA-256 hex digest is accepted case-insensitively. -/
example :
    file_bytes% "fixtures/file_bytes_3.fixture"
      sha256 "5240672D7B51756B829AD0EF8D9468B7A078AFA2F410484FD3892DAB47BECB72" =
    [0x00#8, 0x80#8, 0xff#8] := rfl

/-- 15-byte non-8-aligned fixture (`8 + 7`) with `0x00`, `0xFF`, leading/trailing zeroes,
    and invalid UTF-8 sequences (`0x80`, `0xC0`, `0xED 0xA0 0x80`, `0xFE`, `0xFF`). -/
example :
    file_bytes% "fixtures/file_bytes_edge_15.fixture"
      sha256 "c353c5a802784863a73e022c6bfb97f626a1b5bd0e507c329cdb366d5934607b" =
    [0x00#8, 0x01#8, 0x7f#8, 0x80#8, 0xc0#8, 0xed#8, 0xa0#8, 0x80#8,
     0xfe#8, 0xff#8, 0x00#8, 0xff#8, 0x55#8, 0xaa#8, 0x00#8] := rfl

/-- Exact 11-byte fixture (`8 + 3`) matches `include_bytes%` by kernel `rfl`. -/
example :
    file_bytes% "IncludeBytes.fixture"
      sha256 "c67c199595622dfbdc9e415c4a0ad6166eb49cbf74c6aac7bb3e958604d5ecb8" =
    include_bytes% "IncludeBytes.fixture" 0 11 := rfl

/-- All 256 distinct byte values `0x00..0xFF` followed by 3 non-aligned tail bytes (`256 + 3`). -/
def all256Plus3 : List (BitVec 8) :=
  file_bytes% "fixtures/file_bytes_all256_plus3.fixture"
    sha256 "5b67d615980723201de5639d0292c32bfaf00917752953cbfba14111ad6a6ffd"

set_option maxRecDepth 2000 in
example :
    all256Plus3 =
      (List.range 256).map (BitVec.ofNat 8) ++ [0x00#8, 0xff#8, 0x80#8] := rfl

#guard all256Plus3 == (List.range 256).map (BitVec.ofNat 8) ++ [0x00#8, 0xff#8, 0x80#8]

/-! ## 4 KiB Chunk Boundary and Multi-Chunk ELF Fixtures (Default `maxRecDepth`) -/

/-- Exact `4097 = 4096 + 1` byte boundary fixture (includes an all-zero interior region). -/
def boundary4097 : List (BitVec 8) :=
  file_bytes% "fixtures/file_bytes_4097.fixture"
    sha256 "6dc3540e8626044888ac82202ce4cb57575e52fa8c94ebb05c6570d3e5549709"

#guard boundary4097.length == 4097
#guard boundary4097 ==
  (include_bytes% "fixtures/file_bytes_4097.fixture" 0 4096) ++
    (include_bytes% "fixtures/file_bytes_4097.fixture" 4096 1)

set_option maxRecDepth 40000 in
/-- Kernel definitional equality at the exact 4096-to-4097 chunk boundary. -/
example :
    boundary4097 =
      (include_bytes% "fixtures/file_bytes_4097.fixture" 0 4096) ++
        (include_bytes% "fixtures/file_bytes_4097.fixture" 4096 1) := rfl

/-- Multi-chunk 7,496-byte ELF (`4096 + 2048 + 1024 + 256 + 64 + 8`) exercising descending
    power-of-two tail packing under default `maxRecDepth`. -/
def nostdMinimalElf : List (BitVec 8) :=
  file_bytes% "../ProcessE2E/bin/nostd_minimal.elf"
    sha256 "7192cc87a6c86e4d729cef3279750dd364f777c792eecde2178f80fafbc7f674"

#guard nostdMinimalElf.length == 7496
#guard nostdMinimalElf == include_bytes% "../ProcessE2E/bin/nostd_minimal.elf" 0 7496

set_option maxRecDepth 40000 in
/-- Kernel definitional equality across a full 7,496-byte multi-chunk ELF binary. -/
example :
    nostdMinimalElf =
      (include_bytes% "../ProcessE2E/bin/nostd_minimal.elf" 0 4096) ++
        (include_bytes% "../ProcessE2E/bin/nostd_minimal.elf" 4096 3400) := rfl

/-- Large 372,040-byte ELF (90 × 4 KiB balanced tree + aligned tail) elaborated under default
    `maxRecDepth` as a `noncomputable` definition. -/
noncomputable def exitCodesElfNoncomputable : List (BitVec 8) :=
  file_bytes% "../ProcessE2E/bin/exit_codes.elf"
    sha256 "6f7a8c0c8555a8b8799fd36e0937c868bb0215487cb5d6c3c5a80b78a55dd4ac"

/-- Large 372,040-byte ELF elaborated under default `maxRecDepth` as a computable definition. -/
def exitCodesElfComputable : List (BitVec 8) :=
  file_bytes% "../ProcessE2E/bin/exit_codes.elf"
    sha256 "6f7a8c0c8555a8b8799fd36e0937c868bb0215487cb5d6c3c5a80b78a55dd4ac"

#guard exitCodesElfComputable.length == 372040
#guard exitCodesElfComputable.take 4096 == include_bytes% "../ProcessE2E/bin/exit_codes.elf" 0 4096
#guard (exitCodesElfComputable.drop 131072).take 4096 ==
  include_bytes% "../ProcessE2E/bin/exit_codes.elf" 131072 4096
#guard exitCodesElfComputable.drop 370000 ==
  include_bytes% "../ProcessE2E/bin/exit_codes.elf" 370000 2040

/-- Kernel `rfl` on the ELF magic prefix of the 372 KiB binary under default `maxRecDepth`. -/
example :
    exitCodesElfNoncomputable.take 4 = [0x7f#8, 0x45#8, 0x4c#8, 0x46#8] := rfl

/-! ## Negative Tests -/

/-- error: file_bytes%: -/
#guard_msgs (substring := true) in
example :
    file_bytes% "fixtures/file_bytes_3.fixture"
      sha256 "0000000000000000000000000000000000000000000000000000000000000000" = [] := rfl

/-- error: file_bytes%: expected 'sha256' -/
#guard_msgs (substring := true) in
example :
    file_bytes% "fixtures/file_bytes_3.fixture"
      md5 "5240672d7b51756b829ad0ef8d9468b7a078afa2f410484fd3892dab47becb72" = [] := rfl

end Testing.FileBytes
end

public section

namespace Testing.FileBytes

/-- Non-exposed `public def` (`isExporting = false` in body) with a multi-chunk `file_bytes%`. -/
def unexposedElf : List (BitVec 8) :=
  file_bytes% "../ProcessE2E/bin/nostd_minimal.elf"
    sha256 "7192cc87a6c86e4d729cef3279750dd364f777c792eecde2178f80fafbc7f674"

#guard unexposedElf.length == 7496

private def privateElf : List (BitVec 8) :=
  file_bytes% "../ProcessE2E/bin/nostd_minimal.elf"
    sha256 "7192cc87a6c86e4d729cef3279750dd364f777c792eecde2178f80fafbc7f674"

#guard privateElf.length == 7496

end Testing.FileBytes
end
