/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
public import ProofLib.VDec.Lift.FnCert
public import Bzip2ProofLib.Atoms.Decompress
public import fn.BZ2_decompress.Decomp.Meta
public import fn.BZ2_decompress.Decomp.Shard0
public import fn.BZ2_decompress.Decomp.Shard1
public import fn.BZ2_decompress.Decomp.Shard2
public import fn.BZ2_decompress.Decomp.Shard3
public import fn.BZ2_decompress.Decomp.Shard4
public import fn.BZ2_decompress.Decomp.Shard5
public import fn.BZ2_decompress.Decomp.Shard6
public import fn.BZ2_decompress.Decomp.Shard7

/-!
# Decompiled `LowIR` + Translation Certificate for `decompress` (`.text.BZ2_decompress`)

Auto-generated deterministically by `tools/arm64-decompile --mode fn --shards 8`.
Translation soundness is certified by the Lean kernel via `decide +kernel`
against `VDec.Lift.checkFnDecompiled` and composes with `VDec.Lift.liftFnAtom_sound`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 10704

namespace Bzip2ProofLib.Decomp.BZ2_decompress

open Arm64 AtomSep AtomSep.ObjLink VDec.IR VDec.Lift Bzip2ProofLib.Atoms.Decompress

-- SymId 0: BZ2_bz__AssertH__fail (1 args -> 0 rets)
-- SymId 1: BZ2_hbCreateDecodeTables (7 args -> 0 rets)
-- SymId 2: BZ2_indexIntoF (2 args -> 1 rets)
-- SymId 3: atom:makeMaps_dAtomId (1 args -> 0 rets)
-- SymId 4: fprintf (8 args -> 0 rets)
-- SymId 5: fwrite (4 args -> 1 rets)
-- SymId 6: memset (3 args -> 1 rets)
-- SymId 7: stderr (0 args -> 0 rets)
-- SymId 8: atom:str1_1_off0AtomId (0 args -> 0 rets)
-- SymId 9: BZ2_rNums (0 args -> 0 rets)
-- SymId 10: atom:str1_1_off14AtomId (0 args -> 0 rets)

@[expose] def decompressMachCFG : FnMachCFG :=
  { entry := 0,
    symSigs := [(.sym "BZ2_bz__AssertH__fail" false, 1, 0), (.sym "BZ2_hbCreateDecodeTables" false, 7, 0), (.sym "BZ2_indexIntoF" false, 2, 1), (.atom makeMaps_dAtomId 0, 1, 0), (.sym "fprintf" false, 8, 0), (.sym "fwrite" false, 4, 1), (.sym "memset" false, 3, 1), (.sym "stderr" false, 0, 0), (.atom str1_1_off0AtomId 0, 0, 0), (.sym "BZ2_rNums" false, 0, 0), (.atom str1_1_off14AtomId 0, 0, 0)],
    blocks := (List.append (List.append (List.append decompress_shard0_blks decompress_shard1_blks) (List.append decompress_shard2_blks decompress_shard3_blks)) (List.append (List.append decompress_shard4_blks decompress_shard5_blks) (List.append decompress_shard6_blks decompress_shard7_blks))) }

@[expose] def decompressIR : IRFn :=
  { name := "",
    entry := 0,
    params := [.i64],
    retTys := [.i64],
    allocas := [136],
    blocks := (List.append (List.append (List.append decompress_shard0_irs decompress_shard1_irs) (List.append decompress_shard2_irs decompress_shard3_irs)) (List.append (List.append decompress_shard4_irs decompress_shard5_irs) (List.append decompress_shard6_irs decompress_shard7_irs))) }

private def decompressChunks : List (List (BitVec 8) × List (BitVec 8)) :=
  (List.append (List.append (List.append decompress_shard0_chunks decompress_shard1_chunks) (List.append decompress_shard2_chunks decompress_shard3_chunks)) (List.append (List.append decompress_shard4_chunks decompress_shard5_chunks) (List.append decompress_shard6_chunks decompress_shard7_chunks)))

private def decompressTail : List (BitVec 8) := []

private theorem decompress_meta_ok :
    checkFnCertMeta bZ2_decompressAtom decompressMachCFG decompressHints decompressIR decompressChunks decompressTail decompressBlockOffs = true := by
  decide +kernel

theorem decompress_decompiled :
    checkFnDecompiled bZ2_decompressAtom decompressMachCFG decompressHints decompressIR = true :=
  checkFnDecompiled_of_perBlock decompressChunks decompressTail decompressBlockOffs decompress_meta_ok
    (ListForall2.append (ListForall2.append (ListForall2.append decompress_shard0_mach decompress_shard1_mach) (ListForall2.append decompress_shard2_mach decompress_shard3_mach)) (ListForall2.append (ListForall2.append decompress_shard4_mach decompress_shard5_mach) (ListForall2.append decompress_shard6_mach decompress_shard7_mach)))
    (ListForall2.append_zipIdx 366 (ListForall2.append_zipIdx 183 (ListForall2.append_zipIdx 87 decompress_shard0_lift decompress_shard1_lift) (ListForall2.append_zipIdx 268 decompress_shard2_lift decompress_shard3_lift)) (ListForall2.append_zipIdx 515 (ListForall2.append_zipIdx 447 decompress_shard4_lift decompress_shard5_lift) (ListForall2.append_zipIdx 595 decompress_shard6_lift decompress_shard7_lift)))

theorem decompress_all64 : decompressHints.allBlockIn64 = true := by
  decide +kernel

theorem decompress_relocs_eq : bZ2_decompressAtom.relocs = [{ offset := 0xb3c, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0xb44, kind := .call26, target := .sym "BZ2_bz__AssertH__fail" false, addend := 0 }, { offset := 0x2330, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x2338, kind := .adrpHi21, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x233c, kind := .addLo12, target := .atom str1_1_off0AtomId 0, addend := 0 }, { offset := 0x2340, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x237c, kind := .call26, target := .sym "fprintf" false, addend := 0 }, { offset := 0x2c4c, kind := .call26, target := .sym "BZ2_hbCreateDecodeTables" false, addend := 0 }, { offset := 0x2d10, kind := .call26, target := .sym "memset" false, addend := 0 }, { offset := 0x314c, kind := .call26, target := .atom makeMaps_dAtomId 0, addend := 0 }, { offset := 0x40b0, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x40fc, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x4100, kind := .addLo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x4304, kind := .call26, target := .sym "BZ2_indexIntoF" false, addend := 0 }, { offset := 0x43dc, kind := .adrpHi21, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x43e8, kind := .ldst32Lo12, target := .sym "BZ2_rNums" false, addend := 0 }, { offset := 0x4498, kind := .adrpHi21, target := .sym "stderr" false, addend := 0 }, { offset := 0x44a4, kind := .ldst64Lo12, target := .sym "stderr" false, addend := 0 }, { offset := 0x44a8, kind := .adrpHi21, target := .atom str1_1_off14AtomId 0, addend := 0 }, { offset := 0x44ac, kind := .addLo12, target := .atom str1_1_off14AtomId 0, addend := 0 }, { offset := 0x44d0, kind := .call26, target := .sym "fwrite" false, addend := 0 }] := rfl

-- Call/tail-call relocation offsets by target:
--   .atom makeMaps_dAtomId 0 => [0x314c]
--   .sym "BZ2_bz__AssertH__fail" false => [0xb3c, 0xb44]
--   .sym "BZ2_hbCreateDecodeTables" false => [0x2c4c]
--   .sym "BZ2_indexIntoF" false => [0x40b0, 0x4304]
--   .sym "fprintf" false => [0x237c]
--   .sym "fwrite" false => [0x44d0]
--   .sym "memset" false => [0x2d10]
theorem decompress_noVen (pl : LinkPlacement) {sym : TargetRef}
    (hven : ∀ off ∈ [0xb3c, 0xb44, 0x237c, 0x2c4c, 0x2d10, 0x314c, 0x40b0, 0x4304, 0x44d0], pl.veneerAt bZ2_decompressAtom.id off = none) :
    ∀ r ∈ bZ2_decompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_decompressAtom.id r.offset = none := by
  intro r hr hkind _
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hall : (bZ2_decompressAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || ([0xb3c, 0xb44, 0x237c, 0x2c4c, 0x2d10, 0x314c, 0x40b0, 0x4304, 0x44d0].contains r.offset)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h] at hnot
  · exact hcon

theorem decompress_noVen_at (pl : LinkPlacement) {sym : TargetRef} (offs : List Nat)
    (hven : ∀ off ∈ offs, pl.veneerAt bZ2_decompressAtom.id off = none)
    (hoffs : (bZ2_decompressAtom.relocs.all fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && (r.target == sym)) || offs.contains r.offset) = true := by decide +kernel) :
    ∀ r ∈ bZ2_decompressAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt bZ2_decompressAtom.id r.offset = none := by
  intro r hr hkind hsym
  refine hven r.offset (List.contains_iff_mem.mp ?_)
  have hmem := List.all_eq_true.mp hoffs r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hcon
  · rcases hkind with h | h <;> simp [h, hsym] at hnot
  · exact hcon

end Bzip2ProofLib.Decomp.BZ2_decompress
