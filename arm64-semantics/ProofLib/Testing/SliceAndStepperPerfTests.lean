/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression & Performance Tests for `BytesPartTree` Slicing & `Stepper` Length/Exact-Match Fast Paths (`ProofLib:Testing`)

Covers:
1. `CodeAtomLoaded.rangeLoaded`, `CodeAtomRangeLoaded.of_slicedSubAtom`, and
   `CodeAtomLoaded.sliceRangeLoaded` default `decide +kernel` proofs on multi-kilobyte atoms.
2. Single-pass `O(N)` `BytesPartTree.check` + `O(log K)` `BytesPartTree.lookup` /
   `BytesPartTree.slice_of_check` / `CodeAtomLoaded.sliceRange_of_bytesEq` /
   `CodeAtomLoaded.sliceRange_of_partTree` across 67 slices of a 7,744-byte `CodeAtom` (plus
   relocation-bearing atoms and negative checks).
3. `Stepper` `proveByteListLength?` support for `List.take` (exact and lower-bound), `List.drop`,
   `AtomSep.Pure.writeSlice`, `AtomSep.Pure.readSlice`, and `let`-bound FVars, fast upper-bound
   pruning (`byteListLengthUpperBound?`), and two-pass exact-address (`offSlice == 0`) lookup
   before `offSlice > 0` subslice fallback in loads and stores.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.SliceAndStepperPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

@[expose] def rep4 (n : Nat) (b : BitVec 8) : List (BitVec 8) :=
  match n with
  | 0 => []
  | k + 1 => 0x1f#8 :: 0x20#8 :: 0x03#8 :: b :: rep4 k b

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## Section 1: `decide +kernel` Default Arguments on Multi-KB `CodeAtom` Slicing -/

@[expose] def parentBytes1024 : List (BitVec 8) := rep4 256 0xd5#8
@[expose] def parentBytes7744 : List (BitVec 8) := rep4 1936 0xd5#8

@[expose] def parentAtom1024 : CodeAtom :=
  { id := { unit := "widget_slice_bench.o", idx := 0 }
    align := 16
    bytes := parentBytes1024
    relocs := [] }

@[expose] def parentAtom7744 : CodeAtom :=
  { id := { unit := "widget_slice_bench.o", idx := 0 }
    align := 16
    bytes := parentBytes7744
    relocs := [] }

@[expose] def subAtom112 : CodeAtom :=
  { id := { unit := "widget_slice_bench.o", idx := 0 }
    align := 4
    bytes := rep4 28 0xd5#8
    relocs := [] }

@[expose] def subAtom120 : CodeAtom :=
  { id := { unit := "widget_slice_bench.o", idx := 0 }
    align := 4
    bytes := rep4 30 0xd5#8
    relocs := [] }

-- 1a. Default `decide +kernel` on `rangeLoaded`, `of_slicedSubAtom`, and `sliceRangeLoaded`
--     (1024-byte and 7744-byte parent atoms without raising `maxRecDepth`).
theorem test_rangeLoaded_default_1024 (pl : LinkPlacement) :
    CodeAtomLoaded parentAtom1024 pl ⊢ CodeAtomRangeLoaded parentAtom1024 pl 448 560 :=
  CodeAtomLoaded.rangeLoaded

theorem test_of_slicedSubAtom_default_1024 (pl : LinkPlacement) :
    CodeAtomRangeLoaded parentAtom1024 pl 448 560 ⊢ CodeAtomRangeLoaded subAtom112 pl 448 560 :=
  CodeAtomRangeLoaded.of_slicedSubAtom

theorem test_sliceRangeLoaded_default_1024 (pl : LinkPlacement) :
    CodeAtomLoaded parentAtom1024 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 448 560 :=
  CodeAtomLoaded.sliceRangeLoaded

theorem test_sliceRangeLoaded_default_7744 (pl : LinkPlacement) :
    CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 3360 3472 :=
  CodeAtomLoaded.sliceRangeLoaded

/-! ## Section 2: Single-Pass `O(N)` `BytesPartTree` & `O(log K)` `sliceRange_of_partTree` -/

-- Materialized balanced 67-leaf `BytesPartTree` over `parentAtom7744`
-- (37 × 112 + 30 × 120 = 4144 + 3600 = 7744 bytes, depth ≤ 7).
@[expose] def leaf112 : BytesPartTree := .leaf subAtom112.bytes
@[expose] def leaf120 : BytesPartTree := .leaf subAtom120.bytes
@[expose] def node2_112 : BytesPartTree := .node 112 leaf112 leaf112
@[expose] def node4_112 : BytesPartTree := .node 224 node2_112 node2_112
@[expose] def node8_112 : BytesPartTree := .node 448 node4_112 node4_112
@[expose] def node16_112 : BytesPartTree := .node 896 node8_112 node8_112
@[expose] def node32_112 : BytesPartTree := .node 1792 node16_112 node16_112
@[expose] def node5_112 : BytesPartTree := .node 448 node4_112 leaf112
@[expose] def node37_112 : BytesPartTree := .node 3584 node32_112 node5_112

@[expose] def node2_120 : BytesPartTree := .node 120 leaf120 leaf120
@[expose] def node4_120 : BytesPartTree := .node 240 node2_120 node2_120
@[expose] def node8_120 : BytesPartTree := .node 480 node4_120 node4_120
@[expose] def node16_120 : BytesPartTree := .node 960 node8_120 node8_120
@[expose] def node6_120 : BytesPartTree := .node 480 node4_120 node2_120
@[expose] def node14_120 : BytesPartTree := .node 960 node8_120 node6_120
@[expose] def node30_120 : BytesPartTree := .node 1920 node16_120 node14_120

@[expose] def partTree7744 : BytesPartTree :=
  .node 4144 node37_112 node30_120

-- Certify the entire 7,744-byte 67-leaf partition in ONE `O(N)` pass via `decide +kernel`.
theorem partTree7744_ok :
    partTree7744.check parentAtom7744.bytes 7744 = true := by
  decide +kernel

-- Also verify the structural balanced builder `BytesPartTree.ofSized` on a small partition.
@[expose] def sizedTree448 : BytesPartTree :=
  BytesPartTree.ofSized [(112, subAtom112.bytes), (112, subAtom112.bytes),
                         (112, subAtom112.bytes), (112, subAtom112.bytes)]

theorem sizedTree448_ok :
    sizedTree448.check (rep4 112 0xd5#8) 448 = true := by
  decide +kernel

theorem test_ofSized_lookup :
    sizedTree448.lookup 224 = some subAtom112.bytes := rfl

-- 2a. 10 slices carved in `O(log K)` each via `CodeAtomLoaded.sliceRange_of_partTree`
--     without re-traversing `parentAtom7744.bytes` or `sub.bytes`.
set_option maxHeartbeats 100000 in
theorem test_sliceRange_of_partTree_10 (pl : LinkPlacement) :
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 0 112) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 560 672) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 1120 1232) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 2240 2352) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom112 pl 3360 3472) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 4144 4264) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 5344 5464) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 6064 6184) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 6784 6904) ∧
    (CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 7624 7744) :=
  ⟨CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok,
   CodeAtomLoaded.sliceRange_of_partTree partTree7744_ok⟩

-- 2b. Direct `BytesPartTree.slice_of_check` + `CodeAtomLoaded.sliceRange_of_bytesEq`
theorem test_sliceRange_of_bytesEq (pl : LinkPlacement) :
    CodeAtomLoaded parentAtom7744 pl ⊢ CodeAtomRangeLoaded subAtom120 pl 7624 7744 := by
  have ⟨hplen, hpart⟩ := BytesPartTree.slice_of_check partTree7744_ok
  exact CodeAtomLoaded.sliceRange_of_bytesEq hplen (hpart 7624 subAtom120.bytes rfl)

-- 2c. Relocation-bearing parent atom: preserves in-range reloc and ignores out-of-range reloc
@[expose] def relocSeg0 : List (BitVec 8) := wordsToBytes [0x94000000#32, 0xd503201f#32]
@[expose] def relocSeg1 : List (BitVec 8) := wordsToBytes [0xd503201f#32, 0x94000000#32, 0xd65f03c0#32]

@[expose] def relocParentAtom : CodeAtom :=
  { id := { unit := "widget_reloc_part.o", idx := 0 }
    align := 4
    bytes := relocSeg0 ++ relocSeg1
    relocs :=
      [ { offset := 0, kind := .call26, target := .sym "widget_helper_a" false, addend := 0 }
      , { offset := 12, kind := .call26, target := .sym "widget_helper_b" false, addend := 0 } ] }

@[expose] def relocSubAtom1 : CodeAtom :=
  { id := { unit := "widget_reloc_part.o", idx := 0 }
    align := 4
    bytes := relocSeg1
    relocs :=
      [ { offset := 12, kind := .call26, target := .sym "widget_helper_b" false, addend := 0 } ] }

@[expose] def relocPartTree : BytesPartTree :=
  .node 8 (.leaf relocSeg0) (.leaf relocSeg1)

theorem relocPartTree_ok :
    relocPartTree.check relocParentAtom.bytes 20 = true := by
  decide +kernel

theorem test_sliceRange_of_partTree_with_relocs (pl : LinkPlacement) :
    CodeAtomLoaded relocParentAtom pl ⊢ CodeAtomRangeLoaded relocSubAtom1 pl 8 20 :=
  CodeAtomLoaded.sliceRange_of_partTree relocPartTree_ok

-- 2d. Negative checks for `BytesPartTree.check` and `BytesPartTree.lookup`
theorem test_bytesPartTree_negative_checks :
    ((BytesPartTree.node 4 (.leaf relocSeg0) (.leaf relocSeg1)).check relocParentAtom.bytes 20 = false) ∧
    (relocPartTree.check relocParentAtom.bytes 16 = false) ∧
    (relocPartTree.check (relocParentAtom.bytes ++ [0#8]) 20 = false) ∧
    ((BytesPartTree.node 8 (.leaf (wordsToBytes [0xd503201f#32, 0xd503201f#32])) (.leaf relocSeg1)).check
        relocParentAtom.bytes 20 = false) ∧
    (relocPartTree.lookup 4 = none) ∧
    (relocPartTree.lookup 20 = none) := by
  decide +kernel

/-! ## Section 3: `Stepper` Extended `proveByteListLength?`, Upper-Bound Pruning, & Exact-Match Pass -/

@[expose] def finalizeLikeAtom : CodeAtom :=
  { id := { unit := "widget_finalize_bench.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xf9006be0#32, -- 0x00: str x0, [sp, #0xd0]   (exact-addr store to `ptsToUninit` after 9 sliced `ptsTo`s)
      0xf9006fe1#32, -- 0x04: str x1, [sp, #0xd8]   (exact-addr store to `ptsToUninit`)
      0xf9406be2#32, -- 0x08: ldr x2, [sp, #0xd0]   (exact-addr load)
      0xf9406fe3#32, -- 0x0c: ldr x3, [sp, #0xd8]   (exact-addr load)
      0x8b030044#32, -- 0x10: add x4, x2, x3
      0xf9006be4#32, -- 0x14: str x4, [sp, #0xd0]   (exact-addr store to `ptsTo`)
      0xf94007e5#32, -- 0x18: ldr x5, [sp, #0x08]   (`buf64.take 16`, off 0)
      0xf9400fe6#32, -- 0x1c: ldr x6, [sp, #0x18]   (`(buf64.drop 16).take 16`, off 0)
      0xf94017e7#32, -- 0x20: ldr x7, [sp, #0x28]   (`(buf64.drop 32).take 16`, off 0)
      0xf9401fe8#32, -- 0x24: ldr x8, [sp, #0x38]   (`buf64.drop 48`, off 0)
      0xca0600a5#32, -- 0x28: eor x5, x5, x6
      0xca0800e7#32, -- 0x2c: eor x7, x7, x8
      0x8b0700a5#32, -- 0x30: add x5, x5, x7
      0xf9006fe5#32, -- 0x34: str x5, [sp, #0xd8]   (exact-addr store)
      0xf9406be0#32, -- 0x38: ldr x0, [sp, #0xd0]   (exact-addr load)
      0xf9406fe1#32, -- 0x3c: ldr x1, [sp, #0xd8]   (exact-addr load)
      0x8b010000#32, -- 0x40: add x0, x0, x1
      0xf9006be0#32, -- 0x44: str x0, [sp, #0xd0]   (exact-addr store)
      0xd65f03c0#32  -- 0x48: ret
    ]
    relocs := [] }

-- 3a. 19-instruction `sym_steps` workload with `List.take`, `List.drop`, `writeSlice`, `readSlice`,
--     `let`-bound FVar, lower-bound `List.take`, and symbolic `unknownBuf.take 16` preceding
--     exact-address `ptsToUninit` targets at `[sp + 0xd0]` and `[sp + 0xd8]`.
theorem test_stepper_sliced_ptsTo_19_insns
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (buf64 buf32 unknownBuf lbBuf : List (BitVec 8))
    (hbuf64 : buf64.length = 64)
    (_hbuf32 : buf32.length = 32)
    (_hlb : 32 ≤ lbBuf.length)
    (v0 : BitVec 64)
    (n0 n1 n2 n3 n4 n5 n6 n7 : Nat)
    (_h0 : n0 < 100) (_h1 : n1 ≤ n0 + 8) (_h2 : n2 < n1 + 16) (_h3 : n3 ≤ n2 + 32)
    (_h4 : n4 < n3 + 64) (_h5 : n5 ≤ n4 + 128) (_h6 : n6 < n5 + 256) (_h7 : n7 ≤ n6 + 512)
    (post : BitVec 64 → SepProp)
    (hdone : ∀ rb' bsD0 bsD8,
      Reaches onExit rb0.x30
        (CodeAtomLoaded finalizeLikeAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb0.sp + 0x08#64) .full (buf64.take 16) ∗
         ptsTo (rb0.sp + 0x18#64) .full ((buf64.drop 16).take 16) ∗
         ptsTo (rb0.sp + 0x28#64) .full ((buf64.drop 32).take 16) ∗
         ptsTo (rb0.sp + 0x38#64) .full (buf64.drop 48) ∗
         ptsTo (rb0.sp + 0x48#64) .full (writeSlice buf32 0 (leBytes64 v0)) ∗
         ptsTo (rb0.sp + 0x68#64) .full (readSlice buf64 0 32) ∗
         ptsTo (rb0.sp + 0x88#64) .full (unknownBuf.take 16) ∗
         ptsTo (rb0.sp + 0xa8#64) .full (buf64.take 16) ∗
         ptsTo (rb0.sp + 0xb8#64) .full (lbBuf.take 16) ∗
         ptsTo (rb0.sp + 0xd0#64) .full bsD0 ∗
         ptsTo (rb0.sp + 0xd8#64) .full bsD8) post) :
    Reaches onExit (pl.atomAddr finalizeLikeAtom.id)
      (CodeAtomLoaded finalizeLikeAtom pl ∗ regsOwn rb0 ∗
       ptsTo (rb0.sp + 0x08#64) .full (buf64.take 16) ∗
       ptsTo (rb0.sp + 0x18#64) .full ((buf64.drop 16).take 16) ∗
       ptsTo (rb0.sp + 0x28#64) .full ((buf64.drop 32).take 16) ∗
       ptsTo (rb0.sp + 0x38#64) .full (buf64.drop 48) ∗
       ptsTo (rb0.sp + 0x48#64) .full (writeSlice buf32 0 (leBytes64 v0)) ∗
       ptsTo (rb0.sp + 0x68#64) .full (readSlice buf64 0 32) ∗
       ptsTo (rb0.sp + 0x88#64) .full (unknownBuf.take 16) ∗
       ptsTo (rb0.sp + 0xa8#64) .full (buf64.take 16) ∗
       ptsTo (rb0.sp + 0xb8#64) .full (lbBuf.take 16) ∗
       ptsToUninit (rb0.sp + 0xd0#64) 8 ∗
       ptsToUninit (rb0.sp + 0xd8#64) 8) post := by
  sym_steps
  exact Reaches.mono_pre (by sep_frame) (hdone _ _ _)

-- 3b. Subslice (`offSlice > 0`) reads/writes across `writeSlice`, `readSlice`, `let`-bound FVar,
--     lower-bound `List.take`, and suffix store into `ptsToUninit` following `unknownBuf.take 16`.
@[expose] def subsliceAccessAtom : CodeAtom :=
  { id := { unit := "widget_subslice_access.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xf9400be2#32, -- 0x00: ldr x2, [sp, #0x10]   (off 8 inside `let sliceLet := buf64.take 16` at sp+0x08)
      0xf9401be3#32, -- 0x04: ldr x3, [sp, #0x30]   (off 8 inside `writeSlice buf32 0 (leBytes64 v0)` at sp+0x28)
      0xf9402be4#32, -- 0x08: ldr x4, [sp, #0x50]   (off 8 inside `readSlice buf64 0 32` at sp+0x48)
      0xf9403be5#32, -- 0x0c: ldr x5, [sp, #0x70]   (off 8 inside `lbBuf.take 16` at sp+0x68)
      0xf90053e2#32, -- 0x10: str x2, [sp, #0xa0]   (off 8 suffix store into `ptsToUninit (sp+0x98) 16` after `unknownBuf.take 16`)
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [] }

set_option maxHeartbeats 200000 in
theorem test_stepper_subslice_let_and_uninit_suffix
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0)
    (buf64 buf32 unknownBuf lbBuf : List (BitVec 8))
    (hbuf64 : buf64.length = 64)
    (hbuf32 : buf32.length = 32)
    (hlb : 32 ≤ lbBuf.length)
    (v0 : BitVec 64)
    (post : BitVec 64 → SepProp)
    (hdone : ∀ rb' bsA0,
      Reaches onExit rb0.x30
        (CodeAtomLoaded subsliceAccessAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb0.sp + 0x08#64) .full (buf64.take 16) ∗
         ptsTo (rb0.sp + 0x28#64) .full (writeSlice buf32 0 (leBytes64 v0)) ∗
         ptsTo (rb0.sp + 0x48#64) .full (readSlice buf64 0 32) ∗
         ptsTo (rb0.sp + 0x68#64) .full (lbBuf.take 16) ∗
         ptsTo (rb0.sp + 0x78#64) .full (unknownBuf.take 16) ∗
         ptsToUninit (rb0.sp + 0x98#64) 8 ∗
         ptsTo (rb0.sp + 0xa0#64) .full bsA0) post) :
    let sliceLet := buf64.take 16
    Reaches onExit (pl.atomAddr subsliceAccessAtom.id)
      (CodeAtomLoaded subsliceAccessAtom pl ∗ regsOwn rb0 ∗
       ptsTo (rb0.sp + 0x08#64) .full sliceLet ∗
       ptsTo (rb0.sp + 0x28#64) .full (writeSlice buf32 0 (leBytes64 v0)) ∗
       ptsTo (rb0.sp + 0x48#64) .full (readSlice buf64 0 32) ∗
       ptsTo (rb0.sp + 0x68#64) .full (lbBuf.take 16) ∗
       ptsTo (rb0.sp + 0x78#64) .full (unknownBuf.take 16) ∗
       ptsToUninit (rb0.sp + 0x98#64) 16) post := by
  intro sliceLet
  sym_steps
  exact Reaches.mono_pre (by sep_frame) (hdone _ _)

-- 3c. Negative `#guard_msgs` test: out-of-range load beyond `unknownBuf.take 16` is pruned fast
--     by `byteListLengthUpperBound?` and fails cleanly with the standard error.
@[expose] def oobReadAtom : CodeAtom :=
  { id := { unit := "widget_oob_read.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xf9400fe2#32 -- 0x00: ldr x2, [sp, #0x18] (offset 16 beyond `sp + 0x08`, outside `take 16`)
    ]
    relocs := [] }

/--
error: sym_step: no readable `ptsTo` / `RODataAtomLoaded` found covering address `rb0.sp + 24#64` (8 bytes)
-/
#guard_msgs in
theorem test_stepper_oob_take_pruned
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : rb0.sp.toNat % 16 = 0) (unknownBuf : List (BitVec 8))
    (post : BitVec 64 → SepProp) :
    Reaches onExit (pl.atomAddr oobReadAtom.id)
      (CodeAtomLoaded oobReadAtom pl ∗ regsOwn rb0 ∗
       ptsTo (rb0.sp + 0x08#64) .full (unknownBuf.take 16)) post := by
  sym_step

end AtomSep.Testing.SliceAndStepperPerf

end
