/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression & Performance Tests for `sym_call` Fast Paths (`ProofLib:Testing`)

Covers:
1. Ground offset/length fast-reject in `tryCarveCallPtsToFromAtom?` across a 30-slot stack frame
   with many local arithmetic hypotheses before carving a 16-byte mid-slice from a 32-byte buffer.
2. Pre-proved `FrameX30` / `FrameX16` lookup (`#derive_abi_frames` and local hypotheses),
   `Simp.Context` reuse on fallback, and single-pass `AbiSpec.pre` simplification in `sym_call`.
3. `O(log K)` `CodeWordTree.lookupRaw` / `word32MaskEq_of_lookupRaw` witness for relocated
   `.call26` (zero and non-zero addend) and `.jump26` tail calls at ~2 KB offsets inside a
   multi-kilobyte `CodeAtom` (both elaboration and kernel time), plus fallback on small atoms.
4. Cached `Simp.Context` in `proveBv64AddrEq?` across repeated address-equivalence checks.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.SymCallPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Helpers & Fixtures -/

@[expose] def repNop (n : Nat) : List (BitVec 8) :=
  match n with
  | 0 => []
  | k + 1 => 0x1f#8 :: 0x20#8 :: 0x03#8 :: 0xd5#8 :: repNop k

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## Section 1: 30-Slot Stack Frame Carving Fast-Reject -/

/-- Callee taking a 16-byte slice at `rb.x0` and leaving it unchanged. -/
@[expose] def slice16Spec (bs : List (BitVec 8)) : AbiSpec where
  pre rb := ptsTo rb.x0 .full bs ∗ ⌜bs.length = 16⌝
  post rb _ := ptsTo rb.x0 .full bs
  stackNeed := 0

#derive_abi_frames slice16Spec

/-- Small caller atom with a single relocated `BL` at offset `0`. -/
@[expose] def stackCarveAtomId : AtomId := { unit := "widget_symcall.o", idx := 1 }

@[expose] def stackCarveAtom : CodeAtom :=
  { id := stackCarveAtomId
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xa9007bfd#32, -- 0x04: stp x29, x30, [sp]
      0x94000000#32, -- 0x08: bl widget_slice16
      0xa9407bfd#32, -- 0x0c: ldp x29, x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "widget_slice16" false, addend := 0 }
    ] }

/-- Build 30 consecutive 8-byte stack slots at `sp + 0 .. sp + 232`. -/
@[expose] def stackSlots30 (sp : BitVec 64) (v : BitVec 64) : SepProp :=
  ptsTo (sp + 0#64) .full (leBytes64 v) ∗
  ptsTo (sp + 8#64) .full (leBytes64 v) ∗
  ptsTo (sp + 16#64) .full (leBytes64 v) ∗
  ptsTo (sp + 24#64) .full (leBytes64 v) ∗
  ptsTo (sp + 32#64) .full (leBytes64 v) ∗
  ptsTo (sp + 40#64) .full (leBytes64 v) ∗
  ptsTo (sp + 48#64) .full (leBytes64 v) ∗
  ptsTo (sp + 56#64) .full (leBytes64 v) ∗
  ptsTo (sp + 64#64) .full (leBytes64 v) ∗
  ptsTo (sp + 72#64) .full (leBytes64 v) ∗
  ptsTo (sp + 80#64) .full (leBytes64 v) ∗
  ptsTo (sp + 88#64) .full (leBytes64 v) ∗
  ptsTo (sp + 96#64) .full (leBytes64 v) ∗
  ptsTo (sp + 104#64) .full (leBytes64 v) ∗
  ptsTo (sp + 112#64) .full (leBytes64 v) ∗
  ptsTo (sp + 120#64) .full (leBytes64 v) ∗
  ptsTo (sp + 128#64) .full (leBytes64 v) ∗
  ptsTo (sp + 136#64) .full (leBytes64 v) ∗
  ptsTo (sp + 144#64) .full (leBytes64 v) ∗
  ptsTo (sp + 152#64) .full (leBytes64 v) ∗
  ptsTo (sp + 160#64) .full (leBytes64 v) ∗
  ptsTo (sp + 168#64) .full (leBytes64 v) ∗
  ptsTo (sp + 176#64) .full (leBytes64 v) ∗
  ptsTo (sp + 184#64) .full (leBytes64 v) ∗
  ptsTo (sp + 192#64) .full (leBytes64 v) ∗
  ptsTo (sp + 200#64) .full (leBytes64 v) ∗
  ptsTo (sp + 208#64) .full (leBytes64 v) ∗
  ptsTo (sp + 216#64) .full (leBytes64 v) ∗
  ptsTo (sp + 224#64) .full (leBytes64 v) ∗
  ptsTo (sp + 232#64) .full (leBytes64 v)

theorem test_stack_frame_30_slot_carve_fast_reject
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (v : BitVec 64) (buf : List (BitVec 8))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 : Nat)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hbuf : buf.length = 32)
    (_hn0 : n0 ≤ n1 + 4) (_hn1 : n1 ≤ n2 + 4) (_hn2 : n2 ≤ n3 + 4) (_hn3 : n3 ≤ n4 + 4)
    (_hn4 : n4 ≤ n5 + 4) (_hn5 : n5 ≤ n6 + 4) (_hn6 : n6 ≤ n7 + 4) (_hn7 : n7 ≤ n8 + 4)
    (_hn8 : n8 ≤ n9 + 4) (_hn9 : n9 ≤ n10 + 4) (_hn10 : n10 ≤ n11 + 4) (_hn11 : n11 ≤ n12 + 4)
    (_hn12 : n12 ≤ n13 + 4) (_hn13 : n13 ≤ n14 + 4) (_hn14 : n14 ≤ n15 + 4) (_hn15 : n15 ≤ 1024)
    (hven : pl.veneerAt stackCarveAtom.id 8 = none)
    (hcal : ∀ bs, AbiCallOk onExit (pl.symAddr "widget_slice16")
      (CodeAtomLoaded stackCarveAtom pl) (slice16Spec bs)) :
    Reaches onExit (pl.atomAddr stackCarveAtom.id)
      (CodeAtomLoaded stackCarveAtom pl ∗ regsOwn { rb0 with x0 := rb0.sp + 248#64 } ∗
        StackBelow rb0.sp cap ∗ stackSlots30 rb0.sp v ∗ ptsTo (rb0.sp + 240#64) .full buf)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          stackSlots30 rb0.sp v ∗ ptsTo (rb0.sp + 240#64) .full buf) := by
  dsimp only [stackSlots30]
  sym_stack_alloc 16
  sym_steps
  sym_call hcal
  sym_steps
  sym_stack_free
  sym_ret

/-- Callee taking a 4-byte prefix slice at `rb.x0` (`offIsZero` carve). -/
@[expose] def slice4Spec (bs : List (BitVec 8)) : AbiSpec where
  pre rb := ptsTo rb.x0 .full bs ∗ ⌜bs.length = 4⌝
  post rb _ := ptsTo rb.x0 .full bs
  stackNeed := 0

#derive_abi_frames slice4Spec as widgetSlice4Alias

theorem test_prefix_carve_and_alias_frame_lookup
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat) (v : BitVec 64)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hven : pl.veneerAt stackCarveAtom.id 8 = none)
    (hcal : ∀ bs, AbiCallOk onExit (pl.symAddr "widget_slice16")
      (CodeAtomLoaded stackCarveAtom pl) (slice4Spec bs)) :
    Reaches onExit (pl.atomAddr stackCarveAtom.id)
      (CodeAtomLoaded stackCarveAtom pl ∗ regsOwn { rb0 with x0 := rb0.sp } ∗
        StackBelow rb0.sp cap ∗ ptsTo rb0.sp .full (leBytes64 v))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsTo rb0.sp .full (leBytes64 v)) := by
  sym_stack_alloc 16
  sym_steps
  sym_call hcal
  sym_steps
  sym_stack_free
  sym_ret

/-- Callee taking `ys.take 16` where `ys.length = 4` (ensures `List.take k ys` with `k ≥ fullLen`
    is not prematurely rejected by `tryCarveCallPtsToFromAtom?`). -/
@[expose] def takeOverCapSpec (ys : List (BitVec 8)) : AbiSpec where
  pre rb := ptsTo rb.x0 .full (ys.take 16)
  post rb _ := ptsTo rb.x0 .full (ys.take 16)
  stackNeed := 0

#derive_abi_frames takeOverCapSpec

theorem test_prefix_carve_take_over_cap
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (v : BitVec 64) (ys : List (BitVec 8))
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hys : ys = (leBytes64 v).take 4)
    (hven : pl.veneerAt stackCarveAtom.id 8 = none)
    (hcal : AbiCallOk onExit (pl.symAddr "widget_slice16")
      (CodeAtomLoaded stackCarveAtom pl) (takeOverCapSpec ys)) :
    Reaches onExit (pl.atomAddr stackCarveAtom.id)
      (CodeAtomLoaded stackCarveAtom pl ∗ regsOwn { rb0 with x0 := rb0.sp } ∗
        StackBelow rb0.sp cap ∗ ptsTo rb0.sp .full (leBytes64 v))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsTo rb0.sp .full (leBytes64 v)) := by
  have hysLen : ys.length = 4 := by rw [hys]; simp [leBytes64]
  have hTakeEq : (leBytes64 v).take (ys.take 16).length = ys.take 16 := by
    rw [List.length_take, hysLen]; simp [hys, List.take_take]
  have _ := hTakeEq
  sym_stack_alloc 16
  sym_steps
  sym_call hcal
  sym_steps
  sym_stack_free
  sym_ret

/-! ## Section 2: `#derive_abi_frames` Fast Lookup, Veneer `FrameX16`, & Single-Pass `pre` Simp -/

/-- Multi-field `AbiSpec` with `#derive_abi_frames` derived `FrameX16` / `FrameX30`. -/
@[expose] def wideDerivedSpec (p0 p1 p2 p3 : BitVec 64) (v0 v1 v2 v3 : BitVec 64) : AbiSpec where
  pre rb :=
    ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
    ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3) ∗
    ⌜rb.x0 = p0 ∧ rb.x1 = p1 ∧ rb.x2 = p2 ∧ rb.x3 = p3⌝
  post _ rb' :=
    ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
    ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3) ∗
    ⌜rb'.x0 = v0 + v1 + v2 + v3⌝
  stackNeed := 16

#derive_abi_frames wideDerivedSpec

/-- Identical multi-field `AbiSpec` WITHOUT `#derive_abi_frames` (exercises fallback `sCtx` reuse). -/
@[expose] def wideFallbackSpec (p0 p1 p2 p3 : BitVec 64) (v0 v1 v2 v3 : BitVec 64) : AbiSpec where
  pre rb :=
    ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
    ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3) ∗
    ⌜rb.x0 = p0 ∧ rb.x1 = p1 ∧ rb.x2 = p2 ∧ rb.x3 = p3⌝
  post _ rb' :=
    ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
    ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3) ∗
    ⌜rb'.x0 = v0 + v1 + v2 + v3⌝
  stackNeed := 16

@[expose] def multiCallAtomId : AtomId := { unit := "widget_symcall.o", idx := 2 }

@[expose] def multiCallAtom : CodeAtom :=
  { id := multiCallAtomId
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xa9007bfd#32, -- 0x04: stp x29, x30, [sp]
      0x94000000#32, -- 0x08: bl widget_wide_derived
      0xaa1303e0#32, -- 0x0c: mov x0, x19
      0xaa1403e1#32, -- 0x10: mov x1, x20
      0xaa1503e2#32, -- 0x14: mov x2, x21
      0xaa1603e3#32, -- 0x18: mov x3, x22
      0x94000000#32, -- 0x1c: bl widget_wide_derived (via veneer)
      0xaa1303e0#32, -- 0x20: mov x0, x19
      0xaa1403e1#32, -- 0x24: mov x1, x20
      0xaa1503e2#32, -- 0x28: mov x2, x21
      0xaa1603e3#32, -- 0x2c: mov x3, x22
      0x94000000#32, -- 0x30: bl widget_wide_fallback
      0xa9407bfd#32, -- 0x34: ldp x29, x30, [sp]
      0x910043ff#32, -- 0x38: add sp, sp, #16
      0xd65f03c0#32  -- 0x3c: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "widget_wide_derived" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "widget_wide_derived" false, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "widget_wide_fallback" false, addend := 0 }
    ] }

theorem test_derived_and_fallback_frame_regs
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (p0 p1 p2 p3 v0 v1 v2 v3 venAddr : BitVec 64)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 32 ≤ cap)
    (hven8 : pl.veneerAt multiCallAtom.id 8 = none)
    (hven28 : pl.veneerAt multiCallAtom.id 28 = some venAddr)
    (hven48 : pl.veneerAt multiCallAtom.id 48 = none)
    (hTgtAlign : (pl.symAddr "widget_wide_derived").toNat % 4 = 0)
    (hcalD : AbiCallOk onExit (pl.symAddr "widget_wide_derived")
      (CodeAtomLoaded multiCallAtom pl) (wideDerivedSpec p0 p1 p2 p3 v0 v1 v2 v3))
    (hcalF : AbiCallOk onExit (pl.symAddr "widget_wide_fallback")
      (CodeAtomLoaded multiCallAtom pl) (wideFallbackSpec p0 p1 p2 p3 v0 v1 v2 v3)) :
    let ctx := CodeAtomLoaded multiCallAtom pl ∗
      VeneerLoaded venAddr (pl.symAddr "widget_wide_derived")
    let rbInit : MachineRegs :=
      { rb0 with x0 := p0, x1 := p1, x2 := p2, x3 := p3,
                 x19 := p0, x20 := p1, x21 := p2, x22 := p3 }
    Reaches onExit (pl.atomAddr multiCallAtom.id)
      (ctx ∗ regsOwn rbInit ∗ StackBelow rb0.sp cap ∗
        ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
        ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rbInit rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsTo p0 .full (leBytes64 v0) ∗ ptsTo p1 .full (leBytes64 v1) ∗
          ptsTo p2 .full (leBytes64 v2) ∗ ptsTo p3 .full (leBytes64 v3) ∗
          ⌜rb'.x0 = v0 + v1 + v2 + v3⌝) := by
  intro ctx rbInit
  sym_stack_alloc 16
  sym_steps
  sym_call hcalD
  sym_steps
  sym_call hcalD
  sym_steps
  sym_call hcalF
  sym_steps
  sym_stack_free
  sym_ret

/-! ## Section 3: Multi-KB `CodeAtom` Relocated `.call26` & `.jump26` via `CodeWordTree` -/

/-- Simple `AbiSpec` for high-offset call/tail-call benchmarks. -/
@[expose] def incX0Spec : AbiSpec where
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = rb.x0 + 1#64⌝
  stackNeed := 0

#derive_abi_frames incX0Spec

/-- 2,048-byte (512-word) `CodeAtom` with relocated `.call26` (zero and non-zero addend)
    and `.jump26` tail-call sites at bytes `2024..2044` (`0x7e8..0x7fc`). -/
@[expose] def largeCallAtomId : AtomId := { unit := "widget_symcall.o", idx := 3 }

@[expose] def largeCallAtomBytes : List (BitVec 8) :=
  repNop 504 ++ wordsToBytes [
    0xd10043ff#32, -- 0x7e0 (2016): sub sp, sp, #16
    0xa9007bfd#32, -- 0x7e4 (2020): stp x29, x30, [sp]
    0x94000000#32, -- 0x7e8 (2024): bl widget_nop_a
    0x94000000#32, -- 0x7ec (2028): bl widget_nop_b
    0x94000000#32, -- 0x7f0 (2032): bl widget_nop_c (+4)
    0x94000000#32, -- 0x7f4 (2036): bl widget_nop_a
    0xa9407bfd#32, -- 0x7f8 (2040): ldp x29, x30, [sp]
    0x910043ff#32, -- 0x7fc (2044): add sp, sp, #16
    0x14000000#32  -- 0x800 (2048): b  widget_nop_tail (.jump26)
  ]

@[expose] def largeCallAtom : CodeAtom :=
  { id := largeCallAtomId
    align := 16
    bytes := largeCallAtomBytes
    relocs := [
      { offset := 2024, kind := .call26, target := .sym "widget_nop_a" false, addend := 0 },
      { offset := 2028, kind := .call26, target := .sym "widget_nop_b" false, addend := 0 },
      { offset := 2032, kind := .call26, target := .sym "widget_nop_c" false, addend := 4 },
      { offset := 2036, kind := .call26, target := .sym "widget_nop_a" false, addend := 0 },
      { offset := 2048, kind := .jump26, target := .sym "widget_nop_tail" false, addend := 0 }
    ] }

theorem test_large_2kb_atom_reloc_call26_and_jump26
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hven1 : pl.veneerAt largeCallAtom.id 2024 = none)
    (hven2 : pl.veneerAt largeCallAtom.id 2028 = none)
    (hven3 : pl.veneerAt largeCallAtom.id 2032 = none)
    (hven4 : pl.veneerAt largeCallAtom.id 2036 = none)
    (hven5 : pl.veneerAt largeCallAtom.id 2048 = none)
    (hA : AbiCallOk onExit (pl.symAddr "widget_nop_a")
      (CodeAtomLoaded largeCallAtom pl) incX0Spec)
    (hB : AbiCallOk onExit (pl.symAddr "widget_nop_b")
      (CodeAtomLoaded largeCallAtom pl) incX0Spec)
    (hC : AbiCallOk onExit (pl.symAddr "widget_nop_c" + 4#64)
      (CodeAtomLoaded largeCallAtom pl) incX0Spec)
    (hTail : AbiCallOk onExit (pl.symAddr "widget_nop_tail")
      (CodeAtomLoaded largeCallAtom pl) incX0Spec) :
    Reaches onExit (pl.atomAddr largeCallAtom.id + BitVec.ofNat 64 2016)
      (CodeAtomLoaded largeCallAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = rb0.x0 + 5#64⌝) := by
  sym_stack_alloc 16
  sym_steps
  sym_call hA
  sym_call hB
  sym_call hC
  sym_call hA
  sym_steps
  sym_stack_free
  sym_call hTail
  bv_omega

/-- Small `CodeWordTree` exercising `.relocLeaf` validation, relocation exclusion in `lookup`,
    and `O(log K)` raw-word extraction via `lookupRaw` / `word32MaskEq_of_lookupRaw`. -/
@[expose] def relocLeafUnitTree : CodeWordTree :=
  .branch 3
    (.branch 1 (.leaf (some 0xd10043ff#32))
      (.branch 1 (.leaf (some 0xa9007bfd#32)) (.relocLeaf 0x94000000#32)))
    (.branch 1 (.leaf (some 0xa9407bfd#32))
      (.branch 1 (.leaf (some 0x910043ff#32)) (.leaf (some 0xd65f03c0#32))))

theorem test_relocLeaf_tree_valid :
    relocLeafUnitTree.Valid stackCarveAtom 6 = true := rfl

theorem test_relocLeaf_lookup_excluded :
    relocLeafUnitTree.lookup 2 = none := rfl

theorem test_relocLeaf_lookupRaw_hit :
    relocLeafUnitTree.lookupRaw 2 = some 0x94000000#32 := rfl

theorem test_relocLeaf_word32MaskEq :
    (Arm64.word32OfBytesLE stackCarveAtom.bytes 8) &&& 0xfc000000#32 = 0x94000000#32 :=
  CodeWordTree.word32MaskEq_of_lookupRaw test_relocLeaf_tree_valid

/-- A `.relocLeaf` carrying a mismatched 32-bit word is rejected by `CodeWordTree.Valid`. -/
@[expose] def relocLeafBogusTree : CodeWordTree :=
  .branch 3
    (.branch 1 (.leaf (some 0xd10043ff#32))
      (.branch 1 (.leaf (some 0xa9007bfd#32)) (.relocLeaf 0x14000000#32)))
    (.branch 1 (.leaf (some 0xa9407bfd#32))
      (.branch 1 (.leaf (some 0x910043ff#32)) (.leaf (some 0xd65f03c0#32))))

theorem test_relocLeaf_bogus_rejected :
    relocLeafBogusTree.Valid stackCarveAtom 6 = false := rfl

/--
error: could not synthesize default value for parameter 'hlookup' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  relocLeafUnitTree.lookup (8 / 4)
is not definitionally equal to the right-hand side
  some 2483027968#32

pl : LinkPlacement
⊢ relocLeafUnitTree.lookup (8 / 4) = some 2483027968#32
-/
#guard_msgs in
theorem test_relocLeaf_cannot_forge_codeWordAt (pl : LinkPlacement) :
    CodeAtomLoaded stackCarveAtom pl ⊢ CodeWordAt stackCarveAtom.id pl 8 0x94000000#32 :=
  CodeWordTree.codeWordAt_of_lookup test_relocLeaf_tree_valid

/-! ## Section 4: `proveBv64AddrEq?` Cached `Simp.Context` -/

@[expose] def addrEqSpec (base off1 off2 : BitVec 64) (v : BitVec 64) : AbiSpec where
  pre rb := ptsTo (base + (off1 + off2)) .full (leBytes64 v) ∗ ⌜rb.x0 = (base + off1) + off2⌝
  post _ _ := ptsTo (base + (off1 + off2)) .full (leBytes64 v)
  stackNeed := 0

#derive_abi_frames addrEqSpec

theorem test_bv64_addr_eq_cached_simp
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (base off1 off2 v : BitVec 64)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hven : pl.veneerAt stackCarveAtom.id 8 = none)
    (hcal : AbiCallOk onExit (pl.symAddr "widget_slice16")
      (CodeAtomLoaded stackCarveAtom pl) (addrEqSpec base off1 off2 v)) :
    Reaches onExit (pl.atomAddr stackCarveAtom.id)
      (CodeAtomLoaded stackCarveAtom pl ∗ regsOwn { rb0 with x0 := (base + off1) + off2 } ∗
        StackBelow rb0.sp cap ∗ ptsTo ((base + off1) + off2) .full (leBytes64 v))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsTo (base + (off1 + off2)) .full (leBytes64 v)) := by
  sym_stack_alloc 16
  sym_steps
  sym_call hcal
  sym_steps
  sym_stack_free
  sym_ret

end AtomSep.Testing.SymCallPerf

end
