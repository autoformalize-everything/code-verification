/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Extract.Bridge
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.High.Fuse
import ProofLib.VDec.High.Norm
import ProofLib.VDec.High.Control
import ProofLib.VDec.High.Lens
import ProofLib.VDec.High.Functional
import ProofLib.VDec.High.StoreCoalesce
import ProofLib.Sep.Tactics

/-!
# VDec High-Level Lifting & Abstraction Regression Tests (`ProofLib.Testing.VDec.HighLiftTests`)

Real-binary (`clang --target=aarch64-linux-musl -O2`) and unit regression suite covering:
1. **`Norm` (`vdec_norm`)**: Real `-O2` `ascii_digit_class` (`InstCombine` unsigned range-shift +
   `cmn` + 32↔64 cast collapse) lifted verbatim via `arm64-decompile --emit-high` → `AtomSep.AbiCallOk`.
2. **`Functional`**: Aliased `&T` read-only borrow `RO R P` (`RO.dup` / `RO.dup_sep`), `ValidPtr`,
   `StrRef`, `PartialInit`, `OutSliceRepr`, `AbiRepr` / `LawfulAbiRepr`, and value-passing
   `functionalMutAbiSpec` / `functionalSretAbiSpec` (`StructA → StructB`) `AbiCallOk` bridges.
3. **`StoreCoalesce` (`vdec_coalesce`)**: Real `-O2` `write_pair_asc` coalesced via
   `SingleRegionRw` / `vdec_coalesce` → `WordLayout` / `AtomSep.AbiCallOk`, plus out-of-order
   scalar + SIMD `u128`/`u256` (`stp q,q`) initialization via `tabulateOptWords`,
   `writeOptSlice_words_u256`, and `rwBytesOwn_wordsToOptBytes_entails_wordLayout`.
4. **Negative `#guard_msgs` soundness tests** and **strict 3-axiom pinning** via `#print axioms`.
-/

set_option autoImplicit false

namespace VDec.Testing.HighLift

open Arm64 Arm64.Process Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.ABI.Rust
open VDec.IR VDec.Lift VDec.Extract VDec.High

private def calleeSavedSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

/-! ## 1. `Norm` (`vdec_norm`) & Real `-O2` Range-Shift + `cmn` (`ascii_digit_class`) -/

section NormTests

/-- Compiled from `uint64_t ascii_digit_class(uint32_t c)` (`clang --target=aarch64-linux-musl -O2`):
    `sub w9,w0,#0x30; mov w10,w0; mov w8,#2; sub x10,x10,#0x26; cmp w9,#9; csel x9,xzr,x10,hi;
     cmn w0,#5; csel x0,x8,x9,eq; ret`. -/
private def ascii_digit_classAtom : CodeAtom := {
  id := ⟨"highlift", 1⟩, debugName := "ascii_digit_class", align := 4, relocs := []
  bytes := [0x09#8, 0xc0#8, 0x00#8, 0x51#8, 0xea#8, 0x03#8, 0x00#8, 0x2a#8,
            0x48#8, 0x00#8, 0x80#8, 0x52#8, 0x4a#8, 0x99#8, 0x00#8, 0xd1#8,
            0x3f#8, 0x25#8, 0x00#8, 0x71#8, 0xe9#8, 0x83#8, 0x8a#8, 0x9a#8,
            0x1f#8, 0x14#8, 0x00#8, 0x31#8, 0x00#8, 0x01#8, 0x89#8, 0x9a#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
}

private def ascii_digit_class_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .addSubImm .W32 .SUB (.gpr 9#5) (.gpr 0#5) 48#12 false },
    { inst := .logicalShift .W32 .ORR (.gpr 10#5) (.xzr) (.gpr 0#5) .LSL 0 },
    { inst := .moveWide .W32 .MOVZ (.gpr 8#5) 0x2#16 0 },
    { inst := .addSubImm .W64 .SUB (.gpr 10#5) (.gpr 10#5) 38#12 false },
    { inst := .addSubImm .W32 .SUBS (.xzr) (.gpr 9#5) 9#12 false },
    { inst := .condSelect .W64 .CSEL (.gpr 9#5) (.xzr) (.gpr 10#5) .HI },
    { inst := .addSubImm .W32 .ADDS (.xzr) (.gpr 0#5) 5#12 false },
    { inst := .condSelect .W64 .CSEL (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .EQ }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def ascii_digit_classMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [ascii_digit_class_blk_0] }

private def ascii_digit_classHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 1 }]
  retRegs := abiRetRegs 1
}

private def ascii_digit_class_ir_0 : BasicBlock := {
  params := [.i64], term := .ret [0]
  ops := [
    .pure .trunc64to32 [0], .pure (.const32 0x30#32) [], .pure .sub32 [1, 0],
    .pure (.const32 0x0#32) [], .pure .trunc64to32 [4], .pure .or32 [1, 0],
    .pure (.const32 0x2#32) [], .pure .zext32to64 [1], .pure (.const64 0x26#64) [],
    .pure .sub64 [1, 0], .pure (.const32 0x9#32) [], .pure .sub32 [8, 0],
    .pure .subFlags32 [9, 1], .pure (.const64 0x0#64) [], .pure (.csel64 .HI) [0, 4, 1],
    .pure .trunc64to32 [15], .pure (.const32 0x5#32) [], .pure .add32 [1, 0],
    .pure .addFlags32 [2, 1], .pure .zext32to64 [12], .pure (.csel64 .EQ) [0, 5, 1]
  ]
}

private def ascii_digit_classIR : IRFn :=
  { name := "", entry := 0, params := [.i64], retTys := [.i64], allocas := [],
    blocks := [ascii_digit_class_ir_0] }

private theorem ascii_digit_class_decompiled :
    checkFnDecompiled ascii_digit_classAtom ascii_digit_classMachCFG
      ascii_digit_classHints ascii_digit_classIR = true := by decide +kernel

private theorem ascii_digit_class_all64 : ascii_digit_classHints.allBlockIn64 = true := by
  decide +kernel

private def ascii_digit_classPure (p0 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 32 := p0.truncate 32 - 0x30#32
  let v6 : BitVec 32 := 0x0#32 ||| p0.truncate 32
  let v10 : BitVec 64 := v6.zeroExtend 64 - 0x26#64
  let v15 : BitVec 64 := if ConditionHolds .HI (subPState v3 0x9#32) then 0x0#64 else v10
  if ConditionHolds .EQ (addPState (p0.truncate 32) 0x5#32) then (0x2#32).zeroExtend 64 else v15

private theorem ascii_digit_classPure_eq (symAddr : SymId → BitVec 64)
    (mem : List ReadRegion) (a0 : BitVec 64) :
    evalPureFuel ascii_digit_classIR symAddr mem 1 ascii_digit_classIR.entry [.i64 a0] =
      some [.i64 (ascii_digit_classPure a0)] := by
  rw [evalPureFuel_succ_blk (blk := ascii_digit_class_ir_0) rfl]
  dsimp only [ascii_digit_class_ir_0, ascii_digit_classPure]
  ir_pure_blk_ops; ir_pure_blk_ret

/-- Verbatim `arm64-decompile --emit-high` output for `ascii_digit_class`. -/
private def ascii_digit_classHigh (c : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 32 := c.truncate 32
  let v10 : BitVec 64 := v1.zeroExtend 64 - 0x26#64
  let v15 : BitVec 64 := if (v1 < 0x30#32 ∨ 0x39#32 < v1) then 0x0#64 else v10
  if v1 == 0xfffffffb#32 then 0x2#64 else v15

private theorem ascii_digit_classHigh_eq_pure (c : BitVec 64) :
    ascii_digit_classHigh c = ascii_digit_classPure c := by
  dsimp only [ascii_digit_classHigh, ascii_digit_classPure]
  vdec_fuse; vdec_norm; simp only [decide_eq_true_eq]; rfl

private def asciiDigitClassSpec (c : BitVec 32) : BitVec 64 :=
  if c = 0xfffffffb#32 then 2#64
  else if 0x30#32 ≤ c ∧ c ≤ 0x39#32 then (c - 0x30#32).zeroExtend 64 + 10#64
  else 0#64

private theorem ascii_digit_classHigh_eq_spec (a0 : BitVec 64) :
    ascii_digit_classHigh a0 = asciiDigitClassSpec (a0.truncate 32) := by
  dsimp only [ascii_digit_classHigh, asciiDigitClassSpec]
  by_cases h5 : a0.truncate 32 = 0xfffffffb#32
  · simp [h5]
  · have h5b : (a0.truncate 32 == 0xfffffffb#32) = false := beq_false_of_ne h5
    simp only [h5, ↓reduceIte, h5b, Bool.false_eq_true]
    by_cases hr : 0x30#32 ≤ a0.truncate 32 ∧ a0.truncate 32 ≤ 0x39#32
    · have hnot : ¬ (a0.truncate 32 < 0x30#32 ∨ 0x39#32 < a0.truncate 32) := by
        simp only [BitVec.le_def, BitVec.lt_def] at hr ⊢; omega
      simp only [hr, hnot, ↓reduceIte, and_self]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.le_def, BitVec.toNat_setWidth] at hr
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth]
      have h30 : (0x30#32 : BitVec 32).toNat = 48 := rfl
      have h39 : (0x39#32 : BitVec 32).toNat = 57 := rfl
      have h26 : (0x26#64 : BitVec 64).toNat = 38 := rfl
      have h10 : (10#64 : BitVec 64).toNat = 10 := rfl
      rw [h30, h39] at hr; rw [h30, h26, h10]; omega
    · have hout : a0.truncate 32 < 0x30#32 ∨ 0x39#32 < a0.truncate 32 := by
        simp only [BitVec.le_def, BitVec.lt_def] at hr ⊢; omega
      simp [hr, hout]

private theorem ascii_digit_class_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded ascii_digit_classAtom pl) :
    AbiCallOk onExit (pl.atomAddr ascii_digit_classAtom.id) ctx
      (pureAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => asciiDigitClassSpec (rb.x0.truncate 32))) := by
  refine liftFnAtom_pure_sound ascii_digit_classAtom ascii_digit_classMachCFG
    ascii_digit_classHints ascii_digit_classIR 1
    (fun _ => True) (fun _ => []) (fun rb => asciiDigitClassSpec (rb.x0.truncate 32)) (fun _ => 1)
    hctx ascii_digit_class_decompiled ascii_digit_class_all64 rfl rfl rfl ?_ ?_
  · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  · intro rb _
    rw [readCallArgVals_1, ascii_digit_classPure_eq, ← ascii_digit_classHigh_eq_pure,
      ascii_digit_classHigh_eq_spec]

/-- Unit check of `vdec_norm` on cast-tower collapse, unsigned range-shift, and `cmn`. -/
private theorem test_vdec_norm_cast_tower_cmn (x : BitVec 32) (y : BitVec 64) :
    (((x.zeroExtend 64 &&& 0xffffffff#64).truncate 32) = x) ∧
    (ConditionHolds .CC (subPState (x - 0x30#32) 0xa#32) = decide (0x30#32 ≤ x ∧ x < 0x3a#32)) ∧
    (ConditionHolds .EQ (addPState y 0x5#64) = (y == -5#64)) :=
  ⟨by vdec_norm, by vdec_fuse; vdec_norm; rfl, by vdec_fuse; vdec_norm⟩

end NormTests

/-! ## 4. `Functional`: Aliased `RO`, `ValidPtr`, `StrRef`, `PartialInit`, `OutSliceRepr`, `AbiSpec` -/

section FunctionalTests

private structure PairA where
  lo : BitVec 64
  hi : BitVec 64
  deriving DecidableEq, Repr, Inhabited

private def PairA.codec : StructCodec PairA :=
  StructCodec.ofBytes 16
    (fun bs => some ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0⟩)
    (fun p => Arm64.leBytes64 p.lo ++ Arm64.leBytes64 p.hi)
    (fun p => by simp [AtomSep.Pure.leBytes64_length])
    (fun ⟨lo, hi⟩ => by
      have hlen : (Arm64.leBytes64 lo).length = 8 := AtomSep.Pure.leBytes64_length lo
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.take_of_length_le (Nat.le_of_eq hlen),
        List.drop_of_length_le (Nat.le_of_eq hlen),
        List.nil_append, AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word64OfBytesLE_leBytes64])

@[instance_reducible]
private def PairA.lawfulAbiRepr : LawfulAbiRepr PairA :=
  StructCodec.toLawfulAbiRepr_ofBytes 16
    (fun bs => some ⟨Arm64.word64OfBytesLE (bs.take 8) 0, Arm64.word64OfBytesLE (bs.drop 8) 0⟩)
    (fun p => Arm64.leBytes64 p.lo ++ Arm64.leBytes64 p.hi)
    (fun p => by simp [AtomSep.Pure.leBytes64_length])
    (fun ⟨lo, hi⟩ => by
      have hlen : (Arm64.leBytes64 lo).length = 8 := AtomSep.Pure.leBytes64_length lo
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.take_of_length_le (Nat.le_of_eq hlen),
        List.drop_of_length_le (Nat.le_of_eq hlen),
        List.nil_append, AtomSep.Pure.word64OfBytesLE_leBytes64,
        AtomSep.Pure.word64OfBytesLE_leBytes64])

/-- Aliased `&T` read-only borrow (`x.eq(&x)`) via `RO.dup` & `RO.dup_sep` with zero `Dfrac` splitting. -/
private theorem test_ro_aliased_eq_self (R : SepProp) (p : BitVec 64) (a : PairA)
    (h : RO R (structOwnRO PairA.codec .discarded p a)) :
    (RO R (structOwnRO PairA.codec .discarded p a) ∧ RO R (structOwnRO PairA.codec .discarded p a)) ∧
    RO R (structOwnRO PairA.codec .discarded p a ∗ structOwnRO PairA.codec .discarded p a) :=
  ⟨h.dup, h.dup_sep⟩

/-- `ValidPtr`, `StrRef`, `PartialInit`, and `OutSliceRepr` core laws. -/
private theorem test_validPtr_strRef_partialInit_outSlice (p : BitVec 64) (r : StrRef)
    (bs : List (BitVec 8)) (xs : List (BitVec 64)) (cap : Nat)
    (hvp : ValidPtr p 32) (hfull : xs.length = cap) :
    (p ≠ 0#64 ∧ p.toNat + 32 < 2 ^ 64 ∧ ValidPtr (p + 8#64) 16) ∧
    (StrRef.own .discarded r bs = (⌜StrRef.valid r bs⌝ ∗ ptsTo r.addr .discarded bs)) ∧
    (PartialInit.own (R := PairA.lawfulAbiRepr.toAbiRepr) p (.full ⟨1#64, 2#64⟩) =
      structOwn PairA.codec p ⟨1#64, 2#64⟩) ∧
    (ptsToUninit p (8 * cap) ⊢ OutSliceRepr 8 Arm64.leBytes64 p cap []) ∧
    (OutSliceRepr 8 Arm64.leBytes64 p cap xs ⊢ PtsToArray p .full 8 Arm64.leBytes64 xs) :=
  ⟨⟨hvp.ne_zero, hvp.no_wrap, hvp.subslice (off := 8) (m := 16) (by omega)⟩,
   StrRef.own_eq_valid_ptsTo .discarded r bs,
   PartialInit.collapse_full (R := PairA.lawfulAbiRepr.toAbiRepr) rfl,
   OutSliceRepr.empty 8 Arm64.leBytes64 p cap,
   OutSliceRepr.full 8 Arm64.leBytes64 p cap xs hfull⟩

/-- Value-passing `&mut StructA` (`functionalMutAbiSpec`) and `&StructA → sret StructB`
    (`functionalSretAbiSpec`) `AbiCallOk` bridges. -/
private theorem test_functional_mut_and_sret_bridges
    {onExit : ProcessOutcome → Prop} {eMut eSret : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
    (a : PairA) (fMut fSret : PairA → PairA)
    (hMut : AbiCallOk onExit eMut ctx
      (stateVoidAbiSpec 16 (fun _ => True) (fun _ => [])
        (fun rb => [(rb.x0, PairA.codec.encode a)])
        (fun rb => [(rb.x0, PairA.codec.encode (fMut a))])))
    (hSret : AbiCallOk onExit eSret ctx
      (stateVoidAbiSpec 16 (fun _ => True)
        (fun rb => [(rb.x0, .discarded, Arm64.leBytes64 a.lo ++ Arm64.leBytes64 a.hi)])
        (fun rb => [(rb.x8, List.replicate PairA.codec.size none)])
        (fun rb => [(rb.x8, PairA.codec.encode (fSret a))]))) :
    AbiCallOk onExit eMut ctx (functionalMutAbiSpec PairA.codec 16 (·.x0) a (fun _ => True) R fMut) ∧
    AbiCallOk onExit eSret ctx
      (functionalSretAbiSpec PairA.codec PairA.codec 16 (·.x0) (·.x8) .discarded a (fun _ => True) R fSret) := by
  refine ⟨?_, ?_⟩
  · exact abiCallOk_functionalMut (roOf := fun _ => []) (Nat.le_refl 16) (fun _ _ => trivial)
      (fun _ _ => sepPersistent_regionsOwn_discarded (fun _ h => nomatch h))
      (fun _ _ => RO.emp_right _) hMut
  · exact abiCallOk_functionalSret (extraRo := fun _ => []) (Nat.le_refl 16) rfl (fun _ _ => trivial)
      (fun _ _ => sepPersistent_regionsOwn_discarded (fun _ h => nomatch h))
      (fun _ _ => RO.emp_right _) hSret

end FunctionalTests

/-! ## 5. `StoreCoalesce` (`vdec_coalesce`, `WordLayout`, SIMD `u256`) & Real `-O2` `write_pair_asc` -/

section StoreCoalesceTests

/-- Compiled from `dst[0]=a; dst[1]=b; dst[2]=c; dst[3]=d;` (`clang --target=aarch64-linux-musl -O2`):
    `stp x1, x2, [x0]; stp x3, x4, [x0, #0x10]; ret`. -/
private def write_pair_ascAtom : CodeAtom := {
  id := ⟨"highlift", 4⟩, debugName := "write_pair_asc", align := 4, relocs := []
  bytes := [0x01#8, 0x08#8, 0x00#8, 0xa9#8, 0x03#8, 0x10#8, 0x01#8, 0xa9#8,
            0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
}

private def write_pair_asc_blk_0 : FnMachBlock := {
  startOff := 0
  insts := [
    { inst := .stp .W64 (.gpr 1#5) (.gpr 2#5) (.Offset (.gpr 0#5) 0x0#64) },
    { inst := .stp .W64 (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0x10#64) }
  ]
  term := some { inst := .ret (.gpr 30#5) }
}

private def write_pair_ascMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [write_pair_asc_blk_0] }

private def write_pair_ascHints : FnHints := {
  layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
  blockIns := [{ spOff := 0, symLocs := calleeSavedSymLocs, ssaLocs := abiEntryLocs 5 }]
  retRegs := abiRetRegs 0
}

private def write_pair_asc_ir_0 : BasicBlock := {
  params := [.i64, .i64, .i64, .i64, .i64], term := .ret []
  ops := [.storePair64 4 3 2, .pure (.const64 0x10#64) [], .pure .add64 [5, 0], .storePair64 0 3 2]
}

private def write_pair_ascIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64, .i64], retTys := [],
    allocas := [], blocks := [write_pair_asc_ir_0] }

private def write_pair_ascStateProg : StateProg := { fn := write_pair_ascIR, maxFuel := 1 }

private theorem write_pair_asc_decompiled :
    checkFnDecompiled write_pair_ascAtom write_pair_ascMachCFG
      write_pair_ascHints write_pair_ascIR = true := by decide +kernel

private theorem write_pair_asc_all64 : write_pair_ascHints.allBlockIn64 = true := by decide +kernel

private theorem write_pair_asc_extractState :
    extractState write_pair_ascIR = some write_pair_ascStateProg := by decide +kernel

private def write_pair_ascPure (p0 p1 p2 p3 p4 : BitVec 64) (rw : List RWRegion) :
    Option (List RWRegion) := do
  let rw ← writeRWRegions rw p0 (Arm64.leBytes64 p1 ++ Arm64.leBytes64 p2)
  let rw ← writeRWRegions rw (p0 + 0x10#64) (Arm64.leBytes64 p3 ++ Arm64.leBytes64 p4)
  some rw

private theorem write_pair_ascPure_eq (symAddr : SymId → BitVec 64) (ro : List ReadRegion)
    (p0 p1 p2 p3 p4 : BitVec 64) (rw : List RWRegion) :
    evalState write_pair_ascStateProg symAddr ro [.i64 p0, .i64 p1, .i64 p2, .i64 p3, .i64 p4] rw =
      (write_pair_ascPure p0 p1 p2 p3 p4 rw).map (fun rw' => ([], rw')) := by
  dsimp only [evalState, write_pair_ascStateProg]
  rw [evalStateFuel_succ_blk (blk := write_pair_asc_ir_0) rfl]
  dsimp (config := { zeta := false }) only [write_pair_asc_ir_0, write_pair_ascPure]
  ir_state_blk_ops; ir_state_blk_storePair64; ir_state_blk_storePair64; ir_state_blk_ret

/-- Verbatim `arm64-decompile --emit-high` coalesced 32-byte store for `write_pair_asc`. -/
private def write_pair_ascHigh (dst a b c d : BitVec 64) (rw : List RWRegion) :
    Option (List RWRegion) := do
  let rw ← writeRWRegions rw dst
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d)
  some rw

private theorem write_pair_ascHigh_eq_pure (dst a b c d : BitVec 64) (rw : List RWRegion)
    (hcoal : SingleRegionRw rw) :
    write_pair_ascHigh dst a b c d rw = write_pair_ascPure dst a b c d rw := by
  dsimp only [write_pair_ascHigh, write_pair_ascPure]
  vdec_coalesce

private structure QuadWords where
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

private def QuadWords.wordLayout : WordLayout QuadWords :=
  WordLayout.ofEncode 4
    (fun base q => PtsToU64Array base .full [q.w0, q.w1, q.w2, q.w3])
    (fun q => [q.w0, q.w1, q.w2, q.w3]) (fun _ => rfl) (fun _ _ => Entails.refl _)

private theorem write_pair_asc_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded write_pair_ascAtom pl) :
    AbiCallOk onExit (pl.atomAddr write_pair_ascAtom.id) ctx
      { stackNeed := 0
        pre := fun rb => ptsToUninit rb.x0 32
        post := fun rb _ => QuadWords.wordLayout.own rb.x0 ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩ } := by
  have hst : AbiCallOk onExit (pl.atomAddr write_pair_ascAtom.id) ctx
      (stateVoidAbiSpec 0 (fun _ => True) (fun _ => [])
        (fun rb => [(rb.x0, List.replicate 32 none)])
        (fun rb => [(rb.x0, wordsToOptBytes ([rb.x1, rb.x2, rb.x3, rb.x4].map some))])) := by
    refine liftFnAtom_extractState_void_sound write_pair_ascAtom write_pair_ascMachCFG
      write_pair_ascHints write_pair_ascIR write_pair_ascStateProg 5
      (fun _ => True) (fun _ => [])
      (fun rb => [(rb.x0, List.replicate 32 none)])
      (fun rb => [(rb.x0, wordsToOptBytes ([rb.x1, rb.x2, rb.x3, rb.x4].map some))])
      hctx write_pair_asc_decompiled write_pair_asc_all64 rfl rfl rfl
      write_pair_asc_extractState ?_ ?_
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · intro rb _
      rw [readCallArgVals_5, write_pair_ascPure_eq]
      have hsingle : SingleRegionRw [(rb.x0, List.replicate 32 none)] :=
        ⟨(rb.x0, List.replicate 32 none), rfl, by simp⟩
      rw [← write_pair_ascHigh_eq_pure _ _ _ _ _ _ hsingle]
      simp only [write_pair_ascHigh, writeRWRegions, BitVec.sub_self, BitVec.toNat_zero,
        Nat.zero_add, List.length_append, AtomSep.Pure.leBytes64_length, List.length_replicate,
        Nat.le_refl, decide_true, ↓reduceIte, bind, Option.bind_some, Option.map_some,
        writeOptSlice, List.take_zero, List.nil_append, List.length_map, List.drop_replicate,
        Nat.sub_self, List.replicate_zero, List.append_nil, List.map_cons, List.map_nil,
        wordsToOptBytes, List.map_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc]
  refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => ?_) (fun rb _ => ?_) hst
  · simp only [stateVoidAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
    exact pure_sepConj_intro_left trivial (ptsToUninit_to_rwBytesOwn rb.x0 32)
  · simp only [stateVoidAbiSpec, rwRegionsOwn, regionsOwn, sepConj_emp]
    exact rwBytesOwn_wordsToOptBytes_entails_wordLayout QuadWords.wordLayout rb.x0
      ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩ [rb.x1, rb.x2, rb.x3, rb.x4] rfl rfl

/-- SIMD `u256` (`stp q, q`) struct initialization via `tabulateOptWords`, `writeOptSlice_words_u256`,
    and `rwBytesOwn_wordsToOptBytes_entails_wordLayout`. -/
private theorem test_u256_simd_and_wordLayout (base : BitVec 64) (v1 v2 : BitVec 128) :
    let q : QuadWords :=
      ⟨v1.extractLsb' 0 64, v1.extractLsb' 64 64, v2.extractLsb' 0 64, v2.extractLsb' 64 64⟩
    rwBytesOwn base
      (writeOptSlice (wordsToOptBytes (tabulateOptWords 4 (fun _ => none))) 0
        ((Arm64.leBytes128 v1 ++ Arm64.leBytes128 v2).map some)) ⊢
      QuadWords.wordLayout.own base q := by
  intro q
  have hstep := writeOptSlice_words_u256 (tabulateOptWords 4 (fun _ => none)) 0 v1 v2 (by decide)
  simp only [Nat.mul_zero] at hstep
  rw [hstep]
  have hlist :
      ((((tabulateOptWords 4 (fun _ => none)).set 0 (some (v1.extractLsb' 0 64))).set
        1 (some (v1.extractLsb' 64 64))).set
        2 (some (v2.extractLsb' 0 64))).set
        3 (some (v2.extractLsb' 64 64)) =
      ([q.w0, q.w1, q.w2, q.w3] : List (BitVec 64)).map some := rfl
  rw [hlist]
  exact rwBytesOwn_wordsToOptBytes_entails_wordLayout QuadWords.wordLayout base q
    [q.w0, q.w1, q.w2, q.w3] rfl rfl

end StoreCoalesceTests

/-! ## 7. Negative `#guard_msgs` Soundness Regression Tests -/

section NegativeTests

/--
error: Tactic `decide` proved that the proposition
  (4294967294#32).toNat + (10#32).toNat < 2 ^ 32
is false
-/
#guard_msgs in
private theorem neg_sub_ult_wrapping_bounds (x : BitVec 32) :
    (x - 0xfffffffe#32 < 10#32) ↔ (0xfffffffe#32 ≤ x ∧ x < 0xfffffffe#32 + 10#32) :=
  sub_ult_iff_range x 0xfffffffe#32 10#32 (by decide)

/--
error: unsolved goals
x : BitVec 32
⊢ x - 4294967294#32 < 10#32 ↔ 4294967294#32 ≤ x ∧ x < 8#32
-/
#guard_msgs in
private theorem neg_vdec_norm_wrapping_range_shift (x : BitVec 32) :
    (x - 0xfffffffe#32 < 10#32) ↔ (0xfffffffe#32 ≤ x ∧ x < 8#32) := by
  vdec_norm

/--
error: unsolved goals
x : BitVec 64
⊢ (x == -5#64) = (x == 5#64)
-/
#guard_msgs in
private theorem neg_vdec_norm_wrong_cmn_sign (x : BitVec 64) :
    ConditionHolds .EQ (addPState x 5#64) = (x == 5#64) := by
  vdec_fuse; vdec_norm

end NegativeTests

/-! ## 8. Strict 3-Axiom Pinning (`propext`, `Classical.choice`, `Quot.sound`) -/

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.ascii_digit_class_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ascii_digit_class_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.write_pair_asc_abi_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms write_pair_asc_abi_ok

/--
info: '_private.ProofLib.Testing.VDec.HighLiftTests.0.VDec.Testing.HighLift.test_functional_mut_and_sret_bridges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_functional_mut_and_sret_bridges

end VDec.Testing.HighLift
