/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Shared Prologue & Jump-Table Dispatch (`StatesRecvArmBase`)

Shared saved-frame ownership, epilogue staging zone layout, and jump-table prologue dispatch
(`0x0000..0x0084`) for `statesRecvAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  pers_dup ptsTo_append sepConj_elim_left sepConj_mono sepConj_mono_right
)
open AtomSep.Pure (readSlice)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (statesRecvJtAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  sp_sub_toNat leBytes64_length bs_words1 bs_words4 ptsTo_merge_zero
  reaches_mat_uninit_focus reaches_split_uninit_focus
)

export LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)

/-! ## 1. Saved Frame (`0x1000..0x10a0`) & Epilogue Staging Zone (`0x1b0..0x3a0`) -/

theorem spF_mod16 {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ sp.toNat) :
    (sp - 0x10a0#64).toNat % 16 = 0 := by
  have hsub := sp_sub_toNat (sp := sp) (frame := 0x10a0) hsp_bnd (by decide)
  change (sp - BitVec.ofNat 64 0x10a0).toNat % 16 = 0
  rw [hsub]; omega

/-- Saved callee-saved SIMD (`d8..d15`) and GPR (`x19..x30`) slots (`0xa0` B) at
`[(rb.sp - 0x10a0) + 0x1000 .. rb.sp)`. -/
@[expose] def SavedRegsOwn (rb : MachineRegs) : SepProp :=
  ptsTo ((rb.sp - 0x10a0#64) + 0x1000#64) .full
    (leBytes64 (rb.simd.v15.truncate 64) ++ leBytes64 (rb.simd.v14.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1010#64) .full
    (leBytes64 (rb.simd.v13.truncate 64) ++ leBytes64 (rb.simd.v12.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1020#64) .full
    (leBytes64 (rb.simd.v11.truncate 64) ++ leBytes64 (rb.simd.v10.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1030#64) .full
    (leBytes64 (rb.simd.v9.truncate 64) ++ leBytes64 (rb.simd.v8.truncate 64)) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1040#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1050#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1060#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1070#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1080#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 0x10a0#64) + 0x1090#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def FrameSavedOwn (rb : MachineRegs) (stackNeed : Nat) : SepProp :=
  StackBelow (rb.sp - 0x10a0#64) (stackNeed - 0x10a0) ∗ SavedRegsOwn rb

@[expose] def EpilogueStageOwn (spF w1b0 w1b8 w1c0 w1c8 : BitVec 64)
    (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64)
    (b210 b390 : List (BitVec 8)) : SepProp :=
  ptsToU64 (spF + 0x1b0#64) .full w1b0 ∗
  ptsToU64 (spF + 0x1b8#64) .full w1b8 ∗
  ptsToU64 (spF + 0x1c0#64) .full w1c0 ∗
  ptsToU64 (spF + 0x1c8#64) .full w1c8 ∗
  ptsTo (spF + 0x1d0#64) .full b1d0 ∗
  ptsTo (spF + 0x1e0#64) .full b1e0 ∗
  ptsToU64 (spF + 0x200#64) .full w200 ∗
  ptsToUninit (spF + 0x208#64) 8 ∗
  ptsTo (spF + 0x210#64) .full b210 ∗
  ptsToUninit (spF + 0x388#64) 8 ∗
  ptsTo (spF + 0x390#64) .full b390

/-! ## 2. Prologue Jump-Table Dispatch (`0x0000..0x0084`) -/

private theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_jt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded statesRecvAtom pl) →
      (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (state ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) post) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢
      (⌜(pl.atomAddr statesRecvJtAtom.id).toNat % Nat.max statesRecvJtAtom.align 1 = 0 ∧
        (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.size ≤ 2 ^ 48⌝ ∗
       ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hjt (roDataAtomLoaded_bounds statesRecvJtAtom pl))
        (Entails.trans hjt (roData_ptsTo_full (atom := statesRecvJtAtom))))
  have hpre : state ⊢
      (⌜(pl.atomAddr statesRecvJtAtom.id).toNat % Nat.max statesRecvJtAtom.align 1 = 0 ∧
        (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.size ≤ 2 ^ 48⌝ ∗
      (state ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  have hlen : statesRecvJtAtom.bytes.length = statesRecvJtAtom.size := rfl
  exact hk hsub (Entails.trans hsub hcode) (by omega)

private theorem jt_off_0 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 0 2) 0) <<< 2 = 0x0088#64 := by decide
private theorem jt_off_1 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 2 2) 0) <<< 2 = 0x053c#64 := by decide
private theorem jt_off_2 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 4 2) 0) <<< 2 = 0x02ac#64 := by decide
private theorem jt_off_3 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 6 2) 0) <<< 2 = 0x0388#64 := by decide
private theorem jt_off_4 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 8 2) 0) <<< 2 = 0x0118#64 := by decide
private theorem jt_off_5 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 10 2) 0) <<< 2 = 0x05f0#64 := by decide
private theorem jt_off_6 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 12 2) 0) <<< 2 = 0x0674#64 := by decide
private theorem jt_off_7 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 14 2) 0) <<< 2 = 0x0424#64 := by decide
private theorem jt_off_8 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 16 2) 0) <<< 2 = 0x0964#64 := by decide
private theorem jt_off_9 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 18 2) 0) <<< 2 = 0x01e8#64 := by decide
private theorem jt_off_10 :
    0x88#64 + BitVec.zeroExtend 64 (word16OfBytesLE (readSlice statesRecvJtAtom.bytes 20 2) 0) <<< 2 = 0x06f8#64 := by decide

/-- Valid `(tagWord, branchEntryOff)` pairs dispatched by the 11-way jump table of `States::recv`. -/
@[expose] def ValidRecvTagEntry (tagWord entryOff : BitVec 64) : Prop :=
  (tagWord = 0#64 ∧ entryOff = 0x0424#64) ∨ (tagWord = 1#64 ∧ entryOff = 0x0424#64) ∨
  (tagWord = 2#64 ∧ entryOff = 0x0088#64) ∨ (tagWord = 3#64 ∧ entryOff = 0x053c#64) ∨
  (tagWord = 4#64 ∧ entryOff = 0x02ac#64) ∨ (tagWord = 5#64 ∧ entryOff = 0x0388#64) ∨
  (tagWord = 6#64 ∧ entryOff = 0x0118#64) ∨ (tagWord = 7#64 ∧ entryOff = 0x05f0#64) ∨
  (tagWord = 8#64 ∧ entryOff = 0x0674#64) ∨ (tagWord = 10#64 ∧ entryOff = 0x0964#64) ∨
  (tagWord = 11#64 ∧ entryOff = 0x01e8#64) ∨ (tagWord = 12#64 ∧ entryOff = 0x06f8#64)

private theorem prologue_save_0x34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hk : 0x10a0 ≤ rb.sp.toNat →
      Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x34#64)
        (ctx ∗ regsOwn { rb with x29 := (rb.sp - 0x10a0#64) + 0x1040#64, sp := rb.sp - 0x10a0#64 } ∗
         ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64) ∗
         ptsToUninit ((rb.sp - 0x10a0#64) + 8#64) 4088 ∗
         FrameSavedOwn rb stackNeed ∗ rest) post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ rest) post := by
  sym_stack_alloc 0x10a0
  sym_steps 6
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps 7
  have hspF_sp : rb.sp - 160#64 - 4096#64 = rb.sp - 0x10a0#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hspF_x29 : (rb.sp - 160#64) + 64#64 = (rb.sp - 0x10a0#64) + 0x1040#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hspF_s0 : rb.sp - 160#64 = (rb.sp - 0x10a0#64) + 0x1000#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [hspF_sp, hspF_x29]
  try rw [hspF_s0]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ← AtomSep.SimdRegs.eta_eq rb.simd]
  refine Reaches.mono_pre ?_ (hk hsp_bound)
  unfold FrameSavedOwn SavedRegsOwn; sep_perm

private theorem prologue_to_0x70 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) (tagWord : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (_hself_bnd : rb.x1.toNat + 0x3a0 ≤ 2 ^ 64) (_hself_al : rb.x1.toNat % 8 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (hk :
      let spF := rb.sp - 0x10a0#64
      ∀ (spill424 : List (BitVec 8)) (w1b0 w1b8 w1c0 w1c8 : BitVec 64)
        (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8)),
        spill424.length = 424 → b1d0.length = 16 → b1e0.length = 32 →
        b210.length = 376 → b390.length = 16 → 0x10a0 ≤ rb.sp.toNat →
        (pl.atomAddr statesRecvJtAtom.id).toNat + statesRecvJtAtom.bytes.length ≤ 2 ^ 64 →
        Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x70#64)
          (ctx ∗
           regsOwn
             { rb with
               x8 := if decide (1#64 < tagWord) = true then tagWord - 2#64 else 7#64,
               x9 := pl.atomAddr statesRecvJtAtom.id,
               x10 := pl.atomAddr statesRecvAtom.id + 0x88#64,
               x12 := rb.x0 + 0x108#64, x21 := tagWord,
               x22 := spF + 0x710#64, x24 := spF + 0xee0#64, x25 := spF + 0x3a0#64,
               x26 := spF + 0x818#64, x27 := spF + 0xa90#64,
               x28 := rb.x1 + 0x108#64, x29 := spF + 0x1040#64, sp := spF,
               pstate := AtomSep.subPState tagWord 1#64 } ∗
           ptsTo spF .full (leBytes64 0#64 ++ spill424) ∗
           EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
           ptsToUninit (spF + 0x3a0#64) 0x370 ∗
           ptsToUninit (spF + 0x710#64) 0x380 ∗
           ptsToUninit (spF + 0xa90#64) 0x570 ∗
           FrameSavedOwn rb stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest ∗
           ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes)
          post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
      post := by
  refine prologue_save_0x34 rb stackNeed hsp hstk hcode fun hsp_bound => ?_
  refine reaches_with_jt (by sep_rw [Entails.of_eq (pers_dup ctx)]; sep_perm)
    hcode hjt fun hsub hcode' hjtBd => ?_
  let spF := rb.sp - 0x10a0#64
  refine reaches_split_uninit_focus (spF + 8#64) 424 3664 ?_
  refine reaches_split_uninit_focus ((spF + 8#64) + 424#64) 496 3168 ?_
  refine reaches_split_uninit_focus (((spF + 8#64) + 424#64) + 496#64) 880 2288 ?_
  refine reaches_split_uninit_focus ((((spF + 8#64) + 424#64) + 496#64) + 880#64) 896 1392 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_split_uninit_focus (spF + 432#64) 32 464 ?_
  refine reaches_split_uninit_focus ((spF + 432#64) + 32#64) 16 448 ?_
  refine reaches_split_uninit_focus (((spF + 432#64) + 32#64) + 16#64) 32 416 ?_
  refine reaches_split_uninit_focus ((((spF + 432#64) + 32#64) + 16#64) + 32#64) 8 408 ?_
  refine reaches_split_uninit_focus (((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) 8 400 ?_
  refine reaches_split_uninit_focus ((((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) + 8#64) 376 24 ?_
  refine reaches_split_uninit_focus (((((((spF + 432#64) + 32#64) + 16#64) + 32#64) + 8#64) + 8#64) + 376#64) 8 16 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 8#64) 424 fun spill424 hsp424 => ?_
  sep_rw [Entails.of_eq (ptsTo_merge_zero spF 8 (leBytes64 0#64) spill424 rfl (by simp [hsp424]))]
  refine reaches_mat_uninit_focus (spF + 432#64) 32 fun bs32 hbs32 => ?_
  rcases bs_words4 hbs32 with ⟨w1b0, w1b8, w1c0, w1c8, rfl⟩
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 464#64) 16 fun b1d0 hb1d0 => ?_
  refine reaches_mat_uninit_focus (spF + 480#64) 32 fun b1e0 hb1e0 => ?_
  refine reaches_mat_uninit_focus (spF + 512#64) 8 fun bs8 hbs8 => ?_
  rcases bs_words1 hbs8 with ⟨w200, rfl⟩
  refine reaches_mat_uninit_focus (spF + 528#64) 376 fun b210 hb210 => ?_
  refine reaches_mat_uninit_focus (spF + 912#64) 16 fun b390 hb390 => ?_
  sym_steps 15
  have hz7 : BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 := rfl
  simp only [hz7, ← AtomSep.SimdRegs.eta_eq rb.simd]
  refine Reaches.mono_pre ?_
    (hk spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound hjtBd)
  unfold EpilogueStageOwn; dsimp only [spF, statesRecvJtAtom]; sep_perm

/-- Shared prologue + jump-table dispatch (`0x0000..0x0084`) for all 11 `States::recv` arms. -/
theorem prologue_dispatch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx rest : SepProp} [SepPersistent ctx]
    (rb : MachineRegs) (stackNeed : Nat) (tagWord entryOff : BitVec 64)
    {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstk : 0x10a0 ≤ stackNeed)
    (hself_bnd : rb.x1.toNat + 0x3a0 ≤ 2 ^ 64) (hself_al : rb.x1.toNat % 8 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl)
    (htag : ValidRecvTagEntry tagWord entryOff)
    (hk :
      let spF := rb.sp - 0x10a0#64
      ∀ (w8 w9 w10 w11 : BitVec 64) (ps0 : PState) (spill424 : List (BitVec 8))
        (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
        (w200 : BitVec 64) (b210 b390 : List (BitVec 8)),
        spill424.length = 424 → b1d0.length = 16 → b1e0.length = 32 →
        b210.length = 376 → b390.length = 16 → 0x10a0 ≤ rb.sp.toNat →
        Reaches onExit (pl.atomAddr statesRecvAtom.id + entryOff)
          (ctx ∗
           regsOwn
             { rb with
               x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := rb.x0 + 0x108#64,
               x19 := rb.x0, x20 := spF + 0x4a8#64, x21 := tagWord, x22 := spF + 0x710#64,
               x23 := rb.x2, x24 := spF + 0xee0#64, x25 := spF + 0x3a0#64,
               x26 := spF + 0x818#64, x27 := spF + 0xa90#64, x28 := rb.x1 + 0x108#64,
               x29 := spF + 0x1040#64, sp := spF, pstate := ps0 } ∗
           ptsTo spF .full (leBytes64 0#64 ++ spill424) ∗
           EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
           ptsToUninit (spF + 0x3a0#64) 0x370 ∗
           ptsToUninit (spF + 0x710#64) 0x380 ∗
           ptsToUninit (spF + 0xa90#64) 0x570 ∗
           FrameSavedOwn rb stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
          post) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsToU64 rb.x1 .full tagWord ∗ rest)
      post := by
  refine prologue_to_0x70 rb stackNeed tagWord hsp hstk hself_bnd hself_al hcode hjt
    fun spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound hjtBd => ?_
  have hcode' : (ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes) ⊢
      CodeAtomLoaded statesRecvAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  rcases htag with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sym_steps
    simp only [BitVec.add_assoc,
      jt_off_0, jt_off_1, jt_off_2, jt_off_3, jt_off_4, jt_off_5,
      jt_off_6, jt_off_7, jt_off_8, jt_off_9, jt_off_10, ← AtomSep.SimdRegs.eta_eq rb.simd]
    exact Reaches.mono_pre (by sep_cancel)
      (hk _ _ _ _ _ spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bound)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
