/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.StrSearchPure
public import VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNew

import ProofLib.Solvers

/-!
# `<StrSearcher as Searcher>::next` Template, Spec, & Two-Way Loop Lemmas

Shared canonical 197-instruction (`788 B`) crate-emitted template atoms, byte-match predicate
(`StrSearcherNextAtomOk`), V2 `CallSpec` (`strSearcherNextTwoWaySpec`), and internal epilogue,
UTF-8 `ceil_char_boundary`, post-shift, left-half, and right-half loop proofs for
`<core::str::pattern::StrSearcher as core::str::pattern::Searcher>::next` in the `TwoWay` variant.

The top-level entry proof and placement-polymorphic template theorems (`strSearcherNext_twoWay_abi_ok`
and `strSearcherNext_twoWay_atom_ok`) live in `StrSearcherNext.lean`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Symbol Name & V2 `CallSpec` -/

/-- Mangled symbol name for `<core::str::pattern::StrSearcher as core::str::pattern::Searcher>::next`. -/
abbrev coreStrSearcherNextSym : String :=
  "_RNvXsv_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcherNtB5_8Searcher4next"

/-- V2 `CallSpec` (`x8=sret, x0=self`) for `<core::str::pattern::StrSearcher as Searcher>::next`
    in the `TwoWay` variant, matching `Pure.twoWayNextPure`. -/
@[expose] def strSearcherNextTwoWaySpec
    (sretPtr selfPtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hayBs needleBs : List (BitVec 8)) (st : Pure.TwoWaySearcherState) : CallSpec :=
  CallSpec.sret1 (stackNeed := 48)
    (pre := fun sret x0 =>
      ⌜sret = sretPtr ∧ x0 = selfPtr ∧ Pure.TwoWaySearcherWf hayBs needleBs st⌝ ∗
      TwoWaySearcherOwn selfPtr st ∗
      ptsTo st.hayPtr dqHay hayBs ∗
      ptsTo st.needlePtr dqNeedle needleBs ∗
      ptsToUninit sretPtr 24)
    (post := fun _ _ =>
      let res := Pure.twoWayNextPure hayBs needleBs st
      SearchStepOwn sretPtr res.1 ∗
      TwoWaySearcherOwn selfPtr res.2 ∗
      ptsTo st.hayPtr dqHay hayBs ∗
      ptsTo st.needlePtr dqNeedle needleBs)

/-! ## 2. Canonical 197-Instruction (`788 B`) Template & Byte-Match Predicate -/

/-- Live entry head `[0x000, 0x0b4)` (`45` instructions, `0` relocations) of the canonical
    197-instruction (`788 B`) crate-emitted `<StrSearcher as Searcher>::next` atom. -/
@[expose] def strSearcherNextLiveHeadWords : List (BitVec 32) :=
  [ 0xa9bd7bfd#32, 0xa90157f6#32, 0xa9024ff4#32, 0x910003fd#32, 0xf9400009#32, 0xf100053f#32,
    0x54000301#32, 0xf940140a#32, 0xf940280b#32, 0xeb0b015f#32, 0x540002c0#32, 0xf9403001#32,
    0xf940240c#32, 0xaa0b03e9#32, 0xd100042d#32, 0x8b0d0147#32, 0xeb0b00ff#32, 0x54001282#32,
    0xa941c409#32, 0x8b01014e#32, 0xf940040f#32, 0xf9401c10#32, 0x8b0a0185#32, 0xf9402c12#32,
    0xcb090022#32, 0x8b0a0123#32, 0xcb0f0144#32, 0xaa1003e6#32, 0xaa0a03e9#32, 0x14000020#32,
    0x39406809#32, 0x36000069#32, 0x52800049#32, 0x14000098#32, 0x3940600a#32, 0xa9448409#32,
    0xf9400402#32, 0x5200014b#32, 0x3900600b#32, 0xb4000962#32, 0xeb01005f#32, 0x54000902#32,
    0x38e2692b#32, 0x3101017f#32, 0x540008ca#32 ]

/-- Live Two-Way body & return epilogue `[0x0c8, 0x304)` (`143` instructions, `0` relocations) of
    the canonical 197-instruction (`788 B`) crate-emitted `<StrSearcher as Searcher>::next` atom. -/
@[expose] def strSearcherNextLiveBodyWords : List (BitVec 32) :=
  [ 0xb100061f#32, 0x8b010149#32, 0xf900140e#32, 0x540000a0#32, 0xaa1f03e7#32, 0x8b010149#32,
    0xaa0703e6#32, 0xf9001c07#32, 0x8b0d0127#32, 0xeb0b00ff#32, 0x54000d02#32, 0xeb09015f#32,
    0x54000ce1#32, 0x38676989#32, 0x9ac92629#32, 0x3607fe29#32, 0xeb0f00df#32, 0x9a8f80c9#32,
    0xb100061f#32, 0x9a8901f3#32, 0xeb130034#32, 0x8b130089#32, 0x8b130247#32, 0x8b130153#32,
    0x9a9433f4#32, 0xb4000194#32, 0x384014f5#32, 0x38736996#32, 0x91000529#32, 0x91000673#32,
    0xd1000694#32, 0x6b1602bf#32, 0x54ffff20#32, 0xb100061f#32, 0x54fffcc0#32, 0xaa1f03e7#32,
    0x17ffffe2#32, 0xb100061f#32, 0xd10005e9#32, 0x9a8603e7#32, 0x91000533#32, 0xeb1300ff#32,
    0x540001c2#32, 0xeb01013f#32, 0x54000c62#32, 0x38696a53#32, 0x386968b4#32, 0xd1000529#32,
    0x6b14027f#32, 0x54fffee0#32, 0xb100061f#32, 0xaa0203e7#32, 0xaa0303e9#32, 0xf9001403#32,
    0x54fffa01#32, 0x17ffffd1#32, 0xb100061f#32, 0xf900140e#32, 0x54000040#32, 0xf9001c1f#32,
    0xaa1f03e9#32, 0xa900b90a#32, 0x14000049#32, 0x54fff781#32, 0xeb01005f#32, 0x540000c1#32,
    0x3700014a#32, 0x52800029#32, 0x39006809#32, 0x52800049#32, 0x14000041#32, 0x8b02012b#32,
    0x39c0016c#32, 0x12001d89#32, 0x37f800ac#32, 0x360002ea#32, 0xaa1f03e9#32, 0xa9008902#32,
    0x14000039#32, 0x3940056c#32, 0x7103813f#32, 0x1200158c#32, 0x540001a3#32, 0x3940096d#32,
    0x7103c13f#32, 0x120015ad#32, 0x2a0c19ad#32, 0x1200112c#32, 0x54000683#32, 0x39400d69#32,
    0x12001529#32, 0x2a0d1929#32, 0x330e0989#32, 0x3707fdea#32, 0x14000004#32, 0x331a112c#32,
    0x2a0c03e9#32, 0x3707fd6a#32, 0x7102013f#32, 0x54000062#32, 0x52800029#32, 0x14000008#32,
    0x7120013f#32, 0x54000062#32, 0x52800049#32, 0x14000004#32, 0x7140413f#32, 0x52800069#32,
    0x9a893529#32, 0x8b02012a#32, 0x52800029#32, 0xa900a902#32, 0xf900040a#32, 0x14000016#32,
    0xaa0b03e9#32, 0xb40001c9#32, 0xaa0903ed#32, 0x14000005#32, 0xeb0d017f#32, 0x54000160#32,
    0xb10005ad#32, 0x54000102#32, 0xeb0b01bf#32, 0x54ffff62#32, 0x38ed698e#32, 0x310105df#32,
    0x54ffff4d#32, 0xaa0d03eb#32, 0x14000002#32, 0xaa1f03eb#32, 0xeb0b013f#32, 0xa900ad0a#32,
    0x9a8b8129#32, 0xf9001409#32, 0x52800029#32, 0xf9000109#32, 0xa9424ff4#32, 0xa94157f6#32,
    0xa8c37bfd#32, 0xd65f03c0#32, 0x2a0c31a9#32, 0x3707f7ea#32, 0x17ffffd4#32 ]

/-- Little-endian bytes (`180 B = 0xb4`) of `strSearcherNextLiveHeadWords`. -/
@[expose] def strSearcherNextLiveHeadBytes : List (BitVec 8) :=
  strSearcherNextLiveHeadWords.flatMap Arm64.leBytes32

/-- Little-endian bytes (`572 B = 0x23c`) of `strSearcherNextLiveBodyWords`. -/
@[expose] def strSearcherNextLiveBodyBytes : List (BitVec 8) :=
  strSearcherNextLiveBodyWords.flatMap Arm64.leBytes32

/-- Structural predicate certifying that any `CodeAtom` matches the canonical 197-instruction
    (`788 B`) crate-emitted `<core::str::pattern::StrSearcher as Searcher>::next` atom on its
    live instruction ranges (`[0x000, 0x0b4)` and `[0x0c8, 0x304)`), with zero relocations in
    those live ranges, leaving the unreachable cold panic blocks (`[0x0b4, 0x0c8)` `slice_error_fail`
    and `[0x304, 0x314)` `panic_bounds_check`) unconstrained across binaries. All fields default
    to `by decide`. -/
structure StrSearcherNextAtomOk (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  len_eq : atom.bytes.length = 788 := by decide
  live_head_bytes_eq : atom.bytes.take 0xb4 = strSearcherNextLiveHeadBytes := by decide
  live_body_bytes_eq : (atom.bytes.drop 0xc8).take 0x23c = strSearcherNextLiveBodyBytes := by decide
  no_live_relocs :
    atom.relocs.all (fun r =>
      decide ((0xb4 ≤ r.offset ∧ r.offset < 0xc8) ∨ 0x304 ≤ r.offset)) = true := by decide

@[expose] def strSearcherNextCanonHeadAtomId : AtomId := ⟨"__ruststd_str_searcher_next_tpl", 0⟩
@[expose] def strSearcherNextCanonBodyAtomId : AtomId := ⟨"__ruststd_str_searcher_next_tpl", 1⟩

@[expose] def strSearcherNextCanonHeadAtom : CodeAtom where
  id := strSearcherNextCanonHeadAtomId
  debugName := "__ruststd_str_searcher_next_head"
  align := 4
  bytes := strSearcherNextLiveHeadBytes
  relocs := []

@[expose] def strSearcherNextCanonBodyAtom : CodeAtom where
  id := strSearcherNextCanonBodyAtomId
  debugName := "__ruststd_str_searcher_next_body"
  align := 4
  bytes := strSearcherNextLiveBodyBytes
  relocs := []

@[expose] def strSearcherNextTplPlacement (pl : LinkPlacement) (atomId : AtomId) : LinkPlacement where
  atomAddr id :=
    if id == strSearcherNextCanonHeadAtomId then pl.atomAddr atomId
    else if id == strSearcherNextCanonBodyAtomId then pl.atomAddr atomId + 0xc8#64
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt := pl.veneerAt

private theorem flatMap_leBytes32_length (ws : List (BitVec 32)) :
    (ws.flatMap Arm64.leBytes32).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32).length = 4 * (rest.length + 1)
    rw [List.length_append, ih]
    change 4 + 4 * rest.length = 4 * (rest.length + 1)
    omega

/-- Project any `CodeAtomLoaded atom pl` satisfying `StrSearcherNextAtomOk atom` onto the two
    canonical relocation-free sub-atoms (`[0x000, 0x0b4)` and `[0x0c8, 0x304)`). -/
theorem strSearcherNext_canon_entails {atom : CodeAtom} {pl : LinkPlacement}
    (hok : StrSearcherNextAtomOk atom) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded strSearcherNextCanonHeadAtom (strSearcherNextTplPlacement pl atom.id) ∗
      CodeAtomLoaded strSearcherNextCanonBodyAtom (strSearcherNextTplPlacement pl atom.id) := by
  let pl' := strSearcherNextTplPlacement pl atom.id
  have hhead_len : strSearcherNextCanonHeadAtom.bytes.length = 0xb4 := by
    have hwlen : strSearcherNextLiveHeadWords.length = 45 := by decide +kernel
    change (strSearcherNextLiveHeadWords.flatMap Arm64.leBytes32).length = 0xb4
    rw [flatMap_leBytes32_length, hwlen]
  have hbody_len : strSearcherNextCanonBodyAtom.bytes.length = 0x23c := by
    have hwlen : strSearcherNextLiveBodyWords.length = 143 := by decide +kernel
    change (strSearcherNextLiveBodyWords.flatMap Arm64.leBytes32).length = 0x23c
    rw [flatMap_leBytes32_length, hwlen]
  have hrel_head :
      atom.relocs.all (fun r => decide (r.offset < 0 ∨ 0 + strSearcherNextCanonHeadAtom.bytes.length ≤ r.offset)) = true := by
    rw [hhead_len, List.all_eq_true]; intro r hr
    have h := List.all_eq_true.mp hok.no_live_relocs r hr
    simp only [decide_eq_true_eq] at h ⊢; omega
  have hrel_body :
      atom.relocs.all (fun r => decide (r.offset < 0xc8 ∨ 0xc8 + strSearcherNextCanonBodyAtom.bytes.length ≤ r.offset)) = true := by
    rw [hbody_len, List.all_eq_true]; intro r hr
    have h := List.all_eq_true.mp hok.no_live_relocs r hr
    simp only [decide_eq_true_eq] at h ⊢; omega
  have hhead : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl' := by
    refine CodeAtomLoaded.sliceSubAtom_noReloc (parent := atom) (sub := strSearcherNextCanonHeadAtom)
      (pl := pl) (pl' := pl') (startOff := 0)
      (by simp [pl', strSearcherNextTplPlacement, strSearcherNextCanonHeadAtom]) rfl ?_
    have hbytes : strSearcherNextCanonHeadAtom.bytes = (atom.bytes.drop 0).take 0xb4 := by
      simpa [strSearcherNextCanonHeadAtom] using hok.live_head_bytes_eq.symm
    have halign : strSearcherNextCanonHeadAtom.align = 4 := rfl
    rw [hrel_head, hhead_len, hok.align_eq, halign, hok.len_eq, ← hbytes, beq_self_eq_true]
    simp
  have hbody : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strSearcherNextCanonBodyAtom pl' := by
    refine CodeAtomLoaded.sliceSubAtom_noReloc (parent := atom) (sub := strSearcherNextCanonBodyAtom)
      (pl := pl) (pl' := pl') (startOff := 0xc8)
      (by simp [pl', strSearcherNextTplPlacement, strSearcherNextCanonBodyAtom,
        strSearcherNextCanonBodyAtomId, strSearcherNextCanonHeadAtomId]) rfl ?_
    have hbytes : strSearcherNextCanonBodyAtom.bytes = (atom.bytes.drop 0xc8).take 0x23c := by
      simpa [strSearcherNextCanonBodyAtom] using hok.live_body_bytes_eq.symm
    have halign : strSearcherNextCanonBodyAtom.align = 4 := rfl
    rw [hrel_body, hbody_len, hok.align_eq, halign, hok.len_eq, ← hbytes, beq_self_eq_true]
    simp
  rw [pers_dup (CodeAtomLoaded atom pl)]
  exact sepConj_mono hhead hbody

/-! ## 3. Shared Helpers & Saved Stack Frame -/

/-- 48-byte saved callee-saved stack frame (`x29, x30, x22, x21, x20, x19`) for
    `<StrSearcher as Searcher>::next`. -/
@[expose] def strSearcherNextStackFrame (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Callee-saved register preservation invariant while the 48-byte stack frame is active
    (`x19..x22, x29, sp` are saved on the stack; `x23..x28, d8..d15` remain untouched). -/
structure NextCalleeSaved (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 48#64
  cs : CalleeSavedPreserved rb0
    { rb with sp := rb0.sp, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
              x22 := rb0.x22, x29 := rb0.x29 }

theorem NextCalleeSaved.trans_regs {rb0 rb1 rb2 : MachineRegs}
    (h1 : NextCalleeSaved rb0 rb1) (hsp : rb2.sp = rb0.sp - 48#64)
    (hx23 : rb2.x23 = rb1.x23) (hx24 : rb2.x24 = rb1.x24) (hx25 : rb2.x25 = rb1.x25)
    (hx26 : rb2.x26 = rb1.x26) (hx27 : rb2.x27 = rb1.x27) (hx28 : rb2.x28 = rb1.x28)
    (hv8 : rb2.simd.v8 = rb1.simd.v8) (hv9 : rb2.simd.v9 = rb1.simd.v9)
    (hv10 : rb2.simd.v10 = rb1.simd.v10) (hv11 : rb2.simd.v11 = rb1.simd.v11)
    (hv12 : rb2.simd.v12 = rb1.simd.v12) (hv13 : rb2.simd.v13 = rb1.simd.v13)
    (hv14 : rb2.simd.v14 = rb1.simd.v14) (hv15 : rb2.simd.v15 = rb1.simd.v15) :
    NextCalleeSaved rb0 rb2 :=
  ⟨hsp, CalleeSavedPreserved.trans h1.2 (by
    constructor <;> simp [hx23, hx24, hx25, hx26, hx27, hx28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15])⟩

theorem strSearcherNext_spAligned_sub48 {rb0 rb : MachineRegs}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_rb : rb.sp = rb0.sp - 48#64) :
    rb.spAligned = true := by
  apply AtomSep.spAligned_of_mod16
  rw [hsp_rb, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := rb0.sp.isLt; omega

theorem strSearcherNext_readSlice_one {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    AtomSep.Pure.readSlice bs i 1 = [bs[i]'hi] := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

theorem strSearcherNext_writeSlice_one {bs : List (BitVec 8)} {i : Nat} {hi : i < bs.length} :
    AtomSep.Pure.writeSlice bs i [bs[i]'hi] = bs := by
  unfold AtomSep.Pure.writeSlice
  rw [List.length_singleton, List.append_assoc, List.singleton_append,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem strSearcherNext_split_pair8 (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  rw [ptsTo_append (by unfold leBytes64; simp)]
  rfl

theorem strSearcherNext_cmn65_le_iff (b : BitVec 8) :
    ConditionHolds .LE (addPState (b.signExtend 32) (BitVec.truncate 32 65#64)) = !Pure.isUtf8LeadByte b := by
  have hall : ∀ x : BitVec 8,
      ConditionHolds .LE (addPState (x.signExtend 32) (BitVec.truncate 32 65#64)) = !Pure.isUtf8LeadByte x := by
    decide +kernel
  exact hall b

theorem strSearcherNext_bv8_eq_of_zext32_beq {a b : BitVec 8}
    (h : (a.zeroExtend 32 == b.zeroExtend 32) = true) : a = b := by
  have hv := congrArg BitVec.toNat (beq_iff_eq.mp h)
  exact BitVec.eq_of_toNat_eq (by
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] using hv)

theorem strSearcherNext_getD_eq_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    bs.getD i 0#8 = bs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem strSearcherNext_mem_cmn1_eq (memory : BitVec 64) :
    (memory + 1#64 == 0#64) = decide (memory = 0xffffffffffffffff#64) := by
  by_cases hm : memory = 0xffffffffffffffff#64
  · rw [hm]; decide
  · have hne : memory + 1#64 ≠ 0#64 := by intro h; apply hm; bv_solve
    simp [hm, hne]

theorem strSearcherNext_bv64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem strSearcherNext_bv64_add_one (a : Nat) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) :=
  (BitVec.ofNat_add a 1).symm

theorem strSearcherNext_bv64_sub_one {a : Nat} (ha : a + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (a + 1) - 1#64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  have hle : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (a + 1) := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub_of_le hle]; simp only [BitVec.toNat_ofNat]; omega

theorem strSearcherNext_bv64_ofNat_toNat (x : BitVec 64) :
    x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-! ## 4. Shared Epilogue, UTF-8 `ceil_char_boundary`, Post-Shift, & Two-Way Loops -/

/-- Return epilogue at `Body + 0x21c` (`+0x2e4`): stores `SearchStep` tag `x9` at `[sretPtr]`,
    restores `x19..x22, x29, x30`, frees the 48-byte stack frame, and executes `ret`. -/
theorem strSearcherNext_epilogue_21c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr tagVal : BitVec 64} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (rb : MachineRegs) (hcs : NextCalleeSaved rb0 rb)
    (hx8 : rb.x8 = sretPtr) (hx9 : rb.x9 = tagVal)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      (ptsTo sretPtr .full (leBytes64 tagVal) ∗ R) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x21c#64)
      (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
       regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
       strSearcherNextStackFrame rb0 ∗
       ptsToUninit sretPtr 8 ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
  dsimp only [strSearcherNextStackFrame]
  norm_regs
  conv => arg 3; simp only [hx8, hx9, hcs.1]
  sym_steps to 0x22c
  stack_frame join (rb0.sp - 48#64)
  sym_stack_free
  sym_step
  sym_generalize_regs rbRet keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30,
    v8, v9, v10, v11, v12, v13, v14, v15]
  have hcs' : CalleeSavedPreserved rb0 rbRet :=
    CalleeSavedPreserved.trans hcs.2 (by constructor <;> simp [*])
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit rb0.x30 _)
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
      (regsOwn rbRet ∗ StackBelow rb0.sp 48 ∗ (ptsTo sretPtr .full (leBytes64 tagVal) ∗ R))) ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ rbRet)
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  exact sepConj_mono (pure_intro hcs') (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hPost rbRet hcs')))

/-- Reject store & epilogue at `Body + 0x208` (`+0x2d0`): stores `SearchStep::Reject(origPos, rejectEnd)`
    to `[sretPtr]` and updates `self.position := max(shiftedPos, rejectEnd) = rejectEnd`. -/
theorem strSearcherNext_reject_store_208 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr oldPos : BitVec 64}
    {origPos shiftedPos rejectEnd : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hsh_le : shiftedPos ≤ rejectEnd) (hrej64 : rejectEnd < 2 ^ 64)
    (rb : MachineRegs) (hcs : NextCalleeSaved rb0 rb)
    (hx0 : rb.x0 = selfPtr) (hx8 : rb.x8 = sretPtr)
    (hx9 : rb.x9 = BitVec.ofNat 64 shiftedPos)
    (hx10 : rb.x10 = BitVec.ofNat 64 origPos)
    (hx11 : rb.x11 = BitVec.ofNat 64 rejectEnd)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗ R) ⊢
      postRes rb') :
    Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x208#64)
      (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
       regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
       strSearcherNextStackFrame rb0 ∗
       ptsToUninit sretPtr 24 ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 oldPos) ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
  stack_frame split sretPtr [8, 16]
  norm_regs
  conv => arg 3; simp only [hx0, hx8, hx9, hx10, hx11, hcs.1]
  sym_steps to 0x21c
  have hcsel :
      (if decide (BitVec.ofNat 64 rejectEnd < BitVec.ofNat 64 shiftedPos) = true
       then BitVec.ofNat 64 shiftedPos else BitVec.ofNat 64 rejectEnd) =
      BitVec.ofNat 64 rejectEnd := by
    have hlt_f : decide (BitVec.ofNat 64 rejectEnd < BitVec.ofNat 64 shiftedPos) = false := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : shiftedPos < 2 ^ 64), Nat.mod_eq_of_lt hrej64]
      omega
    rw [hlt_f]; rfl
  have hcsel_eq :
      (if ConditionHolds .HI (subPState (BitVec.ofNat 64 shiftedPos) (BitVec.ofNat 64 rejectEnd)) = true
       then BitVec.ofNat 64 shiftedPos else BitVec.ofNat 64 rejectEnd) =
      BitVec.ofNat 64 rejectEnd := by
    rw [AtomSep.conditionHolds_HI_subPState]; exact hcsel
  try rw [hcsel]
  try rw [hcsel_eq]
  sym_generalize_regs rbEp keeping [sp, x8, x9, x23, x24, x25, x26, x27, x28,
    v8, v9, v10, v11, v12, v13, v14, v15]
  refine Reaches.mono_pre ?_
    (strSearcherNext_epilogue_21c
      (R := ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 origPos) ++ leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
        ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗ R)
      hsp0 hsp48 rbEp
      (hcs.trans_regs ‹rbEp.sp = _› ‹rbEp.x23 = _› ‹rbEp.x24 = _› ‹rbEp.x25 = _›
        ‹rbEp.x26 = _› ‹rbEp.x27 = _› ‹rbEp.x28 = _›
        ‹rbEp.simd.v8 = _› ‹rbEp.simd.v9 = _› ‹rbEp.simd.v10 = _› ‹rbEp.simd.v11 = _›
        ‹rbEp.simd.v12 = _› ‹rbEp.simd.v13 = _› ‹rbEp.simd.v14 = _› ‹rbEp.simd.v15 = _›)
      ‹rbEp.x8 = _› ‹rbEp.x9 = _› ?_)
  · sep_perm
  · intro rb' hcs'
    refine Entails.trans ?_ (hPost rb' hcs')
    rw [SearchStepOwn_reject, strSearcherNext_split_pair8 (sretPtr + 8#64)]
    have ha10 : sretPtr + 8#64 + 8#64 = sretPtr + 0x10#64 := by bv_solve
    rw [ha10]
    sep_perm

/-- UTF-8 `ceil_char_boundary` scan loop at `Body + 0x1e8` (`+0x2b0`). -/
theorem strSearcherNext_ceil_loop_1e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr hayPtr : BitVec 64} {dqHay : Dfrac}
    {hayBs : List (BitVec 8)} {origPos shiftedPos : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hlen64 : hayBs.length < 2 ^ 64) (_hhayBound : hayPtr.toNat + hayBs.length ≤ 2 ^ 64)
    (hsh_le : shiftedPos ≤ hayBs.length)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      let rejectEnd := Pure.ceilUtf8Boundary hayBs shiftedPos
      (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
       ptsTo hayPtr dqHay hayBs ∗ R) ⊢ postRes rb') :
    ∀ (rem cur : Nat) (oldPos : BitVec 64) (rb : MachineRegs),
      cur + rem = hayBs.length →
      shiftedPos ≤ cur →
      Pure.ceilUtf8Boundary hayBs cur = Pure.ceilUtf8Boundary hayBs shiftedPos →
      NextCalleeSaved rb0 rb →
      rb.x0 = selfPtr → rb.x8 = sretPtr →
      rb.x9 = BitVec.ofNat 64 shiftedPos →
      rb.x10 = BitVec.ofNat 64 origPos →
      rb.x11 = BitVec.ofNat 64 hayBs.length →
      rb.x12 = hayPtr →
      rb.x13 = BitVec.ofNat 64 cur →
      Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x1e8#64)
        (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
         regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
         strSearcherNextStackFrame rb0 ∗
         ptsToUninit sretPtr 24 ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 oldPos) ∗
         ptsTo hayPtr dqHay hayBs ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  intro rem
  induction rem with
  | zero =>
    intro cur oldPos rb hsum hsh_cur hceil hcs hx0 hx8 hx9 hx10 hx11 hx12 hx13
    have hcur_eq : cur = hayBs.length := by omega
    subst hcur_eq
    have hceil_end : Pure.ceilUtf8Boundary hayBs shiftedPos = hayBs.length := by
      rw [← hceil]; unfold Pure.ceilUtf8Boundary; simp
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx8, hx9, hx10, hx11, hx12, hx13, hcs.1]
    sym_steps to 0x1ec
    sym_branch hhs
    · sym_steps to 0x208
      sym_generalize_regs rbRej keeping [sp, x0, x8, x9, x10, x11, x23, x24, x25, x26, x27, x28,
        v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre ?_
        (strSearcherNext_reject_store_208 (oldPos := oldPos) (R := ptsTo hayPtr dqHay hayBs ∗ R)
          hsp0 hsp48 hsh_le hlen64 rbRej
          (hcs.trans_regs ‹rbRej.sp = _› ‹rbRej.x23 = _› ‹rbRej.x24 = _› ‹rbRej.x25 = _›
            ‹rbRej.x26 = _› ‹rbRej.x27 = _› ‹rbRej.x28 = _›
            ‹rbRej.simd.v8 = _› ‹rbRej.simd.v9 = _› ‹rbRej.simd.v10 = _› ‹rbRej.simd.v11 = _›
            ‹rbRej.simd.v12 = _› ‹rbRej.simd.v13 = _› ‹rbRej.simd.v14 = _› ‹rbRej.simd.v15 = _›)
          ‹rbRej.x0 = _› ‹rbRej.x8 = _› ‹rbRej.x9 = _› ‹rbRej.x10 = _› ‹rbRej.x11 = _› ?_)
      · sep_perm
      · intro rb' hcs'
        have hp := hPost rb' hcs'
        dsimp only [] at hp
        rw [hceil_end] at hp
        exact Entails.trans (by sep_perm) hp
    · exfalso; simp at hhs
  | succ rem' ih =>
    intro cur oldPos rb hsum hsh_cur hceil hcs hx0 hx8 hx9 hx10 hx11 hx12 hx13
    have hcur_lt : cur < hayBs.length := by omega
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx8, hx9, hx10, hx11, hx12, hx13, hcs.1]
    sym_steps to 0x1ec
    sym_branch hhs
    · exfalso
      simp only [decide_eq_true_eq, BitVec.le_def,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64),
        Nat.mod_eq_of_lt hlen64] at hhs
      omega
    · ptsTo_focus hayPtr cur 1
      sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 cur) dqHay (AtomSep.Pure.readSlice hayBs cur 1) =
          ptsTo (hayPtr + BitVec.ofNat 64 cur) dqHay [hayBs[cur]'hcur_lt] by
        rw [strSearcherNext_readSlice_one hcur_lt]]
      sym_steps to 0x1f8
      ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs cur [hayBs[cur]'hcur_lt]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcherNext_writeSlice_one]]
      sym_branch hle
      · have hnotlead : Pure.isUtf8LeadByte (hayBs[cur]'hcur_lt) = false := by
          rw [strSearcherNext_cmn65_le_iff] at hle
          cases hb : Pure.isUtf8LeadByte (hayBs[cur]'hcur_lt) <;> simp_all
        have hceil_step : Pure.ceilUtf8Boundary hayBs (cur + 1) = Pure.ceilUtf8Boundary hayBs shiftedPos := by
          rw [← hceil]
          conv => rhs; unfold Pure.ceilUtf8Boundary
          simp only [hcur_lt, ↓reduceDIte, hnotlead, Bool.false_eq_true, ↓reduceIte]
        sym_steps to 0x1e4
        sym_branch hcarry
        · exfalso
          simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64)] at hcarry
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
        · have hcur1_bv := strSearcherNext_bv64_add_one cur
          sym_generalize_regs rbNext keeping [sp, x0, x8, x9, x10, x11, x12, x13,
            x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre (by sep_perm)
            (ih (cur + 1) oldPos rbNext (by omega) (by omega) hceil_step
              (hcs.trans_regs ‹rbNext.sp = _› ‹rbNext.x23 = _› ‹rbNext.x24 = _› ‹rbNext.x25 = _›
                ‹rbNext.x26 = _› ‹rbNext.x27 = _› ‹rbNext.x28 = _›
                ‹rbNext.simd.v8 = _› ‹rbNext.simd.v9 = _› ‹rbNext.simd.v10 = _› ‹rbNext.simd.v11 = _›
                ‹rbNext.simd.v12 = _› ‹rbNext.simd.v13 = _› ‹rbNext.simd.v14 = _› ‹rbNext.simd.v15 = _›)
              ‹rbNext.x0 = _› ‹rbNext.x8 = _› ‹rbNext.x9 = _› ‹rbNext.x10 = _›
              ‹rbNext.x11 = _› ‹rbNext.x12 = _› (by rw [‹rbNext.x13 = _›, hcur1_bv]))
      · have hlead : Pure.isUtf8LeadByte (hayBs[cur]'hcur_lt) = true := by
          rw [strSearcherNext_cmn65_le_iff] at hle
          cases hb : Pure.isUtf8LeadByte (hayBs[cur]'hcur_lt) <;> simp_all
        have hceil_cur : Pure.ceilUtf8Boundary hayBs shiftedPos = cur := by
          rw [← hceil]; unfold Pure.ceilUtf8Boundary
          simp only [hcur_lt, ↓reduceDIte, hlead, ↓reduceIte]
        sym_steps to 0x208
        sym_generalize_regs rbRej keeping [sp, x0, x8, x9, x10, x11, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre ?_
          (strSearcherNext_reject_store_208 (oldPos := oldPos) (R := ptsTo hayPtr dqHay hayBs ∗ R)
            hsp0 hsp48 hsh_cur (by omega) rbRej
            (hcs.trans_regs ‹rbRej.sp = _› ‹rbRej.x23 = _› ‹rbRej.x24 = _› ‹rbRej.x25 = _›
              ‹rbRej.x26 = _› ‹rbRej.x27 = _› ‹rbRej.x28 = _›
              ‹rbRej.simd.v8 = _› ‹rbRej.simd.v9 = _› ‹rbRej.simd.v10 = _› ‹rbRej.simd.v11 = _›
              ‹rbRej.simd.v12 = _› ‹rbRej.simd.v13 = _› ‹rbRej.simd.v14 = _› ‹rbRej.simd.v15 = _›)
            ‹rbRej.x0 = _› ‹rbRej.x8 = _› ‹rbRej.x9 = _› ‹rbRej.x10 = _› ‹rbRej.x11 = _› ?_)
        · sep_perm
        · intro rb' hcs'
          have hp := hPost rb' hcs'
          dsimp only [] at hp
          rw [hceil_cur] at hp
          exact Entails.trans (by sep_perm) hp

/-- Entry into the UTF-8 `ceil_char_boundary` reject path at `Body + 0x1cc` (`+0x294`). -/
theorem strSearcherNext_ceil_entry_1cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr hayPtr oldPos : BitVec 64} {dqHay : Dfrac}
    {hayBs : List (BitVec 8)} {origPos shiftedPos : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hlen64 : hayBs.length < 2 ^ 64) (hhayBound : hayPtr.toNat + hayBs.length ≤ 2 ^ 64)
    (hsh_pos : 0 < shiftedPos) (hsh_le : shiftedPos ≤ hayBs.length)
    (rb : MachineRegs) (hcs : NextCalleeSaved rb0 rb)
    (hx0 : rb.x0 = selfPtr) (hx8 : rb.x8 = sretPtr)
    (hx9 : rb.x9 = BitVec.ofNat 64 shiftedPos)
    (hx10 : rb.x10 = BitVec.ofNat 64 origPos)
    (hx11 : rb.x11 = BitVec.ofNat 64 hayBs.length)
    (hx12 : rb.x12 = hayPtr)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      let rejectEnd := Pure.ceilUtf8Boundary hayBs shiftedPos
      (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
       ptsTo hayPtr dqHay hayBs ∗ R) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x1cc#64)
      (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
       regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
       strSearcherNextStackFrame rb0 ∗
       ptsToUninit sretPtr 24 ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 oldPos) ∗
       ptsTo hayPtr dqHay hayBs ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
  norm_regs
  conv => arg 3; simp only [hx0, hx8, hx9, hx10, hx11, hx12, hcs.1]
  sym_branch hzero
  · exfalso
    have h0 := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : shiftedPos < 2 ^ 64)] at h0
    omega
  · sym_steps to 0x1e8
    sym_generalize_regs rbL keeping [sp, x0, x8, x9, x10, x11, x12, x13,
      x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    exact Reaches.mono_pre (by sep_perm)
      (strSearcherNext_ceil_loop_1e8 hsp0 hsp48 hlen64 hhayBound hsh_le hPost
        (hayBs.length - shiftedPos) shiftedPos oldPos rbL (by omega) (Nat.le_refl _) rfl
        (hcs.trans_regs ‹rbL.sp = _› ‹rbL.x23 = _› ‹rbL.x24 = _› ‹rbL.x25 = _›
          ‹rbL.x26 = _› ‹rbL.x27 = _› ‹rbL.x28 = _›
          ‹rbL.simd.v8 = _› ‹rbL.simd.v9 = _› ‹rbL.simd.v10 = _› ‹rbL.simd.v11 = _›
          ‹rbL.simd.v12 = _› ‹rbL.simd.v13 = _› ‹rbL.simd.v14 = _› ‹rbL.simd.v15 = _›)
        ‹rbL.x0 = _› ‹rbL.x8 = _› ‹rbL.x9 = _› ‹rbL.x10 = _› ‹rbL.x11 = _› ‹rbL.x12 = _› ‹rbL.x13 = _›)

/-- Post-shift bounds check at `Body + 0x020` (`+0x0e8`): given `origPos < pos1 ≤ hayBs.length`,
    clamps `shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1`
    and enters `strSearcherNext_ceil_entry_1cc`. -/
theorem strSearcherNext_after_shift_020 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr hayPtr oldPos : BitVec 64} {dqHay : Dfrac}
    {hayBs needleBs : List (BitVec 8)} {origPos pos1 : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hlenSum64 : hayBs.length + needleBs.length < 2 ^ 64)
    (hhayBound : hayPtr.toNat + hayBs.length ≤ 2 ^ 64)
    (hneed_pos : 1 ≤ needleBs.length)
    (hgt : origPos < pos1) (hpos1_le : pos1 ≤ hayBs.length)
    (rb : MachineRegs) (hcs : NextCalleeSaved rb0 rb)
    (hx0 : rb.x0 = selfPtr) (hx8 : rb.x8 = sretPtr)
    (hx9 : rb.x9 = BitVec.ofNat 64 pos1)
    (hx10 : rb.x10 = BitVec.ofNat 64 origPos)
    (hx11 : rb.x11 = BitVec.ofNat 64 hayBs.length)
    (hx12 : rb.x12 = hayPtr)
    (hx13 : rb.x13 = BitVec.ofNat 64 (needleBs.length - 1))
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
      let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
      (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
       ptsTo hayPtr dqHay hayBs ∗ R) ⊢ postRes rb') :
    Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x020#64)
      (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
       regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
       strSearcherNextStackFrame rb0 ∗
       ptsToUninit sretPtr 24 ∗
       ptsTo (selfPtr + 0x28#64) .full (leBytes64 oldPos) ∗
       ptsTo hayPtr dqHay hayBs ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
  have hsum_bv : BitVec.ofNat 64 pos1 + BitVec.ofNat 64 (needleBs.length - 1) =
      BitVec.ofNat 64 (pos1 + (needleBs.length - 1)) := by bv_solve
  norm_regs
  conv => arg 3; simp only [hx0, hx8, hx9, hx10, hx11, hx12, hx13, hcs.1]
  sym_steps to 0x028
  rw [hsum_bv]
  sym_branch hhs
  · have hgt_hay : pos1 + needleBs.length > hayBs.length := by
      simp only [decide_eq_true_eq, BitVec.le_def,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos1 + (needleBs.length - 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hayBs.length < 2 ^ 64)] at hhs
      omega
    sym_steps to 0x1cc
    sym_generalize_regs rbC keeping [sp, x0, x8, x9, x10, x11, x12,
      x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre ?_
      (strSearcherNext_ceil_entry_1cc (oldPos := oldPos) (dqHay := dqHay) (R := R) hsp0 hsp48 (by omega) hhayBound (by omega) (Nat.le_refl _) rbC
        (hcs.trans_regs ‹rbC.sp = _› ‹rbC.x23 = _› ‹rbC.x24 = _› ‹rbC.x25 = _›
          ‹rbC.x26 = _› ‹rbC.x27 = _› ‹rbC.x28 = _›
          ‹rbC.simd.v8 = _› ‹rbC.simd.v9 = _› ‹rbC.simd.v10 = _› ‹rbC.simd.v11 = _›
          ‹rbC.simd.v12 = _› ‹rbC.simd.v13 = _› ‹rbC.simd.v14 = _› ‹rbC.simd.v15 = _›)
        ‹rbC.x0 = _› ‹rbC.x8 = _› ‹rbC.x9 = _› ‹rbC.x10 = _› ‹rbC.x11 = _› ‹rbC.x12 = _› ?_)
    · sep_perm
    · intro rb' hcs'
      have hp := hPost rb' hcs'
      dsimp only [] at hp ⊢
      simp only [hgt_hay, ↓reduceIte] at hp
      exact hp
  · have hle_hay : ¬ (pos1 + needleBs.length > hayBs.length) := by
      simp only [decide_eq_false_iff_not, BitVec.le_def,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos1 + (needleBs.length - 1) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hayBs.length < 2 ^ 64)] at hhs
      omega
    sym_steps to 0x030
    sym_branch hne
    · sym_generalize_regs rbC keeping [sp, x0, x8, x9, x10, x11, x12,
        x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre ?_
        (strSearcherNext_ceil_entry_1cc (oldPos := oldPos) (dqHay := dqHay) (R := R) hsp0 hsp48 (by omega) hhayBound (by omega) hpos1_le rbC
          (hcs.trans_regs ‹rbC.sp = _› ‹rbC.x23 = _› ‹rbC.x24 = _› ‹rbC.x25 = _›
            ‹rbC.x26 = _› ‹rbC.x27 = _› ‹rbC.x28 = _›
            ‹rbC.simd.v8 = _› ‹rbC.simd.v9 = _› ‹rbC.simd.v10 = _› ‹rbC.simd.v11 = _›
            ‹rbC.simd.v12 = _› ‹rbC.simd.v13 = _› ‹rbC.simd.v14 = _› ‹rbC.simd.v15 = _›)
          ‹rbC.x0 = _› ‹rbC.x8 = _› ‹rbC.x9 = _› ‹rbC.x10 = _› ‹rbC.x11 = _› ‹rbC.x12 = _› ?_)
      · sep_perm
      · intro rb' hcs'
        have hp := hPost rb' hcs'
        dsimp only [] at hp ⊢
        simp only [hle_hay, ↓reduceIte] at hp
        exact hp
    · exfalso
      simp only [bne_eq_false_iff_eq] at hne
      have hnat := congrArg BitVec.toNat hne
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : origPos < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : pos1 < 2 ^ 64)] at hnat
      omega

/-- Left-half reverse comparison loop at `Body + 0x0a0` (`+0x168`):
    scans downward from `hi - 1` to `stopJ`, matching `Pure.twoWayFindLeftMismatch`. -/
theorem strSearcherNext_left_loop_0a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr hayPtr needlePtr memory : BitVec 64}
    {dqHay dqNeedle : Dfrac} {hayBs needleBs : List (BitVec 8)}
    {origPos critPos period stopJ initHi : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hlenSum64 : hayBs.length + needleBs.length < 2 ^ 64)
    (hhayBound : hayPtr.toNat + hayBs.length ≤ 2 ^ 64)
    (_hneedBound : needlePtr.toNat + needleBs.length ≤ 2 ^ 64)
    (hneed_pos : 1 ≤ needleBs.length) (hcrit_le : critPos ≤ needleBs.length)
    (hper_pos : 1 ≤ period) (hper_le : period ≤ needleBs.length)
    (hfit : origPos + needleBs.length ≤ hayBs.length)
    (hstop_le : stopJ ≤ needleBs.length)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      match Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ initHi with
      | none =>
        let mem1 := if decide (memory = 0xffffffffffffffff#64) then memory else 0#64
        (SearchStepOwn sretPtr (.match_ origPos (origPos + needleBs.length)) ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
         ptsTo (selfPtr + 0x38#64) .full (leBytes64 mem1) ∗
         ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R) ⊢ postRes rb'
      | some _ =>
        let pos1 := origPos + period
        let mem1 := if decide (memory = 0xffffffffffffffff#64) then memory else BitVec.ofNat 64 (needleBs.length - period)
        let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
        let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
        (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
         ptsTo (selfPtr + 0x38#64) .full (leBytes64 mem1) ∗
         ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R) ⊢ postRes rb') :
    ∀ (steps hi : Nat) (rb : MachineRegs),
      hi ≤ critPos →
      hi - stopJ = steps →
      Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ hi =
        Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ initHi →
      NextCalleeSaved rb0 rb →
      rb.x0 = selfPtr →
      rb.x1 = BitVec.ofNat 64 needleBs.length →
      rb.x2 = BitVec.ofNat 64 (needleBs.length - period) →
      rb.x3 = BitVec.ofNat 64 (origPos + period) →
      rb.x5 = hayPtr + BitVec.ofNat 64 origPos →
      rb.x7 = BitVec.ofNat 64 stopJ →
      rb.x8 = sretPtr →
      rb.x9 = BitVec.ofNat 64 hi - 1#64 →
      rb.x10 = BitVec.ofNat 64 origPos →
      rb.x11 = BitVec.ofNat 64 hayBs.length →
      rb.x12 = hayPtr →
      rb.x13 = BitVec.ofNat 64 (needleBs.length - 1) →
      rb.x14 = BitVec.ofNat 64 (origPos + needleBs.length) →
      rb.x16 = memory →
      rb.x18 = needlePtr →
      Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x0a0#64)
        (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
         regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
         strSearcherNextStackFrame rb0 ∗
         ptsToUninit sretPtr 24 ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 origPos)) ∗
         ptsTo (selfPtr + 0x38#64) .full (leBytes64 memory) ∗
         ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  intro steps
  induction steps with
  | zero =>
    intro hi rb hhi_le hsteps hres hcs hx0 hx1 hx2 hx3 hx5 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx16 hx18
    have hnone : Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ initHi = none := by
      rw [← hres]; unfold Pure.twoWayFindLeftMismatch; simp [show ¬(stopJ < hi) by omega]
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx1, hx2, hx3, hx5, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx16, hx18, hcs.1]
    sym_steps to 0x0a8
    sym_branch hhs
    · stack_frame split sretPtr [8, 16]
      sym_steps to 0x0e8
      sym_branch hlong
      · rw [strSearcherNext_mem_cmn1_eq] at hlong
        sym_steps to 0x21c
        sym_generalize_regs rbEp keeping [sp, x8, x9, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre ?_
          (strSearcherNext_epilogue_21c
            (R := ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 origPos) ++ leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
                  ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
                  ptsTo (selfPtr + 0x38#64) .full (leBytes64 memory) ∗
                  ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R)
            hsp0 hsp48 rbEp
            (hcs.trans_regs ‹rbEp.sp = _› ‹rbEp.x23 = _› ‹rbEp.x24 = _› ‹rbEp.x25 = _›
              ‹rbEp.x26 = _› ‹rbEp.x27 = _› ‹rbEp.x28 = _›
              ‹rbEp.simd.v8 = _› ‹rbEp.simd.v9 = _› ‹rbEp.simd.v10 = _› ‹rbEp.simd.v11 = _›
              ‹rbEp.simd.v12 = _› ‹rbEp.simd.v13 = _› ‹rbEp.simd.v14 = _› ‹rbEp.simd.v15 = _›)
            ‹rbEp.x8 = _› ‹rbEp.x9 = _› ?_)
        · sep_perm
        · intro rb' hcs'
          have hp := hPost rb' hcs'
          rw [hnone] at hp
          simp only [hlong, ↓reduceIte, SearchStepOwn_match] at hp
          refine Entails.trans ?_ hp
          rw [strSearcherNext_split_pair8 (sretPtr + 8#64)]
          have ha10 : sretPtr + 8#64 + 8#64 = sretPtr + 0x10#64 := by bv_solve
          rw [ha10]; sep_perm
      · rw [strSearcherNext_mem_cmn1_eq] at hlong
        sym_steps to 0x21c
        sym_generalize_regs rbEp keeping [sp, x8, x9, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre ?_
          (strSearcherNext_epilogue_21c
            (R := ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 origPos) ++ leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
                  ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
                  ptsTo (selfPtr + 0x38#64) .full (leBytes64 0#64) ∗
                  ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R)
            hsp0 hsp48 rbEp
            (hcs.trans_regs ‹rbEp.sp = _› ‹rbEp.x23 = _› ‹rbEp.x24 = _› ‹rbEp.x25 = _›
              ‹rbEp.x26 = _› ‹rbEp.x27 = _› ‹rbEp.x28 = _›
              ‹rbEp.simd.v8 = _› ‹rbEp.simd.v9 = _› ‹rbEp.simd.v10 = _› ‹rbEp.simd.v11 = _›
              ‹rbEp.simd.v12 = _› ‹rbEp.simd.v13 = _› ‹rbEp.simd.v14 = _› ‹rbEp.simd.v15 = _›)
            ‹rbEp.x8 = _› ‹rbEp.x9 = _› ?_)
        · sep_perm
        · intro rb' hcs'
          have hp := hPost rb' hcs'
          rw [hnone] at hp
          simp only [hlong, Bool.false_eq_true, ↓reduceIte, SearchStepOwn_match] at hp
          refine Entails.trans ?_ hp
          rw [strSearcherNext_split_pair8 (sretPtr + 8#64)]
          have ha10 : sretPtr + 8#64 + 8#64 = sretPtr + 0x10#64 := by bv_solve
          rw [ha10]; sep_perm
    · exfalso
      simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : stopJ < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64)] at hhs
      omega
  | succ steps' ih =>
    intro hi rb hhi_le hsteps hres hcs hx0 hx1 hx2 hx3 hx5 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx16 hx18
    let k := hi - 1
    have hk_lt : k < needleBs.length := by omega
    have hpk_lt : origPos + k < hayBs.length := by omega
    have hk_bv : BitVec.ofNat 64 hi - 1#64 = BitVec.ofNat 64 k := by
      have : hi = k + 1 := by omega
      rw [this]; exact strSearcherNext_bv64_sub_one (by omega)
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx1, hx2, hx3, hx5, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx16, hx18, hcs.1]
    sym_steps to 0x0a8
    sym_branch hhs
    · exfalso
      simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : stopJ < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64)] at hhs
      omega
    · rw [hk_bv]
      sym_steps to 0x0b0
      sym_branch hpanic
      · exfalso
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : needleBs.length < 2 ^ 64)] at hpanic
        omega
      · ptsTo_focus needlePtr k 1
        sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle (AtomSep.Pure.readSlice needleBs k 1) =
            ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle [needleBs[k]'hk_lt] by
          rw [strSearcherNext_readSlice_one hk_lt]]
        ptsTo_focus hayPtr (origPos + k) 1
        sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (origPos + k)) dqHay (AtomSep.Pure.readSlice hayBs (origPos + k) 1) =
            ptsTo (hayPtr + BitVec.ofNat 64 (origPos + k)) dqHay [hayBs[origPos + k]'hpk_lt] by
          rw [strSearcherNext_readSlice_one hpk_lt]]
        sym_steps to 0x0c4
        ptsTo_unfocus hayPtr
        sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (origPos + k) [hayBs[origPos + k]'hpk_lt]) =
            ptsTo hayPtr dqHay hayBs by rw [strSearcherNext_writeSlice_one]]
        ptsTo_unfocus needlePtr
        sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs k [needleBs[k]'hk_lt]) =
            ptsTo needlePtr dqNeedle needleBs by rw [strSearcherNext_writeSlice_one]]
        sym_branch heq
        · have hb_eq : hayBs[origPos + k]'hpk_lt = needleBs[k]'hk_lt :=
            (strSearcherNext_bv8_eq_of_zext32_beq heq).symm
          have hres' : Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ k =
              Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ initHi := by
            rw [← hres]; conv => rhs; rw [Pure.twoWayFindLeftMismatch_eq]
            simp only [show stopJ < hi by omega, ↓reduceDIte,
              strSearcherNext_getD_eq_getElem hpk_lt, strSearcherNext_getD_eq_getElem hk_lt,
              hb_eq, ↓reduceIte, k]
          sym_generalize_regs rbNext keeping [sp, x0, x1, x2, x3, x5, x7, x8, x9, x10, x11, x12,
            x13, x14, x16, x18, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre (by sep_perm)
            (ih k rbNext (by omega) (by omega) hres'
              (hcs.trans_regs ‹rbNext.sp = _› ‹rbNext.x23 = _› ‹rbNext.x24 = _› ‹rbNext.x25 = _›
                ‹rbNext.x26 = _› ‹rbNext.x27 = _› ‹rbNext.x28 = _›
                ‹rbNext.simd.v8 = _› ‹rbNext.simd.v9 = _› ‹rbNext.simd.v10 = _› ‹rbNext.simd.v11 = _›
                ‹rbNext.simd.v12 = _› ‹rbNext.simd.v13 = _› ‹rbNext.simd.v14 = _› ‹rbNext.simd.v15 = _›)
              ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x2 = _› ‹rbNext.x3 = _› ‹rbNext.x5 = _›
              ‹rbNext.x7 = _› ‹rbNext.x8 = _› ‹rbNext.x9 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
              ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x14 = _› ‹rbNext.x16 = _› ‹rbNext.x18 = _›)
        · have hb_ne : hayBs[origPos + k]'hpk_lt ≠ needleBs[k]'hk_lt := fun h => by
            rw [h] at heq; simp at heq
          have hsome : Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ initHi = some k := by
            rw [← hres, Pure.twoWayFindLeftMismatch_eq]
            simp only [show stopJ < hi by omega, ↓reduceDIte,
              strSearcherNext_getD_eq_getElem hpk_lt, strSearcherNext_getD_eq_getElem hk_lt,
              hb_ne, ↓reduceIte, k]
          sym_steps to 0x0d8
          sym_branch hshort
          · have hlong_f : decide (memory = 0xffffffffffffffff#64) = false := by
              simp only [bne, strSearcherNext_mem_cmn1_eq] at hshort
              cases h : decide (memory = 0xffffffffffffffff#64) <;> simp_all
            sym_steps to 0x020
            sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
              x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
            refine Reaches.mono_pre ?_
              (strSearcherNext_after_shift_020 (oldPos := BitVec.ofNat 64 (origPos + period))
                (dqHay := dqHay) (origPos := origPos) (pos1 := origPos + period)
                (R := ptsTo (selfPtr + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 (needleBs.length - period))) ∗
                      ptsTo needlePtr dqNeedle needleBs ∗ R)
                hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) (by omega) rbSh
                (hcs.trans_regs ‹rbSh.sp = _› ‹rbSh.x23 = _› ‹rbSh.x24 = _› ‹rbSh.x25 = _›
                  ‹rbSh.x26 = _› ‹rbSh.x27 = _› ‹rbSh.x28 = _›
                  ‹rbSh.simd.v8 = _› ‹rbSh.simd.v9 = _› ‹rbSh.simd.v10 = _› ‹rbSh.simd.v11 = _›
                  ‹rbSh.simd.v12 = _› ‹rbSh.simd.v13 = _› ‹rbSh.simd.v14 = _› ‹rbSh.simd.v15 = _›)
                ‹rbSh.x0 = _› ‹rbSh.x8 = _› ‹rbSh.x9 = _› ‹rbSh.x10 = _› ‹rbSh.x11 = _›
                ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
            · sep_perm
            · intro rb' hcs'
              have hp := hPost rb' hcs'
              rw [hsome] at hp
              simp only [hlong_f, Bool.false_eq_true, ↓reduceIte] at hp
              exact Entails.trans (by sep_perm) hp
          · have hlong_t : decide (memory = 0xffffffffffffffff#64) = true := by
              simp only [bne, strSearcherNext_mem_cmn1_eq] at hshort
              cases h : decide (memory = 0xffffffffffffffff#64) <;> simp_all
            sym_steps to 0x020
            sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
              x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
            refine Reaches.mono_pre ?_
              (strSearcherNext_after_shift_020 (oldPos := BitVec.ofNat 64 (origPos + period))
                (dqHay := dqHay) (origPos := origPos) (pos1 := origPos + period)
                (R := ptsTo (selfPtr + 0x38#64) .full (leBytes64 memory) ∗
                      ptsTo needlePtr dqNeedle needleBs ∗ R)
                hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) (by omega) rbSh
                (hcs.trans_regs ‹rbSh.sp = _› ‹rbSh.x23 = _› ‹rbSh.x24 = _› ‹rbSh.x25 = _›
                  ‹rbSh.x26 = _› ‹rbSh.x27 = _› ‹rbSh.x28 = _›
                  ‹rbSh.simd.v8 = _› ‹rbSh.simd.v9 = _› ‹rbSh.simd.v10 = _› ‹rbSh.simd.v11 = _›
                  ‹rbSh.simd.v12 = _› ‹rbSh.simd.v13 = _› ‹rbSh.simd.v14 = _› ‹rbSh.simd.v15 = _›)
                ‹rbSh.x0 = _› ‹rbSh.x8 = _› ‹rbSh.x9 = _› ‹rbSh.x10 = _› ‹rbSh.x11 = _›
                ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
            · sep_perm
            · intro rb' hcs'
              have hp := hPost rb' hcs'
              rw [hsome] at hp
              simp only [hlong_t, ↓reduceIte] at hp
              exact Entails.trans (by sep_perm) hp

/-- Right-half forward comparison loop at `Body + 0x064` (`+0x12c`):
    scans upward from `initI` to `needleBs.length`, matching `Pure.twoWayFindRightMismatch`,
    and transitions into `strSearcherNext_left_loop_0a0` when the right half matches. -/
theorem strSearcherNext_right_loop_064 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {sretPtr selfPtr hayPtr needlePtr memory : BitVec 64}
    {dqHay dqNeedle : Dfrac} {hayBs needleBs : List (BitVec 8)}
    {origPos critPos period initI : Nat} {R : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp48 : 48 ≤ rb0.sp.toNat)
    (hlenSum64 : hayBs.length + needleBs.length < 2 ^ 64)
    (hhayBound : hayPtr.toNat + hayBs.length ≤ 2 ^ 64)
    (_hneedBound : needlePtr.toNat + needleBs.length ≤ 2 ^ 64)
    (hneed_pos : 1 ≤ needleBs.length) (hcrit_le : critPos ≤ needleBs.length)
    (hper_pos : 1 ≤ period) (hper_le : period ≤ needleBs.length)
    (hfit : origPos + needleBs.length ≤ hayBs.length)
    (hmem_wf : memory = 0xffffffffffffffff#64 ∨ memory.toNat ≤ needleBs.length)
    (hPost : ∀ rb', CalleeSavedPreserved rb0 rb' →
      match Pure.twoWayFindRightMismatch hayBs needleBs origPos initI with
      | some misI =>
        let pos1 := origPos + (misI - critPos) + 1
        let mem1 := if decide (memory = 0xffffffffffffffff#64) then memory else 0#64
        let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
        let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
        (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
         ptsTo (selfPtr + 0x38#64) .full (leBytes64 mem1) ∗
         ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R) ⊢ postRes rb'
      | none =>
        let isLong := decide (memory = 0xffffffffffffffff#64)
        let stopJ := if isLong then 0 else memory.toNat
        match Pure.twoWayFindLeftMismatch hayBs needleBs origPos stopJ critPos with
        | none =>
          let mem1 := if isLong then memory else 0#64
          (SearchStepOwn sretPtr (.match_ origPos (origPos + needleBs.length)) ∗
           ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 (origPos + needleBs.length))) ∗
           ptsTo (selfPtr + 0x38#64) .full (leBytes64 mem1) ∗
           ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R) ⊢ postRes rb'
        | some _ =>
          let pos1 := origPos + period
          let mem1 := if isLong then memory else BitVec.ofNat 64 (needleBs.length - period)
          let shifted := if pos1 + needleBs.length > hayBs.length then hayBs.length else pos1
          let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
          (SearchStepOwn sretPtr (.reject origPos rejectEnd) ∗
           ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
           ptsTo (selfPtr + 0x38#64) .full (leBytes64 mem1) ∗
           ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R) ⊢ postRes rb') :
    ∀ (rem i : Nat) (rb : MachineRegs),
      critPos ≤ i →
      i + rem = needleBs.length →
      Pure.twoWayFindRightMismatch hayBs needleBs origPos i =
        Pure.twoWayFindRightMismatch hayBs needleBs origPos initI →
      NextCalleeSaved rb0 rb →
      rb.x0 = selfPtr →
      rb.x1 = BitVec.ofNat 64 needleBs.length →
      rb.x2 = BitVec.ofNat 64 (needleBs.length - period) →
      rb.x3 = BitVec.ofNat 64 (origPos + period) →
      rb.x5 = hayPtr + BitVec.ofNat 64 origPos →
      rb.x6 = memory →
      rb.x7 = needlePtr + BitVec.ofNat 64 i →
      rb.x8 = sretPtr →
      rb.x9 = BitVec.ofNat 64 (origPos + (i - critPos)) →
      rb.x10 = BitVec.ofNat 64 origPos →
      rb.x11 = BitVec.ofNat 64 hayBs.length →
      rb.x12 = hayPtr →
      rb.x13 = BitVec.ofNat 64 (needleBs.length - 1) →
      rb.x14 = BitVec.ofNat 64 (origPos + needleBs.length) →
      rb.x15 = BitVec.ofNat 64 critPos →
      rb.x16 = memory →
      rb.x18 = needlePtr →
      rb.x19 = BitVec.ofNat 64 (origPos + i) →
      rb.x20 = BitVec.ofNat 64 rem →
      Reaches onExit (pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x064#64)
        (CodeAtomLoaded strSearcherNextCanonBodyAtom pl ∗
         regsOwn rb ∗ StackBelow (rb0.sp - 48#64) 0 ∗
         strSearcherNextStackFrame rb0 ∗
         ptsToUninit sretPtr 24 ∗
         ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 origPos)) ∗
         ptsTo (selfPtr + 0x38#64) .full (leBytes64 memory) ∗
         ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs ∗ R)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ postRes rb') := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hcrit_i hsum hres hcs hx0 hx1 hx2 hx3 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx18 hx19 hx20
    have hnone : Pure.twoWayFindRightMismatch hayBs needleBs origPos initI = none := by
      rw [← hres]; unfold Pure.twoWayFindRightMismatch; simp [show ¬(i < needleBs.length) by omega]
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx1, hx2, hx3, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx18, hx19, hx20, hcs.1]
    sym_steps to 0x0a0
    let isLong := decide (memory = 0xffffffffffffffff#64)
    let stopJ := if isLong then 0 else memory.toNat
    have hstop_le : stopJ ≤ needleBs.length := by
      dsimp only [stopJ, isLong]
      rcases hmem_wf with hm | hm
      · simp [hm]
      · split <;> omega
    have hcsel_stop :
        (if (memory + 1#64 == 0#64) = true then 0#64 else memory) =
        BitVec.ofNat 64 stopJ := by
      rw [strSearcherNext_mem_cmn1_eq]
      dsimp only [stopJ, isLong]
      by_cases hm : memory = 0xffffffffffffffff#64
      · simp [hm]
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact strSearcherNext_bv64_ofNat_toNat memory
    sym_generalize_regs rbL keeping [sp, x0, x1, x2, x3, x5, x7, x8, x9, x10, x11, x12,
      x13, x14, x16, x18, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre ?_
      (strSearcherNext_left_loop_0a0 (dqHay := dqHay) (dqNeedle := dqNeedle) (R := R)
        hsp0 hsp48 hlenSum64 hhayBound _hneedBound
        hneed_pos hcrit_le hper_pos hper_le hfit hstop_le ?_
        (critPos - stopJ) critPos rbL (Nat.le_refl _) rfl rfl
        (hcs.trans_regs ‹rbL.sp = _› ‹rbL.x23 = _› ‹rbL.x24 = _› ‹rbL.x25 = _›
          ‹rbL.x26 = _› ‹rbL.x27 = _› ‹rbL.x28 = _›
          ‹rbL.simd.v8 = _› ‹rbL.simd.v9 = _› ‹rbL.simd.v10 = _› ‹rbL.simd.v11 = _›
          ‹rbL.simd.v12 = _› ‹rbL.simd.v13 = _› ‹rbL.simd.v14 = _› ‹rbL.simd.v15 = _›)
        ‹rbL.x0 = _› ‹rbL.x1 = _› ‹rbL.x2 = _› ‹rbL.x3 = _› ‹rbL.x5 = _›
        (by rw [‹rbL.x7 = _›, hcsel_stop])
        ‹rbL.x8 = _› ‹rbL.x9 = _› ‹rbL.x10 = _›
        ‹rbL.x11 = _› ‹rbL.x12 = _› ‹rbL.x13 = _› ‹rbL.x14 = _› ‹rbL.x16 = _› ‹rbL.x18 = _›)
    · sep_perm
    · intro rb' hcs'
      have hp := hPost rb' hcs'
      rw [hnone] at hp
      exact hp
  | succ rem' ih =>
    intro i rb hcrit_i hsum hres hcs hx0 hx1 hx2 hx3 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx18 hx19 hx20
    have hi_lt : i < needleBs.length := by omega
    have hpi_lt : origPos + i < hayBs.length := by omega
    have hsp_al := strSearcherNext_spAligned_sub48 hsp0 hcs.1
    norm_regs
    conv => arg 3; simp only [hx0, hx1, hx2, hx3, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx18, hx19, hx20, hcs.1]
    sym_branch hzero
    · exfalso
      have h0 := congrArg BitVec.toNat (beq_iff_eq.mp hzero)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at h0
      omega
    · ptsTo_focus needlePtr i 1
      sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 i) dqNeedle (AtomSep.Pure.readSlice needleBs i 1) =
          ptsTo (needlePtr + BitVec.ofNat 64 i) dqNeedle [needleBs[i]'hi_lt] by
        rw [strSearcherNext_readSlice_one hi_lt]]
      ptsTo_focus hayPtr (origPos + i) 1
      sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (origPos + i)) dqHay (AtomSep.Pure.readSlice hayBs (origPos + i) 1) =
          ptsTo (hayPtr + BitVec.ofNat 64 (origPos + i)) dqHay [hayBs[origPos + i]'hpi_lt] by
        rw [strSearcherNext_readSlice_one hpi_lt]]
      sym_steps to 0x080
      ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (origPos + i) [hayBs[origPos + i]'hpi_lt]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcherNext_writeSlice_one]]
      ptsTo_unfocus needlePtr
      sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs i [needleBs[i]'hi_lt]) =
          ptsTo needlePtr dqNeedle needleBs by rw [strSearcherNext_writeSlice_one]]
      sym_branch heq
      · have hb_eq : hayBs[origPos + i]'hpi_lt = needleBs[i]'hi_lt :=
          (strSearcherNext_bv8_eq_of_zext32_beq heq).symm
        have hres' : Pure.twoWayFindRightMismatch hayBs needleBs origPos (i + 1) =
            Pure.twoWayFindRightMismatch hayBs needleBs origPos initI := by
          rw [← hres]; conv => rhs; rw [Pure.twoWayFindRightMismatch_eq]
          simp only [hi_lt, ↓reduceDIte, strSearcherNext_getD_eq_getElem hpi_lt, hb_eq, ↓reduceIte]
        have hx9_bv : BitVec.ofNat 64 (origPos + (i - critPos)) + 1#64 =
            BitVec.ofNat 64 (origPos + (i + 1 - critPos)) := by
          rw [strSearcherNext_bv64_add_one, show origPos + (i - critPos) + 1 = origPos + (i + 1 - critPos) by omega]
        have hx19_bv : BitVec.ofNat 64 (origPos + i) + 1#64 = BitVec.ofNat 64 (origPos + (i + 1)) := by
          rw [strSearcherNext_bv64_add_one, show origPos + i + 1 = origPos + (i + 1) by omega]
        have hx20_bv : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' :=
          strSearcherNext_bv64_sub_one (by omega)
        sym_generalize_regs rbNext keeping [sp, x0, x1, x2, x3, x5, x6, x7, x8, x9, x10, x11, x12,
          x13, x14, x15, x16, x18, x19, x20, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        exact Reaches.mono_pre (by sep_perm)
          (ih (i + 1) rbNext (by omega) (by omega) hres'
            (hcs.trans_regs ‹rbNext.sp = _› ‹rbNext.x23 = _› ‹rbNext.x24 = _› ‹rbNext.x25 = _›
              ‹rbNext.x26 = _› ‹rbNext.x27 = _› ‹rbNext.x28 = _›
              ‹rbNext.simd.v8 = _› ‹rbNext.simd.v9 = _› ‹rbNext.simd.v10 = _› ‹rbNext.simd.v11 = _›
              ‹rbNext.simd.v12 = _› ‹rbNext.simd.v13 = _› ‹rbNext.simd.v14 = _› ‹rbNext.simd.v15 = _›)
            ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x2 = _› ‹rbNext.x3 = _› ‹rbNext.x5 = _›
            ‹rbNext.x6 = _› ‹rbNext.x7 = _› ‹rbNext.x8 = _›
            (by rw [‹rbNext.x9 = _›, hx9_bv]) ‹rbNext.x10 = _› ‹rbNext.x11 = _› ‹rbNext.x12 = _›
            ‹rbNext.x13 = _› ‹rbNext.x14 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x18 = _›
            (by rw [‹rbNext.x19 = _›, hx19_bv]) (by rw [‹rbNext.x20 = _›, hx20_bv]))
      · have hb_ne : hayBs[origPos + i]'hpi_lt ≠ needleBs[i]'hi_lt := fun h => by
          rw [h] at heq; simp at heq
        have hsome : Pure.twoWayFindRightMismatch hayBs needleBs origPos initI = some i := by
          rw [← hres, Pure.twoWayFindRightMismatch_eq]
          simp only [hi_lt, ↓reduceDIte, strSearcherNext_getD_eq_getElem hpi_lt, hb_ne, ↓reduceIte]
        have hx9_bv : BitVec.ofNat 64 (origPos + (i - critPos)) + 1#64 =
            BitVec.ofNat 64 (origPos + (i - critPos) + 1) :=
          strSearcherNext_bv64_add_one _
        sym_steps to 0x088
        sym_branch hlong
        · rw [strSearcherNext_mem_cmn1_eq] at hlong
          sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
            x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre ?_
            (strSearcherNext_after_shift_020 (oldPos := BitVec.ofNat 64 origPos)
              (dqHay := dqHay) (origPos := origPos) (pos1 := origPos + (i - critPos) + 1)
              (R := ptsTo (selfPtr + 0x38#64) .full (leBytes64 memory) ∗
                    ptsTo needlePtr dqNeedle needleBs ∗ R)
              hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) (by omega) rbSh
              (hcs.trans_regs ‹rbSh.sp = _› ‹rbSh.x23 = _› ‹rbSh.x24 = _› ‹rbSh.x25 = _›
                ‹rbSh.x26 = _› ‹rbSh.x27 = _› ‹rbSh.x28 = _›
                ‹rbSh.simd.v8 = _› ‹rbSh.simd.v9 = _› ‹rbSh.simd.v10 = _› ‹rbSh.simd.v11 = _›
                ‹rbSh.simd.v12 = _› ‹rbSh.simd.v13 = _› ‹rbSh.simd.v14 = _› ‹rbSh.simd.v15 = _›)
              ‹rbSh.x0 = _› ‹rbSh.x8 = _› (by rw [‹rbSh.x9 = _›, hx9_bv]) ‹rbSh.x10 = _›
              ‹rbSh.x11 = _› ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
          · sep_perm
          · intro rb' hcs'
            have hp := hPost rb' hcs'
            rw [hsome] at hp
            simp only [hlong, ↓reduceIte] at hp
            exact Entails.trans (by sep_perm) hp
        · rw [strSearcherNext_mem_cmn1_eq] at hlong
          sym_steps to 0x020
          sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
            x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre ?_
            (strSearcherNext_after_shift_020 (oldPos := BitVec.ofNat 64 origPos)
              (dqHay := dqHay) (origPos := origPos) (pos1 := origPos + (i - critPos) + 1)
              (R := ptsTo (selfPtr + 0x38#64) .full (leBytes64 0#64) ∗
                    ptsTo needlePtr dqNeedle needleBs ∗ R)
              hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) (by omega) rbSh
              (hcs.trans_regs ‹rbSh.sp = _› ‹rbSh.x23 = _› ‹rbSh.x24 = _› ‹rbSh.x25 = _›
                ‹rbSh.x26 = _› ‹rbSh.x27 = _› ‹rbSh.x28 = _›
                ‹rbSh.simd.v8 = _› ‹rbSh.simd.v9 = _› ‹rbSh.simd.v10 = _› ‹rbSh.simd.v11 = _›
                ‹rbSh.simd.v12 = _› ‹rbSh.simd.v13 = _› ‹rbSh.simd.v14 = _› ‹rbSh.simd.v15 = _›)
              ‹rbSh.x0 = _› ‹rbSh.x8 = _› (by rw [‹rbSh.x9 = _›, hx9_bv]) ‹rbSh.x10 = _›
              ‹rbSh.x11 = _› ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
          · sep_perm
          · intro rb' hcs'
            have hp := hPost rb' hcs'
            rw [hsome] at hp
            simp only [hlong, Bool.false_eq_true, ↓reduceIte] at hp
            exact Entails.trans (by sep_perm) hp

end VerifiedLibraries.RustStd

end
