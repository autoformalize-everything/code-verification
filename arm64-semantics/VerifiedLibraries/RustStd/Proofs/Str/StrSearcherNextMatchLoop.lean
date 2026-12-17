/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.TwoWayNextMatchPure

/-!
# `<StrSearcher as Searcher>::next_match` Layout, Template, & Periodic Two-Way Loops

Shared definitions, canonical 221-instruction (`884 B`) template atoms and byte-match predicate
(`StrSearcherNextMatchAtomOk`), 104-byte spatial layout (`StrSearcherOwn`), general and 1-byte
multi-call contracts (`strSearcherNextMatchSpec`, `strSearcherNextMatchFromOneSpec`), epilogues,
and the periodic Two-Way loop proofs for `<core::str::pattern::StrSearcher as Searcher>::next_match`.

Non-periodic Two-Way loops, 1-byte multi-call loops, and top-level `AbiCallOk` template entry
theorems (`str_searcher_next_match_atom_ok` and `str_searcher_next_match_from_one_atom_ok`) live
in `StrSearcherNextMatch.lean`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `StrSearcher` 104-Byte Layout & ABI Contracts -/

/-- Spatial ownership of a non-empty-needle `core::str::pattern::StrSearcher` (`104 B`, tag = `1`
    for `TwoWaySearcher`), parameterized by `st : Pure.StrSearcherState` and mutable fields
    `(posField, memField)`. -/
@[expose] def StrSearcherOwn (p hayPtr : BitVec 64) (hayLen : Nat)
    (needlePtr : BitVec 64) (needleLen : Nat)
    (st : Pure.StrSearcherState) (posField memField : BitVec 64) : SepProp :=
  ptsToU32 p .full 1#32 ∗
  ptsToU32 (p + 4#64) .full 0#32 ∗
  ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 st.critPos) ∗
  ptsToU64 (p + 16#64) .full st.critPosBack ∗
  ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 st.period) ∗
  ptsToU64 (p + 32#64) .full st.byteset ∗
  ptsToU64 (p + 40#64) .full posField ∗
  ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 hayLen) ∗
  ptsToU64 (p + 56#64) .full memField ∗
  ptsToU64 (p + 64#64) .full st.memBack ∗
  ptsToU64 (p + 72#64) .full hayPtr ∗
  ptsToU64 (p + 80#64) .full (BitVec.ofNat 64 hayLen) ∗
  ptsToU64 (p + 88#64) .full needlePtr ∗
  ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 needleLen)

/-- Non-vacuity witness for `StrSearcherOwn` from concrete 104-byte `TwoWaySearcher` fields. -/
theorem StrSearcherOwn_init (p hayPtr : BitVec 64) (hayLen : Nat)
    (needlePtr : BitVec 64) (needleLen : Nat)
    (st : Pure.StrSearcherState) (posField memField : BitVec 64) :
    (ptsToU32 p .full 1#32 ∗
      ptsToU32 (p + 4#64) .full 0#32 ∗
      ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 st.critPos) ∗
      ptsToU64 (p + 16#64) .full st.critPosBack ∗
      ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 st.period) ∗
      ptsToU64 (p + 32#64) .full st.byteset ∗
      ptsToU64 (p + 40#64) .full posField ∗
      ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 hayLen) ∗
      ptsToU64 (p + 56#64) .full memField ∗
      ptsToU64 (p + 64#64) .full st.memBack ∗
      ptsToU64 (p + 72#64) .full hayPtr ∗
      ptsToU64 (p + 80#64) .full (BitVec.ofNat 64 hayLen) ∗
      ptsToU64 (p + 88#64) .full needlePtr ∗
      ptsToU64 (p + 96#64) .full (BitVec.ofNat 64 needleLen)) ⊢
      StrSearcherOwn p hayPtr hayLen needlePtr needleLen st posField memField :=
  Entails.rfl

/-- General AAPCS64 `x8` `sret` contract for `<StrSearcher as Searcher>::next_match` on any
    non-empty `needleBs` starting at `posField = 0`, returning `Option<(usize, usize)>` in
    `outPtr[0..24)` matching `Pure.findSubstr? hayBs needleBs`. -/
@[expose] def strSearcherNextMatchSpec (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac)
    (hayBs : List (BitVec 8)) (needlePtr : BitVec 64) (dqNeedle : Dfrac)
    (needleBs : List (BitVec 8)) (st : Pure.StrSearcherState) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜Pure.TwoWayValid needleBs st ∧
      hayBs.length < 2 ^ 62 ∧
      needleBs.length < 2 ^ 62 ∧
      hayPtr.toNat + hayBs.length < 2 ^ 64 ∧
      needlePtr.toNat + needleBs.length < 2 ^ 64 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      searcherPtr.toNat + 104 ≤ 2 ^ 64 ∧
      searcherPtr.toNat % 8 = 0 ∧
      rb.x0 = searcherPtr ∧
      rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st 0#64
      (if st.isPeriodic then 0#64 else 0xffffffffffffffff#64) ∗
    ptsTo hayPtr dqHay hayBs ∗
    ptsTo needlePtr dqNeedle needleBs
  post := fun _ _ =>
    ptsTo hayPtr dqHay hayBs ∗
    ptsTo needlePtr dqNeedle needleBs ∗
    (∃ₛ pf' mf' : BitVec 64,
      StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st pf' mf') ∗
    match Pure.findSubstr? hayBs needleBs with
    | some idx =>
      ptsTo outPtr .full
        (leBytes64 1#64 ++
          leBytes64 (BitVec.ofNat 64 idx) ++
          leBytes64 (BitVec.ofNat 64 (idx + needleBs.length)))
    | none =>
      ptsTo outPtr .full (leBytes64 0#64) ∗
      ptsToUninit (outPtr + 8#64) 16

#derive_abi_frames strSearcherNextMatchSpec

/-- Postcondition helper for `StrSearcher::next_match` on a 1-byte needle `[c]` starting at `pos`. -/
@[expose] def strSearcherNextMatchFromOnePost (outPtr searcherPtr hayPtr : BitVec 64)
    (hayLen : Nat) (needlePtr : BitVec 64) (st : Pure.StrSearcherState)
    (optIdx : Option Nat) : SepProp :=
  let mf := if st.isPeriodic then 0#64 else 0xffffffffffffffff#64
  Option.casesOn optIdx
    (StrSearcherOwn searcherPtr hayPtr hayLen needlePtr 1 st (BitVec.ofNat 64 hayLen) mf ∗
      ptsTo outPtr .full (leBytes64 0#64) ∗
      ptsToUninit (outPtr + 8#64) 16)
    (fun idx =>
      StrSearcherOwn searcherPtr hayPtr hayLen needlePtr 1 st (BitVec.ofNat 64 (idx + 1)) mf ∗
      ptsTo outPtr .full
        (leBytes64 1#64 ++ leBytes64 (BitVec.ofNat 64 idx) ++
          leBytes64 (BitVec.ofNat 64 (idx + 1))))

/-- Multi-call AAPCS64 `x8` `sret` contract for `<StrSearcher as Searcher>::next_match` on any
    1-byte needle `[c]` from arbitrary `pos ≤ hayBs.length`, deterministic in `posField'` and
    preserving `memField` across repeated `Split` steps. -/
@[expose] def strSearcherNextMatchFromOneSpec (outPtr searcherPtr hayPtr : BitVec 64)
    (dqHay : Dfrac) (hayBs : List (BitVec 8)) (needlePtr : BitVec 64) (dqNeedle : Dfrac)
    (c : BitVec 8) (st : Pure.StrSearcherState) (pos : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    let mf := if st.isPeriodic then 0#64 else 0xffffffffffffffff#64
    ⌜Pure.TwoWayValid [c] st ∧
      pos ≤ hayBs.length ∧
      hayBs.length < 2 ^ 62 ∧
      hayPtr.toNat + hayBs.length < 2 ^ 64 ∧
      needlePtr.toNat + 1 < 2 ^ 64 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      searcherPtr.toNat + 104 ≤ 2 ^ 64 ∧
      searcherPtr.toNat % 8 = 0 ∧
      rb.x0 = searcherPtr ∧
      rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr 1 st (BitVec.ofNat 64 pos) mf ∗
    ptsTo hayPtr dqHay hayBs ∗
    ptsTo needlePtr dqNeedle [c]
  post := fun _ _ =>
    ptsTo hayPtr dqHay hayBs ∗
    ptsTo needlePtr dqNeedle [c] ∗
    strSearcherNextMatchFromOnePost outPtr searcherPtr hayPtr hayBs.length needlePtr st
      (Pure.findSubstrFrom hayBs [c] pos)

#derive_abi_frames strSearcherNextMatchFromOneSpec

/-! ## 2. Canonical 221-Instruction Template & Byte-Match Predicate -/

/-- Live Two-Way prefix `[0x000, 0x218)` (`134` instructions, `0` relocations) of the canonical
    221-instruction (`884 B`) crate-emitted `<StrSearcher as Searcher>::next_match` atom. -/
@[expose] def strSearcherNextMatchLivePrefixWords : List (BitVec 32) :=
  [ 0xa9bf7bfd#32, 0x910003fd#32, 0xb9400009#32, 0x360001e9#32,
    0xa945840b#32, 0xf9401c0e#32, 0xa944a80c#32, 0xb10005df#32,
    0xd100042d#32, 0x54000840#32, 0xf9401402#32, 0x8b0d0043#32,
    0xeb0a007f#32, 0x54000d62#32, 0xf940040f#32, 0xa941c011#32,
    0xcb0f03f2#32, 0x1400000d#32, 0x39406809#32, 0x360005c9#32,
    0xaa1f03e9#32, 0x140000be#32, 0xaa1f03ee#32, 0x8b010049#32,
    0xf9001409#32, 0x8b0d0123#32, 0xaa0903e2#32, 0xf9001c0e#32,
    0xeb0a007f#32, 0x54000b62#32, 0x38636989#32, 0x9ac92609#32,
    0x3607fec9#32, 0xeb0f01df#32, 0x9a8f81c4#32, 0x8b040043#32,
    0xeb040025#32, 0x8b040164#32, 0x8b120069#32, 0x9a8533e5#32,
    0xb4000145#32, 0x38401486#32, 0x38636987#32, 0x91000529#32,
    0x91000463#32, 0xd10004a5#32, 0x6b0700df#32, 0x54ffff20#32,
    0xaa1f03ee#32, 0x17ffffe8#32, 0x8b020183#32, 0xd10005e9#32,
    0x91000524#32, 0xeb0401df#32, 0x540008a2#32, 0xeb01013f#32,
    0x54001422#32, 0x38696964#32, 0x38696865#32, 0xd1000529#32,
    0x6b05009f#32, 0x54fffee0#32, 0x8b110049#32, 0xcb11002e#32,
    0x17ffffd8#32, 0xa9448409#32, 0xf9400402#32, 0x3940600a#32,
    0xb4000862#32, 0xeb01005f#32, 0x54000802#32, 0x38e2692b#32,
    0x3101017f#32, 0x540007ca#32, 0x14000074#32, 0xf940140e#32,
    0x8b0d01c9#32, 0xeb0a013f#32, 0x54000542#32, 0xf940040f#32,
    0xa941c011#32, 0xeb0f0022#32, 0xd10005f2#32, 0x9a8233e2#32,
    0x14000006#32, 0x8b0101ce#32, 0xf900140e#32, 0x8b0d01c9#32,
    0xeb0a013f#32, 0x540003e2#32, 0x38696989#32, 0x9ac92609#32,
    0x3607ff29#32, 0xcb0e03e9#32, 0x8b0e01e3#32, 0xaa0203e4#32,
    0x8b0f0165#32, 0xb4000144#32, 0x384014a6#32, 0x38636987#32,
    0xd1000529#32, 0x91000463#32, 0xd1000484#32, 0x6b0700df#32,
    0x54ffff20#32, 0xcb0903ee#32, 0x17ffffed#32, 0x8b0e0183#32,
    0xd10005e9#32, 0xb100053f#32, 0x54000240#32, 0xeb01025f#32,
    0x54000d22#32, 0x38696964#32, 0x38696865#32, 0xd1000529#32,
    0x6b05009f#32, 0x54ffff00#32, 0x8b1101ce#32, 0x17ffffe0#32,
    0xaa1f03e9#32, 0xf900140a#32, 0x14000059#32, 0x8b01004a#32,
    0xf9001c1f#32, 0xf900140a#32, 0xf9000502#32, 0x14000004#32,
    0x8b0101ca#32, 0xf900050e#32, 0xf900140a#32, 0x52800029#32,
    0xf900090a#32, 0x1400004e#32 ]

/-- Live return epilogue `[0x34c, 0x358)` (`3` instructions: `str x9, [x8]; ldp x29, x30, [sp], #0x10; ret`,
    `0` relocations) of the canonical 221-instruction `<StrSearcher as Searcher>::next_match` atom. -/
@[expose] def strSearcherNextMatchLiveRetWords : List (BitVec 32) :=
  [ 0xf9000109#32, 0xa8c17bfd#32, 0xd65f03c0#32 ]

/-- Little-endian bytes (`536 B = 0x218`) of `strSearcherNextMatchLivePrefixWords`. -/
@[expose] def strSearcherNextMatchLivePrefixBytes : List (BitVec 8) :=
  strSearcherNextMatchLivePrefixWords.flatMap Arm64.leBytes32

/-- Little-endian bytes (`12 B = 0xc`) of `strSearcherNextMatchLiveRetWords`. -/
@[expose] def strSearcherNextMatchLiveRetBytes : List (BitVec 8) :=
  strSearcherNextMatchLiveRetWords.flatMap Arm64.leBytes32

/-- Structural predicate certifying that any `CodeAtom` matches the canonical 221-instruction
    (`884 B`) crate-emitted `<core::str::pattern::StrSearcher as Searcher>::next_match` atom on
    its live Two-Way instruction ranges (`[0x000, 0x218)` and `[0x34c, 0x358)`), with zero
    relocations in those live ranges, leaving the unreachable cold panic blocks (`+0x2fc..+0x314`
    `slice_error_fail` and `+0x364..+0x370` `panic_bounds_check`) unconstrained across binaries.
    All fields default to `by decide`. -/
structure StrSearcherNextMatchAtomOk (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  len_eq : atom.bytes.length = 884 := by decide
  live_prefix_bytes_eq : atom.bytes.take 0x218 = strSearcherNextMatchLivePrefixBytes := by decide
  live_ret_bytes_eq : (atom.bytes.drop 0x34c).take 0xc = strSearcherNextMatchLiveRetBytes := by decide
  no_live_relocs :
    atom.relocs.all (fun r =>
      decide (0x218 ≤ r.offset ∧ (r.offset < 0x34c ∨ 0x358 ≤ r.offset))) = true := by decide

@[expose] def strSearcherCanonMainAtomId : AtomId := ⟨"__ruststd_str_searcher_tpl", 0⟩
@[expose] def strSearcherCanonRetAtomId : AtomId := ⟨"__ruststd_str_searcher_tpl", 1⟩

@[expose] def strSearcherCanonMainAtom : CodeAtom where
  id := strSearcherCanonMainAtomId
  debugName := "__ruststd_str_searcher_next_match_main"
  align := 4
  bytes := strSearcherNextMatchLivePrefixBytes
  relocs := []

@[expose] def strSearcherCanonRetAtom : CodeAtom where
  id := strSearcherCanonRetAtomId
  debugName := "__ruststd_str_searcher_next_match_ret"
  align := 4
  bytes := strSearcherNextMatchLiveRetBytes
  relocs := []

@[expose] def strSearcherTplPlacement (pl : LinkPlacement) (atomId : AtomId) : LinkPlacement where
  atomAddr id :=
    if id == strSearcherCanonMainAtomId then pl.atomAddr atomId
    else if id == strSearcherCanonRetAtomId then pl.atomAddr atomId + 0x34c#64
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

/-- Project any `CodeAtomLoaded atom pl` satisfying `StrSearcherNextMatchAtomOk atom` onto the
    two canonical relocation-free sub-atoms (`[0x000, 0x218)` and `[0x34c, 0x358)`). -/
theorem strSearcher_canon_entails {atom : CodeAtom} {pl : LinkPlacement}
    (hok : StrSearcherNextMatchAtomOk atom) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded strSearcherCanonMainAtom (strSearcherTplPlacement pl atom.id) ∗
      CodeAtomLoaded strSearcherCanonRetAtom (strSearcherTplPlacement pl atom.id) := by
  let pl' := strSearcherTplPlacement pl atom.id
  have hmain_len : strSearcherCanonMainAtom.bytes.length = 0x218 := by
    have hwlen : strSearcherNextMatchLivePrefixWords.length = 134 := by decide +kernel
    change (strSearcherNextMatchLivePrefixWords.flatMap Arm64.leBytes32).length = 0x218
    rw [flatMap_leBytes32_length, hwlen]
  have hret_len : strSearcherCanonRetAtom.bytes.length = 0xc := by
    have hwlen : strSearcherNextMatchLiveRetWords.length = 3 := by decide
    change (strSearcherNextMatchLiveRetWords.flatMap Arm64.leBytes32).length = 0xc
    rw [flatMap_leBytes32_length, hwlen]
  have hrel_main :
      atom.relocs.all (fun r => decide (r.offset < 0 ∨ 0 + strSearcherCanonMainAtom.bytes.length ≤ r.offset)) = true := by
    rw [hmain_len, List.all_eq_true]; intro r hr
    have h := List.all_eq_true.mp hok.no_live_relocs r hr
    simp only [decide_eq_true_eq] at h ⊢; omega
  have hrel_ret :
      atom.relocs.all (fun r => decide (r.offset < 0x34c ∨ 0x34c + strSearcherCanonRetAtom.bytes.length ≤ r.offset)) = true := by
    rw [hret_len, List.all_eq_true]; intro r hr
    have h := List.all_eq_true.mp hok.no_live_relocs r hr
    simp only [decide_eq_true_eq] at h ⊢; omega
  have hmain : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strSearcherCanonMainAtom pl' := by
    refine CodeAtomLoaded.sliceSubAtom_noReloc (parent := atom) (sub := strSearcherCanonMainAtom)
      (pl := pl) (pl' := pl') (startOff := 0)
      (by simp [pl', strSearcherTplPlacement, strSearcherCanonMainAtom]) rfl ?_
    have hbytes : strSearcherCanonMainAtom.bytes = (atom.bytes.drop 0).take 0x218 := by
      simpa [strSearcherCanonMainAtom] using hok.live_prefix_bytes_eq.symm
    have halign_main : strSearcherCanonMainAtom.align = 4 := rfl
    rw [hrel_main, hmain_len, hok.align_eq, halign_main, hok.len_eq, ← hbytes, beq_self_eq_true]
    simp
  have hret : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded strSearcherCanonRetAtom pl' := by
    refine CodeAtomLoaded.sliceSubAtom_noReloc (parent := atom) (sub := strSearcherCanonRetAtom)
      (pl := pl) (pl' := pl') (startOff := 0x34c)
      (by simp [pl', strSearcherTplPlacement, strSearcherCanonRetAtom,
        strSearcherCanonRetAtomId, strSearcherCanonMainAtomId]) rfl ?_
    have hbytes : strSearcherCanonRetAtom.bytes = (atom.bytes.drop 0x34c).take 0xc := by
      simpa [strSearcherCanonRetAtom] using hok.live_ret_bytes_eq.symm
    have halign_ret : strSearcherCanonRetAtom.align = 4 := rfl
    rw [hrel_ret, hret_len, hok.align_eq, halign_ret, hok.len_eq, ← hbytes, beq_self_eq_true]
    simp
  rw [pers_dup (CodeAtomLoaded atom pl)]
  exact sepConj_mono hmain hret

/-! ## 3. Shared BitVec, Slice, & Epilogue Helpers -/

theorem strSearcher_bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem strSearcher_bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub_of_le hle_bv]; simp only [BitVec.toNat_ofNat]; omega

theorem strSearcher_bv64_sub_one {j : Nat} (hj : j + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (j + 1) - 1#64 = BitVec.ofNat 64 j := by
  simpa using strSearcher_bv64_ofNat_sub (a := j + 1) (b := 1) (by omega) hj

theorem strSearcher_bv64_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem strSearcher_bv64_ule_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem strSearcher_bv64_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b :=
  ⟨fun h => by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h,
   fun h => h ▸ rfl⟩

theorem strSearcher_bv8_eq_of_zext_beq {w : Nat} (hw : 8 ≤ w) {a b : BitVec 8}
    (h : (a.zeroExtend w == b.zeroExtend w) = true) : a = b := by
  have hv := congrArg BitVec.toNat (beq_iff_eq.mp h)
  have hp : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  exact BitVec.eq_of_toNat_eq (by
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt hp),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt hp)] using hv)

theorem strSearcher_readSlice_one {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    AtomSep.Pure.readSlice bs i 1 = [bs[i]] := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]

theorem strSearcher_writeSlice_one {bs : List (BitVec 8)} {i : Nat} {hi : i < bs.length} :
    AtomSep.Pure.writeSlice bs i [bs[i]'hi] = bs := by
  unfold AtomSep.Pure.writeSlice
  rw [List.length_singleton, List.append_assoc, List.singleton_append,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem strSearcher_bv64_add3 (a b c : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (b + c) = BitVec.ofNat 64 (a + b + c) := by
  rw [strSearcher_bv64_ofNat_add, Nat.add_assoc]

theorem strSearcher_spAligned_sub16 {rb0 rb : MachineRegs}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_rb : rb.sp = rb0.sp - 16#64) :
    rb.spAligned = true := by
  apply AtomSep.spAligned_of_mod16
  rw [hsp_rb, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := rb0.sp.isLt; omega

theorem strSearcher_lsr64_bit0 (bs : BitVec 64) (b : BitVec 8) :
    (bs >>> ((b.zeroExtend 64).toNat % 64)).getLsbD 0 = bs.getLsbD (b.toNat % 64) := by
  simp

theorem strSearcher_merge_out24 (outPtr v0 v1 v2 : BitVec 64) :
    (ptsTo outPtr .full (leBytes64 v0) ∗
      ptsTo (outPtr + 8#64) .full (leBytes64 v1) ∗
      ptsTo (outPtr + 16#64) .full (leBytes64 v2)) =
    ptsTo outPtr .full (leBytes64 v0 ++ leBytes64 v1 ++ leBytes64 v2) := by
  rw [List.append_assoc, ptsTo_append (by unfold leBytes64; simp),
    show BitVec.ofNat 64 (leBytes64 v0).length = 8#64 from rfl,
    ptsTo_append (by unfold leBytes64; simp),
    show (outPtr + 8#64) + BitVec.ofNat 64 (leBytes64 v1).length = outPtr + 16#64 by
      change (outPtr + 8#64) + 8#64 = outPtr + 16#64; bv_omega]

theorem strSearcher_sp16_of_frame_va {sp x29 x30 : BitVec 64}
    (hva : (sp - 16#64).toNat + (leBytes64 x29 ++ leBytes64 x30).length ≤ USER_VA_LIMIT) :
    16 ≤ sp.toNat := by
  unfold leBytes64 USER_VA_LIMIT at hva
  simp only [List.length_append, List.length_cons, List.length_nil, BitVec.toNat_sub,
    BitVec.toNat_ofNat] at hva
  have := sp.isLt; omega

private theorem idx_eq_local {α : Type} {xs : List α} (i j : Nat)
    (hi : i < xs.length := by omega) (hj : j < xs.length := by omega)
    (heq : i = j := by omega) :
    xs[i]'hi = xs[j]'hj := heq ▸ rfl

/-! ## 4. General Two-Way Epilogues, Inner Loops, & Outer Loops -/

section NextMatchLoops

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {rb0 : MachineRegs} {outPtr searcherPtr hayPtr : BitVec 64} {dqHay : Dfrac}
  {hayBs : List (BitVec 8)} {needlePtr : BitVec 64} {dqNeedle : Dfrac}
  {needleBs : List (BitVec 8)} {st : Pure.StrSearcherState}

@[expose, reducible] def nextMatchPost : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
      (strSearcherNextMatchSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle needleBs st).post rb0 rb'

@[expose, reducible] def nextMatchPre (pf mf : BitVec 64) (rb : MachineRegs) : SepProp :=
  CodeAtomLoaded strSearcherCanonMainAtom pl ∗
  CodeAtomLoaded strSearcherCanonRetAtom pl ∗
  regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 0 ∗
  ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToUninit outPtr 24 ∗
  StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st pf mf ∗
  ptsTo hayPtr dqHay hayBs ∗
  ptsTo needlePtr dqNeedle needleBs

structure NextMatchBase (rb : MachineRegs) : Prop where
  sp_rb : rb.sp = rb0.sp - 16#64
  cs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 }
  hx0 : rb.x0 = searcherPtr
  hx1 : rb.x1 = BitVec.ofNat 64 needleBs.length
  hx8 : rb.x8 = outPtr
  hx10 : rb.x10 = BitVec.ofNat 64 hayBs.length
  hx11 : rb.x11 = needlePtr
  hx12 : rb.x12 = hayPtr
  hx13 : rb.x13 = BitVec.ofNat 64 (needleBs.length - 1)
  hx15 : rb.x15 = BitVec.ofNat 64 st.critPos
  hx16 : rb.x16 = st.byteset
  hx17 : rb.x17 = BitVec.ofNat 64 st.period

theorem NextMatchBase.step {rb rb1 : MachineRegs} (hb : NextMatchBase (rb0 := rb0)
    (outPtr := outPtr) (searcherPtr := searcherPtr) (hayPtr := hayPtr) (hayBs := hayBs)
    (needlePtr := needlePtr) (needleBs := needleBs) (st := st) rb)
    (hsp : rb1.sp = rb0.sp - 16#64)
    (hcs : CalleeSavedPreserved { rb with sp := rb0.sp, x29 := rb0.x29 }
      { rb1 with sp := rb0.sp, x29 := rb0.x29 })
    (hx0 : rb1.x0 = searcherPtr) (hx1 : rb1.x1 = BitVec.ofNat 64 needleBs.length)
    (hx8 : rb1.x8 = outPtr) (hx10 : rb1.x10 = BitVec.ofNat 64 hayBs.length)
    (hx11 : rb1.x11 = needlePtr) (hx12 : rb1.x12 = hayPtr)
    (hx13 : rb1.x13 = BitVec.ofNat 64 (needleBs.length - 1))
    (hx15 : rb1.x15 = BitVec.ofNat 64 st.critPos)
    (hx16 : rb1.x16 = st.byteset) (hx17 : rb1.x17 = BitVec.ofNat 64 st.period) :
    NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
      (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
      (st := st) rb1 :=
  ⟨hsp, CalleeSavedPreserved.trans hb.cs hcs, hx0, hx1, hx8, hx10, hx11, hx12, hx13, hx15, hx16, hx17⟩

theorem next_match_epilogue_none_1e0
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hnone : Pure.findSubstr? hayBs needleBs = none)
    (pf mf : BitVec 64) (rb : MachineRegs)
    (hsp_rb : rb.sp = rb0.sp - 16#64)
    (hcs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 })
    (hx0 : rb.x0 = searcherPtr) (hx8 : rb.x8 = outPtr) :
    Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x1e0#64)
      (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
      (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  refine Reaches.mono_pre (P' := ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      (CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl ∗
        regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 0 ∗
        ptsToUninit outPtr 24 ∗
        StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st pf mf ∗
        ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs))
      (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm) ?_
  refine Reaches_ptsTo_va_bound (by unfold leBytes64; simp) fun hva => ?_
  have hsp16 : 16 ≤ rb0.sp.toNat := strSearcher_sp16_of_frame_va hva
  have hsp_al := strSearcher_spAligned_sub16 hsp0 hsp_rb
  stack_frame split outPtr [8, 16]
  dsimp only [StrSearcherOwn]
  norm_regs; conv => arg 3; simp only [hx0, hx8, hsp_rb]
  sym_steps to 0x1e8; sym_step
  rw [← hret_addr]
  sym_steps to 0x8
  stack_frame join (rb0.sp - 16#64); sym_stack_free
  unfold nextMatchPost strSearcherNextMatchSpec; dsimp only [StrSearcherOwn]; rw [hnone]
  sym_ret; sym_pack_post [rb.x10, mf]

private theorem next_match_epilogue_some_1ec {pos : Nat}
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsome : Pure.findSubstr? hayBs needleBs = some pos)
    (pf mf : BitVec 64) (rb : MachineRegs)
    (hsp_rb : rb.sp = rb0.sp - 16#64)
    (hcs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 })
    (hx0 : rb.x0 = searcherPtr) (hx1 : rb.x1 = BitVec.ofNat 64 needleBs.length)
    (hx2 : rb.x2 = BitVec.ofNat 64 pos) (hx8 : rb.x8 = outPtr) :
    Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x1ec#64)
      (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
      (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  refine Reaches.mono_pre (P' := ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      (CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl ∗
        regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 0 ∗
        ptsToUninit outPtr 24 ∗
        StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st pf mf ∗
        ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs))
      (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm) ?_
  refine Reaches_ptsTo_va_bound (by unfold leBytes64; simp) fun hva => ?_
  have hsp16 : 16 ≤ rb0.sp.toNat := strSearcher_sp16_of_frame_va hva
  have hsp_al := strSearcher_spAligned_sub16 hsp0 hsp_rb
  stack_frame split outPtr [8, 8, 8]
  dsimp only [StrSearcherOwn]
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx2, hx8, hsp_rb]
  sym_steps to 0x214; sym_step
  rw [← hret_addr]
  sym_steps to 0x8
  rw [strSearcher_bv64_ofNat_add pos needleBs.length]
  sep_rw [strSearcher_merge_out24 outPtr 1#64 (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (pos + needleBs.length))]
  stack_frame join (rb0.sp - 16#64); sym_stack_free
  unfold nextMatchPost strSearcherNextMatchSpec; dsimp only [StrSearcherOwn]; rw [hsome]
  sym_ret; sym_pack_post [BitVec.ofNat 64 (pos + needleBs.length), 0#64]

theorem next_match_epilogue_some_200 {pos : Nat}
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsome : Pure.findSubstr? hayBs needleBs = some pos)
    (pf mf : BitVec 64) (rb : MachineRegs)
    (hsp_rb : rb.sp = rb0.sp - 16#64)
    (hcs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 })
    (hx0 : rb.x0 = searcherPtr) (hx1 : rb.x1 = BitVec.ofNat 64 needleBs.length)
    (hx14 : rb.x14 = BitVec.ofNat 64 pos) (hx8 : rb.x8 = outPtr) :
    Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x200#64)
      (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
      (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
        (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  refine Reaches.mono_pre (P' := ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      (CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl ∗
        regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 0 ∗
        ptsToUninit outPtr 24 ∗
        StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr needleBs.length st pf mf ∗
        ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle needleBs))
      (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm) ?_
  refine Reaches_ptsTo_va_bound (by unfold leBytes64; simp) fun hva => ?_
  have hsp16 : 16 ≤ rb0.sp.toNat := strSearcher_sp16_of_frame_va hva
  have hsp_al := strSearcher_spAligned_sub16 hsp0 hsp_rb
  stack_frame split outPtr [8, 8, 8]
  dsimp only [StrSearcherOwn]
  norm_regs; conv => arg 3; simp only [hx0, hx1, hx14, hx8, hsp_rb]
  sym_steps to 0x214; sym_step
  rw [← hret_addr]
  sym_steps to 0x8
  rw [strSearcher_bv64_ofNat_add pos needleBs.length]
  sep_rw [strSearcher_merge_out24 outPtr 1#64 (BitVec.ofNat 64 pos) (BitVec.ofNat 64 (pos + needleBs.length))]
  stack_frame join (rb0.sp - 16#64); sym_stack_free
  unfold nextMatchPost strSearcherNextMatchSpec; dsimp only [StrSearcherOwn]; rw [hsome]
  sym_ret; sym_pack_post [BitVec.ofNat 64 (pos + needleBs.length), mf]

/-! ### Periodic `next_match` Inner & Outer Loops (`+0x078..+0x100`) -/

private theorem per_left_loop_0d0
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_per : st.isPeriodic = true)
    (hhay_lt : hayBs.length < 2 ^ 62) (_hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (_hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0)
    {pos mem : Nat}
    (hpos_le : pos + needleBs.length ≤ hayBs.length)
    (hmem_le : mem ≤ needleBs.length - st.period)
    (hmem_eq : ∀ u (_hu : u < mem), hayBs[pos + u]'(by omega) = needleBs[u]'(by omega))
    (hright_eq : ∀ r (_hr1a : mem ≤ r) (_hr1b : st.critPos ≤ r) (hr2 : r < needleBs.length),
      hayBs[pos + r]'(by omega) = needleBs[r]'hr2)
    (hfind_eq : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos)
    (hcont_next : ∀ (pf' mf' : BitVec 64) (rbNext : MachineRegs),
      pos + st.period + needleBs.length ≤ hayBs.length →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs (pos + st.period) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rbNext →
      rbNext.x2 = BitVec.ofNat 64 (pos + st.period) →
      rbNext.x3 = BitVec.ofNat 64 (pos + st.period + (needleBs.length - 1)) →
      rbNext.x14 = BitVec.ofNat 64 (needleBs.length - st.period) →
      rbNext.x18 = 0#64 - BitVec.ofNat 64 st.critPos →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf' mf' rbNext)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st))) :
    ∀ (j : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      j ≤ st.critPos →
      (∀ r (_hr1 : j ≤ r) (_hr2 : r < st.critPos),
        hayBs[pos + r]'(by have := htw.hcrit_lt; omega) = needleBs[r]'(by have := htw.hcrit_lt; omega)) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 pos →
      rb.x3 = hayPtr + BitVec.ofNat 64 pos →
      rb.x9 = BitVec.ofNat 64 j - 1#64 →
      rb.x14 = BitVec.ofNat 64 mem →
      rb.x18 = 0#64 - BitVec.ofNat 64 st.critPos →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x0d0#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro j
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  obtain ⟨hcrit_lt_per, hcper_le, hgper, hper_shift⟩ := htw.hperiodic_props his_per
  induction j with
  | zero =>
    intro pf mf rb _ hleft hb hx2 hx3 hx9 hx14 _
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hmatch_all : AtomSep.Pure.readSlice hayBs pos needleBs.length = needleBs :=
      (Pure.readSlice_eq_self_iff hpos_le).mpr fun k hk =>
        if hkc : k < st.critPos then hleft k (Nat.zero_le _) hkc
        else if hkm : k < mem then hmem_eq k hkm
        else hright_eq k (by omega) (by omega) hk
    dsimp only [nextMatchPre]
    norm_regs; conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hb.hx8, hx9, hx14, hb.sp_rb]
    sym_steps to 0x0d8
    sym_branch hge
    · sym_generalize_regs rbSome keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (next_match_epilogue_some_1ec hret_addr hsp0
          (hfind_eq.trans (Pure.findSubstrFrom_of_match hpos_le hmatch_all))
          pf mf rbSome ‹rbSome.sp = _›
          (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
          ‹rbSome.x0 = _› ‹rbSome.x1 = _› ‹rbSome.x2 = _› ‹rbSome.x8 = _›)
    · exact absurd (by simp [BitVec.le_def]) (of_decide_eq_false hge)
  | succ j ih =>
    intro pf mf rb hj_le hleft hb hx2 hx3 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    dsimp only [nextMatchPre]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hb.hx8, hx9, hb.hx10, hb.hx11,
      hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    rw [strSearcher_bv64_sub_one (by omega)]
    sym_steps to 0x0d8
    rw [strSearcher_bv64_ofNat_add j 1]
    sym_branch hge_mem
    · have hmem_ge := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hge_mem)
      have hmatch_all : AtomSep.Pure.readSlice hayBs pos needleBs.length = needleBs :=
        (Pure.readSlice_eq_self_iff hpos_le).mpr fun k hk =>
          if hkm : k < mem then hmem_eq k hkm
          else if hkc : k < st.critPos then hleft k (by omega) hkc
          else hright_eq k (by omega) (by omega) hk
      sym_generalize_regs rbSome keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (next_match_epilogue_some_1ec hret_addr hsp0
          (hfind_eq.trans (Pure.findSubstrFrom_of_match hpos_le hmatch_all))
          pf mf rbSome ‹rbSome.sp = _›
          (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
          ‹rbSome.x0 = _› ‹rbSome.x1 = _› ‹rbSome.x2 = _› ‹rbSome.x8 = _›)
    · sym_steps to 0x0e0
      sym_branch hpanic
      · exfalso
        have := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hpanic); omega
      · ptsTo_focus needlePtr j 1
        sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 j) dqNeedle (AtomSep.Pure.readSlice needleBs j 1) =
            ptsTo (needlePtr + BitVec.ofNat 64 j) dqNeedle [needleBs[j]] by
          rw [strSearcher_readSlice_one (by omega)]]
        ptsTo_focus hayPtr (pos + j) 1
        sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (pos + j)) dqHay (AtomSep.Pure.readSlice hayBs (pos + j) 1) =
            ptsTo (hayPtr + BitVec.ofNat 64 (pos + j)) dqHay [hayBs[pos + j]] by
          rw [strSearcher_readSlice_one (by omega)]]
        sym_steps to 0x0f4
        ptsTo_unfocus hayPtr
        sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (pos + j) [hayBs[pos + j]]) =
            ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
        ptsTo_unfocus needlePtr
        sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs j [needleBs[j]]) =
            ptsTo needlePtr dqNeedle needleBs by rw [strSearcher_writeSlice_one]]
        sym_branch heq_b
        · have hb_eq := (strSearcher_bv8_eq_of_zext_beq (by decide) heq_b).symm
          sym_generalize_regs rbRec keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
            x0, x1, x2, x3, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (ih pf mf rbRec (by omega)
              (fun r _ hr2 => if hrj : r = j then hrj ▸ hb_eq else hleft r (by omega) hr2)
              (hb.step ‹rbRec.sp = _› (by constructor <;> simp [*])
                ‹rbRec.x0 = _› ‹rbRec.x1 = _› ‹rbRec.x8 = _› ‹rbRec.x10 = _› ‹rbRec.x11 = _›
                ‹rbRec.x12 = _› ‹rbRec.x13 = _› ‹rbRec.x15 = _› ‹rbRec.x16 = _› ‹rbRec.x17 = _›)
              ‹rbRec.x2 = _› ‹rbRec.x3 = _› ‹rbRec.x9 = _› ‹rbRec.x14 = _› ‹rbRec.x18 = _›)
        · have hb_ne : hayBs[pos + j] ≠ needleBs[j] := fun he => by rw [he] at heq_b; simp at heq_b
          have hne_pos : AtomSep.Pure.readSlice hayBs pos needleBs.length ≠ needleBs := fun hm =>
            hb_ne (((Pure.readSlice_eq_self_iff hpos_le).mp hm) j (by omega))
          have hright_crit : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needleBs.length),
              hayBs[pos + r]'(by omega) = needleBs[r]'hr2 := fun r hr1 hr2 =>
            if hrm : r < mem then hmem_eq r hrm else hright_eq r (by omega) hr1 hr2
          have hfind_next : Pure.findSubstr? hayBs needleBs =
              Pure.findSubstrFrom hayBs needleBs (pos + st.period) := by
            rw [hfind_eq, Pure.findSubstrFrom_skip (by omega)
              (hper_shift hayBs pos hpos_le hright_crit hne_pos)]
          dsimp only [StrSearcherOwn]
          sym_steps to 0x074
          simp only [strSearcher_bv64_ofNat_add pos st.period,
            strSearcher_bv64_ofNat_sub (a := needleBs.length) (b := st.period) (by omega) (by omega),
            strSearcher_bv64_add3 pos st.period (needleBs.length - 1)]
          sym_branch hdone
          · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
            sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
              x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
            exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
              (next_match_epilogue_none_1e0 hret_addr hsp0
                (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
                (BitVec.ofNat 64 (pos + st.period)) (BitVec.ofNat 64 (needleBs.length - st.period))
                rbEnd ‹rbEnd.sp = _› (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
                ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
          · have hnle := of_decide_eq_false hdone
            rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
            sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
              x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
              x0, x1, x2, x3, x8, x10, x11, x12, x13, x14, x15, x16, x17, x18]
            exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
              (hcont_next (BitVec.ofNat 64 (pos + st.period)) (BitVec.ofNat 64 (needleBs.length - st.period))
                rbNext (by omega) hfind_next
                (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
                  ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
                  ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
                ‹rbNext.x2 = _› ‹rbNext.x3 = _› ‹rbNext.x14 = _› ‹rbNext.x18 = _›)

private theorem per_right_loop_0a0
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_per : st.isPeriodic = true)
    (hhay_lt : hayBs.length < 2 ^ 62) (hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0)
    {pos mem : Nat}
    (hpos_le : pos + needleBs.length ≤ hayBs.length)
    (hmem_le : mem ≤ needleBs.length - st.period)
    (hmem_eq : ∀ u (_hu : u < mem), hayBs[pos + u]'(by omega) = needleBs[u]'(by omega))
    (hfind_eq : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos)
    (hcont_next : ∀ (pos' mem' : Nat) (pf' mf' : BitVec 64) (rbNext : MachineRegs),
      pos < pos' →
      (_hpos' : pos' + needleBs.length ≤ hayBs.length) →
      (_hmem' : mem' ≤ needleBs.length - st.period) →
      (∀ u (_hu : u < mem'), hayBs[pos' + u]'(by omega) = needleBs[u]'(by omega)) →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos' →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rbNext →
      rbNext.x2 = BitVec.ofNat 64 pos' →
      rbNext.x3 = BitVec.ofNat 64 (pos' + (needleBs.length - 1)) →
      rbNext.x14 = BitVec.ofNat 64 mem' →
      rbNext.x18 = 0#64 - BitVec.ofNat 64 st.critPos →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf' mf' rbNext)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st))) :
    ∀ (rem k : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      mem ≤ k → st.critPos ≤ k → (_hsum : k + rem = needleBs.length) →
      (∀ r (_hr1a : mem ≤ r) (_hr1b : st.critPos ≤ r) (_hr2 : r < k),
        hayBs[pos + r]'(by omega) = needleBs[r]'(by omega)) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 pos →
      rb.x3 = BitVec.ofNat 64 (pos + k) →
      rb.x4 = needlePtr + BitVec.ofNat 64 k →
      rb.x5 = BitVec.ofNat 64 rem →
      rb.x9 = BitVec.ofNat 64 (pos + (k - st.critPos)) →
      rb.x14 = BitVec.ofNat 64 mem →
      rb.x18 = 0#64 - BitVec.ofNat 64 st.critPos →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x0a0#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro rem
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  obtain ⟨hcrit_lt_per, hcper_le, hgper, _⟩ := htw.hperiodic_props his_per
  induction rem with
  | zero =>
    intro k pf mf rb _ _ hsum hright hb hx2 hx3 hx4 hx5 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hk_eq : k = needleBs.length := by omega
    subst hk_eq
    dsimp only [nextMatchPre]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hx4, hx5, hb.hx8, hx9, hb.hx10,
      hb.hx11, hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_steps to 0x0d0
    sym_generalize_regs rbLeft keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
      x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
      x0, x1, x2, x3, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
    exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
      (per_left_loop_0d0 hret_addr htw his_per hhay_lt hhay_bnd hndl_bnd hsp0 hpos_le hmem_le
        hmem_eq hright hfind_eq
        (fun pf' mf' rbNext hpos' hfind' hbN => by
          have hright_crit : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needleBs.length),
              hayBs[pos + r]'(by omega) = needleBs[r]'hr2 := fun r hr1 hr2 =>
            if hrm : r < mem then hmem_eq r hrm else hright r (by omega) hr1 hr2
          have hmem_new : ∀ u (_hu : u < needleBs.length - st.period),
              hayBs[pos + st.period + u]'(by omega) = needleBs[u]'(by omega) := fun u _ => by
            have h1 := hright_crit (st.period + u) (by omega) (by omega)
            have h2 := hgper u (by omega)
            rw [idx_eq_local (xs := needleBs) (u + st.period) (st.period + u)] at h2
            rw [idx_eq_local (xs := hayBs) (pos + st.period + u) (pos + (st.period + u)), h1, h2]
          exact hcont_next (pos + st.period) (needleBs.length - st.period) pf' mf' rbNext
            (by omega) hpos' (Nat.le_refl _) hmem_new hfind' hbN)
        st.critPos pf mf rbLeft (Nat.le_refl _) (fun _ _ _ => by omega)
        (hb.step ‹rbLeft.sp = _› (by constructor <;> simp [*])
          ‹rbLeft.x0 = _› ‹rbLeft.x1 = _› ‹rbLeft.x8 = _› ‹rbLeft.x10 = _› ‹rbLeft.x11 = _›
          ‹rbLeft.x12 = _› ‹rbLeft.x13 = _› ‹rbLeft.x15 = _› ‹rbLeft.x16 = _› ‹rbLeft.x17 = _›)
        ‹rbLeft.x2 = _› ‹rbLeft.x3 = _› ‹rbLeft.x9 = _› ‹rbLeft.x14 = _› ‹rbLeft.x18 = _›)
  | succ rem ih =>
    intro k pf mf rb hk_mem hk_crit hsum hright hb hx2 hx3 hx4 hx5 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := fun he => by
      have := (strSearcher_bv64_eq_iff (by omega) (by decide)).mp he; omega
    dsimp only [nextMatchPre]
    ptsTo_focus needlePtr k 1
    sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle (AtomSep.Pure.readSlice needleBs k 1) =
        ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle [needleBs[k]] by
      rw [strSearcher_readSlice_one (by omega)]]
    ptsTo_focus hayPtr (pos + k) 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (pos + k)) dqHay (AtomSep.Pure.readSlice hayBs (pos + k) 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 (pos + k)) dqHay [hayBs[pos + k]] by
      rw [strSearcher_readSlice_one (by omega)]]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hx4, hx5, hb.hx8, hx9, hb.hx10,
      hb.hx11, hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_branch hz5
    · exact absurd (beq_iff_eq.mp hz5) hne0
    · sym_steps to 0x0bc
      ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (pos + k) [hayBs[pos + k]]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
      ptsTo_unfocus needlePtr
      sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs k [needleBs[k]]) =
          ptsTo needlePtr dqNeedle needleBs by rw [strSearcher_writeSlice_one]]
      sym_branch heq_b
      · have hb_eq := (strSearcher_bv8_eq_of_zext_beq (by decide) heq_b).symm
        sym_generalize_regs rbRec keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
          x0, x1, x2, x3, x4, x5, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (ih (k + 1) pf mf rbRec (by omega) (by omega) (by omega)
            (fun r hr1a hr1b _ => by
              by_cases hrk : r = k
              · subst hrk; exact hb_eq
              · exact hright r hr1a hr1b (by omega))
            (hb.step ‹rbRec.sp = _› (by constructor <;> simp [*])
              ‹rbRec.x0 = _› ‹rbRec.x1 = _› ‹rbRec.x8 = _› ‹rbRec.x10 = _› ‹rbRec.x11 = _›
              ‹rbRec.x12 = _› ‹rbRec.x13 = _› ‹rbRec.x15 = _› ‹rbRec.x16 = _› ‹rbRec.x17 = _›)
            ‹rbRec.x2 = _›
            (by rw [‹rbRec.x3 = _›, strSearcher_bv64_ofNat_add (pos + k) 1,
              show pos + k + 1 = pos + (k + 1) by omega])
            ‹rbRec.x4 = _›
            (by rw [‹rbRec.x5 = _›, strSearcher_bv64_ofNat_sub (by omega) (by omega)]; simp)
            (by rw [‹rbRec.x9 = _›, strSearcher_bv64_ofNat_add _ 1,
              show pos + (k - st.critPos) + 1 = pos + (k + 1 - st.critPos) by omega])
            ‹rbRec.x14 = _› ‹rbRec.x18 = _›)
      · have hb_ne : hayBs[pos + k] ≠ needleBs[k] := fun he => by rw [he] at heq_b; simp at heq_b
        have hright_crit : ∀ r (_hr1 : st.critPos ≤ r) (_hr2 : r < k),
            hayBs[pos + r]'(by omega) = needleBs[r]'(by omega) := fun r hr1 hr2 =>
          if hrm : r < mem then hmem_eq r hrm else hright r (by omega) hr1 hr2
        let pos' := pos + (k - st.critPos) + 1
        have hfind_next : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos' := by
          rw [hfind_eq, Pure.findSubstrFrom_skip (by omega)
            (htw.hshift_right hayBs pos k hpos_le (by omega) (by omega) hright_crit hb_ne)]
        dsimp only [StrSearcherOwn]
        sym_steps to 0x074
        simp only [show BitVec.ofNat 64 (pos + (k - st.critPos)) + 1#64 = BitVec.ofNat 64 pos' from
          strSearcher_bv64_ofNat_add _ 1, strSearcher_bv64_add3 (pos + (k - st.critPos)) 1 (needleBs.length - 1)]
        sym_branch hdone
        · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
          sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (next_match_epilogue_none_1e0 hret_addr hsp0
              (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
              pf 0#64 rbEnd ‹rbEnd.sp = _›
              (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
              ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
        · have hnle := of_decide_eq_false hdone
          rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
          sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
            x0, x1, x2, x3, x8, x10, x11, x12, x13, x14, x15, x16, x17, x18]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (hcont_next pos' 0 pf 0#64 rbNext (by omega) (by omega) (by omega)
              (fun _ _ => by omega) hfind_next
              (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
                ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
                ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
              ‹rbNext.x2 = _› ‹rbNext.x3 = _› ‹rbNext.x14 = _› ‹rbNext.x18 = _›)

private theorem add_add_neg_eq (a b c : BitVec 64) : (a + b) + (0#64 - c) = a + (b - c) := by bv_omega

theorem per_outer_loop_078
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_per : st.isPeriodic = true)
    (hhay_lt : hayBs.length < 2 ^ 62) (hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (fuel pos mem : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      hayBs.length - pos ≤ fuel →
      (_hpos_le : pos + needleBs.length ≤ hayBs.length) →
      (_hmem_le : mem ≤ needleBs.length - st.period) →
      (∀ u (_hu : u < mem), hayBs[pos + u]'(by omega) = needleBs[u]'(by omega)) →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 pos →
      rb.x3 = BitVec.ofNat 64 (pos + (needleBs.length - 1)) →
      rb.x14 = BitVec.ofNat 64 mem →
      rb.x18 = 0#64 - BitVec.ofNat 64 st.critPos →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro fuel
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  obtain ⟨hcrit_lt_per, _, _, _⟩ := htw.hperiodic_props his_per
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; omega
  | succ fuel ih =>
    intro pos mem pf mf rb hfuel hpos_le hmem_le hmem_eq hfind_eq hb hx2 hx3 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    let endOff := pos + (needleBs.length - 1)
    dsimp only [nextMatchPre]
    ptsTo_focus hayPtr endOff 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 endOff) dqHay (AtomSep.Pure.readSlice hayBs endOff 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 endOff) dqHay [hayBs[endOff]] by
      rw [strSearcher_readSlice_one (by omega)]]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hb.hx8, hb.hx10, hb.hx11, hb.hx12,
      hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_steps to 0x080
    ptsTo_unfocus hayPtr
    sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs endOff [hayBs[endOff]]) =
        ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
    sym_branch hbset
    · have hbit_false : st.byteset.getLsbD (hayBs[endOff].toNat % 64) = false := by
        rw [Bool.not_eq_true', strSearcher_lsr64_bit0] at hbset; exact hbset
      have hfind_next : Pure.findSubstr? hayBs needleBs =
          Pure.findSubstrFrom hayBs needleBs (pos + needleBs.length) := by
        rw [hfind_eq, Pure.findSubstrFrom_skip_byteset htw hpos_le hbit_false]
      dsimp only [StrSearcherOwn]
      sym_steps to 0x074
      simp only [strSearcher_bv64_ofNat_add pos needleBs.length,
        strSearcher_bv64_add3 pos needleBs.length (needleBs.length - 1)]
      sym_branch hdone
      · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
        sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (next_match_epilogue_none_1e0 hret_addr hsp0
            (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
            (BitVec.ofNat 64 (pos + needleBs.length)) 0#64 rbEnd ‹rbEnd.sp = _›
            (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
            ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
      · have hnle := of_decide_eq_false hdone
        rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
          x0, x1, x2, x3, x8, x10, x11, x12, x13, x14, x15, x16, x17, x18]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (ih (pos + needleBs.length) 0 (BitVec.ofNat 64 (pos + needleBs.length)) 0#64 rbNext
            (by omega) (by omega) (by omega) (fun _ _ => by omega) hfind_next
            (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
              ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
              ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
            ‹rbNext.x2 = _› ‹rbNext.x3 = _› ‹rbNext.x14 = _› ‹rbNext.x18 = _›)
    · obtain ⟨startR, hstartR_def⟩ : ∃ s, s = if st.critPos < mem then mem else st.critPos := ⟨_, rfl⟩
      have hstartR_lt : startR < needleBs.length := by
        subst hstartR_def; have := htw.hper_pos; split <;> omega
      have hstartR_ge_m : mem ≤ startR := by subst hstartR_def; split <;> omega
      have hstartR_ge_c : st.critPos ≤ startR := by subst hstartR_def; split <;> omega
      have hstartR_or : startR = mem ∨ startR = st.critPos := by rw [hstartR_def]; split <;> simp
      have hcsel_startR :
          (if decide (BitVec.ofNat 64 st.critPos < BitVec.ofNat 64 mem) = true then
            BitVec.ofNat 64 mem else BitVec.ofNat 64 st.critPos) = BitVec.ofNat 64 startR := by
        rw [hstartR_def]
        by_cases hc : st.critPos < mem
        · simp [hc, (strSearcher_bv64_ult_iff (by omega) (by omega)).mpr hc]
        · simp [hc, show ¬ (BitVec.ofNat 64 st.critPos < BitVec.ofNat 64 mem) by
            rw [strSearcher_bv64_ult_iff (by omega) (by omega)]; exact hc]
      have hrem_csel :
          (if decide (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 startR) = true then 0#64
           else BitVec.ofNat 64 needleBs.length - BitVec.ofNat 64 startR) =
          BitVec.ofNat 64 (needleBs.length - startR) := by
        simp only [decide_eq_false (show ¬ (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 startR) by
          rw [strSearcher_bv64_ult_iff (by omega) (by omega)]; omega), Bool.false_eq_true, ↓reduceIte]
        exact strSearcher_bv64_ofNat_sub (by omega) (by omega)
      sym_steps to 0x0a0
      sym_generalize_regs rbRight keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
        x0, x1, x2, x3, x4, x5, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (per_right_loop_0a0 hret_addr htw his_per hhay_lt hhay_bnd hndl_bnd hsp0 hpos_le hmem_le
          hmem_eq hfind_eq
          (fun pos' mem' pf' mf' rbNext hgt' hpos' hmem' hmem_eq' hfind' hbN =>
            ih pos' mem' pf' mf' rbNext (by omega) hpos' hmem' hmem_eq' hfind' hbN)
          (needleBs.length - startR) startR pf mf rbRight hstartR_ge_m hstartR_ge_c (by omega)
          (fun _ _ _ _ => by rcases hstartR_or with rfl | rfl <;> omega)
          (hb.step ‹rbRight.sp = _› (by constructor <;> simp [*])
            ‹rbRight.x0 = _› ‹rbRight.x1 = _› ‹rbRight.x8 = _› ‹rbRight.x10 = _› ‹rbRight.x11 = _›
            ‹rbRight.x12 = _› ‹rbRight.x13 = _› ‹rbRight.x15 = _› ‹rbRight.x16 = _› ‹rbRight.x17 = _›)
          ‹rbRight.x2 = _›
          (by rw [‹rbRight.x3 = _›, hcsel_startR, strSearcher_bv64_ofNat_add])
          (by rw [‹rbRight.x4 = _›, hcsel_startR])
          (by rw [‹rbRight.x5 = _›, hcsel_startR]; exact hrem_csel)
          (by rw [‹rbRight.x9 = _›, hcsel_startR, add_add_neg_eq,
            strSearcher_bv64_ofNat_sub hstartR_ge_c (by omega), strSearcher_bv64_ofNat_add])
          ‹rbRight.x14 = _› ‹rbRight.x18 = _›)

end NextMatchLoops

end VerifiedLibraries.RustStd

end
