/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.SplitCharPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.MemchrAligned

/-!
# Crate-Emitted `<core::str::iter::SplitInternal<char>>::next` Template (`VerifiedLibraries.RustStd.Proofs.Str.SplitCharTemplate`)

Verifies the canonical 98-instruction (`392 B`) crate-emitted AArch64 monomorphization of
`<core::str::iter::SplitInternal<char>>::next` for arbitrary 1-byte ASCII delimiters
(`delim.toNat < 128`) and both `allowTrailingEmpty : Bool` modes (`str::split` and
`str::split_terminator`).

## Template Structure

- Live code occupies `[0x000, 0x170)` (`92` instructions) with exactly two `.call26` relocations:
  - `+0xb4`: `core::slice::memchr::memchr_aligned` (`memchrAlignedSpec`)
  - `+0x110`: `bcmp` (`bcmpSpec`)
- The unreachable cold panic block `[0x170, 0x188)` (`slice_index_fail`) is projected away via
  `CodeAtomLoaded.sliceRangeLoaded` + `CodeAtomRangeLoaded.zero_to_full` +
  `CodeAtomLoaded.transport`, so `SplitCharTemplateAtomOk` accepts any binary regardless of
  crate-specific panic location strings or panic symbol relocations.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Abstract `bcmp` Contract & `SplitInternal<char>` Ownership -/

/-- Minimal byte-equality ABI contract for `bcmp(s1, s2, n) -> c_int` (`w0 == 0` iff `bs1 = bs2`). -/
@[expose] def bcmpSpec (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (stackNeed : Nat) :
    AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜bs1.length = bs2.length ∧ rb.x2 = BitVec.ofNat 64 bs1.length ∧
      rb.x0.toNat + bs1.length ≤ 2 ^ 64 ∧ rb.x1.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 dq1 bs1 ∗ ptsTo rb.x1 dq2 bs2
  post := fun rb0 rb' =>
    ⌜(rb'.x0.truncate 32 == 0#32) = decide (bs1 = bs2)⌝ ∗
    ptsTo rb0.x0 dq1 bs1 ∗ ptsTo rb0.x1 dq2 bs2

#derive_abi_frames bcmpSpec

/-- Spatial ownership of `core::str::iter::SplitInternal<'a, char>` (66 active bytes) for a
    1-byte ASCII delimiter `delim` (`utf8_size = 1`) and `allowTrailingEmpty : Bool`. -/
@[expose] def SplitCharInternalOwn (iterPtr hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) (start : Nat) (finished : Bool) : SepProp :=
  ptsToU64 iterPtr .full (BitVec.ofNat 64 start) ∗
  ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 hay.length) ∗
  ptsToU64 (iterPtr + 16#64) .full hayPtr ∗
  ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 hay.length) ∗
  ptsToU64 (iterPtr + 32#64) .full (BitVec.ofNat 64 (if finished then hay.length else start)) ∗
  ptsToU64 (iterPtr + 40#64) .full (BitVec.ofNat 64 hay.length) ∗
  ptsToU8 (iterPtr + 48#64) .full delim ∗
  ptsToU8 (iterPtr + 56#64) .full 1#8 ∗
  ptsToU8 (iterPtr + 64#64) .full (if allowTrailingEmpty then 1#8 else 0#8) ∗
  ptsToU8 (iterPtr + 65#64) .full (if finished then 1#8 else 0#8)

/-- Non-vacuity witness for `SplitCharInternalOwn` at the start of an iterator (`start = 0`,
    `finished = false`). -/
theorem SplitCharInternalOwn_init (iterPtr hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) :
    (ptsToU64 iterPtr .full 0#64 ∗
      ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 hay.length) ∗
      ptsToU64 (iterPtr + 16#64) .full hayPtr ∗
      ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 hay.length) ∗
      ptsToU64 (iterPtr + 32#64) .full 0#64 ∗
      ptsToU64 (iterPtr + 40#64) .full (BitVec.ofNat 64 hay.length) ∗
      ptsToU8 (iterPtr + 48#64) .full delim ∗
      ptsToU8 (iterPtr + 56#64) .full 1#8 ∗
      ptsToU8 (iterPtr + 64#64) .full (if allowTrailingEmpty then 1#8 else 0#8) ∗
      ptsToU8 (iterPtr + 65#64) .full 0#8) ⊢
      SplitCharInternalOwn iterPtr hayPtr hay delim allowTrailingEmpty 0 false :=
  Entails.rfl

/-- AAPCS64 contract for `<core::str::iter::SplitInternal<char>>::next` specialized to any
    1-byte ASCII delimiter `delim` (`delim.toNat < 128`) and `allowTrailingEmpty : Bool`. -/
@[expose] def splitCharNextSpec (dqHay : Dfrac) (iterPtr hayPtr : BitVec 64)
    (hay : List (BitVec 8)) (delim : BitVec 8) (allowTrailingEmpty : Bool)
    (start : Nat) (finished : Bool) (bcmpStack : Nat) : AbiSpec where
  stackNeed := 80 + bcmpStack
  pre := fun rb =>
    ⌜rb.x0 = iterPtr ∧
      delim.toNat < 128 ∧
      iterPtr ≠ 0#64 ∧ iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 66 ≤ 2 ^ 64 ∧
      hayPtr ≠ 0#64 ∧ hayPtr.toNat + hay.length ≤ 2 ^ 64 ∧ hay.length < 2 ^ 63 ∧
      start ≤ hay.length⌝ ∗
    ptsTo hayPtr dqHay hay ∗
    SplitCharInternalOwn iterPtr hayPtr hay delim allowTrailingEmpty start finished
  post := fun _ rb' =>
    let res := Pure.splitCharNextResult hayPtr hay delim allowTrailingEmpty start finished
    ⌜rb'.x0 = res.1 ∧ (finished = false → rb'.x1 = res.2.1)⌝ ∗
    ptsTo hayPtr dqHay hay ∗
    SplitCharInternalOwn iterPtr hayPtr hay delim allowTrailingEmpty res.2.2.1 res.2.2.2

#derive_abi_frames splitCharNextSpec

/-! ## 2. Canonical 98-Instruction Template & Prefix Byte-Match Predicate -/

/-- Live `[0x000, 0x170)` (`92` instructions) of the canonical 98-instruction crate-emitted
    `<core::str::iter::SplitInternal<char>>::next` atom (with unlinked `BL #0` words at
    `+0xb4` and `+0x110`). -/
@[expose] def splitCharTemplatePrefixWords : List (BitVec 32) :=
  [ 0xa9bb7bfd#32, 0xa90167fa#32, 0xa9025ff8#32, 0xa90357f6#32,
    0xa9044ff4#32, 0x910003fd#32, 0x39410408#32, 0x36000068#32,
    0xaa1f03e0#32, 0x1400004d#32, 0xa9416016#32, 0xaa0003f3#32,
    0xf9401417#32, 0xeb1802ff#32, 0x540007c8#32, 0xf9401279#32,
    0xeb1902ff#32, 0x54000763#32, 0x3940e274#32, 0x9100c268#32,
    0x8b140108#32, 0x385ff115#32, 0x14000003#32, 0xeb1902ff#32,
    0x54000683#32, 0xcb1902e8#32, 0x8b1902c9#32, 0xf1003d1f#32,
    0x540001c8#32, 0xaa1f03e1#32, 0xb4000268#32, 0x3861692a#32,
    0x6b15015f#32, 0x54000280#32, 0x91000421#32, 0xeb01011f#32,
    0x54ffff61#32, 0xaa1f03e0#32, 0xcb1902e1#32, 0xf100041f#32,
    0x54000200#32, 0x14000022#32, 0x8b1902c1#32, 0xcb1902e2#32,
    0x2a1503e0#32, 0x94000000#32, 0xf100041f#32, 0x54000120#32,
    0x1400001b#32, 0xaa1f03e0#32, 0xf100041f#32, 0x540000a0#32,
    0x14000017#32, 0x52800020#32, 0xf100041f#32, 0x54000281#32,
    0x8b010328#32, 0x91000519#32, 0xeb14033a#32, 0xf9001279#32,
    0x54fffb63#32, 0xeb18033f#32, 0x54fffb28#32, 0x7100169f#32,
    0x54000382#32, 0x8b1a02c0#32, 0x9100c261#32, 0xaa1403e2#32,
    0x94000000#32, 0x35fffa40#32, 0xf9400268#32, 0xf9000279#32,
    0xcb080341#32, 0x8b0802c0#32, 0x1400000c#32, 0xf9001277#32,
    0xa9402668#32, 0x3941026a#32, 0xeb080121#32, 0x8b0802c8#32,
    0x1a9f07e9#32, 0x2a090149#32, 0x5280002a#32, 0x7200013f#32,
    0x3901066a#32, 0x9a9f1100#32, 0xa9444ff4#32, 0xa94357f6#32,
    0xa9425ff8#32, 0xa94167fa#32, 0xa8c57bfd#32, 0xd65f03c0#32 ]

/-- Little-endian bytes (`368 B = 0x170`) of `splitCharTemplatePrefixWords`. -/
@[expose] def splitCharTemplatePrefixBytes : List (BitVec 8) :=
  splitCharTemplatePrefixWords.flatMap Arm64.leBytes32

/-- Structural predicate certifying that any `CodeAtom` matches the canonical 98-instruction
    (`392 B`) `<core::str::iter::SplitInternal<char>>::next` template on its live `[0x000, 0x170)`
    prefix and two `.call26` sites (`+0xb4` `memchr_aligned`, `+0x110` `bcmp`), regardless of
    the unreachable cold panic block `[0x170, 0x188)`. All fields default to `by decide`. -/
structure SplitCharTemplateAtomOk (atom : CodeAtom)
    (memchrTarget bcmpTarget : TargetRef) : Prop where
  align_eq : atom.align = 4 := by decide
  len_eq : atom.bytes.length = 392 := by decide
  prefix_bytes_eq : atom.bytes.take 0x170 = splitCharTemplatePrefixBytes := by decide
  prefix_relocs_eq :
    atom.relocs.filter (fun r => decide (r.offset < 0x170)) =
      [ { offset := 0xb4, kind := .call26, target := memchrTarget, addend := 0 },
        { offset := 0x110, kind := .call26, target := bcmpTarget, addend := 0 } ] := by decide

private def splitCharCanonAtomId : AtomId := ⟨"__ruststd_split_char_tpl", 0⟩
private abbrev splitCharMemchrSym : String := "__ruststd_split_char_memchr"
private abbrev splitCharBcmpSym : String := "__ruststd_split_char_bcmp"

private def splitCharCanonAtom : CodeAtom where
  id := splitCharCanonAtomId
  debugName := "__ruststd_split_char_next_prefix"
  align := 4
  bytes := splitCharTemplatePrefixBytes
  relocs :=
    [ { offset := 0xb4, kind := .call26, target := .sym splitCharMemchrSym false, addend := 0 },
      { offset := 0x110, kind := .call26, target := .sym splitCharBcmpSym false, addend := 0 } ]

private def splitCharTplPlacement (pl : LinkPlacement) (atomId : AtomId)
    (memchrTarget bcmpTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == splitCharCanonAtomId then pl.atomAddr atomId else pl.atomAddr id
  symAddr s :=
    if s == splitCharMemchrSym then pl.resolveTarget memchrTarget 0
    else if s == splitCharBcmpSym then pl.resolveTarget bcmpTarget 0
    else pl.symAddr s
  undefWeak _ := false
  gotSlot := pl.gotSlot
  veneerAt id off := if id == splitCharCanonAtomId then pl.veneerAt atomId off else pl.veneerAt id off

/-! ## 3. Canonical Machine-Code Proof on `splitCharCanonAtom` -/

private theorem readSlice_one (xs : List (BitVec 8)) (i : Nat) (h : i < xs.length) :
    AtomSep.Pure.readSlice xs i 1 = [xs[i]'h] := by
  simp only [AtomSep.Pure.readSlice]
  cases hd : xs.drop i with
  | nil =>
    have := congrArg List.length hd
    simp at this
    omega
  | cons b tl =>
    have h0 : b = xs[i]'h := by
      have h1 : (xs.drop i)[0]'(by simp; omega) = b := by simp [hd]
      have h2 : (xs.drop i)[0]'(by simp; omega) = xs[i]'h := by simp
      exact h1.symm.trans h2
    simp [h0]

private theorem readSlice_suffix (xs : List (BitVec 8)) (start : Nat) :
    AtomSep.Pure.readSlice xs start (xs.length - start) = xs.drop start := by
  simp only [AtomSep.Pure.readSlice]
  exact List.take_of_length_le (by simp)

/-- Short-haystack (`rem ≤ 15`) byte-scan loop inside `SplitInternal<char>::next`
    (`+0x7c..+0xa4`). -/
private theorem split_char_short_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqHay : Dfrac) (remPtr : BitVec 64) (rem : List (BitVec 8)) (delim : BitVec 8) :
    ∀ (idx : Nat) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp),
      (hidx : idx < rem.length) → rem.length ≤ 15 → remPtr.toNat + rem.length ≤ 2 ^ 64 →
      rb.x9 = remPtr →
      rb.x8 = BitVec.ofNat 64 rem.length →
      rb.x1 = BitVec.ofNat 64 idx →
      rb.x21.truncate 32 = delim.zeroExtend 32 →
      (∀ j (hj : j < idx), rem[j]'(by omega) ≠ delim) →
      (match Pure.findFirstByte rem delim with
       | some k =>
         ∀ rb',
           CalleeSavedPreserved rb rb' → rb'.x30 = rb.x30 →
           rb'.x0 = 1#64 → rb'.x1 = BitVec.ofNat 64 k →
           Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0xe0#64)
             (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb' ∗
               ptsTo remPtr dqHay rem ∗ R) post
       | none =>
         ∀ rb',
           CalleeSavedPreserved rb rb' → rb'.x30 = rb.x30 →
           Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0x12c#64)
             (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb' ∗
               ptsTo remPtr dqHay rem ∗ R) post) →
      Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0x7c#64)
        (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb ∗
          ptsTo remPtr dqHay rem ∗ R) post := by
  intro idx
  suffices h : ∀ (fuel : Nat) (idx : Nat) (rb : MachineRegs) (R : SepProp)
      (post : BitVec 64 → SepProp),
      rem.length - idx ≤ fuel →
      (hidx : idx < rem.length) → rem.length ≤ 15 → remPtr.toNat + rem.length ≤ 2 ^ 64 →
      rb.x9 = remPtr →
      rb.x8 = BitVec.ofNat 64 rem.length →
      rb.x1 = BitVec.ofNat 64 idx →
      rb.x21.truncate 32 = delim.zeroExtend 32 →
      (∀ j (hj : j < idx), rem[j]'(by omega) ≠ delim) →
      (match Pure.findFirstByte rem delim with
       | some k =>
         ∀ rb',
           CalleeSavedPreserved rb rb' → rb'.x30 = rb.x30 →
           rb'.x0 = 1#64 → rb'.x1 = BitVec.ofNat 64 k →
           Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0xe0#64)
             (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb' ∗
               ptsTo remPtr dqHay rem ∗ R) post
       | none =>
         ∀ rb',
           CalleeSavedPreserved rb rb' → rb'.x30 = rb.x30 →
           Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0x12c#64)
             (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb' ∗
               ptsTo remPtr dqHay rem ∗ R) post) →
      Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0x7c#64)
        (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb ∗
          ptsTo remPtr dqHay rem ∗ R) post from
    fun rb R post hlt h15 hbnd hx9 hx8 hx1 hx21 hpre hk =>
      h (rem.length - idx) idx rb R post (Nat.le_refl _) hlt h15 hbnd hx9 hx8 hx1 hx21 hpre hk
  intro fuel
  induction fuel with
  | zero => intro idx _ _ _ hle hlt; omega
  | succ fuel ih =>
    intro idx rb R post hfuel hlt h15 hbnd hx9 hx8 hx1 hx21 hpre hk
    have hidx_nat : (BitVec.ofNat 64 idx).toNat = idx := by rw [BitVec.toNat_ofNat]; omega
    have hread : AtomSep.Pure.readSlice rem idx 1 = [rem[idx]'hlt] := readSlice_one rem idx hlt
    have hlen_rem : rb.x1.toNat + 1 ≤ rem.length := by rw [hx1, hidx_nat]; omega
    have hrb9_bnd : rb.x9.toNat + rem.length ≤ 2 ^ 64 := by rw [hx9]; exact hbnd
    rw [← hx9]
    sym_steps! to 0x84
    rw [hx9]
    sym_branch hbr
    · have heq_byte : rem[idx]'hlt = delim := by
        simp only [hx1, hx21, hidx_nat, hread] at hbr
        have hb : (rem[idx]'hlt).zeroExtend 32 = delim.zeroExtend 32 := by
          simpa [subPState, beq_iff_eq] using hbr
        bv_omega
      have hfd : Pure.findFirstByte rem delim = some idx :=
        Pure.findFirstByte_eq_some_iff.mpr ⟨hlt, heq_byte, hpre⟩
      rw [hfd] at hk
      sym_steps to 0xe0
      sym_generalize_regs rbF keeping [x0, x1, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
        as [hx0_f, hx1_f, hx19_f, hx20_f, hx21_f, hx22_f, hx23_f, hx24_f, hx25_f, hx26_f, hx27_f, hx28_f, hx29_f, hx30_f, hsp_f, hv8_f, hv9_f, hv10_f, hv11_f, hv12_f, hv13_f, hv14_f, hv15_f]
      exact Reaches.mono_pre (by sep_perm) (hk rbF
        ⟨hx19_f, hx20_f, hx21_f, hx22_f, hx23_f, hx24_f, hx25_f, hx26_f, hx27_f, hx28_f, hx29_f, hsp_f,
          congrArg _ hv8_f, congrArg _ hv9_f, congrArg _ hv10_f, congrArg _ hv11_f,
          congrArg _ hv12_f, congrArg _ hv13_f, congrArg _ hv14_f, congrArg _ hv15_f⟩
        hx30_f hx0_f (hx1_f.trans hx1))
    · have hne_byte : rem[idx]'hlt ≠ delim := by
        intro heq
        simp only [hx1, hx21, hidx_nat, hread, heq] at hbr
        simp at hbr
      have hpre' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ delim := by
        intro j hj
        by_cases hji : j = idx
        · subst hji; exact hne_byte
        · exact hpre j (by omega)
      sym_steps to 0x90
      sym_branch hbr_loop
      · have hlt' : idx + 1 < rem.length := by
          simp only [hx8, hx1] at hbr_loop
          have hne : BitVec.ofNat 64 rem.length ≠ BitVec.ofNat 64 idx + 1#64 := by
            simpa [subPState, Bool.not_eq_true', beq_iff_eq] using hbr_loop
          bv_omega
        sym_generalize_regs rbN keeping [x1, x8, x9, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
          as [hx1_n, hx8_n, hx9_n, hx19_n, hx20_n, hx21_n, hx22_n, hx23_n, hx24_n, hx25_n, hx26_n, hx27_n, hx28_n, hx29_n, hx30_n, hsp_n, hv8_n, hv9_n, hv10_n, hv11_n, hv12_n, hv13_n, hv14_n, hv15_n]
        refine Reaches.mono_pre (by sep_perm) (ih (idx + 1) rbN R post (by omega) hlt' h15 hbnd
          hx9_n (hx8_n.trans hx8) (by rw [hx1_n, hx1]; bv_omega)
          (by rw [hx21_n]; exact hx21) hpre' ?_)
        cases hfd : Pure.findFirstByte rem delim with
        | some k =>
          rw [hfd] at hk
          intro rb' hcs hx30 hx0' hx1'
          exact hk rb'
            ⟨hcs.x19_eq.trans hx19_n, hcs.x20_eq.trans hx20_n, hcs.x21_eq.trans hx21_n,
              hcs.x22_eq.trans hx22_n, hcs.x23_eq.trans hx23_n, hcs.x24_eq.trans hx24_n,
              hcs.x25_eq.trans hx25_n, hcs.x26_eq.trans hx26_n, hcs.x27_eq.trans hx27_n,
              hcs.x28_eq.trans hx28_n, hcs.x29_eq.trans hx29_n, hcs.sp_eq.trans hsp_n,
              hcs.d8_eq.trans (congrArg _ hv8_n), hcs.d9_eq.trans (congrArg _ hv9_n),
              hcs.d10_eq.trans (congrArg _ hv10_n), hcs.d11_eq.trans (congrArg _ hv11_n),
              hcs.d12_eq.trans (congrArg _ hv12_n), hcs.d13_eq.trans (congrArg _ hv13_n),
              hcs.d14_eq.trans (congrArg _ hv14_n), hcs.d15_eq.trans (congrArg _ hv15_n)⟩
            (hx30.trans hx30_n) hx0' hx1'
        | none =>
          rw [hfd] at hk
          intro rb' hcs hx30
          exact hk rb'
            ⟨hcs.x19_eq.trans hx19_n, hcs.x20_eq.trans hx20_n, hcs.x21_eq.trans hx21_n,
              hcs.x22_eq.trans hx22_n, hcs.x23_eq.trans hx23_n, hcs.x24_eq.trans hx24_n,
              hcs.x25_eq.trans hx25_n, hcs.x26_eq.trans hx26_n, hcs.x27_eq.trans hx27_n,
              hcs.x28_eq.trans hx28_n, hcs.x29_eq.trans hx29_n, hcs.sp_eq.trans hsp_n,
              hcs.d8_eq.trans (congrArg _ hv8_n), hcs.d9_eq.trans (congrArg _ hv9_n),
              hcs.d10_eq.trans (congrArg _ hv10_n), hcs.d11_eq.trans (congrArg _ hv11_n),
              hcs.d12_eq.trans (congrArg _ hv12_n), hcs.d13_eq.trans (congrArg _ hv13_n),
              hcs.d14_eq.trans (congrArg _ hv14_n), hcs.d15_eq.trans (congrArg _ hv15_n)⟩
            (hx30.trans hx30_n)
      · have heq_len : idx + 1 = rem.length := by
          simp only [hx8, hx1] at hbr_loop
          have heq : BitVec.ofNat 64 rem.length = BitVec.ofNat 64 idx + 1#64 := by
            simpa [subPState, Bool.not_eq_false', beq_iff_eq] using hbr_loop
          bv_omega
        have hfd : Pure.findFirstByte rem delim = none :=
          Pure.findFirstByte_eq_none_iff.mpr fun j hj => hpre' j (by omega)
        rw [hfd] at hk
        sym_steps to 0x12c
        sym_generalize_regs rbN keeping [x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
          as [hx19_n, hx20_n, hx21_n, hx22_n, hx23_n, hx24_n, hx25_n, hx26_n, hx27_n, hx28_n, hx29_n, hx30_n, hsp_n, hv8_n, hv9_n, hv10_n, hv11_n, hv12_n, hv13_n, hv14_n, hv15_n]
        exact Reaches.mono_pre (by sep_perm) (hk rbN
          ⟨hx19_n, hx20_n, hx21_n, hx22_n, hx23_n, hx24_n, hx25_n, hx26_n, hx27_n, hx28_n, hx29_n, hsp_n,
            congrArg _ hv8_n, congrArg _ hv9_n, congrArg _ hv10_n, congrArg _ hv11_n,
            congrArg _ hv12_n, congrArg _ hv13_n, congrArg _ hv14_n, congrArg _ hv15_n⟩
          hx30_n)

private theorem zext64_8_truncate_32 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  bv_omega

private theorem zext32_8_truncate_8 (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 b))) = b := by
  bv_solve

private theorem reaches_with_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx C P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (h : ctx ⊢ C) (hr : Reaches onExit pc (ctx ∗ C ∗ P) post) :
    Reaches onExit pc (ctx ∗ P) post :=
  Reaches.dupl_pers (Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left P h)) hr)

private theorem split_char_notfound_12c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqHay : Dfrac) (allowTrailingEmpty : Bool) (bcmpStack : Nat)
    {iterPtr hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {start : Nat}
    {rb0 rb : MachineRegs}
    (ht_lt : hay.length < 2 ^ 63) (hst_le : start ≤ hay.length)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp_b : 80 ≤ rb0.sp.toNat)
    (hfd : Pure.findFirstByte (hay.drop start) delim = none)
    (hcs : CalleeSavedPreserved
      { rb0 with
        x19 := iterPtr, x20 := 1#64, x21 := delim.zeroExtend 64,
        x22 := hayPtr, x23 := BitVec.ofNat 64 hay.length,
        x24 := BitVec.ofNat 64 hay.length, x25 := BitVec.ofNat 64 start,
        x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } rb) :
    Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0x12c#64)
      (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 80#64) bcmpStack ∗
        ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo hayPtr dqHay hay ∗
        ptsToU64 iterPtr .full (BitVec.ofNat 64 start) ∗
        ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU64 (iterPtr + 16#64) .full hayPtr ∗
        ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU64 (iterPtr + 32#64) .full (BitVec.ofNat 64 start) ∗
        ptsToU64 (iterPtr + 40#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU8 (iterPtr + 48#64) .full delim ∗
        ptsToU8 (iterPtr + 56#64) .full 1#8 ∗
        ptsToU8 (iterPtr + 64#64) .full (if allowTrailingEmpty then 1#8 else 0#8) ∗
        ptsToU8 (iterPtr + 65#64) .full 0#8)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (80 + bcmpStack) ∗
        (let r := Pure.splitCharNextResult hayPtr hay delim allowTrailingEmpty start false
         ⌜rb'.x0 = r.1 ∧ (True → rb'.x1 = r.2.1)⌝ ∗
         ptsTo hayPtr dqHay hay ∗
         SplitCharInternalOwn iterPtr hayPtr hay delim allowTrailingEmpty r.2.2.1 r.2.2.2)) := by
  dsimp only [Pure.splitCharNextResult]
  rw [hfd]; dsimp only [Bool.false_eq_true, ↓reduceIte, Option.elim]
  have hx19 := hcs.x19_eq
  have hx22 := hcs.x22_eq
  have hx23 := hcs.x23_eq
  have hx27 := hcs.x27_eq
  have hx28 := hcs.x28_eq
  have hd8 := hcs.d8_eq
  have hd9 := hcs.d9_eq
  have hd10 := hcs.d10_eq
  have hd11 := hcs.d11_eq
  have hd12 := hcs.d12_eq
  have hd13 := hcs.d13_eq
  have hd14 := hcs.d14_eq
  have hd15 := hcs.d15_eq
  have hsp' := hcs.sp_eq
  have hsp_ret : rb.sp + 80#64 = rb0.sp := by rw [hsp']; exact BitVec.sub_add_cancel rb0.sp 80#64
  have hsp'_al : rb.sp.toNat % 16 = 0 := by
    rw [hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_b)]
    simp only [BitVec.toNat_ofNat]; omega
  have hsp_sub : rb0.sp - 80#64 = rb.sp := hsp'.symm
  rw [hsp_sub]
  sym_block
  rw [← hsp_sub]
  sym_stack_free
  have hsub_bv : BitVec.ofNat 64 hay.length - BitVec.ofNat 64 start =
      BitVec.ofNat 64 (hay.length - start) := by
    apply BitVec.eq_of_toNat_eq
    have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le hle_bv]; simp only [BitVec.toNat_ofNat]; omega
  have hz1 : BitVec.zeroExtend 64 1#8 = 1#64 := rfl
  have hz0 : BitVec.zeroExtend 64 0#8 = 0#64 := rfl
  rw [hsub_bv, BitVec.sub_add_cancel rb0.sp 80#64]
  cases allowTrailingEmpty <;> by_cases hst : start = hay.length
  · subst hst
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, decide_false,
      Bool.or_self, beq_self_eq_true, Nat.sub_self, hx22, hx23, hz0]
    rw [show (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))).getLsbD 0 = false from by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    sym_pack_post SplitCharInternalOwn
  · have hne : BitVec.ofNat 64 hay.length ≠ BitVec.ofNat 64 start := by
      intro h; apply hst; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, hst, not_false_eq_true, decide_true,
      Bool.or_true, beq_eq_false_iff_ne.mpr hne, hx22, hx23, hz0]
    rw [show (BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))).getLsbD 0 = true from by decide]
    simp only [↓reduceIte]
    sym_pack_post SplitCharInternalOwn
  · subst hst
    simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.true_or,
      beq_self_eq_true, Nat.sub_self, hx22, hx23, hz1]
    rw [show (BitVec.truncate 32 (1#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))).getLsbD 0 = true from by decide]
    simp only [↓reduceIte]
    sym_pack_post SplitCharInternalOwn
  · have hne : BitVec.ofNat 64 hay.length ≠ BitVec.ofNat 64 start := by
      intro h; apply hst; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, hst, not_false_eq_true, decide_true,
      Bool.true_or, beq_eq_false_iff_ne.mpr hne, hx22, hx23, hz1]
    rw [show (BitVec.truncate 32 (1#64 ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))).getLsbD 0 = true from by decide]
    simp only [↓reduceIte]
    sym_pack_post SplitCharInternalOwn

private theorem split_char_found_0e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (allowTrailingEmpty : Bool)
    {dqHay : Dfrac} {iterPtr hayPtr : BitVec 64} {hay : List (BitVec 8)}
    {delim : BitVec 8} {start bcmpStack k : Nat}
    {rb0 rb : MachineRegs}
    (hv_bcmp : pl.veneerAt splitCharCanonAtom.id 0x110 = none)
    (hbcmp : AbiCallOk onExit (pl.symAddr splitCharBcmpSym) ctx
      (bcmpSpec dqHay .full [delim] [delim] bcmpStack))
    (ht_lt : hay.length < 2 ^ 63) (hst_le : start ≤ hay.length)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp_b : 80 ≤ rb0.sp.toNat)
    (hfd : Pure.findFirstByte (hay.drop start) delim = some k)
    (hcs : CalleeSavedPreserved
      { rb0 with
        x19 := iterPtr, x20 := 1#64, x21 := delim.zeroExtend 64,
        x22 := hayPtr, x23 := BitVec.ofNat 64 hay.length,
        x24 := BitVec.ofNat 64 hay.length, x25 := BitVec.ofNat 64 start,
        x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } rb)
    (hx1 : rb.x1 = BitVec.ofNat 64 k) :
    Reaches onExit (pl.atomAddr splitCharCanonAtom.id + 0xe0#64)
      (ctx ∗ CodeAtomLoaded splitCharCanonAtom pl ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 80#64) bcmpStack ∗
        ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo hayPtr dqHay hay ∗
        ptsToU64 iterPtr .full (BitVec.ofNat 64 start) ∗
        ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU64 (iterPtr + 16#64) .full hayPtr ∗
        ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU64 (iterPtr + 32#64) .full (BitVec.ofNat 64 start) ∗
        ptsToU64 (iterPtr + 40#64) .full (BitVec.ofNat 64 hay.length) ∗
        ptsToU8 (iterPtr + 48#64) .full delim ∗
        ptsToU8 (iterPtr + 56#64) .full 1#8 ∗
        ptsToU8 (iterPtr + 64#64) .full (if allowTrailingEmpty then 1#8 else 0#8) ∗
        ptsToU8 (iterPtr + 65#64) .full 0#8)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (80 + bcmpStack) ∗
        (let r := Pure.splitCharNextResult hayPtr hay delim allowTrailingEmpty start false
         ⌜rb'.x0 = r.1 ∧ (True → rb'.x1 = r.2.1)⌝ ∗
         ptsTo hayPtr dqHay hay ∗
         SplitCharInternalOwn iterPtr hayPtr hay delim allowTrailingEmpty r.2.2.1 r.2.2.2)) := by
  dsimp only [Pure.splitCharNextResult]
  rw [hfd]; dsimp only [Bool.false_eq_true, ↓reduceIte, Option.elim]
  rcases Pure.findFirstByte_eq_some_iff.mp hfd with ⟨hk_lt, hk_eq, _⟩
  simp only [List.length_drop, List.getElem_drop] at hk_lt hk_eq
  have hx19 := hcs.x19_eq
  have hx20 := hcs.x20_eq
  have hx22 := hcs.x22_eq
  have hx24 := hcs.x24_eq
  have hx25 := hcs.x25_eq
  have hx27 := hcs.x27_eq
  have hx28 := hcs.x28_eq
  have hd8 := hcs.d8_eq
  have hd9 := hcs.d9_eq
  have hd10 := hcs.d10_eq
  have hd11 := hcs.d11_eq
  have hd12 := hcs.d12_eq
  have hd13 := hcs.d13_eq
  have hd14 := hcs.d14_eq
  have hd15 := hcs.d15_eq
  have hsp' := hcs.sp_eq
  have hsp_ret : rb.sp + 80#64 = rb0.sp := by rw [hsp']; exact BitVec.sub_add_cancel rb0.sp 80#64
  have hsp'_al : rb.sp.toNat % 16 = 0 := by
    rw [hsp', BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_b)]
    simp only [BitVec.toNat_ofNat]; omega
  have hsp_sub : rb0.sp - 80#64 = rb.sp := hsp'.symm
  rw [hsp_sub]
  sym_block to 0xf0
  sym_branch hbr_lo
  · exfalso
    simp only [hx25, hx1, hx20] at hbr_lo
    have hlt : BitVec.ofNat 64 start + BitVec.ofNat 64 k + 1#64 < 1#64 := by
      simpa [subPState, decide_eq_true_eq] using hbr_lo
    rw [BitVec.lt_def] at hlt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt
    omega
  sym_block to 0xf8
  sym_branch hbr_hi
  · exfalso
    simp only [hx25, hx1, hx24] at hbr_hi
    have hgt : BitVec.ofNat 64 hay.length < BitVec.ofNat 64 start + BitVec.ofNat 64 k + 1#64 := by
      simpa [subPState, decide_eq_true_eq] using hbr_hi
    rw [BitVec.lt_def] at hgt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hgt
    omega
  sym_block to 0x100
  sym_branch hbr_5
  · exfalso; simp only [hx20] at hbr_5; exact absurd hbr_5 (by decide)
  sym_block to 0x110
  ptsTo_focus hayPtr (start + k) 1
  have hslice_delim : AtomSep.Pure.readSlice hay (start + k) 1 = [delim] := by
    rw [readSlice_one hay (start + k) (by omega), hk_eq]
  rw [hslice_delim]
  have hdelim_addr : rb.x22 + (rb.x25 + rb.x1 + 1#64 - rb.x20) =
      hayPtr + BitVec.ofNat 64 (start + k) := by
    rw [hx22, hx25, hx1, hx20]
    congr 1; apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 start + BitVec.ofNat 64 k + 1#64 := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le h1]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdelim_pat : ptsToU8 (iterPtr + 48#64) .full delim =
      ptsTo (rb.x19 + 48#64) .full [delim] := by
    rw [hx19]; rfl
  rw [← hdelim_addr]
  sep_rw [hdelim_pat]
  sym_call hbcmp
  sym_open_inv as ⟨hbcmp_eq⟩
  sep_rw [← hdelim_pat]
  rw [hdelim_addr, ← hslice_delim]
  ptsTo_unfocus
  sym_block
  rw [← hsp_sub]
  sym_stack_free
  have hnext_st : rb.x25 + rb.x1 + 1#64 = BitVec.ofNat 64 (start + k + 1) := by
    rw [hx25, hx1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen_k : BitVec.ofNat 64 (start + k + 1) - rb.x20 - BitVec.ofNat 64 start =
      BitVec.ofNat 64 k := by
    rw [hx20]; apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 (start + k + 1) := by
      rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
    have h2 : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 (start + k + 1) - 1#64 := by
      rw [BitVec.le_def, BitVec.toNat_sub_of_le h1]; simp only [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_sub_of_le h2, BitVec.toNat_sub_of_le h1]
    simp only [BitVec.toNat_ofNat]; omega
  rw [hnext_st, hlen_k, BitVec.sub_add_cancel rb0.sp 80#64, hx22]
  sym_pack_post SplitCharInternalOwn

private theorem split_char_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dqHay : Dfrac) (iterPtr hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) (start : Nat) (finished : Bool)
    (bcmpStack : Nat)
    (hv_memchr : pl.veneerAt splitCharCanonAtom.id 0xb4 = none)
    (hv_bcmp : pl.veneerAt splitCharCanonAtom.id 0x110 = none)
    (hcode : ctx ⊢ CodeAtomLoaded splitCharCanonAtom pl)
    (hmemchr : ∀ (p : BitVec 64) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr splitCharMemchrSym) ctx (memchrAlignedSpec p dqHay bs))
    (hbcmp : AbiCallOk onExit (pl.symAddr splitCharBcmpSym) ctx
      (bcmpSpec dqHay .full [delim] [delim] bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr splitCharCanonAtom.id) ctx
      (splitCharNextSpec dqHay iterPtr hayPtr hay delim allowTrailingEmpty start finished bcmpStack) := by
  sym_open_inv SplitCharInternalOwn as ⟨hx0, hdelim_lt, hi_nz, hi_al, hi_bnd, ht_nz, ht_bnd, ht_lt, hst_le⟩
  refine reaches_with_ctx hcode ?_
  cases finished with
  | true =>
    simp only [↓reduceIte, Pure.splitCharNextResult]
    sym_stack_alloc 80
    sym_block
    sym_stack_free
    sym_pack_post SplitCharInternalOwn
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Main entry of SplitInternal<char>::next (finished = false)
    sym_stack_alloc 80
    sym_block to 0x38
    have hsp32 : rb0.sp - 80#64 + 16#64 + 16#64 = rb0.sp - 80#64 + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp48 : rb0.sp - 80#64 + 32#64 + 16#64 = rb0.sp - 80#64 + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsp64 : rb0.sp - 80#64 + 48#64 + 16#64 = rb0.sp - 80#64 + 64#64 := by
      rw [BitVec.add_assoc]; rfl
    have hsb0 : 80 + bcmpStack - 80 = bcmpStack := by omega
    rw [hsp32, hsp48, hsp64, hsb0]
    sym_branch hbr_hi1
    · exfalso
      simp at hbr_hi1
    sym_block to 0x44
    sym_branch hbr_lo1
    · exfalso
      have hlt : BitVec.ofNat 64 hay.length < BitVec.ofNat 64 start := by
        simpa [subPState, decide_eq_true_eq] using hbr_lo1
      rw [BitVec.lt_def] at hlt; simp only [BitVec.toNat_ofNat] at hlt; omega
    sym_block to 0x70
    sym_branch hbr_gt15
    · -- rem > 15 -> call memchr_aligned
      have hrem16 : 16 ≤ hay.length - start := by
        have hgt : 15#64 < BitVec.ofNat 64 hay.length - BitVec.ofNat 64 start := by
          simpa [subPState, decide_eq_true_eq] using hbr_gt15
        have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
          rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
        rw [BitVec.lt_def, BitVec.toNat_sub_of_le hle_bv] at hgt
        simp only [BitVec.toNat_ofNat] at hgt; omega
      sym_block to 0xb4
      ptsTo_focus hayPtr start (hay.length - start)
      rw [readSlice_suffix hay start]
      have hlen_drop : BitVec.ofNat 64 hay.length - BitVec.ofNat 64 start =
          BitVec.ofNat 64 (hay.drop start).length := by
        apply BitVec.eq_of_toNat_eq
        have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
          rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
        rw [BitVec.toNat_sub_of_le hle_bv]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
      have hmc := hmemchr (hayPtr + BitVec.ofNat 64 start) (hay.drop start)
      sym_call hmc
      sym_open_inv as ⟨hmc_post⟩
      rw [← readSlice_suffix hay start]
      ptsTo_unfocus
      simp only [memchrOptionPost, zext32_8_truncate_8] at hmc_post
      sym_block to 0xbc
      cases hfd : Pure.findFirstByte (hay.drop start) delim with
      | some k =>
        rw [hfd] at hmc_post
        rcases hmc_post with ⟨hmc0, hmc1⟩
        sym_branch hbr_mc
        · sym_generalize_regs rbM keeping [x1, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
            as [hx1_m, hx19_m, hx20_m, hx21_m, hx22_m, hx23_m, hx24_m, hx25_m, hx26_m, hx27_m, hx28_m, hx29_m, hx30_m, hsp_m, hv8_m, hv9_m, hv10_m, hv11_m, hv12_m, hv13_m, hv14_m, hv15_m]
          have hcf := split_char_found_0e0 allowTrailingEmpty hv_bcmp hbcmp
            ht_lt hst_le hsp hsp_bound hfd
            ⟨hx19_m.trans hx0, hx20_m, hx21_m, hx22_m, hx23_m, hx24_m, hx25_m, hx26_m, hx27_m, hx28_m, hx29_m, hsp_m,
             (congrArg _ hv8_m).trans hcs.d8_eq, (congrArg _ hv9_m).trans hcs.d9_eq,
             (congrArg _ hv10_m).trans hcs.d10_eq, (congrArg _ hv11_m).trans hcs.d11_eq,
             (congrArg _ hv12_m).trans hcs.d12_eq, (congrArg _ hv13_m).trans hcs.d13_eq,
             (congrArg _ hv14_m).trans hcs.d14_eq, (congrArg _ hv15_m).trans hcs.d15_eq⟩
            (hx1_m.trans hmc1)
          exact Reaches.mono_pre (by sep_perm) hcf
        · exfalso; rw [hmc0] at hbr_mc; exact absurd hbr_mc (by decide)
      | none =>
        rw [hfd] at hmc_post
        sym_branch hbr_mc
        · exfalso; rw [hmc_post] at hbr_mc; exact absurd hbr_mc (by decide)
        sym_step
        sym_generalize_regs rbM keeping [x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
          as [hx19_m, hx20_m, hx21_m, hx22_m, hx23_m, hx24_m, hx25_m, hx26_m, hx27_m, hx28_m, hx29_m, hx30_m, hsp_m, hv8_m, hv9_m, hv10_m, hv11_m, hv12_m, hv13_m, hv14_m, hv15_m]
        have hcn := split_char_notfound_12c (onExit := onExit) (pl := pl) (ctx := ctx) dqHay allowTrailingEmpty bcmpStack ht_lt hst_le hsp hsp_bound hfd
          ⟨hx19_m.trans hx0, hx20_m, hx21_m, hx22_m, hx23_m, hx24_m, hx25_m, hx26_m, hx27_m, hx28_m, hx29_m, hsp_m,
           (congrArg _ hv8_m).trans hcs.d8_eq, (congrArg _ hv9_m).trans hcs.d9_eq,
           (congrArg _ hv10_m).trans hcs.d10_eq, (congrArg _ hv11_m).trans hcs.d11_eq,
           (congrArg _ hv12_m).trans hcs.d12_eq, (congrArg _ hv13_m).trans hcs.d13_eq,
           (congrArg _ hv14_m).trans hcs.d14_eq, (congrArg _ hv15_m).trans hcs.d15_eq⟩
        exact Reaches.mono_pre (by sep_perm) hcn
    · -- rem ≤ 15
      have hrem15 : hay.length - start ≤ 15 := by
        have hle : ¬ (15#64 < BitVec.ofNat 64 hay.length - BitVec.ofNat 64 start) := by
          simpa [subPState, decide_eq_false_iff_not] using hbr_gt15
        have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
          rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
        rw [BitVec.lt_def, BitVec.toNat_sub_of_le hle_bv] at hle
        simp only [BitVec.toNat_ofNat] at hle; omega
      sym_block to 0x78
      sym_branch hbr_zero
      · have hst_eq : start = hay.length := by
          have h0 := beq_iff_eq.mp hbr_zero
          have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
            rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_sub_of_le hle_bv] at this
          simp only [BitVec.toNat_ofNat] at this; omega
        have hfd : Pure.findFirstByte (hay.drop start) delim = none := by
          rw [List.drop_eq_nil_of_le (by omega)]; rfl
        sym_block to 0xd0
        sym_step
        sym_generalize_regs rbZ keeping [x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
          as [hx19_z, hx20_z, hx21_z, hx22_z, hx23_z, hx24_z, hx25_z, hx26_z, hx27_z, hx28_z, hx29_z, hx30_z, hsp_z, hv8_z, hv9_z, hv10_z, hv11_z, hv12_z, hv13_z, hv14_z, hv15_z]
        have hcn := split_char_notfound_12c (onExit := onExit) (pl := pl) (ctx := ctx) dqHay allowTrailingEmpty bcmpStack ht_lt hst_le hsp hsp_bound hfd
          ⟨hx19_z.trans hx0, hx20_z, hx21_z, hx22_z, hx23_z, hx24_z, hx25_z, hx26_z, hx27_z, hx28_z, hx29_z, hsp_z,
            congrArg _ hv8_z, congrArg _ hv9_z, congrArg _ hv10_z, congrArg _ hv11_z,
            congrArg _ hv12_z, congrArg _ hv13_z, congrArg _ hv14_z, congrArg _ hv15_z⟩
        exact Reaches.mono_pre (by sep_perm) hcn
      · have hrem_pos : 0 < hay.length - start := by
          have hne := beq_eq_false_iff_ne.mp hbr_zero
          have hne_nat : hay.length ≠ start := fun heq => hne (by rw [heq, BitVec.sub_self])
          omega
        ptsTo_focus hayPtr start (hay.length - start)
        rw [readSlice_suffix hay start]
        sym_generalize_regs rbS keeping [x1, x8, x9, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, v8, v9, v10, v11, v12, v13, v14, v15]
          as [hx1_s, hx8_s, hx9_s, hx19_s, hx20_s, hx21_s, hx22_s, hx23_s, hx24_s, hx25_s, hx26_s, hx27_s, hx28_s, hx29_s, hx30_s, hsp_s, hv8_s, hv9_s, hv10_s, hv11_s, hv12_s, hv13_s, hv14_s, hv15_s]
        have hdrop_bnd : (hayPtr + BitVec.ofNat 64 start).toNat + (hay.drop start).length ≤ 2 ^ 64 := by
          have : hayPtr.toNat + start < 2 ^ 64 := by omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; omega
        have hx8_drop : rbS.x8 = BitVec.ofNat 64 (hay.drop start).length := by
          rw [hx8_s]; apply BitVec.eq_of_toNat_eq
          have hle_bv : BitVec.ofNat 64 start ≤ BitVec.ofNat 64 hay.length := by
            rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
          rw [BitVec.toNat_sub_of_le hle_bv]; simp only [BitVec.toNat_ofNat, List.length_drop]; omega
        refine Reaches.mono_pre ?_ (split_char_short_loop (ctx := ctx) dqHay
          (hayPtr + BitVec.ofNat 64 start) (hay.drop start) delim 0 rbS
          (PtsToFocusedRest hayPtr dqHay hay start (hay.length - start) ∗
           StackBelow (rb0.sp - 80#64) bcmpStack ∗
           ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
           ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
           ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
           ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
           ptsToU64 iterPtr .full (BitVec.ofNat 64 start) ∗
           ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 hay.length) ∗
           ptsToU64 (iterPtr + 16#64) .full hayPtr ∗
           ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 hay.length) ∗
           ptsToU64 (iterPtr + 32#64) .full (BitVec.ofNat 64 start) ∗
           ptsToU64 (iterPtr + 40#64) .full (BitVec.ofNat 64 hay.length) ∗
           ptsToU8 (iterPtr + 48#64) .full delim ∗
           ptsToU8 (iterPtr + 56#64) .full 1#8 ∗
           ptsToU8 (iterPtr + 64#64) .full (if allowTrailingEmpty then 1#8 else 0#8) ∗
           ptsToU8 (iterPtr + 65#64) .full 0#8)
          _
          (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hdrop_bnd
          hx9_s hx8_drop hx1_s
          (by rw [hx21_s]; exact zext64_8_truncate_32 delim) (fun _ hj => by omega) ?_)
        · sep_perm
        cases hfd : Pure.findFirstByte (hay.drop start) delim with
        | some k =>
          intro rb' hcs _ _ hx1'
          rw [← readSlice_suffix hay start]
          ptsTo_unfocus
          have hcf := split_char_found_0e0 allowTrailingEmpty hv_bcmp hbcmp
            ht_lt hst_le hsp hsp_bound hfd
            ⟨hcs.x19_eq.trans (hx19_s.trans hx0), hcs.x20_eq.trans hx20_s, hcs.x21_eq.trans hx21_s,
             hcs.x22_eq.trans hx22_s, hcs.x23_eq.trans hx23_s, hcs.x24_eq.trans hx24_s,
             hcs.x25_eq.trans hx25_s, hcs.x26_eq.trans hx26_s, hcs.x27_eq.trans hx27_s,
             hcs.x28_eq.trans hx28_s, hcs.x29_eq.trans hx29_s, hcs.sp_eq.trans hsp_s,
             hcs.d8_eq.trans (congrArg _ hv8_s), hcs.d9_eq.trans (congrArg _ hv9_s),
             hcs.d10_eq.trans (congrArg _ hv10_s), hcs.d11_eq.trans (congrArg _ hv11_s),
             hcs.d12_eq.trans (congrArg _ hv12_s), hcs.d13_eq.trans (congrArg _ hv13_s),
             hcs.d14_eq.trans (congrArg _ hv14_s), hcs.d15_eq.trans (congrArg _ hv15_s)⟩
            hx1'
          exact Reaches.mono_pre (by sep_perm) hcf
        | none =>
          intro rb' hcs _
          rw [← readSlice_suffix hay start]
          ptsTo_unfocus
          have hcn := split_char_notfound_12c (onExit := onExit) (pl := pl) (ctx := ctx) dqHay allowTrailingEmpty bcmpStack ht_lt hst_le hsp hsp_bound hfd
            ⟨hcs.x19_eq.trans (hx19_s.trans hx0), hcs.x20_eq.trans hx20_s, hcs.x21_eq.trans hx21_s,
             hcs.x22_eq.trans hx22_s, hcs.x23_eq.trans hx23_s, hcs.x24_eq.trans hx24_s,
             hcs.x25_eq.trans hx25_s, hcs.x26_eq.trans hx26_s, hcs.x27_eq.trans hx27_s,
             hcs.x28_eq.trans hx28_s, hcs.x29_eq.trans hx29_s, hcs.sp_eq.trans hsp_s,
             hcs.d8_eq.trans (congrArg _ hv8_s), hcs.d9_eq.trans (congrArg _ hv9_s),
             hcs.d10_eq.trans (congrArg _ hv10_s), hcs.d11_eq.trans (congrArg _ hv11_s),
             hcs.d12_eq.trans (congrArg _ hv12_s), hcs.d13_eq.trans (congrArg _ hv13_s),
             hcs.d14_eq.trans (congrArg _ hv14_s), hcs.d15_eq.trans (congrArg _ hv15_s)⟩
          exact Reaches.mono_pre (by sep_perm) hcn

/-! ## 4. Prefix Projection & Generic Template Theorem -/

private theorem splitChar_prefix_entails {atom : CodeAtom} {pl : LinkPlacement}
    {memchrTarget bcmpTarget : TargetRef}
    (hok : SplitCharTemplateAtomOk atom memchrTarget bcmpTarget)
    (hw_mc : pl.isUndefWeakTarget memchrTarget = false)
    (hw_bc : pl.isUndefWeakTarget bcmpTarget = false) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded splitCharCanonAtom
        (splitCharTplPlacement pl atom.id memchrTarget bcmpTarget) := by
  let rMc : RelocSite := { offset := 0xb4, kind := .call26, target := memchrTarget, addend := 0 }
  let rBc : RelocSite := { offset := 0x110, kind := .call26, target := bcmpTarget, addend := 0 }
  let realSub : CodeAtom :=
    { id := atom.id, align := 4, bytes := splitCharTemplatePrefixBytes, relocs := [rMc, rBc] }
  have hprefix_len : splitCharTemplatePrefixBytes.length = 0x170 := by
    have hflat : ∀ ws : List (BitVec 32), (ws.flatMap Arm64.leBytes32).length = 4 * ws.length := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        change (Arm64.leBytes32 w ++ rest.flatMap Arm64.leBytes32).length = 4 * (rest.length + 1)
        rw [List.length_append, ih]; change 4 + 4 * rest.length = 4 * (rest.length + 1); omega
    unfold splitCharTemplatePrefixBytes
    rw [hflat]
    rfl
  have hmem_prefix : ∀ r ∈ atom.relocs, r.offset < 0x170 → r = rMc ∨ r = rBc := by
    intro r hr hlt
    have hf : r ∈ atom.relocs.filter (fun r => decide (r.offset < 0x170)) :=
      List.mem_filter.mpr ⟨hr, decide_eq_true hlt⟩
    rw [hok.prefix_relocs_eq] at hf
    simpa [rMc, rBc] using hf
  have hrel_16c : relocSiteAt atom.relocs 0x16c = none := by
    cases h : relocSiteAt atom.relocs 0x16c with
    | none => rfl
    | some r =>
      have hmem := List.mem_of_find?_eq_some h
      have hoff : r.offset = 0x16c := by
        have hp := List.find?_some h
        simpa using hp
      rcases hmem_prefix r hmem (by omega) with rfl | rfl <;> simp [rMc, rBc] at hoff
  have hnot2_170 : isRelaxableSecondWord atom 0x170 = false := by
    have hnr := not_inRelaxablePair_of_noReloc hrel_16c
    unfold isRelaxableSecondWord
    simp [show (0x170 : Nat) - 4 = 0x16c by omega, hnr.1, hnr.2.1, hnr.2.2.1]
  have hrel_mc_atom : relocSiteAt atom.relocs 0xb4 = some rMc := by
    have hrm : rMc ∈ atom.relocs := by
      have hf : rMc ∈ atom.relocs.filter (fun r => decide (r.offset < 0x170)) := by
        rw [hok.prefix_relocs_eq]; simp [rMc]
      exact (List.mem_filter.mp hf).1
    cases h : relocSiteAt atom.relocs 0xb4 with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h rMc hrm
      simp [rMc] at hnone
    | some r =>
      have hmem := List.mem_of_find?_eq_some h
      have hoff : r.offset = 0xb4 := by simpa using List.find?_some h
      rcases hmem_prefix r hmem (by omega) with rfl | rfl
      · rfl
      · simp [rBc] at hoff
  have hrel_bc_atom : relocSiteAt atom.relocs 0x110 = some rBc := by
    have hrb : rBc ∈ atom.relocs := by
      have hf : rBc ∈ atom.relocs.filter (fun r => decide (r.offset < 0x170)) := by
        rw [hok.prefix_relocs_eq]; simp [rBc]
      exact (List.mem_filter.mp hf).1
    cases h : relocSiteAt atom.relocs 0x110 with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h rBc hrb
      simp [rBc] at hnone
    | some r =>
      have hmem := List.mem_of_find?_eq_some h
      have hoff : r.offset = 0x110 := by simpa using List.find?_some h
      rcases hmem_prefix r hmem (by omega) with rfl | rfl
      · simp [rMc] at hoff
      · rfl
  have hsub_valid : validSlicedSubAtom atom realSub 0 0x170 = true := by
    unfold validSlicedSubAtom validCodeSubrange
    have hrb_sub : realSub.rangeBytes 0 0x170 = splitCharTemplatePrefixBytes := by
      exact CodeAtom.rangeBytes_of_presliced realSub (by omega) hprefix_len
    rw [hrb_sub, hnot2_170]
    have hnot2_0 : isRelaxableSecondWord atom 0 = false := rfl
    rw [hnot2_0, hok.align_eq, hok.len_eq]
    have hbytes_eq : (atom.bytes.drop 0).take (0x170 - 0) = splitCharTemplatePrefixBytes := by
      simpa using hok.prefix_bytes_eq
    rw [hbytes_eq]
    have hall1 : atom.relocs.all (fun r =>
        decide (r.offset < 0 ∨ 0x170 ≤ r.offset) || relocSiteAt realSub.relocs r.offset == some r) = true := by
      rw [List.all_eq_true]; intro r hr
      by_cases hlt : r.offset < 0x170
      · rcases hmem_prefix r hr hlt with rfl | rfl <;>
          simp [realSub, relocSiteAt, rMc, rBc]
      · simp [show 0x170 ≤ r.offset by omega]
    have hall2 : realSub.relocs.all (fun r =>
        decide (r.offset < 0 ∨ 0x170 ≤ r.offset) || relocSiteAt atom.relocs r.offset == some r) = true := by
      simp [realSub, hrel_mc_atom, hrel_bc_atom, rMc, rBc]
    rw [hall1, hall2]
    simp [realSub]
  have h1 : CodeAtomLoaded atom pl ⊢ CodeAtomRangeLoaded realSub pl 0 0x170 :=
    CodeAtomLoaded.sliceRangeLoaded hsub_valid
  have h2 : CodeAtomRangeLoaded realSub pl 0 0x170 ⊢ CodeAtomLoaded realSub pl :=
    CodeAtomRangeLoaded.zero_to_full hprefix_len.symm (by rw [hprefix_len]) (by simp [realSub, rMc, rBc, hprefix_len])
  let pl' := splitCharTplPlacement pl atom.id memchrTarget bcmpTarget
  have h3 : CodeAtomLoaded realSub pl ⊢ CodeAtomLoaded splitCharCanonAtom pl' := by
    refine CodeAtomLoaded.transport (real := realSub) (canon := splitCharCanonAtom)
      (pl₁ := pl) (pl₂ := pl') (by simp [realSub, splitCharCanonAtom]) rfl
      (by simp [realSub, splitCharCanonAtom, pl', splitCharTplPlacement])
      ?_ (by simp [realSub, splitCharCanonAtom, relocPairTargetsAgree, isRelaxPairHead, rMc, rBc])
    refine ListForall₂.cons ?_ (ListForall₂.cons ?_ ListForall₂.nil)
    · refine ⟨rfl, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
      · simp [rMc, pl', splitCharTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · exact hw_mc
      · simp [rMc, realSub, splitCharCanonAtom, pl', splitCharTplPlacement]
    · refine ⟨rfl, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
      · simp [rBc, pl', splitCharTplPlacement, LinkPlacement.resolveTarget,
          LinkPlacement.targetBase, splitCharBcmpSym, splitCharMemchrSym]
      · exact hw_bc
      · simp [rBc, realSub, splitCharCanonAtom, pl', splitCharTplPlacement]
  exact Entails.trans (Entails.trans h1 h2) h3

/-- Generic placement-polymorphic theorem for ANY crate's 98-instruction (`392 B`)
    `<core::str::iter::SplitInternal<char>>::next` atom matching `SplitCharTemplateAtomOk`,
    for any 1-byte ASCII delimiter `delim` (`delim.toNat < 128`) and `allowTrailingEmpty : Bool`. -/
theorem split_char_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (memchrTarget bcmpTarget : TargetRef)
    (hok : SplitCharTemplateAtomOk atom memchrTarget bcmpTarget)
    (dqHay : Dfrac) (iterPtr hayPtr : BitVec 64) (hay : List (BitVec 8))
    (delim : BitVec 8) (allowTrailingEmpty : Bool) (start : Nat) (finished : Bool)
    (bcmpStack : Nat)
    (hven_memchr : pl.veneerAt atom.id 0xb4 = none)
    (hven_bcmp : pl.veneerAt atom.id 0x110 = none)
    (hw_mc : pl.isUndefWeakTarget memchrTarget = false := by rfl)
    (hw_bc : pl.isUndefWeakTarget bcmpTarget = false := by rfl)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemchr : ∀ (p : BitVec 64) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.resolveTarget memchrTarget 0) ctx (memchrAlignedSpec p dqHay bs))
    (hbcmp : AbiCallOk onExit (pl.resolveTarget bcmpTarget 0) ctx
      (bcmpSpec dqHay .full [delim] [delim] bcmpStack)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (splitCharNextSpec dqHay iterPtr hayPtr hay delim allowTrailingEmpty start finished bcmpStack) := by
  let pl' := splitCharTplPlacement pl atom.id memchrTarget bcmpTarget
  have hcode' : ctx ⊢ CodeAtomLoaded splitCharCanonAtom pl' :=
    Entails.trans hcode (splitChar_prefix_entails hok hw_mc hw_bc)
  have haddr : pl'.atomAddr splitCharCanonAtom.id = pl.atomAddr atom.id := by
    simp [pl', splitCharTplPlacement, splitCharCanonAtom]
  have hmc_addr : pl'.symAddr splitCharMemchrSym = pl.resolveTarget memchrTarget 0 := by
    simp [pl', splitCharTplPlacement]
  have hbc_addr : pl'.symAddr splitCharBcmpSym = pl.resolveTarget bcmpTarget 0 := by
    simp [pl', splitCharTplPlacement, splitCharBcmpSym, splitCharMemchrSym]
  have hv_mc' : pl'.veneerAt splitCharCanonAtom.id 0xb4 = none := by
    simpa [pl', splitCharTplPlacement, splitCharCanonAtom] using hven_memchr
  have hv_bc' : pl'.veneerAt splitCharCanonAtom.id 0x110 = none := by
    simpa [pl', splitCharTplPlacement, splitCharCanonAtom] using hven_bcmp
  rw [← haddr]
  exact split_char_canon_ok dqHay iterPtr hayPtr hay delim allowTrailingEmpty start finished
    bcmpStack hv_mc' hv_bc' hcode'
    (fun p bs => hmc_addr ▸ hmemchr p bs)
    (hbc_addr ▸ hbcmp)

end VerifiedLibraries.RustStd

end
