/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.MemchrAlignedV4

/-!
# `core::slice::memchr::memchr_aligned` Proof (`VerifiedLibraries.RustStd.Proofs.Fmt.MemchrAligned`)

ProofLib V4 verification of `rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom`
(`@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned"]`) across all three phases:
1. Unaligned prefix byte-by-byte forward scan (blocks 2–5),
2. 16-byte SWAR Mycroft forward scan (blocks 6–9, backed by `Pure.swar16_forward_no_match`),
3. Remaining tail byte-by-byte forward scan (blocks 10–15),
proving exact functional equivalence with `Pure.findFirstByte bs (rb.x0.truncate 8)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Pure postcondition encoding Rust's `Option<usize>` return in `(x0, x1)`:
    `(1, idx)` for `some idx` and `x0 = 0` for `none`. -/
@[expose] def memchrOptionPost (res : Option Nat) (rb' : MachineRegs) : Prop :=
  Option.casesOn res (rb'.x0 = 0#64) (fun idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx)

/-- ABI contract for `core::slice::memchr::memchr_aligned(needle: u8, text: &[u8]) -> Option<usize>`.
    Requires `16 ≤ bs.length` (the `2 * size_of::<usize>()` slice-length precondition of
    `memchr_aligned`). Returns `(x0 = 1, x1 = idx)` when `Pure.findFirstByte bs needle = some idx`
    and `x0 = 0` when `none`, preserving `ptsTo ptr dq bs` with zero stack usage. -/
@[expose] def memchrAlignedSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun rb rb' =>
    ⌜memchrOptionPost (Pure.findFirstByte bs (rb.x0.truncate 8)) rb'⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memchrAlignedSpec

/-! ## Pure BitVec & Slice Read Helpers -/

private theorem readSlice1_eq_singleton {bs : List (BitVec 8)} {idx : Nat} (h : idx < bs.length) :
    AtomSep.Pure.readSlice bs idx 1 = [bs[idx]'h] := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i = 0 := by simp at h2; omega
    subst hi; simp

private theorem readSlice8_eq_leBytes64 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) := by
  unfold AtomSep.Pure.readSlice
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) h).symm

private theorem needle_mask_eq (x : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.setWidth 32 x &&& 0xff#32) = (x.truncate 8).zeroExtend 64 := by
  have hmask : ∀ j : Fin 32, (0xff#32 : BitVec 32).getLsbD j.val = decide (j.val < 8) := by
    decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · have hm := hmask ⟨i, h32⟩
    simp only [h32, decide_true, Bool.true_and, hm]
    by_cases h8 : i < 8 <;> simp [h8]
  · simp [h32, show ¬(i < 8) by omega]

private theorem zext32_of_zext64_8 (b : BitVec 8) :
    BitVec.setWidth 32 (b.zeroExtend 64) = b.zeroExtend 32 :=
  BitVec.setWidth_setWidth_of_le b (by decide)

private theorem zeroExtend32_eq_iff_8 {a b : BitVec 8} :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  cases h : (a == b)
  · have hne : a ≠ b := beq_eq_false_iff_ne.mp h
    exact beq_eq_false_iff_ne.mpr fun heq => hne (by
      have := congrArg (BitVec.truncate 8) heq
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using this)
  · rw [beq_iff_eq.mp h]; simp

private theorem bv64_ofNat_add {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp]
  omega

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hbv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, hp]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hbv]; simp only [BitVec.toNat_ofNat, hp]; omega

private theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false]
    exact beq_eq_false_iff_ne.mpr fun heq => h (by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this)

private theorem bv64_ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem swar_insertBits_const {sym : ProofLib.V4.SymId → BitVec 64}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {tp : BitVec 64} :
    ProofLib.V4.evalCorePureOp sym ab tp
      (.insertBits .w64 0 16) [.int .w64 0x0101010101010101#64, .int .w64 0x100#64] =
      .int .w64 0x0101010101010100#64 := rfl

/-! ## ProofLib V4 Block-Level WP Proofs -/

section V4Proof

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

private def memchrEnvCtx : Arm64EnvCtx where
  symAddr _ := 0#64
  calls _ _ _ := False
  callsInd _ _ _ := False

private def memchrV4Spec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 2
  pre args :=
    match args with
    | [.int .w64 _, .int .w64 a1, .int .w64 a2] =>
        ⌜a1 = ptr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
        ptsTo ptr dq bs
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 a0, _, _], [.int .w64 r0, .int .w64 r1] =>
        ⌜Option.casesOn (Pure.findFirstByte bs (a0.truncate 8))
          (r0 = 0#64) (fun idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx)⌝ ∗
        ptsTo ptr dq bs
    | _, _ => ⌜False⌝

private def memchrPost (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (needle : BitVec 8) (rets : List Val) : SepProp :=
  |==> (emp ∗
    match rets with
    | [.int .w64 r0, .int .w64 r1] =>
        ⌜Option.casesOn (Pure.findFirstByte bs needle)
          (r0 = 0#64) (fun idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx)⌝ ∗
        ptsTo ptr dq bs
    | _ => ⌜False⌝)

private abbrev memchrWp (onExit : ProcessOutcome → Prop) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (needle : BitVec 8) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased memchrEnvCtx { tlsBase := tp } memchrAligned_l2 ab
    (memchrPost ptr dq bs needle) (memchrPost ptr dq bs needle)
    (fun out _ => onExit out) bid args

private theorem memchr_blk15 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} {r0 r1 : BitVec 64}
    (hpost : Option.casesOn (Pure.findFirstByte bs needle)
      (r0 = 0#64) (fun idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx)) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 15 [.int .w64 r0, .int .w64 r1] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [BitVec.zero_or]
  dsimp only [memchrPost]
  rw [emp_sepConj]
  exact Entails.trans (pure_sepConj_intro_left hpost (Entails.refl _)) (bupd_intro (P := _))

private theorem memchr_blk14 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} {cur : BitVec 64}
    (hnone : Pure.findFirstByte bs needle = none) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 14 [.int .w64 cur] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  exact memchr_blk15 (by rw [hnone])

private theorem memchr_blk12 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) :
    ∀ (rem cur : Nat), 1 ≤ rem → cur + rem = bs.length →
      Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur →
      ptsTo ptr dq bs ⊢
        memchrWp onExit tp ab ptr dq bs needle 12
          [.int .w64 1#64, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64)] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hptr_bnd
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro cur _ hsum hfind
    have hcur_lt : cur < bs.length := by omega
    rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := cur) rfl hNw hWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      (by change cur + 1 ≤ bs.length; omega) ?_
    have hLb : st.readSlice ⟨0, cur, MemW.w8.bytes⟩ = [bs[cur]'hcur_lt] :=
      readSlice1_eq_singleton (bs := bs) (idx := cur) hcur_lt
    rw [loadVal_w8_eq hLb, sepConj_emp, memStateSingleImmut_interp_eq]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hcond : ((bs[cur]'hcur_lt).zeroExtend 32 == BitVec.setWidth 32 (needle.zeroExtend 64)) =
        (bs[cur]'hcur_lt == needle) := by
      rw [zext32_of_zext64_8, zeroExtend32_eq_iff_8]
    cases heq : (bs[cur]'hcur_lt == needle)
    · -- Mismatch: block 13
      have hne : bs[cur]'hcur_lt ≠ needle := beq_eq_false_iff_ne.mp heq
      have hfind' : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle (cur + 1) := by
        rw [hfind, Pure.findFirstByteFrom_step_ne hcur_lt hne]
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, heq]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hadd : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) :=
        bv64_ofNat_add (by omega)
      have hcond2 : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 cur + 1#64) =
          !decide (bs.length = cur + 1) := by
        rw [hadd, bne, bv64_ofNat_eq_iff hlen64 (by omega)]
      by_cases hend : bs.length = cur + 1
      · have hnone : Pure.findFirstByte bs needle = none := by
          rw [hfind', Pure.findFirstByteFrom_ge (by omega)]
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [hcond2, hend]; simp) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        exact memchr_blk14 hnone
      · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [hcond2]; simp [hend]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [hadd]
        exact ih (cur + 1) (by omega) (by omega) hfind'
    · -- Match: block 15
      have hmatch : bs[cur]'hcur_lt = needle := beq_iff_eq.mp heq
      have hres : Pure.findFirstByte bs needle = some cur := by
        rw [hfind, Pure.findFirstByteFrom_step_eq hcur_lt hmatch]
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, heq]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact memchr_blk15 (by rw [hres]; exact ⟨rfl, rfl⟩)

private theorem memchr_blk10 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64)
    (cur : Nat) (hcur : cur ≤ bs.length)
    (hfind : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 10
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64)] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  have hcond : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 cur) = decide (bs.length = cur) :=
    bv64_ofNat_eq_iff hlen64 (by omega)
  by_cases heq : bs.length = cur
  · have hnone : Pure.findFirstByte bs needle = none := by
      rw [hfind, Pure.findFirstByteFrom_ge (by omega)]
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        rw [hcond, heq]; simp) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    exact memchr_blk14 hnone
  · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
        rw [hcond]; simp [heq]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    exact memchr_blk12 hptr_bnd hlen64 (bs.length - cur) cur (by omega) (by omega) hfind

private theorem swarPairTest_eq_bics (a b : BitVec 64) :
    0x8080808080808080#64 &&&
      ~~~(((0x0101010101010100#64 - a) ||| a) &&& ((0x0101010101010100#64 - b) ||| b)) =
      Pure.swarPairTest a b := by
  unfold Pure.swarPairTest Pure.swarMask
  rfl

private theorem blk8_swar_branch {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {P : SepProp}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (ptr len cur needle64 lim sp c100 hi80 w0 w1 : BitVec 64)
    (hTrue :
      (hi80 &&& ~~~(((c100 - (w0 ^^^ sp)) ||| (w0 ^^^ sp)) &&&
        ((c100 - (w1 ^^^ sp)) ||| (w1 ^^^ sp))) != 0#64) = true →
      P ⊢ jump 10 [.int .w64 ptr, .int .w64 len, .int .w64 cur, .int .w64 needle64])
    (hFalse :
      (hi80 &&& ~~~(((c100 - (w0 ^^^ sp)) ||| (w0 ^^^ sp)) &&&
        ((c100 - (w1 ^^^ sp)) ||| (w1 ^^^ sp))) != 0#64) = false →
      P ⊢ jump 9 [.int .w64 ptr, .int .w64 len, .int .w64 cur, .int .w64 needle64,
        .int .w64 lim, .int .w64 sp, .int .w64 c100, .int .w64 hi80]) :
    P ⊢ wpOps arm64V4Arch .erased memchrEnvCtx { tlsBase := tp } ab (fun out _ => onExit out)
      [.pure (.bin .xor .w64) [3, 7], .pure (.bin .xor .w64) [1, 8],
       .pure (.bin .sub .w64) [8, 1], .pure (.bin .sub .w64) [9, 1],
       .pure (.bin .or .w64) [1, 3], .pure (.bin .or .w64) [1, 3],
       .pure (.bin .and .w64) [1, 0], .pure (.un .not .w64) [0],
       .pure (.bin .and .w64) [13, 0], .pure (.const .w64 0#64) [],
       .pure (.cmp .ne .w64) [1, 0]]
      [.int .w64 w1, .int .w64 ((ptr + cur) + 8#64), .int .w64 8#64, .int .w64 w0,
       .int .w64 (ptr + cur), .int .w64 hi80, .int .w64 c100, .int .w64 sp,
       .int .w64 lim, .int .w64 needle64, .int .w64 cur, .int .w64 len, .int .w64 ptr]
      (fun env => wpTerm arm64V4Arch .erased memchrEnvCtx 8 jump post tailPost
        (.condBr 0 10 [23, 22, 21, 20] 9 [23, 22, 21, 20, 19, 18, 17, 16]) env) := by
  let t0 := w0 ^^^ sp
  let t1 := w1 ^^^ sp
  let s0 := c100 - t0
  let s1 := c100 - t1
  let m0 := s0 ||| t0
  let m1 := s1 ||| t1
  let m := m0 &&& m1
  let nm := ~~~m
  let res := hi80 &&& nm
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 t0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 t1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 s0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 s1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 m0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 m1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 m) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 nm) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 res) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .bool (res != 0#64)) rfl ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_split_erased (A := arm64V4Arch)
    (fun ht => hTrue ht) (fun hf => hFalse hf)

private theorem memchr_blk8_step {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64)
    (cur : Nat) (hcur16 : cur + 16 ≤ bs.length)
    (hfind : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur)
    (hCont : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle (cur + 16) →
      ptsTo ptr dq bs ⊢
        memchrWp onExit tp ab ptr dq bs needle 9
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 (bs.length - 16)),
           .int .w64 (Pure.repeatByte64 needle),
           .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64]) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 8
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 (bs.length - 16)),
         .int .w64 (Pure.repeatByte64 needle),
         .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hptr_bnd
  rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
  wp_erased_enter; wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := cur) rfl hNw hWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
    (by change cur + 8 ≤ bs.length; omega) ?_
  have hLw0 : st.readSlice ⟨0, cur, MemW.w64.bytes⟩ = leBytes64 (word64OfBytesLE bs cur) :=
    readSlice8_eq_leBytes64 (bs := bs) (off := cur) (by omega)
  rw [loadVal_w64_eq hLw0]
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := cur + 8) rfl hNw hWs
    (by
      simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
      rw [BitVec.add_assoc, bv64_ofNat_add (by omega)])
    (by change cur + 8 + 8 ≤ bs.length; omega) ?_
  have hLw1 : st.readSlice ⟨0, cur + 8, MemW.w64.bytes⟩ = leBytes64 (word64OfBytesLE bs (cur + 8)) :=
    readSlice8_eq_leBytes64 (bs := bs) (off := cur + 8) (by omega)
  rw [loadVal_w64_eq hLw1, sepConj_emp, memStateSingleImmut_interp_eq]
  refine blk8_swar_branch ptr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 cur)
    (needle.zeroExtend 64) (BitVec.ofNat 64 (bs.length - 16))
    (Pure.repeatByte64 needle) 0x0101010101010100#64 0x8080808080808080#64
    (word64OfBytesLE bs cur) (word64OfBytesLE bs (cur + 8))
    (fun _ => memchr_blk10 hptr_bnd hlen64 cur (by omega) hfind)
    (fun hfalse => by
      rw [swarPairTest_eq_bics] at hfalse
      have hzero : Pure.swarPairTest (word64OfBytesLE bs cur ^^^ Pure.repeatByte64 needle)
          (word64OfBytesLE bs (cur + 8) ^^^ Pure.repeatByte64 needle) = 0#64 := by
        simpa [bne] using hfalse
      have hfind' : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle (cur + 16) := by
        rw [hfind, Pure.swar16_forward_no_match hcur16 hzero]
      exact hCont hfind')

private theorem memchr_blk8 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64) :
    ∀ (q cur : Nat), cur + 16 ≤ bs.length → (bs.length - 16 - cur) / 16 = q →
      Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur →
      ptsTo ptr dq bs ⊢
        memchrWp onExit tp ab ptr dq bs needle 8
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 (bs.length - 16)),
           .int .w64 (Pure.repeatByte64 needle),
           .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64] := by
  intro q
  induction q with
  | zero =>
    intro cur hcur16 hq hfind
    refine memchr_blk8_step hptr_bnd hlen64 cur hcur16 hfind fun hfind' => ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hadd16 : BitVec.ofNat 64 cur + 16#64 = BitVec.ofNat 64 (cur + 16) :=
      bv64_ofNat_add (by omega)
    have hcond9 : BitVec.ule (BitVec.ofNat 64 cur + 16#64) (BitVec.ofNat 64 (bs.length - 16)) = false := by
      rw [hadd16, BitVec.ule_eq_decide, decide_eq_false_iff_not, ← BitVec.le_def, bv64_ofNat_le_iff (by omega) (by omega)]; omega
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond9]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hadd16]
    exact memchr_blk10 hptr_bnd hlen64 (cur + 16) hcur16 hfind'
  | succ q' ih =>
    intro cur hcur16 hq hfind
    refine memchr_blk8_step hptr_bnd hlen64 cur hcur16 hfind fun hfind' => ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hadd16 : BitVec.ofNat 64 cur + 16#64 = BitVec.ofNat 64 (cur + 16) :=
      bv64_ofNat_add (by omega)
    have hcond9 : BitVec.ule (BitVec.ofNat 64 cur + 16#64) (BitVec.ofNat 64 (bs.length - 16)) = true := by
      rw [hadd16, BitVec.ule_eq_decide, decide_eq_true_iff, ← BitVec.le_def, bv64_ofNat_le_iff (by omega) (by omega)]; omega
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond9]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hadd16]
    exact ih (cur + 16) (by omega) (by omega) hfind'

private theorem memchr_blk7 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (cur : Nat) (hcur16 : cur + 16 ≤ bs.length)
    (hfind : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 7
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (needle.zeroExtend 64), .int .w64 (BitVec.ofNat 64 cur),
         .int .w64 (BitVec.ofNat 64 (bs.length - 16))] := by
  wp_erased_enter
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010101#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010101#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x8080808080808080#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (Pure.repeatByte64 needle)) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x100#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010100#64) swar_insertBits_const ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (0#64 ||| BitVec.ofNat 64 cur)) rfl ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [BitVec.zero_or]
  exact memchr_blk8 hptr_bnd h16 hlen64 ((bs.length - 16 - cur) / 16) cur hcur16 rfl hfind

private theorem memchr_blk6 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (cur : Nat) (hcur : cur ≤ bs.length)
    (hfind : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur) :
    ptsTo ptr dq bs ⊢
      memchrWp onExit tp ab ptr dq bs needle 6
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (needle.zeroExtend 64), .int .w64 (BitVec.ofNat 64 cur)] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  have hsub16 : BitVec.ofNat 64 bs.length - 16#64 = BitVec.ofNat 64 (bs.length - 16) :=
    bv64_ofNat_sub h16 hlen64
  have hcond : BitVec.ult (BitVec.ofNat 64 bs.length - 16#64) (BitVec.ofNat 64 cur) =
      decide (bs.length - 16 < cur) := by
    rw [hsub16, BitVec.ult_eq_decide, decide_eq_decide, ← BitVec.lt_def]
    exact bv64_ofNat_lt_iff (by omega) (by omega)
  by_cases hgt : bs.length - 16 < cur
  · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, hgt, decide_true]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [BitVec.zero_or]
    exact memchr_blk10 hptr_bnd hlen64 cur hcur hfind
  · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, hgt, decide_false]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [hsub16]
    exact memchr_blk7 hptr_bnd h16 hlen64 cur (by omega) hfind

private theorem memchr_blk4 {onExit : ProcessOutcome → Prop} {tp : BitVec 64}
    {ab : AllocaId → BitVec 64} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (off : Nat) (hoff : off < 8) :
    ∀ (rem cur : Nat), 1 ≤ rem → cur + rem = off →
      Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle cur →
      ptsTo ptr dq bs ⊢
        memchrWp onExit tp ab ptr dq bs needle 4
          [.int .w64 1#64, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 cur), .int .w64 (needle.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 off)] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hptr_bnd
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro cur _ hsum hfind
    have hcur_lt : cur < bs.length := by omega
    rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := cur) rfl hNw hWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      (by change cur + 1 ≤ bs.length; omega) ?_
    have hLb : st.readSlice ⟨0, cur, MemW.w8.bytes⟩ = [bs[cur]'hcur_lt] :=
      readSlice1_eq_singleton (bs := bs) (idx := cur) hcur_lt
    rw [loadVal_w8_eq hLb, sepConj_emp, memStateSingleImmut_interp_eq]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hcond : ((bs[cur]'hcur_lt).zeroExtend 32 == BitVec.setWidth 32 (needle.zeroExtend 64)) =
        (bs[cur]'hcur_lt == needle) := by
      rw [zext32_of_zext64_8, zeroExtend32_eq_iff_8]
    cases heq : (bs[cur]'hcur_lt == needle)
    · have hne : bs[cur]'hcur_lt ≠ needle := beq_eq_false_iff_ne.mp heq
      have hfind' : Pure.findFirstByte bs needle = Pure.findFirstByteFrom bs needle (cur + 1) := by
        rw [hfind, Pure.findFirstByteFrom_step_ne hcur_lt hne]
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, heq]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hadd : BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) :=
        bv64_ofNat_add (by omega)
      have hcond2 : (BitVec.ofNat 64 off != BitVec.ofNat 64 cur + 1#64) =
          !decide (off = cur + 1) := by
        rw [hadd, bne, bv64_ofNat_eq_iff (by omega) (by omega)]
      by_cases hend : off = cur + 1
      · refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [hcond2, hend]; simp) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [hend]
        exact memchr_blk6 hptr_bnd h16 hlen64 (cur + 1) (by omega) hfind'
      · refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            rw [hcond2]; simp [hend]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [hadd]
        exact ih (cur + 1) (by omega) (by omega) hfind'
    · have hmatch : bs[cur]'hcur_lt = needle := beq_iff_eq.mp heq
      have hres : Pure.findFirstByte bs needle = some cur := by
        rw [hfind, Pure.findFirstByteFrom_step_eq hcur_lt hmatch]
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hcond, heq]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact memchr_blk15 (by rw [hres]; exact ⟨rfl, rfl⟩)

end V4Proof

/-! ## Top-Level Entry & Exported `@[fn_spec]` -/

/-- `rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom` satisfies `memchrAlignedSpec`. -/
theorem memchr_aligned_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom pl)
      (memchrAlignedSpec ptr dq bs) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  haveI : ∀ args, SepNoTpidr ((memchrV4Spec ptr dq bs).pre args) := fun args => by
    dsimp only [memchrV4Spec]; split <;> exact inferInstance
  haveI : ∀ args rets, SepNoTpidr ((memchrV4Spec ptr dq bs).post args rets) := fun args rets => by
    dsimp only [memchrV4Spec]; split <;> exact inferInstance
  refine abiCallOk_of_v4_tpidr (envCtx := memchrEnvCtx) (cc := cc3_2) (stackNeed := 0)
    (fn := memchrAligned_l2) (v4Spec := memchrV4Spec ptr dq bs) (Nat.le_refl _)
    (fun rb => by
      change (⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
          16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo ptr dq bs) ⊢
        (⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
          16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗ ptsTo ptr dq bs)
      exact Entails.refl _)
    (fun rb rb' => by
      change (⌜Option.casesOn (Pure.findFirstByte bs (rb.x0.truncate 8))
          (rb'.x0 = 0#64) (fun idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx)⌝ ∗ ptsTo ptr dq bs) ⊢
        (⌜memchrOptionPost (Pure.findFirstByte bs (rb.x0.truncate 8)) rb'⌝ ∗ ptsTo ptr dq bs)
      exact Entails.refl _)
    (memchrAligned_lower_l2 pl _ memchrEnvCtx (Entails.refl _)) ?_
  intro tp args ab
  have halloc : allocaRes memchrAligned_l2.allocas ab = emp := rfl
  have hentry : memchrAligned_l2.entry = 0 := rfl
  dsimp only [wpFnTerm]
  rw [halloc, hentry, sepConj_emp]
  dsimp only [memchrV4Spec]
  split
  · rename_i a0 a1 a2
    refine pure_sepConj_elim_left fun ⟨hx1, hx2, h16, hptr_bnd, hlen64⟩ => ?_
    rw [hx1, hx2]
    let needle : BitVec 8 := a0.truncate 8
    have hpost_eq : (fun rets => |==> (emp ∗
        (memchrV4Spec ptr dq bs).post
          [.int .w64 a0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets)) =
        memchrPost ptr dq bs needle := by
      funext rets
      dsimp only [memchrV4Spec, memchrPost]
      cases rets with
      | nil => rfl
      | cons r0 rest =>
        cases rest with
        | nil => simp
        | cons r1 rest2 =>
          cases rest2 with
          | cons _ _ => simp
          | nil =>
            cases r0 with
            | int w0 v0 =>
              cases w0 <;> (cases r1 with | int w1 v1 => cases w1 <;> simp [needle] | _ => simp)
            | _ => simp
    change ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased memchrEnvCtx { tlsBase := tp } memchrAligned_l2 ab
        (fun rets => |==> (emp ∗
          (memchrV4Spec ptr dq bs).post
            [.int .w64 a0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
        (fun rets => |==> (emp ∗
          (memchrV4Spec ptr dq bs).post
            [.int .w64 a0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
        (fun out _ => onExit out) 0
        [.int .w64 a0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)]
    rw [hpost_eq]
    have hno_wrap7 : ptr.toNat + 7 < 2 ^ 64 := by omega
    let off : Nat := (8 - ptr.toNat % 8) % 8
    have hoff_lt : off < 8 := by dsimp [off]; omega
    have hoff_bv : ((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr = BitVec.ofNat 64 off := by
      apply BitVec.eq_of_toNat_eq
      rw [Pure.alignUp8_sub_toNat hno_wrap7, BitVec.toNat_ofNat]
      have hmod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by change off < 18446744073709551616; omega)
      exact hmod.symm
    -- Block 0: compute alignment offset & masked needle
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    let al := (ptr + 7#64) &&& 0xfffffffffffffff8#64
    have hn64 : BitVec.zeroExtend 64 (BitVec.setWidth 32 a0 &&& 0xff#32) = needle.zeroExtend 64 :=
      needle_mask_eq a0
    cases hne_al : (al != ptr)
    · -- Already 8-byte aligned: Block 1 → Block 7 (SWAR entry)
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hn64]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      have hsub16 : BitVec.ofNat 64 bs.length - 16#64 = BitVec.ofNat 64 (bs.length - 16) :=
        bv64_ofNat_sub h16 hlen64
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hsub16]
      exact memchr_blk7 hptr_bnd h16 hlen64 0 h16 rfl
    · -- Unaligned prefix (`off ∈ [1, 7]`)
      have hal_ne : al ≠ ptr := bne_iff_ne.mp hne_al
      have hoff_pos : 1 ≤ off := by
        have hne0 : off ≠ 0 := by
          intro h0
          apply hal_ne
          have hsub0 : al - ptr = 0#64 := by rw [hoff_bv, h0]
          have := congrArg (· + ptr) hsub0
          simpa [BitVec.sub_add_cancel] using this
        omega
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hn64, hoff_bv]
      -- Block 2: limit = min(len, off) = off; len ≠ 0
      have hlt_false : BitVec.ult (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 off) = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, ← BitVec.lt_def, bv64_ofNat_lt_iff hlen64 (by omega)]; omega
      have hlen_nz : (BitVec.ofNat 64 bs.length == 0#64) = false := by
        have h := bv64_ofNat_eq_iff hlen64 (by decide : 0 < 2 ^ 64)
        simpa [show bs.length ≠ 0 by omega] using h
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hlen_nz]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hlt_false, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      -- Block 3 → Block 4 (prefix loop)
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact memchr_blk4 hptr_bnd h16 hlen64 off hoff_lt off 0 hoff_pos (by omega) rfl
  · exact pure_elim False.elim

#derive_fn_specs sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned"
  from memchr_aligned_atom_ok as memchr_aligned_sym_ok

end VerifiedLibraries.RustStd

end
