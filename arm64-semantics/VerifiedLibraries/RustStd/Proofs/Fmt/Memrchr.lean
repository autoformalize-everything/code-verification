/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.MemrchrV4

/-!
# `core::slice::memchr::memrchr` Proof (`VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr`)

Verifies `rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom`
(`@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"]`) via ProofLib V4 across all
three phases:
1. Unaligned suffix byte-by-byte reverse scan (blocks 4–6),
2. 16-byte SWAR Mycroft reverse scan (blocks 7–9, backed by `Pure.swar16_no_match`),
3. Remaining prefix byte-by-byte reverse scan (blocks 10–15),
proving exact functional equivalence with `Pure.findLastByte bs (rb.x0.truncate 8)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-- ABI contract for `core::slice::memchr::memrchr(needle: u8, text: &[u8]) -> Option<usize>`.
    Returns `(x0 = 1, x1 = idx)` when `Pure.findLastByte bs (rb.x0.truncate 8) = some idx`
    and `x0 = 0` when `none`, preserving `ptsTo ptr dq bs`. -/
@[expose] def memrchrSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun rb rb' =>
    ⌜match Pure.findLastByte bs (rb.x0.truncate 8) with
      | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memrchrSpec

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

private theorem zeroExtend32_eq_iff_8 {a b : BitVec 8} :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.zeroExtend 32 ≠ b.zeroExtend 32 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] at ht
      exact ht
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem trunc32_zext64_8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = b.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem needle_mask_eq (x0 : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0)) &&& 0xff#32) =
      (x0.truncate 8).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  have h1 : x0.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = x0.toNat % 2 ^ 32 := by omega
  rw [h1]
  change ((x0.toNat % 2 ^ 32) &&& (2 ^ 8 - 1)) % 2 ^ 64 = (x0.toNat % 2 ^ 8) % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (x0.toNat % 2 ^ 32) % 2 ^ 8 = x0.toNat % 2 ^ 8 := by
    rw [show (2 ^ 32 : Nat) = 2 ^ 8 * 2 ^ 24 from by decide, Nat.mod_mul_right_mod]
  rw [h2]

private theorem bv64_sub_one_add_succ (ptr : BitVec 64) (m : Nat) :
    (ptr - 1#64) + BitVec.ofNat 64 (m + 1) = ptr + BitVec.ofNat 64 m := by
  have h1 : BitVec.ofNat 64 (m + 1) = 1#64 + BitVec.ofNat 64 m := by
    rw [Nat.add_comm m 1]
    exact BitVec.ofNat_add 1 m
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem bv64_ofNat_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  have hab : a - b < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]
  let M := 2 ^ 64
  change (M - b + a) % M = a - b
  have hsum : M - b + a = (a - b) + M * 1 := by omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]

private theorem bv64_ptr_len_sub (ptr : BitVec 64) {len k : Nat}
    (hle : k ≤ len) (_hlen : len < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 len) - BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (len - k) := by
  have hsplit : BitVec.ofNat 64 len = BitVec.ofNat 64 (len - k) + BitVec.ofNat 64 k := by
    conv => lhs; rw [show len = (len - k) + k by omega]
    exact BitVec.ofNat_add (len - k) k
  rw [hsplit, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem tail_mask_mod16 {len64 gap : BitVec 64} (hle : gap.toNat ≤ len64.toNat) :
    (BitVec.zeroExtend 64 (len64.truncate 32 - gap.truncate 32) &&& 15#64).toNat =
      (len64.toNat - gap.toNat) % 16 := by
  have ha : (len64.truncate 32).toNat = len64.toNat % 4294967296 :=
    BitVec.toNat_setWidth 32 len64
  have hb : (gap.truncate 32).toNat = gap.toNat % 4294967296 :=
    BitVec.toNat_setWidth 32 gap
  rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hlt32 : (len64.truncate 32 - gap.truncate 32).toNat < 2 ^ 64 := by
    have := (len64.truncate 32 - gap.truncate 32).isLt; omega
  rw [Nat.mod_eq_of_lt hlt32]
  change (len64.truncate 32 - gap.truncate 32).toNat &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4]
  rw [BitVec.toNat_sub, ha, hb]
  have hmod16 : ∀ X : Nat, (X % 4294967296) % 16 = X % 16 := by
    intro X
    have hmul : 4294967296 = 16 * 268435456 := rfl
    rw [hmul, Nat.mod_mul_right_mod]
  rw [hmod16]
  let A := len64.toNat
  let B := gap.toNat
  let rA := A % 4294967296
  let qA := A / 4294967296
  let rB := B % 4294967296
  let qB := B / 4294967296
  have hA : A = 4294967296 * qA + rA := (Nat.div_add_mod A 4294967296).symm
  have hB : B = 4294967296 * qB + rB := (Nat.div_add_mod B 4294967296).symm
  have hrB : rB < 4294967296 := Nat.mod_lt B (by decide)
  have heq : (4294967296 - rB + rA) + 16 * (268435456 * qA) =
      (A - B) + 16 * (268435456 * (qB + 1)) := by
    have h1 : 16 * (268435456 * qA) = 4294967296 * qA := by omega
    have h2 : 16 * (268435456 * (qB + 1)) = 4294967296 * qB + 4294967296 := by omega
    omega
  have hm := congrArg (· % 16) heq
  simpa [Nat.add_mul_mod_self_left] using hm

/-! ## Modular V4 Block WP Proofs (`memrchr_l2`) -/

private abbrev memrchrRetPost (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (needle : BitVec 8) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes memrchr_l2.allocas ab ∗
      ((∃ₛ r0 r1 : BitVec 64,
        ⌜rets = [.int .w64 r0, .int .w64 r1] ∧
          match Pure.findLastByte bs needle with
          | some idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx
          | none => r0 = 0#64⌝) ∗
       ptsTo ptr dq bs))

private theorem memrchr_post_found {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} {ab : AllocaId → BitVec 64} {idx : Nat}
    (hres : Pure.findLastByte bs needle = some idx) :
    ptsTo ptr dq bs ⊢ memrchrRetPost ptr dq bs needle ab [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx)] := by
  refine Entails.trans ?_ (bupd_intro _)
  simp only [allocaRes, allocaResAux, memrchr_l2, emp_sepConj]
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 idx))
  exact pure_intro ⟨rfl, by rw [hres]; exact ⟨rfl, rfl⟩⟩

private theorem memrchr_post_none {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {needle : BitVec 8} {ab : AllocaId → BitVec 64} (r1 : BitVec 64)
    (hres : Pure.findLastByte bs needle = none) :
    ptsTo ptr dq bs ⊢ memrchrRetPost ptr dq bs needle ab [.int .w64 0#64, .int .w64 r1] := by
  refine Entails.trans ?_ (bupd_intro _)
  simp only [allocaRes, allocaResAux, memrchr_l2, emp_sepConj]
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine sepConj_mono_left _ ?_
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ r1)
  exact pure_intro ⟨rfl, by rw [hres]⟩

private theorem swarPairTest_eq_bics_r (a b : BitVec 64) :
    0x8080808080808080#64 &&&
      ~~~(((0x0101010101010100#64 - a) ||| a) &&& ((0x0101010101010100#64 - b) ||| b)) =
      Pure.swarPairTest a b := by
  unfold Pure.swarPairTest Pure.swarMask
  rfl

private theorem swar_insertBits_const_r {sym : ProofLib.V4.SymId → BitVec 64}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {tp : BitVec 64} :
    ProofLib.V4.evalCorePureOp sym ab tp
      (.insertBits .w64 0 16) [.int .w64 0x0101010101010101#64, .int .w64 0x100#64] =
      .int .w64 0x0101010101010100#64 := rfl

/-! ### Phase 3: Prefix Byte-by-Byte Scan (Blocks 10–15) -/

private theorem memrchr_loop3_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (needle : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) :
    ∀ (rem : Nat) (x1u : BitVec 64),
      rem ≤ bs.length →
      Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle rem →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
          (memrchrRetPost ptr dq bs needle ab)
          (memrchrRetPost ptr dq bs needle ab)
          (fun out _ => onExit out) 12
          [.int .w64 1#64, .int .w64 x1u, .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (needle.zeroExtend 64), .int .w64 (ptr - 1#64)] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hbnd
  intro rem
  induction rem with
  | zero =>
    intro x1u _ hfind
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, beq_self_eq_true]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 15
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_ret_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    exact memrchr_post_none x1u (by rw [hfind, Pure.findLastByteUpTo_zero])
  | succ m ih =>
    intro x1u hrem hfind
    have hm_lt : m < bs.length := Nat.lt_of_succ_le hrem
    have hm1_lt64 : m + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hrem hlen64
    have hneq0 : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_lt64] at ht; simp at ht
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hneq0]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 13
    rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := m) rfl hNw hWs
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]; exact bv64_sub_one_add_succ ptr m)
      (by change m + 1 ≤ bs.length; omega) ?_
    have hLb : st.readSlice ⟨0, m, MemW.w8.bytes⟩ = [bs[m]'hm_lt] :=
      readSlice1_eq_singleton (bs := bs) (idx := m) hm_lt
    rw [loadVal_w8_eq hLb, sepConj_emp, memStateSingleImmut_interp_eq]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hsub1 : BitVec.ofNat 64 (m + 1) - 1#64 = BitVec.ofNat 64 m :=
      bv64_ofNat_sub_ofNat (b := 1) (by omega) hm1_lt64
    by_cases hbeq : bs[m]'hm_lt = needle
    · have hne : ((bs[m]'hm_lt).zeroExtend 32 != BitVec.setWidth 32 (needle.zeroExtend 64)) = false := by
        rw [hbeq, show BitVec.setWidth 32 (needle.zeroExtend 64) = needle.zeroExtend 32 from trunc32_zext64_8 needle]
        exact bne_self_eq_false _
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hne]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hsub1]
      -- Block 14
      wp_erased_enter
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      exact memrchr_post_found (by rw [hfind, Pure.findLastByteUpTo_succ_eq hm_lt hbeq])
    · have hne : ((bs[m]'hm_lt).zeroExtend 32 != BitVec.setWidth 32 (needle.zeroExtend 64)) = true := by
        rw [show BitVec.setWidth 32 (needle.zeroExtend 64) = needle.zeroExtend 32 from trunc32_zext64_8 needle]
        rw [bne_iff_ne]; intro heq
        have hb : ((bs[m]'hm_lt).zeroExtend 32 == needle.zeroExtend 32) = true := beq_iff_eq.mpr heq
        rw [zeroExtend32_eq_iff_8] at hb
        exact hbeq (beq_iff_eq.mp hb)
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hne]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hsub1]
      exact ih (BitVec.ofNat 64 m) (Nat.le_of_lt hm_lt)
        (by rw [hfind, Pure.findLastByteUpTo_succ_ne hm_lt hbeq])

private theorem memrchr_blk10_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (needle : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) (rem : Nat)
    (hrem : rem ≤ bs.length)
    (hfind : Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle rem) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
        (memrchrRetPost ptr dq bs needle ab)
        (memrchrRetPost ptr dq bs needle ab)
        (fun out _ => onExit out) 10
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 rem), .int .w64 (needle.zeroExtend 64)] := by
  have hgt : BitVec.ult (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 rem) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hrem hlen64)]
    omega
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hgt]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  -- Block 11
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  exact memrchr_loop3_ok ptr dq bs needle hbnd hlen64 rem ptr hrem hfind

/-! ### Phase 2: 16-Byte SWAR Reverse Scan (Blocks 7–9) -/

private theorem blk9_swar_branch {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {P : SepProp}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (w1 a1 c8 w0 a0 cneg16 x0m16 c16 p ptr len x0 needle8 lo rep c100 c80 : BitVec 64)
    (hTrue :
      (c80 &&& ~~~(((c100 - (w0 ^^^ rep)) ||| (w0 ^^^ rep)) &&&
        ((c100 - (w1 ^^^ rep)) ||| (w1 ^^^ rep))) == 0#64) = true →
      P ⊢ jump 8 [.int .w64 x0m16, .int .w64 ptr, .int .w64 len, .int .w64 needle8,
        .int .w64 lo, .int .w64 rep, .int .w64 c100, .int .w64 c80])
    (hFalse :
      (c80 &&& ~~~(((c100 - (w0 ^^^ rep)) ||| (w0 ^^^ rep)) &&&
        ((c100 - (w1 ^^^ rep)) ||| (w1 ^^^ rep))) == 0#64) = false →
      P ⊢ jump 10 [.int .w64 ptr, .int .w64 len, .int .w64 x0, .int .w64 needle8]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      (memrchr_l2.blocks[9]?.get!.ops.drop 9)
      [.int .w64 w1, .int .w64 a1, .int .w64 c8, .int .w64 w0,
       .int .w64 a0, .int .w64 cneg16, .int .w64 x0m16, .int .w64 c16, .int .w64 p,
       .int .w64 c80, .int .w64 c100, .int .w64 rep, .int .w64 lo,
       .int .w64 needle8, .int .w64 x0, .int .w64 len, .int .w64 ptr]
      (fun env => wpTerm arm64V4Arch .erased envCtx 9 jump post tailPost
        (.condBr 0 8 [17, 27, 26, 24, 23, 22, 21, 20] 10 [27, 26, 25, 24]) env) := by
  dsimp only [memrchr_l2, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.get!_some,
    V4Block.ops, List.drop]
  let d0 := w0 ^^^ rep
  let d1 := w1 ^^^ rep
  let s0 := c100 - d0
  let s1 := c100 - d1
  let o0 := s0 ||| d0
  let o1 := s1 ||| d1
  let a := o0 &&& o1
  let n0 := ~~~a
  let t0 := c80 &&& n0
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 d0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 d1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 s0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 s1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 o0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 o1) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 a) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 n0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 t0) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0#64) rfl ?_
  refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .bool (t0 == 0#64)) rfl ?_
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_split_erased (A := arm64V4Arch)
    (fun ht => hTrue ht) (fun hf => hFalse hf)

private theorem memrchr_blk9_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (needle : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) (lo off : Nat)
    (hlo_bnd : off + 16 ≤ bs.length)
    (hfind : Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle (off + 16))
    (hNext : Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle off →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
          (memrchrRetPost ptr dq bs needle ab)
          (memrchrRetPost ptr dq bs needle ab)
          (fun out _ => onExit out) 8
          [.int .w64 (BitVec.ofNat 64 off), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (needle.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 lo), .int .w64 (Pure.repeatByte64 needle),
           .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
        (memrchrRetPost ptr dq bs needle ab)
        (memrchrRetPost ptr dq bs needle ab)
        (fun out _ => onExit out) 9
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 (off + 16)), .int .w64 (needle.zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 lo), .int .w64 (Pure.repeatByte64 needle),
         .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hbnd
  have hoff16_lt : off + 16 < 2 ^ 64 := Nat.lt_of_le_of_lt hlo_bnd hlen64
  have haddr0 : (ptr + BitVec.ofNat 64 (off + 16)) + 0xfffffffffffffff0#64 = ptr + BitVec.ofNat 64 off := by
    rw [BitVec.ofNat_add off 16, BitVec.add_assoc, BitVec.add_assoc]; simp
  have haddr1 : ((ptr + BitVec.ofNat 64 (off + 16)) + 0xfffffffffffffff0#64) + 8#64 =
      ptr + BitVec.ofNat 64 (off + 8) := by
    rw [haddr0, BitVec.ofNat_add off 8, BitVec.add_assoc]
  rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
  wp_erased_enter; wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := off) rfl hNw hWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]; exact haddr0)
    (by change off + 8 ≤ bs.length; omega) ?_
  have hLw0 : st.readSlice ⟨0, off, MemW.w64.bytes⟩ = leBytes64 (word64OfBytesLE bs off) :=
    readSlice8_eq_leBytes64 (bs := bs) (off := off) (by omega)
  rw [loadVal_w64_eq hLw0]
  wp_erased_pure
  refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := off + 8) rfl hNw hWs
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]; exact haddr1)
    (by change off + 8 + 8 ≤ bs.length; omega) ?_
  have hLw1 : st.readSlice ⟨0, off + 8, MemW.w64.bytes⟩ = leBytes64 (word64OfBytesLE bs (off + 8)) :=
    readSlice8_eq_leBytes64 (bs := bs) (off := off + 8) hlo_bnd
  rw [loadVal_w64_eq hLw1, sepConj_emp, memStateSingleImmut_interp_eq]
  have hx0' : BitVec.ofNat 64 (off + 16) - 16#64 = BitVec.ofNat 64 off :=
    bv64_ofNat_sub_ofNat (b := 16) (by omega) hoff16_lt
  refine blk9_swar_branch (word64OfBytesLE bs (off + 8))
    (((ptr + BitVec.ofNat 64 (off + 16)) + 0xfffffffffffffff0#64) + 8#64) 8#64
    (word64OfBytesLE bs off)
    ((ptr + BitVec.ofNat 64 (off + 16)) + 0xfffffffffffffff0#64) 0xfffffffffffffff0#64
    (BitVec.ofNat 64 (off + 16) - 16#64) 16#64 (ptr + BitVec.ofNat 64 (off + 16))
    ptr (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 (off + 16))
    (needle.zeroExtend 64) (BitVec.ofNat 64 lo) (Pure.repeatByte64 needle)
    0x0101010101010100#64 0x8080808080808080#64
    (fun htrue => by
      rw [swarPairTest_eq_bics_r] at htrue
      have htest : Pure.swarPairTest (word64OfBytesLE bs off ^^^ Pure.repeatByte64 needle)
          (word64OfBytesLE bs (off + 8) ^^^ Pure.repeatByte64 needle) = 0#64 :=
        beq_iff_eq.mp htrue
      have hfind' : Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle off := by
        rw [hfind]
        have hstep := Pure.swar16_no_match (bs := bs) (needle := needle)
          (cur := off + 16) (by omega) hlo_bnd
          (by rw [Nat.add_sub_cancel, show off + 16 - 8 = off + 8 by omega]; exact htest)
        rw [Nat.add_sub_cancel] at hstep
        exact hstep
      rw [hx0']
      exact hNext hfind')
    (fun _ => memrchr_blk10_ok ptr dq bs needle hbnd hlen64 (off + 16) hlo_bnd hfind)

private theorem memrchr_loop2_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (needle : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) (lo : Nat) :
    ∀ (q : Nat),
      lo + 16 * q ≤ bs.length →
      Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle (lo + 16 * q) →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
          (memrchrRetPost ptr dq bs needle ab)
          (memrchrRetPost ptr dq bs needle ab)
          (fun out _ => onExit out) 8
          [.int .w64 (BitVec.ofNat 64 (lo + 16 * q)), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (needle.zeroExtend 64),
           .int .w64 (BitVec.ofNat 64 lo), .int .w64 (Pure.repeatByte64 needle),
           .int .w64 0x0101010101010100#64, .int .w64 0x8080808080808080#64] := by
  intro q
  induction q with
  | zero =>
    intro hlo_bnd hfind
    have hlo_eq : lo + 16 * 0 = lo := by omega
    rw [hlo_eq] at hlo_bnd hfind ⊢
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hule0 : BitVec.ule (BitVec.ofNat 64 lo) (BitVec.ofNat 64 lo) = true := by
      rw [BitVec.ule_eq_decide]; simp
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hule0]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [BitVec.zero_or]
    exact memrchr_blk10_ok ptr dq bs needle hbnd hlen64 lo hlo_bnd hfind
  | succ q' ih =>
    intro hlo_bnd hfind
    let off := lo + 16 * q'
    have hoff_eq : lo + 16 * (q' + 1) = off + 16 := by dsimp [off]; omega
    rw [hoff_eq] at hlo_bnd hfind ⊢
    have hoff16_lt : off + 16 < 2 ^ 64 := Nat.lt_of_le_of_lt hlo_bnd hlen64
    have hlo_lt : lo < 2 ^ 64 := Nat.lt_of_le_of_lt (by dsimp [off] at hlo_bnd; omega) hlen64
    have hule : BitVec.ule (BitVec.ofNat 64 (off + 16)) (BitVec.ofNat 64 lo) = false := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt hlo_lt]
      dsimp [off]; omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hule]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [BitVec.zero_or]
    exact memrchr_blk9_ok ptr dq bs needle hbnd hlen64 lo off hlo_bnd hfind
      (fun hfind' => ih (by dsimp [off] at hlo_bnd ⊢; omega) hfind')

/-! ### Phase 1: Unaligned Suffix Scan (Blocks 3–6) -/

private theorem memrchr_loop1_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (needle : BitVec 8)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) (lo q : Nat)
    (hlo_bnd : lo + 16 * q ≤ bs.length) :
    ∀ (t k : Nat),
      k + t = bs.length - (lo + 16 * q) →
      Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle (bs.length - k) →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
          (memrchrRetPost ptr dq bs needle ab)
          (memrchrRetPost ptr dq bs needle ab)
          (fun out _ => onExit out) 4
          [.int .w64 (BitVec.ofNat 64 (lo + 16 * q)), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.ofNat 64 (bs.length - (lo + 16 * q))),
           .int .w64 (needle.zeroExtend 64), .int .w64 (BitVec.ofNat 64 lo),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 ((ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (k + 1))] := by
  let st := memStateSingleImmut dq ptr bs
  have hWs : st.WellSized := memStateSingleImmut_wellSized dq ptr bs
  have hNw : (⟨ptr, bs.length⟩ : Extent).NoWrap := hbnd
  intro t
  induction t with
  | zero =>
    intro k htk hfind
    have hk_eq : k = bs.length - (lo + 16 * q) := by omega
    subst hk_eq
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, beq_self_eq_true]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 7
    wp_erased_enter
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010101#64) rfl ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010101#64) rfl ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x8080808080808080#64) rfl ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 (Pure.repeatByte64 needle)) rfl ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x100#64) rfl ?_
    refine wpOps_pure_erased_step_val (A := arm64V4Arch) (v := .int .w64 0x0101010101010100#64) swar_insertBits_const_r ?_
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    have hfind2 : Pure.findLastByte bs needle = Pure.findLastByteUpTo bs needle (lo + 16 * q) := by
      have hsub : bs.length - (bs.length - (lo + 16 * q)) = lo + 16 * q := by omega
      rwa [hsub] at hfind
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    exact memrchr_loop2_ok ptr dq bs needle hbnd hlen64 lo q hlo_bnd hfind2
  | succ t' ih =>
    intro k htk hfind
    let idx := bs.length - (k + 1)
    have hidx_lt : idx < bs.length := by dsimp [idx]; omega
    have hrem_eq : bs.length - k = idx + 1 := by dsimp [idx]; omega
    have hbeq : (BitVec.ofNat 64 (bs.length - (lo + 16 * q)) == BitVec.ofNat 64 k) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 : bs.length - (lo + 16 * q) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen64
      have h2 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hlen64
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
      omega
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hbeq]) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Block 5
    rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_shallow_off_erased (oid := 0) (off := idx) rfl hNw hWs
      (by
        dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
        exact bv64_ptr_len_sub ptr (by omega) hlen64)
      (by change idx + 1 ≤ bs.length; omega) ?_
    have hLb : st.readSlice ⟨0, idx, MemW.w8.bytes⟩ = [bs[idx]'hidx_lt] :=
      readSlice1_eq_singleton (bs := bs) (idx := idx) hidx_lt
    rw [loadVal_w8_eq hLb, sepConj_emp, memStateSingleImmut_interp_eq]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
    have hcur' : ((ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (k + 1)) + 0xffffffffffffffff#64 =
        (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (k + 1 + 1) := by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = -1#64 from rfl, ← BitVec.sub_eq_add_neg,
          BitVec.sub_sub, BitVec.ofNat_add (k + 1) 1]
    by_cases hbe : bs[idx]'hidx_lt = needle
    · have hne : ((bs[idx]'hidx_lt).zeroExtend 32 != BitVec.setWidth 32 (needle.zeroExtend 64)) = false := by
        rw [hbe, show BitVec.setWidth 32 (needle.zeroExtend 64) = needle.zeroExtend 32 from trunc32_zext64_8 needle]
        exact bne_self_eq_false _
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hne]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hk1]
      -- Block 6
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      have hidx_eq : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 idx :=
        bv64_ofNat_sub_ofNat (b := k + 1) (by omega) hlen64
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hidx_eq]
      exact memrchr_post_found (by rw [hfind, hrem_eq, Pure.findLastByteUpTo_succ_eq hidx_lt hbe])
    · have hne : ((bs[idx]'hidx_lt).zeroExtend 32 != BitVec.setWidth 32 (needle.zeroExtend 64)) = true := by
        rw [show BitVec.setWidth 32 (needle.zeroExtend 64) = needle.zeroExtend 32 from trunc32_zext64_8 needle]
        rw [bne_iff_ne]; intro heq
        have hb : ((bs[idx]'hidx_lt).zeroExtend 32 == needle.zeroExtend 32) = true := beq_iff_eq.mpr heq
        rw [zeroExtend32_eq_iff_8] at hb
        exact hbe (beq_iff_eq.mp hb)
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, hne]) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [hk1, hcur']
      exact ih (k + 1) (by omega)
        (by rw [hfind, hrem_eq, Pure.findLastByteUpTo_succ_ne hidx_lt hbe])

private theorem memrchr_blk3_ok {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (x0 : BitVec 64)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen64 : bs.length < 2 ^ 64) (lo q : Nat)
    (hlo_bnd : lo + 16 * q ≤ bs.length) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
        (memrchrRetPost ptr dq bs (x0.truncate 8) ab)
        (memrchrRetPost ptr dq bs (x0.truncate 8) ab)
        (fun out _ => onExit out) 3
        [.int .w64 (BitVec.ofNat 64 (lo + 16 * q)), .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0)),
         .int .w64 (BitVec.ofNat 64 lo)] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  have htail : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (lo + 16 * q) =
      BitVec.ofNat 64 (bs.length - (lo + 16 * q)) :=
    bv64_ofNat_sub_ofNat hlo_bnd hlen64
  have hcur : BitVec.ofNat 64 bs.length + ptr - 1#64 =
      (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (0 + 1) := by
    rw [BitVec.add_comm]
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [needle_mask_eq, htail, hcur]
  exact memrchr_loop1_ok ptr dq bs (x0.truncate 8) hbnd hlen64 lo q hlo_bnd
    (bs.length - (lo + 16 * q)) 0 (by omega) rfl

/-! ## Top-Level Entry & Exported `@[fn_spec]` -/

/-- `rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom` satisfies `memrchrSpec`. -/
theorem memrchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl)
      (memrchrSpec ptr dq bs) := by
  let ctx := CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl
  let envCtx : Arm64EnvCtx := {
    callConvs := rustStdCallConvTable
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 3 2
    pre := fun args =>
      (∃ₛ x0 : BitVec 64,
        ⌜args = [.int .w64 x0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝) ∗
      ptsTo ptr dq bs
    post := fun args rets =>
      (∃ₛ x0 r0 r1 : BitVec 64,
        ⌜args = [.int .w64 x0, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          rets = [.int .w64 r0, .int .w64 r1] ∧
          match Pure.findLastByte bs (x0.truncate 8) with
          | some idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx
          | none => r0 = 0#64⌝) ∗
      ptsTo ptr dq bs
  }
  have hLower := memrchr_lower_l2 (onExit := onExit) pl ctx envCtx (Entails.refl _)
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec) (Nat.le_refl 16)
    (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
  · dsimp only [memrchrSpec, v4Spec]
    refine pure_sepConj_elim_left fun ⟨hx1, hx2, hbnd, hlen⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine sepConj_mono_left _ ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_intro ⟨by
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] = _
      rw [hx1, hx2], hbnd, hlen⟩
  · dsimp only [memrchrSpec, v4Spec]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    refine sepExists_elim fun x0 => ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    refine sepExists_elim fun r0 => ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    refine sepExists_elim fun r1 => ?_
    refine pure_sepConj_elim_left fun ⟨hargs, hrets, hmatch⟩ => ?_
    have hargs' : [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 x0, Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 bs.length)] := hargs
    have hrets' : [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] =
        [Val.int .w64 r0, Val.int .w64 r1] := hrets
    have hx0 : rb.x0 = x0 := by injection hargs' with h1; injection h1
    have hr0 : rb'.x0 = r0 := by injection hrets' with h1; injection h1
    have hr1 : rb'.x1 = r1 := by injection hrets' with _ h2; injection h2 with h3; injection h3
    subst hx0; subst hr0; subst hr1
    exact pure_sepConj_intro_left hmatch (Entails.refl _)
  · dsimp only [v4Spec]
    refine Entails.trans (Q := (∃ₛ x0 : BitVec 64,
        ⌜args = [Val.int .w64 x0, Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 bs.length)] ∧
          ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝) ∗ ptsTo ptr dq bs)
      (by simp only [allocaRes, allocaResAux, memrchr_l2]; sep_perm) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    refine sepExists_elim fun x0 => ?_
    refine pure_sepConj_elim_left fun ⟨hargs, hbnd, hlen64⟩ => ?_
    subst hargs
    have hPostMono : ∀ rets, memrchrRetPost ptr dq bs (x0.truncate 8) ab rets ⊢
        |==> (allocaRes memrchr_l2.allocas ab ∗
          ((∃ₛ x0' r0 r1 : BitVec 64,
            ⌜[Val.int .w64 x0, Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 bs.length)] =
                [Val.int .w64 x0', Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 bs.length)] ∧
              rets = [Val.int .w64 r0, Val.int .w64 r1] ∧
              match Pure.findLastByte bs (x0'.truncate 8) with
              | some idx => r0 = 1#64 ∧ r1 = BitVec.ofNat 64 idx
              | none => r0 = 0#64⌝) ∗
           ptsTo ptr dq bs)) := by
      intro rets
      refine bupd_mono (sepConj_mono_right _ (sepConj_mono_left _ ?_))
      refine sepExists_elim fun r0 => sepExists_elim fun r1 => ?_
      refine pure_elim fun ⟨hrets, hm⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ x0)
      refine Entails.trans ?_ (sepExists_intro _ r0)
      refine Entails.trans ?_ (sepExists_intro _ r1)
      exact pure_intro ⟨rfl, hrets, hm⟩
    change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab _ _ _ 0 _
    refine Entails.trans ?_
      (wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
        hPostMono hPostMono (fun _ _ h => h) 0 _)
    -- Block 0
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    let gap : BitVec 64 := ((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr
    have hlen_nat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    by_cases hlt : bs.length < gap.toNat
    · have hult : BitVec.ult (BitVec.ofNat 64 bs.length) gap = true := by
        rw [BitVec.ult_eq_decide, decide_eq_true_iff, hlen_nat]; exact hlt
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]; exact hult) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      have h3 := memrchr_blk3_ok (onExit := onExit) (envCtx := envCtx) (ab := ab)
        ptr dq bs x0 hbnd hlen64 bs.length 0 (by omega)
      rw [Nat.mul_zero, Nat.add_zero] at h3
      exact h3
    · have hult : BitVec.ult (BitVec.ofNat 64 bs.length) gap = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hlen_nat]; exact hlt
      have hgap_le : gap.toNat ≤ bs.length := Nat.le_of_not_lt hlt
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]; exact hult) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 1
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      let tailBv : BitVec 64 :=
        BitVec.zeroExtend 64 ((BitVec.ofNat 64 bs.length).truncate 32 - gap.truncate 32) &&& 15#64
      have htail_nat : tailBv.toNat = (bs.length - gap.toNat) % 16 := by
        have hm := tail_mask_mod16 (len64 := BitVec.ofNat 64 bs.length) (gap := gap) (by rw [hlen_nat]; omega)
        rwa [hlen_nat] at hm
      have htail_le : tailBv.toNat ≤ bs.length := by
        rw [htail_nat]
        have : (bs.length - gap.toNat) % 16 ≤ bs.length - gap.toNat := Nat.mod_le _ _
        omega
      have hult_tail : BitVec.ult (BitVec.ofNat 64 bs.length) tailBv = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hlen_nat]; omega
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]; exact hult_tail) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 2
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_br_erased (A := arm64V4Arch) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      let D := bs.length - gap.toNat
      let q := D / 16
      have hn1_eq : gap.toNat + 16 * q = bs.length - (D % 16) := by
        have hd : D = 16 * q + D % 16 := (Nat.div_add_mod D 16).symm
        dsimp [D] at hd ⊢; omega
      have hx0_eq : BitVec.ofNat 64 bs.length - tailBv = BitVec.ofNat 64 (gap.toNat + 16 * q) := by
        have htbv : tailBv = BitVec.ofNat 64 (D % 16) := by
          apply BitVec.eq_of_toNat_eq
          have hmod_lt : D % 16 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt D (by decide)) (by decide)
          rw [htail_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
        have hd_le : D % 16 ≤ bs.length := by
          have : D % 16 ≤ D := Nat.mod_le D 16
          dsimp [D] at this; omega
        rw [htbv, bv64_ofNat_sub_ofNat (b := D % 16) hd_le hlen64, hn1_eq]
      have hgap_eq : gap = BitVec.ofNat 64 gap.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt gap.isLt]
      have h3 := memrchr_blk3_ok (onExit := onExit) (envCtx := envCtx) (ab := ab)
        ptr dq bs x0 hbnd hlen64 gap.toNat q (by omega)
      rw [← hgap_eq] at h3
      change ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memrchr_l2 ab
          (memrchrRetPost ptr dq bs (x0.truncate 8) ab)
          (memrchrRetPost ptr dq bs (x0.truncate 8) ab)
          (fun out _ => onExit out) 3
          [.int .w64 (BitVec.ofNat 64 bs.length - tailBv), .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0)),
           .int .w64 gap]
      rw [hx0_eq]
      exact h3

@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"]
theorem memrchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id) :
    AbiCallOk onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr")
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl)
      (memrchrSpec ptr dq bs) := by
  rw [hsym]
  exact memrchr_atom_ok onExit pl ptr dq bs

end VerifiedLibraries.RustStd

end
