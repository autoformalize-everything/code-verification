/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp
import ProofLib.Core.V4.L2.Raise

/-!
# Top-Level Verification of `aligned_alloc` & `posix_memalign` (`VerifiedLibraries.Mallocng.Proofs.AlignedAlloc`)

Proves ProofLib V4 `wpFnTerm` verification of `alignedAlloc_l2` (entry validation,
`__libc_malloc_impl` call, `get_meta` / `get_stride`, and idempotent tail-slack / IB-header
rewrite), and closed open-state, `MallocngHeapPAt vg` (`P → Q`), `MallocngHeapAt vg`, and
`.gib64` `@[fn_spec]` contracts for `aligned_alloc` and `posix_memalign`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.Generated.AlignedAllocDecomp

/-! ## 1. Pure BitVec & Heap Helpers -/

private theorem assertPureEnt {P Q : SepProp} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) (k : φ → P ⊢ Q) : P ⊢ Q :=
  Entails.trans (assert_pure_left h) (pure_sepConj_elim_left k)

private abbrev aaMetaRestSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (ma : Pure.MetaAreaDesc) (g : Pure.GroupDesc) (F : SepProp) : SepProp :=
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
  ptsToU64 ma.base .full st.secret ∗ F

private theorem page_hi_add_lo (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0x0000000000000fff#64) = a := by
    rw [← BitVec.and_or_distrib_left]
    rw [show (0xfffffffffffff000#64 ||| 0x0000000000000fff#64) = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  have hzero : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0x0000000000000fff#64) = 0#64 := by
    rw [BitVec.and_assoc, ← BitVec.and_assoc 0xfffffffffffff000#64, BitVec.and_comm 0xfffffffffffff000#64 a,
      BitVec.and_assoc a 0xfffffffffffff000#64,
      show (0xfffffffffffff000#64 &&& 0x0000000000000fff#64) = 0#64 by decide,
      BitVec.and_zero, BitVec.and_zero]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hzero, hdisj]

private theorem add_neg4_eq_sub4 (p : BitVec 64) : p + 0xfffffffffffffffc#64 = p - 4#64 := by bv_omega
private theorem add_neg3_eq_sub3 (p : BitVec 64) : p + 0xfffffffffffffffd#64 = p - 3#64 := by bv_omega
private theorem add_neg2_eq_sub2 (p : BitVec 64) : p + 0xfffffffffffffffe#64 = p - 2#64 := by bv_omega
private theorem add_neg5_eq_sub5 (p : BitVec 64) : p + 0xfffffffffffffffb#64 = p - 5#64 := by bv_omega

private theorem aa_align_pow2 {a : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16) :
    (a &&& ~~~(0#64 - a)) = 0#64 ∧ ((0#64 - a) &&& a) = a ∧
    (a.ule 16#64) = true ∧ (a == 16#64) = (a.toNat == 16) := by
  rcases ha with h | h | h | h | h
  · have : a = 1#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 2#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 4#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 8#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 16#64 := BitVec.eq_of_toNat_eq h; subst this; decide

private theorem aa_blk1_bounds {a req : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16)
    (hreq_lt : req.toNat < Pure.MMAP_THRESHOLD) :
    req.ule (~~~a) = true ∧ (0x7ffffffff#64).ule a = false := by
  have hlt : req.toNat < 131052 := hreq_lt
  have haux : ∀ k : BitVec 64, 131052 ≤ (~~~k).toNat → (0x7ffffffff#64).ule k = false →
      req.ule (~~~k) = true ∧ (0x7ffffffff#64).ule k = false := by
    intro k hk huge
    refine ⟨?_, huge⟩
    rw [BitVec.ule_eq_decide, decide_eq_true_iff]; change req.toNat ≤ (~~~k).toNat; omega
  rcases ha with h | h | h | h | h
  · rw [show a = 1#64 from BitVec.eq_of_toNat_eq h]; exact haux 1#64 (by decide) (by decide)
  · rw [show a = 2#64 from BitVec.eq_of_toNat_eq h]; exact haux 2#64 (by decide) (by decide)
  · rw [show a = 4#64 from BitVec.eq_of_toNat_eq h]; exact haux 4#64 (by decide) (by decide)
  · rw [show a = 8#64 from BitVec.eq_of_toNat_eq h]; exact haux 8#64 (by decide) (by decide)
  · rw [show a = 16#64 from BitVec.eq_of_toNat_eq h]; exact haux 16#64 (by decide) (by decide)

private theorem aa_blk4_align_eff {a : BitVec 64}
    (ha : a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16) :
    (if (16#64).ule a then a else 16#64) = 16#64 := by
  rcases ha with h | h | h | h | h
  · have : a = 1#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 2#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 4#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 8#64 := BitVec.eq_of_toNat_eq h; subst this; decide
  · have : a = 16#64 := BitVec.eq_of_toNat_eq h; subst this; decide

private theorem aa_idx1_sxtw {idx : Nat} (hidx : idx < 32) :
    BitVec.sshiftRight
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx) + 1#32)) <<< 32) 32 =
    BitVec.ofNat 64 (idx + 1) := by
  have hfin : ∀ a : Fin 32,
      BitVec.sshiftRight
        ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) + 1#32)) <<< 32) 32 =
      BitVec.ofNat 64 (a.val + 1) := by decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_ibHdrByte_and31_w32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32 = BitVec.ofNat 32 idx := by
  have h := Pure.ibHdrByte_idx (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  change ((Pure.ibHdrByte idx remSlack).toNat &&& 31) = idx % 2 ^ 32
  have h8 : ((Pure.ibHdrByte idx remSlack).toNat &&& 31) = idx := h
  rw [h8, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]

private theorem aa_ibHdrByte_and31_zext {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) =
    BitVec.ofNat 64 idx := by
  rw [aa_ibHdrByte_and31_w32 hidx]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]

private theorem aa_ibHdrByte_sub60_tr8 {idx remSlack : Nat} (hidx : idx < 32) (h5 : 5 ≤ remSlack) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) - 0x60#32) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlack := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← ibHdrByte_ge5_tr8 hidx h5]
  have hfin : ∀ a : Fin 32,
      BitVec.truncate 8 (BitVec.zeroExtend 64 (((BitVec.ofNat 32 a.val) - 0x60#32) &&& 0xff#32)) =
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) - BitVec.truncate 32 96#64) &&&
          1095216660735#64))) := by
    decide
  exact hfin ⟨idx, hidx⟩

private theorem aa_ibHdrByte_addShl5_tr8 {idx remSlack : Nat}
    (hidx : idx < 32) (hpos : 1 ≤ remSlack) (hle4 : remSlack ≤ 4) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 31#32) +
          (BitVec.truncate 32 (BitVec.ofNat 64 remSlack) <<< 5)) &&& 0xff#32)) =
    Pure.ibHdrByte idx remSlack := by
  rw [aa_ibHdrByte_and31_w32 hidx, ← ibHdrByte_le4_tr8 hidx hpos hle4]
  have hfin : ∀ (a : Fin 32) (r : Fin 5),
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (((BitVec.ofNat 32 a.val) + (BitVec.truncate 32 (BitVec.ofNat 64 r.val) <<< 5)) &&& 0xff#32)) =
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 a.val) +
          (BitVec.truncate 32 (BitVec.ofNat 64 r.val) <<< 5)) &&& 1095216660735#64))) := by
    decide
  exact hfin ⟨idx, hidx⟩ ⟨remSlack, by omega⟩

private theorem aa_groupAddr_of_offset16 {g : Pure.GroupDesc} {idx off : Nat} {ptr : BitVec 64}
    (hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hoff_lt : idx * (g.stride / 16) + off < 2 ^ 16)
    (hstr_mod16 : g.stride % 16 = 0) :
    let offset16 := idx * (g.stride / 16) + off
    ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = g.groupAddr := by
  intro offset16
  have hsext : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4) =
      BitVec.ofNat 64 (16 * offset16) := by
    have htr : BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4 =
        BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.truncate,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32), Nat.shiftLeft_eq]
      omega
    rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  rw [hsext, hptr]; unfold Pure.GroupDesc.slotAddr
  have h16 : 16 * offset16 = idx * g.stride + 16 * off := by
    dsimp only [offset16]; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 16 idx, Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstr_mod16)]
  rw [h16]
  have hsum : BitVec.ofNat 64 (16 + idx * g.stride) + BitVec.ofNat 64 (16 * off) =
      16#64 + BitVec.ofNat 64 (idx * g.stride + 16 * off) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega
  rw [BitVec.add_assoc g.groupAddr, hsum, BitVec.add_assoc g.groupAddr]
  have hcancel : (16#64 + BitVec.ofNat 64 (idx * g.stride + 16 * off)) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (idx * g.stride + 16 * off)) = 0#64 := by bv_omega
  rw [hcancel, BitVec.add_zero]

private theorem aa_split5_join (slotEnd : BitVec 64) (v : BitVec 32) :
    (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) =
    ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
  dsimp only [ptsToU8, ptsToU32]
  rw [show slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length from
    (sub5_add1_eq_sub4 slotEnd).symm]
  exact (ptsTo_append (by simp)).symm

/-! ## 2. V4 Block-Chain Proofs for `alignedAlloc_l2` -/

/-- Steps blocks `24 -> 28 -> {31 | 29 -> {32 | 30} -> 31} -> 9`: checks `(-ptr) &&& 15 == 0`,
    idempotently rewrites the active slot's tail slack and IB-header byte `[ptr - 3]`, and returns `ptr`. -/
private theorem aligned_alloc_wp_slack_24 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_al : ptr.toNat % 16 = 0)
    (hret : let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗ F) ⊢
      post [.int .w64 ptr]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      24 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 16#64, .int .w64 (BitVec.ofNat 64 g.stride), .int .w64 g.groupAddr] := by
  intro g remSlack offset16
  let pEnd := ptr + BitVec.ofNat 64 req
  let slotEnd := g.slotEndAddr idx
  change ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) at hptr
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfit := hsf.fit_stride
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hgw.2.2.2.1 (BitVec.eq_of_toNat_eq h); omega
  have hcnt : idx + 1 ≤ g.lastIdx + 1 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  have hslotEnd_eq : slotEnd = g.slotAddr idx + BitVec.ofNat 64 (g.stride - 4) := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr, Pure.GroupDesc.slotAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hpEnd_add : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [show pEnd = ptr + BitVec.ofNat 64 req from rfl, hptr,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hslotEnd_eq]
    congr 2; dsimp only [remSlack]; omega
  have hpEnd_eq_sub : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
    rw [← hpEnd_add, BitVec.add_sub_cancel]
  have hse_sub_ptr : slotEnd - ptr = BitVec.ofNat 64 (req + remSlack) := by
    rw [← hpEnd_add]; dsimp only [pEnd]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_cancel_left64]
  have hslotEnd_madd :
      (g.groupAddr + 16#64) + BitVec.ofNat 64 (idx + 1) * BitVec.ofNat 64 g.stride - 4#64 = slotEnd := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64)]
          omega)),
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]
    omega
  -- Join point: Block 31 (`[ptr - 3] := trunc8 b3Val; br 9 [ptr]`)
  have hjoin31 : ∀ b3Val : BitVec 64,
      BitVec.truncate 8 b3Val = Pure.ibHdrByte idx remSlack →
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗
        ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
        activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        31 [.int .w64 ptr, .int .w64 b3Val] := by
    intro b3Val hb3
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_store_u8_erased (addr := ptr - 3#64) (newV := Pure.ibHdrByte idx remSlack)
      (by exact add_neg3_eq_sub3 ptr)
      (by change Val.int .w8 _ = _; rw [hb3]) ?_
    wp_erased_term
    wp_erased_enter_l2
    wp_erased_term
    refine Entails.trans ?_ hret
    have hib : ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
        (ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) :=
      ibHeaderBytes_split_b3 ptr idx remSlack offset16
    rw [hib]; dsimp only [pEnd, slotEnd]; sep_frame
  -- Split `ibHeaderBytes` around `[ptr - 3]`
  rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16]
  -- Block 24
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [show (16#64 : BitVec 64) - 1#64 = 15#64 from rfl, neg_and_0xf_zero_aa hptr_al]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [aa_idx1_sxtw hidx_lt32, hslotEnd_madd]
  -- Block 28
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hse_sub_ptr]
  have htr_sum : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) =
      BitVec.truncate 32 (BitVec.ofNat 64 req) + BitVec.ofNat 32 remSlack := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_add, Nat.add_mod]
  have hsub_w20 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) - BitVec.truncate 32 (BitVec.ofNat 64 req)) =
      BitVec.ofNat 64 remSlack := by
    have hdiff : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) -
        BitVec.truncate 32 (BitVec.ofNat 64 req) = BitVec.ofNat 32 remSlack := by
      rw [htr_sum, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
  by_cases hr0 : remSlack = 0
  · have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = true := by rw [hr0, Nat.add_zero]; exact beq_self_eq_true _
    rw [hbeq]; simp only [↓reduceIte]
    refine Entails.trans (by dsimp only [pEnd, slotEnd]; sep_frame)
      (hjoin31 (BitVec.ofNat 64 idx) (by rw [hr0]; exact ibHdrByte_zero_tr8 hidx_lt32))
  · have hnr_pos : 1 ≤ remSlack := by omega
    have hbeq : (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) ==
        BitVec.truncate 32 (BitVec.ofNat 64 req)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      rw [htr_sum] at heq
      have h0 : BitVec.ofNat 32 remSlack = 0#32 := by
        have hs := congrArg (fun v => v - BitVec.truncate 32 (BitVec.ofNat 64 req)) heq
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at hs; exact hs
      have htn := congrArg BitVec.toNat h0
      simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)] at htn; omega
    rw [hbeq, hsub_w20]; simp only [Bool.false_eq_true, ↓reduceIte]
    have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 remSlack) = BitVec.ofNat 32 remSlack := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    have haddr_strb : slotEnd +
        BitVec.signExtend 64 (0#32 - BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) = pEnd := by
      rw [htr_nr, neg32_sxtw_add hnr_pos hrem_lt, hpEnd_eq_sub]
    -- Block 29
    wp_erased_enter_l2
    wp_erased_pure
    by_cases hnr4 : remSlack ≤ 4
    · have hsuf_eq : activeSlotSuffixSep pEnd slotEnd remSlack =
          (ptsToU8 pEnd .full 0#8 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) := by
        unfold activeSlotSuffixSep ptsToU8; simp [beq_false_of_ne hr0, hnr4]
      rw [show activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack =
          activeSlotSuffixSep pEnd slotEnd remSlack from rfl, hsuf_eq]
      refine Entails.trans (show _ ⊢ ptsToU8 pEnd .full 0#8 ∗
          (ptsToUninit (pEnd + 1#64) (remSlack - 1) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
           ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
           ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
        (wpOps_store_u8_erased (addr := pEnd) (newV := 0#8)
          (by exact haddr_strb)
          rfl ?_)
      wp_erased_pure; wp_erased_term
      have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) 4#32 = true := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), show 2 * remSlack < 2 ^ 32 by omega]; omega
      rw [hsle]; simp only [↓reduceIte]
      -- Block 32 (`1 ≤ remSlack ≤ 4`)
      wp_erased_enter_l2
      wp_erased_pure
      refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          (ptsToU8 pEnd .full 0#8 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1) ∗
           ptsToU8 (ptr - 4#64) .full 0#8 ∗
           ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
        (wpOps_load_u8_erased (addr := ptr - 3#64)
          (by exact add_neg3_eq_sub3 ptr) ?_)
      wp_erased_pure
      wp_erased_term
      refine Entails.trans (by rw [hsuf_eq]; sep_frame)
        (hjoin31 _ (aa_ibHdrByte_addShl5_tr8 hidx_lt32 hnr_pos hnr4))
    · have hnr5_ge : 5 ≤ remSlack := by omega
      have hnot_sle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) 4#32 = false := by
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), show 2 * remSlack < 2 ^ 32 by omega]; omega
      by_cases hnr_eq5 : remSlack = 5
      · have hp5 : pEnd = slotEnd - 5#64 := by rw [← hpEnd_eq_sub, hnr_eq5]
        have hsuf5 : activeSlotSuffixSep pEnd slotEnd remSlack =
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack)) := by
          rw [aa_split5_join, hnr_eq5]; unfold activeSlotSuffixSep; simp
        rw [show activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack =
            activeSlotSuffixSep pEnd slotEnd remSlack from rfl, hsuf5]
        refine Entails.trans (show _ ⊢ ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
             ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_store_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
            (by change slotEnd + _ = _; rw [haddr_strb, hp5])
            rfl ?_)
        wp_erased_pure; wp_erased_term
        -- Block 30 (`remSlack = 5`)
        wp_erased_enter_l2
        wp_erased_pure
        refine wpOps_store_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
          (by exact add_neg5_eq_sub5 slotEnd)
          rfl ?_
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
             ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_store_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlack)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_load_u8_erased (addr := ptr - 3#64)
            (by exact add_neg3_eq_sub3 ptr) ?_)
        wp_erased_pure
        wp_erased_term
        refine Entails.trans (by rw [hsuf5]; sep_frame)
          (hjoin31 _ (aa_ibHdrByte_sub60_tr8 hidx_lt32 hnr5_ge))
      · have hsuf6 : activeSlotSuffixSep pEnd slotEnd remSlack =
            (ptsToU8 pEnd .full 0#8 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack)) := by
          rw [aa_split5_join]; unfold activeSlotSuffixSep ptsToU8
          simp [beq_false_of_ne hr0, hnr4, beq_false_of_ne hnr_eq5]
        rw [show activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack =
            activeSlotSuffixSep pEnd slotEnd remSlack from rfl, hsuf6]
        refine Entails.trans (show _ ⊢ ptsToU8 pEnd .full 0#8 ∗
            (ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
             ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_store_u8_erased (addr := pEnd) (newV := 0#8)
            (by exact haddr_strb)
            rfl ?_)
        wp_erased_pure; wp_erased_term
        -- Block 30 (`remSlack ≥ 6`)
        wp_erased_enter_l2
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
            (ptsToU8 pEnd .full 0#8 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
             ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
             ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_store_u8_erased (addr := slotEnd - 5#64) (newV := 0#8)
            (by exact add_neg5_eq_sub5 slotEnd)
            rfl ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
            (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEnd .full 0#8 ∗
             ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
             ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_store_u32_erased (addr := slotEnd - 4#64) (newV := BitVec.ofNat 32 remSlack)
            (by exact add_neg4_eq_sub4 slotEnd)
            (by change Val.int .w32 _ = _; rw [htr_nr]) ?_)
        wp_erased_pure
        refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
            (ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗
             ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU8 pEnd .full 0#8 ∗
             ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
             ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F) by sep_frame)
          (wpOps_load_u8_erased (addr := ptr - 3#64)
            (by exact add_neg3_eq_sub3 ptr) ?_)
        wp_erased_pure
        wp_erased_term
        refine Entails.trans (by rw [hsuf6]; sep_frame)
          (hjoin31 _ (aa_ibHdrByte_sub60_tr8 hidx_lt32 hnr5_ge))

/-- Steps blocks `13 -> 14 -> 15 -> 16 -> 17 -> {18 -> 19 | 26 -> 27} -> 20 -> {21 -> 22 -> {24 | 23} | 23} -> 24`:
    validates `idx ≤ lastIdx`, `availMask`, `freedMask`, `secret`, `sc`, and computes `g.stride`. -/
private theorem aligned_alloc_wp_meta_13 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId req off k : Nat} {ptr : BitVec 64}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hcont : let g := st.groups[gPos]'hgPos
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        24 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
            .int .w64 16#64, .int .w64 (BitVec.ofNat 64 g.stride), .int .w64 g.groupAddr]) :
    let g := st.groups[gPos]'hgPos
    let offset16 := idx * (g.stride / 16) + off
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      13 [.int .w64 ptr, .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx),
          .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64,
          .int .w64 (BitVec.ofNat 64 offset16), .int .w64 g.groupAddr] := by
  intro g offset16
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hlast_lt32
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  -- Helper: Block 23 (`sc < 48`, loads `u := __malloc_size_classes[sc]`, jumps to Block 24 with `g.stride`)
  have hblk23 : g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        23 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
            .int .w64 16#64, .int .w64 g.groupAddr, .int .w64 (BitVec.ofNat 64 g.sc)] := by
    intro hsc48 hstr_eq
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact roData_sizeClass_u16 hsc48
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_load_u16_ro_erased hro_u
      (by change envCtx.symAddr 3 + _ = _; rw [hSymSc, realloc_sxtw32_lsl1_ofNat hsc48]) ?_
    wp_erased_pure
    wp_erased_term
    have hshl4 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 u) <<< 4) =
        BitVec.ofNat 64 g.stride := by
      have hstr16 : g.stride = 16 * u := by
        rw [hstr_eq]; unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
      rw [hstr16]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.zeroExtend, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hu_lt16, Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * u < 2 ^ 64), Nat.mul_comm]
    rw [hshl4]
    exact hcont
  -- Helper: Block 20 (`get_stride` dispatch on `mapPages` and `lastIdx`)
  have hblk20 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        20 [.int .w64 ptr, .int .w64 g.metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 g.groupAddr,
            .int .w64 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)), .int .w64 (BitVec.ofNat 64 g.sc)] := by
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by
      by_cases hmp : 0 < g.mapPages
      · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
      · omega
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans (show _ ⊢ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
         ptsToU64 ma.base .full st.secret ∗ F) by dsimp only [aaMetaRestSep, flags]; sep_frame)
      (wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_)
    wp_erased_pure
    wp_erased_term
    rw [show flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) from
      realloc_packMetaFlags_and_hi52 hmp_lt52]
    by_cases hmp0 : g.mapPages = 0
    · have hbeq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = true := by rw [hmp0]; rfl
      rw [hbeq]; simp only [↓reduceIte]
      have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
      exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame)
        (hblk23 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inr hmp0)))
    · have hmp_pos : 0 < g.mapPages := by omega
      have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
      have hbeq : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have htn := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn; omega
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 21 (`(mapPages * 4096 >>> 4) - 1 < offset16` is false)
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_term
      rw [show flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) from
        realloc_packMetaFlags_and_hi52 hmp_lt52]
      have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
      have hsxtw_w4 : (BitVec.truncate 32 (BitVec.ofNat 64 offset16)).signExtend 64 = BitVec.ofNat 64 offset16 := by
        have := hsf.offset16_le
        have htr : BitVec.truncate 32 (BitVec.ofNat 64 offset16) = BitVec.ofNat 32 offset16 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
          rw [BitVec.msb_eq_false_iff_two_mul_lt]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
        rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
        simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
      have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      rw [hlsr_mp, hsxtw_w4]
      have hult_f : (BitVec.ofNat 64 (g.mapPages * 256 - 1)).ult (BitVec.ofNat 64 offset16) = false := by
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; have := hsf.offset16_le
        change ¬((BitVec.ofNat 64 (g.mapPages * 256 - 1)).toNat < (BitVec.ofNat 64 offset16).toNat)
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]; omega
      rw [hult_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      -- Block 22 (`lastIdx == 0` -> Block 24 with `mapPages * 4096 - 16`, else Block 23)
      wp_erased_enter_l2
      wp_erased_pure
      wp_erased_term
      have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
      rw [hsub16_mp, show BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx from
        realloc_packMetaFlags_lo8_and1f hlast_lt32]
      by_cases hlast0 : g.lastIdx = 0
      · have hbeq0 : (BitVec.ofNat 64 g.lastIdx == 0#64) = true := by rw [hlast0]; rfl
        have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride; simp [hlast0, hmp_pos]
        rw [hbeq0, ← hstr_mp]; simp only [↓reduceIte]
        exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame) hcont
      · have hbeq0 : (BitVec.ofNat 64 g.lastIdx == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have htn := congrArg BitVec.toNat heq
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn; omega
        have hsc48 : g.sc < 48 := by
          rcases hsf.sc_cases with h | h
          · exact h
          · exfalso; exact hlast0 (hgw.2.2.2.2.2.2.2.2.2.1 h).1
        rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by dsimp only [aaMetaRestSep, flags]; sep_frame)
          (hblk23 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inl hlast0)))
  -- Block 13 (`idx > lastIdx` check)
  wp_erased_enter_l2
  wp_erased_pure
  dsimp only [aaMetaRestSep]
  rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
    realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  refine Entails.trans (show _ ⊢ ptsToU8 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 8) ∗
      (ptsTo (g.metaAddr + 32#64 + 1#64) .full (leBytes64 flags).tail ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by sep_frame)
    (wpOps_load_u8_erased (addr := g.metaAddr + 32#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  have hlast_w32 : BitVec.zeroExtend 32 (flags.extractLsb' 0 8) &&& 31#32 = BitVec.ofNat 32 g.lastIdx := by
    have h1f := realloc_packMetaFlags_lo8_and1f (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hlast_lt32
    have := congrArg (BitVec.truncate 32) h1f
    rw [truncate32_and] at this
    change BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) &&& 31#32 =
      BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx) at this
    have hze : BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) =
        BitVec.zeroExtend 32 (flags.extractLsb' 0 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
    rw [hze] at this; rw [this]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [hlast_w32, show BitVec.ofNat 32 g.lastIdx = BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]]
  rw [slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Rejoin `flags` u64
  refine Entails.trans (show _ ⊢ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      (ptsToU64 (g.metaAddr + 32#64) .full flags ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by
    rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]; sep_frame) ?_
  -- Block 14 (`availMask` bit `idx` is 0)
  have htr_idx : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx := by
    simp [BitVec.truncate, Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega), Nat.mod_eq_of_lt hidx_lt32]
  have hbit_zero : ∀ m : BitVec 32, m.getLsbD idx = false →
      (BitVec.zeroExtend 64 (m >>> idx) &&& 1#64) = 0#64 := by
    intro m hm; apply BitVec.eq_of_toNat_eq
    have hg : (m >>> idx).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ushiftRight, Nat.add_zero]; exact hm
    have h0 : (m >>> idx).toNat % 2 = 0 := by
      rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hg; omega
    change ((BitVec.zeroExtend 64 (m >>> idx)).toNat &&& (2 ^ 1 - 1)) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, show (BitVec.zeroExtend 64 (m >>> idx)).toNat = (m >>> idx).toNat by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (m >>> idx).isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    exact h0
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u32_erased (addr := g.metaAddr + 24#64) rfl ?_
  wp_erased_pure
  wp_erased_term
  rw [htr_idx, hbit_zero g.availMask hsf.avail_false]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 15 (`freedMask` bit `idx` is 0)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by sep_frame)
    (wpOps_load_u32_erased (addr := g.metaAddr + 28#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  rw [htr_idx, hbit_zero g.freedMask hsf.freed_false]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 16 (`ctx.secret == ma.base.secret`)
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]; exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      (ptsToU64 ma.base .full st.secret ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ F) by sep_frame)
    (wpOps_load_u64_erased (addr := pl.atomAddr malloc_contextAtom.id)
      (by change (envCtx.symAddr 2 &&& _) + (envCtx.symAddr 2 &&& _) = _
          rw [hSymCtx, page_hi_add_lo, hpl.sym_malloc_context]) ?_)
  refine Entails.trans (show _ ⊢ ptsToU64 ma.base .full st.secret ∗
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU64 (g.metaAddr + 32#64) .full flags ∗ RODataAtomLoaded malloc_size_classesAtom pl ∗ F) by sep_frame)
    (wpOps_load_u64_erased (addr := ma.base)
      (by exact hpage_ma) ?_)
  wp_erased_pure; wp_erased_term
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 17 (`sc` extraction from `flags` u16)
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h; · omega
    · change g.sc = 63 at h; omega
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU16 (g.metaAddr + 32#64) .full (flags.extractLsb' 0 16) ∗
      (ptsTo (g.metaAddr + 32#64 + 2#64) .full ((leBytes64 flags).drop 2) ∗
       RODataAtomLoaded malloc_size_classesAtom pl ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
       ptsToU64 ma.base .full st.secret ∗ F) by
    rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame)
    (wpOps_load_u16_erased (addr := g.metaAddr + 32#64) rfl ?_)
  wp_erased_pure
  wp_erased_term
  rw [realloc_packMetaFlags_lo16_ubfx6 hsc_lt64]
  -- Rejoin `flags` u64 into `ROData ∗ aaMetaRestSep`
  refine Entails.trans (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗ aaMetaRestSep pl st ma g F by
    dsimp only [aaMetaRestSep]
    rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
      realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; sep_frame) ?_
  rcases hsf.sc_cases with hsc48 | hsc63
  · have hult : (0x2f#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      change ¬((0x2f#32).toNat < (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toNat)
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)]; omega
    rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 18 -> Block 19 -> Block 20
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact roData_sizeClass_u16 hsc48
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_load_u16_ro_erased hro_u
      (by change envCtx.symAddr 3 + _ = _; rw [hSymSc, realloc_sxtw32_lsl1_ofNat hsc48]) ?_
    wp_erased_pure
    wp_erased_term
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) (by omega : u ≤ 65535)) (by decide)
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hmul32 : BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.zeroExtend 32 (BitVec.ofNat 16 u) =
        BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hu_lt16,
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
    have hmul64 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) =
        BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 64)]
    rw [hmul32, hu_ze64, hmul64]
    rw [slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide)))
      (by have := hsf.offset16_le; omega) hu_lo]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 19 -> Block 20
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hadd32 : BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u)) =
        BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_add, show u + idx * u = (idx + 1) * u by
          rw [Nat.succ_mul, Nat.add_comm],
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32)]
    rw [hadd32, sle32_ofNat_false_of_lt (by have := hsf.offset16_le; omega)
      (Nat.lt_trans hiu1_lt (by decide)) hu_hi]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hblk20
  · change g.sc = 63 at hsc63
    have hult : (0x2f#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) = true := by
      rw [hsc63]; decide
    rw [hult]; simp only [↓reduceIte]
    -- Block 26 -> Block 27 -> Block 20
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    have hfc0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32 = 0xfc0#32 := by
      have h1 := realloc_packMetaFlags_lo16_and_fc0 (lastIdx := g.lastIdx) (freeable := g.freeable) (mapPages := g.mapPages)
      have h2 := congrArg (BitVec.truncate 32) h1
      have hze : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 ((Pure.packMetaFlags g.lastIdx g.freeable 63 g.mapPages).extractLsb' 0 16)) &&& 0xfc0#32)) =
          BitVec.truncate 32 (BitVec.zeroExtend 64 ((Pure.packMetaFlags g.lastIdx g.freeable 63 g.mapPages).extractLsb' 0 16)) &&& 0xfc0#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
      rw [hze] at h2
      dsimp only [flags]; rw [hsc63]; exact h2
    rw [hfc0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    wp_erased_term
    exact hblk20

private theorem blk11_term_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {P : SepProp} {groupAddr metaAddr ptr : BitVec 64} {idx req offset16 : Nat}
    {v0 : Bool} {v2 v3 v5 v6 v7 v8 v9 : BitVec 64} {v10 v11 v12 : BitVec 32}
    (hv0 : v0 = true)
    (h13 : P ⊢ jump 13
      [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64,
       .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit []
      [.bool v0, .int .w64 groupAddr, .int .w64 v2, .int .w64 v3, .int .w64 metaAddr,
       .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8, .int .w64 v9,
       .int .w32 v10, .int .w32 v11, .int .w32 v12,
       .int .w64 (BitVec.ofNat 64 offset16), .int .w64 16#64,
       .int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 idx), .int .w64 ptr]
      (fun env' => wpTerm arm64V4Arch .erased envCtx 11 jump post tailPost
        (Term.condBr 0 13 [17, 4, 16, 15, 14, 13, 1] 12 []) env') := by
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
    (ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ ?_)
  change P ⊢ if v0 = true then jump 13 _ else _
  rw [hv0]; simp only [↓reduceIte]; exact h13

/-- Steps block `11 -> 13`: computes `groupAddr`, verifies `[groupAddr] = metaAddr` and
    `[metaAddr + 16] = groupAddr`. -/
private theorem aligned_alloc_wp_blk11 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {groupAddr metaAddr ptr : BitVec 64} {idx req remSlack offset16 : Nat} {R6 : SepProp}
    (hgrp_eq : ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = groupAddr)
    (h13 : (ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
        ptsToU64 groupAddr .full metaAddr ∗
        ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        13 [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    (ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
     ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
     ptsToU8 (ptr - 4#64) .full 0#8 ∗
     ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      11 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 req),
          .int .w64 16#64, .int .w64 (BitVec.ofNat 64 offset16)] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 groupAddr .full metaAddr ∗
      (ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u64_erased (addr := groupAddr)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]; exact hgrp_eq) ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
      (ptsToU64 groupAddr .full metaAddr ∗ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) by sep_frame)
    (wpOps_load_u64_erased (addr := metaAddr + 16#64)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]) ?_)
  wp_erased_pure
  exact blk11_term_step (by rw [hgrp_eq]; exact beq_self_eq_true _) h13

/-- Steps blocks `6 -> 11 -> 13`: reads IB header (`[ptr-4]`, `[ptr-3]`, `[ptr-2]`) and chains
    into `aligned_alloc_wp_blk11`. -/
private theorem aligned_alloc_wp_blk6_11 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {groupAddr metaAddr ptr : BitVec 64} {idx req remSlack offset16 : Nat} {R6 : SepProp}
    (hidx_lt32 : idx < 32) (hoff_lt16 : offset16 < 2 ^ 16)
    (hgrp_eq : ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = groupAddr)
    (h13 : (ptsToU64 (metaAddr + 16#64) .full groupAddr ∗
        ptsToU64 groupAddr .full metaAddr ∗
        ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗ R6) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
        13 [.int .w64 ptr, .int .w64 metaAddr, .int .w64 (BitVec.ofNat 64 idx),
            .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64,
            .int .w64 (BitVec.ofNat 64 offset16), .int .w64 groupAddr]) :
    (ptsToU8 (ptr - 4#64) .full 0#8 ∗
     ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
     ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
     ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      6 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64] := by
  have hoff_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hoff_lt16,
      Nat.mod_eq_of_lt (Nat.lt_trans hoff_lt16 (by decide : 2 ^ 16 < 2 ^ 64))]
  wp_erased_enter_l2
  wp_erased_pure
  refine wpOps_load_u8_erased (addr := ptr - 4#64) (by exact add_neg4_eq_sub4 ptr) ?_
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u8_erased (addr := ptr - 3#64) (by exact add_neg3_eq_sub3 ptr) ?_)
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU64 groupAddr .full metaAddr ∗ ptsToU64 (metaAddr + 16#64) .full groupAddr ∗ R6) by sep_frame)
    (wpOps_load_u16_erased (addr := ptr - 2#64) (by exact add_neg2_eq_sub2 ptr) ?_)
  wp_erased_pure
  wp_erased_term
  rw [aa_ibHdrByte_and31_zext hidx_lt32, hoff_ze]
  simp only [show BitVec.zeroExtend 32 0#8 = 0#32 from rfl, beq_self_eq_true, ↓reduceIte]
  exact aligned_alloc_wp_blk11 hgrp_eq h13

/-- Steps blocks `5 -> 6 -> 11 -> 13 -> 24 -> 9` over `MallocngBlockWithId` + `mmapOpenHeapSepAt vg`. -/
private theorem aligned_alloc_wp_after_malloc_5 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {allocId req physRem slotsRem : Nat} {ptr : BitVec 64}
    (hinv : Pure.MallocngStateInv st) (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hret : (ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem) ⊢
      post [.int .w64 ptr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab post tailPost (fun out _ => onExit out)
      5 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 req), .int .w64 16#64] := by
  unfold MallocngBlockWithId mmapOpenHeapSepAt allocMetaStateSepAt
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun info => ?_
  refine assertPureEnt
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req)
    (by sep_frame) fun ⟨_, _, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  refine assertPureEnt (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (transR_ent (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
      (pullR_ent (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))) fun htbl => ?_
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ := Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off := by rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢; rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp
    rw [hexp, show g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req by
      rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add], sepConj_assoc]
  have hgroups_eq : sepList (groupSepAt vg) st.groups =
      (slotSep g (g.slots[idx]'hidx, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := by
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_extract_slot (vg := vg) g idx hidx]
    unfold Pure.eraseAt; ac_rfl
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  obtain ⟨HdrRest, hhdr_eq⟩ : ∃ HdrRest, groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ : ∃ CtxRest, mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq_sep⟩ : ∃ MaRest : SepProp,
      sepList (metaAreaSep st.secret) st.metaAreas = (ptsToU64 ma.base .full st.secret ∗ MaRest) := by
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
    unfold metaAreaSep; rw [sepConj_assoc]; exact ⟨_, rfl⟩
  rw [hgroups_eq, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  -- Block 5 (`(ptr &&& 15) != 0` is false)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [and_0xf_zero_aa hptr_al]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 6 (load `[ptr-4]`, `[ptr-3]`, `[ptr-2]`)
  let R6 : SepProp :=
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    aaMetaRestSep pl st ma g
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
       ptsToUninit ptr req ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
       HdrRest ∗ sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
       sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
       CtxRest ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
       protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
       MaRest ∗ sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
       physMem physRem ∗ vaSlotsAt vg slotsRem ∗
       ghostNatMapAuth γ st.allocTable ∗
       sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
       ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
       ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32)
  have hoff_lt16 : offset16 < 2 ^ 16 := Nat.lt_of_le_of_lt hsf.offset16_le (by decide)
  have hgrp_eq := aa_groupAddr_of_offset16 hptr hoff_lt16 hsf.stride_mod16
  rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16]
  refine Entails.trans (show _ ⊢ ptsToU8 (ptr - 4#64) .full 0#8 ∗
      (ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) ∗
       ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ R6) by
    dsimp only [R6, aaMetaRestSep, ptsToU16]; sep_frame)
    (aligned_alloc_wp_blk6_11 hidx_lt32 hoff_lt16 hgrp_eq ?_)
  -- Chain Block 13 (`aligned_alloc_wp_meta_13`) -> Block 24 (`aligned_alloc_wp_slack_24`)
  refine Entails.trans (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗
      aaMetaRestSep pl st ma g
        (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
         activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
         ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         ptsToUninit ptr req ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
         activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
         ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
         HdrRest ∗ sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
         sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
         CtxRest ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
         protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
         MaRest ∗ sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
         physMem physRem ∗ vaSlotsAt vg slotsRem ∗
         ghostNatMapAuth γ st.allocTable ∗
         sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
         ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
         ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32) by
    rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16]; dsimp only [R6, aaMetaRestSep, ptsToU16]; sep_frame)
    (aligned_alloc_wp_meta_13 hpl hSymCtx hSymSc hinv hgPos hidx hsl hma_mem hk_lt hmeta_eq ?_)
  refine Entails.trans (show _ ⊢
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      (aaMetaRestSep pl st ma g
        (ptsToU64 g.groupAddr .full g.metaAddr ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
         ptsToUninit ptr req ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
         activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
         ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
         HdrRest ∗ sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
         sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
         CtxRest ∗ brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
         protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
         MaRest ∗ sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
         physMem physRem ∗ vaSlotsAt vg slotsRem ∗
         ghostNatMapAuth γ st.allocTable ∗
         sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
         ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
         ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32)) by
    dsimp only [aaMetaRestSep]; sep_frame)
    (aligned_alloc_wp_slack_24 hinv hgPos hidx hsl hptr hptr_al ?_)
  refine Entails.trans ?_ hret
  have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlockWithId γ allocId ptr req := by
    unfold MallocngBlockWithId
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
  unfold mmapOpenHeapSepAt allocMetaStateSepAt
  rw [hgroups_eq, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  dsimp only [aaMetaRestSep]
  exact Entails.trans (by sep_frame) (sepConj_mono_right _ (sepConj_mono_left _ hblk_intro))

private def mallocOpenV4Spec (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (fastSmall : Bool) : V4CallSpec SepProp where
  cc := ccId1_1
  pre := fun args =>
    match args with
    | [.int .w64 reqBv] =>
      let req := reqBv.toNat
      (match fastSmall with
       | false =>
         ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
           Pure.mallocPhysCost req ≤ physBudget ∧ Pure.mallocSlotsCost req ≤ slotsBudget ∧
           4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
           metaShiftGuardAt vg st 25⌝
       | true =>
         ⌜1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
           (∀ sc, SlottedSizeClassChoice req sc → AllocSlotFastSmallPre sc req st physBudget slotsBudget) ∧
           4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 reqBv], [.int .w64 ptr] =>
      let req := reqBv.toNat
      ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
          SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
        ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
    | _, _ => ⌜False⌝

/-- Full V4 `wpFnTerm` proof of `alignedAlloc_l2` for `1 ≤ req < MMAP_THRESHOLD` and
    `align ∈ {1, 2, 4, 8, 16}`. -/
private theorem alignedAlloc_l2_allocas : alignedAlloc_l2.allocas = [] := rfl

private theorem aligned_alloc_wp_entry_0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    {st : Pure.MallocngState} {retiredIds : List Nat}
    {physBudget slotsBudget : Nat} {fastSmall : Bool}
    (hCallMalloc : envCtx.calls 1 1
      (mallocOpenV4Spec vg γ pl st retiredIds physBudget slotsBudget fastSmall))
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25)
    (stackNeed : Nat) (rb : MachineRegs) :
    let alignBv := rb.x0; let reqBv := rb.x1
    let postFn : List Val → SepProp := fun rets =>
      match rets with
      | [.int .w64 ptr] =>
        let align := alignBv.toNat; let req := reqBv.toNat
        ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
            SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
          ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
          mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
      | _ => ⌜False⌝
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg alignedAlloc_l2 ab
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun rets => |==> (allocaRes alignedAlloc_l2.allocas ab ∗ postFn rets))
      (fun out _ => onExit out)
      [.int .w64 alignBv, .int .w64 reqBv] := by
  intro alignBv reqBv postFn
  let mPre : Prop := if fastSmall then
      ∀ sc, SlottedSizeClassChoice reqBv.toNat sc →
        AllocSlotFastSmallPre sc reqBv.toNat st physBudget slotsBudget
    else
      Pure.mallocPhysCost reqBv.toNat ≤ physBudget ∧ Pure.mallocSlotsCost reqBv.toNat ≤ slotsBudget
  have hpre_split :
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb ⊢
      ⌜(alignBv.toNat = 1 ∨ alignBv.toNat = 2 ∨ alignBv.toNat = 4 ∨ alignBv.toNat = 8 ∨ alignBv.toNat = 16) ∧
        1 ≤ reqBv.toNat ∧ reqBv.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧ mPre ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget := by
    cases fastSmall
    · dsimp only [alignedAllocOpenIdSpecAt, mPre, alignBv, reqBv]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ Entails.rfl
    · dsimp only [alignedAllocOpenIdSpecAt, mPre, alignBv, reqBv]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  refine Entails.trans (sepConj_mono_right _ hpre_split) ?_
  refine Entails.trans
    (show _ ⊢ ⌜(alignBv.toNat = 1 ∨ alignBv.toNat = 2 ∨ alignBv.toNat = 4 ∨ alignBv.toNat = 8 ∨ alignBv.toNat = 16) ∧
        1 ≤ reqBv.toNat ∧ reqBv.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧ mPre ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget) by sep_frame)
    (pure_sepConj_elim_left fun ⟨ha, hreq1, hlt, hinv, hmpre, hcap⟩ => ?_)
  have ⟨hand0, hneg_and, _, _⟩ := aa_align_pow2 ha
  -- Block 0 (`align` power-of-2 check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  rw [hand0, hneg_and]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Block 1 (`align + req` overflow / upper bound check)
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  have ⟨hule_not, hule_max⟩ := aa_blk1_bounds ha hlt
  rw [hule_not, hule_max]
  simp only [↓reduceIte, Bool.false_and, Bool.false_eq_true]
  -- Block 2 (`__malloc_replaced == 0`)
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans (show _ ⊢ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
       allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
       ghostNatMapAuth γ st.allocTable ∗
       sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
       ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
       sepList (groupSepAt vg) st.groups) by unfold mmapOpenHeapSepAt; sep_frame)
    (wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id)
      (by change (envCtx.symAddr 0 &&& _) + (envCtx.symAddr 0 &&& _) = _
          rw [hSymRep, page_hi_add_lo, hpl.sym_malloc_replaced]) ?_)
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Block 4 (`align_eff = 16`, `arg0 = req`, call `__libc_malloc_impl`)
  wp_erased_enter_l2
  wp_erased_pure
  have hreq_sub_add : reqBv - 16#64 + 16#64 = reqBv := by bv_omega
  refine Entails.trans ?_ (wpOps_cons_call_1_erased (P := RODataAtomLoaded malloc_size_classesAtom pl)
    (QPost := fun ptr =>
      ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧
          ptr.toNat + reqBv.toNat ≤ 2 ^ 64 ∧
          SlottedOpenIdStepAt vg fastSmall reqBv.toNat physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
        ptsToUninit ptr reqBv.toNat ∗ MallocngBlockWithId γ allocId ptr reqBv.toNat ∗
        mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem)
    hCallMalloc ?_ ?_ ?_)
  · simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    rw [aa_blk4_align_eff ha, hreq_sub_add]
    refine Entails.trans (show _ ⊢ mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget ∗
        RODataAtomLoaded malloc_size_classesAtom pl by unfold mmapOpenHeapSepAt; sep_frame)
      (sepConj_mono_left _ ?_)
    cases fastSmall
    · exact pure_sepConj_intro_left ⟨hreq1, hlt, hinv, hmpre.1, hmpre.2, hcap, hmeta_guard rfl⟩ Entails.rfl
    · exact pure_sepConj_intro_left ⟨hreq1, hlt, hinv, hmpre, hcap⟩ Entails.rfl
  · intro ptr
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    rw [aa_blk4_align_eff ha, hreq_sub_add]
    exact Entails.refl _
  · intro rets hne
    simp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.map, Option.getD, mallocOpenV4Spec]
    cases rets with
    | nil => exact Entails.refl _
    | cons r rs =>
      cases rs with
      | nil =>
        cases r with
        | int w v =>
          cases w
          · exact Entails.refl _
          · exact Entails.refl _
          · exact Entails.refl _
          · exact False.elim (hne v rfl)
        | v128 _ | bool _ => exact Entails.refl _
      | cons _ _ => simp only; exact Entails.refl _
  · intro ptr
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
      sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
      (pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_)
    wp_erased_pure
    wp_erased_term
    rw [show (ptr == 0#64) = false from beq_false_of_ne hptr_nz,
      show Val.int W.w64 reqBv = Val.int W.w64 (BitVec.ofNat 64 reqBv.toNat) from
        congrArg (Val.int W.w64) (BitVec.eq_of_toNat_eq (by simp)).symm,
      aa_blk4_align_eff ha]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_frame)
      (aligned_alloc_wp_after_malloc_5 hpl hSymCtx hSymSc hstep.1 hptr_nz hptr_16 ?_)
    rw [alignedAlloc_l2_allocas]
    dsimp only [allocaRes, allocaResAux, postFn]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ st'')
    refine Entails.trans ?_ (sepExists_intro _ physRem)
    refine Entails.trans ?_ (sepExists_intro _ slotsRem)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, mod_align_of_mod16 hptr_16 ha, hptr_va, hptr_64, hstep⟩
      (by sep_frame)

/-! ## 2b. Dead-Reloc Masking Cert & Lowering Bridge for `aligned_allocAtom` -/

private def alignedAllocMaskedAtom : CodeAtom :=
  { aligned_allocAtom with
    relocs := aligned_allocAtom.relocs.map fun r =>
      if r.offset == 0x90 then { r with target := .sym "__dead_errno_90" false }
      else if r.offset == 0xac then { r with target := .sym "__dead_errno_ac" false }
      else r }

private theorem alignedAllocMasked_cert1 :
    checkArm64Atom alignedAllocMaskedAtom alignedAlloc_ccTable alignedAlloc_hints alignedAlloc_l1 = true := by
  decide +kernel

private theorem alignedAllocMasked_no_tpidr :
    checkAtomNoTpidr alignedAllocMaskedAtom alignedAlloc_hints = true := by
  decide +kernel

private def alignedAllocMaskedPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == "__dead_errno_90" then
        (pl.veneerAt aligned_allocAtom.id 0x90).getD (pl.symAddr "___errno_location")
      else if s == "__dead_errno_ac" then
        (pl.veneerAt aligned_allocAtom.id 0xac).getD (pl.symAddr "___errno_location")
      else pl.symAddr s
    undefWeak := fun s =>
      if s == "__dead_errno_90" || s == "__dead_errno_ac" then
        pl.undefWeak "___errno_location"
      else pl.undefWeak s
    veneerAt := fun aid off =>
      if aid == aligned_allocAtom.id && (off == 0x90 || off == 0xac) then none
      else pl.veneerAt aid off }

private theorem alignedAlloc_relocs_eq :
    aligned_allocAtom.relocs =
      [⟨0x34, .adrpHi21, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x38, .ldst32Lo12, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x40, .adrpHi21, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x44, .ldst32Lo12, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x60, .call26, .sym "__libc_malloc_impl" false, 0⟩,
       ⟨0x90, .call26, .sym "___errno_location" false, 0⟩,
       ⟨0xac, .call26, .sym "___errno_location" false, 0⟩,
       ⟨0x130, .adrpHi21, .sym "__malloc_context" false, 0⟩,
       ⟨0x134, .ldst64Lo12, .sym "__malloc_context" false, 0⟩,
       ⟨0x154, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x158, .addLo12, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a4, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a8, .addLo12, .sym "__malloc_size_classes" false, 0⟩] := by
  decide

private theorem alignedAlloc_masked_relocs_eq :
    alignedAllocMaskedAtom.relocs =
      [⟨0x34, .adrpHi21, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x38, .ldst32Lo12, .sym "__malloc_replaced" false, 0⟩,
       ⟨0x40, .adrpHi21, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x44, .ldst32Lo12, .sym "__aligned_alloc_replaced" false, 0⟩,
       ⟨0x60, .call26, .sym "__libc_malloc_impl" false, 0⟩,
       ⟨0x90, .call26, .sym "__dead_errno_90" false, 0⟩,
       ⟨0xac, .call26, .sym "__dead_errno_ac" false, 0⟩,
       ⟨0x130, .adrpHi21, .sym "__malloc_context" false, 0⟩,
       ⟨0x134, .ldst64Lo12, .sym "__malloc_context" false, 0⟩,
       ⟨0x154, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x158, .addLo12, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a4, .adrpHi21, .sym "__malloc_size_classes" false, 0⟩,
       ⟨0x1a8, .addLo12, .sym "__malloc_size_classes" false, 0⟩] := by
  decide

private theorem alignedAlloc_relocSiteAt_eq_of_ne (off : Nat)
    (h90 : off ≠ 0x90) (hac : off ≠ 0xac) :
    relocSiteAt alignedAllocMaskedAtom.relocs off = relocSiteAt aligned_allocAtom.relocs off := by
  rw [relocSiteAt, relocSiteAt, alignedAlloc_masked_relocs_eq, alignedAlloc_relocs_eq]
  simp only [List.find?, beq_false_of_ne (Ne.symm h90), beq_false_of_ne (Ne.symm hac)]

private theorem alignedAlloc_code_mask (pl : LinkPlacement) :
    CodeAtomLoaded aligned_allocAtom pl ⊢
      CodeAtomLoaded alignedAllocMaskedAtom (alignedAllocMaskedPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hReal' : codeAtomRealizesSlice alignedAllocMaskedAtom (alignedAllocMaskedPl pl) slice = true := by
    rw [← hReal]
    have hAllEq :
        alignedAllocMaskedAtom.relocs.all
          (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ aligned_allocAtom.bytes.length)) =
        aligned_allocAtom.relocs.all
          (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ aligned_allocAtom.bytes.length)) := by
      rw [alignedAlloc_masked_relocs_eq, alignedAlloc_relocs_eq]
      generalize aligned_allocAtom.bytes.length = bl
      rfl
    refine codeAtomRealizesSlice_congr alignedAllocMaskedAtom aligned_allocAtom
      (alignedAllocMaskedPl pl) pl slice rfl rfl rfl hAllEq ?_
    refine codeAtomRealizesWords_congr alignedAllocMaskedAtom aligned_allocAtom
      (alignedAllocMaskedPl pl) pl (pl.atomAddr aligned_allocAtom.id)
      (fun off => by
        unfold relaxableAdrpAddAt
        by_cases h90 : off = 0x90
        · subst h90; decide
        · by_cases hac : off = 0xac
          · subst hac; decide
          · rw [alignedAlloc_relocSiteAt_eq_of_ne off h90 hac]
            cases hR1 : relocSiteAt aligned_allocAtom.relocs off with
            | none => rfl
            | some r1 =>
              by_cases h1 : r1.kind = .adrpHi21
              · have hMem := List.mem_of_find?_eq_some hR1
                have hOff : r1.offset = off := by simpa using List.find?_some hR1
                have hAll : ∀ r ∈ aligned_allocAtom.relocs, r.kind = .adrpHi21 →
                    r.offset = 0x34 ∨ r.offset = 0x40 ∨ r.offset = 0x130 ∨
                    r.offset = 0x154 ∨ r.offset = 0x1a4 := by decide
                have hOffCases := hAll r1 hMem h1
                have hNext : off + 4 ≠ 0x90 ∧ off + 4 ≠ 0xac := by omega
                simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  alignedAlloc_relocSiteAt_eq_of_ne (off + 4) hNext.1 hNext.2]
                rfl
              · simp [h1])
      (fun off => by
        have h1 : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .adrGotPage := by decide
        have h2 : ∀ r ∈ aligned_allocAtom.relocs, r.kind ≠ .adrGotPage := by decide
        have hL : relaxableGotPairAt alignedAllocMaskedAtom off = none := by
          unfold relaxableGotPairAt
          cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
          | none => rfl
          | some r1 =>
            have hb : (r1.kind != .adrGotPage) = true := bne_iff_ne.mpr (h1 r1 (List.mem_of_find?_eq_some hR1))
            simp [hb]
        have hR : relaxableGotPairAt aligned_allocAtom off = none := by
          unfold relaxableGotPairAt
          cases hR2 : relocSiteAt aligned_allocAtom.relocs off with
          | none => rfl
          | some r2 =>
            have hb : (r2.kind != .adrGotPage) = true := bne_iff_ne.mpr (h2 r2 (List.mem_of_find?_eq_some hR2))
            simp [hb]
        exact hL.trans hR.symm)
      (fun off => by
        have h1 : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        have h2 : ∀ r ∈ aligned_allocAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        have hL : relaxableTlsIePairAt alignedAllocMaskedAtom off = none := by
          unfold relaxableTlsIePairAt
          cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
          | none => rfl
          | some r1 =>
            have hb : (r1.kind != .tlsieAdrGottprelPage21) = true := bne_iff_ne.mpr (h1 r1 (List.mem_of_find?_eq_some hR1))
            simp [hb]
        have hR : relaxableTlsIePairAt aligned_allocAtom off = none := by
          unfold relaxableTlsIePairAt
          cases hR2 : relocSiteAt aligned_allocAtom.relocs off with
          | none => rfl
          | some r2 =>
            have hb : (r2.kind != .tlsieAdrGottprelPage21) = true := bne_iff_ne.mpr (h2 r2 (List.mem_of_find?_eq_some hR2))
            simp [hb]
        exact hL.trans hR.symm)
      (fun off rd r1 h => by
        unfold relaxableAdrpAddAt at h
        cases hR1 : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR1] at h
        | some r =>
          have hMem := List.mem_of_find?_eq_some hR1
          have hKind : r.kind = .adrpHi21 := Classical.byContradiction fun hne => by
            simp [hR1, hne] at h
          have hEqR : r1 = r := by
            simp only [hR1, hKind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
            cases hR2 : relocSiteAt alignedAllocMaskedAtom.relocs (off + 4) with
            | none => simp [hR2] at h
            | some r2 =>
              simp only [hR2] at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
              · cases h
          have hAllT : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind = .adrpHi21 →
              r.target = .sym "__malloc_replaced" false ∨
              r.target = .sym "__aligned_alloc_replaced" false ∨
              r.target = .sym "__malloc_context" false ∨
              r.target = .sym "__malloc_size_classes" false := by decide
          rw [hEqR]
          rcases hAllT r hMem hKind with ht | ht | ht | ht <;>
            simp [ht, alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
      (fun off _ _ h => by
        exfalso; unfold relaxableGotPairAt at h
        have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .adrGotPage := by decide
        cases hR : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun off _ _ h => by
        exfalso; unfold relaxableTlsIePairAt at h
        have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs, r.kind ≠ .tlsieAdrGottprelPage21 := by decide
        cases hR : relocSiteAt alignedAllocMaskedAtom.relocs off with
        | none => simp [hR] at h
        | some r => simp [hR, hAll r (List.mem_of_find?_eq_some hR)] at h)
      (fun pc off w0 wElf => by
        by_cases h90 : off = 0x90
        · subst h90
          have hr1 : relocSiteAt alignedAllocMaskedAtom.relocs 0x90 =
              some ⟨0x90, .call26, .sym "__dead_errno_90" false, 0⟩ := by decide
          have hr2 : relocSiteAt aligned_allocAtom.relocs 0x90 =
              some ⟨0x90, .call26, .sym "___errno_location" false, 0⟩ := by decide
          rw [hr1, hr2]
          change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc 0x90 w0 wElf _ = _
          simp [singleRelocRealizesWord, alignedAllocMaskedPl, LinkPlacement.resolveTarget,
            LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
        · by_cases hac : off = 0xac
          · subst hac
            have hr1 : relocSiteAt alignedAllocMaskedAtom.relocs 0xac =
                some ⟨0xac, .call26, .sym "__dead_errno_ac" false, 0⟩ := by decide
            have hr2 : relocSiteAt aligned_allocAtom.relocs 0xac =
                some ⟨0xac, .call26, .sym "___errno_location" false, 0⟩ := by decide
            rw [hr1, hr2]
            change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc 0xac w0 wElf _ = _
            simp [singleRelocRealizesWord, alignedAllocMaskedPl, LinkPlacement.resolveTarget,
              LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
          · rw [alignedAlloc_relocSiteAt_eq_of_ne off h90 hac]
            cases hR : relocSiteAt aligned_allocAtom.relocs off with
            | none => rfl
            | some r =>
              have hMem := List.mem_of_find?_eq_some hR
              have hAllT : ∀ r ∈ aligned_allocAtom.relocs,
                  r.target = .sym "__malloc_replaced" false ∨
                  r.target = .sym "__aligned_alloc_replaced" false ∨
                  r.target = .sym "__libc_malloc_impl" false ∨
                  r.target = .sym "___errno_location" false ∨
                  r.target = .sym "__malloc_context" false ∨
                  r.target = .sym "__malloc_size_classes" false := by decide
              have hTargets := hAllT r hMem
              have hRes : (alignedAllocMaskedPl pl).resolveTarget r.target r.addend =
                  pl.resolveTarget r.target r.addend := by
                rcases hTargets with ht | ht | ht | ht | ht | ht <;>
                  simp [ht, alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
              have hWeak : (alignedAllocMaskedPl pl).isUndefWeakTarget r.target =
                  pl.isUndefWeakTarget r.target := by
                rcases hTargets with ht | ht | ht | ht | ht | ht <;>
                  simp [ht, LinkPlacement.isUndefWeakTarget]
              have hVen : (alignedAllocMaskedPl pl).veneerAt aligned_allocAtom.id off =
                  pl.veneerAt aligned_allocAtom.id off := by
                dsimp only [alignedAllocMaskedPl]
                rw [beq_false_of_ne h90, beq_false_of_ne hac]; rfl
              have hGotSlot : (alignedAllocMaskedPl pl).gotSlot r.target = pl.gotSlot r.target := rfl
              change singleRelocRealizesWord aligned_allocAtom.id (alignedAllocMaskedPl pl) pc off w0 wElf r = _
              unfold singleRelocRealizesWord
              dsimp only
              rw [hRes]
              cases r.kind <;> first | rfl | (rw [hWeak, hVen]) | (rw [hGotSlot]))
      _ _ _ _
  exact pure_sepConj_intro_left hReal' (Entails.refl _)

private theorem alignedAlloc_veneers_mask (pl : LinkPlacement)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none) :
    emp ⊢ AtomVeneersLoaded alignedAllocMaskedAtom (alignedAllocMaskedPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hMem hKind => ?_
  have hAll : ∀ r ∈ alignedAllocMaskedAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x60 ∨ r.offset = 0x90 ∨ r.offset = 0xac := by decide
  rcases hAll r hMem hKind with h | h | h
  · rw [h]; dsimp only [alignedAllocMaskedPl, alignedAllocMaskedAtom]; simpa using hVen60
  · rw [h]; simp [alignedAllocMaskedPl, alignedAllocMaskedAtom]
  · rw [h]; simp [alignedAllocMaskedPl, alignedAllocMaskedAtom]

private theorem aligned_alloc_lower_l2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (mallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hVen60 : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hSymRep : envCtx.symAddr 0 = pl.symAddr "__malloc_replaced")
    (hSymCtx : envCtx.symAddr 2 = pl.symAddr "__malloc_context")
    (hSymSc : envCtx.symAddr 3 = pl.symAddr "__malloc_size_classes")
    (hCallMalloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 mallocStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr aligned_allocAtom.id) ctx envCtx
      alignedAlloc_cc (32 + mallocStack) .sysv
      (FrameChunksAbLayout alignedAlloc_hints.frameSize alignedAlloc_hints.chunks)
      alignedAlloc_l2 := by
  let pl' := alignedAllocMaskedPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded alignedAllocMaskedAtom pl' :=
    Entails.trans hCode (alignedAlloc_code_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded alignedAllocMaskedAtom pl' :=
    Entails.trans (by sep_frame) (alignedAlloc_veneers_mask pl hVen60)
  have hLowerL1 :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl'.atomAddr alignedAllocMaskedAtom.id) ctx envCtx
        alignedAlloc_cc (alignedAlloc_hints.frameSize + mallocStack) .sysv
        (FrameChunksAbLayout alignedAlloc_hints.frameSize alignedAlloc_hints.chunks)
        alignedAlloc_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit alignedAllocMaskedAtom pl' ctx
      alignedAlloc_ccTable alignedAlloc_cc alignedAlloc_hints alignedAlloc_l1 envCtx
      mallocStack (fun _ => mallocStack)
      rfl (fun _ hl => hl) hCode' hVen' alignedAllocMasked_cert1 alignedAllocMasked_no_tpidr
      (fun _ _ => Nat.le_refl _) ?_ ?_ (hSyms := ?_)
    · intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [alignedAlloc_hints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc1_1 := Option.some.inj (hCc.symm.trans rfl)
      subst hCcEq
      have hSigEq : sig = CallSig.c 1 1 mallocStack .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hSigEq
      refine ⟨rfl, ?_⟩
      have hRes : pl'.resolveTarget (.sym "__libc_malloc_impl" false) 0 =
          pl.symAddr "__libc_malloc_impl" := by
        simp [pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hRes]
      exact hCallMalloc spec hCall
    · intro desc hMem
      simp only [alignedAlloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simp [hSymRep, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · simp [hSymCtx, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · intro desc hMem
      simp only [alignedAlloc_hints, List.mem_singleton] at hMem
      subst hMem
      simp [hSymSc, pl', alignedAllocMaskedPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := alignedAlloc_l2) (fnLo := alignedAlloc_l1)
    (hPers := hPers) rfl (Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers alignedAlloc_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    hLowerL1

/-! ## 3. Closed `aligned_alloc` & `posix_memalign` Contracts -/

public section

/-- Core (non-`mremap`, non-`realloc`) closed ID-exposing open-state `AbiCallOk` for
    `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_id_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  let mSpec := mallocOpenV4Spec vg γ pl st retiredIds physBudget slotsBudget fastSmall
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sid =>
        match sid with
        | 0 => pl.symAddr "__malloc_replaced"
        | 2 => pl.symAddr "__malloc_context"
        | 3 => pl.symAddr "__malloc_size_classes"
        | _ => 0#64
      callConvs := alignedAlloc_ccTable
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 1 ∧ sp = mSpec
      callsInd := fun _ _ _ => False }
  have hmalloc := libc_malloc_impl_slotted_id_open_core_ok_at (vg := vg) (γ := γ) hpl deps hctx
    st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall (by omega)
  have hCallMallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 (stackNeed - 32) .sysv) mSpec) := by
    refine fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_1 (stackNeed - 32)) rfl (Nat.le_refl _)
      (fun rb => by
        dsimp only [mSpec, mallocOpenV4Spec, readCallConvArgs, cc1_1, aapcs64CallConv, mallocImplSlottedOpenIdSpecAt]
        exact Entails.refl _)
      (fun rb rb' => by
        dsimp only [mSpec, mallocOpenV4Spec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv,
          mallocImplSlottedOpenIdSpecAt]
        exact Entails.refl _)
      hmalloc
  have hLower := aligned_alloc_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    envCtx (stackNeed - 32) hcode_aa hven_aa_malloc rfl rfl rfl
    (fun spec ⟨_, _, hEq⟩ => by subst hEq; exact hCallMallocFn)
  let baseSpec := alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall
  let augSpec : AbiSpec :=
    { stackNeed := stackNeed
      pre := fun rb => RODataAtomLoaded malloc_size_classesAtom pl ∗ baseSpec.pre rb
      post := baseSpec.post }
  have hAux : AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx augSpec := by
    refine abiCallOk_of_v4_noTpidrWith_rb
      (post := fun rb rets =>
        match rets with
        | [.int .w64 ptr] =>
          let align := rb.x0.toNat; let req := rb.x1.toNat
          ∃ₛ (allocId : Nat) (st'' : Pure.MallocngState) (physRem slotsRem : Nat),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
              SlottedOpenIdStepAt vg fastSmall req physBudget slotsBudget st st'' allocId physRem slotsRem⌝ ∗
            ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
            mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem
        | _ => ⌜False⌝)
      (by dsimp only [augSpec]; omega)
      (fun rb rb' _ => by
        dsimp only [augSpec, baseSpec, alignedAllocOpenIdSpecAt, readCallConvRets, alignedAlloc_cc, Arm64Loc.x0]
        exact Entails.refl _)
      hLower
      (fun rb ab _ => by
        rw [alignedAlloc_l2_allocas]
        dsimp only [augSpec, baseSpec, readCallConvArgs, alignedAlloc_cc, Arm64Loc.x0, Arm64Loc.x1,
          allocaRes, allocaResAux]
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
        exact aligned_alloc_wp_entry_0 hpl rfl rfl rfl (show envCtx.calls 1 1 mSpec from ⟨rfl, rfl, rfl⟩)
          hmeta_guard stackNeed rb)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.dupl_pers (Reaches.mono_pre ?_ (hAux rb0 stackNeed hsp0 (Nat.le_refl _)))
  exact Entails.trans (sepConj_mono_left _ hsc_ro) (by dsimp only [augSpec, baseSpec]; sep_frame)

/-- Closed ID-exposing open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_id_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_post (fun retPc => ?_)
    (aligned_alloc_open_id_core_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc
      st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard rb0 stackNeed hsp0 (Nat.le_refl _))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [alignedAllocOpenIdSpecAt, alignedAllocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hstep.to_step⟩
      (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

/-- Closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocStepSpec, alignedAllocNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  have hlt : rb0.x1.toNat < Pure.MMAP_THRESHOLD := by have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := aligned_alloc_open_core_atom_ok_at (vg := vg) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc
    st retiredIds (physAvail + pe) (slotsAvail + se) 4912 false (by decide)
    (fun _ => hmeta_guard st pe se hinv hcap hP) rb0 4912 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [alignedAllocOpenSpecAt, alignedAllocOpenIdSpecAt]; unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
        1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail + pe ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physAvail + pe) ≤ maxHeapPhysInit vg :=
      ⟨ha, hreq1, hlt, hinv, by omega, by omega, by omega⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x1.toNat hlt
    let pa' := physAvail - Pure.mallocPhysCost rb0.x1.toNat
    let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se rb0.x1.toNat physRem slotsRem hreq1 hlt hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢ MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩
      (sepConj_mono_right _ (sepConj_mono_right _ hfold))

/-- Closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) :=
  aligned_alloc_pq_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc physAvail slotsAvail hslot hmeta_guard

/-- Closed `AbiCallOk` for `aligned_allocAtom` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  have h0 := aligned_alloc_pq_atom_ok_at (vg := vg) (P := fun _ _ _ _ _ => True)
    (Q := fun _ _ _ _ _ => True) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, alignedAllocStepSpec_self] at h0; exact h0

/-- Closed symbol-level `AbiCallOk` for `aligned_alloc` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  rw [hsym_aa]; exact aligned_alloc_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `aligned_alloc(align, req)` on `.gib64` (`stackNeed := 4912`). -/
@[fn_spec "aligned_alloc"]
theorem aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  simpa only [MallocngHeapAt_gib64] using
    aligned_alloc_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail

/-- Generic symbol-level `posix_memalign` lifter (`ptsToUninit memptr 8`). -/
theorem posix_memalign_uninit_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm haa hHeapTpidr

/-- Generic symbol-level `posix_memalign` lifter (`ptsToU64 memptr .full oldVal`). -/
theorem posix_memalign_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack))
    (hHeapTpidr :
      (heap physAvail slotsAvail ⊢
        ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ heap physAvail slotsAvail) ∨
      (SepNoTpidr (heap physAvail slotsAvail) ∧
        ∀ ptr req, SepNoTpidr (block ptr req) ∧
          SepNoTpidr (heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req))) := by
      first
      | exact Or.inl (aa_mallocngHeapPAt_dup_tpidr _ _ _ _ _ _)
      | exact Or.inl (aa_mallocngHeapAt_dup_tpidr _ _ _ _ _)
      | exact Or.inl (mallocngHeap_dup_tpidr _ _ _ _)
      | exact Or.inr ⟨inferInstance, fun _ _ => ⟨inferInstance, inferInstance⟩⟩) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm haa hHeapTpidr

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_uninit_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    physAvail slotsAvail hmeta_guard

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    oldVal physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToUninit memptr 8`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_uninit_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm physAvail slotsAvail

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm oldVal physAvail slotsAvail

end

end VerifiedLibraries.Mallocng
