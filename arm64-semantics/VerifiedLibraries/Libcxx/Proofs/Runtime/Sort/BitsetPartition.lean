/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.BitsetPartitionHelpers
import VerifiedLibraries.Libcxx.Generated.StdBitsetPartitionU16Decomp

/-!
# ProofLib V5 Tier-1 Verification of `std::__1::__bitset_partition<uint16_t*>`

Verifies LLVM 22 `libc++`'s branchless 64-bit block-swap partition routine
(`stdBitsetPartitionU16_l2`, 212 AArch64 instructions, 0 allocas, 0 calls) purely via
ProofLib V5 Tier-1 `BufReaches` (`Mem2RegPlan.empty`), and exports:
- `libcxx_std_bitset_partition_u16_fnSpecAt`
- `libcxx_std_bitset_partition_u16_abi_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdBitsetPartitionU16Decomp

private abbrev bpFn : PromotedFn :=
  promoteFn stdBitsetPartitionU16_l2 Mem2RegPlan.empty

section Phases

variable (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
  (first : BitVec 64) (xs : List (BitVec 16))
  (hVa : first.toNat + 2 * xs.length ≤ 2 ^ 48)
include hVa

/-! ## Phase 5: Final Pivot Swap & Return (`B50`–`B52`) -/

private theorem phase5_B52 {p1 p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16} {lo : Nat}
    (hInv : BitsetPartInv u16Lt xs arr piv lo lo) {arr1 : List (BitVec 16)}
    (hArr1 : arr1 = if lo = 1 then arr else arr.set 0 (arr[lo - 1]'(by have := hInv.2.1; have := hInv.2.2.2.1; omega))) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      52 [.int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first (lo - 1)), .int .w64 p4]
      [] [.init first .full (u16ListBytes arr1)] := by
  have hLen := hInv.1.length_eq; have hLo1 := hInv.2.1; have hLoLen := hInv.2.2.2.1
  have hLen1 : arr1.length = arr.length := by rw [hArr1]; split <;> simp
  have hSwapEq : arr1.set (lo - 1) piv = listSwap arr 0 (lo - 1) := by
    have h0Lt : 0 < arr.length := by omega
    have hkLt : lo - 1 < arr.length := by omega
    have hp0 : arr[0]'h0Lt = piv := hInv.2.2.2.2.1 h0Lt
    rw [hArr1]; by_cases h1 : lo = 1
    · subst h1; simp only [↓reduceIte, Nat.sub_self]; rw [listSwap_self_eq arr h0Lt, list_set_self_of_eq arr h0Lt hp0]
    · simp only [h1, ↓reduceIte]; rw [listSwap_eq_set_set arr h0Lt hkLt, hp0]
  buf_enter; buf_pure
  buf_store 0; · exact bufCell_write_u16List_addr first _ arr1 rfl (by omega) _ (by omega)
  buf_pure; rw [hSwapEq]; exact bitsetPartInv_finish_to_stop hInv

private theorem phase5_B50 {p1 p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16} {lo : Nat}
    (hInv : BitsetPartInv u16Lt xs arr piv lo lo) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      50 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4]
      [] [.init first .full (u16ListBytes arr)] := by
  have hLen := hInv.1.length_eq; have hLo1 := hInv.2.1; have hLoLen := hInv.2.2.2.1
  have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
  buf_enter; buf_pure; buf_branch
  · rename_i hEq
    rw [u16Ptr_sub_two first (by omega)] at hEq ⊢
    have hLoEq : 0 = lo - 1 := (u16Ptr_eq_iff hVa (by omega) (by omega)).mp (by simpa [u16Ptr_zero] using hEq)
    exact phase5_B52 symAddr ab tls first xs hVa hInv (by simp [show lo = 1 by omega])
  · rename_i hNe
    rw [u16Ptr_sub_two first (by omega)] at hNe ⊢
    have h1 : lo ≠ 1 := fun h => hNe (by simpa [u16Ptr_zero] using (u16Ptr_eq_iff hVa (by omega) (by omega)).mpr (by omega : 0 = lo - 1))
    buf_enter
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl (by omega) hBound
    buf_store 0; · exact bufCell_write_u16List_addr first _ arr (u16Ptr_zero first).symm (by omega) _ hBound
    buf_br; exact phase5_B52 symAddr ab tls first xs hVa hInv (by simp [h1])

/-! ## Phase 4A: Single-Sided Left-Bitset Cleanup (`B45`–`B49`) -/

private theorem phase4a_loop_B47 {p1 p4 : BitVec 64} {piv : BitVec 16} {lo : Nat} :
    ∀ (m : Nat) (arr : List (BitVec 16)) (cur : Nat) (lmask : BitVec 64),
      lmask.toNat = m → LeftCleanInv xs arr piv lo cur lmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        47 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
            .int .w64 p4, .int .w64 (u16Ptr first cur), .int .w64 lmask, .int .w64 0xffffffffffffffff#64]
        [] [.init first .full (u16ListBytes arr)] := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro arr cur lmask hmEq hInv
    have hLen := hInv.1.length_eq; have hlNe := hInv.2.2.2.2.1; have hCurLt := hInv.2.2.2.1
    have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    rcases leftCleanInv_step hInv with ⟨hbLt, hLobLe, hCurArr, hLobArr, hDec, hZeroFn, hNeFn⟩
    have hXor := bv64_clz_xor_63 hlNe; have hPtrLob := u16Ptr_add_shl1 first lo (hb64 lmask)
    have hB46 : ∀ arr', arr' = (if cur = lo + hb64 lmask then arr else listSwap arr (lo + hb64 lmask) cur) →
        BufReaches bpFn symAddr ab tls (BitsetStop first xs)
          46 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
              .int .w64 p4, .int .w64 (u16Ptr first cur), .int .w64 lmask, .int .w64 0xffffffffffffffff#64,
              .int .w64 (BitVec.ofNat 64 (hb64 lmask))] [] [.init first .full (u16ListBytes arr')] := by
      intro arr' hArr'; buf_enter; buf_pure; buf_branch
      · rename_i hMask0
        have hFin := hZeroFn (beq_iff_eq.mp hMask0); rw [← hArr'] at hFin
        buf_enter; buf_pure; exact phase5_B50 symAddr ab tls first xs hVa hFin
      · rename_i hMaskNe
        have ⟨hCurPos, hNext⟩ := hNeFn (fun h => hMaskNe (beq_iff_eq.mpr h))
        rw [← hArr'] at hNext; rw [u16Ptr_sub_two first hCurPos]
        exact ih _ (by omega) arr' (cur - 1) _ rfl hNext
    buf_enter; buf_pure; simp only [hXor, hPtrLob]; buf_branch
    · rename_i hEq
      exact hB46 arr (ite_eq_left ((u16Ptr_eq_iff hVa (by omega) (by omega)).mp hEq)).symm
    · rename_i hNe
      have hCurNe : cur ≠ lo + hb64 lmask := fun h => hNe ((u16Ptr_eq_iff hVa (by omega) (by omega)).mpr h)
      buf_enter
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hCurArr hBound
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hLobArr hBound
      buf_store 0; · exact bufCell_write_u16List_addr first _ arr rfl hLobArr _ hBound
      buf_store 0
      · exact bufCell_write_u16List_addr first _ (arr.set (lo + hb64 lmask) arr[cur]) rfl
          (by simp; exact hCurArr) _ (by simp; exact hBound)
      buf_br; rw [(listSwap_eq_set_set arr hLobArr hCurArr).symm]
      exact hB46 _ (ite_eq_right hCurNe).symm

private theorem phase4a_B45 {p1 p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz : Nat} {lmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz 0 lmask 0#64) (hEq : lo + lsz = hi) (hlNe : lmask ≠ 0#64) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      45 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 0#64]
      [] [.init first .full (u16ListBytes arr)] := by
  have ⟨_, hClean⟩ := leftCleanInv_of_block hInv hEq hlNe
  buf_enter; buf_pure; rw [show u16Ptr first lo + (0#64 <<< 1) = u16Ptr first lo by bv_omega]
  exact phase4a_loop_B47 symAddr ab tls first xs hVa lmask.toNat arr (hi - 1) lmask rfl hClean

/-! ## Phase 4B: Single-Sided Right-Bitset Cleanup (`B53`–`B57`) -/

private theorem phase4b_loop_B56 {p1 p4 : BitVec 64} {piv : BitVec 16} {hi : Nat} :
    ∀ (m : Nat) (arr : List (BitVec 16)) (cur : Nat) (rmask : BitVec 64),
      rmask.toNat = m → RightCleanInv xs arr piv cur hi rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        56 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first cur),
            .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 0xffffffffffffffff#64, .int .w64 rmask]
        [] [.init first .full (u16ListBytes arr)] := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro arr cur rmask hmEq hInv
    have hLen := hInv.1.length_eq; have hCur1 := hInv.2.1; have hCurHi := hInv.2.2.1
    have hHiLen := hInv.2.2.2.1; have hrNe := hInv.2.2.2.2.1
    have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    rcases rightCleanInv_step hInv with ⟨hbLt, hCurLe, hCurArr, hHibArr, hDec, hZeroFn, hNeFn⟩
    have hXor := bv64_clz_xor_63 hrNe
    have hPtrHib : u16Ptr first (hi - 1) - (BitVec.ofNat 64 (hb64 rmask) <<< 1) =
        u16Ptr first (hi - 1 - hb64 rmask) := u16Ptr_sub_shl1 first (by omega)
    have hB55 : ∀ arr', arr' = (if cur = hi - 1 - hb64 rmask then arr else listSwap arr cur (hi - 1 - hb64 rmask)) →
        BufReaches bpFn symAddr ab tls (BitsetStop first xs)
          55 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first cur),
              .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 0xffffffffffffffff#64,
              .int .w64 rmask, .int .w64 (BitVec.ofNat 64 (hb64 rmask))] [] [.init first .full (u16ListBytes arr')] := by
      intro arr' hArr'; buf_enter; buf_pure; rw [u16Ptr_add_two]; buf_branch
      · rename_i hMask0
        have hFin := hZeroFn (beq_iff_eq.mp hMask0); rw [← hArr'] at hFin
        exact phase5_B50 symAddr ab tls first xs hVa hFin
      · rename_i hMaskNe
        have hNext := hNeFn (fun h => hMaskNe (beq_iff_eq.mpr h)); rw [← hArr'] at hNext
        exact ih _ (by omega) arr' (cur + 1) _ rfl hNext
    buf_enter; buf_pure; simp only [hXor, hPtrHib]; buf_branch
    · rename_i hEq
      exact hB55 arr (ite_eq_left ((u16Ptr_eq_iff hVa (by omega) (by omega)).mp hEq)).symm
    · rename_i hNe
      have hCurNe : cur ≠ hi - 1 - hb64 rmask := fun h => hNe ((u16Ptr_eq_iff hVa (by omega) (by omega)).mpr h)
      buf_enter
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hCurArr hBound
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hHibArr hBound
      buf_store 0; · exact bufCell_write_u16List_addr first _ arr rfl hHibArr _ hBound
      buf_store 0
      · exact bufCell_write_u16List_addr first _ (arr.set (hi - 1 - hb64 rmask) arr[cur]) rfl
          (by simp; exact hCurArr) _ (by simp; exact hBound)
      buf_br
      rw [show (arr.set (hi - 1 - hb64 rmask) arr[cur]).set cur arr[hi - 1 - hb64 rmask] =
        listSwap arr cur (hi - 1 - hb64 rmask) by rw [List.set_comm _ _ (Ne.symm hCurNe), ← listSwap_eq_set_set arr hCurArr hHibArr]]
      exact hB55 _ (ite_eq_right hCurNe).symm

private theorem phase4b_B53 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz 0#64 rmask) (hEq : lo + lsz + rsz = hi)
    (hR0 : rmask = 0#64 → rsz = 0) (hRNe : rmask ≠ 0#64 → p5 = u16Ptr first (hi - 1)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      53 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 rmask, .int .w64 (BitVec.ofNat 64 lsz)]
      [] [.init first .full (u16ListBytes arr)] := by
  have hAdv := blockPartInv_advance_left hInv
  buf_enter; buf_pure; rw [u16Ptr_add_shl1]; buf_branch
  · rename_i hEq0
    have hr0 := beq_iff_eq.mp hEq0; have hrsz0 := hR0 hr0; subst hr0; subst hrsz0
    have hHiEq : hi = lo + lsz := by omega
    subst hHiEq; exact phase5_B50 symAddr ab tls first xs hVa (blockPartInv_to_bitsetPartInv hAdv)
  · rename_i hNe0
    have hrNe : rmask ≠ 0#64 := fun h => hNe0 (beq_iff_eq.mpr h)
    have hp5 := hRNe hrNe; subst hp5
    have ⟨_, hClean⟩ := rightCleanInv_of_block hAdv (by omega) hrNe
    buf_enter; buf_pure
    exact phase4b_loop_B56 symAddr ab tls first xs hVa rmask.toNat arr (lo + lsz) rmask rfl hClean

/-! ## Phase 3: Tail Block-Swap Loop (`B40`–`B44`) -/

private theorem phase3_B44 {p1 p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {lmask rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz lmask rmask) (hEq : lo + lsz + rsz = hi)
    (hOr : lmask = 0#64 ∨ rmask = 0#64) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      44 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask,
          .int .w64 (BitVec.ofNat 64 rsz), .int .w64 (BitVec.ofNat 64 lsz)]
      [] [.init first .full (u16ListBytes arr)] := by
  have hLo1 := hInv.2.1
  buf_enter; buf_pure; buf_branch
  · rename_i hlEq0
    have hl0 := beq_iff_eq.mp hlEq0; subst hl0
    by_cases hr0 : rmask = 0#64
    · subst hr0; simp only [BEq.refl, ↓reduceIte]
      exact phase4b_B53 symAddr ab tls first xs hVa (blockPartInv_advance_right hInv) (by omega) (fun _ => rfl) (fun h => absurd rfl h)
    · simp only [beq_eq_false_iff_ne.mpr hr0, Bool.false_eq_true, ↓reduceIte]
      rw [show u16Ptr first (hi - 1) - (0#64 <<< 1) = u16Ptr first (hi - 1) by bv_omega]
      exact phase4b_B53 symAddr ab tls first xs hVa hInv hEq (fun h => absurd h hr0) (fun _ => rfl)
  · rename_i hlNe0
    have hlNe : lmask ≠ 0#64 := fun h => hlNe0 (beq_iff_eq.mpr h)
    have hr0 := hOr.resolve_left hlNe; subst hr0; simp only [BEq.refl, ↓reduceIte]
    rw [u16Ptr_sub_shl1 first (by omega), show hi - 1 - rsz = hi - rsz - 1 by omega]
    exact phase4a_B45 symAddr ab tls first xs hVa (blockPartInv_advance_right hInv) (by omega) hlNe

private theorem phase3_swap_B42 {p1 p4 : BitVec 64} {piv : BitVec 16} {lo hi lsz rsz : Nat} :
    ∀ (m : Nat) (arr : List (BitVec 16)) (lmask rmask : BitVec 64),
      lmask.toNat = m → lmask ≠ 0#64 → rmask ≠ 0#64 →
      BlockPartInv xs arr piv lo hi lsz rsz lmask rmask → lo + lsz + rsz = hi →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        42 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
            .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask,
            .int .w64 (BitVec.ofNat 64 rsz), .int .w64 (BitVec.ofNat 64 lsz)]
        [] [.init first .full (u16ListBytes arr)] := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro arr lmask rmask hmEq hlNe hrNe hInv hEq
    have hLen := hInv.1.length_eq; have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have ⟨hbl, hbr, hil, hir, _, hInv'⟩ := blockPartInv_swap_ctz hInv hlNe hrNe
    have hCtzL := bvClz_bvRbit_64_eq_ctz64 lmask; have hCtzR := bvClz_bvRbit_64_eq_ctz64 rmask
    have hPtrL := u16Ptr_add_shl1 first lo (ctz64 lmask)
    have hPtrR : u16Ptr first (hi - 1) - (BitVec.ofNat 64 (ctz64 rmask) <<< 1) =
        u16Ptr first (hi - 1 - ctz64 rmask) := u16Ptr_sub_shl1 first (by omega)
    have hDecL := bv64_and_sub1_toNat_lt hlNe
    buf_enter; buf_pure; simp only [hCtzL, hCtzR, hPtrL, hPtrR]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hil hBound
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hir hBound
    buf_pure; simp only [hPtrL]
    buf_store 0; · exact bufCell_write_u16List_addr first _ arr rfl hil _ hBound
    buf_store 0
    · exact bufCell_write_u16List_addr first _ (arr.set (lo + ctz64 lmask) arr[hi - 1 - ctz64 rmask])
        rfl (by simp; exact hir) _ (by simp; exact hBound)
    buf_pure; rw [(listSwap_eq_set_set arr hil hir).symm]; buf_branch
    · rename_i hr0; exact phase3_B44 symAddr ab tls first xs hVa hInv' hEq (Or.inr (beq_iff_eq.mp hr0))
    · rename_i hrNe'
      have hrNe1 : (rmask - 1#64) &&& rmask ≠ 0#64 := fun h => hrNe' (beq_iff_eq.mpr h)
      buf_enter; buf_pure; buf_branch
      · rename_i hlNe'; exact ih _ (by omega) _ _ _ rfl (by simpa [bne_iff_ne] using hlNe') hrNe1 hInv' hEq
      · rename_i hl0
        have hl0' : (lmask - 1#64) &&& lmask = 0#64 := by
          cases h : ((lmask - 1#64) &&& lmask == 0#64) with
          | true => exact beq_iff_eq.mp h | false => exfalso; exact hl0 (by simp [bne, h])
        exact phase3_B44 symAddr ab tls first xs hVa hInv' hEq (Or.inl hl0')

private theorem phase3_B40 {p1 p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16}
    {lo hi lsz rsz : Nat} {lmask rmask : BitVec 64}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz lmask rmask) (hEq : lo + lsz + rsz = hi) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      40 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask,
          .int .w64 (BitVec.ofNat 64 rsz), .int .w64 (BitVec.ofNat 64 lsz)]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure; buf_branch
  · rename_i hl0; exact phase3_B44 symAddr ab tls first xs hVa hInv hEq (Or.inl (beq_iff_eq.mp hl0))
  · rename_i hlNe'
    have hlNe : lmask ≠ 0#64 := fun h => hlNe' (beq_iff_eq.mpr h)
    buf_enter; buf_pure; buf_branch
    · rename_i hr0; exact phase3_B44 symAddr ab tls first xs hVa hInv hEq (Or.inr (beq_iff_eq.mp hr0))
    · rename_i hrNe'
      exact phase3_swap_B42 symAddr ab tls first xs hVa lmask.toNat arr lmask rmask rfl hlNe
        (fun h => hrNe' (beq_iff_eq.mpr h)) hInv hEq

/-! ## Phase 2: Tail Block Setup & Fill (`B25`–`B39`, `B58`–`B60`) -/

private def TailRCase (first p5 : BitVec 64) (xs arr : List (BitVec 16)) (piv : BitVec 16)
    (lo lsz : Nat) (lmask rCntBv : BitVec 64) : Prop :=
  ((rCntBv = 0xffffffffffffffff#64 ∨ rCntBv = 0#64) ∧ lsz = 0 ∧ lmask = 0#64 ∧
    BitsetPartInv u16Lt xs arr piv lo lo) ∨
  (∃ rCnt hi, rCnt ≤ 64 ∧ rCntBv = BitVec.ofNat 64 rCnt ∧
    lo + lsz + rCnt = hi ∧ p5 = u16Ptr first (hi - 1) ∧
    BlockPartInv xs arr piv lo hi lsz 0 lmask 0#64)

private def TailNeedCase (first p5 : BitVec 64) (xs arr : List (BitVec 16)) (piv : BitVec 16)
    (lo lsz : Nat) (lmask rmask needR rCntBv : BitVec 64) : Prop :=
  (needR = 0#64 ∧ rmask ≠ 0#64 ∧ rCntBv = 64#64 ∧
    ∃ hi, lo + lsz + 64 = hi ∧ p5 = u16Ptr first (hi - 1) ∧
      BlockPartInv xs arr piv lo hi lsz 64 lmask rmask) ∨
  (needR = 1#64 ∧ rmask = 0#64 ∧ TailRCase first p5 xs arr piv lo lsz lmask rCntBv)

private theorem phase2_B58 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo lsz : Nat} {lmask rCntBv : BitVec 64}
    (hCase : (lmask = 0#64 ∧ BitsetPartInv u16Lt xs arr piv (lo + lsz) (lo + lsz)) ∨
      (lmask ≠ 0#64 ∧ rCntBv = 0#64 ∧ ∃ hi, lo + lsz = hi ∧ p5 = u16Ptr first (hi - 1) ∧
          BlockPartInv xs arr piv lo hi lsz 0 lmask 0#64)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      58 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 lmask, .int .w64 rCntBv, .int .w64 (BitVec.ofNat 64 lsz)]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure; buf_branch
  · rename_i hlEq0
    have hl0 : lmask = 0#64 := beq_iff_eq.mp hlEq0
    rcases hCase with ⟨_, hFin⟩ | ⟨hlNe, _⟩
    · subst hl0; buf_enter; buf_pure; rw [u16Ptr_add_shl1]
      exact phase5_B50 symAddr ab tls first xs hVa hFin
    · exact absurd hl0 hlNe
  · rename_i hlNe0
    have hlNe : lmask ≠ 0#64 := fun h => hlNe0 (beq_iff_eq.mpr h)
    rcases hCase with ⟨hl0, _⟩ | ⟨_, hr0, hi, hEq, hp5, hInv⟩
    · exact absurd hl0 hlNe
    · subst hr0; subst hp5; buf_enter; buf_pure
      have hSub0 : u16Ptr first (hi - 1) - (0#64 <<< 1) = u16Ptr first (hi - 1) := by bv_omega
      rw [hSub0]; exact phase4a_B45 symAddr ab tls first xs hVa hInv hEq hlNe

private theorem phase2_fillR_B39 {p1 p4 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi lsz rCnt : Nat} {lmask : BitVec 64}
    (hEq : lo + lsz + rCnt = hi) (hr64 : rCnt ≤ 64) :
    ∀ (rem : Nat) (k : Nat) (rmask : BitVec 64),
      rCnt - k = rem → k < rCnt → BlockPartInv xs arr piv lo hi lsz k lmask rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        39 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
            .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask,
            .int .w64 (BitVec.ofNat 64 rCnt), .int .w64 (BitVec.ofNat 64 k),
            .int .w64 (u16Ptr first (hi - 1 - k)), .int .w64 (BitVec.ofNat 64 lsz)]
        [] [.init first .full (u16ListBytes arr)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k rmask hRemEq hkLt hInv
    have hLen := hInv.1.length_eq; have hLo1 := hInv.2.1; have hHi := hInv.2.2.2.1
    have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have hInv' := blockPartInv_fill_right_step hInv (by omega) (by omega)
    have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by bv_omega
    have hSub2 : u16Ptr first (hi - 1 - k) + 0xfffffffffffffffe#64 = u16Ptr first (hi - 1 - (k + 1)) := by
      rw [u16Ptr_add_neg2 first (by omega), show hi - 1 - k - 1 = hi - 1 - (k + 1) by omega]
    buf_enter; buf_pure
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32, hK1, hSub2]; buf_branch
    · rename_i hNe
      have hk1Ne : k + 1 ≠ rCnt := fun h => by subst h; simp at hNe
      exact ih (rCnt - (k + 1)) (by omega) (k + 1) _ rfl (by omega) hInv'
    · rename_i hEq'
      have hk1Eq : k + 1 = rCnt := by
        have hEqBv : BitVec.ofNat 64 rCnt = BitVec.ofNat 64 (k + 1) := by
          cases h : (BitVec.ofNat 64 rCnt == BitVec.ofNat 64 (k + 1)) with
          | true => exact beq_iff_eq.mp h | false => exfalso; exact hEq' (by simp [bne, h])
        have ht := congrArg BitVec.toNat hEqBv; simp [BitVec.toNat_ofNat] at ht; omega
      refine phase3_B40 symAddr ab tls first xs hVa ?_ hEq
      dsimp only at hInv'
      exact (congrArg (fun n => BlockPartInv xs arr piv lo hi lsz n lmask _) hk1Eq).mp hInv'

private theorem phase2_B37 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo lsz : Nat} {lmask rCntBv : BitVec 64}
    (hCase : TailRCase first p5 xs arr piv lo lsz lmask rCntBv) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      37 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 lmask, .int .w64 rCntBv, .int .w64 (BitVec.ofNat 64 lsz)]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  rcases hCase with ⟨hrNeg, hlsz0, hl0, hFin⟩ | ⟨rCnt, hi, hr64, hrEq, hEq, hp5, hInv⟩
  · subst hlsz0; subst hl0
    have hSlt : rCntBv.slt 1#64 = true := by rcases hrNeg with rfl | rfl <;> decide
    buf_branch
    · exact phase2_B58 symAddr ab tls first xs hVa (Or.inl ⟨rfl, by simpa using hFin⟩)
    · rename_i hF; exact absurd hSlt hF
  · subst hrEq; subst hp5; rw [bv64_ofNat_slt_1 hr64]; buf_branch
    · rename_i hD
      have hr0 : rCnt = 0 := of_decide_eq_true hD; subst hr0
      by_cases hl0 : lmask = 0#64
      · subst hl0; have hAdv := blockPartInv_advance_left hInv
        have hHiEq : hi = lo + lsz := by omega
        subst hHiEq
        exact phase2_B58 symAddr ab tls first xs hVa (Or.inl ⟨rfl, blockPartInv_to_bitsetPartInv hAdv⟩)
      · exact phase2_B58 symAddr ab tls first xs hVa (Or.inr ⟨hl0, rfl, hi, by omega, rfl, hInv⟩)
    · rename_i hD
      have hrPos : 0 < rCnt := by have : rCnt ≠ 0 := fun h => hD (decide_eq_true h); omega
      buf_enter; buf_pure
      have hSub0 : u16Ptr first (hi - 1) = u16Ptr first (hi - 1 - 0) := by simp
      rw [hSub0]
      exact phase2_fillR_B39 symAddr ab tls first xs hVa hEq hr64 rCnt 0 0#64 (by omega) hrPos hInv

private theorem phase2_B36 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo lsz : Nat} {lmask rmask needR rCntBv : BitVec 64}
    (hCase : TailNeedCase first p5 xs arr piv lo lsz lmask rmask needR rCntBv) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      36 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 lmask, .int .w64 rmask,
          .int .w64 (BitVec.ofNat 64 lsz), .int .w64 needR, .int .w64 rCntBv]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  rcases hCase with ⟨hn0, _, hr64, hi, hEq, hp5, hInv⟩ | ⟨hn1, hr0, hSub⟩
  · subst hn0; subst hr64; subst hp5; buf_branch
    · exact phase3_B40 symAddr ab tls first xs hVa hInv hEq
    · rename_i hF; exact absurd rfl hF
  · subst hn1; subst hr0; buf_branch
    · rename_i hT; exact absurd hT (by decide)
    · exact phase2_B37 symAddr ab tls first xs hVa hSub

private theorem phase2_fillL_B33 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi lCnt rsz : Nat} {rmask needR rCntBv : BitVec 64}
    (hl64 : lCnt ≤ 64) (hSum : lo + lCnt + rsz ≤ hi)
    (hNeed : (needR = 0#64 ∧ rmask ≠ 0#64 ∧ rsz = 64 ∧ lo + lCnt + 64 = hi ∧
        rCntBv = 64#64 ∧ p5 = u16Ptr first (hi - 1)) ∨
      (needR = 1#64 ∧ rmask = 0#64 ∧ rsz = 0 ∧
        ∃ rCnt, rCnt ≤ 64 ∧ rCntBv = BitVec.ofNat 64 rCnt ∧
          lo + lCnt + rCnt = hi ∧ p5 = u16Ptr first (hi - 1))) :
    ∀ (rem : Nat) (k : Nat) (lmask : BitVec 64),
      lCnt - k = rem → k < lCnt → BlockPartInv xs arr piv lo hi k rsz lmask rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        33 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
            .int .w64 p4, .int .w64 p5, .int .w64 lmask, .int .w64 rmask,
            .int .w64 (BitVec.ofNat 64 lCnt), .int .w64 needR, .int .w64 rCntBv, .int .w64 (BitVec.ofNat 64 k)]
        [] [.init first .full (u16ListBytes arr)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k lmask hRemEq hkLt hInv
    have hLen := hInv.1.length_eq; have hHi := hInv.2.2.2.1; have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have hInv' := blockPartInv_fill_left_step hInv (by omega) (by omega)
    have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by bv_omega
    buf_enter; buf_pure; rw [u16Ptr_add_shl1]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32, hK1]; buf_branch
    · rename_i hNe
      have hk1Ne : k + 1 ≠ lCnt := fun h => by subst h; simp at hNe
      exact ih (lCnt - (k + 1)) (by omega) (k + 1) _ rfl (by omega) hInv'
    · rename_i hEq'
      have hk1Eq : k + 1 = lCnt := by
        have hEqBv : BitVec.ofNat 64 lCnt = BitVec.ofNat 64 (k + 1) := by
          cases h : (BitVec.ofNat 64 lCnt == BitVec.ofNat 64 (k + 1)) with
          | true => exact beq_iff_eq.mp h | false => exfalso; exact hEq' (by simp [bne, h])
        have ht := congrArg BitVec.toNat hEqBv; simp [BitVec.toNat_ofNat] at ht; omega
      buf_enter; buf_pure; dsimp only at hInv'
      rcases hNeed with ⟨hn0, hrNe, hrsz, hEq64, hr64, hp5⟩ | ⟨hn1, hr0, hrsz, rCnt, hr64, hrEq, hEqR, hp5⟩
      · subst hrsz
        refine phase2_B36 symAddr ab tls first xs hVa (Or.inl ⟨hn0, hrNe, hr64, hi, hEq64, hp5, ?_⟩)
        exact (congrArg (fun n => BlockPartInv xs arr piv lo hi n 64 _ rmask) hk1Eq).mp hInv'
      · subst hrsz; subst hr0
        refine phase2_B36 symAddr ab tls first xs hVa
          (Or.inr ⟨hn1, rfl, Or.inr ⟨rCnt, hi, hr64, hrEq, hEqR, hp5, ?_⟩⟩)
        exact (congrArg (fun n => BlockPartInv xs arr piv lo hi n 0 _ 0#64) hk1Eq).mp hInv'

private theorem phase2_B31 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo lCnt : Nat} {rmask needR rCntBv : BitVec 64} (hl64 : lCnt ≤ 64)
    (hCase : (needR = 0#64 ∧ rmask ≠ 0#64 ∧ rCntBv = 64#64 ∧
        ∃ hi, lo + lCnt + 64 = hi ∧ p5 = u16Ptr first (hi - 1) ∧
          BlockPartInv xs arr piv lo hi 0 64 0#64 rmask) ∨
      (needR = 1#64 ∧ rmask = 0#64 ∧
        (((rCntBv = 0xffffffffffffffff#64 ∨ rCntBv = 0#64) ∧ lCnt = 0 ∧
          BitsetPartInv u16Lt xs arr piv lo lo) ∨
         (∃ rCnt hi, rCnt ≤ 64 ∧ rCntBv = BitVec.ofNat 64 rCnt ∧
          lo + lCnt + rCnt = hi ∧ p5 = u16Ptr first (hi - 1) ∧
          BlockPartInv xs arr piv lo hi 0 0 0#64 0#64)))) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      31 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 rmask, .int .w64 (BitVec.ofNat 64 lCnt),
          .int .w64 needR, .int .w64 rCntBv]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure; rw [bv64_ofNat_slt_1 hl64]; buf_branch
  · rename_i hD
    have hl0 : lCnt = 0 := of_decide_eq_true hD; subst hl0; buf_enter; buf_pure
    rcases hCase with ⟨hn0, hrNe, hr64, hi, hEq, hp5, hInv⟩ | ⟨hn1, hr0, hSub⟩
    · exact phase2_B36 symAddr ab tls first xs hVa (Or.inl ⟨hn0, hrNe, hr64, hi, hEq, hp5, hInv⟩)
    · rcases hSub with ⟨hrNeg, _, hFin⟩ | ⟨rCnt, hi, hr64, hrEq, hEq, hp5, hInv⟩
      · exact phase2_B36 symAddr ab tls first xs hVa (Or.inr ⟨hn1, hr0, Or.inl ⟨hrNeg, rfl, rfl, hFin⟩⟩)
      · exact phase2_B36 symAddr ab tls first xs hVa (Or.inr ⟨hn1, hr0, Or.inr ⟨rCnt, hi, hr64, hrEq, hEq, hp5, hInv⟩⟩)
  · rename_i hD
    have hlPos : 0 < lCnt := by have : lCnt ≠ 0 := fun h => hD (decide_eq_true h); omega
    buf_enter; buf_pure
    rcases hCase with ⟨hn0, hrNe, hr64, hi, hEq, hp5, hInv⟩ | ⟨hn1, hr0, hSub⟩
    · exact phase2_fillL_B33 symAddr ab tls first xs hVa hl64 (by omega)
        (Or.inl ⟨hn0, hrNe, rfl, hEq, hr64, hp5⟩) lCnt 0 0#64 (by omega) hlPos hInv
    · rcases hSub with ⟨_, hl0, _⟩ | ⟨rCnt, hi, hr64, hrEq, hEq, hp5, hInv⟩
      · omega
      · subst hr0
        exact phase2_fillL_B33 symAddr ab tls first xs hVa hl64 (by omega)
          (Or.inr ⟨hn1, rfl, rfl, rCnt, hr64, hrEq, hEq, hp5⟩) lCnt 0 0#64 (by omega) hlPos hInv

private theorem phase2_B30 {p1 p4 p5 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo : Nat} {diffM1 : BitVec 64}
    (hCase : (diffM1 = 0xfffffffffffffffe#64 ∧ BitsetPartInv u16Lt xs arr piv lo lo) ∨
      (diffM1 = 0xffffffffffffffff#64 ∧ BitsetPartInv u16Lt xs arr piv lo lo) ∨
      (∃ rem hi, 1 ≤ rem ∧ rem ≤ 127 ∧ diffM1 = BitVec.ofNat 64 (rem - 1) ∧
        lo + rem = hi ∧ p5 = u16Ptr first (hi - 1) ∧ BlockPartInv xs arr piv lo hi 0 0 0#64 0#64)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      30 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 0#64, .int .w64 diffM1, .int .w64 1#64]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  rcases hCase with ⟨hd, hFin⟩ | ⟨hd, hFin⟩ | ⟨rem, hi, hRem1, hRem127, hd, hEq, hp5, hInv⟩
  · subst hd; exact phase2_B31 symAddr ab tls first xs hVa (lo := lo) (lCnt := 0) (by omega)
      (Or.inr ⟨rfl, rfl, Or.inl ⟨Or.inl rfl, rfl, hFin⟩⟩)
  · subst hd; exact phase2_B31 symAddr ab tls first xs hVa (lo := lo) (lCnt := 0) (by omega)
      (Or.inr ⟨rfl, rfl, Or.inl ⟨Or.inr rfl, rfl, hFin⟩⟩)
  · subst hd
    have hAdd1 : BitVec.ofNat 64 (rem - 1) + 1#64 = BitVec.ofNat 64 rem := by
      have : rem = (rem - 1) + 1 := by omega
      rw [this]; bv_omega
    rw [hAdd1, bv64_halve_nonneg hRem127, bv64_ofNat_sub_ofNat (Nat.div_le_self rem 2) (by omega)]
    exact phase2_B31 symAddr ab tls first xs hVa (lo := lo) (lCnt := rem / 2) (by omega)
      (Or.inr ⟨rfl, rfl, Or.inr ⟨rem - rem / 2, hi, by omega, rfl, by omega, hp5, hInv⟩⟩)

private theorem phase2_B25 {p1 p4 p5 diffBytes : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo : Nat}
    (hCase : (diffBytes = 0xfffffffffffffffc#64 ∧ BitsetPartInv u16Lt xs arr piv lo lo) ∨
      (diffBytes = 0xfffffffffffffffe#64 ∧ BitsetPartInv u16Lt xs arr piv lo lo) ∨
      (∃ rem hi, 1 ≤ rem ∧ rem ≤ 127 ∧ diffBytes = BitVec.ofNat 64 (2 * (rem - 1)) ∧
        lo + rem = hi ∧ p5 = u16Ptr first (hi - 1) ∧ BlockPartInv xs arr piv lo hi 0 0 0#64 0#64)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      25 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 diffBytes]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  rcases hCase with ⟨hd, hFin⟩ | ⟨hd, hFin⟩ | ⟨rem, hi, hRem1, hRem127, hd, hEq, hp5, hInv⟩
  · subst hd; exact phase2_B30 symAddr ab tls first xs hVa (Or.inl ⟨rfl, hFin⟩)
  · subst hd; exact phase2_B30 symAddr ab tls first xs hVa (Or.inr (Or.inl ⟨rfl, hFin⟩))
  · subst hd; rw [bv64_asr1_two_mul (rem - 1) (by omega)]
    exact phase2_B30 symAddr ab tls first xs hVa (Or.inr (Or.inr ⟨rem, hi, hRem1, hRem127, rfl, hEq, hp5, hInv⟩))

private theorem phase2_B26 {p1 p4 p5 diffBytes lmask rmask : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi lsz rsz : Nat}
    (hInv : BlockPartInv xs arr piv lo hi lsz rsz lmask rmask) (hRem127 : hi - lo ≤ 127)
    (hLsz : (lmask = 0#64 ∧ lsz = 0) ∨ (lmask ≠ 0#64 ∧ lsz = 64))
    (hRsz : (rmask = 0#64 ∧ rsz = 0) ∨ (rmask ≠ 0#64 ∧ rsz = 64))
    (hAtLeastOne : lmask = 0#64 ∨ rmask = 0#64)
    (hDiff : (lo = hi ∧ diffBytes = 0xfffffffffffffffe#64) ∨
      (lo < hi ∧ diffBytes = BitVec.ofNat 64 (2 * (hi - lo - 1)) ∧ p5 = u16Ptr first (hi - 1))) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      26 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo),
          .int .w64 p4, .int .w64 p5, .int .w64 lmask, .int .w64 rmask, .int .w64 diffBytes]
      [] [.init first .full (u16ListBytes arr)] := by
  have hSum : lo + lsz + rsz ≤ hi := hInv.2.2.1
  buf_enter; buf_pure; buf_branch
  · rename_i hOr0
    have hBoth0 : lmask = 0#64 ∧ rmask = 0#64 := by
      have heq : lmask ||| rmask = 0#64 := beq_iff_eq.mp hOr0
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
        (have hb := congrArg (fun x => x.getLsbD i) heq; simp [BitVec.getLsbD_or] at hb; simp [hb])
    rcases hBoth0 with ⟨hl0, hr0⟩; subst hl0; subst hr0
    have hlsz0 : lsz = 0 := hLsz.elim And.right (fun h => absurd rfl h.1)
    have hrsz0 : rsz = 0 := hRsz.elim And.right (fun h => absurd rfl h.1)
    subst hlsz0; subst hrsz0
    have hNeed1 : (if (0#64 != 0#64) = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 = 1#64 := by decide
    rw [hNeed1]
    rcases hDiff with ⟨hEq, hd⟩ | ⟨hLt, hd, hp5⟩
    · subst hEq; subst hd; exact phase2_B30 symAddr ab tls first xs hVa (Or.inr (Or.inl ⟨rfl, blockPartInv_to_bitsetPartInv hInv⟩))
    · subst hd; rw [bv64_asr1_two_mul (hi - lo - 1) (by omega)]
      exact phase2_B30 symAddr ab tls first xs hVa (Or.inr (Or.inr ⟨hi - lo, hi, by omega, hRem127, rfl, by omega, hp5, hInv⟩))
  · rename_i hOrNe
    have hNotBoth0 : lmask ≠ 0#64 ∨ rmask ≠ 0#64 := by
      by_cases hl : lmask = 0#64
      · right; intro hr; apply hOrNe; subst hl; subst hr; decide
      · left; exact hl
    have hGe64 : 64 ≤ hi - lo := by
      rcases hNotBoth0 with hlNe | hrNe
      · have h64 : lsz = 64 := hLsz.elim (fun h => absurd h.1 hlNe) And.right; omega
      · have h64 : rsz = 64 := hRsz.elim (fun h => absurd h.1 hrNe) And.right; omega
    rcases hDiff with ⟨hEq, _⟩ | ⟨hLt, hd, hp5⟩
    · omega
    · subst hd; rw [bv64_asr1_two_mul (hi - lo - 1) (by omega)]
      buf_enter; buf_pure
      rw [bv64_ofNat_sub_ofNat (a := hi - lo - 1) (b := 63) (by omega) (by omega), show hi - lo - 1 - 63 = hi - lo - 64 by omega]
      buf_branch
      · rename_i hl0
        have hlEq0 : lmask = 0#64 := beq_iff_eq.mp hl0; subst hlEq0
        have hrNe : rmask ≠ 0#64 := hNotBoth0.resolve_left (fun h => h rfl)
        have hlsz0 : lsz = 0 := hLsz.elim And.right (fun h => absurd rfl h.1)
        have hrsz64 : rsz = 64 := hRsz.elim (fun h => absurd h.1 hrNe) And.right
        subst hlsz0; subst hrsz64
        simp only [bne_iff_ne.mpr hrNe, ↓reduceIte]
        exact phase2_B31 symAddr ab tls first xs hVa (lo := lo) (lCnt := hi - lo - 64) (by omega)
          (Or.inl ⟨rfl, hrNe, rfl, hi, by omega, hp5, hInv⟩)
      · rename_i hlNe'
        have hlNe : lmask ≠ 0#64 := fun h => hlNe' (beq_iff_eq.mpr h)
        have hr0 : rmask = 0#64 := hAtLeastOne.resolve_left hlNe; subst hr0
        have hlsz64 : lsz = 64 := hLsz.elim (fun h => absurd h.1 hlNe) And.right
        have hrsz0 : rsz = 0 := hRsz.elim And.right (fun h => absurd rfl h.1)
        subst hlsz64; subst hrsz0
        have hNeed1 : (if (0#64 != 0#64) = true then (0#32 : BitVec 32) else 1#32).zeroExtend 64 = 1#64 := by decide
        rw [hNeed1]; buf_enter; buf_pure; buf_branch
        · exact phase2_B37 symAddr ab tls first xs hVa (lsz := 64)
            (Or.inr ⟨hi - lo - 64, hi, by omega, rfl, by omega, hp5, hInv⟩)
        · rename_i hF; exact absurd (by decide) hF

/-! ## Phase 1: Bulk 64-Element Block-Swap Loop (`B12`–`B24`) -/

private theorem phase1_fillL_B16 {p1 p4 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi rsz : Nat} {rmask : BitVec 64} (hSpan : 128 ≤ hi - lo)
    (hCont : ∀ lmask', BlockPartInv xs arr piv lo hi 64 rsz lmask' rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        17 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
            .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
            .int .w64 lmask', .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
        [] [.init first .full (u16ListBytes arr)]) :
    ∀ (rem : Nat) (k : Nat) (lmask : BitVec 64),
      64 - k = rem → k < 64 →
      BlockPartInv xs arr piv lo hi k rsz lmask rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        16 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
            .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
            .int .w64 lmask, .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64,
            .int .w64 (BitVec.ofNat 64 k)]
        [] [.init first .full (u16ListBytes arr)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k lmask hRemEq hkLt hInv
    have hLen := hInv.1.length_eq; have hHi := hInv.2.2.2.1; have hRsz64 := hInv.2.2.2.2.2.1
    have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have hInv' := blockPartInv_fill_left_step hInv hkLt (by omega)
    have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by bv_omega
    buf_enter; buf_pure; rw [u16Ptr_add_shl1]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32, hK1]; buf_branch
    · rename_i hNe
      exact ih (64 - (k + 1)) (by omega) (k + 1) _ rfl (by have : k + 1 ≠ 64 := fun h => (by rw [h] at hNe; simp at hNe); omega) hInv'
    · rename_i hEq'
      have hk63 : k = 63 := by
        have hEqBv : BitVec.ofNat 64 (k + 1) = 0x40#64 := by
          cases h : (BitVec.ofNat 64 (k + 1) == 0x40#64) with | true => exact beq_iff_eq.mp h | false => exact absurd (by simp [bne, h]) hEq'
        have ht := congrArg BitVec.toNat hEqBv; simp [BitVec.toNat_ofNat] at ht; omega
      subst hk63; exact hCont _ hInv'

private theorem phase1_fillR_B19 {p1 p4 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi : Nat} {lmask : BitVec 64} (hSpan : 128 ≤ hi - lo)
    (hCont : ∀ rmask', BlockPartInv xs arr piv lo hi 64 64 lmask rmask' →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        20 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4,
            .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask', .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
        [] [.init first .full (u16ListBytes arr)]) :
    ∀ (rem : Nat) (k : Nat) (rmask : BitVec 64), 64 - k = rem → k < 64 → BlockPartInv xs arr piv lo hi 64 k lmask rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        19 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4,
            .int .w64 (u16Ptr first (hi - 1)), .int .w64 lmask, .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64,
            .int .w64 (u16Ptr first (hi - 1 - k)), .int .w64 (BitVec.ofNat 64 k)]
        [] [.init first .full (u16ListBytes arr)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro k rmask hRemEq hkLt hInv
    have hLen := hInv.1.length_eq; have hLo1 := hInv.2.1; have hHi := hInv.2.2.2.1
    have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have hInv' := blockPartInv_fill_right_step hInv hkLt (by omega)
    have hK1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by bv_omega
    have hSub2 : u16Ptr first (hi - 1 - k) + 0xfffffffffffffffe#64 = u16Ptr first (hi - 1 - (k + 1)) := by
      rw [u16Ptr_add_neg2 first (by omega), show hi - 1 - k - 1 = hi - 1 - (k + 1) by omega]
    buf_enter; buf_pure
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32, hK1, hSub2]; buf_branch
    · rename_i hNe
      exact ih (64 - (k + 1)) (by omega) (k + 1) _ rfl (by have : k + 1 ≠ 64 := fun h => (by rw [h] at hNe; simp at hNe); omega) hInv'
    · rename_i hEq'
      have hk63 : k = 63 := by
        have hEqBv : BitVec.ofNat 64 (k + 1) = 0x40#64 := by
          cases h : (BitVec.ofNat 64 (k + 1) == 0x40#64) with | true => exact beq_iff_eq.mp h | false => exact absurd (by simp [bne, h]) hEq'
        have ht := congrArg BitVec.toNat hEqBv; simp [BitVec.toNat_ofNat] at ht; omega
      subst hk63; exact hCont _ hInv'

private theorem phase1_swap_B22 {p1 p4 : BitVec 64} {piv : BitVec 16} {lo hi : Nat}
    (hCont : ∀ arr' lmask' rmask',
      BlockPartInv xs arr' piv lo hi 64 64 lmask' rmask' →
      (lmask' = 0#64 ∨ rmask' = 0#64) →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        13 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
            .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
            .int .w64 lmask', .int .w64 rmask', .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
        [] [.init first .full (u16ListBytes arr')]) :
    ∀ (m : Nat) (arr : List (BitVec 16)) (lmask rmask : BitVec 64),
      lmask.toNat = m → lmask ≠ 0#64 → rmask ≠ 0#64 →
      BlockPartInv xs arr piv lo hi 64 64 lmask rmask →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        22 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
            .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
            .int .w64 lmask, .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
        [] [.init first .full (u16ListBytes arr)] := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro arr lmask rmask hmEq hlNe hrNe hInv
    have hLen := hInv.1.length_eq; have hBound : 2 * arr.length ≤ 2 ^ 64 := by omega
    have ⟨hbl, hbr, hil, hir, _, hInv'⟩ := blockPartInv_swap_ctz hInv hlNe hrNe
    have hCtzL := bvClz_bvRbit_64_eq_ctz64 lmask; have hCtzR := bvClz_bvRbit_64_eq_ctz64 rmask
    have hPtrL := u16Ptr_add_shl1 first lo (ctz64 lmask)
    have hPtrR : u16Ptr first (hi - 1) - (BitVec.ofNat 64 (ctz64 rmask) <<< 1) =
        u16Ptr first (hi - 1 - ctz64 rmask) := u16Ptr_sub_shl1 first (by omega)
    have hDecL := bv64_and_sub1_toNat_lt hlNe
    buf_enter; buf_pure; simp only [hCtzL, hCtzR, hPtrL, hPtrR]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hil hBound
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full arr rfl hir hBound
    buf_pure; simp only [hPtrL]
    buf_store 0; · exact bufCell_write_u16List_addr first _ arr rfl hil _ hBound
    buf_store 0
    · exact bufCell_write_u16List_addr first _
        (arr.set (lo + ctz64 lmask) arr[hi - 1 - ctz64 rmask]) rfl (by simp; exact hir) _ (by simp; exact hBound)
    buf_pure
    rw [(listSwap_eq_set_set arr hil hir).symm]
    buf_branch
    · rename_i hr0; exact hCont _ _ _ hInv' (Or.inr (beq_iff_eq.mp hr0))
    · rename_i hrNe'
      have hrNe1 : (rmask - 1#64) &&& rmask ≠ 0#64 := fun h => hrNe' (beq_iff_eq.mpr h)
      buf_enter; buf_pure; buf_branch
      · rename_i hlNe'
        exact ih _ (by omega) _ _ _ rfl (by simpa [bne_iff_ne] using hlNe') hrNe1 hInv'
      · rename_i hl0
        have hl0' : (lmask - 1#64) &&& lmask = 0#64 := by
          cases h : ((lmask - 1#64) &&& lmask == 0#64) with
          | true => exact beq_iff_eq.mp h | false => exfalso; exact hl0 (by simp [bne, h])
        buf_enter; buf_pure; exact hCont _ _ _ hInv' (Or.inl hl0')

private theorem phase1_outer_B14 {p1 p4 : BitVec 64} {piv : BitVec 16} :
    ∀ (span : Nat) (arr : List (BitVec 16)) (lo hi lsz rsz : Nat) (lmask rmask : BitVec 64),
      hi - lo = span → 128 ≤ span →
      BlockPartInv xs arr piv lo hi lsz rsz lmask rmask →
      ((lmask = 0#64 ∧ lsz = 0) ∨ (lmask ≠ 0#64 ∧ lsz = 64)) →
      ((rmask = 0#64 ∧ rsz = 0) ∨ (rmask ≠ 0#64 ∧ rsz = 64)) →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        14 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
            .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
            .int .w64 lmask, .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
        [] [.init first .full (u16ListBytes arr)] := by
  intro span; induction span using Nat.strongRecOn with
  | ind span ih =>
    intro arr lo hi lsz rsz lmask rmask hSpanEq hGe128 hInv hLsz hRsz
    have hLo1 := hInv.2.1; have hHiLen := hInv.2.2.2.1
    -- Shared continuation at B13 (advances exhausted block(s), checks remaining distance)
    have hB13 : ∀ arr1 lm1 rm1,
        BlockPartInv xs arr1 piv lo hi 64 64 lm1 rm1 → (lm1 = 0#64 ∨ rm1 = 0#64) →
        BufReaches bpFn symAddr ab tls (BitsetStop first xs)
          13 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
              .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1)),
              .int .w64 lm1, .int .w64 rm1, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
          [] [.init first .full (u16ListBytes arr1)] := by
      intro arr1 lm1 rm1 hInv1 hOr1
      buf_enter; buf_pure
      let lo' := if lm1 = 0#64 then lo + 64 else lo
      let hi' := if rm1 = 0#64 then hi - 64 else hi
      let lsz' := if lm1 = 0#64 then 0 else 64
      let rsz' := if rm1 = 0#64 then 0 else 64
      have hPtrLo' : u16Ptr first lo + (if (lm1 == 0#64) = true then 0x80#64 else 0#64) = u16Ptr first lo' := by
        dsimp only [lo']; by_cases hl : lm1 = 0#64
        · simp [hl, u16Ptr_add_128]
        · simp [hl, beq_eq_false_iff_ne.mpr hl]
      have hPtrHi' : u16Ptr first (hi - 1) + (if (rm1 == 0#64) = true then 0xffffffffffffff80#64 else 0#64) =
          u16Ptr first (hi' - 1) := by
        dsimp only [hi']; by_cases hr : rm1 = 0#64
        · simp only [hr, BEq.refl, ↓reduceIte]; rw [u16Ptr_add_neg128 first (by omega), show hi - 1 - 64 = hi - 64 - 1 by omega]
        · simp [hr, beq_eq_false_iff_ne.mpr hr]
      have hInv' : BlockPartInv xs arr1 piv lo' hi' lsz' rsz' lm1 rm1 := by
        dsimp only [lo', hi', lsz', rsz']
        by_cases hl : lm1 = 0#64 <;> by_cases hr : rm1 = 0#64
        · subst hl; subst hr; simp only [↓reduceIte]; exact blockPartInv_advance_right (blockPartInv_advance_left hInv1)
        · subst hl; simp only [↓reduceIte, hr]; exact blockPartInv_advance_left hInv1
        · subst hr; simp only [↓reduceIte, hl]; exact blockPartInv_advance_right hInv1
        · exfalso; exact hOr1.elim hl hr
      have hLsz' : (lm1 = 0#64 ∧ lsz' = 0) ∨ (lm1 ≠ 0#64 ∧ lsz' = 64) := by dsimp only [lsz']; by_cases hl : lm1 = 0#64 <;> simp [hl]
      have hRsz' : (rm1 = 0#64 ∧ rsz' = 0) ∨ (rm1 ≠ 0#64 ∧ rsz' = 64) := by dsimp only [rsz']; by_cases hr : rm1 = 0#64 <;> simp [hr]
      have hLtSpan : hi' - lo' < span := by
        dsimp only [lo', hi']; by_cases hl : lm1 = 0#64 <;> by_cases hr : rm1 = 0#64 <;> try (simp [hl, hr]; omega)
        exfalso; exact hOr1.elim hl hr
      have hLoLeHi' : lo' ≤ hi' := by dsimp only [lo', hi']; split <;> split <;> omega
      have hLo1' : 1 ≤ lo' := hInv'.2.1
      rw [hPtrLo', hPtrHi']
      by_cases hEq' : lo' = hi'
      · rw [show u16Ptr first (hi' - 1) - u16Ptr first lo' = 0xfffffffffffffffe#64 by
          rw [← hEq', show lo' = (lo' - 1) + 1 by omega, Nat.add_sub_cancel]; exact u16Ptr_sub_succ first (lo' - 1)]
        buf_branch
        · exact phase2_B26 symAddr ab tls first xs hVa hInv' (by omega) hLsz' hRsz' hOr1 (Or.inl ⟨hEq', rfl⟩)
        · rename_i hF; exact absurd (by decide) hF
      · rw [u16Ptr_sub_ge first (by omega), show hi' - 1 - lo' = hi' - lo' - 1 by omega, bv64_two_mul_sle_252 (by omega)]
        buf_branch
        · rename_i hD
          exact phase2_B26 symAddr ab tls first xs hVa hInv' (by have := of_decide_eq_true hD; omega)
            hLsz' hRsz' hOr1 (Or.inr ⟨by omega, rfl, rfl⟩)
        · rename_i hD
          exact ih (hi' - lo') hLtSpan arr1 lo' hi' lsz' rsz' lm1 rm1 rfl
            (by have : ¬(hi' - lo' - 1 ≤ 126) := fun h => hD (decide_eq_true h); omega) hInv' hLsz' hRsz'
    -- Continuation at B20 (swap loop → B13)
    have hB20 : ∀ lm1 rm1, BlockPartInv xs arr piv lo hi 64 64 lm1 rm1 →
        BufReaches bpFn symAddr ab tls (BitsetStop first xs)
          20 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4,
              .int .w64 (u16Ptr first (hi - 1)), .int .w64 lm1, .int .w64 rm1, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
          [] [.init first .full (u16ListBytes arr)] := by
      intro lm1 rm1 hInv1; buf_enter; buf_pure; buf_branch
      · rename_i hl0; exact hB13 arr lm1 rm1 hInv1 (Or.inl (beq_iff_eq.mp hl0))
      · rename_i hlNe'
        buf_enter; buf_pure; buf_branch
        · rename_i hr0; exact hB13 arr lm1 rm1 hInv1 (Or.inr (beq_iff_eq.mp hr0))
        · rename_i hrNe'
          exact phase1_swap_B22 symAddr ab tls first xs hVa hB13 lm1.toNat arr lm1 rm1 rfl
            (fun h => hlNe' (beq_iff_eq.mpr h)) (fun h => hrNe' (beq_iff_eq.mpr h)) hInv1
    -- Continuation at B17 (fill right if needed → B20)
    have hB17 : ∀ lm1, BlockPartInv xs arr piv lo hi 64 rsz lm1 rmask →
        BufReaches bpFn symAddr ab tls (BitsetStop first xs)
          17 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4,
              .int .w64 (u16Ptr first (hi - 1)), .int .w64 lm1, .int .w64 rmask, .int .w64 0x80#64, .int .w64 0xffffffffffffff80#64]
          [] [.init first .full (u16ListBytes arr)] := by
      intro lm1 hInv1; buf_enter; buf_pure; buf_branch
      · rename_i hrNe'
        have hrsz64 : rsz = 64 := hRsz.elim (fun h => absurd h.1 (by simpa [bne_iff_ne] using hrNe')) And.right
        subst hrsz64; exact hB20 lm1 rmask hInv1
      · rename_i hr0'
        have hr0 : rmask = 0#64 := by cases h : (rmask == 0#64) with | true => exact beq_iff_eq.mp h | false => exact absurd (by simp [bne, h]) hr0'
        have hrsz0 : rsz = 0 := hRsz.elim And.right (fun h => absurd hr0 h.1)
        subst hr0; subst hrsz0; buf_enter; buf_pure
        rw [show u16Ptr first (hi - 1) = u16Ptr first (hi - 1 - 0) by simp]
        exact phase1_fillR_B19 symAddr ab tls first xs hVa (by omega) (hB20 lm1) 64 0 0#64 rfl (by omega) hInv1
    -- Entry B14 (fill left if needed → B17)
    buf_enter; buf_pure; buf_branch
    · rename_i hlNe'
      have hlsz64 : lsz = 64 := hLsz.elim (fun h => absurd h.1 (by simpa [bne_iff_ne] using hlNe')) And.right
      subst hlsz64; exact hB17 lmask hInv
    · rename_i hl0'
      have hl0 : lmask = 0#64 := by cases h : (lmask == 0#64) with | true => exact beq_iff_eq.mp h | false => exact absurd (by simp [bne, h]) hl0'
      have hlsz0 : lsz = 0 := hLsz.elim And.right (fun h => absurd hl0 h.1)
      subst hl0; subst hlsz0; buf_enter; buf_pure
      exact phase1_fillL_B16 symAddr ab tls first xs hVa (by omega) hB17 64 0 0#64 rfl (by omega) hInv

private theorem phase1_B12 {p1 p4 : BitVec 64} {arr : List (BitVec 16)}
    {piv : BitVec 16} {lo hi : Nat} (hSpan : 128 ≤ hi - lo)
    (hInv : BlockPartInv xs arr piv lo hi 0 0 0#64 0#64) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      12 [.int .w64 first, .int .w64 p1, .int .w64 (piv.zeroExtend 64),
          .int .w64 (u16Ptr first lo), .int .w64 p4, .int .w64 (u16Ptr first (hi - 1))]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  exact phase1_outer_B14 symAddr ab tls first xs hVa (hi - lo) arr lo hi 0 0 0#64 0#64
    rfl hSpan hInv (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)

/-! ## Phase 0: Initial Entry, Sentinel Scans, & First Swap (`B0`–`B11`) -/

private theorem phase0_B11 {p4 : BitVec 64} {arr : List (BitVec 16)} {piv : BitVec 16} {lo hi : Nat}
    (hCase : (lo = hi + 1 ∧ BitsetPartInv u16Lt xs arr piv lo lo) ∨
      (lo ≤ hi ∧ BlockPartInv xs arr piv lo hi 0 0 0#64 0#64)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      11 [.int .w64 first, .int .w64 (u16Ptr first hi), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo), .int .w64 p4]
      [] [.init first .full (u16ListBytes arr)] := by
  buf_enter; buf_pure
  rcases hCase with ⟨hLoEq, hFin⟩ | ⟨hLoLe, hBlk⟩
  · subst hLoEq; rw [u16Ptr_sub_two_sub_succ]; buf_branch
    · exact phase2_B25 symAddr ab tls first xs hVa (Or.inl ⟨rfl, hFin⟩)
    · rename_i hF; exact absurd (by decide) hF
  · have hLo1 := hBlk.2.1; have hHiLen := hBlk.2.2.2.1
    rw [u16Ptr_sub_two first (by omega)]
    by_cases hEq : lo = hi
    · subst hEq
      rw [show u16Ptr first (lo - 1) - u16Ptr first lo = 0xfffffffffffffffe#64 by
        rw [show lo = (lo - 1) + 1 by omega, Nat.add_sub_cancel]; exact u16Ptr_sub_succ first (lo - 1)]
      buf_branch
      · exact phase2_B25 symAddr ab tls first xs hVa (Or.inr (Or.inl ⟨rfl, blockPartInv_to_bitsetPartInv hBlk⟩))
      · rename_i hF; exact absurd (by decide) hF
    · rw [u16Ptr_sub_ge first (by omega), show hi - 1 - lo = hi - lo - 1 by omega, bv64_two_mul_slt_253 (by omega)]
      buf_branch
      · rename_i hD
        exact phase2_B25 symAddr ab tls first xs hVa
          (Or.inr (Or.inr ⟨hi - lo, hi, by omega, by have := of_decide_eq_true hD; omega, rfl, by omega, rfl, hBlk⟩))
      · rename_i hD
        exact phase1_B12 symAddr ab tls first xs hVa (by have : ¬(hi - lo - 1 ≤ 126) := fun h => hD (decide_eq_true h); omega) hBlk

private theorem phase0_B9 {piv : BitVec 16} {lo r : Nat}
    (hLen2 : 2 ≤ xs.length) (hPiv : xs[0]'(by omega) = piv) (hLo1 : 1 ≤ lo) (hLoN : lo ≤ xs.length) (hrN : r ≤ xs.length)
    (hL : ∀ i, 1 ≤ i → i < lo → (hi' : i < xs.length) → xs[i]'hi' ≤ piv)
    (hCase : (lo = xs.length ∧ r = xs.length) ∨
      (lo < xs.length ∧ r = lo - 1 ∧ ∀ j, lo ≤ j → (hj : j < xs.length) → piv < xs[j]'hj) ∨
      (∃ (hlo : lo < xs.length) (hr : r < xs.length), lo < r ∧ piv < xs[lo]'hlo ∧ xs[r]'hr ≤ piv ∧
        ∀ j, r < j → (hj : j < xs.length) → piv < xs[j]'hj)) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      9 [.int .w64 first, .int .w64 (u16Ptr first r), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo)]
      [] [.init first .full (u16ListBytes xs)] := by
  have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
  buf_enter; buf_pure; buf_branch
  · rename_i hUle
    have hrLeLo := (u16Ptr_ule_iff hVa hrN hLoN).mp hUle
    rcases hCase with ⟨rfl, rfl⟩ | ⟨hLoLt, hrEq, hR⟩ | ⟨_, _, hLt, _⟩
    · exact phase0_B11 symAddr ab tls first xs hVa (Or.inr ⟨Nat.le_refl _,
        blockPartInv_of_empty (List.Perm.refl xs) hLo1 (Nat.le_refl _) (Nat.le_refl _) (fun _ => hPiv) hL (fun _ _ _ => by omega)⟩)
    · exact phase0_B11 symAddr ab tls first xs hVa (Or.inl ⟨by omega,
        ⟨List.Perm.refl xs, hLo1, Nat.le_refl lo, hLoN, fun _ => hPiv,
          fun i hi h1 hilt => (u16Lt_eq_false_iff_le _ _).mpr (hL i h1 hilt hi),
          fun j hj hjge => (u16Lt_eq_false_iff_le _ _).mpr (bv16_lt_imp_le (hR j hjge hj))⟩⟩)
    · omega
  · rename_i hNotUle
    have hLoLtR := (u16Ptr_ule_false_iff hVa hrN hLoN).mp (Bool.eq_false_iff.mpr hNotUle)
    rcases hCase with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨hloLt, hrLt, _, hPivLo, hRLepiv, hR⟩
    · omega
    · omega
    · buf_enter
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl hrLt hBound
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl hloLt hBound
      buf_pure; rw [u16Ptr_add_two]
      buf_store 0; · exact bufCell_write_u16List_addr first _ xs rfl hloLt _ hBound
      buf_store 0
      · exact bufCell_write_u16List_addr first _ (xs.set lo xs[r]) rfl (by simp; exact hrLt) _ (by simp; exact hBound)
      buf_br; rw [(listSwap_eq_set_set xs hloLt hrLt).symm]
      refine phase0_B11 symAddr ab tls first xs hVa (Or.inr ⟨by omega,
        blockPartInv_of_empty (listSwap_perm xs lo r) (by omega) (by omega) (by omega) ?_ ?_ ?_⟩)
      · intro h0; rw [listSwap_getElem_other xs hloLt hrLt (by omega) (by omega) (by omega)]; exact hPiv
      · intro i h1 hilt hi'; have hi0 : i < xs.length := by rwa [listSwap_length] at hi'
        by_cases hilo : i = lo
        · subst hilo; rw [listSwap_getElem_left xs hloLt hrLt]; exact hRLepiv
        · rw [listSwap_getElem_other xs hloLt hrLt hi0 hilo (by omega)]; exact hL i h1 (by omega) hi0
      · intro j hjge hj'; have hj0 : j < xs.length := by rwa [listSwap_length] at hj'
        by_cases hjr : j = r
        · subst hjr; rw [listSwap_getElem_right xs hloLt hrLt]; exact bv16_lt_imp_le hPivLo
        · rw [listSwap_getElem_other xs hloLt hrLt hj0 (by omega) hjr]; exact bv16_lt_imp_le (hR j (by omega) hj0)

private theorem phase0_B8 {piv : BitVec 16} {lo : Nat}
    (hLen2 : 2 ≤ xs.length) (hPiv : xs[0]'(by omega) = piv)
    (hLo1 : 1 ≤ lo) (hLoLt : lo < xs.length)
    (hL : ∀ i, 1 ≤ i → i < lo → (hi' : i < xs.length) → xs[i]'hi' ≤ piv)
    (hPivLo : piv < xs[lo]'hLoLt) :
    ∀ (span : Nat) (hi : Nat), hi - lo = span → lo ≤ hi → hi ≤ xs.length →
      (∀ j, hi ≤ j → (hj : j < xs.length) → piv < xs[j]'hj) →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        8 [.int .w64 first, .int .w64 (u16Ptr first hi), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo)]
        [] [.init first .full (u16ListBytes xs)] := by
  intro span; induction span using Nat.strongRecOn with
  | ind span ih =>
    intro hi hSpanEq hLoHi hHiN hR
    have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
    buf_enter; buf_pure; rw [u16Ptr_add_neg2 first (by omega)]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32]; buf_branch
    · rename_i hUlt
      have hGt : piv < xs[hi - 1]'(by omega) := (bv32_zext16_ult_iff _ _).mp hUlt
      have hLoLtHi : lo < hi := by
        by_cases heq : hi = lo
        · exfalso
          by_cases h1 : lo = 1
          · have hIdx0 : hi - 1 = 0 := by omega
            have hGt0 : piv < xs[0]'(by omega) := by simpa [hIdx0] using hGt
            rw [hPiv] at hGt0; exact bv16_not_lt_of_le (bv16_le_refl piv) hGt0
          · have hIdxL : hi - 1 = lo - 1 := by omega
            have hGtL : piv < xs[lo - 1]'(by omega) := by simpa [hIdxL] using hGt
            exact bv16_not_lt_of_le (hL (lo - 1) (by omega) (by omega) (by omega)) hGtL
        · omega
      exact ih (hi - 1 - lo) (by omega) (hi - 1) rfl (by omega) (by omega) fun j hj hjLt => by
        by_cases hje : j = hi - 1
        · subst hje; exact hGt
        · exact hR j (by omega) hjLt
    · rename_i hNotUlt
      have hLe : xs[hi - 1]'(by omega) ≤ piv := (bv32_zext16_ult_false_iff _ _).mp (Bool.eq_false_iff.mpr hNotUlt)
      by_cases heq : hi = lo
      · subst hi
        exact phase0_B9 symAddr ab tls first xs hVa hLen2 hPiv hLo1 (by omega) (by omega) hL
          (Or.inr (Or.inl ⟨hLoLt, rfl, hR⟩))
      · have hLoLtR : lo < hi - 1 := by
          by_cases hEq2 : hi - 1 = lo
          · exfalso; have h2 : xs[lo]'hLoLt ≤ piv := by simpa [hEq2] using hLe
            exact bv16_not_lt_of_le h2 hPivLo
          · omega
        exact phase0_B9 symAddr ab tls first xs hVa hLen2 hPiv hLo1 (by omega) (by omega) hL
          (Or.inr (Or.inr ⟨hLoLt, by omega, hLoLtR, hPivLo, hLe, fun j hj hjLt => hR j (by omega) hjLt⟩))

private theorem phase0_B7 {piv : BitVec 16} {lo : Nat}
    (hLen2 : 2 ≤ xs.length) (hPiv : xs[0]'(by omega) = piv)
    (hLo1 : 1 ≤ lo) (hLoN : lo ≤ xs.length)
    (hL : ∀ i, 1 ≤ i → i < lo → (hi' : i < xs.length) → xs[i]'hi' ≤ piv)
    (hStop : ∀ (hLt : lo < xs.length), piv < xs[lo]'hLt) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      7 [.int .w64 first, .int .w64 (u16Ptr first xs.length), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo)]
      [] [.init first .full (u16ListBytes xs)] := by
  buf_enter; buf_pure; buf_branch
  · rename_i hUle
    have hEq : lo = xs.length := by have := (u16Ptr_ule_iff hVa (Nat.le_refl _) hLoN).mp hUle; omega
    exact phase0_B9 symAddr ab tls first xs hVa hLen2 hPiv hLo1 hLoN (Nat.le_refl _) hL (Or.inl ⟨hEq, rfl⟩)
  · rename_i hNotUle
    have hLoLt : lo < xs.length := (u16Ptr_ule_false_iff hVa (Nat.le_refl _) hLoN).mp (Bool.eq_false_iff.mpr hNotUle)
    exact phase0_B8 symAddr ab tls first xs hVa hLen2 hPiv hLo1 hLoLt hL (hStop hLoLt)
      (xs.length - lo) xs.length rfl (by omega) (Nat.le_refl _) (fun j hj hjLt => by omega)

private theorem phase0_B2 {piv : BitVec 16} (hLen2 : 2 ≤ xs.length) (hPiv : xs[0]'(by omega) = piv)
    (hSent : piv < xs[xs.length - 1]'(by omega)) :
    ∀ (rem : Nat) (i : Nat), xs.length - 1 - i = rem → i < xs.length - 1 →
      (∀ k, 1 ≤ k → k ≤ i → (hk : k < xs.length) → xs[k]'hk ≤ piv) →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        2 [.int .w64 first, .int .w64 (u16Ptr first xs.length), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first i)]
        [] [.init first .full (u16ListBytes xs)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hRemEq hiLt hL
    have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
    buf_enter; buf_pure; rw [u16Ptr_add_two]
    buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl (by omega) hBound
    buf_pure; rw [bv64_zext16_trunc32]; buf_branch
    · rename_i hUle
      have hLe : xs[i + 1]'(by omega) ≤ piv := (bv32_zext16_ule_iff _ _).mp hUle
      have hi1Lt : i + 1 < xs.length - 1 := by
        by_cases heq : i + 1 = xs.length - 1
        · exfalso; have h2 : xs[xs.length - 1]'(by omega) ≤ piv := by simpa [heq] using hLe
          exact bv16_not_lt_of_le h2 hSent
        · omega
      exact ih (xs.length - 1 - (i + 1)) (by omega) (i + 1) rfl hi1Lt fun k h1 hk hkLt => by
        by_cases hke : k = i + 1
        · subst hke; exact hLe
        · exact hL k h1 (by omega) hkLt
    · rename_i hNotUle
      have hGt : piv < xs[i + 1]'(by omega) := (bv32_zext16_ule_false_iff _ _).mp (Bool.eq_false_iff.mpr hNotUle)
      buf_enter; buf_pure
      exact phase0_B7 symAddr ab tls first xs hVa hLen2 hPiv (by omega) (by omega)
        (fun k h1 hk hkLt => hL k h1 (by omega) hkLt) (fun _ => hGt)

private theorem phase0_B5 {piv : BitVec 16} (hLen2 : 2 ≤ xs.length) (hPiv : xs[0]'(by omega) = piv) :
    ∀ (rem : Nat) (lo : Nat), xs.length - lo = rem → 1 ≤ lo → lo ≤ xs.length →
      (∀ k, 1 ≤ k → k < lo → (hk : k < xs.length) → xs[k]'hk ≤ piv) →
      BufReaches bpFn symAddr ab tls (BitsetStop first xs)
        5 [.int .w64 first, .int .w64 (u16Ptr first xs.length), .int .w64 (piv.zeroExtend 64), .int .w64 (u16Ptr first lo)]
        [] [.init first .full (u16ListBytes xs)] := by
  intro rem; induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro lo hRemEq hLo1 hLoN hL
    have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
    buf_enter; buf_pure; buf_branch
    · rename_i hUle
      have hEq : lo = xs.length := by have := (u16Ptr_ule_iff hVa (Nat.le_refl _) hLoN).mp hUle; omega
      exact phase0_B7 symAddr ab tls first xs hVa hLen2 hPiv hLo1 hLoN hL (fun hLt => by omega)
    · rename_i hNotUle
      have hLoLt : lo < xs.length := (u16Ptr_ule_false_iff hVa (Nat.le_refl _) hLoN).mp (Bool.eq_false_iff.mpr hNotUle)
      buf_enter; buf_pure
      buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl hLoLt hBound
      buf_pure; rw [bv64_zext16_trunc32, u16Ptr_add_two]; buf_branch
      · rename_i hUle
        have hLe : xs[lo]'hLoLt ≤ piv := (bv32_zext16_ule_iff _ _).mp hUle
        exact ih (xs.length - (lo + 1)) (by omega) (lo + 1) rfl (by omega) (by omega) fun k h1 hk hkLt => by
          by_cases hke : k = lo
          · subst hke; exact hLe
          · exact hL k h1 (by omega) hkLt
      · rename_i hNotUle2
        have hGt : piv < xs[lo]'hLoLt := (bv32_zext16_ule_false_iff _ _).mp (Bool.eq_false_iff.mpr hNotUle2)
        exact phase0_B7 symAddr ab tls first xs hVa hLen2 hPiv hLo1 hLoN hL (fun _ => hGt)

private theorem bitset_partition_bufReaches (hLen2 : 2 ≤ xs.length) :
    BufReaches bpFn symAddr ab tls (BitsetStop first xs)
      0 [.int .w64 first, .int .w64 (u16Ptr first xs.length)]
      [] [.init first .full (u16ListBytes xs)] := by
  have hBound : 2 * xs.length ≤ 2 ^ 64 := by omega
  buf_enter
  buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs (u16Ptr_zero first).symm (by omega) hBound
  buf_pure; rw [u16Ptr_add_neg2 first (by omega)]
  buf_load 0; · exact bufCell_read_u16List_addr first _ .full xs rfl (by omega) hBound
  buf_pure; buf_branch
  · rename_i hUle
    buf_enter; buf_pure
    have hPtr1 : first + 2#64 = u16Ptr first 1 := rfl
    rw [hPtr1]
    exact phase0_B5 symAddr ab tls first xs hVa hLen2 rfl (xs.length - 1) 1 rfl (by omega) (by omega)
      (fun k h1 hk => by omega)
  · rename_i hNotUle
    have hSent : xs[0]'(by omega) < xs[xs.length - 1]'(by omega) :=
      (bv32_zext16_ule_false_iff _ _).mp (Bool.eq_false_iff.mpr hNotUle)
    buf_enter; buf_pure
    have h2 := phase0_B2 symAddr ab tls first xs hVa hLen2 rfl hSent (xs.length - 1) 0 rfl (by omega)
      (fun k h1 hk => by omega)
    simpa [u16Ptr_zero] using h2

end Phases

private theorem matchGprList_two_elim {P : List (BitVec 64) → SepProp} {Q : List Val → SepProp}
    (h : ∀ a b, P [a, b] ⊢ Q [.int .w64 a, .int .w64 b]) :
    ∀ args, matchGprList 2 args P ⊢ Q args := by
  intro args
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, tl⟩⟩⟩
  · exact pure_elim False.elim
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> exact pure_elim False.elim
  · rcases v0 with ⟨w0, a⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, b⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> try exact pure_elim False.elim
    exact h a b
  · rcases v0 with ⟨w0, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w0 <;> try exact pure_elim False.elim
    rcases v1 with ⟨w1, _⟩ | _ | _ <;> try exact pure_elim False.elim
    cases w1 <;> exact pure_elim False.elim

/-! ## Public Placement-Generic Exports (`FnSpecAt` & `AbiCallOk`) -/

public section

/-- Placement-generic `FnSpecAt` theorem for LLVM 22 `libc++`
    `std::__1::__bitset_partition<uint16_t*>`. -/
theorem libcxx_std_bitset_partition_u16_fnSpecAt
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 16)) (mcs : Nat)
    (hMatch : isStdBitsetPartitionU16Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (stdBitsetPartitionU16Spec xs mcs) := by
  unfold isStdBitsetPartitionU16Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  let idMap := sortIdMap1 canonStdBitsetPartitionU16Id atom.id
  let pl' := pullPlacement0 pl idMap id
  have hCanonId : stdBitsetPartitionU16CanonAtom.id = canonStdBitsetPartitionU16Id := rfl
  have hEntry : pl'.atomAddr stdBitsetPartitionU16CanonAtom.id = pl.atomAddr atom.id := by
    rw [hCanonId]; simp [pl', pullPlacement0, idMap, sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdBitsetPartitionU16CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [hCanonId]; simp [idMap, sortIdMap1]) rfl hAlign hBytes (by rw [hRels]; rfl) rfl)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdBitsetPartitionU16CanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) stdBitsetPartitionU16_ccTable
  have hLower := stdBitsetPartitionU16_lowerSound onExit pl' ctx envCtx hCode' hVen'
  rw [hEntry] at hLower
  refine fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 2) (nRets := 2)
    (sn := mcs) (stackNeed := 0) rfl (Nat.zero_le mcs) ?_
  refine abiCallOk_of_funcIR_promoted_noKept_noTpidr (checkMem2Reg_empty _) rfl hLower
    (V4CallSpec.ofCallSpecExact 0 2 2 (stdBitsetPartitionU16Spec xs mcs)) ?_
  intro args ab _
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec]
  revert args; refine matchGprList_two_elim fun first last => ?_
  dsimp only [stdBitsetPartitionU16Spec, CallSpec.fn2_pair, CallSpec.a64,
    CallSpec.listGetD, AbiVal.as64, matchGprList, List.map]
  refine pure_sepConj_elim_left fun ⟨hLast, hLen2⟩ => ?_
  have hNeBytes : u16ListBytes xs ≠ [] := by
    intro hNil; have := congrArg List.length hNil; simp only [u16ListBytes_length, List.length_nil] at this; omega
  have hPullVa : ptsTo first .full (u16ListBytes xs) ⊢
      ⌜first.toNat + 2 * xs.length ≤ 2 ^ 48⌝ ∗ ptsTo first .full (u16ListBytes xs) := by
    rw [← pers_and_eq_sepConj]
    exact sepAnd_intro (Entails.trans (ptsTo_va_bound hNeBytes)
      (pure_elim fun h => pure_intro (by
        rw [u16ListBytes_length] at h; have hLim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
        omega))) (Entails.refl _)
  refine Entails.trans hPullVa (pure_sepConj_elim_left fun hVa => ?_)
  have hPreEq : ptsTo first .full (u16ListBytes xs) ⊢
      interpBufMem arm64V4Arch.logic [.init first .full (u16ListBytes xs)] ∗ emp := by
    simp [interpBufMem, interpBufCell]; exact Entails.refl _
  refine Entails.trans hPreEq ?_
  subst hLast
  refine arm64WpPromotedBlock_of_bufReaches (checkMem2Reg_empty _)
    (bitset_partition_bufReaches envCtx.symAddr ab 0#64 first xs hVa hLen2)
    (fun _ _ _ _ h => False.elim h) (fun vals _ m' hStop => ?_)
  match vals, m' with
  | [.int .w64 r0, .int .w64 r1], [.init base .full bytes] =>
    rcases hStop with ⟨rfl, ys, k, rfl, hPerm, hkLt, hr0, hLe, hGe⟩
    have hKept : planKeptRes arm64V4Arch.logic stdBitsetPartitionU16_l2.allocas
        Mem2RegPlan.empty ab = emp := rfl
    rw [hKept]
    dsimp only [interpBufMem, interpBufCell, matchGprList, List.map, CallSpec.listGetD]
    change (ptsTo base .full (u16ListBytes ys) ∗ emp) ∗ emp ⊢ |==> (emp ∗ _)
    rw [sepConj_emp, sepConj_emp, emp_sepConj]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans ?_ (sepExists_intro _ k)
    exact pure_sepConj_intro_left ⟨hPerm, hkLt, hr0, hLe, hGe⟩ (Entails.refl _)

/-- Placement-generic `AbiCallOk` theorem for LLVM 22 `libc++`
    `std::__1::__bitset_partition<uint16_t*>`. -/
theorem libcxx_std_bitset_partition_u16_abi_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (atom : CodeAtom) (xs : List (BitVec 16)) (mcs : Nat)
    (hMatch : isStdBitsetPartitionU16Atom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (stdBitsetPartitionU16Spec xs mcs).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_bitset_partition_u16_fnSpecAt onExit pl ctx atom xs mcs hMatch hCode)

end

end VerifiedLibraries.Libcxx.Sort
