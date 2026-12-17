/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Body WP Proof for `basic_string<char>::__assign_external(const char*, size_t)`

Proves the complete `wpFnTerm` body theorem for `stringAssignExt_l2` across all four control-flow
paths (SSO in-place, Long in-place, SSO heap growth, Long heap growth + `_ZdlPvm`), together with
the `V4CallSpec` adapters for `_Znwm`, `memcpy`, `memmove`, and `_ZdlPvm`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringAssignExtDecomp

/-! ## 1. Public Materialized SSO Predicate & Callee `V4CallSpec` Adapters -/

public section

/-- Materialized owning SSO representation of `std::string` at `strPtr` (`bs.length ≤ 22`,
    `slack.length = 22 - bs.length`), obtained by materializing the `ptsToUninit` slack bytes
    in `LibcxxStringSsoAt` at the `Reaches` boundary before entering `wpFnTerm`. -/
@[expose] def LibcxxStringSsoMatAt (strPtr : BitVec 64) (bs slack : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ 22 ∧ slack.length = 22 - bs.length⌝ ∗
  ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
  ptsTo (strPtr + 1#64) .full bs ∗
  ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
  ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack

/-- Materialized owning `std::string` at `strPtr` (either materialized SSO or Long). -/
@[expose] def LibcxxStringMatAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8), LibcxxStringSsoMatAt strPtr bs slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block strPtr bs cap dataPtr)

/-- Bridge an `AbiCallOk` proof into `FnSpecAt` when the V4 callee precondition entails
    `|==> abiSpec.pre` (allowing callers to discharge `ptsTo_uninit_of_full` before `memmove`,
    `memset`, or `_ZdlPvm`). -/
theorem fnSpecAt_of_abiCallOk_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  intro rb cap hsp hcap
  have hRun := hOk rb cap hsp (Nat.le_trans hStack hcap)
  dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.bupd_in_pre
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
    (A := v4Spec.pre (readCallConvArgs cc rb))
    (B := abiSpec.pre rb)
    (by sep_perm) (hPre rb) ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  refine Reaches.mono_post ?_ hRun
  intro pc'
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hPost rb rb'))

/-- V4 `V4CallSpec` for `operator new(size_t)` (`_Znwm`, `lcxxCc1_1`). -/
@[expose] def cxxNewV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 2
  pre := fun
    | [.int .w64 sz] =>
        let req := max sz.toNat 1
        ⌜req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 sz], [.int .w64 ptr] =>
        let req := max sz.toNat 1
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost req)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

/-- V4 `V4CallSpec` for disjoint `memcpy`/`memmove(dst, src, n)` (`lcxxCc3_1`) accepting
    `|==> ptsToUninit dst n` so both fresh allocations and initialized buffers compose cleanly. -/
@[expose] def memcpyBupdV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 6
  pre := fun
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜srcBs.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        (|==> ptsToUninit dst len.toNat) ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, .int .w64 _], [.int .w64 rv] =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
    | _, _ => ⌜False⌝

/-- V4 `V4CallSpec` for `operator delete(ptr, size)` (`_ZdlPvm`, `lcxxCc2_0`) accepting
    `|==> ptsToUninit ptr cap`. -/
@[expose] def freeBlockBupdV4Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (cap physAfter slotsAfter : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun
    | [.int .w64 p, .int .w64 _sz] =>
        ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
        (|==> ptsToUninit ptr cap) ∗
        block ptr cap ∗
        heap physAfter slotsAfter
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 _], [] =>
        heap (physAfter + Mallocng.Pure.freePhysRefund cap) slotsAfter
    | _, _ => ⌜False⌝

theorem fnSpecAt_cxxNewV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail newStack : Nat)
    (hOk : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (cxxNewV4Spec heap block physAvail slotsAvail)) :=
  fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc1_1 newStack) (Nat.le_refl _)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hOk

theorem fnSpecAt_memcpyBupdV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hOk : AbiCallOk onExit entry ctx (memcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (memcpyBupdV4Spec dq srcBs)) := by
  refine fnSpecAt_of_abiCallOk_bupd (callConvToCallSig?_lcxxCc3_1 0) rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => Entails.refl _) hOk
  have hArgs : readCallConvArgs lcxxCc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
  rw [hArgs]
  dsimp only [memcpyBupdV4Spec, memcpyUninitSpec]
  refine Entails.trans (Q := (|==> ptsToUninit rb.x0 rb.x2.toNat) ∗
      (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsTo rb.x1 dq srcBs))
    (by sep_perm)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

theorem fnSpecAt_freeBlockBupdV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap physAfter slotsAfter deleteStack : Nat)
    (hOk : AbiCallOk onExit entry ctx
      (freeBlockBudgetSpec heap block ptr cap physAfter slotsAfter deleteStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter)) := by
  refine fnSpecAt_of_abiCallOk_bupd (callConvToCallSig?_lcxxCc2_0 deleteStack) rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => Entails.refl _) hOk
  have hArgs : readCallConvArgs lcxxCc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
  rw [hArgs]
  dsimp only [freeBlockBupdV4Spec, freeBlockBudgetSpec]
  refine Entails.trans (Q := (|==> ptsToUninit ptr cap) ∗
      (⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ block ptr cap ∗ heap physAfter slotsAfter))
    (by sep_perm)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

end -- public section

/-! ## 2. Pure BitVec, Capacity, & Memory Layout Helpers -/

public section

@[expose] def assignGrowCap (oldCap newLen : Nat) : Nat :=
  Pure.alignAllocSize (max newLen (2 * oldCap))

theorem assignGrowCap_eq {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    assignGrowCap oldCap newLen = (max newLen (2 * oldCap) / 8 + 1) * 8 := by
  unfold assignGrowCap Pure.alignAllocSize Pure.alignUp8
  have hge : 44 ≤ max newLen (2 * oldCap) := by omega
  have hne : (max newLen (2 * oldCap) + 1 + 7) / 8 * 8 ≠ 24 := by omega
  rw [ite_eq_right hne]; omega

theorem assignGrowCap_ge_48 {oldCap newLen : Nat} (hold : 22 ≤ oldCap) :
    48 ≤ assignGrowCap oldCap newLen := by
  rw [assignGrowCap_eq hold]; omega

theorem assignGrowCap_even (oldCap newLen : Nat) :
    assignGrowCap oldCap newLen % 2 = 0 :=
  Pure.alignAllocSize_even _

theorem assignGrowCap_gt_newLen (oldCap newLen : Nat) :
    newLen < assignGrowCap oldCap newLen := by
  have := Pure.alignAllocSize_ge (max newLen (2 * oldCap))
  unfold assignGrowCap; omega

theorem assignGrowCap_le_bound {oldCap newLen : Nat} (hgt : oldCap < newLen) :
    assignGrowCap oldCap newLen ≤ Pure.alignAllocSize (2 * newLen) := by
  unfold assignGrowCap Pure.alignAllocSize Pure.alignUp8
  have hle : max newLen (2 * oldCap) ≤ 2 * newLen := by omega
  split <;> split <;> omega

theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_add_1_comm (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  have h := bv64_add_ofNat_assoc a 1 n; rw [Nat.add_comm 1 n] at h; exact h

theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hmask : (0xfffffffffffffff8#64 : BitVec 64) = ~~~7#64 := by decide
  rw [hmask]
  have h : (x &&& ~~~7#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    match i with
    | 0 => simp [hi]
    | 1 => simp [hi]
    | 2 => simp [hi]
    | k + 3 =>
      have hk : (7#64 : BitVec 64).getLsbD (k + 3) = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 8 ≤ 2 ^ (k + 3) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 3 ≤ k + 3)
        have hdiv : 7 % 2 ^ 64 / 2 ^ (k + 3) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      have hge : ¬ (k + 3 < 3) := by omega
      have hadd : k + 3 - 3 = k := by omega
      have hcomm : 3 + k = k + 3 := by omega
      simp [hi, hge, hadd, hcomm]; intro _; exact hk
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have hlt : (x.toNat / 8) * 8 < 2 ^ 64 := by have := x.isLt; omega
  simpa [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hlt

theorem bv64_mask_even_long {cap : Nat} (heven : cap % 2 = 0) (hlt : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  match i with
  | 0 =>
    have h0 : (BitVec.ofNat 64 cap).getLsbD 0 = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.testBit_zero]
      simp [heven]
    rw [h0]; rfl
  | k + 1 =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    have hm : (0xfffffffffffffffe#64 : BitVec 64).getLsbD (k + 1) = true := by
      have hne : (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 := by decide
      rw [hne, BitVec.getLsbD_not]; simp [hi]
    simp [h1, hm]

theorem long_w0_and1 (cap : Nat) : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem long_b0_and1 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 32 &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem sso_b0_and1 {len : Nat} (_hlen : len ≤ 22) :
    (BitVec.ofNat 8 (len * 2)).zeroExtend 32 &&& 1#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [h1, h0, Nat.and_one_is_mod]; omega

theorem sso_b0_and1_64 {len : Nat} (_hlen : len ≤ 22) :
    (BitVec.ofNat 8 (len * 2)).zeroExtend 64 &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h1, h0, Nat.and_one_is_mod]; omega

theorem long_b0_and1_64 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64 &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem sso_lsl1_byte {n : Nat} (_hle : n ≤ 22) :
    (evalBinOp .shl .w32 ((BitVec.ofNat 64 n).truncate 32) 1#32).truncate 8 = BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  dsimp only [evalBinOp, W.bits]
  change (((BitVec.ofNat 64 n).truncate 32 <<< (1 % 32)).truncate 8).toNat = (BitVec.ofNat 8 (n * 2)).toNat
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rw [show 1 % 32 = 1 from rfl, Nat.shiftLeft_eq]; omega

@[expose] def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

theorem ssoBytes24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoBytes24 bs slack).length = 24 := by
  simp only [ssoBytes24, List.length_append, List.length_singleton]; omega

theorem ssoBytes24_read0_u8 {bs slack : List (BitVec 8)} :
    AtomSep.Pure.readSlice (ssoBytes24 bs slack) 0 1 = [BitVec.ofNat 8 (bs.length * 2)] := by
  simp [ssoBytes24, AtomSep.Pure.readSlice]

theorem ssoBytes24_word0_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0 &&& 1#64 = 0#64 := by
  have h24 := ssoBytes24_length hlen hslack
  have hlong := Pure.isLongWord_word64OfBytesLE (bs := ssoBytes24 bs slack) (by omega)
  have hb0 : (ssoBytes24 bs slack)[0]'(by omega) = BitVec.ofNat 8 (bs.length * 2) := by
    simp [ssoBytes24]
  rw [hb0] at hlong
  have hf : Pure.isLongTag (BitVec.ofNat 8 (bs.length * 2)) = false := by
    simpa [Pure.ssoHeaderByte] using Pure.isLongTag_ssoHeaderByte bs.length
  rw [hf] at hlong
  have hlsb : (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).getLsbD 0 = false := by
    rw [← Pure.isLongWord_eq_getLsbD]; exact hlong
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases i with
  | zero => rw [hlsb]; rfl
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 64 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

theorem ssoBytes24_read_u64 {bs slack : List (BitVec 8)} {off : Nat}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) (hoff : off + 8 ≤ 24) :
    AtomSep.Pure.readSlice (ssoBytes24 bs slack) off 8 =
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) off) := by
  have h24 := ssoBytes24_length hlen hslack
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoBytes24 bs slack) (off := off)
    (by omega)).symm

theorem ssoMat_eq_ptsTo24 (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      ptsTo strPtr .full (ssoBytes24 bs slack) := by
  unfold ssoBytes24 ptsToU8
  rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
  simp only [List.length_append, List.length_singleton]
  have h1 : strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 := rfl
  have h2 : 1 + bs.length = bs.length + 1 := by omega
  have h3 : 1 + bs.length + 1 = bs.length + 2 := by omega
  rw [h1, h3, h2]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

theorem ptsTo24_split3 (strPtr : BitVec 64) {bs : List (BitVec 8)} (h24 : bs.length = 24) :
    ptsTo strPtr .full bs =
      (ptsTo strPtr .full (bs.take 8) ∗
       ptsTo (strPtr + 8#64) .full ((bs.drop 8).take 8) ∗
       ptsTo (strPtr + 16#64) .full (bs.drop 16)) := by
  have hsp : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16) := by
    have h1 := (List.take_append_drop 8 bs).symm
    have h2 := (List.take_append_drop 8 (bs.drop 8)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1; exact h1
  have hlen1 : (bs.take 8).length = 8 := by rw [List.length_take, h24]; rfl
  have hlen2 : ((bs.drop 8).take 8).length = 8 := by rw [List.length_take, List.length_drop, h24]; rfl
  have hlen3 : (bs.drop 16).length = 8 := by rw [List.length_drop, h24]
  have h8 : strPtr + BitVec.ofNat 64 8 = strPtr + 8#64 := rfl
  have h16 : strPtr + 8#64 + BitVec.ofNat 64 8 = strPtr + 16#64 := bv64_add_ofNat_assoc strPtr 8 8
  calc ptsTo strPtr .full bs
      = ptsTo strPtr .full (bs.take 8 ++ ((bs.drop 8).take 8 ++ bs.drop 16)) :=
        congrArg (ptsTo strPtr .full) hsp
    _ = ptsTo strPtr .full (bs.take 8) ∗
        (ptsTo (strPtr + 8#64) .full ((bs.drop 8).take 8) ∗ ptsTo (strPtr + 16#64) .full (bs.drop 16)) := by
        rw [ptsTo_append (by simp [hlen1, hlen2, hlen3]), hlen1, h8,
            ptsTo_append (by omega), hlen2, h16]
    _ = _ := Entails.antisymm (by sep_perm) (by sep_perm)

theorem ptsTo_merge_uninit {a b : BitVec 64} {xs : List (BitVec 8)} {m outCap : Nat}
    (haddr : a + BitVec.ofNat 64 xs.length = b) (hsum : xs.length + m = outCap)
    (h64 : outCap ≤ 2 ^ 64) :
    (ptsTo a .full xs ∗ ptsToUninit b m) ⊢ |==> ptsToUninit a outCap := by
  subst haddr hsum
  refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full a xs) (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add h64]; exact Entails.refl _

theorem uninit_split3 {ptr : BitVec 64} {len cap : Nat}
    (hlt : len < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr len ∗
       ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h1 : cap = len + (cap - len) := by omega
  have h2 : cap - len = 1 + (cap - (len + 1)) := by omega
  calc ptsToUninit ptr cap
      = ptsToUninit ptr (len + (cap - len)) := congrArg (ptsToUninit ptr) h1
    _ = ptsToUninit ptr len ∗ ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len) :=
        ptsToUninit_add (by omega)
    _ = ptsToUninit ptr len ∗
        (ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
         ptsToUninit (ptr + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
        congr 1
        calc ptsToUninit (ptr + BitVec.ofNat 64 len) (cap - len)
            = ptsToUninit (ptr + BitVec.ofNat 64 len) (1 + (cap - (len + 1))) :=
              congrArg (ptsToUninit _) h2
          _ = ptsToUninit (ptr + BitVec.ofNat 64 len) 1 ∗
              ptsToUninit (ptr + BitVec.ofNat 64 len + BitVec.ofNat 64 1) (cap - (len + 1)) :=
              ptsToUninit_add (by omega)
          _ = _ := by rw [bv64_add_ofNat_assoc]

theorem heap_pack_exists {heap : Nat → Nat → SepProp} (p s : Nat) :
    heap p s ⊢ (∃ₛ phys' slots', heap phys' slots') :=
  Entails.trans (sepExists_intro (fun s' => heap p s') s)
    (sepExists_intro (fun p' => ∃ₛ s', heap p' s') p)

/-! ## 3. Pure Prefix Stepping Engine & Growth Capacity BitVec Lemma -/

@[expose] def evalPurePrefix (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val × List Op
  | .pure pop args :: rest, env =>
      evalPurePrefix symAddr ab tls rest
        (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
  | ops, env => (env, ops)

theorem wpOps_pure_chunk {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ops rest : List Op} (k : Nat) {env env' : List Val}
    {cont : List Val → SepProp} {P : SepProp}
    (h : evalPurePrefix envCtx.symAddr ab cfg.tlsBase (ops.take k) env = (env', []))
    (hrest : ops.drop k = rest)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' cont) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env cont := by
  have hsp : ops = ops.take k ++ rest := by rw [← hrest]; exact (List.take_append_drop k ops).symm
  rw [hsp]
  generalize ops.take k = pre at h ⊢
  induction pre generalizing env with
  | nil =>
    simp only [evalPurePrefix, Prod.mk.injEq, and_true] at h
    rw [List.nil_append, h]; exact hCont
  | cons op tl ih =>
    cases op with
    | pure pop args =>
      dsimp only [List.cons_append]
      exact wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit (ih h)
    | _ =>
      simp only [evalPurePrefix, Prod.mk.injEq] at h
      exact nomatch h.2

theorem evalPurePrefix_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {xs ys : List Op} {env env1 env2 : List Val} {rest : List Op}
    (h1 : evalPurePrefix symAddr ab tls xs env = (env1, []))
    (h2 : evalPurePrefix symAddr ab tls ys env1 = (env2, rest)) :
    evalPurePrefix symAddr ab tls (xs ++ ys) env = (env2, rest) := by
  induction xs generalizing env with
  | nil =>
    simp only [evalPurePrefix, Prod.mk.injEq, and_true] at h1
    rw [List.nil_append, h1]; exact h2
  | cons op tl ih =>
    cases op with
    | pure pop args => exact ih h1
    | _ =>
      simp only [evalPurePrefix, Prod.mk.injEq] at h1
      exact nomatch h1.2

theorem wpOps_skipPure {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ops rest : List Op} {env env' : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : evalPurePrefix envCtx.symAddr ab cfg.tlsBase ops env = (env', rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil =>
      simp only [evalPurePrefix, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact hCont
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          exact wpOps_pure_erased_step arm64V4Arch envCtx cfg ab onExit (ih h)
      | _ =>
          simp only [evalPurePrefix, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; exact hCont

theorem eval_grow_cap_bv {curCap newLen : Nat}
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let curBv := BitVec.ofNat 64 curCap
    let lenBv := BitVec.ofNat 64 newLen
    let dbl := curBv <<< 1#64
    let m := if dbl.ult lenBv then lenBv else dbl
    let rounded := (m &&& 0xfffffffffffffff8#64) + 8#64
    let hiMask := bvInsertBits 48 16 0xfffffffffffffff3#64 0x0000000000007fff#64
    let clamped := if hiMask.ult curBv then 0xfffffffffffffff8#64 else rounded
    (if clamped == 24#64 then 26#64 else clamped) =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
  dsimp only
  have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  have hlen_lt_max : newLen ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
    have := Pure.alignAllocSize_ge (2 * newLen); omega
  have hhiMask : bvInsertBits 48 16 0xfffffffffffffff3#64 0x0000000000007fff#64 =
      0x7ffffffffffffff3#64 := by decide
  rw [hhiMask]
  have hdbl : BitVec.ofNat 64 curCap <<< 1#64 = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 curCap <<< 1).toNat = (BitVec.ofNat 64 (2 * curCap)).toNat
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]; omega
  rw [hdbl]
  have hm : (if (BitVec.ofNat 64 (2 * curCap)).ult (BitVec.ofNat 64 newLen)
      then BitVec.ofNat 64 newLen else BitVec.ofNat 64 (2 * curCap)) =
      BitVec.ofNat 64 (max newLen (2 * curCap)) := by
    rw [BitVec.ult]
    simp only [BitVec.toNat_ofNat]
    have h1 : 2 * curCap < 2 ^ 64 := by omega
    have h2 : newLen < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    by_cases h : 2 * curCap < newLen
    · simp [h, Nat.max_eq_left (by omega : 2 * curCap ≤ newLen)]
    · simp [h, Nat.max_eq_right (by omega : newLen ≤ 2 * curCap)]
  rw [hm]
  have hround : (BitVec.ofNat 64 (max newLen (2 * curCap)) &&& 0xfffffffffffffff8#64) + 8#64 =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
    rw [assignGrowCap_eq hcur_ge]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hm_lt : max newLen (2 * curCap) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm_lt, BitVec.toNat_ofNat]
    have hcap_lt : (max newLen (2 * curCap) / 8 + 1) * 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hcap_lt]
    omega
  rw [hround]
  have hnot_hi : (0x7ffffffffffffff3#64 : BitVec 64).ult (BitVec.ofNat 64 curCap) = false := by
    rw [BitVec.ult]
    have h1 : (0x7ffffffffffffff3#64 : BitVec 64).toNat = 0x7ffffffffffffff3 := rfl
    rw [h1, BitVec.toNat_ofNat]; simp; omega
  rw [hnot_hi]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hne24 : (BitVec.ofNat 64 (assignGrowCap curCap newLen) == 24#64) = false := by
    have hge := assignGrowCap_ge_48 (newLen := newLen) hcur_ge
    have hle := assignGrowCap_le_bound hcur_lt
    rw [beq_eq_false_iff_ne]
    intro h
    have hto := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hto
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    omega
  rw [hne24]; rfl

theorem cxxNewV4Spec_post_other {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {physAvail slotsAvail : Nat}
    {args rets : List Val} (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (cxxNewV4Spec heap block physAvail slotsAvail).post args rets ⊢ ⌜False⌝ := by
  dsimp only [cxxNewV4Spec]
  split
  · rename_i sz ptr; exact absurd rfl (hne ptr)
  · exact Entails.refl _

theorem memcpyBupdV4Spec_post_other {dq : Dfrac} {srcBs : List (BitVec 8)}
    {args rets : List Val} (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (memcpyBupdV4Spec dq srcBs).post args rets ⊢ ⌜False⌝ := by
  dsimp only [memcpyBupdV4Spec]
  split
  · rename_i dst src len rv; exact absurd rfl (hne rv)
  · exact Entails.refl _

theorem envGet_cons_zero (v : Val) (env : List Val) :
    envGet (v :: env) 0 = v := rfl

theorem envGet_cons_succ (v : Val) (env : List Val) (n : Nat) :
    envGet (v :: env) (n + 1) = envGet env n := rfl

end -- public section

private theorem bv8_zext64_trunc32 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem bv32_zext64_trunc8 (x : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 x) = BitVec.truncate 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem bv64_ule_and_ne (a b : BitVec 64) :
    (a.ule b && !(b == a)) = a.ult b := by
  by_cases h : a.toNat < b.toNat
  · have hle : a.ule b = true := by simp [BitVec.ule]; omega
    have hne : (b == a) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; subst heq; omega
    have hlt : a.ult b = true := by simp [BitVec.ult]; omega
    simp [hle, hne, hlt]
  · have hlt : a.ult b = false := by simp [BitVec.ult]; omega
    by_cases heq : b = a
    · subst heq; simp [hlt]
    · have hle : a.ule b = false := by
        simp [BitVec.ule]
        have : b.toNat ≠ a.toNat := fun h' => heq (BitVec.eq_of_toNat_eq h')
        omega
      simp [hle, hlt]

private theorem bv64_sub_eq_zero_iff (a b : BitVec 64) :
    (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      exact h (by rw [← BitVec.sub_add_cancel a b, heq, BitVec.zero_add])
    simp [hne, beq_eq_false_iff_ne.mpr h]

private theorem eval_grow_cap_bv_eq {curBv : BitVec 64} {curCap newLen : Nat}
    (hcur : curBv = BitVec.ofNat 64 curCap)
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    let lenBv := BitVec.ofNat 64 newLen
    let m := if (curBv <<< 1).ult lenBv = true then lenBv else curBv <<< 1
    let rounded := (m &&& 18446744073709551608#64) + 8#64
    let hiMask := bvInsertBits 48 16 18446744073709551603#64 32767#64
    let clamped := if hiMask.ult curBv = true then 18446744073709551608#64 else rounded
    (if (clamped == 24#64) = true then BitVec.zeroExtend W.w64.bits 26#32 else clamped) =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
  subst hcur
  exact eval_grow_cap_bv hcur_ge hcur_lt hmax

/-! ## 5. Main `wpFnTerm` Body Proof (`stringAssignExt_wp`) -/

private theorem assignExt_sso_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hSrc64 : srcPtr.toNat + newBs.length ≤ 2 ^ 64) (hnewLen_lt64 : newBs.length < 2 ^ 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec dq newBs))
    (hMemmove : arm64V4Arch.hasCall envCtx 3 2 (memcpyBupdV4Spec dq newBs))
    (slack : List (BitVec 8)) :
    (LibcxxStringSsoMatAt strPtr oldBs slack ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAssignExt_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] := by
  let post : List Val → SepProp := fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
    LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
    (∃ₛ phys' slots', heap phys' slots'))
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAssignExt_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  unfold LibcxxStringSsoMatAt
  refine Entails.trans (Q := ⌜oldBs.length ≤ 22 ∧ slack.length = 22 - oldBs.length⌝ ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full oldBs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (oldBs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (oldBs.length + 2)) .full slack ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨holdLen, hslack⟩ => ?_)
  have h24 : (ssoBytes24 oldBs slack).length = 24 := ssoBytes24_length holdLen hslack
  have hSsoEq := ssoMat_eq_ptsTo24 strPtr holdLen hslack
  refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗
      (ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)) (by rw [← hSsoEq]; sep_perm) ?_
  have hStrVa : ptsTo strPtr .full (ssoBytes24 oldBs slack) ⊢
      ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ := by
    have hne : ssoBytes24 oldBs slack ≠ [] := by intro h; simp [h] at h24
    have := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes24 oldBs slack) hne
    rwa [h24] at this
  refine Entails.trans (sepConj_mono (assert_pure_left hStrVa) (Entails.refl _)) ?_
  refine Entails.trans (Q := ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun hStrVa => ?_)
  have hStr64 : strPtr.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hStrVa; omega
  let w0 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 0
  let w2 := Arm64.word64OfBytesLE (ssoBytes24 oldBs slack) 16
  have hw0_and1 : w0 &&& 1#64 = 0#64 := ssoBytes24_word0_and1 holdLen hslack
  have hb0_and1 : (BitVec.ofNat 8 (oldBs.length * 2)).zeroExtend 32 &&& 1#32 = 0#32 :=
    sso_b0_and1 holdLen
  -- Block 0
  wp_erased_enter
  refine wpOps_load_u64_slice (idx := 0) (v := w0) (by simp [envGet]) (by omega)
    (ssoBytes24_read_u64 holdLen hslack (by omega)) ?_
  refine wpOps_load_u8_slice (idx := 0) (b := BitVec.ofNat 8 (oldBs.length * 2))
    (by simp [envGet]) (by omega) ssoBytes24_read0_u8 ?_
  wp_erased_steps
  simp only [bv8_zext64_trunc32, hb0_and1, beq_self_eq_true, ↓reduceIte, BitVec.zero_or]
  wp_erased_split hbr0
  · -- Block 5 (SSO fast)
    have hnewLe22 : newBs.length ≤ 22 := by
      rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewLen_lt64] at hbr0
      have h22 : (BitVec.zeroExtend 64 22#32).toNat = 22 := rfl
      rw [h22] at hbr0; exact decide_eq_true_eq.mp hbr0
    wp_erased_steps
    -- Split `ssoBytes24` into byte0, `[1..1+newLen)`, `[1+newLen]`, `[2+newLen..24)`
    let all24 := ssoBytes24 oldBs slack
    have hall24 : all24.length = 24 := h24
    have hspAll : all24 = [all24[0]'(by omega)] ++ (all24.drop 1).take newBs.length ++
        [all24[newBs.length + 1]'(by omega)] ++ all24.drop (newBs.length + 2) := by
      have hA : all24 = all24.take 1 ++ all24.drop 1 := (List.take_append_drop 1 all24).symm
      have hB : all24.drop 1 = (all24.drop 1).take newBs.length ++ (all24.drop 1).drop newBs.length :=
        (List.take_append_drop newBs.length _).symm
      have hC : (all24.drop 1).drop newBs.length =
          ((all24.drop 1).drop newBs.length).take 1 ++ ((all24.drop 1).drop newBs.length).drop 1 :=
        (List.take_append_drop 1 _).symm
      have ht1 : all24.take 1 = [all24[0]'(by omega)] := by simp [all24, ssoBytes24]
      have ht2 : ((all24.drop 1).drop newBs.length).take 1 = [all24[newBs.length + 1]'(by omega)] := by
        rw [List.drop_drop]
        have hidx : newBs.length + 1 < all24.length := by omega
        have hne : all24.drop (1 + newBs.length) ≠ [] := by
          intro he; have := congrArg List.length he; simp [hall24] at this; omega
        match hdrop : all24.drop (1 + newBs.length) with
        | [] => exact (hne hdrop).elim
        | a :: t =>
          have ha : a = all24[newBs.length + 1]'(by omega) := by
            have := congrArg (fun l => l[0]?) hdrop
            simp [List.getElem?_drop, show 1 + newBs.length = newBs.length + 1 by omega,
              List.getElem?_eq_getElem hidx] at this
            exact this.symm
          simp [ha]
      rw [List.append_assoc, List.append_assoc]
      conv => lhs; rw [hA, ht1, hB, hC, ht2, List.drop_drop, List.drop_drop]
      simp only [show 1 + (newBs.length + 1) = newBs.length + 2 by omega]
    have hMidLen : ((all24.drop 1).take newBs.length).length = newBs.length := by
      rw [List.length_take, List.length_drop, hall24]; omega
    have hTailLen : (all24.drop (newBs.length + 2)).length = 22 - newBs.length := by
      rw [List.length_drop, hall24]; omega
    have hb0Eq : all24[0]'(by omega) = BitVec.ofNat 8 (oldBs.length * 2) := by
      simp [all24, ssoBytes24]
    have hSsoSplit : ptsTo strPtr .full all24 =
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full ((all24.drop 1).take newBs.length) ∗
         ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
         ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2))) := by
      conv => lhs; rw [hspAll, hb0Eq]
      rw [ptsTo_append (by simp [hTailLen]; omega),
          ptsTo_append (by simp []; omega),
          ptsTo_append (by simp []; omega)]
      have hL1 : ([BitVec.ofNat 8 (oldBs.length * 2)]).length = 1 := rfl
      have hL2 : ([BitVec.ofNat 8 (oldBs.length * 2)] ++ (all24.drop 1).take newBs.length).length =
          newBs.length + 1 := by simp []; omega
      have hL3 : ([BitVec.ofNat 8 (oldBs.length * 2)] ++ (all24.drop 1).take newBs.length ++
          [all24[newBs.length + 1]'(by omega)]).length = newBs.length + 2 := by
        simp []; omega
      rw [hL1, hL2, hL3, ← bv64_add_1_comm strPtr newBs.length]
      unfold ptsToU8
      exact Entails.antisymm (by sep_perm) (by sep_perm)
    refine wpOps_call_ret64 hMemmove
      (F := ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
        ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
        ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2)) ∗
        heap physAvail slotsAvail)
      (postBody := fun rv => ptsTo (strPtr + 1#64) .full newBs ∗ ptsTo srcPtr dq newBs ∗
        ⌜rv = strPtr + 1#64⌝)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hw0_and1, beq_self_eq_true,
          evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.asBool, Val.decodeLE, Val.ty,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, BitVec.zero_or, memcpyBupdV4Spec]
        rw [show ssoBytes24 oldBs slack = all24 from rfl, hSsoSplit]
        have hdst64 : (strPtr + 1#64).toNat + (BitVec.ofNat 64 newBs.length).toNat ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hlenEq : newBs.length = (BitVec.ofNat 64 newBs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        refine Entails.trans (Q := (ptsTo (strPtr + 1#64) .full ((all24.drop 1).take newBs.length) ∗
            ptsTo srcPtr dq newBs) ∗
            (ptsToU8 strPtr .full (BitVec.ofNat 8 (oldBs.length * 2)) ∗
             ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
             ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2)) ∗
             heap physAvail slotsAvail))
          (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, hdst64, by omega⟩
            (sepConj_mono (by
              rw [← hlenEq]
              have hu := ptsTo_uninit_of_full (strPtr + 1#64) ((all24.drop 1).take newBs.length)
              rw [hMidLen] at hu; exact hu) (Entails.refl _)))
            (Entails.refl _)))
      (fun rv => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hw0_and1, beq_self_eq_true,
          evalCorePureOp, evalBinOp, argAt, Val.asInt, Val.asBool, Val.decodeLE, Val.ty,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, BitVec.zero_or, memcpyBupdV4Spec]
        exact Entails.refl _)
      (fun _ hne => memcpyBupdV4Spec_post_other hne)
      fun rv => ?_
    refine Entails.trans (Q := ⌜rv = strPtr + 1#64⌝ ∗
        (ptsTo strPtr .full [BitVec.ofNat 8 (oldBs.length * 2)] ∗
          ptsTo (strPtr + 1#64) .full newBs ∗ ptsTo srcPtr dq newBs ∗
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 newBs.length) .full [all24[newBs.length + 1]'(by omega)] ∗
          ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full (all24.drop (newBs.length + 2)) ∗
          heap physAvail slotsAvail))
      (by unfold ptsToU8; sep_perm) (pure_sepConj_elim_left fun _ => ?_)
    wp_erased_steps
    simp only [sso_b0_and1_64 holdLen, hw0_and1, beq_self_eq_true, bne_self_eq_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Block 6 (SSO length write) -> Block 8 (NUL write) -> Block 9 (ret)
    wp_erased_steps
    wp_erased_steps
    wp_erased_steps
    -- Close SSO fast postcondition
    dsimp only [post]
    have hb0New : BitVec.truncate 8
        ((BitVec.truncate 32 (BitVec.ofNat 64 newBs.length)) <<< 1) =
        BitVec.ofNat 8 (newBs.length * 2) := sso_lsl1_byte hnewLe22
    have h08 : BitVec.truncate 8 0#64 = 0#8 := rfl
    rw [bv32_zext64_trunc8, hb0New, h08, bv64_add_1_comm, BitVec.zero_or]
    have hTailUninit : ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full
        (all24.drop (newBs.length + 2)) ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (newBs.length + 2)) (22 - newBs.length) := by
      simpa [hTailLen] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (newBs.length + 2))
        (all24.drop (newBs.length + 2))
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (newBs.length + 2)) .full
        (all24.drop (newBs.length + 2)) ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8 ∗
         ptsTo (strPtr + 1#64) .full newBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
      (by unfold ptsToU8; sep_perm)
      (Entails.trans (sepConj_mono hTailUninit (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 (newBs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full newBs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (newBs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (newBs.length + 2)) (22 - newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      (by sep_perm)
      (sepConj_mono ?_
        (sepConj_mono (Entails.refl _) (heap_pack_exists physAvail slotsAvail)))
    unfold LibcxxStringAt LibcxxStringSsoAt
    exact Entails.trans (pure_sepConj_intro_left hnewLe22 (by sep_perm)) (sepOr_intro_left _ _)
  · -- Block 1 (SSO grow)
    have hnewGt22 : 22 < newBs.length := by
      rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewLen_lt64] at hbr0
      have h22 : (BitVec.zeroExtend 64 22#32).toNat = 22 := rfl
      rw [h22] at hbr0; simp at hbr0; omega
    have hmaxReq : Pure.alignAllocSize (2 * newBs.length) ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      (hguard hnewGt22 _ (Nat.le_refl _)).1
    have hcapLeBound : assignGrowCap 22 newBs.length ≤ Pure.alignAllocSize (2 * newBs.length) :=
      assignGrowCap_le_bound hnewGt22
    have ⟨hcapReq, hcapPhys, hcapSlots⟩ := hguard hnewGt22 _ hcapLeBound
    have hcapGe48 : 48 ≤ assignGrowCap 22 newBs.length := assignGrowCap_ge_48 (by omega)
    have hcapEven : assignGrowCap 22 newBs.length % 2 = 0 := assignGrowCap_even 22 newBs.length
    have hcapGtLen : newBs.length < assignGrowCap 22 newBs.length := assignGrowCap_gt_newLen 22 newBs.length
    have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
    have hCapEq := eval_grow_cap_bv_eq (curBv := BitVec.zeroExtend 64 22#32) (curCap := 22)
      (newLen := newBs.length) rfl (by omega) hnewGt22 hmaxReq
    dsimp only at hCapEq
    have hNewCapMax : max (BitVec.ofNat 64 (assignGrowCap 22 newBs.length)).toNat 1 =
        assignGrowCap 22 newBs.length := by
      rw [BitVec.toNat_ofNat]; omega
    wp_erased_steps
    have hovf : evalOvfPred .addU .w64 (BitVec.ofNat 64 newBs.length) 9#64 = false := by
      simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]
      simp; omega
    rw [hovf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2
    wp_erased_steps
    refine wpOps_call_ret64 hNew
      (F := ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗ ptsTo srcPtr dq newBs)
      (postBody := fun newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + assignGrowCap 22 newBs.length ≤ USER_VA_LIMIT ∧
          newPtr.toNat + assignGrowCap 22 newBs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit newPtr (assignGrowCap 22 newBs.length) ∗
        block newPtr (assignGrowCap 22 newBs.length) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          Option.getD_some, hw0_and1, beq_self_eq_true, ↓reduceIte,
          BitVec.zero_or, bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq,
          cxxNewV4Spec, hNewCapMax]
        exact Entails.trans (Q := heap physAvail slotsAvail ∗
            (ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗ ptsTo srcPtr dq newBs)) (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hcapReq, hcapPhys, hcapSlots⟩ (Entails.refl _))
            (Entails.refl _)))
      (fun newPtr => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          Option.getD_some, hw0_and1, beq_self_eq_true, ↓reduceIte,
          BitVec.zero_or, bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq,
          cxxNewV4Spec, hNewCapMax]
        exact Entails.refl _)
      (fun _ hne => cxxNewV4Spec_post_other hne)
      fun newPtr => ?_
    refine Entails.trans (Q :=
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + assignGrowCap 22 newBs.length ≤ USER_VA_LIMIT ∧
          newPtr.toNat + assignGrowCap 22 newBs.length ≤ 2 ^ 64⌝ ∗
        (ptsToUninit newPtr (assignGrowCap 22 newBs.length) ∗
          block newPtr (assignGrowCap 22 newBs.length) ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)) ∗
          ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗ ptsTo srcPtr dq newBs))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_)
    wp_erased_steps
    rw [uninit_split3 hcapGtLen (by omega)]
    refine wpOps_call_ret64 hMemcpy
      (F := ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
          (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
        block newPtr (assignGrowCap 22 newBs.length) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      (postBody := fun rv => ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗ ⌜rv = newPtr⌝)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, memcpyBupdV4Spec]
        have hlenEq : newBs.length = (BitVec.ofNat 64 newBs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        refine Entails.trans (Q := (ptsToUninit newPtr newBs.length ∗ ptsTo srcPtr dq newBs) ∗
            (ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
                (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
              block newPtr (assignGrowCap 22 newBs.length) ∗
              heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
                (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length))))
          (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, by omega, by omega⟩
            (sepConj_mono (by rw [← hlenEq]; exact bupd_intro _) (Entails.refl _)))
            (Entails.refl _)))
      (fun rv => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, memcpyBupdV4Spec]
        exact Entails.refl _)
      (fun _ hne => memcpyBupdV4Spec_post_other hne)
      fun rv => ?_
    refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
        (ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
          ptsTo strPtr .full (ssoBytes24 oldBs slack) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
            (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
          block newPtr (assignGrowCap 22 newBs.length) ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length))))
      (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
    wp_erased_steps
    simp only [BitVec.zero_or]
    wp_erased_steps
    simp only [hw0_and1, beq_self_eq_true, ↓reduceIte,
      bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq]
    -- Block 4 (write 3 Long header u64s) -> Block 9 (ret)
    rw [ptsTo24_split3 strPtr h24]
    have hL0 : ((ssoBytes24 oldBs slack).take 8).length = 8 := by simp [h24]
    have hL1 : (((ssoBytes24 oldBs slack).drop 8).take 8).length = 8 := by simp [h24]
    have hL2 : ((ssoBytes24 oldBs slack).drop 16).length = 8 := by simp [h24]
    wp_erased_steps
    wp_erased_steps
    -- Close SSO grow postcondition
    dsimp only [post]
    refine Entails.trans ?_ (bupd_intro _)
    rw [BitVec.zero_or]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo newPtr .full newBs ∗ ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo newPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs (assignGrowCap 22 newBs.length) newPtr ∗
        ptsTo srcPtr dq newBs ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (assignGrowCap 22 newBs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full newPtr ∗
         ptsTo newPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
           (assignGrowCap 22 newBs.length - (newBs.length + 1)) ∗
         block newPtr (assignGrowCap 22 newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap 22 newBs.length))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap 22 newBs.length)))
      (by
        rw [← hBuf]
        unfold ptsToU64
        sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven (by omega) hcapGtLen hnpNe hnpVa)
        (Entails.refl _))

private theorem wpOps_store_u8_bupd
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {addr : BitVec 64} {v : BitVec 8} {Q R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 v)
    (hCont : (ptsTo addr .full [v] ∗ Q ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    ((|==> (ptsToUninit addr 1 ∗ Q)) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  dsimp only [wpOps]
  have hS := wpOp_store_bupd_intro arm64V4Arch .erased envCtx cfg ab onExit .w8 addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
    (P := (|==> (ptsToUninit addr 1 ∗ Q)) ∗ R)
  simp only [arm64V4Arch_emitLeak_erased, hAddr, hVal, Val.encodeLE, MemW.bytes] at hS
  refine Entails.trans (Q := emp ∗ ((|==> (ptsToUninit addr 1 ∗ Q)) ∗ R))
    (by sep_perm) (hS (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  refine Entails.trans (Q := ptsToUninit addr 1 ∗ (Q ∗ R)) (by sep_perm)
    (sepConj_mono (sepOr_intro_left _ _) (sepImp_intro ?_))
  refine Entails.trans (Q := ptsTo addr .full [v] ∗ Q ∗ R) ?_ hCont
  change ((Q ∗ R) ∗ ptsTo addr .full [v]) ⊢ _
  sep_perm

private theorem assignExt_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hSrc64 : srcPtr.toNat + newBs.length ≤ 2 ^ 64) (hnewLen_lt64 : newBs.length < 2 ^ 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec dq newBs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 2 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemmove : arm64V4Arch.hasCall envCtx 3 2 (memcpyBupdV4Spec dq newBs))
    (cap : Nat) (dataPtr : BitVec 64) :
    (LibcxxStringLongAt block strPtr oldBs cap dataPtr ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAssignExt_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] := by
  let post : List Val → SepProp := fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
    LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
    (∃ₛ phys' slots', heap phys' slots'))
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAssignExt_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  unfold LibcxxStringLongAt
  refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ oldBs.length < cap ∧ dataPtr ≠ 0#64 ∧
      dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm)
    (pure_sepConj_elim_left fun ⟨hcapEven, hcapGe24, holdLenLt, hdataNe, hdataVa⟩ => ?_)
  have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  have hdata64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
  let w0 : BitVec 64 := BitVec.ofNat 64 cap ||| 1#64
  let b0 : BitVec 8 := w0.extractLsb' 0 8
  have hw0_and1 : w0 &&& 1#64 = 1#64 := long_w0_and1 cap
  have hb0_and1 : b0.zeroExtend 32 &&& 1#32 = 1#32 := long_b0_and1 cap
  have hb0_and1_64 : b0.zeroExtend 64 &&& 1#64 = 1#64 := long_b0_and1_64 cap
  have hcapMask : w0 &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap :=
    bv64_mask_even_long hcapEven hcap64
  have hcapSub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h1eq0_32 : ((1#32 == 0#32) = true) = False := by decide
  have h1eq0_64 : (1#64 == 0#64) = false := by decide
  have h1ne0_64 : ((1#64 != 0#64) = true) = True := by decide
  -- Block 0
  wp_erased_enter
  refine wpOps_load_u64_cell (addr := strPtr) (v := w0) (by simp [envGet]) ?_
  refine wpOps_load_u8_slice (idx := 0) (b := b0) (by simp [envGet])
    (by simp [Arm64.leBytes64]) (by simp [AtomSep.Pure.readSlice, Arm64.leBytes64, b0]) ?_
  wp_erased_steps
  simp only [bv8_zext64_trunc32, hb0_and1, h1eq0_32, ↓reduceIte, hcapMask, hcapSub1, BitVec.zero_or]
  wp_erased_split hbr0
  · -- Block 5 (Long fast path: `newBs.length < cap`)
    have hnewLtCap : newBs.length < cap := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnewLen_lt64, Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)] at hbr0
      have := decide_eq_true_eq.mp hbr0; omega
    wp_erased_steps
    have hSplitBuf : (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ⊢
        (|==> ptsToUninit dataPtr newBs.length) ∗
        (|==> (ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)))) := by
      by_cases hle : newBs.length ≤ oldBs.length + 1
      · let fullOld := oldBs ++ [0#8]
        have hfl : fullOld.length = oldBs.length + 1 := by simp [fullOld]
        have hsp : fullOld = fullOld.take newBs.length ++ fullOld.drop newBs.length :=
          (List.take_append_drop newBs.length fullOld).symm
        have htlen : (fullOld.take newBs.length).length = newBs.length := by
          rw [List.length_take, hfl]; omega
        have hdlen : (fullOld.drop newBs.length).length = oldBs.length + 1 - newBs.length := by
          rw [List.length_drop, hfl]
        have hSplit1 : ptsTo dataPtr .full fullOld =
            (ptsTo dataPtr .full (fullOld.take newBs.length) ∗
             ptsTo (dataPtr + BitVec.ofNat 64 newBs.length) .full (fullOld.drop newBs.length)) := by
          conv => lhs; rw [hsp]
          rw [ptsTo_append (by omega), htlen]
        rw [show oldBs ++ [0#8] = fullOld from rfl, hSplit1]
        refine Entails.trans (Q := ptsTo dataPtr .full (fullOld.take newBs.length) ∗
            (ptsTo (dataPtr + BitVec.ofNat 64 newBs.length) .full (fullOld.drop newBs.length) ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))))
          (by sep_perm)
          (sepConj_mono
            (by simpa [htlen] using ptsTo_uninit_of_full dataPtr (fullOld.take newBs.length))
            (Entails.trans (ptsTo_merge_uninit (outCap := cap - newBs.length)
                (by rw [hdlen, bv64_add_ofNat_assoc]; congr 2; omega)
                (by rw [hdlen]; omega) (by omega))
              (bupd_mono (by
                have h1 : 1 + (cap - (newBs.length + 1)) = cap - newBs.length := by omega
                conv => lhs; rw [← h1]
                rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
                exact Entails.refl _))))
      · have hgt : oldBs.length + 1 < newBs.length := by omega
        have hrem : (newBs.length - (oldBs.length + 1)) + (cap - newBs.length) =
            cap - (oldBs.length + 1) := by omega
        conv => lhs; rw [← hrem]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc,
          show oldBs.length + 1 + (newBs.length - (oldBs.length + 1)) = newBs.length by omega]
        refine Entails.trans (Q := (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (newBs.length - (oldBs.length + 1))) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) (cap - newBs.length))
          (by sep_perm)
          (sepConj_mono
            (ptsTo_merge_uninit (by simp) (by simp; omega) (by omega))
            (by
              refine Entails.trans ?_ (bupd_intro _)
              have h1 : 1 + (cap - (newBs.length + 1)) = cap - newBs.length := by omega
              conv => lhs; rw [← h1]
              rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
              exact Entails.refl _))
    refine Entails.trans (Q := (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ∗
        (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          block dataPtr cap ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
      (by sep_perm)
      (Entails.trans (sepConj_mono hSplitBuf (Entails.refl _)) ?_)
    refine wpOps_call_ret64 hMemmove
      (F := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        (|==> (ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)))) ∗
        block dataPtr cap ∗ heap physAvail slotsAvail)
      (postBody := fun rv => ptsTo dataPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗ ⌜rv = dataPtr⌝)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hw0_and1, h1eq0_64,
          Bool.not_false, ↓reduceIte, BitVec.zero_or, memcpyBupdV4Spec]
        have hlenEq : newBs.length = (BitVec.ofNat 64 newBs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        refine Entails.trans (Q := ((|==> ptsToUninit dataPtr newBs.length) ∗ ptsTo srcPtr dq newBs) ∗
            (ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              (|==> (ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)))) ∗
              block dataPtr cap ∗ heap physAvail slotsAvail))
          (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, by rw [← hlenEq]; omega, by rw [← hlenEq]; omega⟩
            (sepConj_mono (by rw [← hlenEq]; exact Entails.refl _) (Entails.refl _)))
            (Entails.refl _)))
      (fun rv => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hw0_and1, h1eq0_64,
          Bool.not_false, ↓reduceIte, BitVec.zero_or, memcpyBupdV4Spec]
        exact Entails.refl _)
      (fun _ hne => memcpyBupdV4Spec_post_other hne)
      fun rv => ?_
    refine Entails.trans (Q := ⌜rv = dataPtr⌝ ∗
        (ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
          ptsTo dataPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          (|==> (ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)))) ∗
          block dataPtr cap ∗ heap physAvail slotsAvail))
      (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
    refine wpOps_load_u8_slice (base := strPtr) (bs := Arm64.leBytes64 w0) (idx := 0) (b := b0)
      (by simp [envGet]) (by simp [Arm64.leBytes64]) (by simp [AtomSep.Pure.readSlice, Arm64.leBytes64, b0]) ?_
    wp_erased_steps
    simp only [hb0_and1_64, hw0_and1, h1eq0_64, h1ne0_64, Bool.not_false, ↓reduceIte]
    -- Block 7 (store newLen at strPtr+8) -> Block 8 (store NUL under |==>) -> Block 9 (ret)
    wp_erased_steps
    wp_erased_steps
    refine Entails.trans (Q := (|==> (ptsToUninit (dataPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)))) ∗
        (ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
          ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
          ptsTo dataPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          block dataPtr cap ∗ heap physAvail slotsAvail))
      (by unfold ptsToU64; sep_perm)
      (wpOps_store_u8_bupd (addr := dataPtr + BitVec.ofNat 64 newBs.length) (v := 0#8) rfl rfl ?_)
    wp_erased_steps
    wp_erased_steps
    -- Close Long fast postcondition
    dsimp only [post]
    refine Entails.trans ?_ (bupd_intro _)
    rw [BitVec.zero_or]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo dataPtr .full newBs ∗ ptsTo (dataPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo dataPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs cap dataPtr ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (newBs.length + 1)) (cap - (newBs.length + 1)) ∗
         block dataPtr cap) ∗
        ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail)
      (by
        rw [← hBuf]
        unfold ptsToU64
        sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven hcapGe24 hnewLtCap hdataNe hdataVa)
        (Entails.refl _))
  · -- Block 1 (Long grow path: `cap ≤ newBs.length`)
    have hcapLeNew : cap ≤ newBs.length := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnewLen_lt64, Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)] at hbr0
      simp at hbr0; omega
    have hnewGt22 : 22 < newBs.length := by omega
    have hcurGe22 : 22 ≤ cap - 1 := by omega
    have hcurLtNew : cap - 1 < newBs.length := by omega
    have hmaxReq : Pure.alignAllocSize (2 * newBs.length) ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
      (hguard hnewGt22 _ (Nat.le_refl _)).1
    have hcapLeBound : assignGrowCap (cap - 1) newBs.length ≤ Pure.alignAllocSize (2 * newBs.length) :=
      assignGrowCap_le_bound hcurLtNew
    have ⟨hcapReq, hcapPhys, hcapSlots⟩ := hguard hnewGt22 _ hcapLeBound
    have hcapGe48 : 48 ≤ assignGrowCap (cap - 1) newBs.length := assignGrowCap_ge_48 hcurGe22
    have hcapEven' : assignGrowCap (cap - 1) newBs.length % 2 = 0 := assignGrowCap_even (cap - 1) newBs.length
    have hcapGtLen : newBs.length < assignGrowCap (cap - 1) newBs.length := assignGrowCap_gt_newLen (cap - 1) newBs.length
    have hmax_num : Mallocng.Pure.MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
    have hCapEq := eval_grow_cap_bv_eq (curBv := BitVec.ofNat 64 (cap - 1)) (curCap := cap - 1)
      (newLen := newBs.length) rfl hcurGe22 hcurLtNew hmaxReq
    dsimp only at hCapEq
    have hNewCapMax : max (BitVec.ofNat 64 (assignGrowCap (cap - 1) newBs.length)).toNat 1 =
        assignGrowCap (cap - 1) newBs.length := by
      rw [BitVec.toNat_ofNat]; omega
    let physMid := physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap (cap - 1) newBs.length)
    let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap (cap - 1) newBs.length)
    wp_erased_steps
    have hovf : evalOvfPred .addU .w64 (BitVec.ofNat 64 newBs.length) 9#64 = false := by
      simp only [evalOvfPred, BitVec.toNat_ofNat, W.bits]
      simp; omega
    rw [hovf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 2
    wp_erased_steps
    refine wpOps_call_ret64 hNew
      (F := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo srcPtr dq newBs)
      (postBody := fun newPtr =>
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + assignGrowCap (cap - 1) newBs.length ≤ USER_VA_LIMIT ∧
          newPtr.toNat + assignGrowCap (cap - 1) newBs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit newPtr (assignGrowCap (cap - 1) newBs.length) ∗
        block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
        heap physMid slotsMid)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          Option.getD_some, hw0_and1, h1eq0_64, Bool.false_eq_true, ↓reduceIte,
          BitVec.zero_or, bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq,
          cxxNewV4Spec, hNewCapMax]
        exact Entails.trans (Q := heap physAvail slotsAvail ∗
            (ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
              block dataPtr cap ∗ ptsTo srcPtr dq newBs)) (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hcapReq, hcapPhys, hcapSlots⟩ (Entails.refl _))
            (Entails.refl _)))
      (fun newPtr => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          Option.getD_some, hw0_and1, h1eq0_64, Bool.false_eq_true, ↓reduceIte,
          BitVec.zero_or, bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq,
          cxxNewV4Spec, hNewCapMax]
        exact Entails.refl _)
      (fun _ hne => cxxNewV4Spec_post_other hne)
      fun newPtr => ?_
    refine Entails.trans (Q :=
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + assignGrowCap (cap - 1) newBs.length ≤ USER_VA_LIMIT ∧
          newPtr.toNat + assignGrowCap (cap - 1) newBs.length ≤ 2 ^ 64⌝ ∗
        (ptsToUninit newPtr (assignGrowCap (cap - 1) newBs.length) ∗
          block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
          heap physMid slotsMid ∗
          ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
          block dataPtr cap ∗ ptsTo srcPtr dq newBs))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hnpNe, _, hnpVa, hnp64⟩ => ?_)
    wp_erased_steps
    rw [uninit_split3 hcapGtLen (by omega)]
    refine wpOps_call_ret64 hMemcpy
      (F := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
        block dataPtr cap ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
          (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
        block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
        heap physMid slotsMid)
      (postBody := fun rv => ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗ ⌜rv = newPtr⌝)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, memcpyBupdV4Spec]
        have hlenEq : newBs.length = (BitVec.ofNat 64 newBs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        refine Entails.trans (Q := (ptsToUninit newPtr newBs.length ∗ ptsTo srcPtr dq newBs) ∗
            (ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
              block dataPtr cap ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
                (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
              block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
              heap physMid slotsMid))
          (by sep_perm)
          (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, by omega, by omega⟩
            (sepConj_mono (by rw [← hlenEq]; exact bupd_intro _) (Entails.refl _)))
            (Entails.refl _)))
      (fun rv => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, memcpyBupdV4Spec]
        exact Entails.refl _)
      (fun _ hne => memcpyBupdV4Spec_post_other hne)
      fun rv => ?_
    refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
        (ptsTo newPtr .full newBs ∗ ptsTo srcPtr dq newBs ∗
          ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1)) ∗
          block dataPtr cap ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 newBs.length) 1 ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
            (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
          block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
          heap physMid slotsMid))
      (by sep_perm) (pure_sepConj_elim_left fun _ => ?_)
    wp_erased_steps
    simp only [BitVec.zero_or]
    wp_erased_steps
    simp only [hw0_and1, h1eq0_64, Bool.false_eq_true, ↓reduceIte,
      bv64_sub_eq_zero_iff, bv64_ule_and_ne, hCapEq]
    -- Block 3: `_ZdlPvm(dataPtr, cap)`
    wp_erased_steps
    refine wpOps_call_void (hDel dataPtr cap physMid slotsMid)
      (F := ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo newPtr .full newBs ∗
        ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8] ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
          (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
        block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
        ptsTo srcPtr dq newBs)
      (postBody := heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, freeBlockBupdV4Spec]
        have hOldBufUninit : (ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ⊢
            |==> ptsToUninit dataPtr cap :=
          ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
        refine Entails.trans (Q := ((ptsTo dataPtr .full (oldBs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (oldBs.length + 1)) (cap - (oldBs.length + 1))) ∗
            block dataPtr cap ∗ heap physMid slotsMid) ∗
            (ptsTo strPtr .full (Arm64.leBytes64 w0) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldBs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              ptsTo newPtr .full newBs ∗
              ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8] ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
                (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
              block newPtr (assignGrowCap (cap - 1) newBs.length) ∗
              ptsTo srcPtr dq newBs))
          (by sep_perm)
          (sepConj_mono
            (pure_sepConj_intro_left ⟨trivial, hdataNe⟩
              (sepConj_mono hOldBufUninit (Entails.refl _)))
            (Entails.refl _)))
      (by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, freeBlockBupdV4Spec]
        exact Entails.refl _)
      (fun r rs => by
        simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, BitVec.zero_or, freeBlockBupdV4Spec]
        exact Entails.refl _)
      ?_
    wp_erased_steps
    -- Block 4 (write 3 Long header u64s) -> Block 9 (ret)
    wp_erased_steps
    wp_erased_steps
    -- Close Long grow postcondition
    dsimp only [post]
    refine Entails.trans ?_ (bupd_intro _)
    rw [BitVec.zero_or]
    refine pure_sepConj_intro_left rfl ?_
    have hBuf : (ptsTo newPtr .full newBs ∗ ptsTo (newPtr + BitVec.ofNat 64 newBs.length) .full [0#8]) =
        ptsTo newPtr .full (newBs ++ [0#8]) := by rw [ptsTo_append (by simp; omega)]
    refine Entails.trans (Q := LibcxxStringLongAt block strPtr newBs (assignGrowCap (cap - 1) newBs.length) newPtr ∗
        ptsTo srcPtr dq newBs ∗
        heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
      ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _)
          (sepConj_mono (Entails.refl _) (heap_pack_exists _ _)))
    refine Entails.trans (Q :=
        (ptsToU64 strPtr .full (BitVec.ofNat 64 (assignGrowCap (cap - 1) newBs.length) ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 newBs.length) ∗
         ptsToU64 (strPtr + 16#64) .full newPtr ∗
         ptsTo newPtr .full (newBs ++ [0#8]) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (newBs.length + 1))
           (assignGrowCap (cap - 1) newBs.length - (newBs.length + 1)) ∗
         block newPtr (assignGrowCap (cap - 1) newBs.length)) ∗
        ptsTo srcPtr dq newBs ∗
        heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
      (by
        rw [← hBuf]
        unfold ptsToU64
        sep_perm)
      (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven' (by omega) hcapGtLen hnpNe hnpVa)
        (Entails.refl _))

public section

/-- Complete V4 `.erased` `wpFnTerm` body proof for `stringAssignExt_l1`
    (`basic_string<char>::__assign_external(const char*, size_t)`), covering both SSO and Long
    strings on both the zero-allocation fast path and the heap-growth + `_ZdlPvm` path. -/
theorem stringAssignExt_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (strPtr srcPtr : BitVec 64)
    (hguard : 22 < newBs.length →
      ∀ c : Nat, c ≤ Pure.alignAllocSize (2 * newBs.length) →
        c ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemcpy : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec dq newBs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 2 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemmove : arm64V4Arch.hasCall envCtx 3 2 (memcpyBupdV4Spec dq newBs)) :
    (LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAssignExt_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr newBs ∗ ptsTo srcPtr dq newBs ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] := by
  have hSrcVa : (ptsTo srcPtr dq newBs) ⊢
      ⌜srcPtr.toNat + newBs.length ≤ 2 ^ 64 ∧ newBs.length < 2 ^ 64⌝ := by
    by_cases hne : newBs = []
    · rw [hne, List.length_nil, Nat.add_zero]
      exact pure_intro ⟨Nat.le_of_lt srcPtr.isLt, by decide⟩
    · refine Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro ?_)
      unfold USER_VA_LIMIT at h; omega
  refine Entails.trans
    (sepConj_mono (Entails.refl _) (sepConj_mono (assert_pure_left hSrcVa) (Entails.refl _))) ?_
  refine Entails.trans (Q := ⌜srcPtr.toNat + newBs.length ≤ 2 ^ 64 ∧ newBs.length < 2 ^ 64⌝ ∗
      (LibcxxStringMatAt block strPtr oldBs ∗ ptsTo srcPtr dq newBs ∗ heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hSrc64, hnewLen_lt64⟩ => ?_)
  unfold LibcxxStringMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack =>
      assignExt_sso_wp heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr
        hSrc64 hnewLen_lt64 hguard hNew hMemcpy hMemmove slack
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr =>
      assignExt_long_wp heap block dq oldBs newBs physAvail slotsAvail strPtr srcPtr
        hSrc64 hnewLen_lt64 hguard hNew hMemcpy hDel hMemmove cap dataPtr

end -- public section

end VerifiedLibraries.Libcxx
