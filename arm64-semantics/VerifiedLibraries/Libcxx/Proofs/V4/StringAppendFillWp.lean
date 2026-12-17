/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Generated.StringAppendFillDecomp
public import VerifiedLibraries.Libcxx.Proofs.V4.StringAssignExtWp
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
# ProofLib V4 Body WP Proof for `basic_string<char>::append(size_t, char)`

Proves the complete `wpFnTerm` body theorem for `stringAppendFill_l1` (from generated
`StringAppendFillDecomp`) across all five paths (`count = 0` no-op return, SSO in-place fill,
Long in-place fill, SSO-to-Long growth, and Long-to-Long growth with `_ZdlPvm`), reusing the
shared V4 string WP infrastructure from `StringAssignExtWp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open Generated.StringAppendFillDecomp

/-! ## 1. Public `memset` V4 Callee Adapter -/

public section

/-- V4 `V4CallSpec` for `memset(dst, c, n)` (`lcxxCc3_1`) accepting a ghost-updatable
    `|==> ptsToUninit dst n` destination buffer so both fresh uninitialized allocations and
    in-place overwritten string tails share one uniform callee contract. -/
@[expose] def memsetBupdV4Spec : V4CallSpec SepProp where
  cc := 6
  pre := fun
    | [.int .w64 dst, .int .w64 _c, .int .w64 len] =>
        ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ |==> ptsToUninit dst len.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 len], [.int .w64 rv] =>
        ptsTo dst .full (List.replicate len.toNat (c.truncate 8)) ∗ ⌜rv = dst⌝
    | _, _ => ⌜False⌝

/-- Lift an `AbiCallOk` proof for `memsetUninitSpec` to a V4 `FnSpecAt` for `memsetBupdV4Spec`. -/
theorem fnSpecAt_memsetBupdV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hOk : AbiCallOk onExit entry ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) memsetBupdV4Spec) := by
  refine fnSpecAt_of_abiCallOk_bupd (callConvToCallSig?_lcxxCc3_1 0) rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => Entails.refl _) hOk
  have hArgs : readCallConvArgs lcxxCc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
  rw [hArgs]
  dsimp only [memsetBupdV4Spec, memsetUninitSpec]
  exact Entails.trans (bupd_frame_l _ _) (bupd_mono (Entails.refl _))

theorem memsetBupdV4Spec_post_other {args rets : List Val}
    (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    memsetBupdV4Spec.post args rets ⊢ ⌜False⌝ := by
  dsimp only [memsetBupdV4Spec]
  split
  · rename_i dst c len rv; exact absurd rfl (hne rv)
  · exact Entails.refl _

end -- public section

/-! ## 2. Pure BitVec Helpers -/

private theorem ssoBytes24_word0_len {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ((Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) >>> 1) &&& 0x7f#64 =
      BitVec.ofNat 64 bs.length := by
  have h24 := ssoBytes24_length hlen hslack
  have hread := ssoBytes24_read_u64 hlen hslack (off := 0) (by omega)
  have hb0_byte : (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
    have h0 := congrArg (fun l => l[0]?) hread
    simp only [ssoBytes24, AtomSep.Pure.readSlice, Arm64.leBytes64, List.cons_append,
      List.nil_append, List.take_succ_cons, List.drop_zero, List.getElem?_cons_zero,
      Option.some.injEq] at h0
    exact h0.symm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hi7 : i < 7
  · have hm : (0x7f#64 : BitVec 64).getLsbD i = true := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hex := congrArg (fun b => b.getLsbD (i + 1)) hb0_byte
    simp only [BitVec.getLsbD_extractLsb', show i + 1 < 8 by omega, Nat.zero_add,
      decide_true, Bool.true_and] at hex
    rw [show 1 + i = i + 1 by omega, hex, hm, Bool.and_true]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
        Nat.pow_succ, Nat.mul_div_mul_right _ _ (by omega : 0 < 2)]
  · have hm : (0x7f#64 : BitVec 64).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 128 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ i)
      have hdiv : 127 % 2 ^ 64 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    have hrhs : (BitVec.ofNat 64 bs.length).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 128 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 7 ≤ i)
      have hdiv : bs.length % 2 ^ 64 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    rw [hm, Bool.and_false, hrhs]

private theorem sso_w0Low8_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (((Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 32 &&& 0xff#32).zeroExtend 64).truncate 32
      &&& 1#32 = 0#32 := by
  have h0 := ssoBytes24_word0_and1 hlen hslack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth]
  cases i with
  | zero =>
    have hb := congrArg (fun v => v.getLsbD 0) h0
    simp only [BitVec.getLsbD_and, show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (0#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.and_true] at hb
    simpa [BitVec.getLsbD_eq_getElem] using hb
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

private theorem long_w0Low8_and1 (cap : Nat) :
    ((((BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 0xff#32).zeroExtend 64).truncate 32)
      &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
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

private theorem sso_w0_trunc32_and1 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).truncate 32 &&& 1#32 = 0#32 := by
  have h0 := ssoBytes24_word0_and1 hlen hslack
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  cases i with
  | zero =>
    have hb := congrArg (fun v => v.getLsbD 0) h0
    simp only [BitVec.getLsbD_and, show (1#64 : BitVec 64).getLsbD 0 = true from rfl,
      show (0#64 : BitVec 64).getLsbD 0 = false from rfl, Bool.and_true] at hb
    simpa [BitVec.getLsbD_eq_getElem] using hb
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      have hdiv : 1 % 2 ^ 32 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv]
    simp [h1]

private theorem long_w0_trunc32_and1 (cap : Nat) :
    (BitVec.ofNat 64 cap ||| 1#64).truncate 32 &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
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

private theorem trunc8_zext32_trunc32 (c : BitVec 64) :
    ((c.truncate 32).zeroExtend 64).truncate 8 = c.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  have hi32 : i < 32 := by omega
  have hi64 : i < 64 := by omega
  simp [hi, hi32, hi64]

private theorem uninit_split4 {ptr : BitVec 64} {oldLen count cap : Nat}
    (hlt : oldLen + count < cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit ptr cap =
      (ptsToUninit ptr oldLen ∗
       ptsToUninit (ptr + BitVec.ofNat 64 oldLen) count ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (oldLen + count + 1)) (cap - (oldLen + count + 1))) := by
  rw [uninit_split3 hlt h64]
  have h1 : ptsToUninit ptr (oldLen + count) =
      (ptsToUninit ptr oldLen ∗ ptsToUninit (ptr + BitVec.ofNat 64 oldLen) count) :=
    ptsToUninit_add (by omega)
  rw [h1]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem ssoBytes24_split_u64 (strPtr : BitVec 64) {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo strPtr .full (ssoBytes24 bs slack) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) := by
  have h24 := ssoBytes24_length hlen hslack
  rw [ptsTo24_split3 strPtr h24]
  have h0 : (ssoBytes24 bs slack).take 8 =
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) := by
    simpa [AtomSep.Pure.readSlice] using ssoBytes24_read_u64 hlen hslack (off := 0) (by omega)
  have h1 : ((ssoBytes24 bs slack).drop 8).take 8 =
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) := by
    simpa [AtomSep.Pure.readSlice] using ssoBytes24_read_u64 hlen hslack (off := 8) (by omega)
  have h2 : (ssoBytes24 bs slack).drop 16 =
      Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) := by
    have hr := ssoBytes24_read_u64 hlen hslack (off := 16) (by omega)
    simpa [AtomSep.Pure.readSlice,
      List.take_of_length_le (show ((ssoBytes24 bs slack).drop 16).length ≤ 8 by simp [h24])] using hr
  unfold ptsToU64; rw [h0, h1, h2]

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  have hi64 : i < 64 := by omega
  simp [hi, hi64]

private theorem sso_lsl1_byte_l1 {n : Nat} (_hle : n ≤ 22) :
    (((BitVec.ofNat 64 n).truncate 32 <<< 1).zeroExtend 64).truncate 8 =
      BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem sso_w0_byte0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
  have hread := ssoBytes24_read_u64 hlen hslack (off := 0) (by omega)
  have h0 := congrArg (fun l => l[0]?) hread
  simp only [ssoBytes24, AtomSep.Pure.readSlice, Arm64.leBytes64, List.cons_append,
    List.nil_append, List.take_succ_cons, List.drop_zero, List.getElem?_cons_zero,
    Option.some.injEq] at h0
  exact h0.symm

private theorem ptsToU64_split_u8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 a dq v =
      (ptsToU8 a dq (v.extractLsb' 0 8) ∗ ptsTo (a + 1#64) dq (Arm64.leBytes64 v).tail) := by
  unfold ptsToU64 ptsToU8
  have h : Arm64.leBytes64 v = [v.extractLsb' 0 8] ++ (Arm64.leBytes64 v).tail := rfl
  conv => lhs; rw [h]
  rw [ptsTo_append (by simp [Arm64.leBytes64])]
  rfl

private theorem grow_mBv_eq {curCap newLen : Nat}
    (hcur_lt : curCap < newLen) (hnew_lt : 2 * newLen < 2 ^ 64) :
    (if (BitVec.ofNat 64 curCap <<< 1).ult (BitVec.ofNat 64 newLen) = true then
      BitVec.ofNat 64 newLen else BitVec.ofNat 64 curCap <<< 1) =
      BitVec.ofNat 64 (max newLen (2 * curCap)) := by
  have hdbl : (BitVec.ofNat 64 curCap <<< 1) = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  rw [hdbl]
  by_cases h : (BitVec.ofNat 64 (2 * curCap)).ult (BitVec.ofNat 64 newLen) = true
  · rw [h]; simp only [↓reduceIte]
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    have hlt : 2 * curCap < newLen := decide_eq_true_eq.mp h
    rw [Nat.max_eq_left (by omega)]
  · have hfalse : (BitVec.ofNat 64 (2 * curCap)).ult (BitVec.ofNat 64 newLen) = false :=
      Bool.eq_false_iff.mpr h
    rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : newLen ≤ 2 * curCap := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      have : ¬(2 * curCap < newLen) := fun hc => h (decide_eq_true hc)
      omega
    rw [Nat.max_eq_right hge]

private theorem grow_hiMask_eq :
    bvInsertBits 48 16 0xfffffffffffffff3#64 0x7fff#64 = 0x7ffffffffffffff3#64 := by decide

private theorem grow_rounded_eq {curCap newLen : Nat}
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    ((BitVec.ofNat 64 (max newLen (2 * curCap)) &&& 0xfffffffffffffff8#64) + 8#64) =
      BitVec.ofNat 64 (assignGrowCap curCap newLen) := by
  have hbound : max newLen (2 * curCap) + 8 < 2 ^ 64 := by
    unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at hmax
    split at hmax <;> omega
  rw [assignGrowCap_eq hcur_ge]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have : ((max newLen (2 * curCap) / 8) * 8 + 8) = (max newLen (2 * curCap) / 8 + 1) * 8 := by omega
  rw [this, Nat.mod_eq_of_lt (by omega)]

private theorem grow_mBv_uge_eq {curCap newLen : Nat}
    (hcur_lt : curCap < newLen) (hnew_lt : 2 * newLen < 2 ^ 64) :
    (if ((BitVec.ofNat 64 curCap <<< 1).ule (BitVec.ofNat 64 newLen) &&
          !(BitVec.ofNat 64 newLen - (BitVec.ofNat 64 curCap <<< 1) == 0#64)) = true then
      BitVec.ofNat 64 newLen else BitVec.ofNat 64 curCap <<< 1) =
      BitVec.ofNat 64 (max newLen (2 * curCap)) := by
  have hdbl : (BitVec.ofNat 64 curCap <<< 1) = BitVec.ofNat 64 (2 * curCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  rw [hdbl]
  have hcond : ((BitVec.ofNat 64 (2 * curCap)).ule (BitVec.ofNat 64 newLen) &&
      !(BitVec.ofNat 64 newLen - BitVec.ofNat 64 (2 * curCap) == 0#64)) =
      (BitVec.ofNat 64 (2 * curCap)).ult (BitVec.ofNat 64 newLen) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule, BitVec.ult,
      decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * curCap < 2 ^ 64)]
    constructor
    · rintro ⟨hge, hne⟩
      have hneNat : newLen ≠ 2 * curCap := by
        intro heq; apply hne; rw [heq]; bv_solve
      omega
    · intro hlt
      refine ⟨by omega, ?_⟩
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newLen < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * curCap < 2 ^ 64)] at this
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      omega
  rw [hcond, ← hdbl]
  exact grow_mBv_eq hcur_lt hnew_lt

private theorem val_select_w64_eq (c : Bool) (a b : BitVec 64) :
    (if (if c = true then Val.int W.w64 a else Val.int W.w64 b).ty = Ty.int W.w64 then
       if c = true then Val.int W.w64 a else Val.int W.w64 b
     else Val.default (Ty.int W.w64)) =
    Val.int W.w64 (if c = true then a else b) := by
  cases c <;> rfl

private theorem grow_hiMask_uge_false {curCap newLen : Nat}
    (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    ((0x7ffffffffffffff3#64 : BitVec 64).ule (BitVec.ofNat 64 curCap) &&
      !(BitVec.ofNat 64 curCap - 0x7ffffffffffffff3#64 == 0#64)) = false := by
  have hlt : curCap < 0x7ffffffffffffff3 := by
    unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at hmax
    split at hmax <;> omega
  have h1 : (0x7ffffffffffffff3#64 : BitVec 64).ule (BitVec.ofNat 64 curCap) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : curCap < 2 ^ 64),
      decide_eq_false_iff_not]
    omega
  simp [h1]

private theorem grow_ne24_eq {curCap newLen : Nat}
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < newLen)
    (hmax : Pure.alignAllocSize (2 * newLen) ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (BitVec.ofNat 64 (assignGrowCap curCap newLen) - 24#64 == 0#64) = false := by
  have hge48 : 48 ≤ assignGrowCap curCap newLen := assignGrowCap_ge_48 hcur_ge
  have hle : assignGrowCap curCap newLen ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
    Nat.le_trans (assignGrowCap_le_bound hcur_lt) hmax
  have hlt64 : assignGrowCap curCap newLen < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hle; omega
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at this
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
  omega

/-- Shared Block 3 stepping helper for both SSO-grow and Long-grow paths: evaluates the 54 pure
    capacity-growth ops with zero term blowup, invokes `_Znwm(newCap)`, loads `[strPtr+16]`,
    and transfers to the `oldLen == 0` branch between Block 5 and Block 4. -/
private theorem appendFill_blk3_new_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat)
    (cBv strPtr w0Low8 countBv capMinus1 capEven w0 word2 : BitVec 64)
    (curCap oldLen count : Nat) (F : SepProp)
    (hcur : (if (w0Low8.truncate 32 &&& 1#32 == 0#32) = true then BitVec.zeroExtend 64 22#32 else capMinus1) =
      BitVec.ofNat 64 curCap)
    (hcur_ge : 22 ≤ curCap) (hcur_lt : curCap < oldLen + count)
    (hguard : Pure.alignAllocSize (2 * (oldLen + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      ∀ c, c ≤ Pure.alignAllocSize (2 * (oldLen + count)) →
        Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail)
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hCont : ∀ newPtr : BitVec 64,
      newPtr ≠ 0#64 → newPtr.toNat % 16 = 0 →
      newPtr.toNat + assignGrowCap curCap (oldLen + count) ≤ USER_VA_LIMIT →
      newPtr.toNat + assignGrowCap curCap (oldLen + count) ≤ 2 ^ 64 →
      (ptsToU64 (strPtr + 16#64) .full word2 ∗
        ptsToUninit newPtr (assignGrowCap curCap (oldLen + count)) ∗
        block newPtr (assignGrowCap curCap (oldLen + count)) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (assignGrowCap curCap (oldLen + count)))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (assignGrowCap curCap (oldLen + count))) ∗ F) ⊢
        if (BitVec.ofNat 64 oldLen == 0#64) = true then
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
            post tailPost onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 capEven, .int .w64 w0, .int .w64 newPtr,
             .int .w64 (BitVec.ofNat 64 (oldLen + count)),
             .int .w64 (BitVec.ofNat 64 (assignGrowCap curCap (oldLen + count))),
             .int .w64 word2, .int .w64 ((cBv.truncate 32).zeroExtend 64)]
        else
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
            post tailPost onExit 4
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 oldLen),
             .int .w64 capEven, .int .w64 w0, .int .w64 newPtr,
             .int .w64 (BitVec.ofNat 64 (oldLen + count)),
             .int .w64 (BitVec.ofNat 64 (assignGrowCap curCap (oldLen + count))),
             .int .w64 word2, .int .w64 ((cBv.truncate 32).zeroExtend 64)]) :
    (ptsToU64 (strPtr + 16#64) .full word2 ∗ heap physAvail slotsAvail ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        post tailPost onExit 3
        [.int .w64 cBv, .int .w64 strPtr, .int .w64 w0Low8, .int .w64 countBv,
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 capMinus1, .int .w64 capEven,
         .int .w64 w0, .int .w64 (BitVec.ofNat 64 (oldLen + count))] := by
  let newLen := oldLen + count
  let newCap := assignGrowCap curCap newLen
  have hmax := hguard.1
  have hnew_lt : 2 * newLen < 2 ^ 64 := by
    unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at hmax
    split at hmax <;> omega
  have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 hcur_ge
  have hcapLeBound : newCap ≤ Pure.alignAllocSize (2 * newLen) := assignGrowCap_le_bound hcur_lt
  have hcapReq : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ := Nat.le_trans hcapLeBound hmax
  have hcapLt64 : newCap < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hcapReq; omega
  have ⟨hcapPhys, hcapSlots⟩ := hguard.2 newCap hcapLeBound
  have hNewCapMax : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt64]; omega
  wp_erased_enter
  iterate 11 wp_erased_pure1
  rw [val_select_w64_eq, hcur]
  iterate 17 wp_erased_pure1
  rw [val_select_w64_eq, show ((1#64 : BitVec 64).toNat % W.w64.bits) = 1 from rfl,
    grow_hiMask_eq, grow_mBv_uge_eq hcur_lt hnew_lt]
  iterate 14 wp_erased_pure1
  rw [val_select_w64_eq, grow_hiMask_uge_false hcur_lt hmax,
    grow_rounded_eq hcur_ge hcur_lt hmax]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iterate 10 wp_erased_pure1
  rw [val_select_w64_eq, grow_ne24_eq hcur_ge hcur_lt hmax]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iterate 2 wp_erased_pure1
  rw [BitVec.zero_or]
  let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
  let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
  refine wpOps_call_ret64 hNew
    (F := ptsToU64 (strPtr + 16#64) .full word2 ∗ F)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid)
    (by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]
      refine Entails.trans (Q := heap physAvail slotsAvail ∗ (ptsToU64 (strPtr + 16#64) .full word2 ∗ F))
        (by sep_perm)
        (sepConj_mono (pure_sepConj_intro_left ⟨hcapReq, hcapPhys, hcapSlots⟩ (Entails.refl _))
          (Entails.refl _)))
    (fun newPtr => by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, cxxNewV4Spec]
      rw [hNewCapMax]; exact Entails.refl _)
    (fun _ hne => cxxNewV4Spec_post_other hne)
    fun newPtr => ?_
  refine Entails.trans (Q :=
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      (ptsToU64 (strPtr + 16#64) .full word2 ∗
        ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap physMid slotsMid ∗ F))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨hnpNe, hnpAl, hnpVa, hnp64⟩ => ?_)
  wp_erased_steps
  simp only [BitVec.zero_or]
  exact hCont newPtr hnpNe hnpAl hnpVa hnp64

/-- Shared Block 9 -> 11 -> 12 -> 13 tail helper for Long strings (used by Long in-place,
    SSO-grow, and Long-grow paths). -/
private theorem appendFill_blk9_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {strPtr dataPtr : BitVec 64} {cap oldLen count : Nat}
    {oldLenWord cBv : BitVec 64} {P : SepProp}
    (hdst64 : (dataPtr + BitVec.ofNat 64 oldLen).toNat + count ≤ 2 ^ 64)
    (hcnt64 : count < 2 ^ 64)
    (hMemset : arm64V4Arch.hasCall envCtx 3 2 memsetBupdV4Spec)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (oldLen + count)) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 oldLen) .full (List.replicate count (cBv.truncate 8)) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (oldLen + count)) .full [0#8] ∗ P) ⊢
        post [.int .w64 strPtr]) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full oldLenWord ∗
      (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) count) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        post tailPost onExit 9
        [.int .w64 cBv, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 count),
         .int .w64 (BitVec.ofNat 64 oldLen), .int .w64 dataPtr,
         .int .w64 (BitVec.ofNat 64 (oldLen + count))] := by
  have hcntEq : (BitVec.ofNat 64 count).toNat = count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt64]
  wp_erased_steps
  rw [BitVec.zero_or, BitVec.zero_or]
  refine wpOps_call_ret64 hMemset
    (F := ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full oldLenWord ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P)
    (postBody := fun rv =>
      ptsTo (dataPtr + BitVec.ofNat 64 oldLen) .full
        (List.replicate count (cBv.truncate 8)) ∗ ⌜rv = dataPtr + BitVec.ofNat 64 oldLen⌝)
    (by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, memsetBupdV4Spec]
      rw [hcntEq]
      refine Entails.trans (Q := (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 oldLen) count) ∗ _)
        (by sep_perm)
        (sepConj_mono (pure_sepConj_intro_left hdst64 (Entails.refl _)) (Entails.refl _)))
    (fun rv => by
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, memsetBupdV4Spec]
      rw [hcntEq, trunc8_zext32_trunc32]; exact Entails.refl _)
    (fun _ hne => memsetBupdV4Spec_post_other hne)
    fun rv => ?_
  rw [ptsToU64_split_u8 strPtr .full (BitVec.ofNat 64 cap ||| 1#64)]
  wp_erased_steps
  rw [long_b0_and1_64 cap, show (1#64 != 0#64) = true from rfl]
  simp only [↓reduceIte]
  wp_erased_steps
  wp_erased_steps
  wp_erased_steps
  simp only [BitVec.zero_or]
  rw [← ptsToU64_split_u8 strPtr .full (BitVec.ofNat 64 cap ||| 1#64)]
  refine Entails.trans ?_ hPost
  sep_frame

/-- Shared Block 7 -> 9 -> 11 -> 12 -> 13 header-write & fill tail helper for both SSO-grow
    and Long-grow paths. -/
private theorem appendFill_blk7_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {strPtr newPtr : BitVec 64} {newCap oldLen count : Nat}
    {w0Old w1Old w2Old cNorm : BitVec 64} {P : SepProp}
    (hdst64 : (newPtr + BitVec.ofNat 64 oldLen).toNat + count ≤ 2 ^ 64)
    (hcnt64 : count < 2 ^ 64)
    (hMemset : arm64V4Arch.hasCall envCtx 3 2 memsetBupdV4Spec)
    (hPost : (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (oldLen + count)) ∗
        ptsToU64 (strPtr + 16#64) .full newPtr ∗
        ptsTo (newPtr + BitVec.ofNat 64 oldLen) .full (List.replicate count (cNorm.truncate 8)) ∗
        ptsTo (newPtr + BitVec.ofNat 64 (oldLen + count)) .full [0#8] ∗ P) ⊢
        post [.int .w64 strPtr]) :
    (ptsToU64 strPtr .full w0Old ∗ ptsToU64 (strPtr + 8#64) .full w1Old ∗
      ptsToU64 (strPtr + 16#64) .full w2Old ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗ P) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        post tailPost onExit 7
        [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 count), .int .w64 (BitVec.ofNat 64 oldLen),
         .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 (oldLen + count)),
         .int .w64 (BitVec.ofNat 64 newCap), .int .w64 cNorm] := by
  wp_erased_steps
  refine Entails.trans (Q :=
      ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldLen) ∗
      (|==> ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
      (ptsToU64 (strPtr + 16#64) .full newPtr ∗ P))
    (by
      refine Entails.trans (Q := ptsToUninit (newPtr + BitVec.ofNat 64 oldLen) count ∗
          (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 oldLen) ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (oldLen + count)) 1 ∗
           (ptsToU64 (strPtr + 16#64) .full newPtr ∗ P)))
        (by unfold ptsToU64; sep_perm)
        (Entails.trans (sepConj_mono (bupd_intro _) (Entails.refl _)) (by sep_perm)))
    (appendFill_blk9_long_wp hdst64 hcnt64 hMemset ?_)
  rw [BitVec.zero_or, trunc8_zext32_trunc32]
  exact Entails.trans (by sep_perm) hPost

/-! ## 3. Shared Tail Block & Main Path Proofs over `stringAppendFill_l1` -/

private theorem appendFill_sso_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full bs))
    (hMemset : arm64V4Arch.hasCall envCtx 3 2 memsetBupdV4Spec)
    (slack : List (BitVec 8)) :
    (LibcxxStringSsoMatAt strPtr bs slack ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] := by
  let count := countBv.toNat
  let post : List Val → SepProp := fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
    LibcxxStringAt block strPtr (bs ++ List.replicate count (cBv.truncate 8)) ∗
    (∃ₛ phys' slots', heap phys' slots'))
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  unfold LibcxxStringSsoMatAt
  refine Entails.trans (Q := ⌜bs.length ≤ 22 ∧ slack.length = 22 - bs.length⌝ ∗
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        heap physAvail slotsAvail))
    (by sep_perm) (pure_sepConj_elim_left fun ⟨holdLen, hslack⟩ => ?_)
  -- Block 0
  wp_erased_steps
  wp_erased_split hZero
  · -- `count = 0` fast return
    have hcnt0 : count = 0 := by
      have h := beq_iff_eq.mp hZero; simp [count, h]
    wp_erased_steps
    simp only [BitVec.zero_or]
    dsimp only [post]
    rw [hcnt0, List.replicate_zero, List.append_nil]
    have hTailUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      simpa [hslack] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 2)) slack
    refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          heap physAvail slotsAvail))
      (by sep_perm)
      (Entails.trans (sepConj_mono hTailUninit (Entails.refl _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    refine pure_sepConj_intro_left rfl ?_
    refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
        heap physAvail slotsAvail)
      (by sep_perm)
      (sepConj_mono ?_ (heap_pack_exists physAvail slotsAvail))
    unfold LibcxxStringAt LibcxxStringSsoAt
    exact Entails.trans (pure_sepConj_intro_left holdLen (by sep_perm)) (sepOr_intro_left _ _)
  · -- `count > 0`
    have hcntPos : 0 < count := by
      have hne : countBv ≠ 0#64 := beq_eq_false_iff_ne.mp hZero
      exact Nat.pos_of_ne_zero fun h0 =>
        hne (BitVec.eq_of_toNat_eq (by simp [count] at h0 ⊢; exact h0))
    have h24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length holdLen hslack
    have hSsoEq := ssoMat_eq_ptsTo24 strPtr holdLen hslack
    refine Entails.trans (Q := ptsTo strPtr .full (ssoBytes24 bs slack) ∗ heap physAvail slotsAvail)
      (by rw [← hSsoEq]; sep_perm) ?_
    have hStrVa : ptsTo strPtr .full (ssoBytes24 bs slack) ⊢ ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ := by
      have hne : ssoBytes24 bs slack ≠ [] := by intro h; simp [h] at h24
      have := ptsTo_va_bound (addr := strPtr) (dq := .full) (bs := ssoBytes24 bs slack) hne
      rwa [h24] at this
    refine Entails.trans (sepConj_mono (assert_pure_left hStrVa) (Entails.refl _)) ?_
    refine Entails.trans (Q := ⌜strPtr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
        (ptsTo strPtr .full (ssoBytes24 bs slack) ∗ heap physAvail slotsAvail))
      (by sep_perm) (pure_sepConj_elim_left fun hStrVa => ?_)
    have hStr64 : strPtr.toNat + 24 ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hStrVa; omega
    simp only [BitVec.zero_or]
    rw [ssoBytes24_split_u64 strPtr holdLen hslack]
    wp_erased_steps
    rw [ptsToU64_split_u8 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0),
      sso_w0_byte0 holdLen hslack]
    wp_erased_steps
    have hcond1_lhs :
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (bs.length * 2))) &&& 1#32 == 0#32) = true := by
      rw [trunc32_zext64_u8, sso_b0_and1 holdLen]; rfl
    have hcond1_rhs :
        (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) &&& 1#32 == 0#32) = true := by
      rw [sso_w0_trunc32_and1 holdLen hslack]; rfl
    have h22sub : (BitVec.zeroExtend 64 22#32 - BitVec.ofNat 64 bs.length) =
        BitVec.ofNat 64 (22 - bs.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hcond1_lhs, hcond1_rhs, ssoBytes24_word0_len holdLen hslack, BitVec.zero_or]
    simp only [↓reduceIte, h22sub]
    wp_erased_split hleBv
    · -- SSO In-Place Fast Path (`bs.length + count ≤ 22`)
      have hnewLe22 : bs.length + count ≤ 22 := by
        rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 22 - bs.length < 2 ^ 64)] at hleBv
        have := decide_eq_true_eq.mp hleBv; omega
      have hcntBv : countBv = BitVec.ofNat 64 count := by
        apply BitVec.eq_of_toNat_eq; simp [count]
      -- Step Block 8 (loads `[strPtr+16]` and branches to Block 9)
      wp_erased_steps
      rw [sso_w0Low8_and1 holdLen hslack, show (!0#32 == 0#32) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Step Block 9 pure ops up to `memset` call
      wp_erased_steps
      -- Reassemble `ssoBytes24` and split into `[b0] ++ bs ++ fill ++ [nulOld] ++ remSlack`
      rw [← sso_w0_byte0 holdLen hslack, ← ptsToU64_split_u8, ← ssoBytes24_split_u64 strPtr holdLen hslack]
      let tailBytes := [0#8] ++ slack
      have htailLen : tailBytes.length = 23 - bs.length := by simp [tailBytes, hslack]; omega
      have hspTail : tailBytes = tailBytes.take count ++ [tailBytes[count]'(by omega)] ++
          tailBytes.drop (count + 1) := by
        have hA := (List.take_append_drop count tailBytes).symm
        have hB := (List.take_append_drop 1 (tailBytes.drop count)).symm
        have hne : tailBytes.drop count ≠ [] := by
          intro he; have := congrArg List.length he; simp [htailLen] at this; omega
        have ht1 : (tailBytes.drop count).take 1 = [tailBytes[count]'(by omega)] := by
          match hd : tailBytes.drop count with
          | [] => exact (hne hd).elim
          | a :: t =>
            have ha : a = tailBytes[count]'(by omega) := by
              have := congrArg (fun l => l[0]?) hd
              simp [List.getElem?_drop, List.getElem?_eq_getElem (by omega : count < tailBytes.length)] at this
              exact this.symm
            simp [ha]
        rw [List.append_assoc]
        conv => lhs; rw [hA, hB, ht1, List.drop_drop]
      have hFillLen : (tailBytes.take count).length = count := by
        rw [List.length_take, htailLen]; omega
      have hRemLen : (tailBytes.drop (count + 1)).length = 22 - (bs.length + count) := by
        rw [List.length_drop, htailLen]; omega
      have hSsoSplit : ptsTo strPtr .full (ssoBytes24 bs slack) =
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗
            ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1))) := by
        rw [← ssoMat_eq_ptsTo24 strPtr holdLen hslack]
        have hT : (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full tailBytes := by
          unfold ptsToU8 tailBytes
          rw [ptsTo_append (by simp [hslack]; omega), List.length_singleton,
            bv64_add_1_comm strPtr bs.length, bv64_add_ofNat_assoc]
        have hT2 : ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full tailBytes =
            (ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗
              ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
              ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1))) := by
          have hL2 : (tailBytes.take count ++ [tailBytes[count]'(by omega)]).length = count + 1 := by
            rw [List.length_append, hFillLen, List.length_singleton]
          conv => lhs; rw [hspTail]
          unfold ptsToU8
          rw [ptsTo_append (by simp [hRemLen]; omega),
              ptsTo_append (by simp [hFillLen]; omega),
              hL2, hFillLen,
              show strPtr + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 count =
                strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count) from bv64_add_ofNat_assoc _ _ _,
              show strPtr + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (count + 1) =
                strPtr + BitVec.ofNat 64 (bs.length + count + 2) by
                  rw [bv64_add_ofNat_assoc, bv64_add_1_comm]; congr 2]
          exact Entails.antisymm (by sep_perm) (by sep_perm)
        calc (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (strPtr + 1#64) .full bs ∗
              ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
              ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)
            = ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (strPtr + 1#64) .full bs ∗
              (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
               ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) :=
              Entails.antisymm (by sep_perm) (by sep_perm)
          _ = _ := by rw [hT, hT2]
      have hdst64 : (strPtr + 1#64 + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      rw [hSsoSplit, BitVec.zero_or, BitVec.zero_or]
      refine wpOps_call_ret64 hMemset
        (F := ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + 1#64 + BitVec.ofNat 64 (bs.length + count)) .full (tailBytes[count]'(by omega)) ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full (tailBytes.drop (count + 1)) ∗
          heap physAvail slotsAvail)
        (postBody := fun rv =>
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full
            (List.replicate count (cBv.truncate 8)) ∗ ⌜rv = strPtr + 1#64 + BitVec.ofNat 64 bs.length⌝)
        (by
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memsetBupdV4Spec]
          refine Entails.trans (Q := ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (tailBytes.take count) ∗ _)
            (by sep_perm) (sepConj_mono ?_ (Entails.refl _))
          refine pure_sepConj_intro_left hdst64 ?_
          simpa [hFillLen] using ptsTo_uninit_of_full (strPtr + 1#64 + BitVec.ofNat 64 bs.length) (tailBytes.take count))
        (fun rv => by
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, memsetBupdV4Spec]
          rw [trunc8_zext32_trunc32]; exact Entails.refl _)
        (fun _ hne => memsetBupdV4Spec_post_other hne)
        fun rv => ?_
      -- Step post-memset: load b0 -> Block 10 (store SSO header) -> Block 12 (store NUL) -> Block 13 (ret)
      wp_erased_steps
      rw [sso_b0_and1_64 holdLen, show (0#64 != 0#64) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [haddBv]
      wp_erased_steps
      rw [sso_lsl1_byte_l1 hnewLe22]
      wp_erased_steps
      wp_erased_steps
      simp only [BitVec.zero_or]
      dsimp only [post]
      have hRemUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full
          (tailBytes.drop (count + 1)) ⊢
          |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) (22 - (bs.length + count)) := by
        simpa [hRemLen] using ptsTo_uninit_of_full
          (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) (tailBytes.drop (count + 1))
      refine Entails.trans (Q := ptsTo (strPtr + BitVec.ofNat 64 (bs.length + count + 2)) .full
          (tailBytes.drop (count + 1)) ∗
          (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + count) * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8)) ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + count + 1)) .full 0#8 ∗
            heap physAvail slotsAvail))
        (by unfold ptsToU8; rw [← bv64_add_1_comm strPtr (bs.length + count)]; sep_frame)
        (Entails.trans (sepConj_mono hRemUninit (Entails.refl _))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      refine pure_sepConj_intro_left rfl ?_
      have hBuf : (ptsTo (strPtr + 1#64) .full bs ∗
          ptsTo (strPtr + 1#64 + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
          ptsTo (strPtr + 1#64) .full (bs ++ List.replicate count (cBv.truncate 8)) := by
        rw [ptsTo_append (by simp; omega)]
      have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = bs.length + count := by simp
      refine Entails.trans (Q := (ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs ++ List.replicate count (cBv.truncate 8)).length * 2)) ∗
            ptsTo (strPtr + 1#64) .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) .full 0#8 ∗
            ptsToUninit (strPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 2))
              (22 - (bs ++ List.replicate count (cBv.truncate 8)).length)) ∗
          heap physAvail slotsAvail)
        (by rw [hlenOut, ← hBuf]; sep_perm)
        (sepConj_mono ?_ (heap_pack_exists physAvail slotsAvail))
      unfold LibcxxStringAt LibcxxStringSsoAt
      exact Entails.trans (pure_sepConj_intro_left (by simp; omega) (by sep_perm)) (sepOr_intro_left _ _)
    · -- SSO Grow Path (`22 < bs.length + count`)
      have hgt22 : 22 < bs.length + count := by
        rw [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 22 - bs.length < 2 ^ 64)] at hleBv
        simp at hleBv; omega
      have hguard' : Pure.alignAllocSize (2 * (bs.length + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + count)) →
            Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
        rcases hguard with h0 | hle | hg
        · omega
        · omega
        · exact hg
      -- Step Block 2 (overflow guard -> Block 3)
      wp_erased_steps
      have hNewLenLt : bs.length + count + 9 < 2 ^ 64 := by
        have h1 := hguard'.1
        unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at h1
        split at h1 <;> omega
      have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 bs.length + countBv) 9#64 = false := by
        unfold evalOvfPred
        simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      rw [hNoOvf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcntBv : countBv = BitVec.ofNat 64 count := by
        apply BitVec.eq_of_toNat_eq; simp [count]
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      rw [haddBv]
      have hcurSso : (if (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) &&& 255#32))
            &&& 1#32 == 0#32) = true then BitVec.zeroExtend 64 22#32
          else (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0 &&& 0xfffffffffffffffe#64) - 1#64) =
          BitVec.ofNat 64 22 := by
        rw [sso_w0Low8_and1 holdLen hslack]; rfl
      refine Entails.trans (Q :=
          ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) ∗
          heap physAvail slotsAvail ∗
          ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail) ∗
           ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8)))
        (by sep_perm)
        (appendFill_blk3_new_wp heap block physAvail slotsAvail cBv strPtr _ countBv _ _ _
          (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) 22 bs.length count _
          hcurSso (Nat.le_refl 22) hgt22 hguard' hNew ?_)
      intro newPtr hnpNe _hnpAl hnpVa hnp64
      let newLen := bs.length + count
      let newCap := assignGrowCap 22 newLen
      let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
      let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
      have hnpVa' : newPtr.toNat + newCap ≤ USER_VA_LIMIT := hnpVa
      have hnp64' : newPtr.toNat + newCap ≤ 2 ^ 64 := hnp64
      have hcapEven : newCap % 2 = 0 := assignGrowCap_even 22 newLen
      have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (Nat.le_refl 22)
      have hcapGtLen : newLen < newCap := assignGrowCap_gt_newLen 22 newLen
      have hdst64 : (newPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- Shared Block 5 -> Block 7 -> Block 9 -> 11 -> 12 -> 13 continuation for SSO grow
      have hBlk5 :
          (ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid ∗
            ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) ∗
            ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
            ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
            post (fun _ => ⌜False⌝) onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0 &&& 0xfffffffffffffffe#64),
             .int .w64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0),
             .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 newLen),
             .int .w64 (BitVec.ofNat 64 newCap),
             .int .w64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16),
             .int .w64 ((cBv.truncate 32).zeroExtend 64)] := by
        wp_erased_steps
        rw [ssoBytes24_word0_and1 holdLen hslack, show (0#64 == 0#64) = true from rfl]
        simp only [↓reduceIte]
        rw [hcntBv]
        refine Entails.trans (Q :=
            ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) ∗
            ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
            ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16) ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid))
          (by sep_perm)
          (appendFill_blk7_wp hdst64 (by omega) hMemset ?_)
        dsimp only [post]
        rw [trunc8_zext32_trunc32]
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left rfl ?_
        have hBuf1 : (ptsTo newPtr .full bs ∗
            ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
            ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
          rw [ptsTo_append (by simp; omega)]
        have hBuf2 : (ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsTo (newPtr + BitVec.ofNat 64 newLen) .full [0#8]) =
            ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
          conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
        refine Entails.trans (Q := LibcxxStringLongAt block strPtr
              (bs ++ List.replicate count (cBv.truncate 8)) newCap newPtr ∗ heap physMid slotsMid)
          ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
        refine Entails.trans (Q :=
            (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
             ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
             ptsToU64 (strPtr + 16#64) .full newPtr ∗
             ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
               (newCap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
             block newPtr newCap) ∗ heap physMid slotsMid)
          (by
            have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = newLen := by simp [newLen]
            rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
          (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven (by omega)
            (by simp []; omega) hnpNe hnpVa') (Entails.refl _))
      rw [uninit_split4 hcapGtLen (by omega)]
      by_cases hEmpty : bs = []
      · have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = true := by simp [hEmpty]
        rw [hEq0]; simp only [↓reduceIte]
        refine Entails.trans ?_ hBlk5
        rw [← sso_w0_byte0 holdLen hslack, ← ptsToU64_split_u8]
        have hNilPts : ptsToUninit newPtr bs.length = ptsTo newPtr .full bs := by
          rw [hEmpty, List.length_nil, ptsToUninit_zero, ptsTo_nil]
        rw [hNilPts]; sep_perm
      · have hLenPos : 0 < bs.length := by
          cases bs with | nil => exact (hEmpty rfl).elim | cons _ _ => simp
        have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        rw [hEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 4: `memmove(newPtr, strPtr + 1, bs.length)` -> Block 5
        wp_erased_steps
        rw [ssoBytes24_word0_and1 holdLen hslack, show (0#64 == 0#64) = true from rfl]
        simp only [BitVec.zero_or]
        -- Unpack SSO string to expose `ptsTo (strPtr + 1#64) .full bs`
        refine Entails.trans (Q :=
            ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (strPtr + 1#64) .full bs ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
            ptsToUninit newPtr bs.length ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid)
          (by
            have hUnpack :
                ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail) ∗
                 ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
                 ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) =
                (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (strPtr + 1#64) .full bs ∗
                 ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
              rw [← sso_w0_byte0 holdLen hslack, ← ptsToU64_split_u8,
                ← ssoBytes24_split_u64 strPtr holdLen hslack, ← hSsoEq]
              rw [sso_w0_byte0 holdLen hslack]
            refine Entails.trans (Q :=
                ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsTo (strPtr + 1#64) .full (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0)).tail) ∗
                 ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
                 ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)) ∗
                (ptsToUninit newPtr bs.length ∗
                 ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
                 ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
                 ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
                 block newPtr newCap ∗ heap physMid slotsMid))
              (by sep_perm) (by rw [hUnpack]; sep_perm)) ?_
        have hlenEq : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        have hsrc64 : (strPtr + 1#64).toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        refine wpOps_call_ret64 hMemmove
          (F := ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid)
          (postBody := fun rv => ptsTo newPtr .full bs ∗ ptsTo (strPtr + 1#64) .full bs ∗ ⌜rv = newPtr⌝)
          (by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
            refine Entails.trans (Q := (ptsToUninit newPtr bs.length ∗ ptsTo (strPtr + 1#64) .full bs) ∗ _)
              (by sep_perm)
              (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, by omega, hsrc64⟩
                (sepConj_mono (by rw [← hlenEq]; exact bupd_intro _) (Entails.refl _)))
                (Entails.refl _)))
          (fun rv => by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
            exact Entails.refl _)
          (fun _ hne => memcpyBupdV4Spec_post_other hne)
          fun rv => ?_
        wp_erased_steps
        refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid ∗
              ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 0) ∗
              ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 8) ∗
              ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoBytes24 bs slack) 16)))
          (by
            rw [← ssoBytes24_split_u64 strPtr holdLen hslack, ← hSsoEq]
            sep_perm)
          (pure_sepConj_elim_left fun _ => hBlk5)

private theorem appendFill_long_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full bs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 2 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemset : arm64V4Arch.hasCall envCtx 3 2 memsetBupdV4Spec)
    (cap : Nat) (dataPtr : BitVec 64) :
    (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] := by
  let count := countBv.toNat
  let post : List Val → SepProp := fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
    LibcxxStringAt block strPtr (bs ++ List.replicate count (cBv.truncate 8)) ∗
    (∃ₛ phys' slots', heap phys' slots'))
  change _ ⊢ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
    post (fun _ => ⌜False⌝) onExit _
  -- Block 0: check `countBv == 0#64`
  wp_erased_steps
  wp_erased_split hZero
  · -- `count = 0` fast return
    have hcnt0 : count = 0 := by
      have h := beq_iff_eq.mp hZero; simp [count, h]
    wp_erased_steps
    simp only [BitVec.zero_or]
    dsimp only [post]
    rw [hcnt0, List.replicate_zero, List.append_nil]
    refine Entails.trans ?_ (bupd_intro _)
    refine pure_sepConj_intro_left rfl ?_
    exact sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _)
  · -- `count > 0`
    have hcntPos : 0 < count := by
      have hne : countBv ≠ 0#64 := beq_eq_false_iff_ne.mp hZero
      exact Nat.pos_of_ne_zero fun h0 =>
        hne (BitVec.eq_of_toNat_eq (by simp [count] at h0 ⊢; exact h0))
    have hcntBv : countBv = BitVec.ofNat 64 count := by
      apply BitVec.eq_of_toNat_eq; simp [count]
    dsimp only [LibcxxStringLongAt]
    refine Entails.trans (Q :=
        ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ heap physAvail slotsAvail))
      (by sep_perm) (pure_sepConj_elim_left fun ⟨hcapEven, hcapGe24, holdLenLt, hdataNe, hdataVa⟩ => ?_)
    have hdata64 : dataPtr.toNat + cap ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
    have hcap64 : cap < 2 ^ 64 := by unfold USER_VA_LIMIT at hdataVa; omega
    simp only [BitVec.zero_or]
    wp_erased_steps
    rw [ptsToU64_split_u8 strPtr .full (BitVec.ofNat 64 cap ||| 1#64)]
    wp_erased_steps
    have hcond1_lhs :
        (BitVec.truncate 32 (BitVec.zeroExtend 64 ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8))
          &&& 1#32 == 0#32) = false := by
      rw [trunc32_zext64_u8, long_b0_and1 cap]; rfl
    have hcond1_rhs :
        (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64) &&& 1#32 == 0#32) = false := by
      rw [long_w0_trunc32_and1 cap]; rfl
    have hcapMask : (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap :=
      bv64_mask_even_long hcapEven hcap64
    have hcapSub1 : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have havailBv : BitVec.ofNat 64 (cap - 1) - BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (cap - 1 - bs.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hcond1_lhs, hcond1_rhs, hcapMask, hcapSub1, BitVec.zero_or]
    simp only [Bool.false_eq_true, ↓reduceIte, havailBv]
    wp_erased_split hleBv
    · -- Long In-Place Fast Path (`bs.length + count < cap`)
      have hnewLtCap : bs.length + count < cap := by
        rw [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cap - 1 - bs.length < 2 ^ 64)] at hleBv
        have := decide_eq_true_eq.mp hleBv; omega
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      -- Step Block 8 (loads `[strPtr+16]` = `dataPtr` -> Block 9)
      wp_erased_steps
      rw [long_w0Low8_and1 cap, show (!1#32 == 0#32) = true from rfl]
      simp only [↓reduceIte]
      rw [haddBv, hcntBv, ← ptsToU64_split_u8]
      have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
          (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
        ptsTo_append (by simp; omega)
      have hUninitSplit : ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
          (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
             (cap - (bs.length + count + 1))) := by
        have h1 : cap - (bs.length + 1) = (count - 1) + (cap - (bs.length + count)) := by omega
        have h2 : cap - (bs.length + count) = 1 + (cap - (bs.length + count + 1)) := by omega
        conv => lhs; rw [h1]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc,
          show bs.length + 1 + (count - 1) = bs.length + count by omega]
        conv => lhs; arg 2; rw [h2]
        rw [ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
      have hFillMerge : (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ⊢
          |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count :=
        ptsTo_merge_uninit
          (by rw [List.length_singleton, bv64_add_ofNat_assoc])
          (by simp; omega) (by omega)
      have hdst64 : (dataPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hDataSplit, hUninitSplit]
      refine Entails.trans (Q :=
          ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          (|==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) count) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
          (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
              (cap - (bs.length + count + 1)) ∗
            block dataPtr cap ∗ heap physAvail slotsAvail))
        (by
          refine Entails.trans (Q := (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (count - 1)) ∗
              (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
                ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count)) 1 ∗
                (ptsToU64 (strPtr + 16#64) .full dataPtr ∗
                  ptsTo dataPtr .full bs ∗
                  ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + count + 1))
                    (cap - (bs.length + count + 1)) ∗
                  block dataPtr cap ∗ heap physAvail slotsAvail)))
            (by sep_perm)
            (Entails.trans (sepConj_mono hFillMerge (Entails.refl _)) (by sep_perm)))
        (appendFill_blk9_long_wp hdst64 (by omega) hMemset ?_)
      dsimp only [post]
      refine Entails.trans ?_ (bupd_intro _)
      refine pure_sepConj_intro_left rfl ?_
      have hBuf1 : (ptsTo dataPtr .full bs ∗
          ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
          ptsTo dataPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
        rw [ptsTo_append (by simp; omega)]
      have hBuf2 : (ptsTo dataPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
          ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + count)) .full [0#8]) =
          ptsTo dataPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
        conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
      have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = bs.length + count := by simp
      refine Entails.trans (Q := LibcxxStringLongAt block strPtr
            (bs ++ List.replicate count (cBv.truncate 8)) cap dataPtr ∗ heap physAvail slotsAvail)
        ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
      refine Entails.trans (Q :=
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
             (cap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
           block dataPtr cap) ∗ heap physAvail slotsAvail)
        (by rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
        (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven hcapGe24
          (by simp; omega) hdataNe hdataVa) (Entails.refl _))
    · -- Long Grow Path (`cap ≤ bs.length + count`)
      have hcapLeNew : cap ≤ bs.length + count := by
        rw [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : cap - 1 - bs.length < 2 ^ 64)] at hleBv
        simp at hleBv; omega
      have hguard' : Pure.alignAllocSize (2 * (bs.length + count)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + count)) →
            Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail := by
        rcases hguard with h0 | hle | hg
        · omega
        · omega
        · exact hg
      -- Step Block 2 (overflow guard -> Block 3)
      wp_erased_steps
      have hNewLenLt : bs.length + count + 9 < 2 ^ 64 := by
        have h1 := hguard'.1
        unfold Pure.alignAllocSize Pure.alignUp8 Mallocng.Pure.MAX_MALLOC_REQ at h1
        split at h1 <;> omega
      have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 bs.length + countBv) 9#64 = false := by
        unfold evalOvfPred
        simp only [W.bits, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      rw [hNoOvf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have haddBv : BitVec.ofNat 64 bs.length + countBv = BitVec.ofNat 64 (bs.length + count) := by
        rw [hcntBv, ← BitVec.ofNat_add]
      rw [haddBv]
      have hcurLong : (if (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cap ||| 1#64) &&& 255#32))
            &&& 1#32 == 0#32) = true then BitVec.zeroExtend 64 22#32
          else BitVec.ofNat 64 (cap - 1)) = BitVec.ofNat 64 (cap - 1) := by
        rw [long_w0Low8_and1 cap]; rfl
      rw [← ptsToU64_split_u8]
      refine Entails.trans (Q :=
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          heap physAvail slotsAvail ∗
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap))
        (by sep_perm)
        (appendFill_blk3_new_wp heap block physAvail slotsAvail cBv strPtr _ countBv _ _ _
          dataPtr (cap - 1) bs.length count _
          hcurLong (by omega) (by omega) hguard' hNew ?_)
      intro newPtr hnpNe _hnpAl hnpVa hnp64
      let newLen := bs.length + count
      let newCap := assignGrowCap (cap - 1) newLen
      let physMid := physAvail - Mallocng.Pure.mallocPhysCost newCap
      let slotsMid := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap
      have hnpVa' : newPtr.toNat + newCap ≤ USER_VA_LIMIT := hnpVa
      have hnp64' : newPtr.toNat + newCap ≤ 2 ^ 64 := hnp64
      have hcapEven' : newCap % 2 = 0 := assignGrowCap_even (cap - 1) newLen
      have hcapGe48 : 48 ≤ newCap := assignGrowCap_ge_48 (by omega)
      have hcapGtLen : newLen < newCap := assignGrowCap_gt_newLen (cap - 1) newLen
      have hdst64 : (newPtr + BitVec.ofNat 64 bs.length).toNat + count ≤ 2 ^ 64 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- Shared Block 5 -> Block 6 (`_ZdlPvm`) -> Block 7 -> Block 9 -> 11 -> 12 -> 13 continuation
      have hBlk5 :
          (ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid ∗
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
            post (fun _ => ⌜False⌝) onExit 5
            [.int .w64 strPtr, .int .w64 countBv, .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 (BitVec.ofNat 64 cap), .int .w64 (BitVec.ofNat 64 cap ||| 1#64),
             .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 newLen),
             .int .w64 (BitVec.ofNat 64 newCap), .int .w64 dataPtr,
             .int .w64 ((cBv.truncate 32).zeroExtend 64)] := by
        wp_erased_steps
        rw [long_w0_and1 cap, show (1#64 == 0#64) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 6: `_ZdlPvm(dataPtr, cap)` -> Block 7
        wp_erased_steps
        refine wpOps_call_void (hDel dataPtr cap physMid slotsMid)
          (F := ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr)
          (postBody := heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
          (by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
            simp only [BitVec.zero_or]
            have hOldBufUninit : (ptsTo dataPtr .full (bs ++ [0#8]) ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
                |==> ptsToUninit dataPtr cap :=
              ptsTo_merge_uninit (by simp) (by simp; omega) (by omega)
            refine Entails.trans (Q := ((ptsTo dataPtr .full (bs ++ [0#8]) ∗
                  ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
                block dataPtr cap ∗ heap physMid slotsMid) ∗ _)
              (by sep_perm)
              (sepConj_mono
                (pure_sepConj_intro_left ⟨trivial, hdataNe⟩
                  (sepConj_mono hOldBufUninit (Entails.refl _)))
                (Entails.refl _)))
          (by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
            exact Entails.refl _)
          (fun r rs => by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, freeBlockBupdV4Spec]
            exact Entails.refl _)
          ?_
        wp_erased_steps
        rw [hcntBv]
        refine Entails.trans (Q :=
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗
              heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid))
          (by sep_perm)
          (appendFill_blk7_wp hdst64 (by omega) hMemset ?_)
        dsimp only [post]
        rw [trunc8_zext32_trunc32]
        refine Entails.trans ?_ (bupd_intro _)
        refine pure_sepConj_intro_left rfl ?_
        have hBuf1 : (ptsTo newPtr .full bs ∗
            ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full (List.replicate count (cBv.truncate 8))) =
            ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) := by
          rw [ptsTo_append (by simp; omega)]
        have hBuf2 : (ptsTo newPtr .full (bs ++ List.replicate count (cBv.truncate 8)) ∗
            ptsTo (newPtr + BitVec.ofNat 64 newLen) .full [0#8]) =
            ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) := by
          conv => rhs; rw [ptsTo_append (by simp; omega), List.length_append, List.length_replicate]
        refine Entails.trans (Q := LibcxxStringLongAt block strPtr
              (bs ++ List.replicate count (cBv.truncate 8)) newCap newPtr ∗
            heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
          ?_ (sepConj_mono (libcxxStringAt_of_long _ _ _ _ _) (heap_pack_exists _ _))
        refine Entails.trans (Q :=
            (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
             ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ List.replicate count (cBv.truncate 8)).length) ∗
             ptsToU64 (strPtr + 16#64) .full newPtr ∗
             ptsTo newPtr .full ((bs ++ List.replicate count (cBv.truncate 8)) ++ [0#8]) ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 ((bs ++ List.replicate count (cBv.truncate 8)).length + 1))
               (newCap - ((bs ++ List.replicate count (cBv.truncate 8)).length + 1)) ∗
             block newPtr newCap) ∗
            heap (physMid + Mallocng.Pure.freePhysRefund cap) slotsMid)
          (by
            have hlenOut : (bs ++ List.replicate count (cBv.truncate 8)).length = newLen := by simp [newLen]
            rw [hlenOut, ← hBuf2, ← hBuf1]; sep_perm)
          (sepConj_mono (libcxxStringLongAt_of_alloc hcapEven' (by omega)
            (by simp []; omega) hnpNe hnpVa') (Entails.refl _))
      rw [uninit_split4 hcapGtLen (by omega)]
      by_cases hEmpty : bs = []
      · have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = true := by simp [hEmpty]
        rw [hEq0]; simp only [↓reduceIte]
        refine Entails.trans ?_ hBlk5
        have hNilPts : ptsToUninit newPtr bs.length = ptsTo newPtr .full bs := by
          rw [hEmpty, List.length_nil, ptsToUninit_zero, ptsTo_nil]
        rw [hNilPts]; sep_perm
      · have hLenPos : 0 < bs.length := by
          cases bs with | nil => exact (hEmpty rfl).elim | cons _ _ => simp
        have hEq0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        rw [hEq0]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Block 4: `memmove(newPtr, dataPtr, bs.length)` -> Block 5
        wp_erased_steps
        rw [long_w0_and1 cap, show (1#64 == 0#64) = false from rfl]
        simp only [BitVec.zero_or]
        have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
            (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
          ptsTo_append (by simp; omega)
        rw [hDataSplit]
        have hlenEq : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
          rw [BitVec.toNat_ofNat]; omega
        have hsrc64 : dataPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by
          rw [← hlenEq]; omega
        refine wpOps_call_ret64 hMemmove
          (F := ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap ∗
            ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
            block newPtr newCap ∗ heap physMid slotsMid)
          (postBody := fun rv => ptsTo newPtr .full bs ∗ ptsTo dataPtr .full bs ∗ ⌜rv = newPtr⌝)
          (by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
            refine Entails.trans (Q := (ptsToUninit newPtr bs.length ∗ ptsTo dataPtr .full bs) ∗ _)
              (by sep_perm)
              (sepConj_mono (pure_sepConj_intro_left ⟨hlenEq, by omega, hsrc64⟩
                (sepConj_mono (by rw [← hlenEq]; exact bupd_intro _) (Entails.refl _)))
                (Entails.refl _)))
          (fun rv => by
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, memcpyBupdV4Spec]
            exact Entails.refl _)
          (fun _ hne => memcpyBupdV4Spec_post_other hne)
          fun rv => ?_
        wp_erased_steps
        refine Entails.trans (Q := ⌜rv = newPtr⌝ ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) count ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 newLen) 1 ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (newLen + 1)) (newCap - (newLen + 1)) ∗
              block newPtr newCap ∗ heap physMid slotsMid ∗
              ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
              ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (strPtr + 16#64) .full dataPtr ∗
              ptsTo dataPtr .full (bs ++ [0#8]) ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
              block dataPtr cap))
          (by rw [hDataSplit]; sep_perm)
          (pure_sepConj_elim_left fun _ => hBlk5)

/-! ## 4. Main `wpFnTerm` Body Proof (`stringAppendFill_wp`) -/

public section

/-- Complete V4 `.erased` `wpFnTerm` body proof for `stringAppendFill_l1`
    (`basic_string<char>::append(size_t, char)`), covering `count = 0`, SSO/Long in-place fills,
    and SSO/Long heap-growth + `_ZdlPvm` paths. -/
theorem stringAppendFill_wp
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (strPtr countBv cBv : BitVec 64)
    (hguard : countBv.toNat = 0 ∨ bs.length + countBv.toNat ≤ 22 ∨
      (Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       ∀ c, c ≤ Pure.alignAllocSize (2 * (bs.length + countBv.toNat)) →
         Mallocng.Pure.mallocPhysCost c ≤ physAvail ∧
         Mallocng.Pure.mallocSlotsCost c ≤ slotsAvail))
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memcpyBupdV4Spec .full bs))
    (hDel : ∀ (ptr : BitVec 64) (cap physAfter slotsAfter : Nat),
      arm64V4Arch.hasCall envCtx 2 3 (freeBlockBupdV4Spec heap block ptr cap physAfter slotsAfter))
    (hMemset : arm64V4Arch.hasCall envCtx 3 2 memsetBupdV4Spec) :
    (LibcxxStringMatAt block strPtr bs ∗ heap physAvail slotsAvail) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } stringAppendFill_l1 ab
        (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr (bs ++ List.replicate countBv.toNat (cBv.truncate 8)) ∗
          (∃ₛ phys' slots', heap phys' slots')))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 strPtr, .int .w64 countBv, .int .w64 cBv] := by
  unfold LibcxxStringMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack =>
      appendFill_sso_wp heap block bs physAvail slotsAvail strPtr countBv cBv
        hguard hNew hMemmove hMemset slack
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun dataPtr =>
      appendFill_long_wp heap block bs physAvail slotsAvail strPtr countBv cBv
        hguard hNew hMemmove hDel hMemset cap dataPtr

end -- public section

end VerifiedLibraries.Libcxx

