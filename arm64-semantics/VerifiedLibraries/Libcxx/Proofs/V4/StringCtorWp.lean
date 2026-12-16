/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
public import VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
public import VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
public import VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
public import VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
public import VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus

/-!
# ProofLib V4 `wpFnTerm` Proofs for `basic_string<char>` Constructors & C-String Assign

Proves complete `.erased` `wpFnTerm` body theorems (zero `sorry`, zero `bv_decide`) against the
generated L2 CFGs under `VerifiedLibraries.Libcxx.Generated.*Decomp`, matching
every contract in `VerifiedLibraries.Libcxx.Proofs.Runtime.StringCtor`:
1. `initCopyCtorExt_exact_wp`, `initCopyCtorExt_wp`, `initCopyCtorExt_long_wp` (`initCopyCtorExt_l2`)
2. `copyCtor_sso_wp`, `copyCtor_long_wp`, `copyCtor_ro_wp` (`copyCtor_l2` for both `s46` and `s48`)
3. `initPtrLen_wp` (`initPtrLen_l2`)
4. `assignCstr_wp` (`assignCstr_l2`, polymorphic over any `V4CallSpec SepProp`)
5. `assignExternal_wp` (`assignExternal_l2`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.InitCopyCtorExtDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorDecomp
open VerifiedLibraries.Libcxx.Generated.CopyCtorAltDecomp
open VerifiedLibraries.Libcxx.Generated.InitPtrLenDecomp
open VerifiedLibraries.Libcxx.Generated.AssignCstrDecomp
open VerifiedLibraries.Libcxx.Generated.AssignExternalDecomp

/-! ## 1. Internal Arithmetic & Separation-Logic Helpers -/

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem user_va_le_2_64 {n : Nat} (h : n ≤ USER_VA_LIMIT) : n ≤ 2 ^ 64 := by
  unfold USER_VA_LIMIT at h; omega

private theorem pure_sep_assoc_elim {φ : Prop} {P R Q : SepProp}
    (h : φ → (P ∗ R) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left h)

private theorem pure_sep_mid_elim {φ : Prop} {A P R Q : SepProp}
    (h : φ → (A ∗ P ∗ R) ⊢ Q) : (A ∗ (⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Q := ⌜φ⌝ ∗ (A ∗ P ∗ R)) (by sep_perm) (pure_sepConj_elim_left h)

private theorem ptsTo_va_extract {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {R Q : SepProp} (hne : bs ≠ [])
    (h : addr.toNat + bs.length ≤ USER_VA_LIMIT → (ptsTo addr dq bs ∗ R) ⊢ Q) :
    (ptsTo addr dq bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsTo_va_bound hne))) ?_
  exact pure_sep_assoc_elim h

private theorem ptsToUninit_va_extract {addr : BitVec 64} {n : Nat} {R Q : SepProp}
    (hpos : 0 < n)
    (h : addr.toNat + n ≤ USER_VA_LIMIT → (ptsToUninit addr n ∗ R) ⊢ Q) :
    (ptsToUninit addr n ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (assert_pure_left (ptsToUninit_va_bound hpos))) ?_
  exact pure_sep_assoc_elim h

private theorem alignAllocSize_bv_eq {n : BitVec 64}
    (hsmall : n.toNat + 9 < 2 ^ 64) :
    (if ((n &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true then 0x1a#64
     else (n &&& 0xfffffffffffffff8#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignAllocSize n.toNat) := by
  have hmask : (n &&& 0xfffffffffffffff8#64).toNat = (n.toNat / 8) * 8 := by
    have h2 : n &&& 0xfffffffffffffff8#64 = (n >>> 3) <<< 3 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases hlt : i < 3
      · have hbi : (0xfffffffffffffff8#64).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases this with rfl | rfl | rfl <;> decide
        simp only [hbi, Bool.and_false, hlt, decide_true, Bool.not_true, Bool.false_and]
      · have hbit : (0xfffffffffffffff8#64).getLsbD i = true := by
          have hnot : (0xfffffffffffffff8#64) = ~~~(7#64) := by decide
          have h7 : (7#64).getLsbD i = false := by
            simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
            have hp : 8 ≤ 2 ^ i := by
              calc 8 = 2 ^ 3 := rfl
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.testBit_lt_two_pow (by omega)
          rw [hnot, BitVec.getLsbD_not, h7]
          simp [hi]
        simp [hbit, show ¬(i < 3) by omega, show 3 + (i - 3) = i by omega, hi]
    rw [h2]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have hdiv : n.toNat / 2 ^ 3 * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
  have hadd : ((n &&& 0xfffffffffffffff8#64) + 8#64).toNat = Pure.alignUp8 (n.toNat + 1) := by
    simp only [BitVec.toNat_add, hmask, BitVec.toNat_ofNat, Pure.alignUp8]
    have hlt : n.toNat / 8 * 8 + 8 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  unfold Pure.alignAllocSize
  by_cases h24 : Pure.alignUp8 (n.toNat + 1) = 24
  · have hEq : ((n &&& 0xfffffffffffffff8#64) + 8#64) = 0x18#64 :=
      BitVec.eq_of_toNat_eq (by rw [hadd, h24]; rfl)
    simp [hEq, h24]
  · have hNe : ((n &&& 0xfffffffffffffff8#64) + 8#64) ≠ 0x18#64 := by
      intro hEq
      have := congrArg BitVec.toNat hEq
      rw [hadd] at this
      exact h24 this
    have hBeq : (((n &&& 0xfffffffffffffff8#64) + 8#64) == 0x18#64) = false := beq_false_of_ne hNe
    simp only [hBeq, h24, ↓reduceIte, Bool.false_eq_true]
    apply BitVec.eq_of_toNat_eq
    rw [hadd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hadd]; exact BitVec.isLt _)]

private theorem sso_lsl1_byte {n : BitVec 64} (_hle : n.toNat ≤ 22) :
    ((n.truncate 32) <<< ((1#32).toNat % 32)).truncate 8 = BitVec.ofNat 8 (n.toNat * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show 2 ^ (1 % 2 ^ 32 % 32) = 2 by decide]
  omega

private theorem uninit24_split_16_8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8) :=
  ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega)

private theorem uninit24_split_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by omega)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := bv64_add_ofNat_add p 8 8
  rw [h16] at h2
  rw [h1, h2]

private theorem uninit24_split_sso (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) (n + 1) ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have h1 := ptsToUninit_add (addr := p) (m := 1) (n := 23) (by omega)
  have h2 := ptsToUninit_add (addr := p + 1#64) (m := n + 1) (n := 22 - n) (by omega)
  have h23 : n + 1 + (22 - n) = 23 := by omega
  have haddr : p + 1#64 + BitVec.ofNat 64 (n + 1) = p + BitVec.ofNat 64 (n + 2) := by
    have h := bv64_add_ofNat_add p 1 (n + 1)
    rw [show 1 + (n + 1) = n + 2 by omega] at h
    exact h
  rw [h23, haddr] at h2
  rw [h1, h2]

private theorem uninit24_split_sso_init (p : BitVec 64) {n : Nat} (hn : n ≤ 22) :
    ptsToUninit p 24 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) n ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have hbase := uninit24_split_sso p hn
  have hmid := ptsToUninit_add (addr := p + 1#64) (m := n) (n := 1) (by omega)
  have haddr : p + 1#64 + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (n + 1) := by
    have h := bv64_add_ofNat_add p 1 n
    rw [Nat.add_comm 1 n] at h
    exact h
  rw [haddr] at hmid
  rw [hbase, hmid]
  simp only [sepConj_assoc]

private theorem uninit_cap_split_copy (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p (len + 1) ∗ ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have h := ptsToUninit_add (addr := p) (m := len + 1) (n := cap - (len + 1)) (by omega)
  rwa [show len + 1 + (cap - (len + 1)) = cap by omega] at h

private theorem uninit_cap_split_init (p : BitVec 64) {len cap : Nat}
    (hle : len + 1 ≤ cap) (h64 : cap ≤ 2 ^ 64) :
    ptsToUninit p cap =
      (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) 1 ∗
       ptsToUninit (p + BitVec.ofNat 64 (len + 1)) (cap - (len + 1))) := by
  have hbase := uninit_cap_split_copy p hle h64
  have hmid := ptsToUninit_add (addr := p) (m := len) (n := 1) (by omega)
  rw [hbase, hmid, sepConj_assoc]

private def ssoBytes24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoBytes24_length {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoBytes24 bs slack).length = 24 := by
  simp only [ssoBytes24, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem ssoBytes24_byte0 (bs slack : List (BitVec 8)) :
    AtomSep.Pure.readSlice (ssoBytes24 bs slack) 0 1 = [BitVec.ofNat 8 (bs.length * 2)] := by
  simp [AtomSep.Pure.readSlice, ssoBytes24]

private theorem sso_bytes24_eq_parts {p : BitVec 64} {dq : Dfrac}
    {bs slack : List (BitVec 8)} (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    ptsTo p dq (ssoBytes24 bs slack) =
      (ptsToU8 p dq (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (p + 1#64) dq bs ∗
       ptsToU8 (p + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
       ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) := by
  have h1 := ptsTo_append (addr := p) (dq := dq)
    (bs1 := [BitVec.ofNat 8 (bs.length * 2)]) (bs2 := bs ++ [0#8] ++ slack)
    (by simp; omega)
  have h2 := ptsTo_append (addr := p + 1#64) (dq := dq)
    (bs1 := bs) (bs2 := [0#8] ++ slack) (by simp; omega)
  have h3 := ptsTo_append (addr := p + BitVec.ofNat 64 (bs.length + 1)) (dq := dq)
    (bs1 := [0#8]) (bs2 := slack) (by simp; omega)
  have ha1 : p + 1#64 + BitVec.ofNat 64 bs.length = p + BitVec.ofNat 64 (bs.length + 1) := by
    have h := bv64_add_ofNat_add p 1 bs.length
    rw [Nat.add_comm 1 bs.length] at h; exact h
  have ha2 : p + BitVec.ofNat 64 (bs.length + 1) + 1#64 = p + BitVec.ofNat 64 (bs.length + 2) := by
    exact bv64_add_ofNat_add p (bs.length + 1) 1
  have hlist : ssoBytes24 bs slack = [BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ ([0#8] ++ slack)) := by
    simp [ssoBytes24, List.append_assoc]
  rw [hlist]
  have h1' : ptsTo p dq ([BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ ([0#8] ++ slack))) =
      (ptsTo p dq [BitVec.ofNat 8 (bs.length * 2)] ∗ ptsTo (p + 1#64) dq (bs ++ ([0#8] ++ slack))) := by
    simpa [List.append_assoc] using h1
  have h2' : ptsTo (p + 1#64) dq (bs ++ ([0#8] ++ slack)) =
      (ptsTo (p + 1#64) dq bs ∗ ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq ([0#8] ++ slack)) := by
    simpa [ha1] using h2
  have h3' : ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq ([0#8] ++ slack) =
      (ptsTo (p + BitVec.ofNat 64 (bs.length + 1)) dq [0#8] ∗ ptsTo (p + BitVec.ofNat 64 (bs.length + 2)) dq slack) := by
    simpa [ha2] using h3
  rw [h1', h2', h3']
  simp only [ptsToU8]

private theorem sso_tag_bit0_false {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64 != 0#64) = false := by
  have hzero : (BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have : (n * 2) % 256 % 2 ^ 64 = n * 2 := by omega
    rw [this, Nat.and_one_is_mod]
    omega
  simp [hzero]

private theorem long_tag_bit0_true (cap : Nat) :
    (((Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp)).zeroExtend 64 &&& 1#64 != 0#64) = true := by
  have hb0 : (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp) =
      (BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8 := Pure.leBytes64_byte0 _
  rw [hb0]
  have hone : ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64 &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or]
    cases i with
    | zero => simp
    | succ k =>
        have h1 : (1#64).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_succ]
          simp
        simp [h1]
  rw [hone]
  decide

/-! ## 2. Public V4 Specs & Callee Adapters -/

public section

/-- Physical memory budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitPhysCost`). -/
@[expose] def v4StringInitPhysCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize len)

/-- Allocator slot budget for initializing a `basic_string<char>` of length `len`
    (definitionally equal to `libcxxStringInitSlotsCost`). -/
@[expose] def v4StringInitSlotsCost (len : Nat) : Nat :=
  if len ≤ Pure.SSO_MAX_LEN then 0
  else Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize len)

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`
    (definitionally equal to `LibcxxStringCopyRoAt`). -/
@[expose] def V4StringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

/-- V4 contract for non-OOM `operator new(size_t)` (`_Znwm`, `lcxxCc1_1`). -/
@[expose] def cxxNewNonOomV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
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
        ⌜ptr ≠ 0#64 ∧
          ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧
          ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗
        block ptr req ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost req)
             (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

/-- Void-return V4 contract for `memmove(dst, src, n)` into `ptsToUninit dst n` (`lcxxCc3_0`). -/
@[expose] def memmoveUninitVoidV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜srcBs.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
    | _, _ => ⌜False⌝

/-- V4 contract for `strlen(s)` over NUL-terminated `s ++ [0#8]` (`lcxxCc1_1`). -/
@[expose] def cstrStrlenV4Spec (dq : Dfrac) (s : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 p] =>
        ⌜(∀ c ∈ s, c ≠ 0#8) ∧ p.toNat + s.length + 1 ≤ 2 ^ 64⌝ ∗ ptsTo p dq (s ++ [0#8])
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 p], [.int .w64 rv] =>
        ⌜rv = BitVec.ofNat 64 s.length⌝ ∗ ptsTo p dq (s ++ [0#8])
    | _, _ => ⌜False⌝

/-- V4 contract for `basic_string<char>::__assign_external(const char*, size_t)` (`lcxxCc3_1`). -/
@[expose] def stringAssignExternalPtrLenV4Spec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜len = BitVec.ofNat 64 newBs.length⌝ ∗
        LibcxxStringAt block dst oldBs ∗ ptsTo src dq newBs ∗ heapPre
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 rv] =>
        ⌜rv = dst⌝ ∗ LibcxxStringAt block dst newBs ∗ ptsTo src dq newBs ∗ heapPost
    | _, _ => ⌜False⌝

/-- Exact-mode V4 contract for `__init_copy_ctor_external(const char*, size_t)` (`lcxxCc3_0`). -/
@[expose] def stringInitCopyCtorExternalExactV4Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜bs.length = len.toNat ∧
          Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
        ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        (if bs.length ≤ Pure.SSO_MAX_LEN then LibcxxStringSsoAt dst bs
         else ∃ₛ dataPtr : BitVec 64,
           LibcxxStringLongAt block dst bs (Pure.alignAllocSize bs.length) dataPtr) ∗
        ptsTo src dq (bs ++ [0#8]) ∗
        heap (physAvail - v4StringInitPhysCost bs.length)
             (slotsAvail - v4StringInitSlotsCost bs.length)
    | _, _ => ⌜False⌝

/-- Unified V4 contract for `__init_copy_ctor_external(const char*, size_t)` (`lcxxCc3_0`). -/
@[expose] def stringInitCopyCtorExternalV4Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜bs.length = len.toNat ∧
          Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
        ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        LibcxxStringAt block dst bs ∗ ptsTo src dq (bs ++ [0#8]) ∗
        heap (physAvail - v4StringInitPhysCost bs.length)
             (slotsAvail - v4StringInitSlotsCost bs.length)
    | _, _ => ⌜False⌝

/-- Long-mode V4 contract for `__init_copy_ctor_external(const char*, size_t)` (`lcxxCc3_0`). -/
@[expose] def stringInitCopyCtorExternalLongV4Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜Pure.SSO_MAX_LEN < bs.length ∧ bs.length = len.toNat ∧
          Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
        ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        (∃ₛ dataPtr : BitVec 64,
          LibcxxStringLongAt block dst bs (Pure.alignAllocSize bs.length) dataPtr) ∗
        ptsTo src dq (bs ++ [0#8]) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))
    | _, _ => ⌜False⌝

/-- Fractional / read-only V4 contract for `basic_string(const basic_string&)` and
    `basic_string(const basic_string&, const allocator&)` (`lcxxCc2_0`). -/
@[expose] def stringCopyCtorRoV4Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src] =>
        ⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
        ptsToUninit dst 24 ∗ V4StringCopyRoAt src dq bs ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src], [] =>
        LibcxxStringAt block dst bs ∗ V4StringCopyRoAt src dq bs ∗
        heap (physAvail - v4StringInitPhysCost bs.length)
             (slotsAvail - v4StringInitSlotsCost bs.length)
    | _, _ => ⌜False⌝

/-- Unified V4 contract for `basic_string<char>::__init(const char*, size_t)` (`lcxxCc3_0`). -/
@[expose] def stringInitPtrLenV4Spec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
        ⌜bs.length = len.toNat ∧
          Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
        ptsToUninit dst 24 ∗ ptsTo src dq bs ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [] =>
        LibcxxStringAt block dst bs ∗ ptsTo src dq bs ∗
        heap (physAvail - v4StringInitPhysCost bs.length)
             (slotsAvail - v4StringInitSlotsCost bs.length)
    | _, _ => ⌜False⌝

/-- V4 contract for `basic_string<char>::assign(const char*)` and
    `basic_string<char>::__assign_external(const char*)` (`lcxxCc2_1`). -/
@[expose] def stringAssignCstrV4Spec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src] =>
        ⌜∀ c ∈ newBs, c ≠ 0#8⌝ ∗
        LibcxxStringAt block dst oldBs ∗ ptsTo src dq (newBs ++ [0#8]) ∗ heapPre
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src], [.int .w64 rv] =>
        ⌜rv = dst⌝ ∗ LibcxxStringAt block dst newBs ∗ ptsTo src dq (newBs ++ [0#8]) ∗ heapPost
    | _, _ => ⌜False⌝

/-- Lift `∀ dstBs, AbiCallOk ... (memmoveSpec dq dstBs srcBs)` into `memmoveUninitSpec` via
    `Reaches.materialize_uninit` (for `Runtime/StringCtor.lean` wrapper adaptation). -/
theorem abiCallOk_memmoveUninit_of_memmove {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmemmove : ∀ dstBs : List (BitVec 8), AbiCallOk onExit entry ctx (memmoveSpec dq dstBs srcBs)) :
    AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [memmoveUninitSpec, memcpyUninitSpec]
  refine Reaches.mono_pre (P' := ⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hlen, hd, hs⟩ => ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdstLen => ?_
  have hCall := hmemmove dstBs rb 0 hsp (Nat.le_refl 0)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hCall)
  · dsimp only [memmoveSpec, memcpySpec]
    refine Entails.trans (Q := (ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) (by sep_perm) ?_
    refine Entails.trans (Q := (⌜dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) ?_ (by sep_perm)
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hdstLen, hlen, hd, hs⟩ (Entails.refl _))
  · intro pc'
    dsimp only [memmoveSpec, memcpySpec]
    exact Entails.refl _

/-- Materialize SSO slack bytes of `LibcxxStringSsoAt` inside `Reaches` for `copyCtor_sso_wp`. -/
theorem reaches_libcxxStringSsoAt_materialize_ro {onExit : ProcessOutcome → Prop}
    {pc strPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ slack : List (BitVec 8), slack.length = 22 - bs.length →
      Reaches onExit pc
        (LibcxxStringSsoRoAt strPtr .full bs ∗
         ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗ R) post) :
    Reaches onExit pc (LibcxxStringSsoAt strPtr bs ∗ R) post := by
  rw [libcxxStringSsoAt_eq_ro_sep]
  refine Reaches.mono_pre (P' := ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
      (LibcxxStringSsoRoAt strPtr .full bs ∗ R)) (by sep_perm) ?_
  refine Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
    fun slack hslack => ?_
  exact Reaches.mono_pre (by sep_perm) (h slack hslack)

/-- Release materialized SSO slack bytes back to `ptsToUninit` inside `|==>`. -/
theorem libcxxStringSsoRo_repack_at (strPtr : BitVec 64) (bs slack : List (BitVec 8))
    (hslack : slack.length = 22 - bs.length) :
    (LibcxxStringSsoRoAt strPtr .full bs ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ⊢
      |==> LibcxxStringSsoAt strPtr bs := by
  rw [libcxxStringSsoAt_eq_ro_sep]
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ slack)) ?_
  rw [hslack]
  exact bupd_frame_l _ _

/-! ## 3. `initCopyCtorExt_l2` (`__init_copy_ctor_external`) WP Proofs -/

/-- Exact-mode `wpFnTerm` proof for `initCopyCtorExt_l2` (`std_1_basic_string_init_copy_ctor_externalAtom`). -/
theorem initCopyCtorExt_exact_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewNonOomV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memmoveUninitVoidV4Spec dq (bs ++ [0#8])))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).pre args ∗
      allocaRes initCopyCtorExt_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } initCopyCtorExt_l2 ab
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 r0 =>
    cases v0 with
    | int w0 dst =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact pure_sepConj_elim_left False.elim
        | cons v1 r1 =>
          cases v1 with
          | int w1 src =>
            cases w1 with
            | w64 =>
              cases r1 with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons v2 r2 =>
                cases v2 with
                | int w2 len =>
                  cases w2 with
                  | w64 =>
                    cases r2 with
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                    | nil =>
                      dsimp only [stringInitCopyCtorExternalExactV4Spec]
                      refine pure_sep_assoc_elim fun ⟨hlen, hmax, hphys, hslots⟩ => ?_
                      have hge := Pure.alignAllocSize_ge bs.length
                      have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
                      have hlen_small : len.toNat + 9 < 2 ^ 64 := by omega
                      refine Entails.trans (Q := ptsToUninit dst 24 ∗
                          (ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail ∗ allocaRes initCopyCtorExt_l2.allocas ab))
                        (by sep_perm) (ptsToUninit_va_extract (by omega) fun hdst_va => ?_)
                      refine Entails.trans (Q := ptsTo src dq (bs ++ [0#8]) ∗
                          (ptsToUninit dst 24 ∗ heap physAvail slotsAvail ∗ allocaRes initCopyCtorExt_l2.allocas ab))
                        (by sep_perm) (ptsTo_va_extract (by simp) fun hsrc_va => ?_)
                      simp only [List.length_append, List.length_cons, List.length_nil] at hsrc_va
                      have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
                      have hsrc_64 : src.toNat + (bs.length + 1) ≤ 2 ^ 64 := user_va_le_2_64 hsrc_va
                      have hLen1 : len + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
                        apply BitVec.eq_of_toNat_eq
                        simp [BitVec.toNat_add, BitVec.toNat_ofNat, hlen,
                          Nat.mod_eq_of_lt (show len.toNat + 1 < 2 ^ 64 by omega)]
                      have hLen1Nat : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
                        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length + 1 < 2 ^ 64 by omega)]
                      -- Entry block: overflow check `addU len 9`
                      wp_erased_steps
                      conv => rhs; arg 8; whnf
                      wp_erased_term
                      wp_erased_split hOvf
                      · exfalso
                        have : 2 ^ 64 ≤ len.toNat + 9 := of_decide_eq_true hOvf
                        omega
                      · -- Block 1: `len > 22` check
                        wp_erased_steps
                        conv => rhs; arg 8; whnf
                        wp_erased_term
                        wp_erased_split hCmp
                        · -- Long path (`22 < bs.length`)
                          have hgt : Pure.SSO_MAX_LEN < bs.length := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                            have : 22 < len.toNat := of_decide_eq_true hCmp
                            unfold Pure.SSO_MAX_LEN; omega
                          have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
                          have hcap_ge : bs.length + 1 ≤ Pure.alignAllocSize bs.length := hge
                          have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
                          have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hgt
                          have hcap_lt64 : Pure.alignAllocSize bs.length < 2 ^ 64 := by omega
                          have hphys' : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail := by
                            simpa [v4StringInitPhysCost, hnotle] using hphys
                          have hslots' : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail := by
                            simpa [v4StringInitSlotsCost, hnotle] using hslots
                          have hZext26 : BitVec.zeroExtend W.w64.bits 26#32 = 0x1a#64 := rfl
                          have hCapEq :
                              (if ((len &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true
                                then 0x1a#64
                                else (len &&& 0xfffffffffffffff8#64) + 8#64) =
                                BitVec.ofNat 64 (Pure.alignAllocSize bs.length) := by
                            rw [hlen]; exact alignAllocSize_bv_eq hlen_small
                          have hCapToNat : (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat =
                              Pure.alignAllocSize bs.length := by
                            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
                          wp_erased_steps
                          wp_erased_call hNew with
                            (ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗
                              allocaRes initCopyCtorExt_l2.allocas ab)
                          · dsimp only [cxxNewNonOomV4Spec]
                            simp only [BitVec.zero_or, hZext26, hCapEq, hCapToNat,
                              show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                            refine Entails.trans (Q := (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                              Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
                              Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
                              heap physAvail slotsAvail) ∗
                              (ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ allocaRes initCopyCtorExt_l2.allocas ab))
                              ?_ (Entails.refl _)
                            refine Entails.trans (Q := heap physAvail slotsAvail ∗
                              (ptsToUninit dst 24 ∗ ptsTo src dq (bs ++ [0#8]) ∗ allocaRes initCopyCtorExt_l2.allocas ab))
                              (by sep_perm) ?_
                            exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys', hslots'⟩ (Entails.refl _))
                          · intro rets
                            dsimp only [cxxNewNonOomV4Spec]
                            cases rets with
                            | nil => exact pure_sepConj_elim_left False.elim
                            | cons v rs =>
                              cases rs with
                              | cons _ _ =>
                                cases v with
                                | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                              | nil =>
                                cases v with
                                | int w dataPtr =>
                                  cases w with
                                  | w64 =>
                                    conv => lhs; simp only [BitVec.zero_or, hZext26, hCapEq, hCapToNat,
                                      show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                                    refine pure_sep_assoc_elim fun ⟨hdNe, _hdAl, hdVa, hd64⟩ => ?_
                                    conv => lhs; rw [uninit24_split_8_8_8 dst, ← BitVec.zero_or (x := dst)]
                                    wp_erased_steps
                                    conv => lhs; simp only [BitVec.zero_or, hZext26, hCapEq]
                                    conv => rhs; arg 8; whnf
                                    wp_erased_term
                                    wp_erased_steps
                                    conv => rhs; arg 8; whnf
                                    conv => lhs; rw [uninit_cap_split_copy dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
                                    wp_erased_call hMemmove with
                                      (ptsTo dst .full (Arm64.leBytes64 (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64)) ∗
                                        ptsTo (dst + 8#64) .full (Arm64.leBytes64 len) ∗
                                        ptsTo (dst + 16#64) .full (Arm64.leBytes64 dataPtr) ∗
                                        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                          (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                        block dataPtr (Pure.alignAllocSize bs.length) ∗
                                        heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                                             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length)) ∗
                                        allocaRes initCopyCtorExt_l2.allocas ab)
                                    · dsimp only [memmoveUninitVoidV4Spec]
                                      simp only [BitVec.zero_or, hLen1, hLen1Nat]
                                      refine Entails.trans (Q := (⌜(bs ++ [0#8]).length = bs.length + 1 ∧
                                          dataPtr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧
                                          src.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
                                          ptsToUninit dataPtr (bs.length + 1) ∗ ptsTo src dq (bs ++ [0#8])) ∗ _)
                                        ?_ (Entails.refl _)
                                      refine Entails.trans (Q := (ptsToUninit dataPtr (bs.length + 1) ∗ ptsTo src dq (bs ++ [0#8])) ∗ _)
                                        (by sep_perm) ?_
                                      exact sepConj_mono (pure_sepConj_intro_left
                                        (And.intro (by simp) (And.intro (by omega) hsrc_64)) (Entails.refl _))
                                        (by sep_perm)
                                    · intro rets2
                                      conv => lhs; dsimp only [memmoveUninitVoidV4Spec]; simp only [BitVec.zero_or]
                                      cases rets2 with
                                      | cons _ _ => exact pure_sepConj_elim_left False.elim
                                      | nil =>
                                        refine Entails.trans ?_ (bupd_intro _)
                                        simp only [hnotle, ↓reduceIte, v4StringInitPhysCost, v4StringInitSlotsCost]
                                        have hLenBv : len = BitVec.ofNat 64 bs.length := by
                                          apply BitVec.eq_of_toNat_eq; simp [hlen]
                                        rw [hLenBv]
                                        have hLong : (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                                            ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                                            ptsToU64 (dst + 16#64) .full dataPtr ∗
                                            ptsTo dataPtr .full (bs ++ [0#8]) ∗
                                            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                              (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                            block dataPtr (Pure.alignAllocSize bs.length)) ⊢
                                            LibcxxStringLongAt block dst bs (Pure.alignAllocSize bs.length) dataPtr :=
                                          libcxxStringLongAt_of_alloc hcap_even (by omega) (by omega) hdNe hdVa
                                        refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                                            ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                                            ptsToU64 (dst + 16#64) .full dataPtr ∗
                                            ptsTo dataPtr .full (bs ++ [0#8]) ∗
                                            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                              (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                            block dataPtr (Pure.alignAllocSize bs.length)) ∗
                                            (allocaRes initCopyCtorExt_l2.allocas ab ∗
                                             ptsTo src dq (bs ++ [0#8]) ∗
                                             heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                                                  (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))))
                                          (by simp only [ptsToU64]; sep_perm) ?_
                                        refine Entails.trans (sepConj_mono_left _ (Entails.trans hLong (sepExists_intro _ dataPtr))) ?_
                                        sep_perm
                                  | _ => exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                        · -- SSO path (`bs.length ≤ 22`)
                          have hsso : bs.length ≤ Pure.SSO_MAX_LEN := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                            have : ¬(22 < len.toNat) := of_decide_eq_false hCmp
                            unfold Pure.SSO_MAX_LEN; omega
                          have hsso22 : bs.length ≤ 22 := hsso
                          conv => lhs; rw [uninit24_split_sso dst hsso22]
                          wp_erased_steps
                          conv => rhs; arg 8; whnf
                          wp_erased_term
                          wp_erased_steps
                          conv => rhs; arg 8; whnf
                          have hHdrByte : ((len.truncate 32) <<< 1).truncate 8 =
                              BitVec.ofNat 8 (bs.length * 2) := by
                            rw [hlen]; exact sso_lsl1_byte (by omega)
                          have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show dst.toNat + 1 < 2 ^ 64 by omega)]
                          wp_erased_call hMemmove with
                            (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                              ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
                              heap physAvail slotsAvail ∗
                              allocaRes initCopyCtorExt_l2.allocas ab)
                          · dsimp only [memmoveUninitVoidV4Spec]
                            simp only [BitVec.zero_or, hLen1, hLen1Nat]
                            conv => lhs; arg 1; arg 3; arg 1; change BitVec.truncate 8 (BitVec.truncate 32 len <<< 1); rw [hHdrByte]
                            refine Entails.trans (Q := (⌜(bs ++ [0#8]).length = bs.length + 1 ∧
                                (dst + 1#64).toNat + (bs.length + 1) ≤ 2 ^ 64 ∧
                                src.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
                                ptsToUninit (dst + 1#64) (bs.length + 1) ∗ ptsTo src dq (bs ++ [0#8])) ∗ _)
                              ?_ (Entails.refl _)
                            refine Entails.trans (Q := (ptsToUninit (dst + 1#64) (bs.length + 1) ∗ ptsTo src dq (bs ++ [0#8])) ∗ _)
                              (by sep_perm) ?_
                            exact sepConj_mono_left _ (pure_sepConj_intro_left
                              (And.intro (by simp) (And.intro (by rw [hDst1Nat]; omega) hsrc_64)) (Entails.refl _))
                          · intro rets2
                            conv => lhs; dsimp only [memmoveUninitVoidV4Spec]; simp only [BitVec.zero_or]
                            cases rets2 with
                            | cons _ _ => exact pure_sepConj_elim_left False.elim
                            | nil =>
                              refine Entails.trans ?_ (bupd_intro _)
                              simp only [hsso, ↓reduceIte, v4StringInitPhysCost, v4StringInitSlotsCost, Nat.sub_zero]
                              have happ := ptsTo_append (addr := dst + 1#64) (dq := .full)
                                (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
                              have ha : dst + 1#64 + BitVec.ofNat 64 bs.length = dst + BitVec.ofNat 64 (bs.length + 1) := by
                                have h := bv64_add_ofNat_add dst 1 bs.length
                                rw [Nat.add_comm 1 bs.length] at h; exact h
                              rw [ha] at happ
                              rw [happ]
                              unfold LibcxxStringSsoAt ptsToU8
                              refine Entails.trans (Q := (⌜bs.length ≤ 22⌝ ∗
                                  ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                                  ptsTo (dst + 1#64) .full bs ∗
                                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                                  (allocaRes initCopyCtorExt_l2.allocas ab ∗
                                   ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail))
                                ?_ (by sep_perm)
                              refine Entails.trans (Q := (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                                  ptsTo (dst + 1#64) .full bs ∗
                                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                                  (allocaRes initCopyCtorExt_l2.allocas ab ∗
                                   ptsTo src dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail))
                                (by sep_perm) ?_
                              exact sepConj_mono_left _ (pure_sepConj_intro_left hsso22 (Entails.refl _))
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

/-- Unified `wpFnTerm` proof for `initCopyCtorExt_l2` returning `LibcxxStringAt`. -/
theorem initCopyCtorExt_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewNonOomV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memmoveUninitVoidV4Spec dq (bs ++ [0#8])))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail).pre args ∗
      allocaRes initCopyCtorExt_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } initCopyCtorExt_l2 ab
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  have hExact := initCopyCtorExt_exact_wp (onExit := onExit) (tp := tp) hNew hMemmove args ab
  have hPost : ∀ rets,
      (|==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
        (stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).post args rets)) ⊢
      (|==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
        (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail).post args rets)) := by
    intro rets
    refine bupd_mono (sepConj_mono_right _ ?_)
    cases args with
    | cons v0 r0 =>
      cases v0 with
      | int w0 dst =>
        cases w0 with
        | w64 =>
          cases r0 with
          | cons v1 r1 =>
            cases v1 with
            | int w1 src =>
              cases w1 with
              | w64 =>
                cases r1 with
                | cons _ r2 =>
                  cases r2 with
                  | nil =>
                    cases rets with
                    | nil =>
                      dsimp only [stringInitCopyCtorExternalExactV4Spec, stringInitCopyCtorExternalV4Spec]
                      refine sepConj_mono_left _ ?_
                      by_cases hle : bs.length ≤ Pure.SSO_MAX_LEN
                      · simp only [hle, ↓reduceIte]
                        exact libcxxStringAt_of_sso block dst bs
                      · simp only [hle, ↓reduceIte]
                        refine sepExists_elim fun dataPtr => ?_
                        exact libcxxStringAt_of_long block dst bs (Pure.alignAllocSize bs.length) dataPtr
                    | cons _ _ => exact Entails.refl _
                  | cons _ _ => exact Entails.refl _
                | nil => exact Entails.refl _
              | _ => exact Entails.refl _
            | _ => exact Entails.refl _
          | nil => exact Entails.refl _
        | _ => exact Entails.refl _
      | _ => exact Entails.refl _
    | nil => exact Entails.refl _
  exact Entails.trans hExact (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp }
    initCopyCtorExt_l2 ab hPost hPost (fun _ _ h => h) args)

/-- Long-mode `wpFnTerm` specialization for `initCopyCtorExt_l2` (`22 < bs.length`). -/
theorem initCopyCtorExt_long_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewNonOomV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memmoveUninitVoidV4Spec dq (bs ++ [0#8])))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringInitCopyCtorExternalLongV4Spec heap block dq bs physAvail slotsAvail).pre args ∗
      allocaRes initCopyCtorExt_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } initCopyCtorExt_l2 ab
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalLongV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalLongV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  by_cases hgt : Pure.SSO_MAX_LEN < bs.length
  · have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
    have hExact := initCopyCtorExt_exact_wp (onExit := onExit) (tp := tp) hNew hMemmove args ab
    have hPre : (stringInitCopyCtorExternalLongV4Spec heap block dq bs physAvail slotsAvail).pre args ⊢
        (stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).pre args := by
      cases args with
      | cons v0 r0 =>
        cases v0 with
        | int w0 dst =>
          cases w0 with
          | w64 =>
            cases r0 with
            | cons v1 r1 =>
              cases v1 with
              | int w1 src =>
                cases w1 with
                | w64 =>
                  cases r1 with
                  | cons v2 r2 =>
                    cases v2 with
                    | int w2 len =>
                      cases w2 with
                      | w64 =>
                        cases r2 with
                        | nil =>
                          dsimp only [stringInitCopyCtorExternalLongV4Spec, stringInitCopyCtorExternalExactV4Spec]
                          refine pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4⟩ => ?_
                          exact pure_sepConj_intro_left ⟨h1, h2, by simpa [v4StringInitPhysCost, hnotle] using h3,
                            by simpa [v4StringInitSlotsCost, hnotle] using h4⟩ (Entails.refl _)
                        | cons _ _ => exact Entails.refl _
                      | _ => exact Entails.refl _
                    | _ => exact Entails.refl _
                  | nil => exact Entails.refl _
                | _ => exact Entails.refl _
              | _ => exact Entails.refl _
            | nil => exact Entails.refl _
          | _ => exact Entails.refl _
        | _ => exact Entails.refl _
      | nil => exact Entails.refl _
    have hPost : ∀ rets,
        (|==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalExactV4Spec heap block dq bs physAvail slotsAvail).post args rets)) ⊢
        (|==> (allocaRes initCopyCtorExt_l2.allocas ab ∗
          (stringInitCopyCtorExternalLongV4Spec heap block dq bs physAvail slotsAvail).post args rets)) := by
      intro rets
      refine bupd_mono (sepConj_mono_right _ ?_)
      cases args with
      | cons v0 r0 =>
        cases v0 with
        | int w0 dst =>
          cases w0 with
          | w64 =>
            cases r0 with
            | cons v1 r1 =>
              cases v1 with
              | int w1 src =>
                cases w1 with
                | w64 =>
                  cases r1 with
                  | cons _ r2 =>
                    cases r2 with
                    | nil =>
                      cases rets with
                      | nil =>
                        dsimp only [stringInitCopyCtorExternalExactV4Spec, stringInitCopyCtorExternalLongV4Spec]
                        simp only [hnotle, ↓reduceIte, v4StringInitPhysCost, v4StringInitSlotsCost]
                        exact Entails.refl _
                      | cons _ _ => exact Entails.refl _
                    | cons _ _ => exact Entails.refl _
                  | nil => exact Entails.refl _
                | _ => exact Entails.refl _
              | _ => exact Entails.refl _
            | nil => exact Entails.refl _
          | _ => exact Entails.refl _
        | _ => exact Entails.refl _
      | nil => exact Entails.refl _
    exact Entails.trans (sepConj_mono_left _ hPre)
      (Entails.trans hExact (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp }
        initCopyCtorExt_l2 ab hPost hPost (fun _ _ h => h) args))
  · cases args with
    | cons v0 r0 =>
      cases v0 with
      | int w0 dst =>
        cases w0 with
        | w64 =>
          cases r0 with
          | cons v1 r1 =>
            cases v1 with
            | int w1 src =>
              cases w1 with
              | w64 =>
                cases r1 with
                | cons v2 r2 =>
                  cases v2 with
                  | int w2 len =>
                    cases w2 with
                    | w64 =>
                      cases r2 with
                      | nil =>
                        dsimp only [stringInitCopyCtorExternalLongV4Spec]
                        exact pure_sep_assoc_elim fun ⟨h, _⟩ => absurd h hgt
                      | cons _ _ => exact pure_sepConj_elim_left False.elim
                    | _ => exact pure_sepConj_elim_left False.elim
                  | _ => exact pure_sepConj_elim_left False.elim
                | nil => exact pure_sepConj_elim_left False.elim
              | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
          | nil => exact pure_sepConj_elim_left False.elim
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | nil => exact pure_sepConj_elim_left False.elim

/-! ## 4. `copyCtor_l2` (`s46` & `s48` Copy Constructors) WP Proofs -/

/-- `copyCtorAlt_l2` (`s48Atom`) is identical to `copyCtor_l2` (`s46Atom`), allowing both copy
    constructor atoms to share the same `.erased` WP proofs. -/
theorem copyCtorAlt_l2_eq : copyCtorAlt_l2 = copyCtor_l2 := by
  unfold copyCtorAlt_l2 copyCtor_l2
  rw [show copyCtorAlt_l1 = copyCtor_l1 by decide]

/-- SSO-mode `wpFnTerm` proof for `copyCtor_l2` (zero heap allocation, 24-byte `ldr q0` + `ldr x8` copy).
    Preserves the exact SSO source view and an arbitrary frame `F` so both RO and owning copy
    constructors reuse it directly. -/
theorem copyCtor_sso_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {dq : Dfrac} {bs slack : List (BitVec 8)} {dst src : BitVec 64} {F : SepProp}
    (ab : AllocaId → BitVec 64) :
    (⌜slack.length = 22 - bs.length⌝ ∗
      ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src dq bs ∗
      ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
      F ∗ allocaRes copyCtor_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } copyCtor_l2 ab
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src dq bs ∗
            ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗ F)))
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src dq bs ∗
            ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗ F)))
        (fun out _ => onExit out) [.int .w64 dst, .int .w64 src] := by
  refine pure_sepConj_elim_left fun hslack => ?_
  unfold LibcxxStringSsoRoAt
  refine pure_sep_mid_elim fun hlen => ?_
  have h24 : (ssoBytes24 bs slack).length = 24 := ssoBytes24_length hlen hslack
  have hsrc24 := sso_bytes24_eq_parts (p := src) (dq := dq) hlen hslack
  -- Block 0: load byte 0 at `src` -> even tag -> branch to SSO copy block
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  wp_erased_split hTag
  · exfalso
    have hF := sso_tag_bit0_false hlen
    simp_all
  · -- SSO copy block: split `src` and `dst` into 16 + 8 bytes for automatic `wp_erased_steps`
    let w2 : BitVec 64 := AsmCore.word64OfBytesLE (ssoBytes24 bs slack) 16
    let q0 : BitVec 128 := AsmCore.word128OfBytesLE (ssoBytes24 bs slack) 0
    have hw2 : AtomSep.Pure.readSlice (ssoBytes24 bs slack) 16 8 = Arm64.leBytes64 w2 :=
      (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
    have hq0 : AtomSep.Pure.readSlice (ssoBytes24 bs slack) 0 16 = AsmCore.leBytes128 q0 :=
      (AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (by omega)).symm
    have hcat : AsmCore.leBytes128 q0 ++ Arm64.leBytes64 w2 = ssoBytes24 bs slack := by
      rw [← hq0, ← hw2]
      simp only [AtomSep.Pure.readSlice, List.drop_zero]
      have hdrop : ((ssoBytes24 bs slack).drop 16).take 8 = (ssoBytes24 bs slack).drop 16 :=
        List.take_of_length_le (by simp [h24])
      rw [hdrop, List.take_append_drop]
    have hlen16 : (AsmCore.leBytes128 q0).length = 16 := AtomSep.Pure.leBytes128_length q0
    have hsrcSplit : (ptsTo src dq (AsmCore.leBytes128 q0) ∗ ptsTo (src + 16#64) dq (Arm64.leBytes64 w2)) =
        ptsTo src dq (ssoBytes24 bs slack) := by
      have happ := ptsTo_append (addr := src) (dq := dq)
        (bs1 := AsmCore.leBytes128 q0) (bs2 := Arm64.leBytes64 w2)
        (by rw [hlen16, AtomSep.Pure.leBytes64_length]; omega)
      rw [hlen16, hcat] at happ
      exact happ.symm
    have hdst24 : (ptsTo dst .full (AsmCore.leBytes128 q0) ∗ ptsTo (dst + 16#64) .full (Arm64.leBytes64 w2)) =
        ptsTo dst .full (ssoBytes24 bs slack) := by
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := AsmCore.leBytes128 q0) (bs2 := Arm64.leBytes64 w2)
        (by rw [hlen16, AtomSep.Pure.leBytes64_length]; omega)
      rw [hlen16, hcat] at happ
      exact happ.symm
    refine Entails.trans (Q := ptsTo src dq (AsmCore.leBytes128 q0) ∗
        ptsTo (src + 16#64) dq (Arm64.leBytes64 w2) ∗
        ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 8 ∗
        F ∗ allocaRes copyCtor_l2.allocas ab)
      (by
        rw [uninit24_split_16_8 dst]
        conv => rhs; rw [← sepConj_assoc, hsrcSplit, hsrc24]
        sep_perm) ?_
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_term
    have hdstParts := sso_bytes24_eq_parts (p := dst) (dq := .full) hlen hslack
    refine Entails.trans (Q := (ptsTo dst .full (ssoBytes24 bs slack) ∗
        ptsTo src dq (ssoBytes24 bs slack) ∗ F ∗ allocaRes copyCtor_l2.allocas ab))
      (by rw [← hdst24, ← hsrcSplit]; sep_perm) ?_
    rw [hdstParts, hsrc24]
    refine Entails.trans (Q := ptsTo (dst + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        (ptsToU8 dst .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (dst + 1#64) .full bs ∗
         ptsToU8 (dst + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToU8 src dq (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (src + 1#64) dq bs ∗
         ptsToU8 (src + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
         ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
         F ∗ allocaRes copyCtor_l2.allocas ab)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ slack)) ?_
    rw [hslack]
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    unfold LibcxxStringSsoAt
    refine Entails.trans (Q := ⌜bs.length ≤ 22⌝ ∗ ⌜bs.length ≤ 22⌝ ∗ ⌜True⌝ ∗ _)
      (pure_sepConj_intro_left hlen (pure_sepConj_intro_left hlen
        (pure_sepConj_intro_left trivial (Entails.refl _)))) ?_
    sep_perm

/-- Long-mode `wpFnTerm` proof for `copyCtor_l2` (tail-calls `__init_copy_ctor_external`).
    Preserves the exact Long read-only source view `LibcxxStringLongRoAt`. -/
theorem copyCtor_long_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail cap : Nat}
    {dst src dataPtr : BitVec 64}
    (hInit : arm64V4Arch.hasCall envCtx 0 1
      (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail))
    (ab : AllocaId → BitVec 64) :
    (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        v4StringInitPhysCost bs.length ≤ physAvail ∧
        v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
      ptsToUninit dst 24 ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
      heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } copyCtor_l2 ab
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ LibcxxStringAt block dst bs ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
            heap (physAvail - v4StringInitPhysCost bs.length)
                 (slotsAvail - v4StringInitSlotsCost bs.length))))
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (⌜rets = []⌝ ∗ LibcxxStringAt block dst bs ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
            heap (physAvail - v4StringInitPhysCost bs.length)
                 (slotsAvail - v4StringInitSlotsCost bs.length))))
        (fun out _ => onExit out) [.int .w64 dst, .int .w64 src] := by
  refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
  unfold LibcxxStringLongRoAt
  refine pure_sep_mid_elim fun ⟨heven, hcap24, hlenCap, hdNe, hdVa⟩ => ?_
  have hlen_lt64 : bs.length < 2 ^ 64 := by
    have := user_va_le_2_64 hdVa; omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64]
  -- Split byte 0 of `ptsToU64 src dq (cap | 1)` for automatic `wp_erased_steps`
  have hCapSplit : ptsTo src dq (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)) =
      (ptsToU8 src dq ((Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp)) ∗
       ptsTo (src + 1#64) dq ((Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)).drop 1)) := by
    have hcons : Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64) =
        [(Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp)] ++
        (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)).drop 1 := by
      simp [Arm64.leBytes64]
    have happ := ptsTo_append (addr := src) (dq := dq)
      (bs1 := [(Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp)])
      (bs2 := (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)).drop 1)
      (by simp [Arm64.leBytes64])
    rw [← hcons] at happ
    simpa only [ptsToU8, List.length_singleton] using happ
  refine Entails.trans (Q := ptsToU8 src dq ((Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))[0]'(by simp)) ∗
      ptsTo (src + 1#64) dq ((Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)).drop 1) ∗
      ptsToU64 (src + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (src + 16#64) dq dataPtr ∗
      ptsTo dataPtr dq (bs ++ [0#8]) ∗
      ptsToUninit dst 24 ∗ heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab)
    (by simp only [ptsToU64]; rw [hCapSplit]; sep_perm) ?_
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_term
  wp_erased_split hTag
  · -- Long branch: load `size` (`src+8`) and `dataPtr` (`src+16`), tail-call `__init_copy_ctor_external`
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_call hInit with
      (ptsToU64 src dq (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (src + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (src + 16#64) dq dataPtr ∗
        allocaRes copyCtor_l2.allocas ab)
    · dsimp only [stringInitCopyCtorExternalV4Spec]
      refine Entails.trans (Q := (⌜bs.length = (BitVec.ofNat 64 bs.length).toNat ∧
          Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          v4StringInitPhysCost bs.length ≤ physAvail ∧
          v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
          ptsToUninit dst 24 ∗ ptsTo dataPtr dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail) ∗ _)
        ?_ (Entails.refl _)
      refine Entails.trans (Q := (ptsToUninit dst 24 ∗ ptsTo dataPtr dq (bs ++ [0#8]) ∗ heap physAvail slotsAvail) ∗
          (ptsToU64 src dq (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (src + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (src + 16#64) dq dataPtr ∗
           allocaRes copyCtor_l2.allocas ab))
        (by simp only [ptsToU64]; rw [hCapSplit]; sep_perm) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        (And.intro hlen_toNat.symm (And.intro hmax (And.intro hphys hslots))) (Entails.refl _))
    · intro rets
      dsimp only [stringInitCopyCtorExternalV4Spec]
      cases rets with
      | cons _ _ => exact pure_sepConj_elim_left False.elim
      | nil =>
          dsimp only
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (Q := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧ dataPtr ≠ 0#64 ∧
              dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ ⌜([] : List Val) = []⌝ ∗ _)
            (pure_sepConj_intro_left (And.intro heven (And.intro hcap24 (And.intro hlenCap (And.intro hdNe hdVa))))
              (pure_sepConj_intro_left (rfl : ([] : List Val) = []) (Entails.refl _))) ?_
          sep_perm
  · exfalso
    have hT := long_tag_bit0_true cap
    simp_all

/-- Unified read-only `wpFnTerm` proof for `copyCtor_l2` (both `s46` and `s48`) over `V4StringCopyRoAt`. -/
theorem copyCtor_ro_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hInit : arm64V4Arch.hasCall envCtx 0 1
      (stringInitCopyCtorExternalV4Spec heap block dq bs physAvail slotsAvail))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringCopyCtorRoV4Spec heap block dq bs physAvail slotsAvail).pre args ∗
      allocaRes copyCtor_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } copyCtor_l2 ab
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (stringCopyCtorRoV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes copyCtor_l2.allocas ab ∗
          (stringCopyCtorRoV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 r0 =>
    cases v0 with
    | int w0 dst =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact pure_sepConj_elim_left False.elim
        | cons v1 r1 =>
          cases v1 with
          | int w1 src =>
            cases w1 with
            | w64 =>
              cases r1 with
              | cons _ _ => exact pure_sepConj_elim_left False.elim
              | nil =>
                dsimp only [stringCopyCtorRoV4Spec]
                refine pure_sep_assoc_elim fun ⟨hmax, hphys, hslots⟩ => ?_
                unfold V4StringCopyRoAt
                refine Entails.trans (Q := ((∃ₛ slack : List (BitVec 8),
                    ⌜slack.length = 22 - bs.length⌝ ∗ LibcxxStringSsoRoAt src dq bs ∗
                    ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
                    (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongRoAt src dq bs cap dataPtr)) ∗
                    (ptsToUninit dst 24 ∗ heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab))
                  (by sep_perm) ?_
                rw [sepOr_sepConj_left]
                refine sepOr_elim ?_ ?_
                · -- SSO disjunct
                  rw [sepExists_sepConj_left]; refine sepExists_elim fun slack => ?_
                  refine pure_sep_assoc_elim fun hslack => ?_
                  have hSso := copyCtor_sso_wp (onExit := onExit) (envCtx := envCtx) (tp := tp)
                    (dq := dq) (bs := bs) (slack := slack) (dst := dst) (src := src)
                    (F := heap physAvail slotsAvail) ab
                  refine Entails.trans (Q := (⌜slack.length = 22 - bs.length⌝ ∗
                      ptsToUninit dst 24 ∗ LibcxxStringSsoRoAt src dq bs ∗
                      ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
                      heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab))
                    (pure_sepConj_intro_left hslack (by sep_perm))
                    (Entails.trans hSso
                      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } copyCtor_l2 ab
                        ?_ ?_ (fun _ _ h => h) _))
                  all_goals
                    intro rets
                    refine bupd_mono ?_
                    refine Entails.trans (Q := ⌜rets = []⌝ ∗ (allocaRes copyCtor_l2.allocas ab ∗
                        LibcxxStringSsoAt dst bs ∗ LibcxxStringSsoRoAt src dq bs ∗
                        ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
                        heap physAvail slotsAvail)) (by sep_perm) (pure_sepConj_elim_left fun hr => ?_)
                    subst hr
                    dsimp only
                    refine Entails.trans (Q := LibcxxStringSsoRoAt src dq bs ∗
                        (allocaRes copyCtor_l2.allocas ab ∗ LibcxxStringSsoAt dst bs ∗
                         ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack ∗
                         heap physAvail slotsAvail)) (by sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left _ (assert_pure_left (by unfold LibcxxStringSsoRoAt; exact pure_sepConj_elim_left fun h => pure_intro h))) ?_
                    refine pure_sep_assoc_elim fun hlen => ?_
                    have hsso22 : bs.length ≤ Pure.SSO_MAX_LEN := hlen
                    simp only [v4StringInitPhysCost, v4StringInitSlotsCost, hsso22, ↓reduceIte, Nat.sub_zero]
                    have hPackSrc : (LibcxxStringSsoRoAt src dq bs ∗
                        ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ⊢
                        V4StringCopyRoAt src dq bs := by
                      unfold V4StringCopyRoAt
                      refine Entails.trans ?_ (sepOr_intro_left _ _)
                      refine Entails.trans ?_ (sepExists_intro
                        (fun s : List (BitVec 8) => ⌜s.length = 22 - bs.length⌝ ∗
                          LibcxxStringSsoRoAt src dq bs ∗
                          ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq s) slack)
                      exact pure_sepConj_intro_left hslack (Entails.refl _)
                    refine Entails.trans (Q := LibcxxStringSsoAt dst bs ∗
                        (LibcxxStringSsoRoAt src dq bs ∗ ptsTo (src + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∗
                        (allocaRes copyCtor_l2.allocas ab ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
                    refine Entails.trans (sepConj_mono (libcxxStringAt_of_sso block dst bs)
                      (sepConj_mono_left _ hPackSrc)) ?_
                    unfold V4StringCopyRoAt; sep_perm
                · -- Long disjunct
                  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
                  rw [sepExists_sepConj_left]; refine sepExists_elim fun dataPtr => ?_
                  have hLong := copyCtor_long_wp (onExit := onExit) (tp := tp)
                    (heap := heap) (block := block) (dq := dq) (bs := bs)
                    (physAvail := physAvail) (slotsAvail := slotsAvail)
                    (cap := cap) (dst := dst) (src := src) (dataPtr := dataPtr) hInit ab
                  refine Entails.trans (Q := (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                      v4StringInitPhysCost bs.length ≤ physAvail ∧
                      v4StringInitSlotsCost bs.length ≤ slotsAvail⌝ ∗
                      ptsToUninit dst 24 ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
                      heap physAvail slotsAvail ∗ allocaRes copyCtor_l2.allocas ab))
                    (pure_sepConj_intro_left ⟨hmax, hphys, hslots⟩ (by sep_perm)) ?_
                  refine Entails.trans hLong
                    (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } copyCtor_l2 ab
                      ?_ ?_ (fun _ _ h => h) _)
                  all_goals
                    intro rets
                    refine bupd_mono ?_
                    refine Entails.trans (Q := ⌜rets = []⌝ ∗ (allocaRes copyCtor_l2.allocas ab ∗
                        LibcxxStringAt block dst bs ∗ LibcxxStringLongRoAt src dq bs cap dataPtr ∗
                        heap (physAvail - v4StringInitPhysCost bs.length)
                             (slotsAvail - v4StringInitSlotsCost bs.length))) (by sep_perm)
                      (pure_sepConj_elim_left fun hr => ?_)
                    subst hr
                    dsimp only
                    have hPackSrc : LibcxxStringLongRoAt src dq bs cap dataPtr ⊢
                        V4StringCopyRoAt src dq bs := by
                      unfold V4StringCopyRoAt
                      refine Entails.trans ?_ (sepOr_intro_right _ _)
                      refine Entails.trans ?_ (sepExists_intro
                        (fun c : Nat => ∃ₛ dp : BitVec 64, LibcxxStringLongRoAt src dq bs c dp) cap)
                      exact sepExists_intro (fun dp : BitVec 64 => LibcxxStringLongRoAt src dq bs cap dp) dataPtr
                    refine Entails.trans (Q := LibcxxStringLongRoAt src dq bs cap dataPtr ∗
                        (allocaRes copyCtor_l2.allocas ab ∗ LibcxxStringAt block dst bs ∗
                         heap (physAvail - v4StringInitPhysCost bs.length)
                              (slotsAvail - v4StringInitSlotsCost bs.length))) (by sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left _ hPackSrc) ?_
                    unfold V4StringCopyRoAt; sep_perm
            | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

/-! ## 5. `initPtrLen_l2` (`__init(const char*, size_t)`) WP Proof -/

private theorem initPtrLen_l2_blk4 :
    initPtrLen_l2.blocks[4]? = some
      { params := [.int .w64, .int .w64, .int .w64]
        ops :=
          [ .pure (.const .w64 0#64) []
          , .pure (.bin .or .w64) [0, 1]
          , .pure (.const .w64 0#64) []
          , .pure (.bin .or .w64) [0, 4]
          , .call 1 2 [2, 6, 0]
          , .pure (.bin .add .w64) [4, 5]
          , .pure (.const .w8 0#8) []
          , .store .w8 1 0 ]
        term := .ret [] } := by
  rfl

/-- Unified `wpFnTerm` proof for `initPtrLen_l2` (`string_std_1_basic_string_init_s3Atom`). -/
theorem initPtrLen_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (hNew : arm64V4Arch.hasCall envCtx 0 1 (cxxNewNonOomV4Spec heap block physAvail slotsAvail))
    (hMemmove : arm64V4Arch.hasCall envCtx 1 2 (memmoveUninitVoidV4Spec dq bs))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringInitPtrLenV4Spec heap block dq bs physAvail slotsAvail).pre args ∗
      allocaRes initPtrLen_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } initPtrLen_l2 ab
        (fun rets => |==> (allocaRes initPtrLen_l2.allocas ab ∗
          (stringInitPtrLenV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun rets => |==> (allocaRes initPtrLen_l2.allocas ab ∗
          (stringInitPtrLenV4Spec heap block dq bs physAvail slotsAvail).post args rets))
        (fun out _ => onExit out) args := by
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 r0 =>
    cases v0 with
    | int w0 dst =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact pure_sepConj_elim_left False.elim
        | cons v1 r1 =>
          cases v1 with
          | int w1 src =>
            cases w1 with
            | w64 =>
              cases r1 with
              | nil => exact pure_sepConj_elim_left False.elim
              | cons v2 r2 =>
                cases v2 with
                | int w2 len =>
                  cases w2 with
                  | w64 =>
                    cases r2 with
                    | cons _ _ => exact pure_sepConj_elim_left False.elim
                    | nil =>
                      dsimp only [stringInitPtrLenV4Spec]
                      refine pure_sep_assoc_elim fun ⟨hlen, hmax, hphys, hslots⟩ => ?_
                      have hge := Pure.alignAllocSize_ge bs.length
                      have hmaxVal : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
                      have hlen_small : len.toNat + 9 < 2 ^ 64 := by omega
                      have hLenBv : len = BitVec.ofNat 64 bs.length := by
                        apply BitVec.eq_of_toNat_eq; simp [hlen]
                      refine Entails.trans (Q := ptsToUninit dst 24 ∗
                          (ptsTo src dq bs ∗ heap physAvail slotsAvail ∗ allocaRes initPtrLen_l2.allocas ab))
                        (by sep_perm) (ptsToUninit_va_extract (by omega) fun hdst_va => ?_)
                      have hdst_64 : dst.toNat + 24 ≤ 2 ^ 64 := user_va_le_2_64 hdst_va
                      -- Extract `src.toNat + bs.length ≤ 2 ^ 64` (empty or non-empty `bs`)
                      suffices hMain : src.toNat + bs.length ≤ 2 ^ 64 →
                          (ptsToUninit dst 24 ∗ ptsTo src dq bs ∗ heap physAvail slotsAvail ∗
                            allocaRes initPtrLen_l2.allocas ab) ⊢
                            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } initPtrLen_l2 ab
                              (fun rets => |==> (allocaRes initPtrLen_l2.allocas ab ∗
                                match ([Val.int .w64 dst, Val.int .w64 src, Val.int .w64 len] : List Val), rets with
                                | [.int .w64 dst, .int .w64 src, _], [] =>
                                    LibcxxStringAt block dst bs ∗ ptsTo src dq bs ∗
                                    heap (physAvail - v4StringInitPhysCost bs.length)
                                         (slotsAvail - v4StringInitSlotsCost bs.length)
                                | _, _ => ⌜False⌝))
                              (fun rets => |==> (allocaRes initPtrLen_l2.allocas ab ∗
                                match ([Val.int .w64 dst, Val.int .w64 src, Val.int .w64 len] : List Val), rets with
                                | [.int .w64 dst, .int .w64 src, _], [] =>
                                    LibcxxStringAt block dst bs ∗ ptsTo src dq bs ∗
                                    heap (physAvail - v4StringInitPhysCost bs.length)
                                         (slotsAvail - v4StringInitSlotsCost bs.length)
                                | _, _ => ⌜False⌝))
                              (fun out _ => onExit out) [.int .w64 dst, .int .w64 src, .int .w64 len] by
                        by_cases hnil : bs = []
                        · refine hMain ?_
                          have : bs.length = 0 := by simp [hnil]
                          have hlt := BitVec.isLt src; simp only [W.bits] at hlt; omega
                        · refine Entails.trans (Q := ptsTo src dq bs ∗
                              (ptsToUninit dst 24 ∗ heap physAvail slotsAvail ∗ allocaRes initPtrLen_l2.allocas ab))
                            (by sep_perm) (ptsTo_va_extract hnil fun hsrc_va => ?_)
                          exact Entails.trans (by sep_perm) (hMain (user_va_le_2_64 hsrc_va))
                      intro hsrc_64
                      -- Block 0: ovf addU len 9 = false -> block 1
                      wp_erased_steps
                      conv => rhs; arg 8; whnf
                      wp_erased_term
                      wp_erased_split hOvf
                      · exfalso
                        have : 2 ^ 64 ≤ len.toNat + 9 := of_decide_eq_true hOvf
                        omega
                      · -- Block 1: `len > 22`?
                        wp_erased_steps
                        conv => rhs; arg 8; whnf
                        wp_erased_term
                        wp_erased_split hCmp
                        · -- Long path (`22 < bs.length`)
                          have hgt : Pure.SSO_MAX_LEN < bs.length := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                            have : 22 < len.toNat := of_decide_eq_true hCmp
                            unfold Pure.SSO_MAX_LEN; omega
                          have hnotle : ¬(bs.length ≤ Pure.SSO_MAX_LEN) := by omega
                          have hcap_ge : bs.length + 1 ≤ Pure.alignAllocSize bs.length := hge
                          have hcap_even : Pure.alignAllocSize bs.length % 2 = 0 := Pure.alignAllocSize_even bs.length
                          have hcap_gt24 : 24 < Pure.alignAllocSize bs.length := Pure.alignAllocSize_gt_24 hgt
                          have hcap_lt64 : Pure.alignAllocSize bs.length < 2 ^ 64 := by omega
                          have hphys' : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail := by
                            simpa [v4StringInitPhysCost, hnotle] using hphys
                          have hslots' : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail := by
                            simpa [v4StringInitSlotsCost, hnotle] using hslots
                          have hZext26 : BitVec.zeroExtend W.w64.bits 26#32 = 0x1a#64 := rfl
                          have hCapEq :
                              (if ((len &&& 0xfffffffffffffff8#64) + 8#64 == 0x18#64) = true
                                then 0x1a#64
                                else (len &&& 0xfffffffffffffff8#64) + 8#64) =
                                BitVec.ofNat 64 (Pure.alignAllocSize bs.length) := by
                            rw [hlen]; exact alignAllocSize_bv_eq hlen_small
                          have hCapToNat : (BitVec.ofNat 64 (Pure.alignAllocSize bs.length)).toNat =
                              Pure.alignAllocSize bs.length := by
                            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
                          wp_erased_steps
                          wp_erased_call hNew with
                            (ptsToUninit dst 24 ∗ ptsTo src dq bs ∗
                              allocaRes initPtrLen_l2.allocas ab)
                          · dsimp only [cxxNewNonOomV4Spec]
                            simp only [BitVec.zero_or, hZext26, hCapEq, hCapToNat,
                              show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                            refine Entails.trans (Q := (⌜Pure.alignAllocSize bs.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                              Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length) ≤ physAvail ∧
                              Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length) ≤ slotsAvail⌝ ∗
                              heap physAvail slotsAvail) ∗
                              (ptsToUninit dst 24 ∗ ptsTo src dq bs ∗ allocaRes initPtrLen_l2.allocas ab))
                              ?_ (Entails.refl _)
                            refine Entails.trans (Q := heap physAvail slotsAvail ∗
                              (ptsToUninit dst 24 ∗ ptsTo src dq bs ∗ allocaRes initPtrLen_l2.allocas ab))
                              (by sep_perm) ?_
                            exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys', hslots'⟩ (Entails.refl _))
                          · intro rets
                            dsimp only [cxxNewNonOomV4Spec]
                            cases rets with
                            | nil => exact pure_sepConj_elim_left False.elim
                            | cons v rs =>
                              cases rs with
                              | cons _ _ =>
                                cases v with
                                | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                              | nil =>
                                cases v with
                                | int w dataPtr =>
                                  cases w with
                                  | w64 =>
                                    conv => lhs; simp only [BitVec.zero_or, hZext26, hCapEq, hCapToNat,
                                      show max (Pure.alignAllocSize bs.length) 1 = Pure.alignAllocSize bs.length by omega]
                                    refine pure_sep_assoc_elim fun ⟨hdNe, _hdAl, hdVa, hd64⟩ => ?_
                                    conv => lhs; rw [uninit24_split_8_8_8 dst, ← BitVec.zero_or (x := dst)]
                                    wp_erased_steps
                                    conv => lhs; simp only [BitVec.zero_or, hZext26, hCapEq]
                                    conv => rhs; arg 8; whnf
                                    wp_erased_term
                                    wp_erased_enter with initPtrLen_l2_blk4
                                    wp_erased_steps
                                    conv => lhs; rw [uninit_cap_split_init dataPtr hcap_ge (Nat.le_of_lt hcap_lt64)]
                                    wp_erased_call hMemmove with
                                      (ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                          (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                        ptsTo dst .full (Arm64.leBytes64 (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64)) ∗
                                        ptsTo (dst + 8#64) .full (Arm64.leBytes64 len) ∗
                                        ptsTo (dst + 16#64) .full (Arm64.leBytes64 dataPtr) ∗
                                        block dataPtr (Pure.alignAllocSize bs.length) ∗
                                        heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                                             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length)) ∗
                                        allocaRes initPtrLen_l2.allocas ab)
                                    · dsimp only [memmoveUninitVoidV4Spec]
                                      simp only [BitVec.zero_or, ← hlen]
                                      refine Entails.trans (Q := (⌜True ∧
                                          dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
                                          src.toNat + bs.length ≤ 2 ^ 64⌝ ∗
                                          ptsToUninit dataPtr bs.length ∗ ptsTo src dq bs) ∗ _)
                                        ?_ (Entails.refl _)
                                      refine Entails.trans (Q := (ptsToUninit dataPtr bs.length ∗ ptsTo src dq bs) ∗ _)
                                        (by sep_perm) ?_
                                      exact sepConj_mono (pure_sepConj_intro_left
                                        (And.intro trivial (And.intro (by omega) hsrc_64)) (Entails.refl _))
                                        (by sep_perm)
                                    · intro rets2
                                      conv => lhs; dsimp only [memmoveUninitVoidV4Spec]; simp only [BitVec.zero_or]
                                      cases rets2 with
                                      | cons _ _ => exact pure_sepConj_elim_left False.elim
                                      | nil =>
                                        conv => lhs; dsimp only
                                        have hLenEq : (0#64 ||| dataPtr) + (0#64 ||| len) = dataPtr + BitVec.ofNat 64 bs.length := by
                                          simp only [BitVec.zero_or, hLenBv]
                                        conv => lhs; rw [← hLenEq]
                                        wp_erased_steps
                                        refine Entails.trans ?_ (bupd_intro _)
                                        simp only [hnotle, ↓reduceIte, v4StringInitPhysCost, v4StringInitSlotsCost]
                                        rw [hLenEq, hLenBv]
                                        have happ := ptsTo_append (addr := dataPtr) (dq := .full)
                                          (bs1 := bs) (bs2 := [0#8]) (by simp; omega)
                                        have hLong : (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                                            ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                                            ptsToU64 (dst + 16#64) .full dataPtr ∗
                                            ptsTo dataPtr .full (bs ++ [0#8]) ∗
                                            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                              (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                            block dataPtr (Pure.alignAllocSize bs.length)) ⊢
                                            LibcxxStringAt block dst bs :=
                                          Entails.trans (libcxxStringLongAt_of_alloc hcap_even (by omega) (by omega) hdNe hdVa)
                                            (libcxxStringAt_of_long block dst bs (Pure.alignAllocSize bs.length) dataPtr)
                                        refine Entails.trans (Q := (ptsToU64 dst .full (BitVec.ofNat 64 (Pure.alignAllocSize bs.length) ||| 1#64) ∗
                                            ptsToU64 (dst + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                                            ptsToU64 (dst + 16#64) .full dataPtr ∗
                                            ptsTo dataPtr .full (bs ++ [0#8]) ∗
                                            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1))
                                              (Pure.alignAllocSize bs.length - (bs.length + 1)) ∗
                                            block dataPtr (Pure.alignAllocSize bs.length)) ∗
                                            (allocaRes initPtrLen_l2.allocas ab ∗ ptsTo src dq bs ∗
                                             heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize bs.length))
                                                  (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize bs.length))))
                                          (by rw [happ]; simp only [ptsToU64]; sep_perm) ?_
                                        refine Entails.trans (sepConj_mono_left _ hLong) ?_
                                        sep_perm
                                  | _ => exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                        · -- SSO path (`bs.length ≤ 22`)
                          have hsso : bs.length ≤ Pure.SSO_MAX_LEN := by
                            simp only [BitVec.ult, BitVec.toNat_ofNat] at hCmp
                            have : ¬(22 < len.toNat) := of_decide_eq_false hCmp
                            unfold Pure.SSO_MAX_LEN; omega
                          have hsso22 : bs.length ≤ 22 := hsso
                          conv => lhs; rw [uninit24_split_sso_init dst hsso22, ← BitVec.zero_or (x := dst)]
                          wp_erased_steps
                          conv => lhs; simp only [BitVec.zero_or]
                          conv => rhs; arg 8; whnf
                          wp_erased_term
                          wp_erased_enter with initPtrLen_l2_blk4
                          wp_erased_steps
                          have hHdrByte : ((len.truncate 32) <<< 1).truncate 8 =
                              BitVec.ofNat 8 (bs.length * 2) := by
                            rw [hlen]; exact sso_lsl1_byte (by omega)
                          have hDst1Nat : (dst + 1#64).toNat = dst.toNat + 1 := by
                            simp [BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (show dst.toNat + 1 < 2 ^ 64 by omega)]
                          wp_erased_call hMemmove with
                            (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                              ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
                              ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
                              heap physAvail slotsAvail ∗
                              allocaRes initPtrLen_l2.allocas ab)
                          · dsimp only [memmoveUninitVoidV4Spec]
                            simp only [BitVec.zero_or, ← hlen]
                            conv => lhs; arg 1; arg 3; arg 1; change BitVec.truncate 8 (BitVec.truncate 32 len <<< 1); rw [hHdrByte]
                            refine Entails.trans (Q := (⌜True ∧
                                (dst + 1#64).toNat + bs.length ≤ 2 ^ 64 ∧
                                src.toNat + bs.length ≤ 2 ^ 64⌝ ∗
                                ptsToUninit (dst + 1#64) bs.length ∗ ptsTo src dq bs) ∗ _)
                              ?_ (Entails.refl _)
                            refine Entails.trans (Q := (ptsToUninit (dst + 1#64) bs.length ∗ ptsTo src dq bs) ∗ _)
                              (by sep_perm) ?_
                            exact sepConj_mono_left _ (pure_sepConj_intro_left
                              (And.intro trivial (And.intro (by rw [hDst1Nat]; omega) hsrc_64)) (Entails.refl _))
                          · intro rets2
                            conv => lhs; dsimp only [memmoveUninitVoidV4Spec]; simp only [BitVec.zero_or]
                            cases rets2 with
                            | cons _ _ => exact pure_sepConj_elim_left False.elim
                            | nil =>
                              conv => lhs; dsimp only
                              have hNulAddr : ((0#64 ||| dst) + 1#64) + (0#64 ||| len) = dst + BitVec.ofNat 64 (bs.length + 1) := by
                                simp only [BitVec.zero_or, hLenBv]
                                have h := bv64_add_ofNat_add dst 1 bs.length
                                rwa [Nat.add_comm 1 bs.length] at h
                              conv => lhs; rw [← hNulAddr]
                              wp_erased_steps
                              refine Entails.trans ?_ (bupd_intro _)
                              simp only [hsso, ↓reduceIte, v4StringInitPhysCost, v4StringInitSlotsCost, Nat.sub_zero]
                              rw [hNulAddr]
                              have hSso : (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                                  ptsTo (dst + 1#64) .full bs ∗
                                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
                                  LibcxxStringAt block dst bs := by
                                refine Entails.trans ?_ (libcxxStringAt_of_sso block dst bs)
                                unfold LibcxxStringSsoAt ptsToU8
                                exact pure_sepConj_intro_left hsso22 (by sep_perm)
                              refine Entails.trans (Q := (ptsTo dst .full [BitVec.ofNat 8 (bs.length * 2)] ∗
                                  ptsTo (dst + 1#64) .full bs ∗
                                  ptsTo (dst + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] ∗
                                  ptsToUninit (dst + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                                  (allocaRes initPtrLen_l2.allocas ab ∗ ptsTo src dq bs ∗ heap physAvail slotsAvail))
                                (by sep_perm) ?_
                              refine Entails.trans (sepConj_mono_left _ hSso) ?_
                              sep_perm
                  | _ => exact pure_sepConj_elim_left False.elim
                | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

/-! ## 6. `assignCstr_l2` & `assignExternal_l2` (`assign(const char*)` & `__assign_external(const char*)`) WP Proofs -/

/-- Polymorphic `wpFnTerm` proof for `assignCstr_l2` (`string_std_1_basic_string_assign_s49Atom`,
    1-instruction tail-call trampoline to `__assign_external(const char*)`). -/
theorem assignCstr_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {spec : V4CallSpec SepProp}
    (hCallee : arm64V4Arch.hasCall envCtx 0 1 spec)
    (v0 v1 : Val) (ab : AllocaId → BitVec 64) :
    (spec.pre [v0, v1] ∗ allocaRes assignCstr_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } assignCstr_l2 ab
        (fun rets => |==> (allocaRes assignCstr_l2.allocas ab ∗ spec.post [v0, v1] rets))
        (fun rets => |==> (allocaRes assignCstr_l2.allocas ab ∗ spec.post [v0, v1] rets))
        (fun out _ => onExit out) [v0, v1] := by
  wp_erased_steps
  conv => rhs; arg 8; whnf
  wp_erased_call hCallee with (allocaRes assignCstr_l2.allocas ab)
  · exact Entails.refl _
  · intro rets
    exact Entails.trans (by sep_perm) (bupd_intro _)

/-- `wpFnTerm` proof for `assignExternal_l2` (`std_1_basic_string_assign_externalAtom`,
    calls `strlen(src)` and tail-calls `__assign_external(const char*, size_t)`). -/
theorem assignExternal_wp
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp} {dq : Dfrac}
    {oldBs newBs : List (BitVec 8)}
    (hStrlen : arm64V4Arch.hasCall envCtx 0 1 (cstrStrlenV4Spec dq newBs))
    (hAssign : arm64V4Arch.hasCall envCtx 1 2
      (stringAssignExternalPtrLenV4Spec heapPre heapPost block dq oldBs newBs))
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((stringAssignCstrV4Spec heapPre heapPost block dq oldBs newBs).pre args ∗
      allocaRes assignExternal_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } assignExternal_l2 ab
        (fun rets => |==> (allocaRes assignExternal_l2.allocas ab ∗
          (stringAssignCstrV4Spec heapPre heapPost block dq oldBs newBs).post args rets))
        (fun rets => |==> (allocaRes assignExternal_l2.allocas ab ∗
          (stringAssignCstrV4Spec heapPre heapPost block dq oldBs newBs).post args rets))
        (fun out _ => onExit out) args := by
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons v0 r0 =>
    cases v0 with
    | int w0 dst =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact pure_sepConj_elim_left False.elim
        | cons v1 r1 =>
          cases v1 with
          | int w1 src =>
            cases w1 with
            | w64 =>
              cases r1 with
              | cons _ _ => exact pure_sepConj_elim_left False.elim
              | nil =>
                dsimp only [stringAssignCstrV4Spec]
                refine pure_sep_assoc_elim fun hnonul => ?_
                refine Entails.trans (Q := ptsTo src dq (newBs ++ [0#8]) ∗
                    (LibcxxStringAt block dst oldBs ∗ heapPre ∗ allocaRes assignExternal_l2.allocas ab))
                  (by sep_perm) (ptsTo_va_extract (by simp) fun hsrc_va => ?_)
                simp only [List.length_append, List.length_cons, List.length_nil] at hsrc_va
                have hsrc_64 : src.toNat + newBs.length + 1 ≤ 2 ^ 64 := by
                  have := user_va_le_2_64 hsrc_va; omega
                have happ := ptsTo_append (addr := src) (dq := dq)
                  (bs1 := newBs) (bs2 := [0#8]) (by simp; omega)
                wp_erased_steps
                wp_erased_call hStrlen with (LibcxxStringAt block dst oldBs ∗ heapPre ∗
                    allocaRes assignExternal_l2.allocas ab)
                · dsimp only [cstrStrlenV4Spec]
                  simp only [BitVec.zero_or]
                  refine Entails.trans (Q := (⌜(∀ c ∈ newBs, c ≠ 0#8) ∧ src.toNat + newBs.length + 1 ≤ 2 ^ 64⌝ ∗
                      ptsTo src dq (newBs ++ [0#8])) ∗ _) ?_ (Entails.refl _)
                  refine Entails.trans (Q := ptsTo src dq (newBs ++ [0#8]) ∗ _) (by sep_perm) ?_
                  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hnonul, hsrc_64⟩ (Entails.refl _))
                · intro rets
                  conv => lhs; dsimp only [cstrStrlenV4Spec]; simp only [BitVec.zero_or]
                  cases rets with
                  | nil => exact pure_sepConj_elim_left False.elim
                  | cons v rs =>
                    cases rs with
                    | cons _ _ =>
                      cases v with
                      | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
                      | _ => exact pure_sepConj_elim_left False.elim
                    | nil =>
                      cases v with
                      | int w rv =>
                        cases w with
                        | w64 =>
                          refine pure_sep_assoc_elim fun hrv => ?_
                          wp_erased_steps
                          conv => rhs; arg 8; whnf
                          conv => lhs; rw [happ]
                          wp_erased_call hAssign with (ptsTo (src + BitVec.ofNat 64 newBs.length) dq [0#8] ∗
                              allocaRes assignExternal_l2.allocas ab)
                          · dsimp only [stringAssignExternalPtrLenV4Spec]
                            simp only [BitVec.zero_or]
                            refine Entails.trans (Q := (⌜rv = BitVec.ofNat 64 newBs.length⌝ ∗
                                LibcxxStringAt block dst oldBs ∗ ptsTo src dq newBs ∗ heapPre) ∗ _)
                              ?_ (Entails.refl _)
                            refine Entails.trans (Q := (LibcxxStringAt block dst oldBs ∗ ptsTo src dq newBs ∗ heapPre) ∗ _)
                              (by sep_perm) ?_
                            exact sepConj_mono_left _ (pure_sepConj_intro_left hrv (Entails.refl _))
                          · intro rets2
                            conv => lhs; dsimp only [stringAssignExternalPtrLenV4Spec]; simp only [BitVec.zero_or]
                            cases rets2 with
                            | nil => exact pure_sepConj_elim_left False.elim
                            | cons v2 rs2 =>
                              cases rs2 with
                              | cons _ _ =>
                                cases v2 with
                                | int w2 _ => cases w2 <;> exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                              | nil =>
                                cases v2 with
                                | int w2 r =>
                                  cases w2 with
                                  | w64 =>
                                    dsimp only
                                    refine Entails.trans ?_ (bupd_intro _)
                                    rw [happ]
                                    sep_perm
                                  | _ => exact pure_sepConj_elim_left False.elim
                                | _ => exact pure_sepConj_elim_left False.elim
                        | _ => exact pure_sepConj_elim_left False.elim
                      | _ => exact pure_sepConj_elim_left False.elim
            | _ => exact pure_sepConj_elim_left False.elim
          | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

end -- public section

end VerifiedLibraries.Libcxx
