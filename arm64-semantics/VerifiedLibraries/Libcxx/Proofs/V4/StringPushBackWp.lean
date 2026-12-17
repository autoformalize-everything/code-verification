/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.PushBackDecomp

import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers

/-!
# ProofLib V4 `wpFnTerm` Proofs for `basic_string<char>::push_back(char)`

Proves both the zero-callee in-place fast path (`pushBack_inplace_wpFnTerm`) and the full
fast + heap-growth path (`pushBack_wpFnTerm`) against generated `pushBack_l1`
(`VerifiedLibraries.Libcxx.Generated.PushBackDecomp`), matching the exact contracts of
`libcxxStringPushBackInplaceSpec` and `libcxxStringPushBackSpec` in `Runtime/StringPushBack.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng VerifiedLibraries.CxxAbi VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.PushBackDecomp

/-! ## 1. Memory & BitVec Helpers -/

section Helpers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

private theorem wpOps_store_u8_bupd {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {v : BitVec 8} {P Q R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 v)
    (hUninit : P ⊢ |==> (ptsToUninit addr 1 ∗ Q))
    (hCont : (ptsTo addr .full [v] ∗ Q ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (P ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (P ∗ R)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
    refine wpOp_store_bupd_intro arm64V4Arch .erased envCtx cfg ab onExit .w8 addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) ?_
    rw [hAddr, hVal]
    simp only [Val.encodeLE, Val.asInt, MemW.bytes, W.bits, dite_true]
    refine Entails.trans (sepConj_mono hUninit (Entails.refl R)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm :
      ((ptsToUninit addr 1 ∗ Q) ∗ R) ⊢ (ptsToUninit addr 1 ∗ (Q ∗ R))) ?_
    unfold wpWritable
    refine sepConj_mono (sepOr_intro_left _ _) (sepImp_intro ?_)
    change ((Q ∗ R) ∗ ptsTo addr .full [v]) ⊢ _
    exact Entails.trans (by sep_perm) hCont
  exact Entails.trans (by sep_perm) hIntro

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_add_1_ofNat (a : BitVec 64) (n : Nat) :
    a + 1#64 + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem trunc8_zext32_trunc32 (x : BitVec 64) :
    ((x.truncate 32).zeroExtend 64).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega

private theorem sso_tag_bit0 {n : Nat} (hn : n ≤ 22) :
    (((BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64) == 0#64) = true := by
  have hall : ∀ k : Fin 23,
      (((BitVec.ofNat 8 (k.val * 2)).zeroExtend 64 &&& 1#64) == 0#64) = true := by decide
  exact hall ⟨n, by omega⟩

private theorem sso_tag_ne_44 {n : Nat} (hn : n ≤ 22) :
    (!((((BitVec.ofNat 8 (n * 2)).zeroExtend 64).truncate 32 - 44#32) == 0#32)) = decide (n < 22) := by
  have hall : ∀ k : Fin 23,
      (!((((BitVec.ofNat 8 (k.val * 2)).zeroExtend 64).truncate 32 - 44#32) == 0#32)) =
        decide (k.val < 22) := by decide
  exact hall ⟨n, by omega⟩

private theorem sso_lsr1_eq {n : Nat} (hn : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  have hall : ∀ k : Fin 23,
      ((BitVec.ofNat 8 (k.val * 2)).zeroExtend 64 >>> (1 : Nat)) =
        BitVec.ofNat 64 k.val := by decide
  exact hall ⟨n, by omega⟩

private theorem sso_add2_trunc8 {n : Nat} (hn : n < 22) :
    (((((BitVec.ofNat 8 (n * 2)).zeroExtend 64).truncate 32 + 2#32).zeroExtend 64).truncate 8) =
      BitVec.ofNat 8 ((n + 1) * 2) := by
  have hall : ∀ k : Fin 22,
      (((((BitVec.ofNat 8 (k.val * 2)).zeroExtend 64).truncate 32 + 2#32).zeroExtend 64).truncate 8) =
        BitVec.ofNat 8 ((k.val + 1) * 2) := by decide
  exact hall ⟨n, hn⟩

private theorem long_byte0_bit0 {cap : Nat} :
    ((((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64 &&& 1#64) != 0#64) = true := by
  have h : ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64 &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    cases i with
    | zero =>
      simp [BitVec.zeroExtend]
    | succ k =>
      have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
          bne_self_eq_false, Bool.and_false]
      simp [BitVec.getLsbD_and, h1]
  rw [h]; rfl

private theorem long_w0_and_mask {cap : Nat} (heven : cap % 2 = 0) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64 = BitVec.ofNat 64 cap := by
  have h : (18446744073709551614#64 : BitVec 64) = ~~~1#64 := by decide
  rw [h]; exact long_capWord_mask heven

private theorem long_w0_byte0 {cap : Nat} :
    AtomSep.Pure.readSlice (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)) 0 1 =
      [(BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8] := by
  simp [AtomSep.Pure.readSlice, Arm64.leBytes64]

private theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 18446744073709551608#64).toNat = (x.toNat / 8) * 8 := by
  have hshift : (x &&& 18446744073709551608#64) = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    match i with
    | 0 | 1 | 2 => simp
    | k + 3 =>
      have hm : (18446744073709551608#64 : BitVec 64).getLsbD (k + 3) = true := by
        have hall : ∀ j : Fin 61, (18446744073709551608#64 : BitVec 64).getLsbD (j.val + 3) = true := by decide
        exact hall ⟨k, by omega⟩
      simp [hm, 
        show ¬(k + 3 < 3) by omega, hi, show 3 + k = k + 3 by omega]
  rw [hshift]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt; omega

private def ssoFull24 (bs : List (BitVec 8)) : List (BitVec 8) :=
  [44#8] ++ bs ++ [0#8]

private theorem ssoFull24_len {bs : List (BitVec 8)} (h : bs.length = 22) :
    (ssoFull24 bs).length = 24 := by
  simp [ssoFull24, h]

private theorem ssoFull_to_words {strPtr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 22) :
    (ptsToU8 strPtr .full 44#8 ∗ ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoFull24 bs) 0) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 16)) := by
  have h24 : (ssoFull24 bs).length = 24 := ssoFull24_len hlen
  have hL : ptsTo strPtr .full (ssoFull24 bs) =
      (ptsToU8 strPtr .full 44#8 ∗ ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8) := by
    unfold ssoFull24 ptsToU8
    rw [ptsTo_append (by simp [hlen]), ptsTo_append (by simp [hlen])]
    simp only [List.length_append, List.length_singleton, hlen]
    rw [show strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 from rfl]
    sep_perm
  have hR : ptsTo strPtr .full (ssoFull24 bs) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoFull24 bs) 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 16)) := by
    have hsplit : ssoFull24 bs =
        ((ssoFull24 bs).drop 0).take 8 ++
        (((ssoFull24 bs).drop 8).take 8 ++ ((ssoFull24 bs).drop 16).take 8) := by
      have h1 : ((ssoFull24 bs).drop 0).take 8 = (ssoFull24 bs).take 8 := by simp
      have h2 : ((ssoFull24 bs).drop 8).take 8 ++ ((ssoFull24 bs).drop 16).take 8 =
          (ssoFull24 bs).drop 8 := by
        have hd16 : ((ssoFull24 bs).drop 16).take 8 = (ssoFull24 bs).drop 16 :=
          List.take_of_length_le (by simp [h24])
        rw [hd16, ← List.drop_drop (i := 8) (j := 8)]
        exact List.take_append_drop 8 ((ssoFull24 bs).drop 8)
      rw [h1, h2]
      exact (List.take_append_drop 8 (ssoFull24 bs)).symm
    have h3 : ptsTo strPtr .full
        (((ssoFull24 bs).drop 0).take 8 ++
         (((ssoFull24 bs).drop 8).take 8 ++ ((ssoFull24 bs).drop 16).take 8)) =
        (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoFull24 bs) 0) ∗
         ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 8) ∗
         ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoFull24 bs) 16)) := by
      rw [ptsTo_append (by simp [h24]), ptsTo_append (by simp [h24])]
      have hl0 : (((ssoFull24 bs).drop 0).take 8).length = 8 := by simp [h24]
      have hl1 : (((ssoFull24 bs).drop 8).take 8).length = 8 := by simp [h24]
      rw [hl0, hl1, bv64_add_ofNat_assoc]
      unfold ptsToU64
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
    simpa only [← hsplit] using h3
  exact hL.symm.trans hR

private theorem ssoFull_w0_bit0 {bs : List (BitVec 8)} (hlen : bs.length = 22) :
    Arm64.word64OfBytesLE (ssoFull24 bs) 0 &&& 1#64 = 0#64 := by
  have h24 : (ssoFull24 bs).length = 24 := ssoFull24_len hlen
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoFull24 bs) (off := 0) (by omega)
  have h0 := congrArg (fun l => l[0]?) hle
  simp only [List.getElem?_take_of_lt (by omega : 0 < 8), List.drop_zero] at h0
  have hb0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoFull24 bs) 0))[0]? =
      some ((Arm64.word64OfBytesLE (ssoFull24 bs) 0).extractLsb' 0 8) := by
    rw [List.getElem?_eq_getElem (by simp)]; exact congrArg some (Pure.leBytes64_byte0 _)
  have hs0 : (ssoFull24 bs)[0]? = some 44#8 := by simp [ssoFull24]
  rw [hb0, hs0] at h0
  have heq : (Arm64.word64OfBytesLE (ssoFull24 bs) 0).extractLsb' 0 8 = 44#8 := Option.some.inj h0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    have hb := congrArg (fun v => v.getLsbD 0) heq
    simp only [BitVec.getLsbD_extractLsb', show 0 < 8 by decide, decide_true, Bool.true_and,
      Nat.add_zero] at hb
    rw [BitVec.getLsbD_and, hb, show (44#8 : BitVec 8).getLsbD 0 = false from rfl]
    rfl
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
        bne_self_eq_false, Bool.and_false]
    simp [BitVec.getLsbD_and, h1]

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} {s1 s2 : AbiSpec}
    (hStack : s2.stackNeed ≤ s1.stackNeed)
    (hPre : ∀ rb, s1.pre rb ⊢ |==> s2.pre rb)
    (hPost : ∀ rb rb', s2.post rb rb' ⊢ s1.post rb rb')
    (h : AbiCallOk onExit addr ctx s2) :
    AbiCallOk onExit addr ctx s1 := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap halign hcap
  refine Reaches.bupd_in_pre
    (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s1.pre rb) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ s1.pre rb)
    (hPre rb) ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _
    (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (hPost rb rb'))))) ?_
  exact h rb cap halign (Nat.le_trans hStack hcap)

/-! ## 2. Callee `V4CallSpec` Adapters -/

public section

/-- V4 callee spec for `_Znwm(size)` matching `cxxNewNonOomSpec`. -/
@[expose] def pushBackNewV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with
    | [.int .w64 sz] =>
        let req := max sz.toNat 1
        ⌜req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 sz], [.int .w64 ptr] =>
        let req := max sz.toNat 1
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗ block ptr req ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost req)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
    | _, _ => ⌜False⌝

/-- V4 callee spec for `memmove(dst, src, n)` matching `memmoveUninitSpec dq srcBs` with a
    `bupd`-relaxed destination ownership precondition. -/
@[expose] def pushBackMemmoveV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := 2
  pre := fun args => match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
        ⌜srcBs.length = n.toNat ∧
          dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        (|==> ptsToUninit dst n.toNat) ∗
        ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 rv] =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝
    | _, _ => ⌜False⌝

/-- V4 callee spec for `_ZdlPvm(ptr, cap)` matching `freeBlockBudgetSpec` with a `bupd`-relaxed
    buffer ownership precondition so initialized heap bytes reclaim cleanly into `ptsToUninit`. -/
@[expose] def pushBackDelV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with
    | [.int .w64 a0, .int .w64 _] =>
        ⌜a0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (|==> ptsToUninit ptr req) ∗
        block ptr req ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun _ rets => match rets with
    | [] => heap (physAvail + Mallocng.Pure.freePhysRefund req) slotsAvail
    | _ => ⌜False⌝

private theorem pushBackNewV4Spec_post_other
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail : Nat} {args rets : List Val}
    (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (pushBackNewV4Spec heap block physAvail slotsAvail).post args rets ⊢ ⌜False⌝ := by
  dsimp only [pushBackNewV4Spec]
  split
  · rename_i rv; exact False.elim (hne rv rfl)
  · exact Entails.refl _

private theorem pushBackMemmoveV4Spec_post_other
    {dq : Dfrac} {srcBs : List (BitVec 8)} {args rets : List Val}
    (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (pushBackMemmoveV4Spec dq srcBs).post args rets ⊢ ⌜False⌝ := by
  dsimp only [pushBackMemmoveV4Spec]
  split
  · rename_i rv; exact False.elim (hne rv rfl)
  · exact Entails.refl _

theorem fnSpecAt_pushBackNewV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail newStack : Nat}
    (hnew : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (pushBackNewV4Spec heap block physAvail slotsAvail)) := by
  refine fnSpecAt_of_abiCallOk_v4_sysv (cc := lcxxCc1_1) (stackNeed := newStack)
    (callConvToCallSig?_lcxxCc1_1 newStack) (Nat.le_refl _) ?_ ?_ hnew
  · intro rb; exact Entails.refl _
  · intro rb rb'; exact Entails.refl _

theorem fnSpecAt_pushBackMemmoveV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmem : AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) (pushBackMemmoveV4Spec dq srcBs)) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_lcxxCc3_1 0)]
  refine abiCallOk_bupd_pre (s2 := memmoveUninitSpec dq srcBs) (Nat.le_refl 0) ?_ ?_ hmem
  · intro rb
    change (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (|==> ptsToUninit rb.x0 rb.x2.toNat) ∗ ptsTo rb.x1 dq srcBs) ⊢
      |==> (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs)
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> ptsToUninit rb.x0 rb.x2.toNat) ∗
      (⌜srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsTo rb.x1 dq srcBs)) ?_
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  · intro rb rb'; exact Entails.refl _

theorem fnSpecAt_pushBackDelV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req physAvail slotsAvail deleteStack : Nat}
    (hdel : AbiCallOk onExit entry ctx
      (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail deleteStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (pushBackDelV4Spec heap block ptr req physAvail slotsAvail)) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_lcxxCc2_0 deleteStack)]
  refine abiCallOk_bupd_pre
    (s2 := freeBlockBudgetSpec heap block ptr req physAvail slotsAvail deleteStack)
    (Nat.le_refl deleteStack) ?_ ?_ hdel
  · intro rb
    change (⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ (|==> ptsToUninit ptr req) ∗ block ptr req ∗
      heap physAvail slotsAvail) ⊢
      |==> (⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗
        heap physAvail slotsAvail)
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> ptsToUninit ptr req) ∗
      (⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ block ptr req ∗ heap physAvail slotsAvail)) ?_
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  · intro rb rb'; exact Entails.refl _

end -- public section

/-! ## 3. Shared Epilogue & Branch WP Lemmas -/

/-- Shared Block 12 epilogue: writes `[c, 0#8]` at `dataBase + len64` and returns `[]`. -/
private theorem pushBack_blk12_ok {post tailPost : List Val → SepProp}
    {dataBase len64 c32_64 : BitVec 64} {P R : SepProp}
    (hUninit : P ⊢ |==> ptsToUninit (dataBase + len64) 2)
    (hPost : (ptsTo (dataBase + len64) .full [c32_64.truncate 8, 0#8] ∗ R) ⊢ post []) :
    (P ∗ R) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      12 [.int .w64 c32_64, .int .w64 len64, .int .w64 dataBase] := by
  have hSplit : P ⊢ |==> (ptsToUninit (dataBase + len64) 1 ∗ ptsToUninit (dataBase + len64 + 1#64) 1) := by
    refine Entails.trans hUninit (bupd_mono ?_)
    rw [show (2 : Nat) = 1 + 1 from rfl, ptsToUninit_add (by omega)]
    exact Entails.refl _
  wp_erased_steps
  refine wpOps_store_u8_bupd (addr := dataBase + len64) (v := c32_64.truncate 8)
    (Q := ptsToUninit (dataBase + len64 + 1#64) 1) rfl rfl hSplit ?_
  wp_erased_steps
  have hmerge :
      (ptsTo (dataBase + len64) .full [c32_64.truncate 8] ∗
       ptsTo (dataBase + len64 + 1#64) .full [0#8]) =
      ptsTo (dataBase + len64) .full [c32_64.truncate 8, 0#8] := by
    have h := ptsTo_append (addr := dataBase + len64) (dq := .full)
      (bs1 := [c32_64.truncate 8]) (bs2 := [0#8]) (by simp)
    simpa [List.singleton_append] using h.symm
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (dataBase + len64) .full [c32_64.truncate 8] ∗
      ptsTo (dataBase + len64 + 1#64) .full [0#8]) ∗ R)) ?_
  rw [hmerge]
  exact hPost

/-- Shared Block 11 + Block 12 Long-mode epilogue: writes `bs.length + 1` at `strPtr + 8`,
    writes `[c, 0#8]` at `dataPtr + bs.length`, and packs `LibcxxStringAt block strPtr (bs ++ [c])`. -/
private theorem pushBack_blk11_ok {post tailPost : List Val → SepProp}
    {block : BitVec 64 → Nat → SepProp} {strPtr cVal dataPtr oldSizeWord : BitVec 64}
    {bs : List (BitVec 8)} {cap : Nat} {P2 R postR : SepProp}
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hroom : bs.length + 1 < cap)
    (hptrNe : dataPtr ≠ 0#64) (hptrVa : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hP2 : P2 ⊢ |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 2)
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗ postR) ⊢ post [])
    (hR : R ⊢ postR) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full oldSizeWord ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full bs ∗
     P2 ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
     block dataPtr cap ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      11 [.int .w64 ((cVal.truncate 32).zeroExtend 64), .int .w64 strPtr,
          .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr] := by
  wp_erased_steps
  refine Entails.trans (by sep_perm)
    (pushBack_blk12_ok (dataBase := dataPtr) (len64 := BitVec.ofNat 64 bs.length)
      (c32_64 := (cVal.truncate 32).zeroExtend 64) hP2 ?_)
  rw [trunc8_zext32_trunc32]
  have hlenAdd : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdataLen : bs.length + 2 ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hptrVa; omega
  have hmerge :
      (ptsTo dataPtr .full bs ∗
       ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) =
      ptsTo dataPtr .full ((bs ++ [cVal.truncate 8]) ++ [0#8]) := by
    rw [List.append_assoc, List.singleton_append]
    exact (ptsTo_append hdataLen).symm
  refine Entails.trans ?_ hPost
  refine Entails.trans ?_
    (sepConj_mono (libcxxStringAt_of_long block strPtr (bs ++ [cVal.truncate 8]) cap dataPtr) hR)
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      (ptsTo dataPtr .full bs ∗
       ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [cVal.truncate 8, 0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
      block dataPtr cap) ∗ R)) ?_
  refine sepConj_mono_left R ?_
  unfold LibcxxStringLongAt
  have hlenEq : (bs ++ [cVal.truncate 8]).length = bs.length + 1 := by simp
  rw [hlenEq, show bs.length + 1 + 1 = bs.length + 2 by omega, hlenAdd, hmerge]
  exact pure_sepConj_intro_left ⟨heven, hcap24, hroom, hptrNe, hptrVa⟩ (Entails.refl _)

/-- SSO fast path (`bs.length < 22`), starting at Block 9. -/
private theorem pushBack_sso_fast_blk9 {post tailPost : List Val → SepProp}
    {block : BitVec 64 → Nat → SepProp} {strPtr cVal : BitVec 64}
    {bs : List (BitVec 8)} {R : SepProp} (hlt : bs.length < 22)
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗ R) ⊢ post []) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      9 [.int .w64 ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64),
         .int .w64 ((cVal.truncate 32).zeroExtend 64), .int .w64 strPtr] := by
  wp_erased_steps
  have htagNew := sso_add2_trunc8 hlt
  have hlsr := sso_lsr1_eq (Nat.le_of_lt hlt)
  rw [htagNew, hlsr, BitVec.zero_or]
  have hsplitU :
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) =
      (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) 1 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1))) := by
    have hsum : 22 - bs.length = 1 + (22 - (bs.length + 1)) := by omega
    rw [hsum, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  rw [hsplitU]
  have hAddrEq : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
      strPtr + BitVec.ofNat 64 (bs.length + 1) := bv64_add_1_ofNat strPtr bs.length
  have hP2 :
      (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) 1) ⊢
      |==> ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) 2 := by
    rw [hAddrEq]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ [0#8]) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have h2 : (2 : Nat) = 1 + 1 := rfl
    rw [h2, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
    exact Entails.refl _
  refine Entails.trans (by sep_perm)
    (pushBack_blk12_ok (dataBase := strPtr + 1#64) (len64 := BitVec.ofNat 64 bs.length)
      (c32_64 := (cVal.truncate 32).zeroExtend 64) hP2 ?_)
  rw [trunc8_zext32_trunc32, hAddrEq]
  have hpair :
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [cVal.truncate 8, 0#8] =
      (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [cVal.truncate 8] ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8) := by
    have h1 := ptsTo_append (addr := strPtr + BitVec.ofNat 64 (bs.length + 1)) (dq := .full)
      (bs1 := [cVal.truncate 8]) (bs2 := [0#8]) (by simp)
    simpa [ptsToU8, bv64_add_ofNat_assoc] using h1
  have hbsAppend :
      (ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [cVal.truncate 8]) =
      ptsTo (strPtr + 1#64) .full (bs ++ [cVal.truncate 8]) := by
    rw [ptsTo_append (by simp; omega), bv64_add_1_ofNat]
  refine Entails.trans ?_ hPost
  refine Entails.trans ?_
    (sepConj_mono_left R (libcxxStringAt_of_sso block strPtr (bs ++ [cVal.truncate 8])))
  rw [hpair]
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + 1) * 2)) ∗
      (ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full [cVal.truncate 8]) ∗
      ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full 0#8 ∗
      ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 3)) (22 - (bs.length + 1))) ∗ R)) ?_
  refine sepConj_mono_left R ?_
  unfold LibcxxStringSsoAt
  have hlenEq : (bs ++ [cVal.truncate 8]).length = bs.length + 1 := by simp
  rw [hlenEq, show bs.length + 1 + 1 = bs.length + 2 by omega,
      show bs.length + 1 + 2 = bs.length + 3 by omega, hbsAppend]
  exact pure_sepConj_intro_left (by omega) (Entails.refl _)

/-- Long fast path (`bs.length + 1 < cap`), starting at Block 10. -/
private theorem pushBack_long_fast_blk10 {post tailPost : List Val → SepProp}
    {block : BitVec 64 → Nat → SepProp} {strPtr cVal dataPtr : BitVec 64}
    {bs : List (BitVec 8)} {cap : Nat} {R postR : SepProp}
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hroom : bs.length + 1 < cap)
    (hptrNe : dataPtr ≠ 0#64) (hptrVa : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗ postR) ⊢ post [])
    (hR : R ⊢ postR) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      10 [.int .w64 ((cVal.truncate 32).zeroExtend 64), .int .w64 strPtr,
          .int .w64 (BitVec.ofNat 64 bs.length)] := by
  wp_erased_steps
  have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
  have hbsSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
    ptsTo_append (by simp; omega)
  have hUsplit :
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
      (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2))) := by
    have hsum : cap - (bs.length + 1) = 1 + (cap - (bs.length + 2)) := by omega
    rw [hsum, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  rw [hbsSplit, hUsplit]
  have hP2 :
      (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) 1) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 2 := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ [0#8]) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have h2 : (2 : Nat) = 1 + 1 := rfl
    rw [h2, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
    exact Entails.refl _
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full bs ∗
       (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) 1) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 2)) (cap - (bs.length + 2)) ∗
       block dataPtr cap ∗ R))
    (pushBack_blk11_ok heven hcap24 hroom hptrNe hptrVa hP2 hPost hR)

/-- Shared Block 8 → Block 11 → Block 12 growth tail: writes new Long header (`newCap ||| 1`,
    `newPtr`) at `strPtr`, updates length, writes `[c, 0#8]`, and packs the full postcondition. -/
private theorem pushBack_blk8_ok {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr cVal newPtr oldW0 oldW1 oldW2 : BitVec 64}
    {bs : List (BitVec 8)} {newCap phys' slots' minPhys minSlots : Nat}
    (hnewEven : newCap % 2 = 0) (hnewGe : 48 ≤ newCap) (hnewGt : bs.length + 1 < newCap)
    (hptrNe : newPtr ≠ 0#64) (hptrVa : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hphys : minPhys ≤ phys') (hslots : minSlots ≤ slots')
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
      (∃ₛ ph sl, ⌜minPhys ≤ ph ∧ minSlots ≤ sl⌝ ∗ heap ph sl)) ⊢ post []) :
    (ptsToU64 strPtr .full oldW0 ∗
     ptsToU64 (strPtr + 8#64) .full oldW1 ∗
     ptsToU64 (strPtr + 16#64) .full oldW2 ∗
     ptsTo newPtr .full bs ∗
     ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
     block newPtr newCap ∗
     heap phys' slots') ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      8 [.int .w64 ((cVal.truncate 32).zeroExtend 64), .int .w64 strPtr,
         .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 newPtr,
         .int .w64 (BitVec.ofNat 64 newCap)] := by
  wp_erased_steps
  have hUsplit :
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) =
      (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 2 ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 2)) (newCap - (bs.length + 2))) := by
    have hsum : newCap - bs.length = 2 + (newCap - (bs.length + 2)) := by omega
    have hlim : newCap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
    rw [hsum, ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  rw [hUsplit]
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full oldW1 ∗
       ptsToU64 (strPtr + 16#64) .full newPtr ∗
       ptsTo newPtr .full bs ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 2 ∗
       ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 2)) (newCap - (bs.length + 2)) ∗
       block newPtr newCap ∗ heap phys' slots'))
    (pushBack_blk11_ok hnewEven (by omega) hnewGt hptrNe hptrVa (bupd_intro _) hPost ?_)
  refine Entails.trans ?_ (sepExists_intro _ phys')
  refine Entails.trans ?_ (sepExists_intro _ slots')
  exact pure_sepConj_intro_left ⟨hphys, hslots⟩ (Entails.refl _)

/-- SSO full growth path (`bs.length = 22`), starting at Block 2 → Block 6 → Block 8 → Block 11 → Block 12. -/
private theorem pushBack_sso_grow_blk2 {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr cVal : BitVec 64} {bs : List (BitVec 8)}
    {physAvail slotsAvail : Nat}
    (hlen22 : bs.length = 22)
    (hmax : 48 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost 48 ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (pushBackNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (pushBackMemmoveV4Spec .full bs))
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
      (∃ₛ ph sl,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost 48 ≤ ph ∧
         slotsAvail - Mallocng.Pure.mallocSlotsCost 48 ≤ sl⌝ ∗ heap ph sl)) ⊢ post []) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
     heap physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      2 [.int .w64 ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64),
         .int .w64 ((cVal.truncate 32).zeroExtend 64), .int .w64 strPtr] := by
  -- Extract user-VA bound `(strPtr + 1).toNat + 22 ≤ USER_VA_LIMIT` from `ptsTo (strPtr + 1) .full bs`
  have hbsNe : bs ≠ [] := by intro h; simp [h] at hlen22
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (strPtr + 1#64) .full bs ∗
         (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          heap physAvail slotsAvail))) ?_
  refine Entails.trans (assert_pure_left (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hbsNe))) ?_
  refine pure_sepConj_elim_left fun hStrVa0 => ?_
  have hStrVa : (strPtr + 1#64).toNat + 22 ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hStrVa0; omega
  wp_erased_steps
  have hDrop0 : ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) = emp := by
    rw [hlen22]; simp [ptsToUninit_zero]
  rw [hDrop0, hlen22]
  have hwords := ssoFull_to_words (strPtr := strPtr) hlen22
  have hw0Bit : Arm64.word64OfBytesLE (ssoFull24 bs) 0 &&& 1#64 = 0#64 := ssoFull_w0_bit0 hlen22
  generalize Arm64.word64OfBytesLE (ssoFull24 bs) 0 = w0 at hwords hw0Bit
  generalize Arm64.word64OfBytesLE (ssoFull24 bs) 8 = w1 at hwords
  generalize Arm64.word64OfBytesLE (ssoFull24 bs) 16 = w2 at hwords
  refine Entails.trans (Q :=
      ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
      ptsToU64 (strPtr + 16#64) .full w2 ∗ heap physAvail slotsAvail) (by
    have h44 : BitVec.ofNat 8 (22 * 2) = 44#8 := rfl
    rw [h44]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU8 strPtr .full 44#8 ∗ ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8) ∗ heap physAvail slotsAvail)) ?_
    rw [hwords]; sep_perm) ?_
  wp_erased_steps
  have h44 : ((BitVec.ofNat 8 (22 * 2)).zeroExtend 64) = 44#64 := by decide
  have h44bit : ((44#64 : BitVec 64).truncate 32 &&& 1#32 == 0#32) = true := rfl
  have h22z : (22#32 : BitVec 32).zeroExtend 64 = 22#64 := rfl
  have h23z : (23#32 : BitVec 32).zeroExtend 64 = 23#64 := rfl
  have h26z : (26#32 : BitVec 32).zeroExtend 64 = 26#64 := rfl
  have h48eval :
      (if ((if (bvInsertBits 48 16 18446744073709551603#64 32767#64).ule 22#64 &&
               !(22#64 - bvInsertBits 48 16 18446744073709551603#64 32767#64 == 0#64)
            then 18446744073709551608#64
            else ((if (22#64 <<< 1).ule 23#64 && !(23#64 - (22#64 <<< 1) == 0#64)
                   then 23#64 else 22#64 <<< 1) &&& 18446744073709551608#64) + 8#64) - 24#64 == 0#64)
       then 26#64
       else (if (bvInsertBits 48 16 18446744073709551603#64 32767#64).ule 22#64 &&
                !(22#64 - bvInsertBits 48 16 18446744073709551603#64 32767#64 == 0#64)
             then 18446744073709551608#64
             else ((if (22#64 <<< 1).ule 23#64 && !(23#64 - (22#64 <<< 1) == 0#64)
                    then 23#64 else 22#64 <<< 1) &&& 18446744073709551608#64) + 8#64)) = 48#64 := by
    decide
  refine wpOps_call_ret64 hCallNew
    (F := ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 48 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr 48 ∗ block newPtr 48 ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
    ?_ ?_ ?_ ?_
  · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, pushBackNewV4Spec]
    simp only [h44, h44bit, ↓reduceIte, h22z, h23z, h26z, h48eval, BitVec.zero_or]
    have hmax48 : max (48#64 : BitVec 64).toNat 1 = 48 := rfl
    rw [hmax48]
    exact Entails.trans (by sep_perm : _ ⊢
      (heap physAvail slotsAvail ∗
       (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2)))
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys, hslots⟩ (Entails.refl _)))
  · intro rv
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, pushBackNewV4Spec]
    simp only [h44, h44bit, ↓reduceIte, h22z, h23z, h26z, h48eval, BitVec.zero_or]
    have hmax48 : max (48#64 : BitVec 64).toNat 1 = 48 := rfl
    rw [hmax48]; exact Entails.refl _
  · intro _ hne; exact pushBackNewV4Spec_post_other hne
  · intro newPtr
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 48 ≤ USER_VA_LIMIT ∧ newPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
       ptsToUninit newPtr 48 ∗ block newPtr 48 ∗
       heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
         (slotsAvail - Mallocng.Pure.mallocSlotsCost 48) ∗
       ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2))
      (pure_sepConj_elim_left fun ⟨hptrNe, _, hptrVa, hptr64⟩ => ?_)
    wp_erased_steps
    have hNewU : ptsToUninit newPtr 48 =
        (ptsToUninit newPtr 22 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 22) 26) := by
      rw [show (48 : Nat) = 22 + 26 by rfl, ptsToUninit_add (by omega)]
    rw [hNewU]
    refine wpOps_call_ret64 hCallMem
      (F := ptsToU8 strPtr .full 44#8 ∗ ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8 ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 22) 26 ∗ block newPtr 48 ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))
      (postBody := fun _ => ptsTo newPtr .full bs ∗ ptsTo (strPtr + 1#64) .full bs)
      ?_ ?_ ?_ ?_
    · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, pushBackMemmoveV4Spec]
      simp only [hw0Bit, show (0#64 == 0#64) = true from rfl, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, h22z, BitVec.zero_or, show (22#64 : BitVec 64).toNat = 22 from rfl]
      refine Entails.trans (Q :=
          (ptsToUninit newPtr 22 ∗ ptsTo (strPtr + 1#64) .full bs) ∗
          (ptsToU8 strPtr .full 44#8 ∗ ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8 ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 22) 26 ∗ block newPtr 48 ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
             (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))) (by
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
                ptsToU64 (strPtr + 16#64) .full w2) ∗
               ptsToUninit newPtr 22 ∗ ptsToUninit (newPtr + BitVec.ofNat 64 22) 26 ∗
               block newPtr 48 ∗ heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
                 (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))) ?_
        rw [← hwords]; sep_perm) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp [hlen22], by omega, hStrVa⟩
        (sepConj_mono (bupd_intro _) (Entails.refl _)))
    · intro rv
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, pushBackMemmoveV4Spec]
      simp only [hw0Bit, show (0#64 == 0#64) = true from rfl, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜rv = newPtr⌝ ∗ (ptsTo newPtr .full bs ∗ ptsTo (strPtr + 1#64) .full bs)))
        (pure_sepConj_elim_left fun _ => Entails.refl _)
    · intro _ hne; exact pushBackMemmoveV4Spec_post_other hne
    · intro _rv
      wp_erased_steps
      simp only [hw0Bit, show (0#64 == 0#64) = true from rfl, ↓reduceIte,
        BitVec.zero_or, h44, h44bit, h22z, h23z, h26z, h48eval]
      refine Entails.trans (Q :=
          ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
          ptsToU64 (strPtr + 16#64) .full w2 ∗ ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 22) 26 ∗ block newPtr 48 ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost 48)) (by
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU8 strPtr .full 44#8 ∗ ptsTo (strPtr + 1#64) .full bs ∗
                ptsToU8 (strPtr + BitVec.ofNat 64 23) .full 0#8) ∗
               ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 22) 26 ∗
               block newPtr 48 ∗ heap (physAvail - Mallocng.Pure.mallocPhysCost 48)
                 (slotsAvail - Mallocng.Pure.mallocSlotsCost 48))) ?_
        rw [hwords]; sep_perm) ?_
      have h8 := pushBack_blk8_ok (post := post) (tailPost := tailPost)
        (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
        (heap := heap) (block := block) (strPtr := strPtr) (cVal := cVal) (newPtr := newPtr)
        (oldW0 := w0) (oldW1 := w1) (oldW2 := w2) (bs := bs) (newCap := 48)
        (phys' := physAvail - Mallocng.Pure.mallocPhysCost 48)
        (slots' := slotsAvail - Mallocng.Pure.mallocSlotsCost 48)
        (minPhys := physAvail - Mallocng.Pure.mallocPhysCost 48)
        (minSlots := slotsAvail - Mallocng.Pure.mallocSlotsCost 48)
        (by decide) (by omega) (by omega) hptrNe hptrVa (Nat.le_refl _) (Nat.le_refl _) hPost
      rw [hlen22] at h8
      exact h8

/-- Long full growth path (`bs.length + 1 = cap`), starting at Block 4 → Block 5 → Block 6 → Block 7 → Block 8 → Block 11 → Block 12. -/
private theorem pushBack_long_grow_blk4 {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr cVal dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap physAvail slotsAvail : Nat}
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hfull : bs.length + 1 = cap)
    (hptrNe : dataPtr ≠ 0#64) (hptrVa : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hmax : ((2 * bs.length) / 8 + 1) * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (((2 * bs.length) / 8 + 1) * 8) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (((2 * bs.length) / 8 + 1) * 8) ≤ slotsAvail)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (pushBackNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (pushBackMemmoveV4Spec .full bs))
    (hCallDel : arm64V4Arch.hasCall envCtx 2 3
      (pushBackDelV4Spec heap block dataPtr (bs.length + 1)
        (physAvail - Mallocng.Pure.mallocPhysCost (((2 * bs.length) / 8 + 1) * 8))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (((2 * bs.length) / 8 + 1) * 8))))
    (hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
      (∃ₛ ph sl,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost (((2 * bs.length) / 8 + 1) * 8) ≤ ph ∧
         slotsAvail - Mallocng.Pure.mallocSlotsCost (((2 * bs.length) / 8 + 1) * 8) ≤ sl⌝ ∗
        heap ph sl)) ⊢ post []) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap ∗
     heap physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab post tailPost onExit
      4 [.int .w64 (((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64),
         .int .w64 ((cVal.truncate 32).zeroExtend 64),
         .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 cap)] := by
  have hcapVa : cap ≤ USER_VA_LIMIT := by omega
  have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hcapVa; omega
  have hovfF : evalOvfPred .addU .w64 (BitVec.ofNat 64 cap) 9#64 = false := by
    simp only [evalOvfPred, W.bits, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  wp_erased_steps
  wp_erased_steps
  have hcapSub : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hcapSub]
  wp_erased_steps
  let newCap := ((2 * bs.length) / 8 + 1) * 8
  have hnewCapLe : newCap ≤ 2 ^ 64 - 1 := by
    have hmv : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; dsimp [newCap]; omega
  have hmaxEq : max (BitVec.ofNat 64 newCap).toNat 1 = newCap := by
    simp only [BitVec.toNat_ofNat]; dsimp [newCap]; omega
  have htagF : ((((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64).truncate 32 &&& 1#32 == 0#32) = false := by
    have h1 : (((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64).truncate 32 &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero =>
        simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
      | succ k =>
        have h1' : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
            bne_self_eq_false, Bool.and_false]
        simp [BitVec.getLsbD_and, h1']
    rw [h1]; rfl
  have hdbl : BitVec.ofNat 64 bs.length <<< (1 : Nat) = BitVec.ofNat 64 (2 * bs.length) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have hgt1 : BitVec.ule (BitVec.ofNat 64 (2 * bs.length)) (BitVec.ofNat 64 cap) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  have hthresh : bvInsertBits 48 16 (18446744073709551603#64) (32767#64) = 9223372036854775795#64 := by
    decide
  have hgt2 : BitVec.ule 9223372036854775795#64 (BitVec.ofNat 64 bs.length) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  have hval : (BitVec.ofNat 64 (2 * bs.length) &&& 18446744073709551608#64) + 8#64 =
      BitVec.ofNat 64 newCap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat]; dsimp [newCap]; omega
  have hne24 : (BitVec.ofNat 64 newCap - 24#64 == 0#64) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; dsimp [newCap] at this; omega
  refine wpOps_call_ret64 hCallNew
    (F := ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap)
    (postBody := fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
    ?_ ?_ ?_ ?_
  · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, pushBackNewV4Spec]
    simp only [htagF, Bool.false_eq_true, ↓reduceIte, long_w0_and_mask heven, hcapSub, hdbl,
      hgt1, hthresh, hgt2, Bool.false_and, hval, hne24, BitVec.zero_or, hmaxEq]
    exact Entails.trans (by sep_perm : _ ⊢
      (heap physAvail slotsAvail ∗
       (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap)))
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys, hslots⟩ (Entails.refl _)))
  · intro rv
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, pushBackNewV4Spec]
    simp only [htagF, Bool.false_eq_true, ↓reduceIte, long_w0_and_mask heven, hcapSub, hdbl,
      hgt1, hthresh, hgt2, Bool.false_and, hval, hne24, BitVec.zero_or, hmaxEq]
    exact Entails.refl _
  · intro _ hne; exact pushBackNewV4Spec_post_other hne
  · intro newPtr
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
       ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
       heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
         (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap) ∗
       ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap))
      (pure_sepConj_elim_left fun ⟨hptrNeNew, _, hptrVaNew, hptr64New⟩ => ?_)
    wp_erased_steps
    have hw0Bit : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      cases i with
      | zero => simp
      | succ k =>
        have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
          simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
            bne_self_eq_false, Bool.and_false]
        simp [BitVec.getLsbD_and, h1]
    have hNewU : ptsToUninit newPtr newCap =
        (ptsToUninit newPtr bs.length ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length)) := by
      have hsum : newCap = bs.length + (newCap - bs.length) := by dsimp [newCap]; omega
      have hlim2 : bs.length + (newCap - bs.length) ≤ 2 ^ 64 := by dsimp [newCap] at hnewCapLe ⊢; omega
      have hadd := ptsToUninit_add (addr := newPtr) (m := bs.length) (n := newCap - bs.length) hlim2
      simpa only [← hsum] using hadd
    have hOldSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
        (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
      ptsTo_append (by simp; omega)
    rw [hNewU, hOldSplit]
    have hlenToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      simp only [BitVec.toNat_ofNat]; omega
    refine wpOps_call_ret64 hCallMem
      (F := ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
        block newPtr newCap ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
      (postBody := fun _ => ptsTo newPtr .full bs ∗ ptsTo dataPtr .full bs)
      ?_ ?_ ?_ ?_
    · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, pushBackMemmoveV4Spec]
      simp only [hw0Bit, show (1#64 == 0#64) = false from rfl, Bool.not_false, ↓reduceIte,
        BitVec.zero_or, hlenToNat]
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToUninit newPtr bs.length ∗ ptsTo dataPtr .full bs) ∗
         (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          block newPtr newCap ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))))
        (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨trivial, by dsimp [newCap] at hptr64New; omega, by unfold USER_VA_LIMIT at hptrVa; omega⟩
          (sepConj_mono (bupd_intro _) (Entails.refl _))))
    · intro rv
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, pushBackMemmoveV4Spec]
      simp only [hw0Bit, show (1#64 == 0#64) = false from rfl, Bool.not_false, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜rv = newPtr⌝ ∗ (ptsTo newPtr .full bs ∗ ptsTo dataPtr .full bs)))
        (pure_sepConj_elim_left fun _ => Entails.refl _)
    · intro _ hne; exact pushBackMemmoveV4Spec_post_other hne
    · intro _rv
      wp_erased_steps
      simp only [hw0Bit, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        BitVec.zero_or, htagF, long_w0_and_mask heven, hcapSub, hdbl, hgt1, hthresh,
        hgt2, Bool.false_and, hval, hne24]
      -- Block 7: call `_ZdlPvm(dataPtr, cap)`
      wp_erased_steps
      have hOldFree :
          (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
          |==> ptsToUninit dataPtr (bs.length + 1) := by
        have hdrop : cap - (bs.length + 1) = 0 := by omega
        rw [hdrop, ptsToUninit_zero]
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8])) ?_
        rw [← hOldSplit]
        have h := ptsTo_uninit_of_full dataPtr (bs ++ [0#8])
        simpa only [List.length_append, List.length_singleton] using h
      refine wpOps_call_void hCallDel
        (F := ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
          block newPtr newCap)
        (postBody := heap
          (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund (bs.length + 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap))
        ?_ ?_ ?_ ?_
      · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, pushBackDelV4Spec]
        simp only [BitVec.zero_or]
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
                ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
               block dataPtr cap ∗
               heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
                 (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap) ∗
               (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
                ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (strPtr + 16#64) .full dataPtr ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
                block newPtr newCap))) ?_
        refine Entails.trans (sepConj_mono hOldFree (Entails.refl _)) ?_
        rw [hfull]
        refine Entails.trans (by sep_perm : _ ⊢
          (((|==> ptsToUninit dataPtr cap) ∗ block dataPtr cap ∗
            heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)) ∗
           (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
            block newPtr newCap)))
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hptrNe⟩ (Entails.refl _)))
      · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, pushBackDelV4Spec]
        exact Entails.refl _
      · intro r rs; exact Entails.refl _
      · wp_erased_steps
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo newPtr .full bs ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
           block newPtr newCap ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund (bs.length + 1))
             (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)))
          (pushBack_blk8_ok (heap := heap) (block := block) (strPtr := strPtr) (cVal := cVal)
            (newPtr := newPtr) (oldW0 := BitVec.ofNat 64 cap ||| 1#64)
            (oldW1 := BitVec.ofNat 64 bs.length) (oldW2 := dataPtr) (bs := bs) (newCap := newCap)
            (phys' := physAvail - Mallocng.Pure.mallocPhysCost newCap + Mallocng.Pure.freePhysRefund (bs.length + 1))
            (slots' := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
            (minPhys := physAvail - Mallocng.Pure.mallocPhysCost newCap)
            (minSlots := slotsAvail - Mallocng.Pure.mallocSlotsCost newCap)
            (by dsimp [newCap]; omega) (by dsimp [newCap]; omega) (by dsimp [newCap]; omega)
            hptrNeNew hptrVaNew (Nat.le_add_right _ _) (Nat.le_refl _) hPost)

/-! ## 4. Public `wpFnTerm` Theorems -/

public section

/-- Zero-callee in-place `wpFnTerm` proof for `pushBack_l1`, matching
    `libcxxStringPushBackInplaceSpec`. -/
theorem pushBack_inplace_wpFnTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {block : BitVec 64 → Nat → SepProp} {bs : List (BitVec 8)}
    (strPtr cVal : BitVec 64) :
    ((⌜bs.length < 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
     (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
       ⌜bs.length + 1 < cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab
      (fun rets => |==> (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8])))
      (fun rets => |==> (⌜rets = []⌝ ∗ LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8])))
      onExit [.int .w64 strPtr, .int .w64 cVal] := by
  have hPost : ∀ R, (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗ R) ⊢
      |==> (⌜([] : List Val) = []⌝ ∗ LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8])) := fun _ =>
    Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
      (Entails.trans (by sep_perm) (Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)))
  refine sepOr_elim ?_ ?_
  · -- SSO in-place (`bs.length < 22`)
    refine pure_sepConj_elim_left fun hlt => ?_
    unfold LibcxxStringSsoAt
    refine pure_sepConj_elim_left fun hle => ?_
    wp_erased_steps
    simp only [bne, sso_tag_bit0 hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
    wp_erased_steps
    rw [sso_tag_ne_44 hle]
    simp only [hlt, decide_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + 1#64) .full bs ∗
           ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗ emp)) ?_
    exact pushBack_sso_fast_blk9 hlt (hPost emp)
  · -- Long in-place (`bs.length + 1 < cap`)
    refine sepExists_elim fun cap => sepExists_elim fun dataPtr => pure_sepConj_elim_left fun hroom => ?_
    unfold LibcxxStringLongAt
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, _, hptrNe, hptrVa⟩ => ?_
    wp_erased_enter
    change (ptsTo strPtr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)) ∗ _) ⊢ _
    refine wpOps_load_u8_slice (base := strPtr) (idx := 0)
      (bs := Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))
      (b := (BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) (by simp) long_w0_byte0 ?_
    wp_erased_steps
    simp only [long_byte0_bit0, ↓reduceIte, BitVec.zero_or]
    wp_erased_steps
    have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
    have hne : (!(BitVec.ofNat 64 bs.length - (((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64) == 0#64)) = true := by
      rw [long_w0_and_mask heven]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
    simp only [hne, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗ emp))
      (pushBack_long_fast_blk10 (R := emp) (postR := emp)
        heven hcap24 hroom hptrNe hptrVa (hPost emp) (Entails.refl emp))

/-- Full fast + heap-growth `wpFnTerm` proof for `pushBack_l1`, matching
    `libcxxStringPushBackSpec`. -/
theorem pushBack_wpFnTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (strPtr cVal : BitVec 64)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (pushBackNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (pushBackMemmoveV4Spec .full bs))
    (hCallDel : ∀ ptr : BitVec 64,
      arm64V4Arch.hasCall envCtx 2 3
        (pushBackDelV4Spec heap block ptr (bs.length + 1)
          (physAvail - Mallocng.Pure.mallocPhysCost (((2 * bs.length) / 8 + 1) * 8))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (((2 * bs.length) / 8 + 1) * 8)))) :
    (let newCap := ((2 * bs.length) / 8 + 1) * 8
     ⌜22 ≤ bs.length →
       newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
       Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
     LibcxxStringAt block strPtr bs ∗
     heap physAvail slotsAvail) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg pushBack_l1 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        let newCap := ((2 * bs.length) / 8 + 1) * 8
        let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
        let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
        LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
        (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')))
      (fun rets => |==> (⌜rets = []⌝ ∗
        let newCap := ((2 * bs.length) / 8 + 1) * 8
        let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
        let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
        LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
        (∃ₛ phys' slots', ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗ heap phys' slots')))
      onExit [.int .w64 strPtr, .int .w64 cVal] := by
  dsimp only
  let newCap := ((2 * bs.length) / 8 + 1) * 8
  let minPhys := if 22 ≤ bs.length then physAvail - Mallocng.Pure.mallocPhysCost newCap else physAvail
  let minSlots := if 22 ≤ bs.length then slotsAvail - Mallocng.Pure.mallocSlotsCost newCap else slotsAvail
  refine pure_sepConj_elim_left fun hbud => ?_
  have hPost : (LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
      (∃ₛ ph sl, ⌜minPhys ≤ ph ∧ minSlots ≤ sl⌝ ∗ heap ph sl)) ⊢
      |==> (⌜([] : List Val) = []⌝ ∗ LibcxxStringAt block strPtr (bs ++ [cVal.truncate 8]) ∗
        (∃ₛ ph sl, ⌜minPhys ≤ ph ∧ minSlots ≤ sl⌝ ∗ heap ph sl)) :=
    Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)
  have hHeapNoAlloc : heap physAvail slotsAvail ⊢
      (∃ₛ ph sl, ⌜minPhys ≤ ph ∧ minSlots ≤ sl⌝ ∗ heap ph sl) := by
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨?_, ?_⟩ (Entails.refl _)
    · dsimp [minPhys]; split <;> omega
    · dsimp [minSlots]; split <;> omega
  refine libcxxStringAt_cases_sep ?_ ?_
  · -- SSO case
    unfold LibcxxStringSsoAt
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hle => ?_
    wp_erased_steps
    simp only [bne, sso_tag_bit0 hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.zero_or]
    wp_erased_steps
    rw [sso_tag_ne_44 hle]
    by_cases hlt : bs.length < 22
    · -- SSO fast path (`bs.length < 22`)
      simp only [hlt, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         heap physAvail slotsAvail))
        (pushBack_sso_fast_blk9 hlt
          (Entails.trans (sepConj_mono (Entails.refl _) hHeapNoAlloc) hPost))
    · -- SSO full growth (`bs.length = 22`)
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlen22 : bs.length = 22 := by omega
      have hnc48 : newCap = 48 := by dsimp [newCap]; rw [hlen22]
      have hmp : minPhys = physAvail - Mallocng.Pure.mallocPhysCost 48 := by
        dsimp [minPhys]; rw [hnc48]; simp [hlen22]
      have hms : minSlots = slotsAvail - Mallocng.Pure.mallocSlotsCost 48 := by
        dsimp [minSlots]; rw [hnc48]; simp [hlen22]
      have hbud48 := hbud (by omega)
      have ⟨hmax48, hphys48, hslots48⟩ :
          48 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost 48 ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost 48 ≤ slotsAvail := by
        simpa only [hlen22] using hbud48
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         heap physAvail slotsAvail))
        (pushBack_sso_grow_blk2 hlen22 hmax48 hphys48 hslots48 hCallNew hCallMem
          (by rw [← hmp, ← hms]; exact hPost))
  · -- Long case
    intro cap dataPtr
    unfold LibcxxStringLongAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ => ?_
    wp_erased_enter
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       (ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗ heap physAvail slotsAvail))) ?_
    change (ptsTo strPtr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)) ∗ _) ⊢ _
    refine wpOps_load_u8_slice (base := strPtr) (idx := 0)
      (bs := Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64))
      (b := (BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) (by simp) long_w0_byte0 ?_
    wp_erased_steps
    simp only [long_byte0_bit0, ↓reduceIte, BitVec.zero_or]
    wp_erased_steps
    have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
    have hcmpEq :
        (!(BitVec.ofNat 64 bs.length - (((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64) == 0#64)) =
          decide (bs.length + 1 < cap) := by
      rw [long_w0_and_mask heven]
      by_cases hroom : bs.length + 1 < cap
      · have hne : BitVec.ofNat 64 bs.length - (BitVec.ofNat 64 cap - 1#64) ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
        simp [hroom, hne]
      · have hfull : BitVec.ofNat 64 bs.length - (BitVec.ofNat 64 cap - 1#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        simp [hroom, hfull]
    rw [hcmpEq]
    by_cases hroom : bs.length + 1 < cap
    · -- Long fast path (`bs.length + 1 < cap`)
      simp only [hroom, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ heap physAvail slotsAvail))
        (pushBack_long_fast_blk10 heven hcap24 hroom hptrNe hptrVa hPost hHeapNoAlloc)
    · -- Long full growth (`bs.length + 1 = cap`)
      simp only [hroom, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfull : bs.length + 1 = cap := by omega
      have hge22 : 22 ≤ bs.length := by omega
      have ⟨hmaxG, hphysG, hslotsG⟩ := hbud hge22
      have hmp : minPhys = physAvail - Mallocng.Pure.mallocPhysCost (((2 * bs.length) / 8 + 1) * 8) := by
        dsimp [minPhys, newCap]; simp [hge22]
      have hms : minSlots = slotsAvail - Mallocng.Pure.mallocSlotsCost (((2 * bs.length) / 8 + 1) * 8) := by
        dsimp [minSlots, newCap]; simp [hge22]
      rw [long_w0_and_mask heven]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
         ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (strPtr + 16#64) .full dataPtr ∗
         ptsTo dataPtr .full (bs ++ [0#8]) ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
         block dataPtr cap ∗ heap physAvail slotsAvail))
        (pushBack_long_grow_blk4 heven hcap24 hfull hptrNe hptrVa hmaxG hphysG hslotsG
          hCallNew hCallMem (hCallDel dataPtr)
          (Entails.trans (by rw [hmp, hms]; exact Entails.refl _) hPost))

end -- public section

end Helpers

end VerifiedLibraries.Libcxx
