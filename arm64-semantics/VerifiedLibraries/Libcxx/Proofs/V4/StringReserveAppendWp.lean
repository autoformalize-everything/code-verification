/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Generated.ReserveDecomp
public import VerifiedLibraries.Libcxx.Generated.AppendDecomp
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers

set_option autoImplicit false

/-!
# ProofLib V4 WP Proofs for `basic_string<char>::reserve` and `append(const char*, size_t)`

Machine-checked V4 `wpFnTerm` proofs against generated `reserve_l2` and `append_l2`
(`VerifiedLibraries/Libcxx/Generated/{Reserve,Append}Decomp.lean`), matching the exact
contracts of `libcxxStringReserveSpec` and `libcxxStringAppendSpec`.
-/

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.CxxAbi VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.ReserveDecomp
open VerifiedLibraries.Libcxx.Generated.AppendDecomp

section ReserveAppendWpHelpers

/-! ## 1. Pure Step Macro & BitVec / SSO Word Helpers -/

local macro "v4_enter_norm" : tactic =>
  `(tactic| (
    wp_erased_enter
    conv =>
      rhs; arg 7
      repeat (
        whnf
        congr
        · whnf
          first
          | (congr
             · whnf; try (arg 1; whnf)
             · whnf; repeat (whnf; congr; · whnf)
             · whnf; repeat (whnf; congr; · whnf))
          | (congr
             · whnf; try (arg 1; whnf)
             · whnf; repeat (whnf; congr; · whnf))
          | skip)))

local macro "v4_term" : tactic =>
  `(tactic| (
    try (conv =>
      rhs; arg 8; whnf
      try (congr; all_goals (whnf; repeat (whnf; congr; · whnf))))
    wp_erased_term))

private theorem wpOps_load_u8_of_u64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a v : BitVec 64} {dq : Dfrac} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w8 (v.extractLsb' 0 8) :: env) k) :
    (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have hVal : Val.decodeLE .w8 (((AsmCore.leBytes64 v).drop 0).take MemW.w8.bytes) =
      .int .w8 (v.extractLsb' 0 8) := by
    simp only [List.drop_zero, MemW.bytes, AsmCore.leBytes64,
      List.take_succ_cons, List.take_zero, val_decodeLE_w8]
  dsimp only [ptsToU64] at hCont ⊢
  refine wpOps_load_slice_erased (A := arm64V4Arch) (idx := 0)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hAddr)
    (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [hVal]; exact hCont

local macro "v4_steps_u8" : tactic =>
  `(tactic| repeat first | wp_erased_steps | refine wpOps_load_u8_of_u64 rfl ?_)

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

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
      simp [hm, show ¬(k + 3 < 3) by omega, hi, show 3 + k = k + 3 by omega]
  rw [hshift]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt; omega

private theorem long_w0_and_mask {cap : Nat} (heven : cap % 2 = 0) :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64 = BitVec.ofNat 64 cap := by
  have h : (18446744073709551614#64 : BitVec 64) = ~~~1#64 := by decide
  rw [h]; exact long_capWord_mask heven

private theorem long_w0_byte0 {cap : Nat} :
    AtomSep.Pure.readSlice (Arm64.leBytes64 (BitVec.ofNat 64 cap ||| 1#64)) 0 1 =
      [(BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8] := by
  simp [AtomSep.Pure.readSlice, Arm64.leBytes64]

private theorem long_w0_bit0_u64 {cap : Nat} :
    (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
        bne_self_eq_false, Bool.and_false]
    simp [h1]

private theorem long_byte0_bit0_u32 {cap : Nat} :
    ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 32 &&& 1#32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp [BitVec.zeroExtend]
  | succ k =>
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
        bne_self_eq_false, Bool.and_false]
    simp [h1]

private theorem long_byte0_bit0_u64 {cap : Nat} :
    ((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 64 &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp [BitVec.zeroExtend]
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
        bne_self_eq_false, Bool.and_false]
    simp [h1]

private theorem sso_tag_bit0_u32 {n : Nat} (hle : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 32 &&& 1#32) = 0#32 := by
  have hall : ∀ k : Fin 23, ((BitVec.ofNat 8 (k.val * 2)).zeroExtend 32 &&& 1#32) = 0#32 := by decide
  exact hall ⟨n, by omega⟩

private theorem sso_tag_bit0_u64 {n : Nat} (hle : n ≤ 22) :
    ((BitVec.ofNat 8 (n * 2)).zeroExtend 64 &&& 1#64) = 0#64 := by
  have hall : ∀ k : Fin 23, ((BitVec.ofNat 8 (k.val * 2)).zeroExtend 64 &&& 1#64) = 0#64 := by decide
  exact hall ⟨n, by omega⟩

/-- The full 24-byte SSO object given `bs` (`bs.length ≤ 22`) and `slack` (`slack.length = 22 - bs.length`). -/
private def ssoAll24 (bs slack : List (BitVec 8)) : List (BitVec 8) :=
  [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slack

private theorem ssoAll24_len {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ssoAll24 bs slack).length = 24 := by
  simp [ssoAll24]; omega

private theorem ssoAll24_to_words {strPtr : BitVec 64} {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (strPtr + 1#64) .full bs ∗
     ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
    (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
     ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
     ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
  have h24 : (ssoAll24 bs slack).length = 24 := ssoAll24_len hlen hslack
  have hL : ptsTo strPtr .full (ssoAll24 bs slack) =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    unfold ssoAll24 ptsToU8
    rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
    simp only [List.length_append, List.length_singleton]
    rw [show strPtr + BitVec.ofNat 64 1 = strPtr + 1#64 from rfl,
      show 1 + bs.length = bs.length + 1 by omega,
      show bs.length + 1 + 1 = bs.length + 2 by omega]
    sep_perm
  have hR : ptsTo strPtr .full (ssoAll24 bs slack) =
      (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
       ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
       ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
    have hsplit : ssoAll24 bs slack =
        ((ssoAll24 bs slack).drop 0).take 8 ++
        (((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8) := by
      have h1 : ((ssoAll24 bs slack).drop 0).take 8 = (ssoAll24 bs slack).take 8 := by simp
      have h2 : ((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8 =
          (ssoAll24 bs slack).drop 8 := by
        have hd16 : ((ssoAll24 bs slack).drop 16).take 8 = (ssoAll24 bs slack).drop 16 :=
          List.take_of_length_le (by simp [h24])
        rw [hd16, show (16 : Nat) = 8 + 8 by rfl, ← List.drop_drop, List.take_append_drop]
      rw [h1, h2, List.take_append_drop]
    have hl0 : (((ssoAll24 bs slack).drop 0).take 8).length = 8 := by simp [h24]
    have hl1 : (((ssoAll24 bs slack).drop 8).take 8).length = 8 := by simp [h24]
    have hl2 : (((ssoAll24 bs slack).drop 16).take 8).length = 8 := by simp [h24]
    have hw0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 0) (by omega)
    have hw1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 8) (by omega)
    have hw2 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 16) (by omega)
    have h3 : ptsTo strPtr .full
        (((ssoAll24 bs slack).drop 0).take 8 ++
         (((ssoAll24 bs slack).drop 8).take 8 ++ ((ssoAll24 bs slack).drop 16).take 8)) =
        (ptsToU64 strPtr .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0) ∗
         ptsToU64 (strPtr + 8#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 8) ∗
         ptsToU64 (strPtr + 16#64) .full (Arm64.word64OfBytesLE (ssoAll24 bs slack) 16)) := by
      rw [ptsTo_append (by rw [hl0, List.length_append, hl1, hl2]; omega)]
      rw [hl0, show strPtr + BitVec.ofNat 64 8 = strPtr + 8#64 from rfl]
      rw [ptsTo_append (by rw [hl1, hl2]; omega)]
      rw [hl1, show (strPtr + 8#64) + BitVec.ofNat 64 8 = strPtr + 16#64 from by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_assoc]]
      unfold ptsToU64; rw [hw0, hw1, hw2]
    simpa only [← hsplit] using h3
  exact hL.symm.trans hR

private theorem ssoAll24_w0_byte0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    AtomSep.Pure.readSlice (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0)) 0 1 =
      [BitVec.ofNat 8 (bs.length * 2)] := by
  have h24 : (ssoAll24 bs slack).length = 24 := ssoAll24_len hlen hslack
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [AtomSep.Pure.readSlice, ssoAll24]

private theorem ssoAll24_w0_extract0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8 =
      BitVec.ofNat 8 (bs.length * 2) := by
  have h := ssoAll24_w0_byte0 hlen hslack
  simp only [AtomSep.Pure.readSlice, Arm64.leBytes64, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.cons.injEq, and_true] at h
  exact h

private theorem ssoAll24_w0_getLsbD_lt8 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length)
    {i : Nat} (hi : i < 8) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).getLsbD i =
      (BitVec.ofNat 8 (bs.length * 2)).getLsbD i := by
  have h24 : (ssoAll24 bs slack).length = 24 := ssoAll24_len hlen hslack
  have hb0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ssoAll24 bs slack) (off := 0) (by omega)
  have h0 := congrArg (fun l => l[0]?) hb0
  simp only [List.getElem?_take_of_lt (by omega : 0 < 8), List.drop_zero] at h0
  have hle0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0))[0]? =
      some ((Arm64.word64OfBytesLE (ssoAll24 bs slack) 0).extractLsb' 0 8) := by
    rw [List.getElem?_eq_getElem (by simp)]; exact congrArg some (Pure.leBytes64_byte0 _)
  have hs0 : (ssoAll24 bs slack)[0]? = some (BitVec.ofNat 8 (bs.length * 2)) := by simp [ssoAll24]
  rw [hle0, hs0] at h0
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD i) (Option.some.inj h0)
  simpa [hi] using hbit

private theorem ssoAll24_w0_bit0 {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    Arm64.word64OfBytesLE (ssoAll24 bs slack) 0 &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    have h0 := ssoAll24_w0_getLsbD_lt8 hlen hslack (i := 0) (by omega)
    have heven : (BitVec.ofNat 8 (bs.length * 2)).getLsbD 0 = false := by
      have hall : ∀ k : Fin 23, (BitVec.ofNat 8 (k.val * 2)).getLsbD 0 = false := by decide
      exact hall ⟨bs.length, by omega⟩
    rw [BitVec.getLsbD_and, h0, heven]; rfl
  | succ k =>
    have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)), Nat.and_zero,
        bne_self_eq_false, Bool.and_false]
    simp [h1]

private theorem ssoAll24_w0_len {bs slack : List (BitVec 8)}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length) :
    (Arm64.word64OfBytesLE (ssoAll24 bs slack) 0 >>> 1) &&& 127#64 =
      BitVec.ofNat 64 bs.length := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 7
  · have hm : (127#64 : BitVec 64).getLsbD i = true := by
      have hall : ∀ j : Fin 7, (127#64 : BitVec 64).getLsbD j.val = true := by decide
      exact hall ⟨i, hlt⟩
    have hw := ssoAll24_w0_getLsbD_lt8 hlen hslack (i := i + 1) (by omega)
    have hshift : (BitVec.ofNat 8 (bs.length * 2)).getLsbD (i + 1) =
        (BitVec.ofNat 64 bs.length).getLsbD i := by
      have hall : ∀ (k : Fin 23) (j : Fin 7),
          (BitVec.ofNat 8 (k.val * 2)).getLsbD (j.val + 1) =
          (BitVec.ofNat 64 k.val).getLsbD j.val := by decide
      exact hall ⟨bs.length, by omega⟩ ⟨i, hlt⟩
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm, show 1 + i = i + 1 by omega,
      hw, hshift, Bool.and_true]
  · have hm : (127#64 : BitVec 64).getLsbD i = false := by
      have hall : ∀ j : Fin 57, (127#64 : BitVec 64).getLsbD (j.val + 7) = false := by decide
      have h := hall ⟨i - 7, by omega⟩
      rwa [show i - 7 + 7 = i by omega] at h
    have hb : (BitVec.ofNat 64 bs.length).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 128 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 7 ≤ i)
        omega
      rw [Nat.div_eq_of_lt (by omega), Nat.and_zero]; simp
    simp [hm, hb]

private theorem alignAllocSize_bv64 {reqCapBv : BitVec 64}
    (hmax : Pure.alignAllocSize reqCapBv.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (if (((reqCapBv &&& 18446744073709551608#64) + 8#64) == 24#64) = true then
       BitVec.zeroExtend W.w64.bits 26#32
     else (reqCapBv &&& 18446744073709551608#64) + 8#64) =
      BitVec.ofNat 64 (Pure.alignAllocSize reqCapBv.toNat) := by
  have h26 : BitVec.zeroExtend W.w64.bits 26#32 = 26#64 := rfl
  rw [h26]
  have hge := Pure.alignAllocSize_ge reqCapBv.toNat
  have hreqBound : reqCapBv.toNat < 2 ^ 48 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax; omega
  have hraw : (reqCapBv &&& 18446744073709551608#64) + 8#64 =
      BitVec.ofNat 64 (Pure.alignUp8 (reqCapBv.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    unfold Pure.alignUp8
    simp only [BitVec.toNat_add, bv64_and_not7_toNat, BitVec.toNat_ofNat]
    omega
  rw [hraw]
  unfold Pure.alignAllocSize
  by_cases h24 : Pure.alignUp8 (reqCapBv.toNat + 1) = 24
  · rw [h24]; simp
  · have hne : (BitVec.ofNat 64 (Pure.alignUp8 (reqCapBv.toNat + 1)) == 24#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      unfold Pure.alignUp8 at h24 this
      simp only [BitVec.toNat_ofNat] at this; omega
    simp [h24, hne]

private theorem sso_newLen_tag_bv {n : Nat} (hle : n ≤ 22) :
    ((BitVec.ofNat 64 n).truncate 32 <<< 1).truncate 8 = BitVec.ofNat 8 (n * 2) := by
  have hall : ∀ k : Fin 23,
      ((BitVec.ofNat 64 k.val).truncate 32 <<< 1).truncate 8 = BitVec.ofNat 8 (k.val * 2) := by decide
  exact hall ⟨n, by omega⟩

public section

/-! ## 2. Materialized SSO Predicate & V4 Callee Specifications -/

/-- Materialized SSO string representation: identical to `LibcxxStringSsoAt`, except the
    `22 - bs.length` trailing slack bytes are materialized as initialized `ptsTo` bytes
    (obtained once at the `Reaches` / `AbiCallOk` boundary via `Reaches.materialize_uninit`
    before entering `reserve_l2` or `append_l2`, both of which load full 64-bit words across
    the 24-byte `std::string` header). -/
@[expose] def ReserveStringSsoMatAt (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ 22⌝ ∗
  ∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
    ptsTo (strPtr + 1#64) .full bs ∗
    ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
    ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack

/-- Owning `std::string` at `strPtr` whose SSO padding bytes (if in SSO mode) are materialized
    as initialized `ptsTo` bytes; identical to `LibcxxStringAt` in Long mode. -/
@[expose] def ReserveStringMatAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ReserveStringSsoMatAt strPtr bs ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64, LibcxxStringLongAt block strPtr bs cap dataPtr)

theorem libcxxStringMatAt_cases_sep {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} {F Q : SepProp}
    (hSso : (ReserveStringSsoMatAt strPtr bs ∗ F) ⊢ Q)
    (hLong : ∀ cap dataPtr, (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ F) ⊢ Q) :
    (ReserveStringMatAt block strPtr bs ∗ F) ⊢ Q := by
  unfold ReserveStringMatAt
  rw [sepOr_sepConj_left]
  refine sepOr_elim hSso ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]
  exact sepExists_elim fun dataPtr => hLong cap dataPtr

/-- Materialize `LibcxxStringAt` into `ReserveStringMatAt` at the `Reaches` boundary via
    `Reaches.materialize_uninit` (zero cost in Long mode; materializes the `22 - bs.length`
    SSO slack bytes once in SSO mode). -/
theorem reaches_libcxxStringAt_materialize {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {strPtr : BitVec 64} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ReserveStringMatAt block strPtr bs ∗ R) post) :
    Reaches onExit pc (LibcxxStringAt block strPtr bs ∗ R) post := by
  refine Reaches.mono_pre (P' := LibcxxStringAt block strPtr bs ∗ R) (Entails.refl _) ?_
  have hSso : Reaches onExit pc (LibcxxStringSsoAt strPtr bs ∗ R) post := by
    unfold LibcxxStringSsoAt
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      (⌜bs.length ≤ 22⌝ ∗
       (ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
        ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗ R))) ?_
    refine Reaches.pure_left fun hlen => ?_
    refine Reaches.materialize_uninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)
      fun slack hslack => ?_
    refine Reaches.mono_pre ?_ h
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗ R)) ?_
    refine sepConj_mono_left R ?_
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    unfold ReserveStringSsoMatAt
    refine pure_sepConj_intro_left hlen ?_
    refine Entails.trans ?_ (sepExists_intro _ slack)
    exact pure_sepConj_intro_left hslack (Entails.refl _)
  have hLong : ∀ cap dataPtr, Reaches onExit pc (LibcxxStringLongAt block strPtr bs cap dataPtr ∗ R) post := by
    intro cap dataPtr
    refine Reaches.mono_pre ?_ h
    refine sepConj_mono_left R ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact sepExists_intro _ dataPtr
  unfold LibcxxStringAt
  rw [sepOr_sepConj_left]
  refine Reaches.or_left hSso ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun dataPtr => hLong cap dataPtr

/-- Lift an `AbiCallOk` whose precondition uses `ReserveStringMatAt` to an `AbiCallOk` whose
    precondition uses `LibcxxStringAt`. -/
theorem abiCallOk_materialize_libcxxStringAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {block : BitVec 64 → Nat → SepProp} {bs : List (BitVec 8)}
    {s1 s2 : AbiSpec} {frame : MachineRegs → SepProp}
    (hStack : s2.stackNeed ≤ s1.stackNeed)
    (hPre1 : ∀ rb, s1.pre rb ⊢ LibcxxStringAt block rb.x0 bs ∗ frame rb)
    (hPre2 : ∀ rb, (ReserveStringMatAt block rb.x0 bs ∗ frame rb) ⊢ s2.pre rb)
    (hPost : ∀ rb rb', s2.post rb rb' ⊢ s1.post rb rb')
    (h : AbiCallOk onExit entry ctx s2) :
    AbiCallOk onExit entry ctx s1 := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap halign hcap
  refine Reaches.mono_pre (P' := LibcxxStringAt block rb.x0 bs ∗
      (frame rb ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre1 rb))))
      (by sep_perm)) ?_
  refine reaches_libcxxStringAt_materialize ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb)
    (Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ReserveStringMatAt block rb.x0 bs ∗ frame rb)))
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre2 rb))))) ?_
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _
    (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (hPost rb rb'))))) ?_
  exact h rb cap halign (Nat.le_trans hStack hcap)

/-- V4 callee spec for `_Znwm(sz)` matching `cxxNewNonOomSpec`. -/
@[expose] def reserveNewV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with
    | [.int .w64 sz] =>
        ⌜max sz.toNat 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost (max sz.toNat 1) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost (max sz.toNat 1) ≤ slotsAvail⌝ ∗
        heap physAvail slotsAvail
    | _ => ⌜False⌝
  post := fun args rets => match args, rets with
    | [.int .w64 sz], [.int .w64 ptr] =>
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + max sz.toNat 1 ≤ USER_VA_LIMIT ∧
          ptr.toNat + max sz.toNat 1 ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr (max sz.toNat 1) ∗
        block ptr (max sz.toNat 1) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (max sz.toNat 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (max sz.toNat 1))
    | _, _ => ⌜False⌝

/-- V4 callee spec for `memmove(dst, src, n)` matching `memmoveUninitSpec dq srcBs` with a
    `bupd`-relaxed destination ownership precondition. -/
@[expose] def reserveMemmoveV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) :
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
    buffer ownership precondition. -/
@[expose] def reserveDelV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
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

/-- V4 callee spec for `__grow_by_and_replace` matching `libcxxStringGrowByAndReplaceCappedSpec`
    with a `bupd`-relaxed `LibcxxStringCapLeAt` precondition so SSO slack bytes reclaim cleanly. -/
@[expose] def appendGrowV4Spec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] =>
        ⌜x3.toNat = bs.length ∧
          x4.toNat + x5.toNat ≤ bs.length ∧
          x6.toNat = srcBs.length ∧
          bs.length - x5.toNat + srcBs.length ≤ x1.toNat + x2.toNat ∧
          22 < x1.toNat + x2.toNat ∧
          x1.toNat + x2.toNat < 2 ^ 64 ∧
          growGuard (x1.toNat + x2.toNat)⌝ ∗
        (|==> LibcxxStringCapLeAt block x0 bs (x1.toNat + x2.toNat)) ∗
        ptsTo x7 dq srcBs ∗
        heapPre
    | _ => ⌜False⌝
  post := fun args rets => match rets, args with
    | [], [.int .w64 x0, _, _, _, .int .w64 x4, .int .w64 x5, _, .int .w64 x7] =>
        LibcxxStringAt block x0
          (bs.take x4.toNat ++ srcBs ++ bs.drop (x4.toNat + x5.toNat)) ∗
        ptsTo x7 dq srcBs ∗
        heapPost
    | _, _ => ⌜False⌝

private theorem reserveNewV4Spec_elim {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {physAvail slotsAvail : Nat}
    {sz : BitVec 64} {rets : List Val} {F : SepProp} {Q : List Val → SepProp}
    (h : ∀ newPtr : BitVec 64,
      ((⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
         newPtr.toNat + max sz.toNat 1 ≤ USER_VA_LIMIT ∧
         newPtr.toNat + max sz.toNat 1 ≤ 2 ^ 64⌝ ∗
        ptsToUninit newPtr (max sz.toNat 1) ∗
        block newPtr (max sz.toNat 1) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (max sz.toNat 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (max sz.toNat 1))) ∗ F) ⊢
      Q [.int .w64 newPtr]) :
    ((reserveNewV4Spec heap block physAvail slotsAvail).post [.int .w64 sz] rets ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨v, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · rcases v with ⟨w, newPtr⟩ | _ | _
    · cases w <;> first | exact h newPtr | exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
  · rcases v with ⟨w, _⟩ | _ | _
    · cases w <;> exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

private theorem reserveMemmoveV4Spec_elim {dq : Dfrac} {srcBs : List (BitVec 8)}
    {dst src n : BitVec 64} {rets : List Val} {F : SepProp} {Q : List Val → SepProp}
    (h : ∀ rv : BitVec 64,
      ((ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜rv = dst⌝) ∗ F) ⊢ Q [.int .w64 rv]) :
    ((reserveMemmoveV4Spec dq srcBs).post [.int .w64 dst, .int .w64 src, .int .w64 n] rets ∗ F) ⊢
      Q rets := by
  rcases rets with _ | ⟨v, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · rcases v with ⟨w, rv⟩ | _ | _
    · cases w <;> first | exact h rv | exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
  · rcases v with ⟨w, _⟩ | _ | _
    · cases w <;> exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

private theorem reserveDelV4Spec_elim {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64} {req physAvail slotsAvail : Nat}
    {args rets : List Val} {F : SepProp} {Q : List Val → SepProp}
    (h : (heap (physAvail + Mallocng.Pure.freePhysRefund req) slotsAvail ∗ F) ⊢ Q []) :
    ((reserveDelV4Spec heap block ptr req physAvail slotsAvail).post args rets ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨_, _⟩
  · exact h
  · exact pure_sepConj_elim_left False.elim

private theorem appendGrowV4Spec_elim {heapPre heapPost : SepProp}
    {block : BitVec 64 → Nat → SepProp} {dq : Dfrac} {bs srcBs : List (BitVec 8)}
    {growGuard : Nat → Prop} {x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64}
    {rets : List Val} {F : SepProp} {Q : List Val → SepProp}
    (h : ((LibcxxStringAt block x0 (bs.take x4.toNat ++ srcBs ++ bs.drop (x4.toNat + x5.toNat)) ∗
           ptsTo x7 dq srcBs ∗ heapPost) ∗ F) ⊢ Q []) :
    ((appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard).post
      [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7] rets ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨_, _⟩
  · exact h
  · exact pure_sepConj_elim_left False.elim

theorem fnSpecAt_reserveNewV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail newStack : Nat}
    (hnew : AbiCallOk onExit entry ctx (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 newStack .sysv)
        (reserveNewV4Spec heap block physAvail slotsAvail)) := by
  refine fnSpecAt_of_abiCallOk_v4_sysv (cc := lcxxCc1_1) (stackNeed := newStack)
    (callConvToCallSig?_lcxxCc1_1 newStack) (Nat.le_refl _) ?_ ?_ hnew
  · intro rb; exact Entails.refl _
  · intro rb rb'; exact Entails.refl _

theorem fnSpecAt_reserveMemmoveV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    (hmem : AbiCallOk onExit entry ctx (memmoveUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv)
        (reserveMemmoveV4Spec dq srcBs)) := by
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

theorem fnSpecAt_reserveDelV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {ptr : BitVec 64} {req physAvail slotsAvail deleteStack : Nat}
    (hdel : AbiCallOk onExit entry ctx
      (freeBlockBudgetSpec heap block ptr req physAvail slotsAvail deleteStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 2 0 deleteStack .sysv)
        (reserveDelV4Spec heap block ptr req physAvail slotsAvail)) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_lcxxCc2_0 deleteStack)]
  refine abiCallOk_bupd_pre (s2 := freeBlockBudgetSpec heap block ptr req physAvail slotsAvail deleteStack)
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

theorem fnSpecAt_appendGrowV4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs srcBs : List (BitVec 8)} {growGuard : Nat → Prop} {growStack : Nat}
    (hgrow : AbiCallOk onExit entry ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack)) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 8 0 growStack .sysv)
        (appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard)) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_lcxxCc8_0 growStack)]
  refine abiCallOk_bupd_pre
    (s2 := libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack)
    (Nat.le_refl growStack) ?_ ?_ hgrow
  · intro rb
    change (⌜rb.x3.toNat = bs.length ∧ rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
      rb.x6.toNat = srcBs.length ∧
      bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
      22 < rb.x1.toNat + rb.x2.toNat ∧ rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
      growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
      (|==> LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat)) ∗
      ptsTo rb.x7 dq srcBs ∗ heapPre) ⊢
      |==> (⌜rb.x3.toNat = bs.length ∧ rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
        rb.x6.toNat = srcBs.length ∧
        bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
        22 < rb.x1.toNat + rb.x2.toNat ∧ rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
        growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
        LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat) ∗
        ptsTo rb.x7 dq srcBs ∗ heapPre)
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> LibcxxStringCapLeAt block rb.x0 bs (rb.x1.toNat + rb.x2.toNat)) ∗
      (⌜rb.x3.toNat = bs.length ∧ rb.x4.toNat + rb.x5.toNat ≤ bs.length ∧
        rb.x6.toNat = srcBs.length ∧
        bs.length - rb.x5.toNat + srcBs.length ≤ rb.x1.toNat + rb.x2.toNat ∧
        22 < rb.x1.toNat + rb.x2.toNat ∧ rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧
        growGuard (rb.x1.toNat + rb.x2.toNat)⌝ ∗
       ptsTo rb.x7 dq srcBs ∗ heapPre)) ?_
    exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
  · intro rb rb'; exact Entails.refl _

end -- public section

/-! ## 3. `basic_string<char>::reserve` Block Lemmas & `reserve_wpFnTerm` -/

/-- Shared Block 4 → Block 5 tail of `reserve`: stores the new Long header
    `(newCap ||| 1, bs.length, newPtr)` at `strPtr` and returns `[]`. -/
private theorem reserve_blk4_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr reqCapBv newPtr oldW0 oldW1 oldW2 : BitVec 64}
    {bs : List (BitVec 8)} {newCap phys' slots' physAvail slotsAvail : Nat}
    (hnewEven : newCap % 2 = 0) (hnewGe : 24 ≤ newCap) (hreqLe : reqCapBv.toNat + 1 ≤ newCap)
    (hlenLt : bs.length < newCap) (hptrNe : newPtr ≠ 0#64)
    (hptrVa : newPtr.toNat + newCap ≤ USER_VA_LIMIT)
    (hphys : physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys')
    (hslots : slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots')
    (hPost : (((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
        (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
          ⌜reqCapBv.toNat + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) ∗
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
        heap ph sl)) ⊢ post []) :
    (ptsToU64 strPtr .full oldW0 ∗
     ptsToU64 (strPtr + 8#64) .full oldW1 ∗
     ptsToU64 (strPtr + 16#64) .full oldW2 ∗
     ptsTo newPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
     block newPtr newCap ∗
     heap phys' slots') ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg reserve_l2 ab post tailPost onExit
      4 [.int .w64 strPtr, .int .w64 newPtr, .int .w64 (BitVec.ofNat 64 newCap ||| 1#64),
         .int .w64 (BitVec.ofNat 64 bs.length)] := by
  v4_enter_norm
  wp_erased_steps
  v4_term
  v4_enter_norm
  wp_erased_steps
  v4_term
  refine Entails.trans ?_ hPost
  have hLong : (ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full newPtr ∗
      ptsTo newPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
      block newPtr newCap) ⊢
      ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
       (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
         ⌜reqCapBv.toNat + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) := by
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ newCap)
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine pure_sepConj_intro_left hreqLe ?_
    unfold LibcxxStringLongAt
    exact pure_sepConj_intro_left ⟨hnewEven, hnewGe, hlenLt, hptrNe, hptrVa⟩ (by sep_perm)
  have hHeap : heap phys' slots' ⊢
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ sl⌝ ∗
        heap ph sl) := by
    refine Entails.trans ?_ (sepExists_intro _ phys')
    refine Entails.trans ?_ (sepExists_intro _ slots')
    exact pure_sepConj_intro_left ⟨hphys, hslots⟩ (Entails.refl _)
  refine Entails.trans (by dsimp only [ptsToU64, Val.encodeLE]; sep_perm : _ ⊢
    ((ptsToU64 strPtr .full (BitVec.ofNat 64 newCap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full newPtr ∗
      ptsTo newPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1)) (newCap - (bs.length + 1)) ∗
      block newPtr newCap) ∗
     heap phys' slots'))
    (sepConj_mono hLong hHeap)

/-- SSO growth path of `reserve` (`22 < reqCapBv.toNat`): Block 2 → Block 4 → Block 5. -/
private theorem reserve_sso_grow_blk2 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr reqCapBv : BitVec 64} {bs slack : List (BitVec 8)}
    {physAvail slotsAvail : Nat}
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length)
    (hreqGt : 22 < reqCapBv.toNat)
    (hmax : Pure.alignAllocSize reqCapBv.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ slotsAvail)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (reserveNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec .full (bs ++ [0#8])))
    (hPost : (((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
        (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
          ⌜reqCapBv.toNat + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) ∗
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ sl⌝ ∗
        heap ph sl)) ⊢ post []) :
    let w0 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0
    let w1 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 8
    let w2 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 16
    (ptsToU64 strPtr .full w0 ∗
     ptsToU64 (strPtr + 8#64) .full w1 ∗
     ptsToU64 (strPtr + 16#64) .full w2 ∗
     heap physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg reserve_l2 ab post tailPost onExit
      2 [.int .w64 reqCapBv, .int .w64 (0#64 ||| strPtr),
         .int .w64 (w0 &&& 18446744073709551614#64), .int .w64 w0] := by
  intro w0 w1 w2
  have hnewCap := Pure.alignAllocSize reqCapBv.toNat
  have hnewGt24 : 24 < Pure.alignAllocSize reqCapBv.toNat := Pure.alignAllocSize_gt_24 hreqGt
  have hnewEven : Pure.alignAllocSize reqCapBv.toNat % 2 = 0 := Pure.alignAllocSize_even _
  have hnewGeReq : reqCapBv.toNat + 1 ≤ Pure.alignAllocSize reqCapBv.toNat := Pure.alignAllocSize_ge _
  have hnewLt64 : Pure.alignAllocSize reqCapBv.toNat < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax; omega
  have hwords := ssoAll24_to_words (strPtr := strPtr) hlen hslack
  have hmaxEq : max (BitVec.ofNat 64 (Pure.alignAllocSize reqCapBv.toNat)).toNat 1 =
      Pure.alignAllocSize reqCapBv.toNat := by
    simp only [BitVec.toNat_ofNat]; omega
  -- Extract VA bound `(strPtr + 1).toNat + (bs.length + 1) ≤ 2^64` from `ptsTo (strPtr + 1) (bs ++ [0#8])`
  have hBsNulSplit :
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
      (ptsTo (strPtr + 1#64) .full (bs ++ [0#8]) ∗
       ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) := by
    unfold ptsToU8
    rw [ptsTo_append (by simp; omega)]
    rw [show (strPtr + 1#64) + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) from by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_assoc, Nat.add_comm]]
    sep_perm
  have hbsNulNe : bs ++ [0#8] ≠ [] := by simp
  refine Entails.trans (assert_pure_left (φ := (strPtr + 1#64).toNat + (bs ++ [0#8]).length ≤ USER_VA_LIMIT) (by
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
       heap physAvail slotsAvail)) ?_
    rw [← hwords, hBsNulSplit]
    refine Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hbsNulNe)))) ?_
  refine pure_sepConj_elim_left fun hStrVa0 => ?_
  have hStrVa : (strPtr + 1#64).toNat + (bs.length + 1) ≤ 2 ^ 64 := by
    simp only [List.length_append, List.length_singleton] at hStrVa0
    unfold USER_VA_LIMIT at hStrVa0; omega
  rw [BitVec.zero_or]
  have hAlign := alignAllocSize_bv64 hmax
  have hw0Bit : w0 &&& 1#64 = 0#64 := ssoAll24_w0_bit0 hlen hslack
  have hw0Len : (w0 >>> 1) &&& 127#64 = BitVec.ofNat 64 bs.length :=
    ssoAll24_w0_len hlen hslack
  v4_enter_norm
  wp_erased_steps
  -- Call `_Znwm(newCap)`
  wp_erased_call hCallNew with
    (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2)
  · dsimp only [reserveNewV4Spec]
    simp only [hAlign, hmaxEq]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys, hslots⟩ (Entails.refl _)))
  · intro rets
    refine reserveNewV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun newPtr => ?_
    simp only [hAlign, hmaxEq]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + Pure.alignAllocSize reqCapBv.toNat ≤ USER_VA_LIMIT ∧
        newPtr.toNat + Pure.alignAllocSize reqCapBv.toNat ≤ 2 ^ 64⌝ ∗
       ptsToUninit newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
       block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
       heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
         (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)) ∗
       ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2))
      (pure_sepConj_elim_left fun ⟨hptrNe, _, hptrVa, hptr64⟩ => ?_)
    wp_erased_steps
    have hNewU : ptsToUninit newPtr (Pure.alignAllocSize reqCapBv.toNat) =
        (ptsToUninit newPtr (bs.length + 1) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
           (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1))) := by
      have hsum : Pure.alignAllocSize reqCapBv.toNat =
          (bs.length + 1) + (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) := by omega
      have hadd := ptsToUninit_add (addr := newPtr) (m := bs.length + 1)
        (n := Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) (by omega)
      simpa only [← hsum] using hadd
    rw [hNewU]
    have hlenAdd1 : (BitVec.ofNat 64 bs.length + 1#64).toNat = bs.length + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Call `memmove(newPtr, strPtr + 1, bs.length + 1)`
    wp_erased_call hCallMem with
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
          (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
        block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))
    · dsimp only [reserveMemmoveV4Spec]
      simp only [W.bits, hw0Bit, hw0Len, show (0#64 == 0#64) = true from rfl,
        show (0#64 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hlenAdd1]
      refine Entails.trans (Q :=
          (ptsToUninit newPtr (bs.length + 1) ∗ ptsTo (strPtr + 1#64) .full (bs ++ [0#8])) ∗
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
             (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
           block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))) (by
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
           ptsToUninit newPtr (bs.length + 1) ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
             (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
           block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))) ?_
        rw [← hwords, hBsNulSplit]; sep_perm) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by simp, by omega, hStrVa⟩
        (sepConj_mono (bupd_intro _) (Entails.refl _)))
    · intro rets2
      refine reserveMemmoveV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun _rv => ?_
      simp only [BitVec.zero_or, hw0Bit, show (0#64 != 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      v4_term
      simp only [hw0Bit, hw0Len, show (0#64 == 0#64) = true from rfl,
        ↓reduceIte]
      refine Entails.trans (Q :=
          ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
          ptsToU64 (strPtr + 16#64) .full w2 ∗ ptsTo newPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
            (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
          block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat))) (by
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜_rv = newPtr⌝ ∗
           ((ptsTo (strPtr + 1#64) .full (bs ++ [0#8]) ∗
             ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
            ptsTo newPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
              (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
            block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
            heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat))))) ?_
        refine pure_sepConj_elim_left fun _ => ?_
        rw [← hBsNulSplit, hwords]; sep_perm) ?_
      exact reserve_blk4_ok hnewEven (by omega) hnewGeReq (by omega) hptrNe hptrVa
        (Nat.le_refl _) (Nat.le_refl _) hPost

/-- Long growth path of `reserve` (`cap - 1 < reqCapBv.toNat`): Block 2 → Block 3 → Block 4 → Block 5. -/
private theorem reserve_long_grow_blk2 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {strPtr reqCapBv dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {cap physAvail slotsAvail : Nat}
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hlenLt : bs.length < cap)
    (hptrNeOld : dataPtr ≠ 0#64) (hptrVaOld : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hreqGt : cap - 1 < reqCapBv.toNat)
    (hmax : Pure.alignAllocSize reqCapBv.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hphys : Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ physAvail)
    (hslots : Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ slotsAvail)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (reserveNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec .full (bs ++ [0#8])))
    (hCallDel : arm64V4Arch.hasCall envCtx 2 3
      (reserveDelV4Spec heap block dataPtr cap
        (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
        (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat))))
    (hPost : (((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
        (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
          ⌜reqCapBv.toNat + 1 ≤ c⌝ ∗ LibcxxStringLongAt block strPtr bs c p)) ∗
      (∃ₛ ph sl : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ ph ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ sl⌝ ∗
        heap ph sl)) ⊢ post []) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap ∗
     heap physAvail slotsAvail) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg reserve_l2 ab post tailPost onExit
      2 [.int .w64 reqCapBv, .int .w64 (0#64 ||| strPtr),
         .int .w64 ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64),
         .int .w64 (BitVec.ofNat 64 cap ||| 1#64)] := by
  have hnewGt24 : 24 < Pure.alignAllocSize reqCapBv.toNat :=
    Pure.alignAllocSize_gt_24 (by unfold Pure.SSO_MAX_LEN; omega)
  have hnewEven : Pure.alignAllocSize reqCapBv.toNat % 2 = 0 := Pure.alignAllocSize_even _
  have hnewGeReq : reqCapBv.toNat + 1 ≤ Pure.alignAllocSize reqCapBv.toNat := Pure.alignAllocSize_ge _
  have hnewLt64 : Pure.alignAllocSize reqCapBv.toNat < 2 ^ 64 := by
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax; omega
  have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVaOld; omega
  have hmaxEq : max (BitVec.ofNat 64 (Pure.alignAllocSize reqCapBv.toNat)).toNat 1 =
      Pure.alignAllocSize reqCapBv.toNat := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.zero_or, long_w0_and_mask heven]
  have hAlign := alignAllocSize_bv64 hmax
  have hw0Bit : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := long_w0_bit0_u64
  v4_enter_norm
  wp_erased_steps
  -- Call `_Znwm(newCap)`
  wp_erased_call hCallNew with
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full (bs ++ [0#8]) ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap)
  · dsimp only [reserveNewV4Spec]
    simp only [hAlign, hmaxEq]
    refine Entails.trans (by sep_perm)
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hmax, hphys, hslots⟩ (Entails.refl _)))
  · intro rets
    refine reserveNewV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun newPtr => ?_
    simp only [hAlign, hmaxEq]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + Pure.alignAllocSize reqCapBv.toNat ≤ USER_VA_LIMIT ∧
        newPtr.toNat + Pure.alignAllocSize reqCapBv.toNat ≤ 2 ^ 64⌝ ∗
       ptsToUninit newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
       block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
       heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
         (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)) ∗
       ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap))
      (pure_sepConj_elim_left fun ⟨hptrNeNew, _, hptrVaNew, hptr64New⟩ => ?_)
    wp_erased_steps
    have hNewU : ptsToUninit newPtr (Pure.alignAllocSize reqCapBv.toNat) =
        (ptsToUninit newPtr (bs.length + 1) ∗
         ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
           (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1))) := by
      have hsum : Pure.alignAllocSize reqCapBv.toNat =
          (bs.length + 1) + (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) := by omega
      have hadd := ptsToUninit_add (addr := newPtr) (m := bs.length + 1)
        (n := Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) (by omega)
      simpa only [← hsum] using hadd
    rw [hNewU]
    have hlenAdd1 : (BitVec.ofNat 64 bs.length + 1#64).toNat = bs.length + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- Call `memmove(newPtr, dataPtr, bs.length + 1)`
    wp_erased_call hCallMem with
      (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
        block dataPtr cap ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
          (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
        block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
        heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))
    · dsimp only [reserveMemmoveV4Spec]
      simp only [W.bits, hw0Bit, show (1#64 == 0#64) = false from rfl,
        show (1#64 != 0#64) = true from rfl, Bool.false_eq_true, ↓reduceIte, hlenAdd1]
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        ((ptsToUninit newPtr (bs.length + 1) ∗ ptsTo dataPtr .full (bs ++ [0#8])) ∗
         (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
            (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
          block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
          heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))))
        (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp, by omega, by unfold USER_VA_LIMIT at hptrVaOld; omega⟩
          (sepConj_mono (bupd_intro _) (Entails.refl _))))
    · intro rets2
      refine reserveMemmoveV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun _rv => ?_
      simp only [BitVec.zero_or, hw0Bit, show (1#64 != 0#64) = true from rfl, ↓reduceIte]
      wp_erased_steps
      v4_term
      simp only [hw0Bit, show (1#64 == 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      -- Block 3: call `_ZdlPvm(dataPtr, cap)`
      v4_enter_norm
      wp_erased_steps
      have hOldFree :
          (ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
          |==> ptsToUninit dataPtr cap := by
        have h1 : ptsTo dataPtr .full (bs ++ [0#8]) ⊢ |==> ptsToUninit dataPtr (bs.length + 1) := by
          have h := ptsTo_uninit_of_full dataPtr (bs ++ [0#8])
          simpa only [List.length_append, List.length_singleton] using h
        refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hsum : cap = (bs.length + 1) + (cap - (bs.length + 1)) := by omega
        have hadd := ptsToUninit_add (addr := dataPtr) (m := bs.length + 1)
          (n := cap - (bs.length + 1)) (by omega)
        rw [← hsum] at hadd
        rw [hadd]; exact Entails.refl _
      wp_erased_call hCallDel with
        (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo newPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
            (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
          block newPtr (Pure.alignAllocSize reqCapBv.toNat))
      · dsimp only [reserveDelV4Spec]
        simp only [BitVec.zero_or]
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜_rv = newPtr⌝ ∗
           ((ptsTo dataPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ∗
            block dataPtr cap ∗
            heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)) ∗
            (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
             ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (strPtr + 16#64) .full dataPtr ∗
             ptsTo newPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
               (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
             block newPtr (Pure.alignAllocSize reqCapBv.toNat))))) ?_
        refine pure_sepConj_elim_left fun _ => ?_
        refine Entails.trans (sepConj_mono hOldFree (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (((|==> ptsToUninit dataPtr cap) ∗ block dataPtr cap ∗
            heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat))) ∗
           (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo newPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
              (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
            block newPtr (Pure.alignAllocSize reqCapBv.toNat))))
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hptrNeOld⟩ (Entails.refl _)))
      · intro rets3
        refine reserveDelV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) ?_
        wp_erased_steps
        v4_term
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo newPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (newPtr + BitVec.ofNat 64 (bs.length + 1))
             (Pure.alignAllocSize reqCapBv.toNat - (bs.length + 1)) ∗
           block newPtr (Pure.alignAllocSize reqCapBv.toNat) ∗
           heap (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) +
              Mallocng.Pure.freePhysRefund cap)
             (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat))))
          (reserve_blk4_ok hnewEven (by omega) hnewGeReq (by omega) hptrNeNew hptrVaNew
            (Nat.le_add_right _ _) (Nat.le_refl _) hPost)

public section

/-- V4 `wpFnTerm` proof for `std::__1::basic_string<char>::reserve(size_t)` matching
    `libcxxStringReserveSpec`. -/
theorem reserve_wpFnTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    (strPtr reqCapBv : BitVec 64)
    (hCallNew : arm64V4Arch.hasCall envCtx 0 1 (reserveNewV4Spec heap block physAvail slotsAvail))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec .full (bs ++ [0#8])))
    (hCallDel : ∀ (ptr : BitVec 64) (cap : Nat),
      arm64V4Arch.hasCall envCtx 2 3
        (reserveDelV4Spec heap block ptr cap
          (physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat)))) :
    (let newCap := Pure.alignAllocSize reqCapBv.toNat
     ⌜newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
       Mallocng.Pure.mallocPhysCost newCap ≤ physAvail ∧
       Mallocng.Pure.mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
     ReserveStringMatAt block strPtr bs ∗
     heap physAvail slotsAvail) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg reserve_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        let newCap := Pure.alignAllocSize reqCapBv.toNat
        ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
          heap phys' slots')))
      (fun rets => |==> (⌜rets = []⌝ ∗
        let newCap := Pure.alignAllocSize reqCapBv.toNat
        ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - Mallocng.Pure.mallocPhysCost newCap ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost newCap ≤ slots'⌝ ∗
          heap phys' slots')))
      onExit [.int .w64 strPtr, .int .w64 reqCapBv] := by
  dsimp only
  refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
  have hreqBound : reqCapBv.toNat < 2 ^ 48 := by
    have hge := Pure.alignAllocSize_ge reqCapBv.toNat
    unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax; omega
  have hovfF : evalOvfPred .addU .w64 reqCapBv 9#64 = false := by
    simp only [evalOvfPred, W.bits, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
  have hPost : (((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
      (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
        ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
      (∃ₛ phys' slots' : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ phys' ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ slots'⌝ ∗
        heap phys' slots')) ⊢
      |==> (⌜([] : List Val) = []⌝ ∗
        ((⌜reqCapBv.toNat ≤ 22⌝ ∗ LibcxxStringSsoAt strPtr bs) ∨ₛ
         (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
           ⌜reqCapBv.toNat + 1 ≤ cap⌝ ∗ LibcxxStringLongAt block strPtr bs cap dataPtr)) ∗
        (∃ₛ phys' slots' : Nat,
          ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ phys' ∧
            slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ slots'⌝ ∗
          heap phys' slots')) :=
    Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)
  have hHeapNoAlloc : heap physAvail slotsAvail ⊢
      (∃ₛ phys' slots' : Nat,
        ⌜physAvail - Mallocng.Pure.mallocPhysCost (Pure.alignAllocSize reqCapBv.toNat) ≤ phys' ∧
          slotsAvail - Mallocng.Pure.mallocSlotsCost (Pure.alignAllocSize reqCapBv.toNat) ≤ slots'⌝ ∗
        heap phys' slots') := by
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (Entails.refl _)
  -- Step Block 0 (`ovf .addU reqCapBv 9#64` = false → Block 1, auto-pruned via `hovfF`)
  v4_enter_norm
  wp_erased_steps
  v4_term
  refine libcxxStringMatAt_cases_sep ?_ ?_
  · -- SSO case
    unfold ReserveStringSsoMatAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack => ?_
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hslack => ?_
    have hwords := ssoAll24_to_words (strPtr := strPtr) hlen hslack
    let w0 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0
    let w1 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 8
    let w2 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 16
    refine Entails.trans (Q :=
        ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
        ptsToU64 (strPtr + 16#64) .full w2 ∗ heap physAvail slotsAvail) (by
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
         heap physAvail slotsAvail)) ?_
      rw [hwords]; sep_perm) ?_
    v4_enter_norm
    v4_steps_u8
    v4_term
    have hw0Ext : w0.extractLsb' 0 8 = BitVec.ofNat 8 (bs.length * 2) :=
      ssoAll24_w0_extract0 hlen hslack
    have hfitsEq :
        BitVec.ule reqCapBv
          (if ((w0.extractLsb' 0 8).zeroExtend 32 &&& 1#32 == 0#32) = true then
             BitVec.zeroExtend W.w64.bits 22#32
           else (w0 &&& 18446744073709551614#64) - 1#64) =
        decide (reqCapBv.toNat ≤ 22) := by
      rw [hw0Ext]
      simp only [sso_tag_bit0_u32 hlen, beq_self_eq_true, ↓reduceIte, W.bits,
        show BitVec.zeroExtend 64 22#32 = 22#64 from rfl, BitVec.ule, BitVec.toNat_ofNat]
    wp_erased_split hleB
    · -- SSO no-op (`reqCapBv.toNat ≤ 22`) → Block 5
      rw [hfitsEq] at hleB
      have hreqLe : reqCapBv.toNat ≤ 22 := of_decide_eq_true hleB
      v4_enter_norm
      wp_erased_steps
      v4_term
      have hUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
          |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
        simpa only [hslack] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 2)) slack
      refine Entails.trans (Q :=
          (|==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
          (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (strPtr + 1#64) .full bs ∗
           ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           heap physAvail slotsAvail)) (by
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
           heap physAvail slotsAvail)) ?_
        rw [← hwords]
        refine Entails.trans (by sep_perm) (sepConj_mono hUninit (Entails.refl _))) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      refine pure_sepConj_intro_left trivial ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
         heap physAvail slotsAvail)) ?_
      refine sepConj_mono ?_ hHeapNoAlloc
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left hreqLe ?_
      unfold LibcxxStringSsoAt
      exact pure_sepConj_intro_left hlen (Entails.refl _)
    · -- SSO growth (`22 < reqCapBv.toNat`) → Block 2
      rw [hfitsEq] at hleB
      have hreqGt : 22 < reqCapBv.toNat := by
        have := of_decide_eq_false hleB; omega
      exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
        (reserve_sso_grow_blk2 hlen hslack hreqGt hmax hphys hslots hCallNew hCallMem hPost)
  · -- Long case
    intro cap dataPtr
    unfold LibcxxStringLongAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ => ?_
    have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
    simp only [sepConj_assoc]
    v4_enter_norm
    v4_steps_u8
    v4_term
    have hsub : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfitsEq :
        BitVec.ule reqCapBv
          (if (((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 32 &&& 1#32 == 0#32) = true then
             BitVec.zeroExtend W.w64.bits 22#32
           else ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64) =
        decide (reqCapBv.toNat ≤ cap - 1) := by
      simp only [long_byte0_bit0_u32, show (1#32 == 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, long_w0_and_mask heven, hsub, BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cap - 1 < 2 ^ 64)]
    wp_erased_split hleB
    · -- Long no-op (`reqCapBv.toNat ≤ cap - 1`) → Block 5
      rw [hfitsEq] at hleB
      have hreqLe : reqCapBv.toNat ≤ cap - 1 := of_decide_eq_true hleB
      v4_enter_norm
      wp_erased_steps
      v4_term
      refine Entails.trans ?_ (bupd_intro _)
      refine pure_sepConj_intro_left trivial ?_
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap) ∗
         heap physAvail slotsAvail)) ?_
      refine sepConj_mono ?_ hHeapNoAlloc
      refine Entails.trans ?_ (sepOr_intro_right _ _)
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ dataPtr)
      refine pure_sepConj_intro_left (by omega) ?_
      exact pure_sepConj_intro_left ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ (Entails.refl _)
    · -- Long growth (`cap - 1 < reqCapBv.toNat`) → Block 2
      rw [hfitsEq] at hleB
      have hreqGt : cap - 1 < reqCapBv.toNat := by
        have := of_decide_eq_false hleB; omega
      exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
        (reserve_long_grow_blk2 heven hcap24 hlenLt hptrNe hptrVa hreqGt
          hmax hphys hslots hCallNew hCallMem (hCallDel dataPtr cap) hPost)

end -- public section

/-! ## 4. `basic_string<char>::append(const char*, size_t)` Block Lemmas & `append_wpFnTerm` -/

/-- Shared Block 7 return helper for `append`: returns `[.int .w64 strPtr]`. -/
private theorem append_blk7_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp} {strPtr : BitVec 64} {P : SepProp}
    (hPost : P ⊢ post [.int .w64 strPtr]) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg append_l2 ab post tailPost onExit
      7 [.int .w64 strPtr] := by
  v4_enter_norm
  wp_erased_steps
  v4_term
  simp only [BitVec.zero_or]
  exact hPost

/-- Shared Block 1 → Block 7 growth path for `append`: delegates to `__grow_by_and_replace`. -/
private theorem append_grow_blk1 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {strPtr srcPtr nBv : BitVec 64} {bs srcBs : List (BitVec 8)}
    {growGuard : Nat → Prop} {usableCap : Nat} {Pstr : SepProp}
    (hn : nBv.toNat = srcBs.length)
    (husableGe : 22 ≤ usableCap) (hlenLe : bs.length ≤ usableCap)
    (hneedGt : usableCap < bs.length + srcBs.length)
    (hsumLt64 : bs.length + srcBs.length < 2 ^ 64)
    (hguard : growGuard (bs.length + srcBs.length))
    (hPstr : Pstr ⊢ |==> LibcxxStringCapLeAt block strPtr bs (bs.length + srcBs.length))
    (hCallGrow : arm64V4Arch.hasCall envCtx 0 1
      (appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard))
    (hPost : (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost) ⊢
      post [.int .w64 strPtr]) :
    (Pstr ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg append_l2 ab post tailPost onExit
      1 [.int .w64 srcPtr, .int .w64 strPtr, .int .w64 nBv,
         .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 (BitVec.ofNat 64 usableCap)] := by
  v4_enter_norm
  wp_erased_steps
  have hdelta : (nBv - BitVec.ofNat 64 usableCap + BitVec.ofNat 64 bs.length).toNat =
      bs.length + srcBs.length - usableCap := by
    have heq : nBv - BitVec.ofNat 64 usableCap + BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (bs.length + srcBs.length - usableCap) := by
      apply BitVec.eq_of_toNat_eq
      have hnb : nBv = BitVec.ofNat 64 srcBs.length := by
        apply BitVec.eq_of_toNat_eq
        rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hnb]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have h1 : usableCap < 2 ^ 64 := by omega
      have h2 : bs.length < 2 ^ 64 := by omega
      have h3 : srcBs.length < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
        Nat.mod_eq_of_lt (by omega : bs.length + srcBs.length - usableCap < 2 ^ 64)]
      by_cases hle : usableCap ≤ srcBs.length
      · have hmod1 : (2 ^ 64 - usableCap + srcBs.length) % 2 ^ 64 = srcBs.length - usableCap := by
          rw [show 2 ^ 64 - usableCap + srcBs.length = (srcBs.length - usableCap) + 2 ^ 64 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, Nat.mod_eq_of_lt (by omega)]; omega
      · have hmod1 : (2 ^ 64 - usableCap + srcBs.length) % 2 ^ 64 = 2 ^ 64 - usableCap + srcBs.length :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod1, show 2 ^ 64 - usableCap + srcBs.length + bs.length =
            (bs.length + srcBs.length - usableCap) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [heq]; simp only [BitVec.toNat_ofNat]; omega
  have husableToNat : (BitVec.ofNat 64 usableCap).toNat = usableCap := by
    simp only [BitVec.toNat_ofNat]; omega
  have hlenToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    simp only [BitVec.toNat_ofNat]; omega
  have hreqEq : (BitVec.ofNat 64 usableCap).toNat +
      (nBv - BitVec.ofNat 64 usableCap + BitVec.ofNat 64 bs.length).toNat =
      bs.length + srcBs.length := by
    rw [husableToNat, hdelta]; omega
  wp_erased_call hCallGrow with emp
  · dsimp only [appendGrowV4Spec]
    simp only [BitVec.zero_or, hreqEq, hlenToNat, hn, show (0#64 : BitVec 64).toNat = 0 from rfl]
    refine Entails.trans (by sep_perm : _ ⊢ ((Pstr ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ∗ emp)) ?_
    refine sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨trivial, by omega, trivial, by omega, by omega, hsumLt64, hguard⟩
      (sepConj_mono hPstr (Entails.refl _)))
  · intro rets
    refine appendGrowV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) ?_
    simp only [BitVec.zero_or, hlenToNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
      Nat.add_zero, List.take_length, List.drop_length, List.append_nil]
    wp_erased_steps
    v4_term
    exact append_blk7_ok (Entails.trans (by sep_perm) hPost)

/-- SSO in-place path of `append` (`bs.length + srcBs.length ≤ 22`, `srcBs ≠ []`):
    Block 3 → Block 4 → Block 6 → Block 7. -/
private theorem append_sso_inplace_blk3 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {strPtr srcPtr nBv : BitVec 64} {bs slack srcBs : List (BitVec 8)}
    (hn : nBv.toNat = srcBs.length) (hsrcNe : srcBs ≠ [])
    (hlen : bs.length ≤ 22) (hslack : slack.length = 22 - bs.length)
    (hfit : bs.length + srcBs.length ≤ 22)
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec dq srcBs))
    (hheap : heapPre ⊢ heapPost)
    (hPostBupd : (|==> (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost)) ⊢
      post [.int .w64 strPtr]) :
    let w0 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0
    let w1 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 8
    let w2 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 16
    (ptsToU64 strPtr .full w0 ∗
     ptsToU64 (strPtr + 8#64) .full w1 ∗
     ptsToU64 (strPtr + 16#64) .full w2 ∗
     ptsTo srcPtr dq srcBs ∗
     heapPre) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg append_l2 ab post tailPost onExit
      3 [.int .w64 srcPtr, .int .w64 w0, .int .w64 strPtr,
         .int .w64 nBv, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  intro w0 w1 w2
  have hwords := ssoAll24_to_words (strPtr := strPtr) hlen hslack
  have hsrcPos : 0 < srcBs.length := List.length_pos_iff.mpr hsrcNe
  -- Extract VA bounds from `ptsTo srcPtr dq srcBs` and `ptsToU64 strPtr .full w0` (via `ssoAll24`)
  refine Entails.trans (assert_pure_left (φ := srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) (by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo srcPtr dq srcBs ∗
       ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
       ptsToU64 (strPtr + 16#64) .full w2 ∗ heapPre))
      (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hsrcNe)))) ?_
  refine pure_sepConj_elim_left fun hSrcVa0 => ?_
  have hSrcVa : srcPtr.toNat + srcBs.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hSrcVa0; omega
  -- Split `tailBytes = [0#8] ++ slack` into:
  -- `dstBytes` (length `srcBs.length`), `nulOld` (length 1), `remSlack` (length `22 - (bs.length + srcBs.length)`)
  let tailBytes : List (BitVec 8) := [0#8] ++ slack
  have htailLen : tailBytes.length = 23 - bs.length := by dsimp [tailBytes]; simp [hslack]; omega
  let dstBytes := tailBytes.take srcBs.length
  let afterDst := tailBytes.drop srcBs.length
  let nulOld := afterDst.take 1
  let remSlack := afterDst.drop 1
  have hdstLen : dstBytes.length = srcBs.length := by dsimp [dstBytes]; simp [htailLen]; omega
  have hnulLen : nulOld.length = 1 := by dsimp [nulOld, afterDst]; simp [htailLen]; omega
  have hremLen : remSlack.length = 22 - (bs.length + srcBs.length) := by
    dsimp [remSlack, afterDst]; simp [htailLen]; omega
  have hdstNe : dstBytes ≠ [] := by intro h; simp [h] at hdstLen; omega
  have hSsoSplit :
      (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) =
      (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack) := by
    rw [← hwords]
    have h1 : (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full tailBytes := by
      unfold ptsToU8
      symm
      change ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full ([0#8] ++ slack) = _
      rw [ptsTo_append (by simp [hslack]; omega)]
      simp only [List.length_singleton, bv64_add_ofNat_assoc]
    have h2 : tailBytes = dstBytes ++ (nulOld ++ remSlack) := by
      dsimp [dstBytes, nulOld, remSlack, afterDst]
      rw [List.take_append_drop, List.take_append_drop]
    have h3 : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full tailBytes =
        (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ∗
         ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
         ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack) := by
      have h3' : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full (dstBytes ++ (nulOld ++ remSlack)) =
          (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ∗
           ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
           ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack) := by
        rw [ptsTo_append (by rw [hdstLen, List.length_append, hnulLen, hremLen]; omega)]
        rw [hdstLen, bv64_add_ofNat_assoc, show bs.length + 1 + srcBs.length = bs.length + srcBs.length + 1 by omega]
        rw [ptsTo_append (by rw [hnulLen, hremLen]; omega)]
        rw [hnulLen, bv64_add_ofNat_assoc, show bs.length + srcBs.length + 1 + 1 = bs.length + srcBs.length + 2 by omega]
      simpa only [← h2] using h3'
    rw [show (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (strPtr + 1#64) .full bs ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) =
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗ ptsTo (strPtr + 1#64) .full bs ∗
         (ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack)) by sep_perm]
    rw [h1, h3]
  refine Entails.trans (assert_pure_left
    (φ := (strPtr + BitVec.ofNat 64 (bs.length + 1)).toNat + dstBytes.length ≤ USER_VA_LIMIT) (by
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
       ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    rw [hSsoSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ∗
       ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (strPtr + 1#64) .full bs ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
       ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
       ptsTo srcPtr dq srcBs ∗ heapPre))
      (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hdstNe)))) ?_
  refine pure_sepConj_elim_left fun hDstVa0 => ?_
  have hDstVa : (strPtr + BitVec.ofNat 64 (bs.length + 1)).toNat + srcBs.length ≤ 2 ^ 64 := by
    rw [hdstLen] at hDstVa0; unfold USER_VA_LIMIT at hDstVa0; omega
  -- Enter Block 3
  v4_enter_norm
  wp_erased_steps
  have hw0Bit : w0 &&& 1#64 = 0#64 := ssoAll24_w0_bit0 hlen hslack
  have hdstAddr : strPtr + 1#64 + BitVec.ofNat 64 bs.length =
      strPtr + BitVec.ofNat 64 (bs.length + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_assoc, Nat.add_comm]
  -- Call `memmove(strPtr + 1 + bs.length, srcPtr, nBv)`
  wp_erased_call hCallMem with
    (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      ptsTo (strPtr + 1#64) .full bs ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
      ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
      heapPre)
  · dsimp only [reserveMemmoveV4Spec]
    simp only [BitVec.zero_or, hw0Bit, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hdstAddr, hn]
    have hUninitDst : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 1)) srcBs.length := by
      simpa only [hdstLen] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 1)) dstBytes
    refine Entails.trans (Q :=
        (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full dstBytes ∗ ptsTo srcPtr dq srcBs) ∗
        (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (strPtr + 1#64) .full bs ∗
         ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
         ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
         heapPre)) (by
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
         ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
      rw [hSsoSplit]; sep_perm) ?_
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hDstVa, hSrcVa⟩
      (sepConj_mono hUninitDst (Entails.refl _)))
  · intro rets
    refine reserveMemmoveV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun _rv => ?_
    simp only [BitVec.zero_or, hw0Bit, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hdstAddr]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜_rv = strPtr + BitVec.ofNat 64 (bs.length + 1)⌝ ∗
       (ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
        ptsTo (strPtr + 1#64) .full bs ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full srcBs ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full nulOld ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
        ptsTo srcPtr dq srcBs ∗ heapPre))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    -- Load tag byte at `[strPtr]` and step to condBr
    wp_erased_steps
    v4_term
    have hnewLen : BitVec.ofNat 64 bs.length + nBv = BitVec.ofNat 64 (bs.length + srcBs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hn]; omega
    simp only [sso_tag_bit0_u64 hlen, show (0#64 != 0#64) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, hnewLen]
    -- Block 4: store new SSO tag byte at `[strPtr]`
    v4_enter_norm
    wp_erased_steps
    v4_term
    -- Block 6: store trailing NUL at `[strPtr + 1 + (bs.length + srcBs.length)]`
    have hnulAddr : strPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) =
        strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1) := by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_assoc, Nat.add_comm]
    have hnulLen1 : nulOld.length = 1 := hnulLen
    rcases List.length_eq_one_iff.mp hnulLen1 with ⟨bNul, hnulEq⟩
    rw [hnulEq, ← hnulAddr]
    v4_enter_norm
    wp_erased_steps
    v4_term
    refine append_blk7_ok ?_
    refine Entails.trans ?_ hPostBupd
    have hJoin : (ptsTo (strPtr + 1#64) .full bs ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full srcBs) =
        ptsTo (strPtr + 1#64) .full (bs ++ srcBs) := by
      rw [ptsTo_append (by simp; omega),
        show (strPtr + 1#64) + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) from by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_assoc, Nat.add_comm]]
    have hRemU : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ⊢
        |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2))
          (22 - (bs.length + srcBs.length)) := by
      simpa only [hremLen] using
        ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) remSlack
    have htag := sso_newLen_tag_bv hfit
    simp only [W.bits, show BitVec.truncate 8 0#64 = 0#8 from rfl]
    rw [htag, hnulAddr]
    refine Entails.trans (by dsimp only [ptsToU8, Val.encodeLE]; sep_perm : _ ⊢
      (ptsTo (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
       ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
       (ptsTo (strPtr + 1#64) .full bs ∗
        ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full srcBs) ∗
       ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full 0#8 ∗
       ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    rw [hJoin]
    refine Entails.trans (sepConj_mono hRemU (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ((ptsToU8 strPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
        ptsTo (strPtr + 1#64) .full (bs ++ srcBs) ∗
        ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1)) .full 0#8 ∗
        ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2))
          (22 - (bs.length + srcBs.length))) ∗
       ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    refine sepConj_mono ?_ (sepConj_mono (Entails.refl _) hheap)
    refine Entails.trans ?_ (libcxxStringAt_of_sso block strPtr (bs ++ srcBs))
    unfold LibcxxStringSsoAt
    simp only [List.length_append]
    exact pure_sepConj_intro_left hfit (Entails.refl _)

/-- Long in-place path of `append` (`bs.length + srcBs.length ≤ cap - 1`, `srcBs ≠ []`):
    Block 3 → Block 5 → Block 6 → Block 7. -/
private theorem append_long_inplace_blk3 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {strPtr srcPtr nBv dataPtr : BitVec 64} {bs srcBs : List (BitVec 8)}
    {cap : Nat}
    (hn : nBv.toNat = srcBs.length) (hsrcNe : srcBs ≠ [])
    (heven : cap % 2 = 0) (hcap24 : 24 ≤ cap) (hlenLt : bs.length < cap)
    (hptrNe : dataPtr ≠ 0#64) (hptrVa : dataPtr.toNat + cap ≤ USER_VA_LIMIT)
    (hfit : bs.length + srcBs.length ≤ cap - 1)
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec dq srcBs))
    (hheap : heapPre ⊢ heapPost)
    (hPost : (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost) ⊢
      post [.int .w64 strPtr]) :
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
     ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (strPtr + 16#64) .full dataPtr ∗
     ptsTo dataPtr .full (bs ++ [0#8]) ∗
     ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
     block dataPtr cap ∗
     ptsTo srcPtr dq srcBs ∗
     heapPre) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg append_l2 ab post tailPost onExit
      3 [.int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 cap ||| 1#64), .int .w64 strPtr,
         .int .w64 nBv, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  have hsrcPos : 0 < srcBs.length := List.length_pos_iff.mpr hsrcNe
  have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
  refine Entails.trans (assert_pure_left (φ := srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) (by
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo srcPtr dq srcBs ∗
       ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
       ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (strPtr + 16#64) .full dataPtr ∗
       ptsTo dataPtr .full (bs ++ [0#8]) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
       block dataPtr cap ∗ heapPre))
      (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hsrcNe)))) ?_
  refine pure_sepConj_elim_left fun hSrcVa0 => ?_
  have hSrcVa : srcPtr.toNat + srcBs.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hSrcVa0; omega
  have hDstVa : (dataPtr + BitVec.ofNat 64 bs.length).toNat + srcBs.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hptrVa
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- Enter Block 3
  v4_enter_norm
  wp_erased_steps
  have hw0Bit : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := long_w0_bit0_u64
  -- Split `ptsTo dataPtr (bs ++ [0#8])` and `ptsToUninit (dataPtr + bs.length + 1) (cap - (bs.length + 1))`
  have hDataSplit : ptsTo dataPtr .full (bs ++ [0#8]) =
      (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8]) :=
    ptsTo_append (by simp; omega)
  have hUninitSplit :
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) =
      (ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
         (cap - (bs.length + srcBs.length + 1))) := by
    have hsum1 : cap - (bs.length + 1) =
        (srcBs.length - 1) + (1 + (cap - (bs.length + srcBs.length + 1))) := by omega
    rw [hsum1, ptsToUninit_add (by omega), bv64_add_ofNat_assoc,
      show bs.length + 1 + (srcBs.length - 1) = bs.length + srcBs.length by omega,
      ptsToUninit_add (by omega), bv64_add_ofNat_assoc]
  rw [hDataSplit, hUninitSplit]
  have hDstUninit :
      (ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
       ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)) ⊢
      |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) srcBs.length := by
    have h1 : ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ⊢
        |==> ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 :=
      ptsTo_uninit_of_full _ [0#8]
    refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hsum : srcBs.length = 1 + (srcBs.length - 1) := by omega
    have hadd := ptsToUninit_add (addr := dataPtr + BitVec.ofNat 64 bs.length)
      (m := 1) (n := srcBs.length - 1) (by omega)
    rw [← hsum, bv64_add_ofNat_assoc] at hadd
    rw [hadd]; exact Entails.refl _
  -- Call `memmove(dataPtr + bs.length, srcPtr, nBv)`
  wp_erased_call hCallMem with
    (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      ptsTo dataPtr .full bs ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
        (cap - (bs.length + srcBs.length + 1)) ∗
      block dataPtr cap ∗ heapPre)
  · dsimp only [reserveMemmoveV4Spec]
    simp only [BitVec.zero_or, hw0Bit, show (1#64 != 0#64) = true from rfl, ↓reduceIte, hn]
    refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
      (((ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
         ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)) ∗
        ptsTo srcPtr dq srcBs) ∗
       (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full bs ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
          (cap - (bs.length + srcBs.length + 1)) ∗
        block dataPtr cap ∗ heapPre)))
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, hDstVa, hSrcVa⟩
        (sepConj_mono hDstUninit (Entails.refl _))))
  · intro rets
    refine reserveMemmoveV4Spec_elim (Q := fun r => wpOps _ _ _ _ _ _ _ (r.reverse ++ _) _) fun _rv => ?_
    simp only [BitVec.zero_or, hw0Bit, show (1#64 != 0#64) = true from rfl, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜_rv = dataPtr + BitVec.ofNat 64 bs.length⌝ ∗
       (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full bs ∗
        ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
          (cap - (bs.length + srcBs.length + 1)) ∗
        block dataPtr cap ∗ ptsTo srcPtr dq srcBs ∗ heapPre))) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    -- Load tag byte at `[strPtr]` and step to condBr
    v4_steps_u8
    v4_term
    have hnewLen : BitVec.ofNat 64 bs.length + nBv = BitVec.ofNat 64 (bs.length + srcBs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hn]; omega
    simp only [long_byte0_bit0_u64, show (1#64 != 0#64) = true from rfl, ↓reduceIte, hnewLen]
    -- Block 5: store new length at `[strPtr + 8]`
    v4_enter_norm
    wp_erased_steps
    v4_term
    -- Block 6: store trailing NUL at `[dataPtr + (bs.length + srcBs.length)]`
    v4_enter_norm
    wp_erased_steps
    v4_term
    refine append_blk7_ok ?_
    refine Entails.trans ?_ hPost
    simp only [W.bits, show BitVec.truncate 8 0#64 = 0#8 from rfl]
    have hJoin : (ptsTo dataPtr .full bs ∗
        ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full [0#8]) =
        ptsTo dataPtr .full (bs ++ srcBs ++ [0#8]) := by
      rw [ptsTo_append (by simp; omega), ptsTo_append (by simp; omega)]
      simp only [List.length_append]
      sep_perm
    have hLong : (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        ptsTo dataPtr .full (bs ++ srcBs ++ [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
          (cap - (bs.length + srcBs.length + 1)) ∗
        block dataPtr cap) ⊢
        LibcxxStringAt block strPtr (bs ++ srcBs) := by
      refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr (bs ++ srcBs) cap dataPtr)
      unfold LibcxxStringLongAt
      simp only [List.length_append]
      exact pure_sepConj_intro_left ⟨heven, hcap24, by omega, hptrNe, hptrVa⟩ (Entails.refl _)
    refine Entails.trans (by dsimp only [ptsToU64, Val.encodeLE]; sep_perm : _ ⊢
      ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
        ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
        ptsToU64 (strPtr + 16#64) .full dataPtr ∗
        (ptsTo dataPtr .full bs ∗
         ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
         ptsTo (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full [0#8]) ∗
        ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
          (cap - (bs.length + srcBs.length + 1)) ∗
        block dataPtr cap) ∗
       ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    rw [hJoin]
    exact sepConj_mono hLong (sepConj_mono (Entails.refl _) hheap)

public section

set_option maxRecDepth 2000 in
/-- V4 `wpFnTerm` proof for `std::__1::basic_string<char>::append(const char*, size_t)` matching
    `libcxxStringAppendSpec`. -/
theorem append_wpFnTerm
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {heapPre heapPost : SepProp} {block : BitVec 64 → Nat → SepProp}
    {dq : Dfrac} {bs srcBs : List (BitVec 8)} {growGuard : Nat → Prop}
    (strPtr srcPtr nBv : BitVec 64)
    (hCallGrow : arm64V4Arch.hasCall envCtx 0 1
      (appendGrowV4Spec heapPre heapPost block dq bs srcBs growGuard))
    (hCallMem : arm64V4Arch.hasCall envCtx 1 2 (reserveMemmoveV4Spec dq srcBs))
    (hheap : heapPre ⊢ heapPost) :
    (⌜nBv.toNat = srcBs.length ∧
       (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
     ReserveStringMatAt block strPtr bs ∗
     ptsTo srcPtr dq srcBs ∗
     heapPre) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg append_l2 ab
      (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
        LibcxxStringAt block strPtr (bs ++ srcBs) ∗
        ptsTo srcPtr dq srcBs ∗
        heapPost))
      (fun rets => |==> (⌜rets = [.int .w64 strPtr]⌝ ∗
        LibcxxStringAt block strPtr (bs ++ srcBs) ∗
        ptsTo srcPtr dq srcBs ∗
        heapPost))
      onExit [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 nBv] := by
  refine pure_sepConj_elim_left fun ⟨hn, hguard⟩ => ?_
  have hPost : (LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost) ⊢
      |==> (⌜[Val.int .w64 strPtr] = [Val.int .w64 strPtr]⌝ ∗
        LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost) :=
    Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)
  refine libcxxStringMatAt_cases_sep ?_ ?_
  · -- SSO case
    unfold ReserveStringSsoMatAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun slack => ?_
    simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hslack => ?_
    have hwords := ssoAll24_to_words (strPtr := strPtr) hlen hslack
    let w0 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 0
    let w1 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 8
    let w2 := Arm64.word64OfBytesLE (ssoAll24 bs slack) 16
    refine Entails.trans (Q :=
        ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
        ptsToU64 (strPtr + 16#64) .full w2 ∗ ptsTo srcPtr dq srcBs ∗ heapPre) (by
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (strPtr + 1#64) .full bs ∗
          ptsToU8 (strPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack) ∗
         ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
      rw [hwords]; sep_perm) ?_
    -- Block 0
    v4_enter_norm
    v4_steps_u8
    v4_term
    have hw0Ext : w0.extractLsb' 0 8 = BitVec.ofNat 8 (bs.length * 2) :=
      ssoAll24_w0_extract0 hlen hslack
    have hw0Bit : w0 &&& 1#64 = 0#64 := ssoAll24_w0_bit0 hlen hslack
    have hw0Len : (w0 >>> 1) &&& 127#64 = BitVec.ofNat 64 bs.length :=
      ssoAll24_w0_len hlen hslack
    have hremEq : (22#64 - BitVec.ofNat 64 bs.length).toNat = 22 - bs.length := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfitsEq :
        BitVec.ule nBv
          ((if ((w0.extractLsb' 0 8).zeroExtend 32 &&& 1#32 == 0#32) = true then
              BitVec.zeroExtend W.w64.bits 22#32
            else (w0 &&& 18446744073709551614#64) - 1#64) -
           (if (w0 &&& 1#64 == 0#64) = true then
              (w0 >>> 1) &&& 127#64
            else w1)) =
        decide (bs.length + srcBs.length ≤ 22) := by
      rw [hw0Ext]
      simp only [sso_tag_bit0_u32 hlen, hw0Bit, hw0Len,
        beq_self_eq_true, ↓reduceIte, W.bits,
        show BitVec.zeroExtend 64 22#32 = 22#64 from rfl, BitVec.ule, hremEq, hn]
      exact decide_eq_decide.mpr (by omega)
    have hUninitBack :
        (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ⊢
        |==> LibcxxStringSsoAt strPtr bs := by
      rw [← hwords]
      have hUninit : ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ⊢
          |==> ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
        simpa only [hslack] using ptsTo_uninit_of_full (strPtr + BitVec.ofNat 64 (bs.length + 2)) slack
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hUninit (Entails.refl _)) ?_)
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      unfold LibcxxStringSsoAt
      exact pure_sepConj_intro_left hlen (by sep_perm)
    wp_erased_split hfitB
    · -- SSO fits (`bs.length + srcBs.length ≤ 22`) → Block 2
      rw [hfitsEq] at hfitB
      have hfit : bs.length + srcBs.length ≤ 22 := of_decide_eq_true hfitB
      simp only [BitVec.zero_or, hw0Bit, hw0Len, beq_self_eq_true, ↓reduceIte]
      v4_enter_norm
      wp_erased_steps
      v4_term
      have hzeroEq : (nBv == 0#64) = decide (srcBs.length = 0) := by
        by_cases hz : srcBs.length = 0
        · have : nBv = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [hn, hz]
          simp [hz, this]
        · have : nBv ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            simp only [hn, BitVec.toNat_ofNat] at this; omega
          simp [hz, this]
      wp_erased_split hzB
      · -- `srcBs = []` → Block 7
        rw [hzeroEq] at hzB
        have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hzB)
        refine append_blk7_ok ?_
        rw [hnil, List.append_nil]
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
           ptsTo srcPtr dq [] ∗ heapPre)) ?_
        refine Entails.trans (sepConj_mono hUninitBack (sepConj_mono (Entails.refl _) hheap)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        refine pure_sepConj_intro_left rfl ?_
        exact sepConj_mono (libcxxStringAt_of_sso block strPtr bs) (Entails.refl _)
      · -- `srcBs ≠ []` → Block 3
        rw [hzeroEq] at hzB
        have hsrcNe : srcBs ≠ [] := by
          intro h; have := of_decide_eq_false hzB; simp [h] at this
        exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
          (append_sso_inplace_blk3 (post := fun rets => |==> (⌜rets = [Val.int .w64 strPtr]⌝ ∗
              LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost))
            hn hsrcNe hlen hslack hfit hCallMem hheap
            (bupd_mono (pure_sepConj_intro_left rfl (Entails.refl _))))
    · -- SSO grow (`22 < bs.length + srcBs.length`) → Block 1
      rw [hfitsEq] at hfitB
      have hneedGt : 22 < bs.length + srcBs.length := by
        have := of_decide_eq_false hfitB; omega
      have hsrcNe : srcBs ≠ [] := by intro h; simp [h] at hneedGt; omega
      refine Entails.trans (assert_pure_left (φ := srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) (by
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          (ptsTo srcPtr dq srcBs ∗
           ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗
           ptsToU64 (strPtr + 16#64) .full w2 ∗ heapPre))
          (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hsrcNe)))) ?_
      refine pure_sepConj_elim_left fun hSrcVa0 => ?_
      have hsumLt64 : bs.length + srcBs.length < 2 ^ 64 := by
        unfold USER_VA_LIMIT at hSrcVa0; omega
      rw [hw0Ext]
      simp only [BitVec.zero_or, sso_tag_bit0_u32 hlen, hw0Bit, hw0Len, beq_self_eq_true,
        ↓reduceIte, W.bits, show BitVec.zeroExtend 64 22#32 = 22#64 from rfl]
      have hPstr :
          (ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ⊢
          |==> LibcxxStringCapLeAt block strPtr bs (bs.length + srcBs.length) :=
        Entails.trans hUninitBack (bupd_mono (libcxxStringCapLeAt_of_sso block strPtr bs _))
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        ((ptsToU64 strPtr .full w0 ∗ ptsToU64 (strPtr + 8#64) .full w1 ∗ ptsToU64 (strPtr + 16#64) .full w2) ∗
         ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
      exact append_grow_blk1 (post := fun rets => |==> (⌜rets = [Val.int .w64 strPtr]⌝ ∗
          LibcxxStringAt block strPtr (bs ++ srcBs) ∗ ptsTo srcPtr dq srcBs ∗ heapPost))
        (usableCap := 22) hn (by omega) hlen hneedGt hsumLt64
        (hguard hneedGt) hPstr hCallGrow hPost
  · -- Long case
    intro cap dataPtr
    unfold LibcxxStringLongAt
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ => ?_
    have hcapLim : cap ≤ 2 ^ 48 := by unfold USER_VA_LIMIT at hptrVa; omega
    simp only [sepConj_assoc]
    -- Block 0
    v4_enter_norm
    v4_steps_u8
    v4_term
    have hw0Bit : (BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 = 1#64 := long_w0_bit0_u64
    have hsub : BitVec.ofNat 64 cap - 1#64 = BitVec.ofNat 64 (cap - 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hremEq : (BitVec.ofNat 64 (cap - 1) - BitVec.ofNat 64 bs.length).toNat = cap - 1 - bs.length := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfitsEq :
        BitVec.ule nBv
          ((if (((BitVec.ofNat 64 cap ||| 1#64).extractLsb' 0 8).zeroExtend 32 &&& 1#32 == 0#32) = true then
              BitVec.zeroExtend W.w64.bits 22#32
            else ((BitVec.ofNat 64 cap ||| 1#64) &&& 18446744073709551614#64) - 1#64) -
           (if ((BitVec.ofNat 64 cap ||| 1#64) &&& 1#64 == 0#64) = true then
              ((BitVec.ofNat 64 cap ||| 1#64) >>> 1) &&& 127#64
            else BitVec.ofNat 64 bs.length)) =
        decide (bs.length + srcBs.length ≤ cap - 1) := by
      simp only [long_byte0_bit0_u32, hw0Bit,
        show (1#32 == 0#32) = false from rfl, show (1#64 == 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, long_w0_and_mask heven, hsub, BitVec.ule, hremEq, hn]
      exact decide_eq_decide.mpr (by omega)
    wp_erased_split hfitB
    · -- Long fits (`bs.length + srcBs.length ≤ cap - 1`) → Block 2
      rw [hfitsEq] at hfitB
      have hfit : bs.length + srcBs.length ≤ cap - 1 := of_decide_eq_true hfitB
      simp only [BitVec.zero_or, hw0Bit, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      v4_enter_norm
      wp_erased_steps
      v4_term
      have hzeroEq : (nBv == 0#64) = decide (srcBs.length = 0) := by
        by_cases hz : srcBs.length = 0
        · have : nBv = 0#64 := by apply BitVec.eq_of_toNat_eq; simp [hn, hz]
          simp [hz, this]
        · have : nBv ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            simp only [hn, BitVec.toNat_ofNat] at this; omega
          simp [hz, this]
      wp_erased_split hzB
      · -- `srcBs = []` → Block 7
        rw [hzeroEq] at hzB
        have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hzB)
        refine append_blk7_ok ?_
        refine Entails.trans ?_ hPost
        rw [hnil, List.append_nil]
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
            ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (strPtr + 16#64) .full dataPtr ∗
            ptsTo dataPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
            block dataPtr cap) ∗
           ptsTo srcPtr dq [] ∗ heapPre)) ?_
        refine sepConj_mono ?_ (sepConj_mono (Entails.refl _) hheap)
        refine Entails.trans ?_ (libcxxStringAt_of_long block strPtr bs cap dataPtr)
        unfold LibcxxStringLongAt
        exact pure_sepConj_intro_left ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ (Entails.refl _)
      · -- `srcBs ≠ []` → Block 3
        rw [hzeroEq] at hzB
        have hsrcNe : srcBs ≠ [] := by
          intro h; have := of_decide_eq_false hzB; simp [h] at this
        exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
          (append_long_inplace_blk3 hn hsrcNe heven hcap24 hlenLt hptrNe hptrVa hfit
            hCallMem hheap hPost)
    · -- Long grow (`cap - 1 < bs.length + srcBs.length`) → Block 1
      rw [hfitsEq] at hfitB
      have hneedGt : cap - 1 < bs.length + srcBs.length := by
        have := of_decide_eq_false hfitB; omega
      have hsrcNe : srcBs ≠ [] := by intro h; simp [h] at hneedGt; omega
      refine Entails.trans (assert_pure_left (φ := srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) (by
        refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
          (ptsTo srcPtr dq srcBs ∗
           ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap ∗ heapPre))
          (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hsrcNe)))) ?_
      refine pure_sepConj_elim_left fun hSrcVa0 => ?_
      have hsumLt64 : bs.length + srcBs.length < 2 ^ 64 := by
        unfold USER_VA_LIMIT at hSrcVa0; omega
      simp only [BitVec.zero_or, long_byte0_bit0_u32, hw0Bit,
        show (1#32 == 0#32) = false from rfl, show (1#64 == 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, long_w0_and_mask heven, hsub]
      have hPstr :
          (ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
           ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
           ptsToU64 (strPtr + 16#64) .full dataPtr ∗
           ptsTo dataPtr .full (bs ++ [0#8]) ∗
           ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
           block dataPtr cap) ⊢
          |==> LibcxxStringCapLeAt block strPtr bs (bs.length + srcBs.length) := by
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (libcxxStringCapLeAt_of_long (cap := cap) block strPtr bs dataPtr (by omega))
        unfold LibcxxStringLongAt
        exact pure_sepConj_intro_left ⟨heven, hcap24, hlenLt, hptrNe, hptrVa⟩ (Entails.refl _)
      refine Entails.trans (by dsimp only [ptsToU64]; sep_perm : _ ⊢
        ((ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
          ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          ptsTo dataPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
          block dataPtr cap) ∗
         ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
      exact append_grow_blk1 (usableCap := cap - 1) hn (by omega) (by omega) hneedGt hsumLt64
        (hguard (by omega)) hPstr hCallGrow hPost

end -- public section

end ReserveAppendWpHelpers

end VerifiedLibraries.Libcxx
