/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-!
# Shared Protobuf VDec V2 Memory, BitVec, & Submessage Loop Helpers (`Protocol.ProtoVDecCommon`)

Consolidates repeated `ptsToUninit` split/join lemmas, `ptsTo` forgetting and `ProstKindNonOwning`
packing helpers, ARM64 condition-code / protobuf tag arithmetic, cursor focusing, and generic
`decodeSubmessageLoop` / `genLoopCost` fuel and step lemmas shared across `SessionMerge3`,
`SessionRecord6`, and related VDec V2 protobuf proofs, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.ProtoVDecCommon

open Arm64
open AtomSep (
  Dfrac Entails SepProp emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add sepConj_assoc
)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord ProstKindNonOwning RustVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSubmessageLoop decodeKey_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_split_at_drop ptsTo_join_wt_tail38)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost)

public section

/-! ## 1. Alloca Bounds, `ptsToUninit` Split/Join, & Forgetting Helpers -/

theorem ab0_bound {p : BitVec 64} {sz : Nat}
    (hab : p.toNat + sz ≤ Arm64.USER_VA_LIMIT) :
    p.toNat + sz ≤ 2 ^ 64 :=
  Nat.le_trans hab (by decide)

theorem ab0_off_bound {p : BitVec 64} {sz0 off sz : Nat}
    (hab : p.toNat + sz0 ≤ Arm64.USER_VA_LIMIT) (h : off + sz ≤ sz0) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hva : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem uninit_join_eq {p q : BitVec 64} {m n : Nat}
    (hq : q = p + BitVec.ofNat 64 m) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq
  exact (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

macro "close_uninit_split" : tactic => `(tactic| (
  try simp only [← AtomSep.sepConj_assoc]
  repeat' (rw [ProtoVDecCommon.uninit_join_eq (by bv_omega) (by omega)]; try simp only [Nat.reduceAdd])))

theorem u_split (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) h)

theorem u_join (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64 := by omega) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) h).symm

theorem vec_uninit_join {p : BitVec 64} {len cap : Nat}
    (hle : len ≤ cap) (hbd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsToUninit p len ∗ ptsToUninit (p + BitVec.ofNat 64 len) (cap - len)) ⊢
      ptsToUninit p cap := by
  have h := (ptsToUninit_add (addr := p) (m := len) (n := cap - len) (by omega)).symm
  rw [Nat.add_sub_of_le hle] at h; exact Entails.of_eq h

theorem forget_vec_buf (p : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hbnd : p.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit p cap := by
  iStart as [hbs hrem]; iMod (ptsTo_uninit_of_full p bs) with [hbs] as hbsU
  iModIntro; iApply (vec_uninit_join hle hbnd); iFrame

theorem ptsTo_join_at (p q : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hq : q = p + BitVec.ofNat 64 bs1.length) (hb : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo q .full bs2) ⊢ ptsTo p .full (bs1 ++ bs2) := by
  subst hq; exact Entails.of_eq (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hb).symm

theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h
  exact ptsTo_uninit_of_full p bs

theorem forget_u64 (p v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 :=
  forget_ptsTo (AtomSep.Pure.leBytes64_length v)

theorem forget_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (leBytes32 v) ⊢ |==> ptsToUninit p 4 :=
  forget_ptsTo (AtomSep.Pure.leBytes32_length v)

theorem forget_u64_pair (p v0 v1 : BitVec 64) :
    (ptsTo p .full (leBytes64 v0) ∗ ptsTo (p + 8#64) .full (leBytes64 v1)) ⊢
      |==> ptsToUninit p 16 := by
  iStart as [h0 h1]; iMod (forget_u64 _ _) with [h0] as u0; iMod (forget_u64 _ _) with [h1] as u1
  iModIntro; iApply (u_join p 8 8); iFrame

theorem forget_sliceRef (p d : BitVec 64) (len : Nat) :
    SliceRefOwn p d len ⊢ |==> ptsToUninit p 16 :=
  forget_u64_pair p d (BitVec.ofNat 64 len)

theorem forget_cursor (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢
      |==> (ptsTo bp .full (leBytes64 sl) ∗ ptsToUninit sl 16) := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iStart as [%_hp [hbp [h0 h1]]]; iMod (forget_u64_pair sl _ _) with [h0 h1] as u16; iModIntro; iFrame

theorem forget_cursor_all (bp sl d : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d cur ⊢ |==> (ptsToUninit bp 8 ∗ ptsToUninit sl 16) := by
  iStart as hcur; iMod (forget_cursor bp sl d cur) with [hcur] as [hbp husl]
  iMod (forget_u64 bp sl) with [hbp] as hubp; iModIntro; iFrame

theorem forget_vec_hdr (p capVal ptr lenVal : BitVec 64) :
    (ptsTo p .full (leBytes64 capVal) ∗ ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
      ptsTo (p + 16#64) .full (leBytes64 lenVal)) ⊢ |==> ptsToUninit p 24 := by
  iStart as [h0 [h1 h2]]; iMod (forget_u64_pair p _ _) with [h0 h1] as u16
  iMod (forget_u64 _ _) with [h2] as u2; iModIntro; iApply (u_join p 16 8); iFrame

theorem forget_res24 (p : BitVec 64) (tag0 : BitVec 32) (v1 : BitVec 64)
    (bs16 : List (BitVec 8)) (rem : Nat) (h16 : bs16.length = 8) (hrem : 24 + rem ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes32 tag0) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 v1) ∗ ptsTo (p + 16#64) .full bs16 ∗
      ptsToUninit (p + 24#64) rem) ⊢ |==> ptsToUninit p (24 + rem) := by
  iStart as [h0a [h0b [h8 [h16m h24]]]]
  iMod (forget_u32 _ _) with [h0a] as u0a; iMod (forget_u32 _ _) with [h0b] as u0b
  iMod (forget_u64 _ _) with [h8] as u8; iMod (forget_ptsTo h16) with [h16m] as u16; iModIntro
  iApply (Entails.of_eq (by close_uninit_split :
    (ptsToUninit p 4 ∗ ptsToUninit (p + 4#64) 4 ∗ ptsToUninit (p + 8#64) 8 ∗
      ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) rem) = ptsToUninit p (24 + rem)))
  iFrame

/-! ## 2. `ProstKindNonOwning` Packing, Word Splits, & Cursor Focusing -/

theorem ptsTo_join_u64 (p w : BitVec 64) (bs : List (BitVec 8)) (h : bs.length + 8 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full bs) =
      ptsTo p .full (leBytes64 w ++ bs) := by
  symm; rw [ptsTo_append (by simp [leBytes64]; omega), AtomSep.Pure.leBytes64_length]

theorem pack_kind_word (p : BitVec 64) {k : Nat} {w : BitVec 64} {pad : List (BitVec 8)}
    (hpad : pad.length = 40) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full pad) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  iStart as [h0 hpadM]; iDestruct (Entails.of_eq (ptsTo_join_u64 p w pad (by omega))) with [h0 hpadM] as hkb
  iExists (leBytes64 w ++ pad)
  iSplit; · exact ⟨by simp [leBytes64, hpad], prostKindNonOwning_of_word pad hpad hk hw⟩
  iExact hkb

theorem pack_kind_pair (p : BitVec 64) {k : Nat} {w0 w1 : BitVec 64} {pad32 : List (BitVec 8)}
    (hpad32 : pad32.length = 32) (hk : k < 11) (hw : w0 = speTagBaseWord + BitVec.ofNat 64 k) :
    (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full pad32) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  iStart as [h0 [h8 hpadM]]
  have h1 := ptsTo_join_u64 (p + 8#64) w1 pad32 (by omega)
  rw [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h1
  iDestruct (Entails.of_eq h1) with [h8 hpadM] as h40
  iApply (pack_kind_word p (pad := leBytes64 w1 ++ pad32) (by simp [leBytes64, hpad32]) hk hw); iFrame

theorem pack_kind_wt (p : BitVec 64) (b0 b1 : BitVec 8) {pad38 : List (BitVec 8)}
    (hpad38 : pad38.length = 38) :
    let w : BitVec 64 := 4#64 &&& 281474976710655#64 ||| 9223372036854775808#64 ||| 2#64
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗
      ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full pad38) ⊢
      ∃ₛ kb : List (BitVec 8), ⌜kb.length = 48 ∧ ProstKindNonOwning kb⌝ ∗ ptsTo p .full kb := by
  intro w; iStart as [h0 [h8 [h9 hpadM]]]
  iDestruct (Entails.of_eq (ptsTo_join_wt_tail38 p w b0 b1 pad38 hpad38)) with [h0 h8 h9 hpadM] as hkb
  iExists (leBytes64 w ++ ([b0, b1] ++ pad38))
  iSplit; · exact ⟨by simp [leBytes64, hpad38], prostKindNonOwning_of_word (k := 6) _ (by simp [hpad38])
      (by decide) (by dsimp only [w, speTagBaseWord]; decide)⟩
  iExact hkb

theorem ptsToU64_lo_split (p : BitVec 64) (v : BitVec 32) (hv : v = 0#32 ∨ v = 1#32) :
    ptsTo p .full (leBytes64 (v.zeroExtend 64)) =
      (ptsTo p .full (leBytes32 v) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  rcases hv with rfl | rfl
  · rw [show leBytes64 (BitVec.zeroExtend 64 0#32) = leBytes32 0#32 ++ leBytes32 0#32 by decide,
      ptsTo_append (by decide)]; rfl
  · rw [show leBytes64 (BitVec.zeroExtend 64 1#32) = leBytes32 1#32 ++ leBytes32 0#32 by decide,
      ptsTo_append (by decide)]; rfl

theorem ptsTo_u128_eq_pair64 (p lo hi : BitVec 64) :
    (ptsTo p .full (leBytes64 lo) ∗ ptsTo (p + 8#64) .full (leBytes64 hi)) =
      ptsTo p .full (leBytes128 (hi ++ lo)) := by
  dsimp only [leBytes128]
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by bv_solve
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by bv_solve
  rw [hlo, hhi, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length]

theorem ipm_grab {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q :=
  AtomSep.sepImp_mp_symm P Q

theorem unpack_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (bs : List (BitVec 8)) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ ptr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (p + 8#64) .full (leBytes64 ptr) ∗
        ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        (if cap = 0 then emp else ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap) := by
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

theorem ptsTo_focus_cur_head (slicePtr : BitVec 64) (dq : Dfrac)
    (bs rest : List (BitVec 8)) (b0 : BitVec 8)
    (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hle : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    ptsTo slicePtr dq bs =
      (ptsTo slicePtr dq (bs.take (bs.length - (b0 :: rest).length)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)) dq [b0] ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length) + 1#64) dq rest) := by
  have h1 := ptsTo_split_at_drop (dataPtr := slicePtr) (dq := dq) hbnd hle hdrop
  have h2 := ptsTo_append (addr := slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length))
    (dq := dq) (bs1 := [b0]) (bs2 := rest) (by simp only [List.length_cons] at hle; simp; omega)
  rw [h1]; exact congrArg _ (by simpa using h2)

theorem ptsTo_focus_cur_last (slicePtr : BitVec 64) (dq : Dfrac)
    (bs cur : List (BitVec 8)) (hne : cur ≠ [])
    (hle : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hbs64 : bs.length < 2 ^ 64) :
    ptsTo slicePtr dq bs =
      (ptsTo slicePtr dq (bs.take (bs.length - 1)) ∗
       ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - cur.length) +
         BitVec.ofNat 64 cur.length + 0xffffffffffffffff#64) dq [cur.getLast hne]) := by
  have hpos := List.length_pos_of_ne_nil hne
  have hbs_ne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_eq : bs.getLast hbs_ne = cur.getLast hne := by
    have h1 := List.getLast_drop (l := bs) (i := bs.length - cur.length) (by rw [← hdrop]; exact hne)
    simpa only [← hdrop] using h1.symm
  have hsplit : bs = bs.take (bs.length - 1) ++ [cur.getLast hne] := by
    rw [← hlast_eq, ← List.dropLast_eq_take]; exact (List.dropLast_append_getLast hbs_ne).symm
  have haddr : slicePtr + BitVec.ofNat 64 (bs.length - cur.length) +
      BitVec.ofNat 64 cur.length + 0xffffffffffffffff#64 =
      slicePtr + BitVec.ofNat 64 (bs.take (bs.length - 1)).length := by
    rw [List.length_take, Nat.min_eq_left (by omega), BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.add_assoc (BitVec.ofNat 64 (bs.length - cur.length)), ← BitVec.ofNat_add,
      Nat.sub_add_cancel hle, show bs.length = (bs.length - 1) + 1 by omega, BitVec.ofNat_add]; bv_omega
  rw [haddr]; conv_lhs => rw [hsplit]
  exact ptsTo_append (addr := slicePtr) (dq := dq) (bs1 := bs.take (bs.length - 1))
    (bs2 := [cur.getLast hne]) (by simp; omega)

/-! ## 3. Pure BitVec, Condition-Code, & Tag Helpers -/

theorem sext8_zext32_bit31_eq (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.signExtend 32 b)).getLsbD 31 = b.getLsbD 7 := by revert b; decide

theorem lsb7_false_of_sext32_zext64_lsb31_false (b : BitVec 8)
    (h : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false) : b.getLsbD 7 = false := by
  rw [← sext8_zext32_bit31_eq]; exact h

theorem cur_last_eq_sub (dataPtr : BitVec 64) (bsLen curLen : Nat) :
    dataPtr + BitVec.ofNat 64 (bsLen - curLen + curLen + 18446744073709551615) =
      (dataPtr + BitVec.ofNat 64 (bsLen - curLen)) +
        BitVec.ofNat 64 curLen + 0xffffffffffffffff#64 := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

theorem cur_tail_bound {slicePtr : BitVec 64} {bs cur : List (BitVec 8)}
    (hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64) (hle : cur.length ≤ bs.length) :
    (slicePtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  by_cases h0 : cur.length = 0
  · rw [h0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem cursor_sub_len_eq (cur cur' : List (BitVec 8))
    (hle : cur'.length ≤ cur.length) (hcur64 : cur.length < 2 ^ 64) :
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 (cur.length - cur'.length) =
      BitVec.ofNat 64 cur'.length := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat64_toNat (by omega), ofNat64_toNat (by omega), ofNat64_toNat (by omega)]; omega

theorem ofNat64_add_one {n : Nat} (_hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem ofNat64_bit63_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; decide

theorem wt_ne_ld_of_ne {wt : WireType}
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 32 wt.toNat) 2#32) = true) :
    wt ≠ .lengthDelimited := fun heq => by
  subst heq; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at h

theorem wt_eq_ld_of_not_ne {wt : WireType}
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 32 wt.toNat) 2#32) = false) :
    wt = .lengthDelimited := by
  cases wt <;> first | rfl | (exfalso; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at h)

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  rw [beq_eq_false_iff_ne, ofNat64_add_one (by omega)]; intro heq
  have := congrArg BitVec.toNat heq; rw [ofNat64_toNat (by omega)] at this; simp at this

theorem bv64_le_of_ls {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) : a ≤ b := by
  simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_true_eq, BitVec.le_def,
    ofNat64_toNat ha, ofNat64_toNat hb] at h; exact h

theorem bv64_gt_of_not_ls {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .LS (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false) : ¬ a ≤ b := by
  simp only [AtomSep.conditionHolds_LS_subPState, decide_eq_false_iff_not, BitVec.le_def,
    ofNat64_toNat ha, ofNat64_toNat hb] at h; exact h

theorem bv64_eq_of_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true) : a = b := by
  have ht := congrArg BitVec.toNat (by simpa [AtomSep.conditionHolds_EQ_subPState] using h)
  rwa [ofNat64_toNat ha, ofNat64_toNat hb] at ht

theorem bv64_eq_of_not_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false) : a = b :=
  bv64_eq_of_eq ha hb (by simpa [AtomSep.conditionHolds_EQ_subPState, AtomSep.conditionHolds_NE_subPState] using h)

theorem bv64_lt_of_cc {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 a) b) = true) : a < b.toNat := by
  simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def, ofNat64_toNat ha] using h

theorem bv64_ge_of_not_cc {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 a) b) = false) : b.toNat ≤ a := by
  simpa [AtomSep.conditionHolds_CC_subPState, BitVec.le_def, ofNat64_toNat ha] using h

theorem bv64_ge_of_cs {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 a) b) = true) : b.toNat ≤ a := by
  simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def, ofNat64_toNat ha] using h

theorem bv64_lt_of_not_cs {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 64)
    (h : ConditionHolds .CS (AtomSep.subPState (BitVec.ofNat 64 a) b) = false) : a < b.toNat := by
  simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def, ofNat64_toNat ha] using h

theorem bv64_sub_ofNat {n : Nat} {v : BitVec 64} (hn : n < 2 ^ 64) (hle : v.toNat ≤ n) :
    BitVec.ofNat 64 n - v = BitVec.ofNat 64 (n - v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [ofNat64_toNat hn]; exact hle)),
    ofNat64_toNat hn, ofNat64_toNat (by omega)]

theorem tag_eq_of_eq32 {tag k : Nat} (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : ConditionHolds .EQ (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)) = true) : tag = k := by
  have h1 := congrArg BitVec.toNat (by simpa [AtomSep.conditionHolds_EQ_subPState] using h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1

theorem tag_eq_of_not_ne32 {tag k : Nat} (ht : tag < 2 ^ 29) (hk : k < 2 ^ 29)
    (h : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 32 tag) (BitVec.ofNat 32 k)) = false) : tag = k :=
  tag_eq_of_eq32 ht hk (by simpa [AtomSep.conditionHolds_EQ_subPState, AtomSep.conditionHolds_NE_subPState] using h)

private theorem bv32_toInt_ofNat29 {tag : Nat} (ht : tag < 2 ^ 29) :
    (BitVec.ofNat 32 tag).toInt = (tag : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega

theorem tag_le2_of_sle {tag : Nat} (ht : tag < 2 ^ 29)
    (h : ConditionHolds .LE (AtomSep.subPState (BitVec.ofNat 32 tag) 2#32) = true) : tag ≤ 2 := by
  simp only [AtomSep.conditionHolds_LE_subPState, BitVec.sle, bv32_toInt_ofNat29 ht,
    show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_true_eq] at h; omega

theorem tag_gt2_of_not_sle {tag : Nat} (ht : tag < 2 ^ 29)
    (h : ConditionHolds .LE (AtomSep.subPState (BitVec.ofNat 32 tag) 2#32) = false) : 2 < tag := by
  simp only [AtomSep.conditionHolds_LE_subPState, BitVec.sle, bv32_toInt_ofNat29 ht,
    show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_false_iff_not] at h; omega

theorem tag_gt2_of_slt {tag : Nat} (ht : tag < 2 ^ 29)
    (h : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) 2#32) = true) : 2 < tag := by
  simp only [AtomSep.conditionHolds_GT_subPState, BitVec.slt, bv32_toInt_ofNat29 ht,
    show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_true_eq] at h; omega

theorem tag_le2_of_not_slt {tag : Nat} (ht : tag < 2 ^ 29)
    (h : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) 2#32) = false) : tag ≤ 2 := by
  simp only [AtomSep.conditionHolds_GT_subPState, BitVec.slt, bv32_toInt_ofNat29 ht,
    show (2#32 : BitVec 32).toInt = 2 from rfl, decide_eq_false_iff_not] at h; omega

theorem sub_depth_tr32 {v : BitVec 64} {d k : Nat}
    (hv : v.truncate 32 = BitVec.ofNat 32 d) (hd : d < 2 ^ 32) (hk : k ≤ d) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v - BitVec.ofNat 32 k)).truncate 32 =
      BitVec.ofNat 32 (d - k) := by
  rw [hv]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]; exact hk)),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 4. Generic `decodeSubmessageLoop` & `genLoopCost` Lemmas -/

theorem decodeSubmessageLoop_len_eq {α : Type}
    (mergeField : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (targetRem fuel : Nat) (st st' : α) (cur cur' : List (BitVec 8))
    (h : decodeSubmessageLoop mergeField targetRem fuel st cur = some (st', cur')) :
    cur'.length = targetRem := by
  induction fuel generalizing st cur with
  | zero => simp [decodeSubmessageLoop] at h
  | succ f ih =>
    simp only [decodeSubmessageLoop] at h; split at h
    · split at h <;> cases h; assumption
    · cases hdk : decodeKey cur with
      | none => simp [hdk] at h
      | some p =>
        rcases p with ⟨⟨t, w⟩, r⟩; simp [hdk] at h
        cases hmf : mergeField st t w r with
        | none => simp [hmf] at h
        | some q => rcases q with ⟨s1, r1⟩; simp [hmf] at h; exact ih s1 r1 h

theorem decodeSubmessageLoop_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur : List (BitVec 8)}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    decodeSubmessageLoop step rem (fuel + 1) s cur = none := by
  rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk]

theorem genLoopCost_none_of_dk {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    {s : α} {cur : List (BitVec 8)} (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = none) :
    genLoopCost step cost errC rem (fuel + 1) s cur = errC := by
  rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk]

theorem decodeSubmessageLoop_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (rem fuel : Nat) {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    decodeSubmessageLoop step rem (fuel + 1) s cur =
      match step s tag wt cur1 with
      | none => none
      | some (s', cur2) => decodeSubmessageLoop step rem fuel s' cur2 := by
  rw [decodeSubmessageLoop]; simp only [hnle, ↓reduceIte, hdk]; cases step s tag wt cur1 <;> rfl

theorem genLoopCost_step_eq {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    genLoopCost step cost errC rem (fuel + 1) s cur =
      errC + cost s tag wt cur1 +
        match step s tag wt cur1 with
        | none => 0
        | some (s', cur2) => genLoopCost step cost errC rem fuel s' cur2 := by
  rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk]; cases step s tag wt cur1 <;> rfl

theorem genLoopCost_err_le {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    (s : α) (cur : List (BitVec 8)) (hnle : ¬ cur.length ≤ rem) :
    errC ≤ genLoopCost step cost errC rem (fuel + 1) s cur := by
  rw [genLoopCost]; simp only [hnle, ↓reduceIte]
  cases decodeKey cur with | none => exact Nat.le_refl _ | some p => rcases p with ⟨⟨_, _⟩, _⟩; dsimp only; omega

theorem genLoopCost_field_le {α : Type}
    (step : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
    (cost : α → Nat → WireType → List (BitVec 8) → Nat) (errC rem fuel : Nat)
    {s : α} {cur cur1 : List (BitVec 8)} {tag : Nat} {wt : WireType}
    (hnle : ¬ cur.length ≤ rem) (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    errC + cost s tag wt cur1 ≤ genLoopCost step cost errC rem (fuel + 1) s cur := by
  rw [genLoopCost]; simp only [hnle, ↓reduceIte, hdk]; cases step s tag wt cur1 <;> simp

end

end LibsignalBinary.Proofs.Protocol.ProtoVDecCommon
