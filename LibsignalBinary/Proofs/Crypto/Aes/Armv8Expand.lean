/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs -- proof-setup: allow-public-import
import Mathlib.Tactic.IntervalCases

/-!
# ARMv8 Hardware AES-256 Key Expansion (`LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit Entails
  ptsTo_append sepConj_mono_left sepConj_mono_right sepConj_elim_right pers_dup
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtom
  lanon_b2e906ae7460179022d5dd0225b3d3a2_12Atom lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId
)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  reaches_pure_4th sp_sub_mod16 leBytes32_eq_u32ToBytesLE leBytes128_eq_u128ToBytesLE
  u32ToBytesLE_quad_eq u128ToBytesLE_bytesToU128LE roundKeys15_toList_eq roundKeys15At_eq_ptsTo
  uninit240_materialize_abi bind_regs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  aesRconWords bytesToU32LE u128OfU32sLE bytesToU128LE
  armv8SubWord armv8ExpandStep armv8ExpandKeyWords armv8PackRoundKeys
  armv8ExpandKey roundKeys15Bytes roundKeys15At
)

attribute [local irreducible] evalAesOp

/-- Short alias for the monomorphized `aes::armv8::expand::expand_key::<32, 15>` code atom. -/
abbrev armv8ExpandKeyAtom : AtomSep.ObjLink.CodeAtom :=
  rINvNtNtCsb7bNH8B6C8Z_3aes5armv86expand10expand_keyKj20_Kjf_ECs9gJywVhUl3q_13signal_cryptoAtom

/-- Short alias for the 40-byte `.rodata` `RCON` table atom (`[u32; 10]`). -/
abbrev aesRconAtom : AtomSep.ObjLink.ObjDataAtom :=
  lanon_b2e906ae7460179022d5dd0225b3d3a2_12Atom

/-! ## 1. `expandWords60At` 60-Word Stack Layout & 3-Slot Split/Fold -/

/-- Byte representation of 60 little-endian `u32` words (`240` B). -/
@[expose] def words60Bytes (ws : Vector (BitVec 32) 60) : List (BitVec 8) :=
  (ws.toList.map Arm64.leBytes32).flatten

/-- Flat 240-byte stack representation of the 60 `u32` words in `expand_key::<32, 15>`. -/
@[expose] def expandWords60At (base : BitVec 64) (ws : Vector (BitVec 32) 60) : SepProp :=
  ptsTo base .full (words60Bytes ws)

/-- Initial 60-word array `[key[0..8], 0, ..., 0]` materialized by the prologue. -/
@[expose] def armv8InitWords (keyBytes : List (BitVec 8)) : Vector (BitVec 32) 60 :=
  Vector.ofFn fun j : Fin 60 =>
    if j.val < 8 then bytesToU32LE keyBytes (4 * j.val) else 0#32

private theorem map_leBytes32_flatten_len (xs : List (BitVec 32)) :
    (xs.map Arm64.leBytes32).flatten.length = 4 * xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [Arm64.leBytes32, ih]; omega

private theorem words60_toList_chunks (ws : Vector (BitVec 32) 60) :
    words60Bytes ws = roundKeys15Bytes (armv8PackRoundKeys ws) := by
  have h60 : ws.toList = List.ofFn (fun i : Fin 60 => ws[i.val]) :=
    List.ext_getElem (by simp) (fun _ _ _ => by rw [List.getElem_ofFn]; rfl)
  rw [words60Bytes, h60, roundKeys15Bytes, roundKeys15_toList_eq]
  simp only [armv8PackRoundKeys, Vector.getElem_ofFn, Nat.reduceMul, Nat.reduceAdd,
    List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, leBytes32_eq_u32ToBytesLE,
    ← u32ToBytesLE_quad_eq, List.append_assoc]

theorem expandWords60At_eq_roundKeys15At (base : BitVec 64) (ws : Vector (BitVec 32) 60) :
    expandWords60At base ws = roundKeys15At base .full (armv8PackRoundKeys ws) := by
  rw [expandWords60At, roundKeys15At_eq_ptsTo, words60_toList_chunks]

private theorem ptsTo_key32_split {keyPtr : BitVec 64} {dq : Dfrac} {kb : List (BitVec 8)}
    (h : kb.length = 32) :
    ptsTo keyPtr dq kb =
      (ptsToU128 keyPtr dq (bytesToU128LE (kb.take 16)) ∗
       ptsToU128 (keyPtr + 16#64) dq (bytesToU128LE (kb.drop 16))) := by
  conv => lhs; rw [← List.take_append_drop 16 kb]
  rw [ptsTo_append (by simp [h]), show (kb.take 16).length = 16 by simp [h]]
  dsimp only [ptsToU128]
  rw [leBytes128_eq_u128ToBytesLE, leBytes128_eq_u128ToBytesLE,
      u128ToBytesLE_bytesToU128LE (by simp [h]), u128ToBytesLE_bytesToU128LE (by simp [h])]

private theorem prologue_stack15_eq_expandWords60At (b : BitVec 64) (kb : List (BitVec 8)) :
    (ptsToU128 b .full (bytesToU128LE (kb.take 16)) ∗
     ptsToU128 (b + 16#64) .full (bytesToU128LE (kb.drop 16)) ∗
     ptsToU128 (b + 32#64) .full 0#128 ∗ ptsToU128 (b + 48#64) .full 0#128 ∗
     ptsToU128 (b + 64#64) .full 0#128 ∗ ptsToU128 (b + 80#64) .full 0#128 ∗
     ptsToU128 (b + 96#64) .full 0#128 ∗ ptsToU128 (b + 112#64) .full 0#128 ∗
     ptsToU128 (b + 128#64) .full 0#128 ∗ ptsToU128 (b + 144#64) .full 0#128 ∗
     ptsToU128 (b + 160#64) .full 0#128 ∗ ptsToU128 (b + 176#64) .full 0#128 ∗
     ptsToU128 (b + 192#64) .full 0#128 ∗ ptsToU128 (b + 208#64) .full 0#128 ∗
     ptsToU128 (b + 224#64) .full 0#128) =
    expandWords60At b (armv8InitWords kb) := by
  rw [expandWords60At_eq_roundKeys15At]; dsimp only [roundKeys15At]
  have htake (off : Nat) (h : off + 4 ≤ 16) : bytesToU32LE (kb.take 16) off = bytesToU32LE kb off := by
    simp [bytesToU32LE, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : off < 16), List.getElem?_take_of_lt (by omega : off + 1 < 16),
      List.getElem?_take_of_lt (by omega : off + 2 < 16), List.getElem?_take_of_lt (by omega : off + 3 < 16)]
  have hdrop (off : Nat) : bytesToU32LE (kb.drop 16) off = bytesToU32LE kb (16 + off) := by
    simp [bytesToU32LE, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  have hrk0 : (armv8PackRoundKeys (armv8InitWords kb))[0] = bytesToU128LE (kb.take 16) := by
    simp [armv8PackRoundKeys, armv8InitWords, bytesToU128LE,
      htake 0 (by omega), htake 4 (by omega), htake 8 (by omega), htake 12 (by omega)]
  have hrk1 : (armv8PackRoundKeys (armv8InitWords kb))[1] = bytesToU128LE (kb.drop 16) := by
    simp [armv8PackRoundKeys, armv8InitWords, bytesToU128LE, hdrop]
  have hrkZ (r : Nat) (hr1 : 2 ≤ r) (hr2 : r < 15) : (armv8PackRoundKeys (armv8InitWords kb))[r] = 0#128 := by
    simp [armv8PackRoundKeys, armv8InitWords, show ¬ (4 * r < 8) by omega,
      show ¬ (4 * r + 1 < 8) by omega, show ¬ (4 * r + 2 < 8) by omega,
      show ¬ (4 * r + 3 < 8) by omega, show u128OfU32sLE 0#32 0#32 0#32 0#32 = 0#128 by decide]
  simp only [hrk0, hrk1]
  repeat rw [hrkZ _ (by decide) (by decide)]

private def expandWords60Rest (base : BitVec 64) (ws : Vector (BitVec 32) 60)
    (k : Fin 52) : SepProp :=
  ptsTo base .full ((ws.toList.take k.val).map Arm64.leBytes32).flatten ∗
  ptsTo (base + BitVec.ofNat 64 (4 * k.val + 4)) .full
    (((ws.toList.drop (k.val + 1)).take 6).map Arm64.leBytes32).flatten ∗
  ptsTo (base + BitVec.ofNat 64 (4 * k.val + 36)) .full
    ((ws.toList.drop (k.val + 9)).map Arm64.leBytes32).flatten

private theorem k_lsl2_eq (k : Fin 52) :
    (BitVec.ofNat 64 k.val <<< 2) = BitVec.ofNat 64 (4 * k.val) := by
  have hk := k.isLt; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega

private theorem expandWords60At_unfold_step (base : BitVec 64) (ws : Vector (BitVec 32) 60)
    (k : Fin 52) :
    expandWords60At base ws =
      (ptsToU32 (base + (BitVec.ofNat 64 k.val <<< 2)) .full ws[k.val] ∗
       ptsToU32 ((base + (BitVec.ofNat 64 k.val <<< 2)) + 28#64) .full ws[k.val + 7] ∗
       ptsToU32 ((base + (BitVec.ofNat 64 k.val <<< 2)) + 32#64) .full ws[k.val + 8] ∗
       expandWords60Rest base ws k) := by
  have hk := k.isLt; have hlen : ws.toList.length = 60 := by simp
  have h1 : ws.toList = ws.toList.take k.val ++ ([ws[k.val]] ++
      ((ws.toList.drop (k.val + 1)).take 6 ++
        ([ws[k.val + 7]] ++ ([ws[k.val + 8]] ++ ws.toList.drop (k.val + 9))))) := by
    have hd1 := List.drop_eq_getElem_cons (l := ws.toList) (i := k.val) (by omega)
    have hd7 := List.drop_eq_getElem_cons (l := ws.toList) (i := k.val + 7) (by omega)
    have hd8 := List.drop_eq_getElem_cons (l := ws.toList) (i := k.val + 8) (by omega)
    conv => lhs; rw [← List.take_append_drop k.val ws.toList, hd1]
    simp only [List.singleton_append, Vector.getElem_toList]; congr 2
    conv => lhs; rw [← List.take_append_drop 6 (ws.toList.drop (k.val + 1)), List.drop_drop,
      show k.val + 1 + 6 = k.val + 7 by omega, hd7, hd8]
    simp only [Vector.getElem_toList]
  dsimp only [expandWords60At, words60Bytes, expandWords60Rest, ptsToU32]
  conv => lhs; rw [h1]
  simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hl_pre : ((ws.toList.take k.val).map Arm64.leBytes32).flatten.length = 4 * k.val := by
    rw [map_leBytes32_flatten_len, List.length_take_of_le (by omega)]
  have hl_mid : (((ws.toList.drop (k.val + 1)).take 6).map Arm64.leBytes32).flatten.length = 24 := by
    rw [map_leBytes32_flatten_len, List.length_take_of_le (by simp [hlen]; omega)]
  have hl4 : ∀ w : BitVec 32, (Arm64.leBytes32 w).length = 4 := fun _ => rfl
  have hl_drop : ((ws.toList.drop (k.val + 9)).map Arm64.leBytes32).flatten.length = 4 * (60 - (k.val + 9)) := by
    rw [map_leBytes32_flatten_len, List.length_drop, hlen]
  rw [ptsTo_append (by simp only [List.length_append, hl_pre, hl_mid, hl4, hl_drop]; omega), hl_pre,
    ptsTo_append (by simp only [List.length_append, hl_mid, hl4, hl_drop]; omega), hl4,
    ptsTo_append (by simp only [List.length_append, hl_mid, hl4, hl_drop]; omega), hl_mid,
    ptsTo_append (by simp only [List.length_append, hl4, hl_drop]; omega), hl4,
    ptsTo_append (by simp only [hl4, hl_drop]; omega), hl4]
  simp only [k_lsl2_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, Nat.reduceAdd]; sep_perm

private theorem expandWords60At_fold_step (base : BitVec 64) (ws : Vector (BitVec 32) 60)
    (k : Fin 52) (v : BitVec 32) :
    (ptsToU32 (base + (BitVec.ofNat 64 k.val <<< 2)) .full ws[k.val] ∗
     ptsToU32 ((base + (BitVec.ofNat 64 k.val <<< 2)) + 28#64) .full ws[k.val + 7] ∗
     ptsToU32 ((base + (BitVec.ofNat 64 k.val <<< 2)) + 32#64) .full v ∗
     expandWords60Rest base ws k) =
    expandWords60At base (ws.setIfInBounds (k.val + 8) v) := by
  have hk := k.isLt
  rw [expandWords60At_unfold_step base (ws.setIfInBounds (k.val + 8) v) k]
  have hrest : expandWords60Rest base (ws.setIfInBounds (k.val + 8) v) k = expandWords60Rest base ws k := by
    dsimp only [expandWords60Rest]
    rw [Vector.toList_setIfInBounds, List.take_set_of_le (by omega),
      List.drop_set_of_lt (by omega : k.val + 8 < k.val + 9)]
    have hmid : ((ws.toList.set (k.val + 8) v).drop (k.val + 1)).take 6 =
        (ws.toList.drop (k.val + 1)).take 6 := by
      apply List.ext_getElem; · simp
      intro i hi1 _; have hi6 : i < 6 := by simp at hi1; omega
      simp [List.getElem_take, List.getElem_drop, show k.val + 8 ≠ k.val + 1 + i by omega]
    rw [hmid]
  have h0 : (ws.setIfInBounds (k.val + 8) v)[k.val] = ws[k.val] := by
    rw [Vector.getElem_setIfInBounds_ne]; omega
  have h7 : (ws.setIfInBounds (k.val + 8) v)[k.val + 7] = ws[k.val + 7] := by
    rw [Vector.getElem_setIfInBounds_ne]; omega
  rw [hrest, h0, h7]; simp

/-! ## 2. `RCON` `.rodata` Lookup & Pure Loop Arithmetic Lemmas -/

private theorem checkAesRconTable :
    (List.finRange 10).all (fun i =>
      (aesRconAtom.bytes.drop (4 * i.val)).take 4 == Arm64.leBytes32 (aesRconWords.getD i.val 0#32)) =
    true := by decide

private theorem roData_aesRcon_entry (pl : LinkPlacement) (idx : Nat) (hidx : idx < 10) :
    RODataAtomLoaded aesRconAtom pl ⊢
      ptsToU32 (pl.atomAddr aesRconAtom.id + BitVec.ofNat 64 (4 * idx)) .discarded
        (aesRconWords.getD idx 0#32) := by
  have hex := roDataAtomLoaded_extract_slice (atom := aesRconAtom) (pl := pl) (off := 4 * idx) (len := 4)
    (by change 4 * idx + 4 ≤ 40; omega) rfl rfl
  rwa [eq_of_beq (List.all_eq_true.mp checkAesRconTable ⟨idx, hidx⟩ (List.mem_finRange _))] at hex

private theorem k_inc_eq (k : Fin 52) :
    BitVec.ofNat 64 k.val + 1#64 = BitVec.ofNat 64 (k.val + 1) := by
  have hk := k.isLt; apply BitVec.eq_of_toNat_eq; simp

private theorem k_cmp52_iff (k : Fin 52) :
    (BitVec.ofNat 64 k.val + 1#64 == 52#64) = decide (k.val + 1 = 52) := by
  rw [k_inc_eq]; have hk := k.isLt
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by have := congrArg BitVec.toNat h; simp at this; omega,
         fun h => by rw [h]⟩

private theorem k_and7_eq (k : Fin 52) :
    ((BitVec.ofNat 64 k.val + 8#64) &&& 7#64).toNat = (k.val + 8) % 8 := by
  have hk := k.isLt
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k.val + 8 < 2 ^ 64),
    show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem k_mod8_eq4_iff (k : Fin 52) :
    ((BitVec.ofNat 64 k.val + 8#64) &&& 7#64 == 4#64) = decide ((k.val + 8) % 8 = 4) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [k_and7_eq] at this,
         fun h => BitVec.eq_of_toNat_eq (by rw [k_and7_eq, h]; rfl)⟩

private theorem k_mod8_ne0_iff (k : Fin 52) :
    (((BitVec.ofNat 64 k.val + 8#64) &&& 7#64) != 0#64) = decide ((k.val + 8) % 8 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, decide_eq_true_eq]
  exact ⟨fun h heq => h (BitVec.eq_of_toNat_eq (by rw [k_and7_eq, heq]; rfl)),
         fun h heq => h (by have := congrArg BitVec.toNat heq; rwa [k_and7_eq] at this)⟩

private theorem k_div8_eq0_false (k : Fin 52) :
    ((BitVec.ofNat 64 k.val + 8#64) >>> 3 == 0#64) = false := by
  have hk := k.isLt; rw [beq_eq_false_iff_ne]
  intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega

private theorem k_rcon_ea_eq (rconAddr : BitVec 64) (k : Fin 52) :
    (rconAddr + (((BitVec.ofNat 64 k.val + 8#64) >>> 3) <<< 2)) + 0xfffffffffffffffc#64 =
      rconAddr + BitVec.ofNat 64 (4 * ((k.val + 8) / 8 - 1)) := by
  rw [BitVec.add_assoc]; apply congrArg (rconAddr + ·)
  have hk := k.isLt; set q := (k.val + 8) / 8
  have hq : (BitVec.ofNat 64 k.val + 8#64) >>> 3 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hq]; have hq1 : 1 ≤ q := by omega
  have hq7 : q < 8 := by omega
  interval_cases q <;> decide

private theorem dup4s_zext32_eq (w : BitVec 32) :
    mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& 0xffffffff#128) =
      w ++ w ++ w ++ w := by
  have hmap : mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& 0xffffffff#128) =
      let x := ((w.zeroExtend 64).zeroExtend 128 &&& (BitVec.allOnes 32).setWidth 128) &&& (BitVec.allOnes 32).setWidth 128
      (((0#128 ||| (x <<< 0)) ||| (x <<< 32)) ||| (x <<< 64)) ||| (x <<< 96) := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hmap]; dsimp only; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp [h32, hi, show i < 64 by omega, show i < 96 by omega]
  · by_cases h64 : i < 64
    · simp [h32, h64, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
        show i - 32 < 128 by omega, show i < 96 by omega]
    · by_cases h96 : i < 96
      · simp [h32, h64, h96, hi, show ¬ (i - 32 < 32) by omega, show i - 32 < 64 by omega,
          show i - 64 < 32 by omega, show i - 64 < 64 by omega, show i - 64 < 128 by omega,
          show i - 32 - 32 = i - 64 by omega]
      · simp [h32, h64, h96, hi, show ¬ (i - 32 < 32) by omega, show ¬ (i - 64 < 32) by omega,
          show i - 96 < 32 by omega, show i - 96 < 64 by omega, show i - 96 < 128 by omega,
          show ¬ (i - 32 - 32 < 32) by omega, show i - 32 - 32 - 32 = i - 96 by omega]

private theorem trunc32_aese_dup_eq (w : BitVec 32) :
    (evalAesOp .AESE
      (mapSimdLanes true 32 0#128 (fun _ => (w.zeroExtend 64).zeroExtend 128 &&& 0xffffffff#128))
      0#128).truncate 32 = armv8SubWord w := by rw [dup4s_zext32_eq]; rfl

private theorem trunc32_xor_zext64 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]

private def expandRemWords (ws : Vector (BitVec 32) 60) : (rem : Nat) → rem ≤ 52 → Vector (BitVec 32) 60
  | 0, _ => ws
  | rem + 1, _ => expandRemWords (armv8ExpandStep ws ⟨52 - (rem + 1), by omega⟩) rem (by omega)

private def expandPrefixWords (ws : Vector (BitVec 32) 60) : (n : Nat) → n ≤ 52 → Vector (BitVec 32) 60
  | 0, _ => ws
  | n + 1, _ => armv8ExpandStep (expandPrefixWords ws n (by omega)) ⟨n, by omega⟩

private theorem expandRemWords_52_eq (keyBytes : List (BitVec 8)) :
    expandRemWords (armv8InitWords keyBytes) 52 (Nat.le_refl 52) = armv8ExpandKeyWords keyBytes := by
  have hpre : ∀ (n : Nat) (hn : n ≤ 52) (ws : Vector (BitVec 32) 60),
      expandPrefixWords ws n hn = Fin.foldl n (fun acc (j : Fin n) => armv8ExpandStep acc ⟨j.val, by omega⟩) ws := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro hn ws; rw [Fin.foldl_succ_last]; dsimp only [expandPrefixWords, Fin.val_last, Fin.val_castSucc]
      rw [ih (by omega) ws]
  have hrem (ws : Vector (BitVec 32) 60) : ∀ (rem : Nat) (hle : rem ≤ 52),
      expandRemWords (expandPrefixWords ws (52 - rem) (by omega)) rem hle = expandPrefixWords ws 52 (Nat.le_refl 52) := by
    intro rem; induction rem with
    | zero => intros; rfl
    | succ rem ih =>
      intro hle; dsimp only [expandRemWords]
      rw [show armv8ExpandStep (expandPrefixWords ws (52 - (rem + 1)) (by omega)) ⟨52 - (rem + 1), by omega⟩ =
          expandPrefixWords ws (52 - rem) (by omega) by
        obtain ⟨m, hm1, hm2⟩ : ∃ m, 52 - (rem + 1) = m ∧ 52 - rem = m + 1 := ⟨52 - (rem + 1), rfl, by omega⟩
        simp only [hm1, hm2]; rfl]
      exact ih (by omega)
  exact (hrem _ 52 (Nat.le_refl 52)).trans (hpre 52 (Nat.le_refl 52) _)

/-! ## 3. `AbiSpec` Contracts & Verification of `expand_key::<32, 15>` (`65` Reachable Insns) -/

/-- `AbiSpec` for `expand_key::<32, 15>` over initialized `roundKeys15At outPtr .full oldOut`. -/
@[expose] def armv8ExpandKey15Spec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (oldOut : Vector (BitVec 128) 15) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
    (roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = outPtr⌝ ∗
    (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

/-- `AbiSpec` for `expand_key::<32, 15>` over uninitialized `ptsToUninit outPtr 240`. -/
@[expose] def armv8ExpandKey15UninitSpec (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = keyPtr ∧ keyBytes.length = 32⌝ ∗
    (ptsToUninit outPtr 240 ∗ ptsTo keyPtr dqKey keyBytes)
  post := fun _ rb' =>
    ⌜rb'.x0 = outPtr⌝ ∗
    (roundKeys15At outPtr .full (armv8ExpandKey keyBytes) ∗ ptsTo keyPtr dqKey keyBytes)

#derive_abi_frames armv8ExpandKey15UninitSpec

/-- Persistent context for `expand_key::<32, 15>`: code atom + `.rodata` `RCON` table. -/
@[expose] def Armv8ExpandKeyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded armv8ExpandKeyAtom pl ∗ RODataAtomLoaded aesRconAtom pl

instance instSepPersistentArmv8ExpandKeyCtx (pl : LinkPlacement) :
    SepPersistent (Armv8ExpandKeyCtx pl) := by unfold Armv8ExpandKeyCtx; infer_instance

private theorem dup_roData_rcon {pl : LinkPlacement} {A B C R : SepProp} (k : Fin 52) :
    (A ∗ B ∗ C ∗ RODataAtomLoaded aesRconAtom pl ∗ R) ⊢
      (A ∗ B ∗ C ∗ RODataAtomLoaded aesRconAtom pl ∗
        ptsToU32
          ((pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId +
              (((BitVec.ofNat 64 k.val + 8#64) >>> 3) <<< 2)) + 0xfffffffffffffffc#64)
          .discarded (aesRconWords.getD ((k.val + 8) / 8 - 1) 0#32) ∗ R) := by
  have hk := k.isLt
  have hent := roData_aesRcon_entry pl ((k.val + 8) / 8 - 1) (by omega)
  rw [← k_rcon_ea_eq (pl.atomAddr aesRconAtom.id) k] at hent
  have hdup := Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded aesRconAtom pl)))
    (sepConj_mono_right _ hent)
  exact Entails.trans (sepConj_mono_right A (sepConj_mono_right B
    (sepConj_mono_right C (sepConj_mono_left R hdup)))) (by sep_perm)

local macro "exp_loop_cont " h:ident "," hcont:ident "," hcs:ident "," v:term "," hset:term : tactic =>
  `(tactic| (
    refine bind_regs fun rbNext hrb => ?_
    have $h:ident := $hcont:ident $v:term $hset:term rbNext
      ⟨by rw [hrb], by rw [hrb], by rw [hrb], by rw [hrb], by rw [hrb], by rw [hrb],
       by rw [hrb]; cases $hcs:ident; constructor <;> assumption⟩))

private theorem expandKey_loop_epilogue (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (outPtr keyPtr : BitVec 64) (dqKey : Dfrac)
    (keyBytes : List (BitVec 8)) (oldOut : Vector (BitVec 128) 15)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 256 ≤ rb0.sp.toNat) :
    ∀ (rem : Nat) (hle : rem ≤ 52) (ws : Vector (BitVec 32) 60) (rbL : MachineRegs),
      rbL.sp = rb0.sp - 256#64 → rbL.x0 = outPtr → rbL.x8 = BitVec.ofNat 64 (52 - rem) →
      rbL.x9 = rb0.sp - 256#64 →
      rbL.x10 = pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId →
      rbL.simd.v0 = 0#128 →
      CalleeSavedPreserved rb0 { rbL with sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 } →
      Reaches onExit
        (pl.atomAddr armv8ExpandKeyAtom.id + (if rem = 0 then 0xac#64 else 0x6c#64))
        (Armv8ExpandKeyCtx pl ∗ regsOwn rbL ∗ StackBelow (rb0.sp - 256#64) 0 ∗
          expandWords60At (rb0.sp - 256#64) ws ∗
          ptsToU64 ((rb0.sp - 256#64) + 240#64) .full rb0.x29 ∗
          ptsToU64 ((rb0.sp - 256#64) + 248#64) .full rb0.x30 ∗
          roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 256 ∗
            (⌜rb'.x0 = outPtr⌝ ∗
              (roundKeys15At outPtr .full (armv8PackRoundKeys (expandRemWords ws rem hle)) ∗
               ptsTo keyPtr dqKey keyBytes))) := by
  intro rem; have _hsp_sub := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  induction rem with
  | zero =>
    intro _ ws rbL hspL hx0 _ _ _ _ _
    rw [show rbL = { rbL with sp := rb0.sp - 256#64, x0 := outPtr } by
      cases rbL; dsimp only at hspL hx0; subst hspL hx0; rfl]
    dsimp only [↓reduceIte, expandRemWords]; rw [expandWords60At_eq_roundKeys15At]
    dsimp only [roundKeys15At, Armv8ExpandKeyCtx]; sym_steps; sym_stack_free; sym_ret
  | succ rem ih =>
    intro hle ws rbL hspL hx0 hx8 hx9 hx10 hv0 hcs
    let k : Fin 52 := ⟨52 - (rem + 1), by omega⟩
    change rbL.x8 = BitVec.ofNat 64 k.val at hx8
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show rbL =
        { rbL with
          sp := rb0.sp - 256#64, x0 := outPtr, x8 := BitVec.ofNat 64 k.val,
          x9 := rb0.sp - 256#64,
          x10 := pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId,
          simd := { rbL.simd with v0 := 0#128 } } by
      cases rbL; cases ‹AtomSep.SimdRegs›
      dsimp only at hspL hx0 hx8 hx9 hx10 hv0; subst hspL hx0 hx8 hx9 hx10 hv0; rfl,
      expandWords60At_unfold_step (rb0.sp - 256#64) ws k]
    have hcont (v : BitVec 32) (hset : ws.setIfInBounds (k.val + 8) v = armv8ExpandStep ws k)
        (rbNext : MachineRegs)
        (hrb : rbNext.sp = rb0.sp - 256#64 ∧ rbNext.x0 = outPtr ∧
          rbNext.x8 = BitVec.ofNat 64 k.val + 1#64 ∧ rbNext.x9 = rb0.sp - 256#64 ∧
          rbNext.x10 = pl.atomAddr lanon_b2e906ae7460179022d5dd0225b3d3a2_12AtomId ∧
          rbNext.simd.v0 = 0#128 ∧
          CalleeSavedPreserved rb0 { rbNext with sp := rb0.sp, x29 := rb0.x29, x30 := rb0.x30 }) :
        Reaches onExit (pl.atomAddr armv8ExpandKeyAtom.id + (if rem = 0 then 0xac#64 else 0x6c#64))
          (CodeAtomLoaded armv8ExpandKeyAtom pl ∗ RODataAtomLoaded aesRconAtom pl ∗ regsOwn rbNext ∗
            StackBelow (rb0.sp - 256#64) 0 ∗
            ptsToU32 (rb0.sp - 256#64 + (BitVec.ofNat 64 k.val <<< 2)) .full ws[k.val] ∗
            ptsToU32 ((rb0.sp - 256#64 + (BitVec.ofNat 64 k.val <<< 2)) + 28#64) .full ws[k.val + 7] ∗
            ptsToU32 ((rb0.sp - 256#64 + (BitVec.ofNat 64 k.val <<< 2)) + 32#64) .full v ∗
            expandWords60Rest (rb0.sp - 256#64) ws k ∗
            ptsToU64 ((rb0.sp - 256#64) + 240#64) .full rb0.x29 ∗
            ptsToU64 ((rb0.sp - 256#64) + 248#64) .full rb0.x30 ∗
            roundKeys15At outPtr .full oldOut ∗ ptsTo keyPtr dqKey keyBytes) _ :=
      Reaches.mono_pre (by
          rw [← hset, ← expandWords60At_fold_step (rb0.sp - 256#64) ws k v]
          dsimp only [Armv8ExpandKeyCtx]; sep_perm)
        (ih (by omega) (armv8ExpandStep ws k) rbNext hrb.1 hrb.2.1
          (by rw [hrb.2.2.1, k_inc_eq]; dsimp [k]; congr 1; omega)
          hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 hrb.2.2.2.2.2.2)
    dsimp only [Armv8ExpandKeyCtx]; sym_steps
    sym_branch hb4
    · rw [k_mod8_eq4_iff k, decide_eq_true_eq] at hb4; sym_steps
      sym_branch hb52
      · rw [k_cmp52_iff k, decide_eq_true_eq] at hb52; have := k.isLt; omega
      · have hnot52 : rem ≠ 0 := by intro hr0; subst hr0; dsimp [k] at hb4; omega
        simp only [trunc32_aese_dup_eq, trunc32_xor_zext64]
        exp_loop_cont h, hcont, hcs, (ws[k.val] ^^^ armv8SubWord ws[k.val + 7]),
          (by dsimp only [armv8ExpandStep]; simp [hb4])
        simp only [hnot52, ↓reduceIte] at h; exact Reaches.mono_pre (by sep_perm) h
    · rw [k_mod8_eq4_iff k, decide_eq_false_iff_not] at hb4
      sym_branch hbnz
      · rw [k_mod8_ne0_iff k, decide_eq_true_eq] at hbnz; sym_steps
        simp only [trunc32_xor_zext64]
        have hset : ws.setIfInBounds (k.val + 8) (ws[k.val] ^^^ ws[k.val + 7]) = armv8ExpandStep ws k := by
          dsimp only [armv8ExpandStep]; simp only [hb4, hbnz, ↓reduceIte]
        sym_branch hb52
        · rw [k_cmp52_iff k, decide_eq_true_eq] at hb52
          have hr0 : rem = 0 := by dsimp [k] at hb52; omega
          subst hr0; exp_loop_cont h, hcont, hcs, _, hset; exact Reaches.mono_pre (by sep_perm) h
        · rw [k_cmp52_iff k, decide_eq_false_iff_not] at hb52
          have hnot52 : rem ≠ 0 := by dsimp [k] at hb52; omega
          exp_loop_cont h, hcont, hcs, _, hset
          simp only [hnot52, ↓reduceIte] at h; exact Reaches.mono_pre (by sep_perm) h
      · rw [k_mod8_ne0_iff k, decide_eq_false_iff_not] at hbnz
        have hmod0 : (k.val + 8) % 8 = 0 := Classical.not_not.mp hbnz
        sym_steps; sym_branch hb_div0
        · change ((BitVec.ofNat 64 k.val + 8#64) >>> 3 == 0#64) = true at hb_div0
          rw [k_div8_eq0_false k] at hb_div0; exact Bool.noConfusion hb_div0
        · refine Reaches.mono_pre (dup_roData_rcon (pl := pl) k) ?_
          sym_steps to 0x68; sym_branch hb52
          · rw [k_cmp52_iff k, decide_eq_true_eq] at hb52; have := k.isLt; omega
          · have hnot52 : rem ≠ 0 := by intro hr0; subst hr0; dsimp [k] at hmod0; omega
            simp only [trunc32_aese_dup_eq, trunc32_xor_zext64]
            exp_loop_cont h, hcont, hcs,
              (ws[k.val] ^^^ (aesRconWords.getD ((k.val + 8) / 8 - 1) 0#32 ^^^
                (armv8SubWord ws[k.val + 7]).rotateRight 8)),
              (by dsimp only [armv8ExpandStep]; simp only [hmod0, Nat.reduceEqDiff, ↓reduceIte])
            simp only [hnot52, ↓reduceIte] at h
            exact Reaches.mono_pre (by sep_cancel) h

/-- `armv8ExpandKeyAtom` satisfies `armv8ExpandKey15Spec` (`0-sorry`). -/
theorem armv8_expand_key15_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (oldOut : Vector (BitVec 128) 15) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) (Armv8ExpandKeyCtx pl)
      (armv8ExpandKey15Spec outPtr keyPtr dqKey keyBytes oldOut) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [armv8ExpandKey15Spec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hkey⟩ => ?_
  rw [show rb0 = { rb0 with x0 := outPtr, x1 := keyPtr } by
    cases rb0; dsimp only at hx0 hx1; subst hx0 hx1; rfl, ptsTo_key32_split hkey]
  dsimp only [Armv8ExpandKeyCtx]; sym_stack_alloc 256; sym_block to 0x6c
  refine bind_regs fun rbInit hrb => ?_
  have hloop := expandKey_loop_epilogue onExit pl { rb0 with x0 := outPtr, x1 := keyPtr }
    outPtr keyPtr dqKey keyBytes oldOut hsp0 ‹256 ≤ _› 52 (Nat.le_refl 52) (armv8InitWords keyBytes)
    rbInit (by rw [hrb]) (by rw [hrb]) (by rw [hrb]) (by rw [hrb]) (by rw [hrb]) (by rw [hrb])
    (by rw [hrb]; constructor <;> rfl)
  rw [expandRemWords_52_eq keyBytes, ptsTo_key32_split hkey] at hloop
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hloop
  refine Reaches.mono_pre ?_ hloop
  have hstp (p : BitVec 64) (a b : BitVec 128) :
      ptsTo p .full (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
        (ptsToU128 p .full a ∗ ptsToU128 (p + 16#64) .full b) := by
    rw [ptsTo_append (by change 16 + 16 ≤ 2 ^ 64; decide),
      show (Arm64.leBytes128 a).length = 16 from rfl]; rfl
  have hstp64 (p : BitVec 64) (a b : BitVec 64) :
      ptsTo p .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
        (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show (Arm64.leBytes64 a).length = 8 from rfl]; rfl
  have hstr (p : BitVec 64) (a : BitVec 128) : ptsTo p .full (Arm64.leBytes128 a) = ptsToU128 p .full a := rfl
  simp only [hstp, hstp64, hstr, BitVec.add_assoc]
  rw [← prologue_stack15_eq_expandWords60At (rb0.sp - 256#64) keyBytes]
  dsimp only [Armv8ExpandKeyCtx]; sep_perm

/-- `armv8ExpandKeyAtom` satisfies `armv8ExpandKey15UninitSpec` (`0-sorry`). -/
theorem armv8_expand_key15_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr armv8ExpandKeyAtom.id) (Armv8ExpandKeyCtx pl)
      (armv8ExpandKey15UninitSpec outPtr keyPtr dqKey keyBytes) :=
  uninit240_materialize_abi fun oldOut =>
    armv8_expand_key15_atom_ok onExit pl outPtr keyPtr dqKey keyBytes oldOut

end LibsignalBinary.Proofs.Crypto.Aes.Armv8Expand
