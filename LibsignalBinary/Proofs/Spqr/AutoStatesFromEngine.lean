/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbOk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbPack -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# Shared `States::from_pb` Arm Engine (`AutoStatesFromEngine`)

Consolidates pure BitVec/byte/slice reassembly lemmas, `OptEncHeap`/`OptAuthHeap`/`ByteVecHeap`/
`OptProtoAuthHeap` unpack/repack combinators, `IteBuf`/`VecProps`, and `ptsTo`/`bupd` helpers
used across `StatesFromPbV2*` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_mono bupd_trans bupd_frame_l bupd_frame_r)
open AtomSep.Pure (readSlice readSlice_length)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder
  pbToProtoPolyEncoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (leBytes64_length ptsTo_leBytes64_pair
  add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (forget_u64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 ProtoPolyEncHeap
  unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append x28_bytes7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190)

/-! ## 1. Separation-Logic & `bupd` Combinators -/

theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))

theorem bupd_uninit_pts (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

theorem bupd_uninit_u8 (addr : BitVec 64) (b : BitVec 8) :
    ptsToU8 addr .full b ⊢ |==> ptsToUninit addr 1 :=
  bupd_uninit_pts addr [b] 1 rfl

theorem bupd_uninit_pair (addr : BitVec 64) {P Q : SepProp} (m n k : Nat)
    (hp : P ⊢ |==> ptsToUninit addr m) (hq : Q ⊢ |==> ptsToUninit (addr + BitVec.ofNat 64 m) n)
    (hk : m + n = k := by decide) (h64 : k ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit addr k := by
  subst hk
  exact Entails.trans (bupd_sep hp hq) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm))

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem merge_uninit_off {base : BitVec 64} (o1 o2 n1 n2 : Nat)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

/-! ## 2. Shared Pure BitVec, Byte, & Slice Reassembly Lemmas -/

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem zext64_trunc8 (b : BitVec 8) : (BitVec.zeroExtend 64 b).truncate 8 = b := by bv_omega

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.zeroExtend, hi, show i < 32 by omega]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem zext_trunc8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice bs off 1).getD 0 0#8))] = readSlice bs off 1 := by
  rw [zext64_trunc8]; exact byte_getD_readSlice1 bs off h

theorem leBytes32_zext8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).getD 0 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 bs off h

theorem u64_reassemble_0680 (w : BitVec 64) :
    BitVec.zeroExtend 64 ((readSlice (leBytes64 w) 0 1).getD 0 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
            (((readSlice (leBytes64 w) 7 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) = w := by
  dsimp only [leBytes64, readSlice, List.drop, List.take, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, word16OfBytesLE, word32OfBytesLE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  have h8 : i / 8 < 8 := by omega
  interval_cases hq : i / 8 <;> (
    repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (first | rw [Bool.false_or] | rw [Bool.or_false])
    all_goals first | omega | rfl | (apply congrArg; omega))

theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 |||
      (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  have hz1 : ∀ i : Nat, w32.getLsbD (32 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : ∀ i : Nat, w32.getLsbD (48 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : ∀ i : Nat, w16.getLsbD (48 + i - 32) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    repeat (first
      | rw [hz1] | rw [hz2] | rw [hz3]
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
            (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts
    (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0)
    ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    have hl : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

theorem pack_x28_bytes7_slices (b4 b2 : List (BitVec 8)) (b1 : BitVec 8)
    (hb4 : b4.length = 4) (hb2 : b2.length = 2) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE b4 0) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE b2 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32))).take 7 = b4 ++ b2 ++ [b1] := by
  rw [x28_word_eq, ← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts (word32OfBytesLE b4 0) (word16OfBytesLE b2 0) b1
  rw [ht32, ht16, ht8, AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
    AtomSep.Pure.leBytes16_word16OfBytesLE (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hb4), List.take_of_length_le (Nat.le_of_eq hb2)]

/-! ## 3. Shared `VecProps`, `IteBuf`, `OptEncHeap`, `OptAuthHeap`, & Relocation Helpers -/

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt w22 src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    iStart as ⟨%tail, %hp, h0, ht⟩
    iExists vecNoneNicheWord; iExists tail
    iSplitL []; · iPureIntro; exact hp
    iSplitL [h0]; · iExact h0
    iSplitL [ht]; · iExact ht
    iPureIntro; rfl
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    iStart as h
    iDestruct (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) with [h] as
      ⟨%cap0, %mid44, %pad4, %hp, hc0, hmid, hpad, hheap⟩
    rcases hp with ⟨hbnd, hc0_63, hmid_len, hpad_len⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid_len, hpad_len]), hmid_len,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    iExists (BitVec.ofNat 64 cap0); iExists (mid44 ++ pad4)
    iSplitL []; · iPureIntro; exact ⟨hbnd, by simp [hmid_len, hpad_len]⟩
    iSplitL [hc0]; · iExact hc0
    iSplitL [hmid hpad]; · rw [hm]; iFrame!
    iExists cap0
    rw [List.take_append_of_le_length (Nat.le_of_eq hmid_len.symm),
      List.take_of_length_le (Nat.le_of_eq hmid_len)]
    iSplitL []; · iPureIntro; exact ⟨hc0_63, rfl⟩
    iExact hheap

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) w22 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]
  iStart as [hw [hsrc ⟨%cap0, %hp, hheap⟩]]
  rcases hp with ⟨_, rfl⟩
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  have hsp : ptsTo (dst + 8#64) .full src48 =
      (ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44)) := by
    conv_lhs => rw [← List.take_append_drop 44 src48]
    rw [ptsTo_append (by simp [ht44, hd4]), ht44,
      show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  iDestruct (Entails.of_eq hsp) with [hsrc] as [ht hp4]
  iApply (repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4); iFrame!

@[expose] def OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some a =>
    ∃ₛ capRk : Nat, ∃ₛ capMk : Nat,
      ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
        w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
        w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
      IteBuf m w1 a.rootKey capRk ∗ IteBuf m w4 a.macKey capMk

@[expose] def ByteVecHeap (block : BitVec 64 → Nat → SepProp)
    (bs hdr24 : List (BitVec 8)) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜hdr24 = leBytes64 (BitVec.ofNat 64 cap) ++
        (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∧
      bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    (if cap = 0 then emp
     else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
       block bufPtr cap)

theorem unpack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ hdr16 : List (BitVec 8),
        ⌜cap < 2 ^ 63 ∧ hdr16.length = 16⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 8#64) .full hdr16 ∗
        ByteVecHeap block bs (leBytes64 (BitVec.ofNat 64 cap) ++ hdr16) := by
  unfold SpqrByteVecOwn ByteVecHeap
  simp only [↓reduceIte]
  iStart as ⟨%cap, %bufPtr, %hp, hc, hb, hl, hbuf⟩
  rcases hp with ⟨_, hle, hc63, hne, hbnd⟩
  set hdr16 := leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)
  have h16 : (ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length)) = ptsTo (ptr + 8#64) .full hdr16 := by
    rw [ptsTo_leBytes64_pair, show (ptr + 8#64) + 8#64 = ptr + 16#64 by rw [BitVec.add_assoc]; rfl]
  iExists cap; iExists hdr16
  iSplitL []; · iPureIntro; exact ⟨hc63, by simp [hdr16]⟩
  iSplitL [hc]; · iExact hc
  iSplitL [hb hl]; · rw [← h16]; iFrame!
  iExists cap; iExists bufPtr
  iSplitL []; · iPureIntro; exact ⟨rfl, hle, hc63, hne, hbnd⟩
  iExact hbuf

theorem unpack_byteVecOwn24 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ hdr24 : List (BitVec 8),
        ⌜hdr24.length = 24⌝ ∗ ptsTo ptr .full hdr24 ∗ ByteVecHeap block bs hdr24 := by
  iStart as h
  iDestruct (unpack_byteVecOwn block ptr bs) with [h] as ⟨%cap, %hdr16, %hp, hc, h16, hheap⟩
  set hdr24 := leBytes64 (BitVec.ofNat 64 cap) ++ hdr16
  have hm : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full hdr16) =
      ptsTo ptr .full hdr24 := by
    rw [ptsTo_append (by simp [hp.2]), leBytes64_length]; rfl
  iExists hdr24; iSplitL []; · iPureIntro; simp [hdr24, hp.2]
  iSplitL [hc h16]; · rw [← hm]; iFrame!
  iExact hheap

theorem repack_byteVecOwn (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (bs hdr24 : List (BitVec 8)) (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo dst .full hdr24 ∗ ByteVecHeap block bs hdr24) ⊢
      SpqrByteVecOwn block dst .full bs := by
  unfold ByteVecHeap SpqrByteVecOwn
  simp only [↓reduceIte]
  iStart as [hpts ⟨%cap, %bufPtr, %hp, hbuf⟩]
  rcases hp with ⟨rfl, hle, hc63, hne, hbnd⟩
  have hsp : ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap) ++
      (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 bs.length))) =
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [ptsTo_append (by simp), leBytes64_length, ptsTo_leBytes64_pair,
      show (dst + 8#64) + 8#64 = dst + 16#64 by rw [BitVec.add_assoc]; rfl]; rfl
  iDestruct (Entails.of_eq hsp) with [hpts] as [h0 [h1 h2]]
  iExists cap; iExists bufPtr
  iSplitL []; · iPureIntro; exact ⟨hdst, hle, hc63, hne, hbnd⟩
  iFrame!

@[expose] def OptProtoAuthHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail40 : List (BitVec 8),
      ⌜tail40.length = 40 ∧ bs48 = leBytes64 vecNoneNicheWord ++ tail40⌝
  | some a =>
    ∃ₛ rk24 mk24 : List (BitVec 8),
      ⌜rk24.length = 24 ∧ mk24.length = 24 ∧ bs48 = rk24 ++ mk24⌝ ∗
      ByteVecHeap block a.rootKey rk24 ∗ ByteVecHeap block a.macKey mk24

theorem unpack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ bs48 : List (BitVec 8),
        ⌜bs48.length = 48⌝ ∗ ptsTo ptr .full bs48 ∗ OptProtoAuthHeap block opt bs48 := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    iStart as ⟨%tail40, %hp, h0, ht⟩
    set bs48 := leBytes64 vecNoneNicheWord ++ tail40
    have hm : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail40) =
        ptsTo ptr .full bs48 := by
      rw [ptsTo_append (by simp [hp.2]), leBytes64_length]; rfl
    iExists bs48; iSplitL []; · iPureIntro; simp [bs48, hp.2]
    iSplitL [h0 ht]; · rw [← hm]; iFrame!
    iExists tail40; iPureIntro; exact ⟨hp.2, rfl⟩
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    iStart as [%h48 [hrk hmk]]
    iDestruct (unpack_byteVecOwn24 block ptr a.rootKey) with [hrk] as ⟨%rk24, %hrk24, hrkP, hrkH⟩
    iDestruct (unpack_byteVecOwn24 block (ptr + 24#64) a.macKey) with [hmk] as ⟨%mk24, %hmk24, hmkP, hmkH⟩
    have hm : (ptsTo ptr .full rk24 ∗ ptsTo (ptr + 24#64) .full mk24) = ptsTo ptr .full (rk24 ++ mk24) := by
      rw [ptsTo_append (by omega), hrk24]
    iExists (rk24 ++ mk24); iSplitL []; · iPureIntro; simp [hrk24, hmk24]
    iSplitL [hrkP hmkP]; · rw [← hm]; iFrame!
    iExists rk24; iExists mk24
    iSplitL []; · iPureIntro; exact ⟨hrk24, hmk24, rfl⟩
    iFrame!

theorem repack_optProtoAuth (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (opt : Option ProtoAuthenticator) (bs48 : List (BitVec 8))
    (hdst : dst.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo dst .full bs48 ∗ OptProtoAuthHeap block opt bs48) ⊢
      OptProtoAuthenticatorOwn block dst .full opt := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, OptProtoAuthHeap]
    iStart as [hpts ⟨%tail40, %hp⟩]
    rcases hp with ⟨ht40, rfl⟩
    have hsp : ptsTo dst .full (leBytes64 vecNoneNicheWord ++ tail40) =
        (ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail40) := by
      rw [ptsTo_append (by simp [ht40]), leBytes64_length]; rfl
    iDestruct (Entails.of_eq hsp) with [hpts] as [h0 ht]
    iExists tail40; iSplitL []; · iPureIntro; exact ⟨hdst, ht40⟩
    iFrame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptProtoAuthHeap]
    iStart as [hpts ⟨%rk24, %mk24, %hp, hrkH, hmkH⟩]
    rcases hp with ⟨hrk24, hmk24, rfl⟩
    have hsp : ptsTo dst .full (rk24 ++ mk24) =
        (ptsTo dst .full rk24 ∗ ptsTo (dst + 24#64) .full mk24) := by
      rw [ptsTo_append (by omega), hrk24]
    iDestruct (Entails.of_eq hsp) with [hpts] as [hrkP hmkP]
    iSplitL []; · iPureIntro; exact hdst
    iSplitL [hrkP hrkH]
    · iApply (repack_byteVecOwn block dst a.rootKey rk24 (by omega)); iFrame!
    · iApply (repack_byteVecOwn block (dst + 24#64) a.macKey mk24 (add_ofNat_bound hdst (by decide))); iFrame!

/-! ## 4. Shared `PolyEncoder` Copy, Unpack, & `Ok` Staging Combinators -/

theorem split_s770_enc392 (sp0 : BitVec 64) (tag : BitVec 64) (src392 : List (BitVec 8))
    (h392 : src392.length = 392) :
    (ptsToU64 (sp0 + 0x770#64) .full tag ∗
      ptsTo (sp0 + 0x778#64) .full src392 ∗
      ptsToUninit (sp0 + 0x900#64) 0x10) ⊢
    |==> (ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) ∗
      ptsToUninit (sp0 + 0x798#64) 0x178) := by
  have hsp : ptsTo (sp0 + 0x778#64) .full src392 =
      (ptsTo (sp0 + 0x778#64) .full (src392.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (src392.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 src392]
    rw [ptsTo_append (by simp [h392]), show (src392.take 32).length = 32 by simp [List.length_take, h392],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  have h770 : (ptsToU64 (sp0 + 0x770#64) .full tag ∗ ptsTo (sp0 + 0x778#64) .full (src392.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 tag ++ src392.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, h392]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  rw [hsp]
  iStart as [htag [[ht hd] hu]]
  iMod (bupd_uninit_pts (sp0 + 0x798#64) (src392.drop 32) 0x168 (by simp [List.length_drop, h392])) with [hd] as hdu
  iModIntro
  iSplitL [htag ht]; · rw [← h770]; iFrame!
  rw [← merge_uninit_off (base := sp0) 0x798 0x900 0x168 0x10]; iFrame!

theorem enc392_sretBytes_eq (rb : MachineRegs) (bbc s250 s360 src392 : List (BitVec 8))
    (h392 : src392.length = 392)
    (hx9 : rb.x9 = word64OfBytesLE (readSlice src392 0x00 8) 0)
    (hx12 : rb.x12 = word64OfBytesLE (readSlice src392 0x08 8) 0)
    (hx30 : rb.x30 = word64OfBytesLE (readSlice src392 0x10 8) 0)
    (hx16 : rb.x16 = word64OfBytesLE (readSlice src392 0x18 8) 0)
    (hx7 : rb.x7 = word64OfBytesLE (readSlice src392 0x20 8) 0)
    (hx13 : rb.x13 = word64OfBytesLE (readSlice src392 0x28 8) 0)
    (hx15 : rb.x15 = word64OfBytesLE (readSlice src392 0x30 8) 0)
    (hx1 : rb.x1 = word64OfBytesLE (readSlice src392 0x38 8) 0)
    (hx0 : rb.x0 = word64OfBytesLE (readSlice src392 0x40 8) 0)
    (hx3 : rb.x3 = word64OfBytesLE (readSlice src392 0x48 8) 0)
    (hx6 : rb.x6 = BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8))
    (hx28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (readSlice src392 0x51 4) 0) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (word16OfBytesLE (readSlice src392 0x55 2) 0) |||
          BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice src392 0x57 1).getD 0 0#8) <<< 16))) <<< 32)
    (hv3 : rb.simd.v3 = word128OfBytesLE (readSlice src392 0x58 16) 0)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8))
    (hs360_r15 : readSlice s360 0x20 15 = readSlice src392 0x69 15)
    (hx4 : rb.x4 = word64OfBytesLE (readSlice src392 0x78 8) 0)
    (hbbc : [bbc.getD 0 0#8] = readSlice src392 0x80 1)
    (hs360_t23 : s360.take 23 = readSlice src392 0x81 23)
    (hs250_d : s250.drop 0x20 = readSlice src392 0x98 0xe8)
    (hx5 : rb.x5 = word64OfBytesLE (readSlice src392 0x180 8) 0) :
    sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = src392 := by
  dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0, hx3, hx6, hx28, hv3, hx21, hx4, hx5,
    leBytes64_word64_readSlice8 src392 0x00 (by omega), leBytes64_word64_readSlice8 src392 0x08 (by omega),
    leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
    leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
    leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
    leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
    zext_trunc8_slice1 src392 0x50 (by omega), x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega),
    leBytes128_word128_readSlice16 src392 0x58 (by omega), zext_trunc8_slice1 src392 0x68 (by omega),
    hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
    hbbc, hs360_t23, hs250_d, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
  simp only [← List.append_assoc]
  rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
    readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
    readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
    readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
    readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
    readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
    readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
    readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
    readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
    readSlice_adj_append src392 0x00 384 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392)]

theorem polyEncOut_err_to_uninit (ptr : BitVec 64)
    (polyErr : CryptoVerification.LibsignalSpqrV1.PolynomialError) :
    (ptsToU64 ptr .full 2#64 ∗
      ptsToU8 (ptr + 8#64) .full (StatesDefs.polyErrTagByte polyErr) ∗
      ptsToUninit (ptr + 9#64) (0x190 - 9)) ⊢
    |==> ptsToUninit ptr 0x190 := by
  iStart as [h0 [h1 h2]]
  iMod (bupd_uninit_pair ptr 8 1 9 (forget_u64 ptr 2#64)
    (bupd_uninit_u8 (ptr + 8#64) (StatesDefs.polyErrTagByte polyErr))) with [h0 h1] as h9
  iModIntro
  rw [ptsToUninit_add (addr := ptr) (m := 9) (n := 0x190 - 9) (by decide)]; iFrame!

theorem ofNat64_ne_nicheMinus2 {cap : Nat} (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 2#64 == 0#64) = true) : False := by
  have h1 := congrArg BitVec.toNat (eq_of_beq h)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  change ((cap % 2 ^ 64 + 2) % 2 ^ 64) = 0 at h1; omega

theorem bfi_zero_trunc8 (w : BitVec 64) :
    (0#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem bfi_lsr8_reassemble (w : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&&
        ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
      ((w >>> 8) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = w := by
  rw [show ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) =
        BitVec.zeroExtend 64 (BitVec.allOnes 8) by decide,
      show BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) =
        BitVec.zeroExtend 64 (BitVec.allOnes 56) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 32 by omega]
  · simp [h8, show i - 8 < 56 by omega, show i - 8 < 64 by omega, show 8 + (i - 8) = i by omega]

end LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine
