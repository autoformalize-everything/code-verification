/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs

/-!
# Shared Phase 3 Stack, Constant, `subAtom`, & Call Helpers (`Encaps1NoiseBase`)

Shared `.rodata` `cbd2CstSlotsEnc` bridge, stack/byte-slice utilities, and Phase 3 `subAtom` / `bl`
call helpers reused across `Encaps1NoiseE2`, `KyberEncaps*`, and `KyberDecaps*` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Dfrac Entails MachineRegs Reaches AbiSpec AbiCallOk CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  bupd_frame_r)
open AtomSep.ObjLink (LinkPlacement TargetRef CodeAtomLoaded ObjDataAtom relocSiteAt step_atom_call26_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom libcrux_ml_kem_cst16_off50Atom
  libcrux_ml_kem_cst16_off60Atom libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom libcrux_ml_kem_cst16_offb0Atom
  libcrux_ml_kem_cst16_offc0Atom libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off110Atom
  libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off170Atom
  libcrux_ml_kem_cst16_off180Atom
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom libcrux_ml_kem_cst16_off480Atom
  libcrux_ml_kem_cst16_off490Atom libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom libcrux_ml_kem_cst16_off4e0Atom
  libcrux_ml_kem_cst16_off4f0Atom libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom libcrux_ml_kem_cst16_off540Atom
  libcrux_ml_kem_cst16_off550Atom libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom libcrux_ml_kem_cst16_off5a0Atom
  libcrux_ml_kem_cst16_off5b0Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (zeroPoly samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1LoadedCtx ctx_ser cbd2CstSlots
  vecSlotsFrom polySlots128 polySlots128_eq_ptsTo vecs128Bytes vecs128Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  cbd2CstSlotsEnc cbd2CstSlotsEnc_to_uninit cbdPoly32Slots cbdPairsPts
  cbdPoly32Slots_eq_ptsTo_vec32 cbdPairsPts_eq_ptsTo_vec32)

/-! ## 1. `AutoCbdEngine` Constant & Slot Bridges -/

theorem cbd2CstSlots_eq_enc (sp : BitVec 64) :
    cbd2CstSlots sp = cbd2CstSlotsEnc sp 0x750 := by
  dsimp only [cbd2CstSlots, cbd2CstSlotsEnc, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  have hb (a b : ObjDataAtom)
      (h : a.bytes = leBytes128 (word128OfBytesLE b.bytes 0) := by decide +kernel) := h
  rw [hb libcrux_ml_kem_cst16_off180Atom libcrux_ml_kem_cst16_off5b0Atom,
      hb libcrux_ml_kem_cst16_off170Atom libcrux_ml_kem_cst16_off5a0Atom,
      hb libcrux_ml_kem_cst16_off160Atom libcrux_ml_kem_cst16_off590Atom,
      hb libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off580Atom,
      hb libcrux_ml_kem_cst16_off140Atom libcrux_ml_kem_cst16_off570Atom,
      hb libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off560Atom,
      hb libcrux_ml_kem_cst16_off120Atom libcrux_ml_kem_cst16_off550Atom,
      hb libcrux_ml_kem_cst16_off110Atom libcrux_ml_kem_cst16_off540Atom,
      hb libcrux_ml_kem_cst16_off100Atom libcrux_ml_kem_cst16_off530Atom,
      hb libcrux_ml_kem_cst16_offf0Atom  libcrux_ml_kem_cst16_off520Atom,
      hb libcrux_ml_kem_cst16_offe0Atom  libcrux_ml_kem_cst16_off510Atom,
      hb libcrux_ml_kem_cst16_offd0Atom  libcrux_ml_kem_cst16_off500Atom,
      hb libcrux_ml_kem_cst16_offc0Atom  libcrux_ml_kem_cst16_off4f0Atom,
      hb libcrux_ml_kem_cst16_offb0Atom  libcrux_ml_kem_cst16_off4e0Atom,
      hb libcrux_ml_kem_cst16_offa0Atom  libcrux_ml_kem_cst16_off4d0Atom,
      hb libcrux_ml_kem_cst16_off70Atom  libcrux_ml_kem_cst16_off4a0Atom,
      hb libcrux_ml_kem_cst16_off60Atom  libcrux_ml_kem_cst16_off490Atom,
      hb libcrux_ml_kem_cst16_off50Atom  libcrux_ml_kem_cst16_off480Atom,
      hb libcrux_ml_kem_cst16_off40Atom  libcrux_ml_kem_cst16_off470Atom,
      hb libcrux_ml_kem_cst16_off30Atom  libcrux_ml_kem_cst16_off460Atom,
      hb libcrux_ml_kem_cst16_off90Atom  libcrux_ml_kem_cst16_off4c0Atom,
      hb libcrux_ml_kem_cst16_off80Atom  libcrux_ml_kem_cst16_off4b0Atom]

theorem cbdPoly32Slots_eq_polySlots128 (sp : BitVec 64) (baseOff : Nat)
    (vecs : Fin 32 → BitVec 128) :
    cbdPoly32Slots sp baseOff vecs = polySlots128 (sp + BitVec.ofNat 64 baseOff) .full vecs := by
  dsimp only [cbdPoly32Slots, polySlots128, vecSlotsFrom]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add,
    Nat.reduceAdd, Nat.reduceMod]

theorem cbdPairsPts_eq_polySlots128 (sp : BitVec 64) (baseOff : Nat)
    (vecs : Fin 32 → BitVec 128) :
    cbdPairsPts sp baseOff vecs = polySlots128 (sp + BitVec.ofNat 64 baseOff) .full vecs := by
  rw [cbdPairsPts_eq_ptsTo_vec32, ← cbdPoly32Slots_eq_ptsTo_vec32, cbdPoly32Slots_eq_polySlots128]

theorem sampleVecCbd2_3_getD {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (sampleVecCbd2 3 coins 3).getD 0 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [3#8])) ∧
    (sampleVecCbd2 3 coins 3).getD 1 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [4#8])) ∧
    (sampleVecCbd2 3 coins 3).getD 2 zeroPoly = samplePolyCbd2 (shake256List 128 (coins ++ [5#8])) := by
  have htake : coins.take 32 = coins := by rw [← hcoins, List.take_length]
  unfold sampleVecCbd2; rw [htake]; refine ⟨?_, ?_, ?_⟩ <;> simp [Array.getD]

/-! ## 2. Shared Stack, Byte-Slice, `subAtom`, & Phase 3 Call Helpers -/

theorem sp_add_align16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (off : Nat) (hoff : off % 16 = 0 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hp64]; omega

theorem sp_off_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 17000 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show sp.toNat + off < 2 ^ 64 by omega)]; omega

theorem sp_uninit_split (sp : BitVec 64) (m n k : Nat) (hnk : n + k ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 m) (n + k) =
      (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗ ptsToUninit (sp + BitVec.ofNat 64 (m + n)) k) := by
  rw [ptsToUninit_add hnk, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      show (bs.drop 16).take 16 = bs.drop 16 by apply List.take_of_length_le; simp [hbs],
      List.take_append_drop]

theorem coins_pair_sp (sp : BitVec 64) (off : Nat) (dq : Dfrac)
    {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    ptsTo (sp + BitVec.ofNat 64 off) dq coins =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE coins 0)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE coins 16))) := by
  conv => lhs; rw [← leBytes128_pair_32 hcoins, ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem coins_msg33_sp (sp : BitVec 64) (off : Nat) {coins : List (BitVec 8)}
    (b : BitVec 8) (hcoins : coins.length = 32) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE coins 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (word128OfBytesLE coins 16)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (coins ++ [b]) := by
  conv => rhs; rw [ptsTo_append (by simp [hcoins])]
  rw [hcoins, BitVec.add_assoc, ← BitVec.ofNat_add, coins_pair_sp sp off .full hcoins]; sep_perm

theorem slicePair_sp (sp : BitVec 64) (off : Nat) (p0 p1 : BitVec 64)
    {msg0 msg1 : List (BitVec 8)} (hm0 : msg0.length = 33) (hm1 : msg1.length = 33) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 p0) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (leBytes64 33#64) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes64 p1) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 24)) .full (leBytes64 33#64)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (keccakSlicePairBytes p0 msg0.length p1 msg1.length) := by
  rw [hm0, hm1]; unfold keccakSlicePairBytes
  have h64_len : ∀ x : BitVec 64, (leBytes64 x).length = 8 := fun _ => AtomSep.length_leBytes64 _
  rw [ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len]), ptsTo_append (by simp [h64_len])]
  simp only [List.length_append, h64_len, BitVec.add_assoc, ← BitVec.ofNat_add]; sep_perm

theorem oct_128_bytes {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    leBytes128 (word128OfBytesLE bs 0) ++ (leBytes128 (word128OfBytesLE bs 16) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ (leBytes128 (word128OfBytesLE bs 48) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ (leBytes128 (word128OfBytesLE bs 80) ++
    (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))))))) = bs := by
  repeat rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  apply List.ext_getElem; · simp [hbs]
  intro idx h1 _h2
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop, hbs] at h1 ⊢
  split_ifs <;> simp [List.getElem_take, List.getElem_drop] <;> congr 1 <;> omega

theorem oct_128_ptsTo (sp : BitVec 64) (off : Nat) (dq : Dfrac) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo (sp + BitVec.ofNat 64 off) dq bs =
      (ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs 0)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 16)) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) dq (leBytes128 (word128OfBytesLE bs 32)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 48)) dq (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) dq (leBytes128 (word128OfBytesLE bs 64)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 80)) dq (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) dq (leBytes128 (word128OfBytesLE bs 96)) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 112)) dq (leBytes128 (word128OfBytesLE bs 112))) := by
  conv => lhs; rw [← oct_128_bytes hbs]
  repeat rw [ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rw_sep_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact Entails.refl _)) hcont

theorem forget_ptsTo_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post)
    (hp : P ⊢ ptsTo addr .full bs ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.bupd_left
    (hp.trans (Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ _))) hcont

theorem forget_zero8_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (off : Nat) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 off) 128 ∗ R) post)
    (hp : P ⊢
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 0#128) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 0#128) ∗ ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 0#128)) ∗ R := by
      sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  have hz (k : Nat) (h : word128OfBytesLE (List.replicate 128 0#8) k = 0#128 := by decide) := h
  have ho := (oct_128_ptsTo sp off .full (bs := List.replicate 128 0#8) (by simp)).symm
  rw [hz 0, hz 16, hz 32, hz 48, hz 64, hz 80, hz 96, hz 112] at ho
  refine rw_sep_at ho ?_ hp
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 off) (bs := List.replicate 128 0#8) ?_
  simpa using hcont

theorem forget_polySlots128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (base : BitVec 64) (vecs : Fin 32 → BitVec 128) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit base 0x200 ∗ R) post)
    (hp : P ⊢ polySlots128 base .full vecs ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post := by
  refine rw_sep_at (polySlots128_eq_ptsTo base .full vecs) ?_ hp
  refine forget_ptsTo_at (addr := base) (bs := vecs128Bytes vecs) ?_
  simpa [vecs128Bytes_length] using hcont

theorem forget_cbd2CstSlots {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x750#64) 0x160 ∗ R) post)
    (hp : P ⊢ cbd2CstSlots sp ∗ R := by sep_cancel; exact Entails.refl _) : Reaches onExit pc P post :=
  Reaches.bupd_left
    ((hp.trans (by rw [cbd2CstSlots_eq_enc sp]; exact Entails.refl _)).trans
      ((AtomSep.sepConj_mono_left _ (cbd2CstSlotsEnc_to_uninit sp 0x750)).trans (bupd_frame_r _ _))) hcont

@[expose] def p3RegionBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x4bfc 0x1050

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem p3RegionBytes_eq :
    p3RegionBytes = (encapsulate1SerializedAtom.bytes.drop 0x4bfc).take 0x1050 :=
  fast_slice_eq rfl rfl

private theorem parent_ser_len : encapsulate1SerializedAtom.bytes.length = 31732 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem p3_slice_eq {start sub len : Nat} {bs : List (BitVec 8)}
    (hstart : 0x4bfc + sub = start) (hbnd : sub + len ≤ 0x1050)
    (hbs : bs = (p3RegionBytes.drop sub).take len) :
    bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by
  subst hstart; rw [hbs, p3RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

theorem p3_word32_eq {off : Nat} (hbnd : off - 0x4bfc + 4 ≤ 0x1050) (hge : 0x4bfc ≤ off) :
    word32OfBytesLE encapsulate1SerializedAtom.bytes off =
      word32OfBytesLE p3RegionBytes (off - 0x4bfc) := by
  have htake := p3_slice_eq (start := off) (sub := off - 0x4bfc) (by omega) hbnd
    (bs := (p3RegionBytes.drop (off - 0x4bfc)).take 4) rfl
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw encapsulate1SerializedAtom.bytes off, ← htake, ← hw p3RegionBytes (off - 0x4bfc)]

theorem enter_ser_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Encaps1LoadedCtx pl ∗ P := by sep_frame)
    (hge : 0x4bfc ≤ start := by decide) (hbnd : start - 0x4bfc + len ≤ 0x1050 := by decide)
    (hbs : bs = (p3RegionBytes.drop (start - 0x4bfc)).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hrel : encapsulate1SerializedAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) P post := by
  have htot : start + len ≤ encapsulate1SerializedAtom.bytes.length := by have := parent_ser_len; omega
  have hsub' : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs (p3_slice_eq (by omega) hbnd hbs) hlen4 hstart4 (by decide) htot hrel
  exact Reaches.mono_pre (hctx.trans (AtomSep.sepConj_mono_left P ((ctx_ser pl).trans hsub'))) hsub

theorem exit_ser_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff) R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  have hpc :
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hcont

theorem k136_1f_target_eq (pl : LinkPlacement) :
    pl.atomAddr keccak2_136_1fAtom.id = pl.targetBase (.atom keccak2_136_1fAtom.id 0) :=
  (BitVec.add_zero _).symm

theorem step_p3_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (off : Nat) {tgt : TargetRef} {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hok : AbiCallOk onExit (pl.targetBase tgt) (Encaps1LoadedCtx pl) spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := tgt, addend := 0 } := by decide)
    (hndef : pl.isUndefWeakTarget tgt = false := by rfl)
    (hge : 0x4bfc ≤ off := by decide) (hbnd : off - 0x4bfc + 4 ≤ 0x1050 := by decide)
    (hw : word32OfBytesLE p3RegionBytes (off - 0x4bfc) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by
      sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  have hw0 : word32OfBytesLE encapsulate1SerializedAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
    rw [p3_word32_eq hbnd hge]; exact hw
  rw [← LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven] at hok
  refine Reaches.mono_pre hpre (step_atom_call26_frameX30 hx30 (ctx_ser pl)
    hrel rfl rfl hndef hw0 (by decide) hsp hcap hok fun rb' hcs => ?_)
  rw [show (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact hcont rb' hcs

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
