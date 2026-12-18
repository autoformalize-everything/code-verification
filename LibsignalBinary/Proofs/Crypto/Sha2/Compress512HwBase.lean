/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs

/-!
# `.rodata` K64 Slices & AdvSIMD Bridges for `aarch64_sha3::compress` (`Compress512HwBase`)

Extracts `K64` round-constant pairs from `sha2_cst16_off100Atom .. sha2_cst16_off170Atom` and
`lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom`, and bridges `ProofLib` AdvSIMD evaluators to
`CryptoSha512.Armv8.Defs` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase

open Arm64
open AtomSep (
  SepProp SepPersistent SimdRegs ptsTo Entails
  sepConj_mono sepConj_mono_left sepConj_mono_right pers_dup
)
open AtomSep.Pure (
  lanes8 lane8_eq_extractLsb' leBytes128_eq_lanes8 lane64 eq_of_lane64_eq
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_extract_slice
)
open LibsignalBinary.Generated.Crypto (
  lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom
  sha2_cst16_off100Atom sha2_cst16_off110Atom sha2_cst16_off120Atom sha2_cst16_off130Atom
  sha2_cst16_off140Atom sha2_cst16_off150Atom sha2_cst16_off160Atom sha2_cst16_off170Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (u128ToBytesLE)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Armv8.Defs (
  simdRev64 simdAdd2D simdExt8 sha512H sha512KPair
)

/-! ## 1. `ProofLib` AdvSIMD ↔ `CryptoSha512.Armv8.Defs` Pure Bridges -/

theorem leBytes128_eq_u128ToBytesLE (v : BitVec 128) :
    Arm64.leBytes128 v = u128ToBytesLE v := by
  rw [leBytes128_eq_lanes8]
  apply List.ext_getElem
  · simp [lanes8, u128ToBytesLE]
  · intro i _ _
    simp only [lanes8, List.getElem_map, List.getElem_range, lane8_eq_extractLsb',
      u128ToBytesLE, List.getElem_ofFn, Nat.mul_comm]

private theorem extractLsb'_0_64_eq (v : BitVec 128) : v.extractLsb' 0 64 = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]

@[simp] theorem zipSimdLanes_add64_eq_simdAdd2D (x y : BitVec 128) :
    Arm64.zipSimdLanes true 64 x y (fun a b => a + b) = simdAdd2D x y := by
  have hset64 (a b : BitVec 128) : (a + b).setWidth 64 = a.setWidth 64 + b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have hm (v : BitVec 128) (i : Nat) :
      ((v >>> (i * 64)) &&& 0xffffffffffffffff#128).setWidth 64 = v.extractLsb' (i * 64) 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  rw [AtomSep.zipSimdLanes_true_64]
  apply eq_of_lane64_eq; intro i hi
  rw [AtomSep.Pure.lane64_foldl_range 2 _ hi]
  simp only [hi, ↓reduceIte, hset64, hm, AtomSep.Pure.lane64, simdAdd2D]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    hk, decide_true, Bool.true_and]
  interval_cases i
  · simp [hk]
  · simp [show ¬(64 + k < 64) by omega]

theorem simdAdd2D_kPair_left (p : Nat) (x : BitVec 128) :
    simdAdd2D (sha512KPair p) x = simdAdd2D x (sha512KPair p) := by
  simp only [simdAdd2D, BitVec.add_comm]

theorem simdAdd2D_sha512H_left (a b c d : BitVec 128) :
    simdAdd2D (sha512H a b c) d = simdAdd2D d (sha512H a b c) := by
  simp only [simdAdd2D, BitVec.add_comm]

theorem simdAdd2D_simdExt8_right (x u v : BitVec 128) :
    simdAdd2D x (simdExt8 u v) = simdAdd2D (simdExt8 u v) x := by
  simp only [simdAdd2D, BitVec.add_comm]

@[simp] theorem truncate128_append_shr64_eq_simdExt8 (vm vn : BitVec 128) :
    BitVec.truncate 128 ((vm ++ vn) >>> 64) = simdExt8 vn vm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [simdExt8, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp [h64, show 64 + i < 128 by omega]
  · simp [h64, show ¬(64 + i < 128) by omega, show 64 + i - 128 = i - 64 by omega,
          show i - 64 < 64 by omega]

private theorem mask8_64_eq_zext (d : BitVec 64) (s : Nat) :
    d >>> s &&& 255#64 = (d.extractLsb' s 8).zeroExtend 64 := by
  have hm : ∀ k < 64, (255#64).getLsbD k = decide (k < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hm k hk, hk, decide_true, Bool.true_and]
  by_cases h8 : k < 8 <;> simp [h8]

private theorem byte_append_shl64 {m : Nat} (hi : BitVec m) (lo : BitVec 8) (hm : m ≤ 56) :
    ((hi ++ lo).zeroExtend 64) <<< (56 - m) =
      (hi.zeroExtend 64 <<< (64 - m)) ||| (lo.zeroExtend 64 <<< (56 - m)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h1 : k < 56 - m
  · simp [h1, show k < 64 - m by omega]
  · by_cases h2 : k < 64 - m
    · simp [h1, h2, show k - (56 - m) < 8 by omega, show k - (56 - m) < 64 by omega]
    · simp [h1, h2, show ¬(k - (56 - m) < 8) by omega, show k - (64 - m) < 64 by omega,
        show k - (56 - m) < 64 by omega, show k - (56 - m) - 8 = k - (64 - m) by omega,
        BitVec.getLsbD_of_ge lo (k - (56 - m)) (by omega)]

theorem legacyRange8_size :
    Std.Legacy.Range.size { start := 0, stop := 8, step := 1, step_pos := Nat.zero_lt_one } = 8 := rfl

theorem forIn_range8_rev64_eq_rev64 (d : BitVec 64) :
    (forIn (List.range' 0 8 1) 0#64 fun (i : Nat) (__s : BitVec 64) =>
      (Pure.pure (ForInStep.yield (__s ||| (d >>> (i * 8) &&& 255#64) <<< ((7 - i) * 8))) : Id _)).run =
    Arm64.rev64 d := by
  simp only [show List.range' 0 8 1 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
    List.forIn_cons, List.forIn_nil, Id.run, Pure.pure, bind, Nat.zero_mul, Nat.reduceSub,
    Nat.reduceMul, BitVec.zero_or, BitVec.shiftLeft_zero, mask8_64_eq_zext]
  conv_rhs => rw [show Arm64.rev64 d = (Arm64.rev64 d).zeroExtend 64 <<< 0 by simp, Arm64.rev64]
  iterate 7 rw [byte_append_shl64 _ _ (by decide)]
  simp

theorem rev64_pair_truncate_eq_simdRev64 (v : BitVec 128) :
    Arm64.rev64 (v.extractLsb' 64 64) ++ Arm64.rev64 (v.truncate 64) = simdRev64 v := by
  dsimp only [simdRev64, BitVec.truncate]; rw [← extractLsb'_0_64_eq v]

/-! ## 2. `.rodata` K64 Constants (`sha2_cst16_off100..170` & `lanon` Slices) -/

/-- Persistent `.rodata` context for the 8 initial K-pair constants (`K64[0..15]`). -/
@[expose] def Sha512Cst16Ctx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded sha2_cst16_off100Atom pl ∗ RODataAtomLoaded sha2_cst16_off110Atom pl ∗
  RODataAtomLoaded sha2_cst16_off120Atom pl ∗ RODataAtomLoaded sha2_cst16_off130Atom pl ∗
  RODataAtomLoaded sha2_cst16_off140Atom pl ∗ RODataAtomLoaded sha2_cst16_off150Atom pl ∗
  RODataAtomLoaded sha2_cst16_off160Atom pl ∗ RODataAtomLoaded sha2_cst16_off170Atom pl

/-- Spatial `.discarded` 16-byte `ptsTo` facts for the 8 initial K-pair constants (`K64[0..15]`). -/
@[expose] def Sha512Cst16PtsTo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr sha2_cst16_off100Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 0)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off110Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 1)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off120Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 2)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off130Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 3)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off140Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 4)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off150Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 5)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off160Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 6)) ∗
  ptsTo (pl.atomAddr sha2_cst16_off170Atom.id) .discarded (Arm64.leBytes128 (sha512KPair 7))

private theorem roData_kpair (atom : ObjDataAtom) (pl : LinkPlacement) (p : Nat)
    (hr : atom.relocs = [] := by rfl) (hl : atom.bytes.length = atom.size := by decide)
    (hb : atom.bytes = Arm64.leBytes128 (sha512KPair p) := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (Arm64.leBytes128 (sha512KPair p)) := by
  rw [← hb]; exact roDataAtomLoaded_noRelocs hr hl

theorem sha512Cst16Ctx_ptsTo (pl : LinkPlacement) :
    Sha512Cst16Ctx pl ⊢ Sha512Cst16PtsTo pl :=
  sepConj_mono (roData_kpair sha2_cst16_off100Atom pl 0) (sepConj_mono
    (roData_kpair sha2_cst16_off110Atom pl 1) (sepConj_mono (roData_kpair sha2_cst16_off120Atom pl 2)
    (sepConj_mono (roData_kpair sha2_cst16_off130Atom pl 3) (sepConj_mono
    (roData_kpair sha2_cst16_off140Atom pl 4) (sepConj_mono (roData_kpair sha2_cst16_off150Atom pl 5)
    (sepConj_mono (roData_kpair sha2_cst16_off160Atom pl 6)
      (roData_kpair sha2_cst16_off170Atom pl 7)))))))

/-- Four 32-byte `.discarded` `K64` pair-of-pair slices for inner-loop iteration `iter` at `kPtr`. -/
@[expose] def Sha512IterKAt (kPtr : BitVec 64) (iter : Nat) : SepProp :=
  let base := 8 * (iter + 1)
  ptsTo kPtr .discarded
    (Arm64.leBytes128 (sha512KPair (base + 0)) ++ Arm64.leBytes128 (sha512KPair (base + 1))) ∗
  ptsTo (kPtr + 32#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 2)) ++ Arm64.leBytes128 (sha512KPair (base + 3))) ∗
  ptsTo (kPtr + 64#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 4)) ++ Arm64.leBytes128 (sha512KPair (base + 5))) ∗
  ptsTo (kPtr + 96#64) .discarded
    (Arm64.leBytes128 (sha512KPair (base + 6)) ++ Arm64.leBytes128 (sha512KPair (base + 7)))

/-- All four inner-loop `K64[16..79]` slices rooted at `lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom`. -/
@[expose] def Sha512AllIterK (pl : LinkPlacement) : SepProp :=
  let base := pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id
  Sha512IterKAt (base + 128#64) 0 ∗ Sha512IterKAt (base + 256#64) 1 ∗
  Sha512IterKAt (base + 384#64) 2 ∗ Sha512IterKAt (base + 512#64) 3

private abbrev kPair32Bytes (p : Nat) : List (BitVec 8) :=
  Arm64.leBytes128 (sha512KPair p) ++ Arm64.leBytes128 (sha512KPair (p + 1))

set_option maxRecDepth 4096 in
private theorem lanon_bytes_len :
    lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.bytes.length =
      lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.size := by decide

set_option maxRecDepth 4096 in
private theorem lanon_all_slices_ok : ∀ m ∈ List.range 16,
    (lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.bytes.drop (128 + 32 * m)).take 32 =
      kPair32Bytes (8 + 2 * m) := by decide

private theorem roData_lanon_slot (pl : LinkPlacement) (iter j : Nat)
    (hiter : iter < 4) (hj : j < 4) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢
      ptsTo (pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id +
        BitVec.ofNat 64 (128 + 128 * iter) + BitVec.ofNat 64 (32 * j)) .discarded
        (Arm64.leBytes128 (sha512KPair (8 * (iter + 1) + 2 * j)) ++
         Arm64.leBytes128 (sha512KPair (8 * (iter + 1) + (2 * j + 1)))) := by
  have hm : 4 * iter + j < 16 := by omega
  have hs := roDataAtomLoaded_extract_slice
    (atom := lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom) (pl := pl)
    (off := 128 + 32 * (4 * iter + j)) (len := 32)
    (by change 128 + 32 * (4 * iter + j) + 32 ≤ 640; omega) rfl lanon_bytes_len
  rw [lanon_all_slices_ok _ (List.mem_range.mpr hm),
      show 128 + 32 * (4 * iter + j) = (128 + 128 * iter) + 32 * j by omega,
      ← AtomSep.atomAddr_add_off_add,
      show 8 + 2 * (4 * iter + j) = 8 * (iter + 1) + 2 * j by omega] at hs
  exact hs

private theorem pers_pair {P Q1 Q2 : SepProp} [SepPersistent P] (f1 : P ⊢ Q1) (f2 : P ⊢ Q2) :
    P ⊢ Q1 ∗ Q2 :=
  Entails.trans (Entails.of_eq (pers_dup P))
    (Entails.trans (sepConj_mono_left _ f1) (sepConj_mono_right _ f2))

private theorem roData_lanon_iterK (pl : LinkPlacement) (iter : Nat) (hiter : iter < 4) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢
      Sha512IterKAt
        (pl.atomAddr lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom.id +
          BitVec.ofNat 64 (128 + 128 * iter)) iter := by
  have h0 := roData_lanon_slot pl iter 0 hiter (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at h0
  exact pers_pair h0 (pers_pair (roData_lanon_slot pl iter 1 hiter (by decide))
    (pers_pair (roData_lanon_slot pl iter 2 hiter (by decide))
      (roData_lanon_slot pl iter 3 hiter (by decide))))

theorem roData_lanon_allIterK (pl : LinkPlacement) :
    RODataAtomLoaded lanon_8c1b4bbc9369cabc944e4a236d43daeb_0Atom pl ⊢ Sha512AllIterK pl :=
  pers_pair (roData_lanon_iterK pl 0 (by decide))
    (pers_pair (roData_lanon_iterK pl 1 (by decide))
      (pers_pair (roData_lanon_iterK pl 2 (by decide)) (roData_lanon_iterK pl 3 (by decide))))

/-- Set working state `(ab, cd, ef, gh)` in `v28, v29, v31, v30` and schedule `s` in `v20..v27`. -/
@[expose] def setSha512WorkSimd (sm : SimdRegs) (ab cd ef gh : BitVec 128)
    (s : Vector (BitVec 128) 8) : SimdRegs :=
  { sm with
    v20 := s[0], v21 := s[1], v22 := s[2], v23 := s[3],
    v24 := s[4], v25 := s[5], v26 := s[6], v27 := s[7],
    v28 := ab, v29 := cd, v30 := gh, v31 := ef }

/-- Load `K64[0..15]` into `v4..v7, v16..v19`. -/
@[expose] def setKPairConsts (sm : SimdRegs) : SimdRegs :=
  { sm with
    v4 := sha512KPair 0, v5 := sha512KPair 1, v6 := sha512KPair 2, v7 := sha512KPair 3,
    v16 := sha512KPair 4, v17 := sha512KPair 5, v18 := sha512KPair 6, v19 := sha512KPair 7 }

#derive_code_word_tree LibsignalBinary.Generated.Crypto.rNvNtNtCsdxtPBhYKizk_4sha26sha51212aarch64_sha38compressAtom

end LibsignalBinary.Proofs.Crypto.Sha2.Compress512HwBase
