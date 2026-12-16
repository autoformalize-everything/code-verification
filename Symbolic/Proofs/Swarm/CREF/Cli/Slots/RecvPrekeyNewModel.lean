/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.E2E.PqxdhDefs
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateShaHmac
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# PQXDH Primitive Bridges and Store Event Layout

Proves byte-offset projections for `preKeyStoreEventsBytes`, X25519 scalar clamping and `< p25519`
canonicality extraction under `ModelAgree`, and byte-level X25519 and ML-KEM-1024 equations for
`modelPrims`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots

open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)
open VerifiedLibraries.Common (EdPoint)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.LibsignalAesCbc (toLEBytes)
open CryptoVerification.SignalSession
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (X25519TorsionFree kyberDecapsSymbol)
open DY.Libsignal.TripleRatchet.Refinement (clamp)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF PreKeyFields pubBytes secretBytes kyberDecapsBytes)
open DY.Libsignal.Composed.Refinement.Cli (ModelAgree)
open Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.TR (dhAgreeBytes)

/-! ## Store Event Byte Offsets -/

@[simp] theorem toLEBytes_4_length (v : BitVec 32) : (toLEBytes 4 v).length = 4 := rfl

theorem eventsBytes_append_getElem?_zero (m : PreKeyMessageFields) (pt : HwBytes) :
    ((preKeyStoreEventsBytes m ++ pt)[0]?).any (· != 0#8) = true := by
  cases m.opkId <;> rfl

theorem eventsBytes_append_slice_9_33 (m : PreKeyMessageFields) (pt : HwBytes) :
    ((preKeyStoreEventsBytes m ++ pt).drop 9).take 33 = djbKey m.baseKey := by
  have hcat : preKeyStoreEventsBytes m ++ pt =
      (1#8 :: (toLEBytes 4 m.kpkId ++ toLEBytes 4 m.spkId)) ++
        (djbKey m.baseKey ++ ((match m.opkId with
          | some i => 1#8 :: toLEBytes 4 i | none => 0#8 :: toLEBytes 4 (0#32)) ++ pt)) := by
    simp only [preKeyStoreEventsBytes, List.cons_append, List.append_assoc]; rfl
  rw [hcat, List.drop_left' (by rfl : (1#8 :: (toLEBytes 4 m.kpkId ++ toLEBytes 4 m.spkId)).length = 9),
    List.take_append_of_le_length (by simp [djbKey]), List.take_of_length_le (by simp [djbKey])]

theorem eventsBytes_append_getElem?_42 (m : PreKeyMessageFields) (pt : HwBytes) :
    ((preKeyStoreEventsBytes m ++ pt)[42]?).any (· != 0#8) = m.opkId.isSome := by
  let pre := 1#8 :: (toLEBytes 4 m.kpkId ++ (toLEBytes 4 m.spkId ++ djbKey m.baseKey))
  have hpre : pre.length = 42 := by simp [pre, djbKey, toLEBytes]
  have hcat : preKeyStoreEventsBytes m ++ pt = pre ++ ((match m.opkId with
      | some i => 1#8 :: toLEBytes 4 i | none => 0#8 :: toLEBytes 4 (0#32)) ++ pt) := by
    simp only [pre, preKeyStoreEventsBytes, List.cons_append, List.append_assoc]; rfl
  rw [hcat, List.getElem?_append_right (Nat.le_of_eq hpre), hpre, Nat.sub_self]
  cases m.opkId <;> rfl

/-! ## Scalar Clamping and Byte-Vector Conversions -/

theorem ofU8_toU8_id (bs : HwBytes) : ofU8 (toU8 bs) = bs := ofU8_toU8 bs
theorem toU8_ofU8_id (bs : List UInt8) : toU8 (ofU8 bs) = bs := toU8_ofU8 bs

theorem u8Vec_toU8_of_length {n : Nat} {bs : HwBytes} (hb : bs.length = n) :
    u8Vec n (toU8 bs) = ⟨bs, hb⟩ :=
  List.Vector.eq _ _ (by rw [u8Vec_toList_of_len (by simp [toU8, hb]), ofU8_toU8]; rfl)

theorem clampScalar_toList_eq_clamp_toList (v : List.Vector (BitVec 8) 32) :
    (Ratchet.clampScalar v).toList = clamp v.toList :=
  clampScalar_toList_eq_composedClamp v

theorem secretBytes_length_bob {r : ProtocolSetup} (hwf : ProtocolSetupWF r) :
    (secretBytes r 0).length = 32 ∧ (secretBytes r 1).length = 32 ∧
    (secretBytes r 2).length = 32 ∧ (r.withOpk = true → (secretBytes r 6).length = 32) :=
  ⟨Symbolic.Swarm.CREF.Cli.secretBytes_0_length hwf,
   Symbolic.Swarm.CREF.Cli.secretBytes_1_length hwf,
   Symbolic.Swarm.CREF.Cli.secretBytes_2_length hwf,
   Symbolic.Swarm.CREF.Cli.secretBytes_6_length hwf⟩

/-! ## Scalar Range and Canonicality -/

private theorem leValue_append : ∀ (xs ys : List Nat),
    DY.X25519.leValue (xs ++ ys) = DY.X25519.leValue xs + 256 ^ xs.length * DY.X25519.leValue ys
  | [], _ => by simp [DY.X25519.leValue]
  | _ :: xs, ys => by
    simp only [List.cons_append, DY.X25519.leValue, leValue_append xs ys, List.length_cons, Nat.pow_succ']
    rw [Nat.mul_assoc]; omega

private theorem leValue_lt_or_eq_replicate : ∀ (xs : HwBytes),
    DY.X25519.leValue (xs.map BitVec.toNat) < 256 ^ xs.length - 1 ∨
    (DY.X25519.leValue (xs.map BitVec.toNat) = 256 ^ xs.length - 1 ∧
      toU8 xs = List.replicate xs.length 0xFF)
  | [] => Or.inr ⟨rfl, rfl⟩
  | x :: xs => by
    have hx := x.isLt
    have hpow : 1 ≤ 256 ^ xs.length := Nat.one_le_pow _ _ (by decide)
    rcases leValue_lt_or_eq_replicate xs with hlt | ⟨heq, hrep⟩
    · left; simp only [List.map_cons, DY.X25519.leValue, List.length_cons, Nat.pow_succ']; omega
    · by_cases hx255 : x.toNat = 255
      · right
        have hu8 : UInt8.ofBitVec x = 0xFF := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hx255)
        simp only [List.map_cons, DY.X25519.leValue, List.length_cons, Nat.pow_succ',
          toU8, heq, hx255, hu8, List.replicate_succ]
        exact ⟨by omega, congrArg (0xFF :: ·) hrep⟩
      · left; simp only [List.map_cons, DY.X25519.leValue, List.length_cons, Nat.pow_succ', heq]; omega

private theorem bv8_high_bit_zero (b31 : BitVec 8)
    (h : ((UInt8.ofBitVec b31 &&& 0x80) == 0) = true) :
    b31.toNat ≤ 127 ∧ (((UInt8.ofBitVec b31 &&& 0x7F) == 0x7F) = true ↔ b31.toNat = 127) := by
  revert b31 h; decide

private theorem leValue_lt_p25519_of_scalarIsInRange (b : HwBytes)
    (hb : b.length = 32) (hrange : SignalPqxdh.scalarIsInRange (toU8 b) = true) :
    DY.X25519.leValue (b.map BitVec.toNat) < DY.X25519.p25519 := by
  cases b with
  | nil => cases hb
  | cons b0 bs =>
    have hbs_len : bs.length = 31 := Nat.succ.inj hb
    let mid := bs.take 30
    have hmid_len : mid.length = 30 := by simp [mid, hbs_len]
    have htl_len : (bs.drop 30).length = 1 := by simp [hbs_len]
    rcases htl : bs.drop 30 with _ | ⟨b31, _ | _⟩
    · rw [htl] at htl_len; cases htl_len
    · have hbs_eq : bs = mid ++ [b31] := by
        have h := (List.take_append_drop 30 bs).symm; rwa [htl] at h
      rw [hbs_eq] at hrange ⊢
      have htoU8 : toU8 (b0 :: (mid ++ [b31])) =
          UInt8.ofBitVec b0 :: (toU8 mid ++ [UInt8.ofBitVec b31]) := by simp [toU8]
      have hmid_u8 : (toU8 mid).length = 30 := by simp [toU8, hmid_len]
      have hdrop1 : ((toU8 (b0 :: (mid ++ [b31]))).drop 1).take 30 = toU8 mid := by
        rw [htoU8, List.drop_succ_cons, List.drop_zero,
          List.take_append_of_le_length (Nat.le_of_eq hmid_u8.symm),
          List.take_of_length_le (Nat.le_of_eq hmid_u8)]
      have hget31 : (toU8 (b0 :: (mid ++ [b31]))).getD 31 0 = UInt8.ofBitVec b31 := by
        rw [htoU8, ← List.cons_append]
        have h31 : (UInt8.ofBitVec b0 :: toU8 mid).length = 31 := by simp [hmid_u8]
        rw [← h31]; simp [List.getD]
      unfold SignalPqxdh.scalarIsInRange at hrange
      rw [show (toU8 (b0 :: (mid ++ [b31]))).getD 0 0 = UInt8.ofBitVec b0 from rfl,
        hdrop1, hget31, Bool.and_eq_true, Bool.not_eq_true'] at hrange
      obtain ⟨hb31_le, hb31_7f⟩ := bv8_high_bit_zero b31 hrange.1
      have hb0_lt := b0.isLt
      have hle_val : DY.X25519.leValue ((b0 :: (mid ++ [b31])).map BitVec.toNat) =
          b0.toNat + 256 * (DY.X25519.leValue (mid.map BitVec.toNat) + 256 ^ 30 * b31.toNat) := by
        simp only [List.map_cons, List.map_append, List.map_nil, DY.X25519.leValue,
          leValue_append, List.length_map, hmid_len, Nat.mul_zero, Nat.add_zero]
      rw [hle_val]; unfold DY.X25519.p25519
      rcases leValue_lt_or_eq_replicate mid with hmid_lt | ⟨hmid_eq, hmid_rep⟩
      · rw [hmid_len] at hmid_lt; omega
      · rw [hmid_len] at hmid_eq hmid_rep
        by_cases hb31_127 : b31.toNat = 127
        · have hnot := hrange.2
          rw [beq_iff_eq.mpr hmid_rep, hb31_7f.mpr hb31_127, Bool.and_true, Bool.and_true] at hnot
          have hb0_not_ge : ¬ (237 ≤ b0.toNat) := fun hge => by
            have hd : decide (UInt8.ofBitVec b0 ≥ 0xED) = true := decide_eq_true_iff.mpr hge
            rw [hd] at hnot; cases hnot
          omega
        · omega
    · rw [htl] at htl_len; cases htl_len

/-- Extracts `< p25519` range and `X25519TorsionFree` from `(modelPrims X P).isCanonical`. -/
private theorem upd_isCanonical (B : SignalPqxdh.Primitives) (sv f h96 rcc cks ckn dmk ae ad) (pk : List UInt8) :
    ({ B with sigVerify := sv, isCanonical := f, hkdfDerive96 := h96, rootCreateChain := rcc,
              chainKdfSeed := cks, chainKdfNext := ckn, deriveMsgKeys := dmk,
              aeadEnc := ae, aeadDec := ad } : SignalPqxdh.Primitives).isCanonical pk = f pk := rfl

private theorem upd_sha512_isCanonicalRef (B : SignalPqxdh.Primitives)
    (s : List UInt8 → List UInt8) (pk : List UInt8) :
    SignalPqxdh.isCanonicalRef { B with sha512 := s } pk = SignalPqxdh.isCanonicalRef B pk := rfl

private theorem prims_mk_montToEd (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
    f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34) (u : List UInt8) (s : UInt8) :
    (SignalPqxdh.Primitives.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
      f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34).montToEd u s = f12 u s := rfl

private theorem prims_mk_isTorsionFree (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
    f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34) (pt : EdPoint) :
    (SignalPqxdh.Primitives.mk f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
      f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34).isTorsionFree pt = f13 pt := rfl

private theorem match_edPoint_eq_true (m : Option EdPoint) (f : EdPoint → Bool)
    (h : (match m with | some edPt => f edPt | none => false) = true) :
    ∃ pt, m = some pt ∧ f pt = true := by
  cases m with | none => cases h | some pt => exact ⟨pt, rfl, h⟩

theorem isCanonical_modelPrims_inv {interp : ExternInterpretation} {P : PEParams}
    (_hAgree : ModelAgree interp P) (X : UnreachedPqxdhPrimitives) (v : List.Vector (BitVec 8) 32)
    (hcanon : (modelPrims X P).isCanonical (vecU8 v) = true) :
    DY.X25519.leValue (v.toList.map BitVec.toNat) < DY.X25519.p25519 ∧ X25519TorsionFree v.toList := by
  rw [modelPrims.eq_1, upd_isCanonical, upd_sha512_isCanonicalRef, SignalPqxdh.isCanonicalRef.eq_1] at hcanon
  split at hcanon
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    refine ⟨leValue_lt_p25519_of_scalarIsInRange v.toList v.toList_length hcond.2, ?_⟩
    obtain ⟨pt, hm, htf⟩ := match_edPoint_eq_true _ _ hcanon
    rw [blockLevelPrims.eq_1, prims_mk_montToEd, u8Vec_vecU8,
      show (0 : UInt8).toBitVec = 0#8 from rfl] at hm
    rw [blockLevelPrims.eq_1, prims_mk_isTorsionFree] at htf
    exact ⟨pt, hm, htf⟩
  · cases hcanon

/-! ## Model Primitive Bridges -/

theorem x25519_modelPrims_keyPairOf_bytesToVec {interp : ExternInterpretation} {P : PEParams}
    (hAgree : ModelAgree interp P) (X : UnreachedPqxdhPrimitives)
    {skBytes : HwBytes} (hsk : skBytes.length = 32) (pk : List.Vector (BitVec 8) 32) :
    ofU8 ((modelPrims X P).x25519
      (vecU8 (keyPairOf P.C (bytesToVec 32 skBytes)).privateKey.bytes) (vecU8 pk)) =
      dhAgreeBytes interp skBytes pk.toList := by
  have hcl : Ratchet.clampScalar (Ratchet.clampScalar (bytesToVec 32 skBytes)) =
      Ratchet.clampScalar (bytesToVec 32 skBytes) :=
    List.Vector.eq _ _ (by
      rw [clampScalar_toList_eq_clamp_toList, clampScalar_toList_eq_clamp_toList,
        DY.Libsignal.TripleRatchet.Refinement.clamp_clamp])
  change ofU8 (vecU8 (P.C.X (Ratchet.clampScalar
    (u8Vec 32 (vecU8 (Ratchet.clampScalar (bytesToVec 32 skBytes))))) (u8Vec 32 (vecU8 pk)))) = _
  rw [u8Vec_vecU8, u8Vec_vecU8, ofU8_vecU8, hcl]
  have hx := hAgree.2.2.2.1 (Ratchet.clampScalar (bytesToVec 32 skBytes)) pk
  rw [clampScalar_toList_eq_clamp_toList, bytesToVec_toList_of_len hsk] at hx
  unfold dhAgreeBytes; rw [hx]; rfl

theorem kemDecaps_modelPrims_bob_bytesToVec {interp : ExternInterpretation} {P : PEParams}
    (hAgree : ModelAgree interp P) {r : ProtocolSetup} (hr : ProtocolSetupWF r)
    (X : UnreachedPqxdhPrimitives) (ct : List.Vector (BitVec 8) 1568) :
    ((modelPrims X P).kemDecaps (vecU8 (bytesToVec 3168 (r.kyberSecB.drop 1))) (vecU8 ct)).map ofU8 =
      some ((kyberDecapsBytes interp r ct.toList).getD []) := by
  let kpkSec := bytesToVec 3168 (r.kyberSecB.drop 1)
  have hctLen : ((vecU8 ct).length == SignalPqxdh.kyberCtLen) = true := by
    simp [vecU8, toU8, SignalPqxdh.kyberCtLen]
  change (if (vecU8 ct).length == SignalPqxdh.kyberCtLen then
    some (vecU8 (P.Q.decaps (u8Vec 3168 (vecU8 kpkSec)) (u8Vec SignalPqxdh.kyberCtLen (vecU8 ct))))
    else none).map ofU8 = _
  simp only [hctLen, ↓reduceIte]
  change (some (vecU8 (P.Q.decaps (u8Vec 3168 (vecU8 kpkSec)) (u8Vec 1568 (vecU8 ct))))).map ofU8 = _
  rw [u8Vec_vecU8, u8Vec_vecU8, Option.map_some, ofU8_vecU8]
  have hdrop : r.kyberSecB.drop 1 = kpkSec.toList :=
    (bytesToVec_toList_of_len (by simp [hr.2.2.2.2.2.2.1])).symm
  unfold kyberDecapsBytes; rw [hdrop, hAgree.2.2.2.2.2.2 kpkSec ct]; rfl

end Symbolic.Swarm.CREF.Cli.Slots
