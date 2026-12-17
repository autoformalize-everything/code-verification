/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Swarm.SHARED.StateSizePure

/-!
# SPQR V1 Wire Weights, Decode Bounds, and Chain Helpers

Proves protobuf wire decoding and field-merge weight bounds, out-of-order key advance growth
bounds for `ChainEpochDirection` and `Chain`, unified wire/payload weights (`v1FullWeight` /
`v1Weight`) with `decodeState_fullWeight_le` / `decodeState_weight_le` /
`v1State_encodeRaw_le_fullWeight`, and `StatePbOooBounded` helpers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecv

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF.SpqrSemOf
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3 (
  decodeKey_length_lt decodeVarint_length_lt protoPrefixStep_skipField takeExact_eq_take_drop)
open V1State.Chunked (Ct1Acknowledged Ct1Received Ct1Sampled Ct2Sampled EkReceivedCt1Sampled
  KeysSampled)

/-! ## Protobuf Wire Decode Lower Bounds -/

private theorem takeExact_length_eq {n : Nat} {bs sub after : Bytes}
    (h : Proto.takeExact n bs = .ok (sub, after)) :
    sub.length = n ∧ sub.length + after.length = bs.length := by
  rw [takeExact_eq_take_drop] at h; split at h; swap; · nomatch h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  simp only [List.length_take, List.length_drop]; omega

private theorem skipField_length_le {wt : Proto.WireType} {tag : BitVec 32} {bs after : Bytes}
    {depth : Nat} (h : Proto.skipField wt tag bs depth = .ok after) :
    after.length ≤ bs.length :=
  (protoPrefixStep_skipField wt tag depth ()).length_le (v := ())
    (by simp [h, Bind.bind, Except.bind])

private theorem mergeVarintMap_length_lt {α : Type} (f : BitVec 64 → α) {wt : Proto.WireType}
    {bs rest : Bytes} {v : α}
    (h : (do Proto.checkWireType .varint wt; let (x, r) ← Proto.decodeVarint bs; .ok (f x, r)) =
      .ok (v, rest)) :
    rest.length + 1 ≤ bs.length := by
  unfold Proto.checkWireType at h; split at h; · contradiction
  dsimp only [Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨⟨_, _⟩, hdv, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨_, rfl⟩
  exact decodeVarint_length_lt hdv

private theorem mergeUint32_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 32}
    (h : Proto.mergeUint32 wt bs = .ok (v, rest)) : rest.length + 1 ≤ bs.length :=
  mergeVarintMap_length_lt (·.truncate 32) h

private theorem mergeUint64_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 64}
    (h : Proto.mergeUint64 wt bs = .ok (v, rest)) : rest.length + 1 ≤ bs.length := by
  unfold Proto.mergeUint64 Proto.checkWireType at h; split at h; · contradiction
  exact decodeVarint_length_lt h

private theorem mergeInt32_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 32}
    (h : Proto.mergeInt32 wt bs = .ok (v, rest)) : rest.length + 1 ≤ bs.length :=
  mergeVarintMap_length_lt (·.truncate 32) h

private theorem mergeBool_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : Bool}
    (h : Proto.mergeBool wt bs = .ok (v, rest)) : rest.length + 1 ≤ bs.length :=
  mergeVarintMap_length_lt (· != 0#64) h

private theorem mergeBytes_length_le {wt : Proto.WireType} {bs rest v : Bytes}
    (h : Proto.mergeBytes wt bs = .ok (v, rest)) :
    v.length + 1 + rest.length ≤ bs.length ∧ v.length < 2 ^ 64 := by
  unfold Proto.mergeBytes Proto.checkWireType at h; split at h; · contradiction
  dsimp only [Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨⟨len, rest0⟩, hdv, h⟩
  dsimp only at h
  have hlt := decodeVarint_length_lt hdv
  rcases takeExact_length_eq h with ⟨hvlen, hsum⟩
  exact ⟨by omega, by rw [hvlen]; exact len.isLt⟩

/-! ## Varint Length Monotonicity & Subadditivity -/

private theorem encodeVarintAux_mono : ∀ (fuel : Nat) {u v : BitVec 64}, u ≤ v →
      (Proto.encodeVarintAux fuel u).length ≤ (Proto.encodeVarintAux fuel v).length
  | 0, _, _, _ => by simp [Proto.encodeVarintAux]
  | fuel + 1, u, v, huv => by
    unfold Proto.encodeVarintAux; split
    · split <;> simp
    · split
      · rename_i hnu hv; rw [BitVec.lt_def] at hnu hv; rw [BitVec.le_def] at huv; omega
      · simp only [List.length_cons]
        have hshift : u >>> 7 ≤ v >>> 7 := by
          rw [BitVec.le_def] at huv ⊢
          simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          exact Nat.div_le_div_right huv
        have ih := encodeVarintAux_mono fuel hshift; omega

private theorem encodeVarint_mono {u v : BitVec 64} (huv : u ≤ v) :
    (Proto.encodeVarint u).length ≤ (Proto.encodeVarint v).length :=
  encodeVarintAux_mono 10 huv

private theorem encodeVarintAux_length_le_of_shift : ∀ (fuel k : Nat) (v : BitVec 64),
      fuel ≤ 10 → k ≤ fuel → v >>> (7 * k) < 0x80#64 →
      (Proto.encodeVarintAux fuel v).length ≤ k + 1
  | 0, 0, _, _, _, _ => by simp [Proto.encodeVarintAux]
  | 0, _ + 1, _, _, hkf, _ => by omega
  | fuel + 1, 0, v, _, _, hlt => by simp [Proto.encodeVarintAux, show v < 0x80#64 by simpa using hlt]
  | fuel + 1, k + 1, v, hfuel, hkf, hlt => by
    unfold Proto.encodeVarintAux; split; · simp
    simp only [List.length_cons]
    have hsh : (v >>> 7) >>> (7 * k) = v >>> (7 * (k + 1)) := by
      ext i; simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight]; congr 1; omega
    have ih := encodeVarintAux_length_le_of_shift fuel k (v >>> 7) (by omega) (by omega) (hsh ▸ hlt)
    omega

private theorem varint_acc_shift_step (idx : Nat) (acc : BitVec 64) (b : BitVec 8)
    (hidx : idx < 9) (hacc : acc >>> (7 * idx) = 0#64) :
    (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))) >>> (7 * idx) < 0x80#64 ∧
    (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))) >>> (7 * (idx + 1)) = 0#64 := by
  have hor : ∀ (a c : BitVec 64) (n : Nat), (a ||| c) >>> n = (a >>> n) ||| (c >>> n) := by
    intro a c n; ext i; simp only [BitVec.getElem_ushiftRight, BitVec.getElem_or, BitVec.getLsbD_or]
  have hacc2 : acc >>> (7 * (idx + 1)) = 0#64 := by
    have hsh : acc >>> (7 * (idx + 1)) = (acc >>> (7 * idx)) >>> 7 := by
      ext i; simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight]; congr 1; omega
    rw [hsh, hacc]; rfl
  rw [hor, hacc, BitVec.zero_or, hor, hacc2, BitVec.zero_or]
  have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert b; decide)

private theorem decodeVarintAux_encodeVarint_length_le :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs rest : Bytes) (v : BitVec 64),
      idx + fuel ≤ 10 → acc >>> (7 * idx) = 0#64 →
      Proto.decodeVarintAux fuel idx acc bs = .ok (v, rest) →
      (Proto.encodeVarint v).length + rest.length ≤ idx + bs.length
  | 0, _, _, _, _, _, _, _, h => by simp [Proto.decodeVarintAux] at h
  | _ + 1, _, _, [], _, _, _, _, h => by simp [Proto.decodeVarintAux] at h
  | fuel + 1, idx, acc, b :: bs, rest, v, hif, hacc, h => by
    simp only [Proto.decodeVarintAux] at h; split at h
    · rename_i hidx9; have hidx_eq : idx = 9 := by simpa using hidx9
      split at h; · contradiction
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; subst hidx_eq
      have hlt9 : (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 63)) >>> (7 * 9) < 0x80#64 := by
        rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 63)).isLt; change _ < 128; omega
      have := encodeVarintAux_length_le_of_shift 10 9 _ (by omega) (by omega) hlt9
      simp only [Proto.encodeVarint, List.length_cons]; omega
    · rename_i hidx9; have hidx_lt : idx < 9 := by simp at hidx9; omega
      rcases varint_acc_shift_step idx acc b hidx_lt hacc with ⟨hlt_cur, hacc_next⟩
      split at h
      · rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
        have := encodeVarintAux_length_le_of_shift 10 idx _ (by omega) (by omega) hlt_cur
        simp only [Proto.encodeVarint, List.length_cons]; omega
      · have ih := decodeVarintAux_encodeVarint_length_le fuel (idx + 1)
          (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))) bs rest v (by omega) hacc_next h
        simp only [List.length_cons]; omega

private theorem decodeVarint_encodeVarint_length_le {bs rest : Bytes} {v : BitVec 64}
    (h : Proto.decodeVarint bs = .ok (v, rest)) :
    (Proto.encodeVarint v).length + rest.length ≤ bs.length := by
  have := decodeVarintAux_encodeVarint_length_le 10 0 0#64 bs rest v (by omega) rfl h; omega

private theorem encodeVarintAux_fuel_mono : ∀ (fuel : Nat) (v : BitVec 64),
      (Proto.encodeVarintAux fuel v).length ≤ (Proto.encodeVarintAux (fuel + 1) v).length
  | 0, _ => by unfold Proto.encodeVarintAux; split <;> simp
  | fuel + 1, v => by
    conv_lhs => unfold Proto.encodeVarintAux
    conv_rhs => unfold Proto.encodeVarintAux
    split; · simp
    simp only [List.length_cons]; have := encodeVarintAux_fuel_mono fuel (v >>> 7); omega

private theorem encodeVarintAux_length_pos : ∀ (fuel : Nat) (v : BitVec 64),
      1 ≤ (Proto.encodeVarintAux fuel v).length
  | 0, _ => by simp [Proto.encodeVarintAux]
  | _ + 1, _ => by unfold Proto.encodeVarintAux; split <;> simp

private theorem encodeVarintAux_subadd : ∀ (fuel : Nat) {w u v : BitVec 64},
      w.toNat ≤ u.toNat + v.toNat →
      (Proto.encodeVarintAux fuel w).length ≤
        (Proto.encodeVarintAux fuel u).length + (Proto.encodeVarintAux fuel v).length
  | 0, _, _, _, _ => by simp [Proto.encodeVarintAux]
  | fuel + 1, w, u, v, h => by
    have hpu := encodeVarintAux_length_pos (fuel + 1) u
    have hpv := encodeVarintAux_length_pos (fuel + 1) v
    by_cases hw : w < 128#64
    · have : (Proto.encodeVarintAux (fuel + 1) w).length = 1 := by simp [Proto.encodeVarintAux, hw]
      omega
    · have hlw : (Proto.encodeVarintAux (fuel + 1) w).length =
          (Proto.encodeVarintAux fuel (w >>> 7)).length + 1 := by simp [Proto.encodeVarintAux, hw]
      have hstep : ∀ a b : BitVec 64, w.toNat ≤ a.toNat + b.toNat → ¬ a < 128#64 →
          (Proto.encodeVarintAux (fuel + 1) w).length ≤
            (Proto.encodeVarintAux (fuel + 1) a).length +
            (Proto.encodeVarintAux (fuel + 1) b).length := fun a b hab ha => by
        have hla : (Proto.encodeVarintAux (fuel + 1) a).length =
            (Proto.encodeVarintAux fuel (a >>> 7)).length + 1 := by simp [Proto.encodeVarintAux, ha]
        have hfb := encodeVarintAux_fuel_mono fuel b
        rw [BitVec.lt_def] at ha; change ¬ a.toNat < 128 at ha
        have ih := encodeVarintAux_subadd fuel (w := w >>> 7) (u := a >>> 7) (v := b)
          (by rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]; omega)
        omega
      by_cases hu : u < 128#64
      · by_cases hv : v < 128#64
        · have hw7 : w >>> 7 < 128#64 := by
            rw [BitVec.lt_def] at hu hv ⊢; rw [BitVec.toNat_ushiftRight]; change _ < 128 at hu hv ⊢; omega
          have : (Proto.encodeVarintAux fuel (w >>> 7)).length = 1 := by
            cases fuel <;> simp [Proto.encodeVarintAux, hw7]
          omega
        · have := hstep v u (by omega) hv; omega
      · exact hstep u v h hu

/-! ## Generic `mergeFieldsLoop` / `mergeMessage` Weight Bounds -/

private theorem mergeMessage_eq_ok {M : Type}
    {mf : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    {wt : Proto.WireType} {prev m' : M} {bs after : Bytes} {depth : Nat}
    (h : Proto.mergeMessage mf wt prev bs depth = .ok (m', after)) :
    ∃ depth' len sub, depth = depth' + 1 ∧ sub.length = len.toNat ∧
      (Proto.encodeVarint len).length + sub.length + after.length ≤ bs.length ∧
      1 + sub.length + after.length ≤ bs.length ∧
      Proto.mergeFieldsLoop mf sub.length prev sub depth' = .ok m' := by
  unfold Proto.mergeMessage Proto.checkWireType at h; split at h; · contradiction
  dsimp only [Bind.bind, Except.bind] at h; split at h; · contradiction
  rename_i depth'
  rcases except_bind_eq_ok h with ⟨⟨len, rest0⟩, hdv, h⟩
  rcases except_bind_eq_ok h with ⟨⟨sub, after1⟩, htake, h⟩
  rcases except_bind_eq_ok h with ⟨m1, hloop, h⟩
  dsimp only at htake hloop h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  have hdv_lt := decodeVarint_length_lt hdv
  have hdv_enc := decodeVarint_encodeVarint_length_le hdv
  rcases takeExact_length_eq htake with ⟨hsub, hsum⟩
  exact ⟨depth', len, sub, rfl, hsub, by omega, by omega, hloop⟩

private theorem mergeFieldsLoop_weight_le_inv {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (depth bound : Nat)
    (hstep : ∀ m tag wt rest m' rest', w m + rest.length < bound →
      mergeField m tag wt rest depth = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1) :
    ∀ (fuel : Nat) (m m' : M) (bs : Bytes), w m + bs.length < bound →
      Proto.mergeFieldsLoop mergeField fuel m bs depth = .ok m' → w m' ≤ w m + bs.length
  | _, m, m', [], _, h => by simp [Proto.mergeFieldsLoop] at h; subst h; simp
  | 0, _, _, _ :: _, _, h => by simp [Proto.mergeFieldsLoop] at h
  | fuel + 1, m, m', b :: bs, hlt, h => by
    unfold Proto.mergeFieldsLoop at h
    rcases except_bind_eq_ok h with ⟨⟨⟨tag, wt⟩, rest⟩, hdk, h⟩
    rcases except_bind_eq_ok h with ⟨⟨m1, rest'⟩, hmf, h⟩
    have h1 := decodeKey_length_lt hdk; simp only [List.length_cons] at h1 hlt ⊢
    have h2 := hstep m tag wt rest m1 rest' (by omega) hmf
    have ih := mergeFieldsLoop_weight_le_inv mergeField w depth bound hstep fuel m1 m' rest'
      (by omega) h
    omega

private theorem mergeFieldsLoop_weight_le {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (depth : Nat)
    (hstep : ∀ m tag wt rest m' rest', mergeField m tag wt rest depth = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1)
    (fuel : Nat) (m m' : M) (bs : Bytes)
    (h : Proto.mergeFieldsLoop mergeField fuel m bs depth = .ok m') :
    w m' ≤ w m + bs.length :=
  mergeFieldsLoop_weight_le_inv mergeField w depth (w m + bs.length + 1)
    (fun m tag wt rest m' rest' _ hmf => hstep m tag wt rest m' rest' hmf)
    fuel m m' bs (by omega) h

private theorem mergeMessage_weight_le {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (depth : Nat)
    (hstep : ∀ d m tag wt rest m' rest', mergeField m tag wt rest d = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1)
    (wt : Proto.WireType) (prev m' : M) (bs after : Bytes)
    (h : Proto.mergeMessage mergeField wt prev bs depth = .ok (m', after)) :
    w m' + after.length ≤ w prev + bs.length := by
  rcases mergeMessage_eq_ok h with ⟨depth', _, sub, _, _, _, hlen, hloop⟩
  have := mergeFieldsLoop_weight_le mergeField w depth' (hstep depth') sub.length prev m' sub hloop
  omega

@[expose] def optWeight {M : Type} (w : M → Nat) : Option M → Nat
  | none => 0
  | some m => w m

private theorem mergeOptMessage_weight_le {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (hdef : w default = 0) (depth : Nat)
    (hstep : ∀ d m tag wt rest m' rest', mergeField m tag wt rest d = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1)
    (wt : Proto.WireType) (opt opt' : Option M) (bs after : Bytes)
    (h : Proto.mergeOptMessage mergeField wt opt bs depth = .ok (opt', after)) :
    optWeight w opt' + after.length ≤ optWeight w opt + bs.length := by
  unfold Proto.mergeOptMessage at h
  rcases except_bind_eq_ok h with ⟨⟨m0', after0⟩, hm, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  have hm1 := mergeMessage_weight_le mergeField w depth hstep wt (opt.getD default) m0' bs after0 hm
  cases opt <;> simp only [Option.getD_none, Option.getD_some, hdef, optWeight] at hm1 ⊢ <;> omega

private theorem mergeOptMessage_rest_length_le {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (wt : Proto.WireType) (opt opt' : Option M) (bs after : Bytes) (depth : Nat)
    (h : Proto.mergeOptMessage mergeField wt opt bs depth = .ok (opt', after)) :
    after.length + 1 ≤ bs.length := by
  unfold Proto.mergeOptMessage at h
  rcases except_bind_eq_ok h with ⟨⟨_, _⟩, hm, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  rcases mergeMessage_eq_ok hm with ⟨_, _, _, _, _, _, hlen, _⟩; omega

private theorem mergeUint32_encodeUint32Field_length_le (tag : BitVec 32) {wt : Proto.WireType}
    {bs rest : Bytes} {v : BitVec 32} (htag : (Proto.encodeKey tag .varint).length = 1)
    (h : Proto.mergeUint32 wt bs = .ok (v, rest)) :
    (Proto.encodeUint32Field tag v).length + rest.length ≤ bs.length + 1 := by
  unfold Proto.mergeUint32 Proto.checkWireType at h; split at h; · contradiction
  dsimp only [Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨⟨v64, rest0⟩, hdv, h⟩; dsimp only at h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  have hd := decodeVarint_encodeVarint_length_le hdv
  have hm := encodeVarint_mono (show (v64.truncate 32).zeroExtend 64 ≤ v64 by
    rw [BitVec.le_def]; simp only [BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _))
  unfold Proto.encodeUint32Field; split; · simp; omega
  rw [List.length_append, htag]; omega

private theorem mergeBytes_encodeBytesUncond_length_le (tag : BitVec 32) {wt : Proto.WireType}
    {bs rest v : Bytes} (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (h : Proto.mergeBytes wt bs = .ok (v, rest)) :
    (Proto.encodeBytesUncond tag v).length + rest.length ≤ bs.length + 1 := by
  unfold Proto.mergeBytes Proto.checkWireType at h; split at h; · contradiction
  dsimp only [Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨⟨len, rest0⟩, hdv, h⟩; dsimp only at h
  have hd := decodeVarint_encodeVarint_length_le hdv
  rcases takeExact_length_eq h with ⟨hvlen, hsum⟩
  have hlen_eq : BitVec.ofNat 64 v.length = len := by
    rw [hvlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold Proto.encodeBytesUncond
  rw [List.length_append, List.length_append, htag, hlen_eq]; omega

private theorem mergeBytes_encodeBytesField_length_le (tag : BitVec 32) {wt : Proto.WireType}
    {bs rest v : Bytes} (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (h : Proto.mergeBytes wt bs = .ok (v, rest)) :
    (Proto.encodeBytesField tag v).length + rest.length ≤ bs.length + 1 := by
  have h1 := mergeBytes_encodeBytesUncond_length_le tag htag h
  unfold Proto.encodeBytesField; split <;> [simp; skip] <;> omega

private theorem foldr_append_snoc {α : Type} (f : α → Bytes) (xs : List α) (x : α) :
    (xs ++ [x]).foldr (fun y acc => f y ++ acc) [] =
      xs.foldr (fun y acc => f y ++ acc) [] ++ f x := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, List.foldr_cons, ih, List.append_assoc]

@[scoped simp] theorem encodeRepeatedMessage_cons {M : Type} (encodeRaw : M → Bytes)
    (tag : BitVec 32) (m : M) (ms : List M) :
    Proto.encodeRepeatedMessage encodeRaw tag (m :: ms) =
      Proto.encodeMessage encodeRaw tag m ++ Proto.encodeRepeatedMessage encodeRaw tag ms := rfl

private theorem encodeRepeatedMessage_append {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32)
    (ms : List M) (m : M) :
    Proto.encodeRepeatedMessage encodeRaw tag (ms ++ [m]) =
      Proto.encodeRepeatedMessage encodeRaw tag ms ++ Proto.encodeMessage encodeRaw tag m :=
  foldr_append_snoc (Proto.encodeMessage encodeRaw tag) ms m

private theorem encodeRepeatedBytes_cons (tag : BitVec 32) (x : Bytes) (xs : List Bytes) :
    Proto.encodeRepeatedBytes tag (x :: xs) =
      Proto.encodeBytesUncond tag x ++ Proto.encodeRepeatedBytes tag xs := rfl

private theorem encodeRepeatedBytes_append (tag : BitVec 32) (xs : List Bytes) (x : Bytes) :
    Proto.encodeRepeatedBytes tag (xs ++ [x]) =
      Proto.encodeRepeatedBytes tag xs ++ Proto.encodeBytesUncond tag x :=
  foldr_append_snoc (Proto.encodeBytesUncond tag) xs x

private theorem mergeRepeatedBytes_encodeRepeatedBytes_length_le (tag : BitVec 32)
    {wt : Proto.WireType} {xs xs' : List Bytes} {bs rest : Bytes}
    (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (h : Proto.mergeRepeatedBytes wt xs bs = .ok (xs', rest)) :
    (Proto.encodeRepeatedBytes tag xs').length + rest.length ≤
      (Proto.encodeRepeatedBytes tag xs).length + bs.length + 1 := by
  unfold Proto.mergeRepeatedBytes at h
  rcases except_bind_eq_ok h with ⟨⟨v, rest'⟩, hm, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  have h1 := mergeBytes_encodeBytesUncond_length_le tag htag hm
  rw [encodeRepeatedBytes_append, List.length_append]; omega

local macro "close_skip_branch" h:ident : tactic => `(tactic| (
  rcases except_bind_eq_ok $h:ident with ⟨bs', hs, $h:ident⟩
  rcases Prod.mk.inj (Except.ok.inj $h:ident) with ⟨hm', hrest'⟩
  subst hm'; subst hrest'
  have := skipField_length_le hs; omega))

local macro "solve_merge_field" fn:ident h:ident hm:ident v:ident bs':ident body:tactic : tactic =>
  `(tactic| (
    unfold $fn at $h:ident; repeat' split at $h:ident
    all_goals first
      | (rcases except_bind_eq_ok $h:ident with ⟨⟨$v:ident, $bs':ident⟩, $hm:ident, $h:ident⟩
         rcases Prod.mk.inj (Except.ok.inj $h:ident) with ⟨hm', hrest'⟩
         subst hm'; subst hrest'; $body)
      | close_skip_branch $h))

/-! ## `EpochDirectionPB`, `ChainEpochPB`, `ChainPB`, `VersionNegotiationPB` -/

private theorem epochDir_mergeField_length_le (depth : Nat) (m : EpochDirectionPB) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : EpochDirectionPB) (rest' : Bytes)
    (h : EpochDirectionPB.mergeField m tag wt rest depth = .ok (m', rest')) :
    (EpochDirectionPB.encodeRaw m').length + rest'.length ≤
      (EpochDirectionPB.encodeRaw m).length + rest.length + 1 := by
  solve_merge_field EpochDirectionPB.mergeField h hm v bs' (
    first
    | (have := mergeUint32_encodeUint32Field_length_le 1#32 rfl hm
       simp only [EpochDirectionPB.encodeRaw, List.length_append] at *; omega)
    | (have := mergeBytes_encodeBytesField_length_le 2#32 rfl hm
       simp only [EpochDirectionPB.encodeRaw, List.length_append] at *; omega)
    | (have := mergeBytes_encodeBytesField_length_le 3#32 rfl hm
       simp only [EpochDirectionPB.encodeRaw, List.length_append] at *; omega))

private theorem mergeOptMessage_epochDir_length_le (tag : BitVec 32) (wt : Proto.WireType)
    (opt opt' : Option EpochDirectionPB) (rest rest' : Bytes) (depth : Nat)
    (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (hlt : (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt).length + rest.length < 2 ^ 64)
    (h : Proto.mergeOptMessage EpochDirectionPB.mergeField wt opt rest depth = .ok (opt', rest')) :
    (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt').length + rest'.length ≤
      (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt).length + rest.length + 1 := by
  unfold Proto.mergeOptMessage at h
  rcases except_bind_eq_ok h with ⟨⟨d', after⟩, hm, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  rcases mergeMessage_eq_ok hm with ⟨depth', len, sub, _, hsub_len, hdv_len, _, hloop⟩
  have hd1 := mergeFieldsLoop_weight_le EpochDirectionPB.mergeField
    (fun d => (EpochDirectionPB.encodeRaw d).length) depth' (epochDir_mergeField_length_le depth')
    sub.length (opt.getD default) d' sub hloop
  cases opt with
  | none =>
    have hdef : (EpochDirectionPB.encodeRaw (default : EpochDirectionPB)).length = 0 := rfl
    simp only [Option.getD_none, hdef, Nat.zero_add] at hd1
    have hm_var := encodeVarint_mono (show BitVec.ofNat 64 (EpochDirectionPB.encodeRaw d').length ≤ len by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    simp only [Proto.encodeOptMessage, Proto.encodeMessage, List.length_nil, List.length_append, htag]
    omega
  | some d0 =>
    simp only [Option.getD_some] at hd1
    simp only [Proto.encodeOptMessage, Proto.encodeMessage, List.length_append, htag] at hlt ⊢
    have hm_var : (Proto.encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw d').length)).length ≤
        (Proto.encodeVarint (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw d0).length)).length +
          (Proto.encodeVarint len).length := encodeVarintAux_subadd 10 (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)
    omega

private theorem chainEpoch_mergeField_length_le (m : ChainEpochPB) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (depth : Nat) (m' : ChainEpochPB) (rest' : Bytes)
    (hlt : (ChainEpochPB.encodeRaw m).length + rest.length < 2 ^ 64)
    (h : ChainEpochPB.mergeField m tag wt rest depth = .ok (m', rest')) :
    (ChainEpochPB.encodeRaw m').length + rest'.length ≤
      (ChainEpochPB.encodeRaw m).length + rest.length + 1 := by
  simp only [ChainEpochPB.encodeRaw, List.length_append] at hlt
  solve_merge_field ChainEpochPB.mergeField h hm v bs' (
    first
    | (have := mergeOptMessage_epochDir_length_le 1#32 wt m.send v rest bs' depth rfl (by omega) hm
       simp only [ChainEpochPB.encodeRaw, List.length_append]; omega)
    | (have := mergeOptMessage_epochDir_length_le 2#32 wt m.recv v rest bs' depth rfl (by omega) hm
       simp only [ChainEpochPB.encodeRaw, List.length_append]; omega))

private theorem mergeRepeatedMessage_chainEpoch_length_le (wt : Proto.WireType)
    (ms ms' : List ChainEpochPB) (rest rest' : Bytes) (depth : Nat)
    (h : Proto.mergeRepeatedMessage ChainEpochPB.mergeField wt ms rest depth = .ok (ms', rest')) :
    (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ms').length + rest'.length ≤
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ms).length + rest.length + 1 := by
  unfold Proto.mergeRepeatedMessage at h
  rcases except_bind_eq_ok h with ⟨⟨e', after⟩, hm, h⟩
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  rcases mergeMessage_eq_ok hm with ⟨depth', len, sub, _, hsub_len, hdv_len, _, hloop⟩
  have hdef : (ChainEpochPB.encodeRaw (default : ChainEpochPB)).length = 0 := rfl
  have he1 := mergeFieldsLoop_weight_le_inv ChainEpochPB.mergeField
    (fun e => (ChainEpochPB.encodeRaw e).length) depth' (2 ^ 64)
    (fun m tag wt r m' r' hlt hmf => chainEpoch_mergeField_length_le m tag wt r depth' m' r' hlt hmf)
    sub.length default e' sub (by rw [hdef, Nat.zero_add, hsub_len]; exact len.isLt) hloop
  rw [hdef, Nat.zero_add] at he1
  have hm_var := encodeVarint_mono (show BitVec.ofNat 64 (ChainEpochPB.encodeRaw e').length ≤ len by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hkey : (Proto.encodeKey 3#32 .lengthDelimited).length = 1 := rfl
  rw [encodeRepeatedMessage_append, List.length_append]
  simp only [Proto.encodeMessage, List.length_append, hkey]; omega

abbrev linkToPb (link : ChainEpoch) : ChainEpochPB :=
  { send := some link.send.intoPb, recv := some link.recv.intoPb }

@[expose] def chainWeight (c : ChainPB) : Nat :=
  (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 c.links).length + c.nextRoot.length

@[expose] def optChainWeight : Option ChainPB → Nat := optWeight chainWeight

private theorem chainPB_mergeField_weight_le (d : Nat) (m : ChainPB) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : ChainPB) (rest' : Bytes)
    (h : ChainPB.mergeField m tag wt rest d = .ok (m', rest')) :
    chainWeight m' + rest'.length ≤ chainWeight m + rest.length + 1 := by
  solve_merge_field ChainPB.mergeField h hm v bs' (
    first
    | (have := mergeInt32_length_lt hm; simp only [chainWeight]; omega)
    | (have := mergeUint64_length_lt hm; simp only [chainWeight]; omega)
    | (have := mergeRepeatedMessage_chainEpoch_length_le wt m.links v rest bs' d hm
       simp only [chainWeight]; omega)
    | (rcases mergeBytes_length_le hm with ⟨_, _⟩; simp only [chainWeight]; omega)
    | (have := mergeOptMessage_rest_length_le ChainParamsPB.mergeField wt m.params v rest bs' d hm
       simp only [chainWeight]; omega))

@[expose] def vnWeight (v : VersionNegotiationPB) : Nat := v.authKey.length
@[expose] def optVnWeight : Option VersionNegotiationPB → Nat := optWeight vnWeight

private theorem vnPB_mergeField_weight_le (d : Nat) (m : VersionNegotiationPB) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : VersionNegotiationPB) (rest' : Bytes)
    (h : VersionNegotiationPB.mergeField m tag wt rest d = .ok (m', rest')) :
    vnWeight m' + rest'.length ≤ vnWeight m + rest.length + 1 := by
  solve_merge_field VersionNegotiationPB.mergeField h hm v bs' (
    first
    | (rcases mergeBytes_length_le hm with ⟨_, _⟩; simp only [vnWeight]; omega)
    | (have := mergeInt32_length_lt hm; simp only [vnWeight]; omega)
    | (have := mergeOptMessage_rest_length_le ChainParamsPB.mergeField wt m.chainParams v rest bs' d hm
       simp only [vnWeight]; omega))

private theorem chainParamsPB_encodeOptMessage_length_le (tag : BitVec 32)
    (opt : Option ChainParamsPB) :
    (Proto.encodeOptMessage ChainParamsPB.encodeRaw tag opt).length ≤ 66 := by
  cases opt with
  | none => simp [Proto.encodeOptMessage]
  | some p =>
    have hm := encodeMessage_length_le ChainParamsPB.encodeRaw tag p
    simp only [ChainParamsPB.encodeRaw, List.length_append] at hm
    have := encodeUint32Field_length_le 1#32 p.maxJump
    have := encodeUint32Field_length_le 2#32 p.maxOooKeys
    simpa [Proto.encodeOptMessage] using by omega

theorem vnPB_encodeOptMessage_length_le (opt : Option VersionNegotiationPB) :
    (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt).length ≤ optVnWeight opt + 154 := by
  cases opt with
  | none => simp [Proto.encodeOptMessage, optVnWeight, optWeight]
  | some v =>
    have hm := encodeMessage_length_le VersionNegotiationPB.encodeRaw 1#32 v
    simp only [VersionNegotiationPB.encodeRaw, List.length_append] at hm
    have := encodeBytesField_length_le 1#32 v.authKey
    have := encodeInt32Field_length_le 2#32 v.direction
    have := encodeInt32Field_length_le 3#32 v.minVersion
    have := chainParamsPB_encodeOptMessage_length_le 4#32 v.chainParams
    simp only [Proto.encodeOptMessage, optVnWeight, optWeight, vnWeight]; omega

theorem chainPB_encodeOptMessage_length_le (c : ChainPB) :
    (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 (some c)).length ≤ chainWeight c + 176 := by
  have hm := encodeMessage_length_le ChainPB.encodeRaw 2#32 c
  simp only [ChainPB.encodeRaw, List.length_append] at hm
  have := encodeInt32Field_length_le 1#32 c.direction
  have := encodeUint64Field_length_le 2#32 c.currentEpoch
  have := encodeBytesField_length_le 4#32 c.nextRoot
  have := encodeUint64Field_length_le 5#32 c.sendEpoch
  have := chainParamsPB_encodeOptMessage_length_le 6#32 c.params
  simp only [Proto.encodeOptMessage, chainWeight]; omega

/-! ## Out-of-Order Key Advance & `Chain` Weight Bounds -/

private theorem length_le_encodeBytesField (tag : BitVec 32) (bs : Bytes) :
    bs.length ≤ (Proto.encodeBytesField tag bs).length := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond; split
  · rename_i heq; simp [List.isEmpty_iff.mp heq]
  · simp only [List.length_append]; omega

private theorem encodeBytesField_length_le_tag1 (tag : BitVec 32)
    (htag : (Proto.encodeKey tag .lengthDelimited).length = 1) (bs : Bytes) :
    (Proto.encodeBytesField tag bs).length ≤ bs.length + 12 := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond; split
  · simp
  · rw [List.length_append, List.length_append, htag]
    have := encodeVarint_length_le (BitVec.ofNat 64 bs.length); omega

private theorem key_ooo_encodeRaw_le (hkdf : HkdfFn) (ed : ChainEpochDirection)
    (atIdx : BitVec 32) (params : ChainParamsPB) {ed' : ChainEpochDirection} {out : Bytes}
    (hooo : params.maxOooKeysOrDefault.toNat ≤ 2000) (h : ed.key hkdf atIdx params = .ok (ed', out)) :
    (EpochDirectionPB.encodeRaw ed'.intoPb).length ≤
      (EpochDirectionPB.encodeRaw ed.intoPb).length + 72112 := by
  unfold ChainEpochDirection.key at h; dsimp only [] at h; split at h
  · rcases except_bind_eq_ok h with ⟨⟨prev', out'⟩, hget, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    have hp := KeyHistory.get_length_le ed.prev atIdx ed.ctr params hget
    simp only [ChainEpochDirection.intoPb, EpochDirectionPB.encodeRaw, List.length_append]
    have h3 := encodeBytesField_length_le 3#32 prev'.data
    have h3_old := length_le_encodeBytesField 3#32 ed.prev.data; omega
  · repeat (split at h; · contradiction)
    set self0 := if atIdx > ed.ctr + params.maxOooKeysOrDefault then
      { ed with prev := ed.prev.clear } else ed
    rcases except_bind_eq_ok h with ⟨self1, hadv, h⟩
    rcases except_bind_eq_ok h with ⟨prevGc, hgc, h⟩
    rcases except_bind_eq_ok h with ⟨⟨next', ctr', _, outKey⟩, hnk, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    have h0 : self0.prev.data.length ≤ ed.prev.data.length := by
      dsimp [self0]; split <;> simp [KeyHistory.clear]
    have ⟨_, _, hadvp⟩ := ChainEpochDirection.keyAdvanceLoop_length_le hkdf self0 atIdx params hadv
    have hgcp := KeyHistory.gc_length_le self1.prev self1.ctr params (ChainResult.ofPanic_eq_ok.mp hgc)
    have ⟨hn, _⟩ := ChainEpochDirection.nextKeyInternal_length_le hkdf self1.next self1.ctr
      (ChainResult.ofPanic_eq_ok.mp hnk)
    simp only [ChainEpochDirection.intoPb, EpochDirectionPB.encodeRaw, List.length_append]
    have h1 : (Proto.encodeUint32Field 1#32 ctr').length ≤ 12 := by
      unfold Proto.encodeUint32Field; split; · simp
      rw [List.length_append]; have : (Proto.encodeKey 1#32 .varint).length = 1 := rfl
      have := encodeVarint_length_le (ctr'.zeroExtend 64); omega
    have h2 := encodeBytesField_length_le_tag1 2#32 rfl next'
    have h3 := encodeBytesField_length_le_tag1 3#32 rfl prevGc.data
    have h3_old := length_le_encodeBytesField 3#32 ed.prev.data; omega

private theorem ced_fromPb_intoPb {pb : EpochDirectionPB} {ced : ChainEpochDirection}
    (h : ChainEpochDirection.fromPb pb = .ok ced) : ced.intoPb = pb := by
  unfold ChainEpochDirection.fromPb at h; split at h; · contradiction
  cases h; cases pb; rfl

private theorem chain_linksFromPb_map_eq : ∀ (pbs : List ChainEpochPB) (links : List ChainEpoch),
      Chain.linksFromPb pbs = .ok links → links.map linkToPb = pbs
  | [], links, h => by simp [Chain.linksFromPb] at h; subst h; rfl
  | link :: rest, links, h => by
    unfold Chain.linksFromPb at h
    cases hs : link.send with
    | none => simp [hs, Bind.bind, Except.bind] at h
    | some sendPb =>
      rw [hs] at h; dsimp only [Bind.bind, Except.bind] at h
      rcases except_bind_eq_ok h with ⟨send, hsend, h⟩
      cases hr : link.recv with
      | none => simp [hr] at h
      | some recvPb =>
        rw [hr] at h; dsimp only [Bind.bind, Except.bind] at h
        rcases except_bind_eq_ok h with ⟨recv, hrecv, h⟩
        rcases except_bind_eq_ok h with ⟨tail, htail, h⟩; cases h
        cases link; simp only at hs hr; subst hs hr
        simp [linkToPb, ced_fromPb_intoPb hsend, ced_fromPb_intoPb hrecv,
          chain_linksFromPb_map_eq rest tail htail]

theorem chain_fromPb_weight_eq {pb : ChainPB} {c : Chain} (h : Chain.fromPb pb = .ok c) :
    chainWeight c.intoPb = chainWeight pb := by
  unfold Chain.fromPb at h
  cases hd : Direction.fromI32? pb.direction <;> simp [hd, Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨links, hl, h⟩
  cases hp : pb.params <;> simp [hp] at h
  cases h; simp only [Chain.intoPb, chainWeight, chain_linksFromPb_map_eq pb.links links hl]

private theorem newLink_encodeMessage_le (genr8r : Bytes) (dir : Direction) :
    (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32
      (linkToPb { send := Chain.cedForDirection genr8r dir,
                  recv := Chain.cedForDirection genr8r dir.switch })).length ≤ 174 := by
  have hced : ∀ d : Direction,
      (EpochDirectionPB.encodeRaw (Chain.cedForDirection genr8r d).intoPb).length ≤ 54 := fun d => by
    cases d <;> {
      unfold Chain.cedForDirection ChainEpochDirection.new ChainEpochDirection.intoPb
        KeyHistory.new EpochDirectionPB.encodeRaw; dsimp only
      have h0 : Proto.encodeUint32Field 1#32 0#32 = [] := rfl
      have h3 : Proto.encodeBytesField 3#32 [] = [] := rfl
      rw [h0, h3, List.nil_append, List.append_nil]
      have := encodeBytesField_length_le 2#32 ((genr8r.drop 32).take 32)
      have := encodeBytesField_length_le 2#32 ((genr8r.drop 64).take 32)
      have : ((genr8r.drop 32).take 32).length ≤ 32 := by simp
      have : ((genr8r.drop 64).take 32).length ≤ 32 := by simp
      omega }
  have hm := encodeMessage_length_le ChainEpochPB.encodeRaw 3#32
    (linkToPb { send := Chain.cedForDirection genr8r dir,
                recv := Chain.cedForDirection genr8r dir.switch })
  simp only [ChainEpochPB.encodeRaw, linkToPb, Proto.encodeOptMessage, List.length_append] at hm ⊢
  have := encodeMessage_length_le EpochDirectionPB.encodeRaw 1#32 (Chain.cedForDirection genr8r dir).intoPb
  have := encodeMessage_length_le EpochDirectionPB.encodeRaw 2#32 (Chain.cedForDirection genr8r dir.switch).intoPb
  have := hced dir; have := hced dir.switch; omega

theorem chain_new_weight_le {hkdf : HkdfFn} {k : Bytes} {dir : Direction} {params : ChainParamsPB}
    {c : Chain} (h : Chain.new hkdf k dir params = .ok c) : chainWeight c.intoPb ≤ 206 := by
  unfold Chain.new at h; cases h
  simp only [Chain.intoPb, chainWeight, List.map, Proto.encodeRepeatedMessage, List.foldr, List.append_nil]
  have hlink := newLink_encodeMessage_le (hkdf (List.replicate 32 0#8) k chainStartInfo 96) dir
  dsimp only [linkToPb] at hlink
  have : ((hkdf (List.replicate 32 0#8) k chainStartInfo 96).take 32).length ≤ 32 := by simp
  omega

theorem chain_addEpoch_weight_le {hkdf : HkdfFn} {c0 c1 : Chain} {es : EpochSecret}
    (h : c0.addEpoch hkdf es = .ok c1) : chainWeight c1.intoPb ≤ chainWeight c0.intoPb + 206 := by
  unfold Chain.addEpoch at h; repeat (split at h; · contradiction)
  cases h; simp only [Chain.intoPb, chainWeight, List.map_append, List.map]
  rw [encodeRepeatedMessage_append, List.length_append]
  have hlink := newLink_encodeMessage_le (hkdf c0.nextRoot es.secret chainAddEpochInfo 96) c0.dir
  dsimp only [linkToPb] at hlink
  have : ((hkdf c0.nextRoot es.secret chainAddEpochInfo 96).take 32).length ≤ 32 := by simp
  omega

theorem spqrOooBounded_nil : SpqrOooBounded [] := by
  intro st hdec
  have h0 : PqRatchetState.decode [] =
      .ok { versionNegotiation := none, chain := none, inner := none } := rfl
  rw [h0] at hdec; cases hdec
  exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem encodeRaw_le_encodeMessage {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32)
    (m : M) : (encodeRaw m).length ≤ (Proto.encodeMessage encodeRaw tag m).length := by
  unfold Proto.encodeMessage; simp only [List.length_append]; omega

theorem encodeRepeatedMessage_drop_le {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) :
    ∀ (k : Nat) (ms : List M),
      (Proto.encodeRepeatedMessage encodeRaw tag (ms.drop k)).length ≤
        (Proto.encodeRepeatedMessage encodeRaw tag ms).length
  | 0, _ => by simp
  | _ + 1, [] => by simp
  | k + 1, _ :: ms => by
    simp only [List.drop_succ_cons, encodeRepeatedMessage_cons, List.length_append]
    have := encodeRepeatedMessage_drop_le encodeRaw tag k ms; omega

theorem encodeRepeatedMessage_set_le {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) (K : Nat) :
    ∀ (xs : List M) (i : Nat) (x x' : M), xs[i]? = some x →
      (Proto.encodeMessage encodeRaw tag x').length ≤ (Proto.encodeMessage encodeRaw tag x).length + K →
      (Proto.encodeRepeatedMessage encodeRaw tag (xs.set i x')).length ≤
        (Proto.encodeRepeatedMessage encodeRaw tag xs).length + K
  | [], _, _, _, hget, _ => by simp at hget
  | _ :: xs, 0, x, x', hget, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp only [List.set_cons_zero, encodeRepeatedMessage_cons, List.length_append]; omega
  | _ :: xs, i + 1, x, x', hget, hle => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, encodeRepeatedMessage_cons, List.length_append]
    have := encodeRepeatedMessage_set_le encodeRaw tag K xs i x x' hget hle; omega

private theorem linkToPb_modify_dir_le (link link' : ChainEpoch) (K : Nat)
    (h1 : (Proto.encodeMessage EpochDirectionPB.encodeRaw 1#32 link'.send.intoPb).length +
          (Proto.encodeMessage EpochDirectionPB.encodeRaw 2#32 link'.recv.intoPb).length ≤
          (Proto.encodeMessage EpochDirectionPB.encodeRaw 1#32 link.send.intoPb).length +
          (Proto.encodeMessage EpochDirectionPB.encodeRaw 2#32 link.recv.intoPb).length + K + 22) :
    (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 (linkToPb link')).length ≤
      (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 (linkToPb link)).length + K + 44 := by
  have hm' := encodeMessage_length_le ChainEpochPB.encodeRaw 3#32 (linkToPb link')
  have hm := encodeRaw_le_encodeMessage ChainEpochPB.encodeRaw 3#32 (linkToPb link)
  simp only [ChainEpochPB.encodeRaw, linkToPb, Proto.encodeOptMessage, List.length_append] at hm' hm ⊢
  omega

theorem linkToPb_modify_send_le (link : ChainEpoch) (send' : ChainEpochDirection) (K : Nat)
    (h : (EpochDirectionPB.encodeRaw send'.intoPb).length ≤
      (EpochDirectionPB.encodeRaw link.send.intoPb).length + K) :
    (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 (linkToPb { link with send := send' })).length ≤
      (Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 (linkToPb link)).length + K + 44 :=
  linkToPb_modify_dir_le link { link with send := send' } K (by
    have := encodeMessage_length_le EpochDirectionPB.encodeRaw 1#32 send'.intoPb
    have := encodeRaw_le_encodeMessage EpochDirectionPB.encodeRaw 1#32 link.send.intoPb
    dsimp only; omega)

theorem chain_recvKey_weight_le {hkdf : HkdfFn} {c1 c2 : Chain} {ep : Epoch} {idx : BitVec 32}
    {out : Bytes} (hooo : c1.params.maxOooKeysOrDefault.toNat ≤ 2000)
    (h : c1.recvKey hkdf ep idx = .ok (c2, out)) :
    chainWeight c2.intoPb ≤ chainWeight c1.intoPb + 72156 := by
  unfold Chain.recvKey at h; split at h
  · rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; omega
  · rcases except_bind_eq_ok h with ⟨epochIndex, _, h⟩; dsimp only at h
    cases hget : c1.links[epochIndex]? with
    | none => simp [hget] at h
    | some link =>
      rw [hget] at h; dsimp only [Bind.bind, Except.bind] at h
      rcases except_bind_eq_ok h with ⟨⟨recv', out'⟩, hkey, h⟩
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
      have hkey_len := key_ooo_encodeRaw_le hkdf link.recv idx c1.params hooo hkey
      have hmod := linkToPb_modify_dir_le link { link with recv := recv' } 72112 (by
        have := encodeMessage_length_le EpochDirectionPB.encodeRaw 2#32 recv'.intoPb
        have := encodeRaw_le_encodeMessage EpochDirectionPB.encodeRaw 2#32 link.recv.intoPb
        dsimp only; omega)
      have hset := encodeRepeatedMessage_set_le ChainEpochPB.encodeRaw 3#32 72156
        (c1.links.map linkToPb) epochIndex (linkToPb link) (linkToPb { link with recv := recv' })
        (by rw [List.getElem?_map, hget]; rfl) hmod
      change (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32
        ((c1.links.set epochIndex { link with recv := recv' }).map linkToPb)).length + c1.nextRoot.length ≤
        (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (c1.links.map linkToPb)).length +
        c1.nextRoot.length + 72156
      rw [List.map_set]; omega

@[expose] def StatePbOooBounded {V1StatePB : Type} (statePb : PqRatchetStatePB V1StatePB) : Prop :=
  (∀ c ∈ statePb.chain, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
  (∀ v ∈ statePb.versionNegotiation, ∀ p ∈ v.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000)

theorem statePbOooBounded_of_decodeState (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st : Bytes) (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (hb : SpqrOooBounded st) (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb) :
    StatePbOooBounded statePb := by
  unfold decodeState at hdec; split at hdec
  · cases hdec; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · dsimp only [spqrDepsWithMac] at hdec
    cases hp : Proto.decodeState st with
    | error _ => simp [hp] at hdec
    | ok rawSt => rw [hp] at hdec; dsimp only at hdec; cases hdec; exact hb rawSt hp

theorem chainFromVersionNegotiation_params (hkdf : HkdfFn) (vn : VersionNegotiationPB) (c : Chain)
    (h : chainFromVersionNegotiation hkdf vn = .ok c) : vn.chainParams = some c.params := by
  unfold chainFromVersionNegotiation at h
  cases hd : Direction.fromI32? vn.direction <;> simp [hd, Bind.bind, Except.bind] at h
  cases hp : vn.chainParams <;> simp [hp] at h
  unfold Chain.new at h; cases h; rfl

theorem chain_fromPb_params (pb : ChainPB) (c : Chain) (h : Chain.fromPb pb = .ok c) :
    pb.params = some c.params := by
  unfold Chain.fromPb at h
  cases hd : Direction.fromI32? pb.direction <;> simp [hd, Bind.bind, Except.bind] at h
  rcases except_bind_eq_ok h with ⟨links, _, h⟩
  cases hp : pb.params <;> simp [hp] at h; cases h; rfl

theorem chain_addEpoch_params (hkdf : HkdfFn) (c0 : Chain) (es : EpochSecret) (c1 : Chain)
    (h : c0.addEpoch hkdf es = .ok c1) : c1.params = c0.params := by
  unfold Chain.addEpoch at h; repeat (split at h; · contradiction)
  cases h; rfl

theorem chainFrom_weight_and_ooo {hkdf : HkdfFn} {chainPb : Option ChainPB}
    {vnPb : Option VersionNegotiationPB} {c : Chain}
    (hc_ooo : ∀ ch ∈ chainPb, ∀ p ∈ ch.params, p.maxOooKeysOrDefault.toNat ≤ 2000)
    (hvn_ooo : ∀ v ∈ vnPb, ∀ p ∈ v.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000)
    (hcf : chainFrom hkdf chainPb vnPb = .ok c) :
    chainWeight c.intoPb ≤ optChainWeight chainPb + 206 ∧
      c.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
  unfold chainFrom at hcf
  cases chainPb with
  | some pb =>
    dsimp only at hcf
    exact ⟨by simp [optChainWeight, optWeight, chain_fromPb_weight_eq hcf],
      hc_ooo pb rfl c.params (chain_fromPb_params pb c hcf)⟩
  | none =>
    cases vnPb with
    | none => contradiction
    | some vn =>
      have hp := chainFromVersionNegotiation_params hkdf vn c hcf
      unfold chainFromVersionNegotiation at hcf
      cases hd : Direction.fromI32? vn.direction <;> simp [hd, Bind.bind, Except.bind] at hcf
      cases hcp : vn.chainParams <;> simp [hcp] at hcf
      have hw := chain_new_weight_le hcf
      exact ⟨by simp [optChainWeight, optWeight]; omega, hvn_ooo vn rfl c.params hp⟩

/-! ## `V1State` Full Wire Weight (`v1FullWeight`) & Decode Bound -/

@[expose] def encFullW (m : PolynomialEncoder) : Nat :=
  (Proto.encodeRepeatedBytes 2#32 m.pts).length + (Proto.encodeRepeatedBytes 3#32 m.polys).length
@[expose] def decFullW (m : PolynomialDecoder) : Nat :=
  (Proto.encodeRepeatedBytes 3#32 m.pts).length

private theorem optRaw_eq_optWeight {M : Type} (w : M → Nat) (o : Option M) :
    optRaw w o = optWeight w o := by cases o <;> rfl

private theorem polyEnc_mergeField_full_le (d : Nat) (m : PolynomialEncoder) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : PolynomialEncoder) (rest' : Bytes)
    (h : PolynomialEncoder.mergeField m tag wt rest d = .ok (m', rest')) :
    encFullW m' + rest'.length ≤ encFullW m + rest.length + 1 := by
  solve_merge_field PolynomialEncoder.mergeField h hm v bs' (
    first
    | (have := mergeUint32_length_lt hm; simp only [encFullW]; omega)
    | (have := mergeRepeatedBytes_encodeRepeatedBytes_length_le 2#32 rfl hm
       simp only [encFullW]; omega)
    | (have := mergeRepeatedBytes_encodeRepeatedBytes_length_le 3#32 rfl hm
       simp only [encFullW]; omega))

private theorem polyDec_mergeField_full_le (d : Nat) (m : PolynomialDecoder) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : PolynomialDecoder) (rest' : Bytes)
    (h : PolynomialDecoder.mergeField m tag wt rest d = .ok (m', rest')) :
    decFullW m' + rest'.length ≤ decFullW m + rest.length + 1 := by
  solve_merge_field PolynomialDecoder.mergeField h hm v bs' (
    first
    | (have := mergeUint32_length_lt hm; simp only [decFullW]; omega)
    | (have := mergeBool_length_lt hm; simp only [decFullW]; omega)
    | (have := mergeRepeatedBytes_encodeRepeatedBytes_length_le 3#32 rfl hm
       simp only [decFullW]; omega))

private theorem auth_mergeField_raw_le (d : Nat) (m : ProtoAuthenticator) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : ProtoAuthenticator) (rest' : Bytes)
    (h : ProtoAuthenticator.mergeField m tag wt rest d = .ok (m', rest')) :
    rawAuth m' + rest'.length ≤ rawAuth m + rest.length + 1 := by
  solve_merge_field ProtoAuthenticator.mergeField h hm v bs' (
    rcases mergeBytes_length_le hm with ⟨_, _⟩; simp only [rawAuth]; omega)

local macro "solve_uc_raw" fn:ident w:ident : tactic => `(tactic| (
  intro d m tag wt rest m' rest' h
  solve_merge_field $fn h hm v bs' (
    first
    | (have := mergeUint64_length_lt hm; unfold $w; dsimp only; omega)
    | (have := mergeOptMessage_weight_le ProtoAuthenticator.mergeField rawAuth rfl d
         auth_mergeField_raw_le _ _ v _ bs' hm
       unfold $w; simp only [optRaw_eq_optWeight] at this ⊢; omega)
    | (rcases mergeBytes_length_le hm with ⟨_, _⟩; unfold $w; dsimp only; omega))))

@[expose] def innerStateFullW : Option V1State.InnerState → Nat
  | none => 0
  | some (.keysUnsampled m) => optWeight rawUcKeysUnsampled m.uc
  | some (.keysSampled m) => optWeight rawUcHeaderSent m.uc + optWeight encFullW m.sendingHdr
  | some (.headerSent m) =>
      optWeight rawUcEkSent m.uc + optWeight encFullW m.sendingEk + optWeight decFullW m.receivingCt1
  | some (.ct1Received m) => optWeight rawUcEkSentCt1Received m.uc + optWeight encFullW m.sendingEk
  | some (.ekSentCt1Received m) =>
      optWeight rawUcEkSentCt1Received m.uc + optWeight decFullW m.receivingCt2
  | some (.noHeaderReceived m) =>
      optWeight rawUcNoHeaderReceived m.uc + optWeight decFullW m.receivingHdr
  | some (.headerReceived m) =>
      optWeight rawUcHeaderReceived m.uc + optWeight decFullW m.receivingEk
  | some (.ct1Sampled m) =>
      optWeight rawUcCt1Sent m.uc + optWeight encFullW m.sendingCt1 + optWeight decFullW m.receivingEk
  | some (.ekReceivedCt1Sampled m) =>
      optWeight rawUcCt1SentEkReceived m.uc + optWeight encFullW m.sendingCt1
  | some (.ct1Acknowledged m) => optWeight rawUcCt1Sent m.uc + optWeight decFullW m.receivingEk
  | some (.ct2Sampled m) => optWeight rawUcCt2Sent m.uc + optWeight encFullW m.sendingCt2

@[expose] def v1FullWeight (m : V1State) : Nat := innerStateFullW m.innerState

private theorem ite_ok_cases {ε α : Type} {c : Prop} [Decidable c] {t e : Except ε α} {x : α}
    (h : (if c then t else e) = .ok x) : t = .ok x ∨ e = .ok x := by
  by_cases hc : c <;> simp [hc] at h <;> [exact Or.inl h; exact Or.inr h]

private theorem branch_oneof_weight {M I : Type}
    (mf : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (iw : Option I → Nat) (ctor : M → I) (d : Nat)
    (hmf : ∀ d m tag wt rest m' rest', mf m tag wt rest d = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1)
    {wt : Proto.WireType} {prev : M} {cur cur' : Option I} {rest rest' : Bytes}
    (hprev : w prev ≤ iw cur) (hctor : ∀ v, iw (some (ctor v)) = w v)
    (h : (do let (v, bs') ← Proto.mergeMessage mf wt prev rest d; pure (some (ctor v), bs')) =
      .ok (cur', rest')) :
    iw cur' + rest'.length ≤ iw cur + rest.length := by
  rcases except_bind_eq_ok h with ⟨⟨v, bs'⟩, hm, h⟩; dsimp only [Pure.pure, Except.pure] at h
  rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
  have := mergeMessage_weight_le mf w d hmf wt prev v rest bs' hm; rw [hctor]; omega

local macro "oneof_ck_step" ckMf:ident ctor:ident ucMf:ident ucW:ident
    h:ident d:ident cur:ident : tactic => `(tactic| (
  rcases ite_ok_cases $h:ident with $h:ident | $h:ident
  · exact branch_oneof_weight $ckMf (fun v => innerStateFullW (some ($ctor v))) innerStateFullW $ctor $d:ident
      (by
        intro d' m tag wt rest m' rest' hc
        solve_merge_field $ckMf hc hm v bs' (
          first
          | (have huc : ∀ d m tag wt rest m' rest', $ucMf m tag wt rest d = .ok (m', rest') →
               $ucW m' + rest'.length ≤ $ucW m + rest.length + 1 := by solve_uc_raw $ucMf $ucW
             have := mergeOptMessage_weight_le _ $ucW rfl d' huc _ _ v _ bs' hm
             dsimp only [innerStateFullW] at this ⊢; omega)
          | (have := mergeOptMessage_weight_le _ encFullW rfl d' polyEnc_mergeField_full_le
               _ _ v _ bs' hm
             dsimp only [innerStateFullW] at this ⊢; omega)
          | (have := mergeOptMessage_weight_le _ decFullW rfl d' polyDec_mergeField_full_le
               _ _ v _ bs' hm
             dsimp only [innerStateFullW] at this ⊢; omega)))
      (by cases $cur:ident with
          | none => exact Nat.zero_le _
          | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
      (fun _ => rfl) $h:ident))

private theorem innerState_merge_full_le (d : Nat) (cur cur' : Option V1State.InnerState)
    (tag : BitVec 32) (wt : Proto.WireType) (rest rest' : Bytes)
    (h : V1State.InnerState.merge cur tag wt rest d = .ok (cur', rest')) :
    innerStateFullW cur' + rest'.length ≤ innerStateFullW cur + rest.length := by
  unfold V1State.InnerState.merge at h
  oneof_ck_step V1State.Chunked.KeysUnsampled.mergeField
    V1State.InnerState.keysUnsampled V1State.Unchunked.KeysUnsampled.mergeField rawUcKeysUnsampled h d cur
  oneof_ck_step V1State.Chunked.KeysSampled.mergeField
    V1State.InnerState.keysSampled V1State.Unchunked.HeaderSent.mergeField rawUcHeaderSent h d cur
  oneof_ck_step V1State.Chunked.HeaderSent.mergeField
    V1State.InnerState.headerSent V1State.Unchunked.EkSent.mergeField rawUcEkSent h d cur
  oneof_ck_step V1State.Chunked.Ct1Received.mergeField
    V1State.InnerState.ct1Received V1State.Unchunked.EkSentCt1Received.mergeField rawUcEkSentCt1Received h d cur
  oneof_ck_step V1State.Chunked.EkSentCt1Received.mergeField
    V1State.InnerState.ekSentCt1Received V1State.Unchunked.EkSentCt1Received.mergeField rawUcEkSentCt1Received h d cur
  oneof_ck_step V1State.Chunked.NoHeaderReceived.mergeField
    V1State.InnerState.noHeaderReceived V1State.Unchunked.NoHeaderReceived.mergeField rawUcNoHeaderReceived h d cur
  oneof_ck_step V1State.Chunked.HeaderReceived.mergeField
    V1State.InnerState.headerReceived V1State.Unchunked.HeaderReceived.mergeField rawUcHeaderReceived h d cur
  oneof_ck_step V1State.Chunked.Ct1Sampled.mergeField
    V1State.InnerState.ct1Sampled V1State.Unchunked.Ct1Sent.mergeField rawUcCt1Sent h d cur
  oneof_ck_step V1State.Chunked.EkReceivedCt1Sampled.mergeField
    V1State.InnerState.ekReceivedCt1Sampled V1State.Unchunked.Ct1SentEkReceived.mergeField rawUcCt1SentEkReceived h d cur
  oneof_ck_step V1State.Chunked.Ct1Acknowledged.mergeField
    V1State.InnerState.ct1Acknowledged V1State.Unchunked.Ct1Sent.mergeField rawUcCt1Sent h d cur
  oneof_ck_step V1State.Chunked.Ct2Sampled.mergeField
    V1State.InnerState.ct2Sampled V1State.Unchunked.Ct2Sent.mergeField rawUcCt2Sent h d cur
  · close_skip_branch h

private theorem v1State_mergeField_full_le (d : Nat) (m : V1State) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : V1State) (rest' : Bytes)
    (h : V1State.mergeField m tag wt rest d = .ok (m', rest')) :
    v1FullWeight m' + rest'.length ≤ v1FullWeight m + rest.length + 1 := by
  unfold V1State.mergeField at h; rcases ite_ok_cases h with h | h
  · rcases except_bind_eq_ok h with ⟨⟨is', bs'⟩, hm, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    have := innerState_merge_full_le d m.innerState is' tag wt rest bs' hm
    dsimp only [v1FullWeight]; omega
  · close_skip_branch h

private def pqInnerFullW : Option PqRatchetState.Inner → Nat
  | none => 0
  | some (.v1 v) => v1FullWeight v

private def stateFullWeight (m : PqRatchetState) : Nat :=
  optVnWeight m.versionNegotiation + optChainWeight m.chain + pqInnerFullW m.inner

private theorem pqRatchetState_mergeField_full_le (d : Nat) (m : PqRatchetState) (tag : BitVec 32)
    (wt : Proto.WireType) (rest : Bytes) (m' : PqRatchetState) (rest' : Bytes)
    (h : PqRatchetState.mergeField m tag wt rest d = .ok (m', rest')) :
    stateFullWeight m' + rest'.length ≤ stateFullWeight m + rest.length + 1 := by
  unfold PqRatchetState.mergeField at h
  rcases ite_ok_cases h with h | h
  · rcases except_bind_eq_ok h with ⟨⟨v, bs'⟩, hm, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    have := mergeOptMessage_weight_le VersionNegotiationPB.mergeField vnWeight rfl d
      vnPB_mergeField_weight_le wt m.versionNegotiation v rest bs' hm
    simp only [stateFullWeight, optVnWeight] at this ⊢; omega
  rcases ite_ok_cases h with h | h
  · rcases except_bind_eq_ok h with ⟨⟨v, bs'⟩, hm, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    have := mergeOptMessage_weight_le ChainPB.mergeField chainWeight rfl d
      chainPB_mergeField_weight_le wt m.chain v rest bs' hm
    simp only [stateFullWeight, optChainWeight] at this ⊢; omega
  rcases ite_ok_cases h with h | h
  · rcases except_bind_eq_ok h with ⟨⟨v, bs'⟩, hm, h⟩
    rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩
    unfold PqRatchetState.Inner.merge at hm; rcases ite_ok_cases hm with hm | hm
    · have h1 := branch_oneof_weight V1State.mergeField v1FullWeight pqInnerFullW
        PqRatchetState.Inner.v1 d v1State_mergeField_full_le (cur := m.inner)
        (by cases m.inner with | none => exact Nat.zero_le _ | some i => cases i; exact Nat.le_refl _)
        (fun _ => rfl) hm
      simp only [stateFullWeight]; omega
    · rcases except_bind_eq_ok hm with ⟨bs1, hs, hm⟩
      rcases Prod.mk.inj (Except.ok.inj hm) with ⟨rfl, rfl⟩
      have := skipField_length_le hs; dsimp only [stateFullWeight]; omega
  · close_skip_branch h

theorem decodeState_fullWeight_le (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st : Bytes) (statePb : PqRatchetStatePB V1State)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb) :
    optVnWeight statePb.versionNegotiation + optChainWeight statePb.chain +
      optWeight v1FullWeight statePb.inner ≤ st.length := by
  unfold decodeState at hdec; split at hdec
  · cases hdec; simp [optVnWeight, optChainWeight, optWeight]
  · dsimp only [spqrDepsWithMac] at hdec
    cases hp : Proto.decodeState st with
    | error _ => simp [hp] at hdec
    | ok rawSt =>
      rw [hp] at hdec; dsimp only at hdec; cases hdec
      have htop := mergeFieldsLoop_weight_le PqRatchetState.mergeField stateFullWeight
        Proto.RECURSION_LIMIT (pqRatchetState_mergeField_full_le Proto.RECURSION_LIMIT)
        st.length default rawSt st hp
      have hdef : stateFullWeight default = 0 := rfl
      rw [hdef, Nat.zero_add] at htop; unfold pqRatchetStateToPb stateFullWeight at *
      cases hinner : rawSt.inner with
      | none => simp only [hinner, pqInnerFullW, Option.map, optWeight] at htop ⊢; omega
      | some i => cases i; simp only [hinner, pqInnerFullW, Option.map, optWeight] at htop ⊢; omega

private theorem polyEnc_encodeRaw_le_fullW (m : PolynomialEncoder) :
    (PolynomialEncoder.encodeRaw m).length ≤ encFullW m + 22 := by
  unfold PolynomialEncoder.encodeRaw encFullW; simp only [List.length_append]
  have := encodeUint32Field_length_le 1#32 m.idx; omega

private theorem polyDec_encodeRaw_le_fullW (m : PolynomialDecoder) :
    (PolynomialDecoder.encodeRaw m).length ≤ decFullW m + 56 := by
  unfold PolynomialDecoder.encodeRaw decFullW; simp only [List.length_append]
  have := encodeUint32Field_length_le 1#32 m.ptsNeeded
  have := encodeUint32Field_length_le 2#32 m.polys
  have := encodeBoolField_length_le 4#32 m.isComplete; omega

private theorem encodeOptMessage_length_le_w {M : Type} (encodeRaw : M → Bytes) (w : M → Nat)
    (c : Nat) (h : ∀ m, (encodeRaw m).length ≤ w m + c) (tag : BitVec 32) (o : Option M) :
    (Proto.encodeOptMessage encodeRaw tag o).length ≤ optWeight w o + c + 22 := by
  cases o with
  | none => simp [Proto.encodeOptMessage, optWeight]
  | some m =>
    simp only [Proto.encodeOptMessage, optWeight]
    have := encodeMessage_length_le encodeRaw tag m; have := h m; omega

local macro "solve_v1_enc" ckEnc:ident tag:term:max ucW:ident ucC:num ucLe:ident v:ident : tactic =>
  `(tactic| (
    have := encodeMessage_length_le $ckEnc $tag $v:ident
    have := encodeOptMessage_length_le_w _ $ucW $ucC $ucLe 1#32 ($v:ident).uc
    unfold $ckEnc at *; simp only [List.length_append] at *; omega))

theorem v1State_encodeRaw_le_fullWeight (m : V1State) :
    (V1State.encodeRaw m).length ≤ v1FullWeight m + 400 := by
  unfold V1State.encodeRaw v1FullWeight
  cases h : m.innerState with
  | none => simp [innerStateFullW]
  | some is =>
    dsimp only [V1State.InnerState.encode, innerStateFullW]
    have he := encodeOptMessage_length_le_w _ encFullW 22 polyEnc_encodeRaw_le_fullW
    have hd := encodeOptMessage_length_le_w _ decFullW 56 polyDec_encodeRaw_le_fullW
    cases is with
    | keysUnsampled v =>
      solve_v1_enc V1State.Chunked.KeysUnsampled.encodeRaw 1#32 rawUcKeysUnsampled 88 ucKeysUnsampled_encodeRaw_length_le v
    | keysSampled v =>
      have := he 2#32 v.sendingHdr
      solve_v1_enc V1State.Chunked.KeysSampled.encodeRaw 2#32 rawUcHeaderSent 132 ucHeaderSent_encodeRaw_length_le v
    | headerSent v =>
      have := he 2#32 v.sendingEk; have := hd 3#32 v.receivingCt1
      solve_v1_enc V1State.Chunked.HeaderSent.encodeRaw 3#32 rawUcEkSent 110 ucEkSent_encodeRaw_length_le v
    | ct1Received v =>
      have := he 2#32 v.sendingEk
      solve_v1_enc V1State.Chunked.Ct1Received.encodeRaw 4#32 rawUcEkSentCt1Received 132 ucEkSentCt1Received_encodeRaw_length_le v
    | ekSentCt1Received v =>
      have := hd 3#32 v.receivingCt2
      solve_v1_enc V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 rawUcEkSentCt1Received 132 ucEkSentCt1Received_encodeRaw_length_le v
    | noHeaderReceived v =>
      have := hd 2#32 v.receivingHdr
      solve_v1_enc V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 rawUcNoHeaderReceived 88 ucNoHeaderReceived_encodeRaw_length_le v
    | headerReceived v =>
      have := hd 2#32 v.receivingEk
      solve_v1_enc V1State.Chunked.HeaderReceived.encodeRaw 7#32 rawUcHeaderReceived 110 ucHeaderReceived_encodeRaw_length_le v
    | ct1Sampled v =>
      have := he 2#32 v.sendingCt1; have := hd 3#32 v.receivingEk
      solve_v1_enc V1State.Chunked.Ct1Sampled.encodeRaw 8#32 rawUcCt1Sent 154 ucCt1Sent_encodeRaw_length_le v
    | ekReceivedCt1Sampled v =>
      have := he 2#32 v.sendingCt1
      solve_v1_enc V1State.Chunked.EkReceivedCt1Sampled.encodeRaw 9#32 rawUcCt1SentEkReceived 154 ucCt1SentEkReceived_encodeRaw_length_le v
    | ct1Acknowledged v =>
      have := hd 2#32 v.receivingEk
      solve_v1_enc V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 rawUcCt1Sent 154 ucCt1Sent_encodeRaw_length_le v
    | ct2Sampled v =>
      have := he 2#32 v.sendingCt2
      solve_v1_enc V1State.Chunked.Ct2Sampled.encodeRaw 11#32 rawUcCt2Sent 88 ucCt2Sent_encodeRaw_length_le v

/-! ## Payload Weight (`v1Weight`) Derived via `v1Weight ≤ v1FullWeight` -/

@[expose] def bytesSum (xs : List Bytes) : Nat := (xs.map List.length).sum

@[scoped simp] theorem bytesSum_cons (b : Bytes) (bs : List Bytes) :
    bytesSum (b :: bs) = b.length + bytesSum bs := by simp [bytesSum]

private theorem bytesSum_le_encodeRepeatedBytes (tag : BitVec 32) (xs : List Bytes) :
    bytesSum xs ≤ (Proto.encodeRepeatedBytes tag xs).length := by
  induction xs with
  | nil => simp [bytesSum]
  | cons x xs ih =>
    simp only [bytesSum_cons, encodeRepeatedBytes_cons, Proto.encodeBytesUncond, List.length_append]
    omega

@[expose] def encWeight (m : PolynomialEncoder) : Nat := bytesSum m.pts + bytesSum m.polys
@[expose] def optEncWeight : Option PolynomialEncoder → Nat := optWeight encWeight
@[expose] def decWeight (m : PolynomialDecoder) : Nat := bytesSum m.pts
@[expose] def optDecWeight : Option PolynomialDecoder → Nat := optWeight decWeight
@[expose] def authWeight (m : ProtoAuthenticator) : Nat := m.rootKey.length + m.macKey.length
@[expose] def optAuthWeight : Option ProtoAuthenticator → Nat := optWeight authWeight

@[expose] def innerStateW : Option V1State.InnerState → Nat
  | none => 0
  | some (.keysUnsampled m) => optWeight (fun u => optAuthWeight u.auth) m.uc
  | some (.keysSampled m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingHdr
  | some (.headerSent m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingEk +
        optDecWeight m.receivingCt1
  | some (.ct1Received m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingEk
  | some (.ekSentCt1Received m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optDecWeight m.receivingCt2
  | some (.noHeaderReceived m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optDecWeight m.receivingHdr
  | some (.headerReceived m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optDecWeight m.receivingEk
  | some (.ct1Sampled m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingCt1 +
        optDecWeight m.receivingEk
  | some (.ekReceivedCt1Sampled m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingCt1
  | some (.ct1Acknowledged m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optDecWeight m.receivingEk
  | some (.ct2Sampled m) =>
      optWeight (fun u => optAuthWeight u.auth) m.uc + optEncWeight m.sendingCt2

@[expose] def v1Weight (m : V1State) : Nat := innerStateW m.innerState

private theorem optWeight_mono {M : Type} {w1 w2 : M → Nat} (h : ∀ m, w1 m ≤ w2 m) :
    ∀ o : Option M, optWeight w1 o ≤ optWeight w2 o
  | none => Nat.le_refl 0
  | some m => h m

private theorem v1Weight_le_v1FullWeight (m : V1State) : v1Weight m ≤ v1FullWeight m := by
  have he := optWeight_mono fun p : PolynomialEncoder =>
    Nat.add_le_add (bytesSum_le_encodeRepeatedBytes 2#32 p.pts)
      (bytesSum_le_encodeRepeatedBytes 3#32 p.polys)
  have hd := optWeight_mono fun p : PolynomialDecoder =>
    bytesSum_le_encodeRepeatedBytes 3#32 p.pts
  have ha : ∀ o, optAuthWeight o = optRaw rawAuth o := fun o => by cases o <;> rfl
  unfold v1Weight v1FullWeight
  cases m.innerState with
  | none => exact Nat.le_refl 0
  | some is =>
    cases is with
    | keysUnsampled v | keysSampled v | headerSent v | ct1Received v | ekSentCt1Received v
    | noHeaderReceived v | headerReceived v | ct1Sampled v | ekReceivedCt1Sampled v
    | ct1Acknowledged v | ct2Sampled v =>
      dsimp only [innerStateW, innerStateFullW, optEncWeight, optDecWeight]
      repeat' first
        | refine Nat.add_le_add ?_ (hd _)
        | refine Nat.add_le_add ?_ (he _)
      exact optWeight_mono (fun u => by
        simp only [rawUcKeysUnsampled, rawUcHeaderSent, rawUcEkSent, rawUcEkSentCt1Received,
          rawUcNoHeaderReceived, rawUcHeaderReceived, rawUcCt1Sent, rawUcCt1SentEkReceived,
          rawUcCt2Sent, ha]
        omega) v.uc

theorem decodeState_weight_le (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st : Bytes) (statePb : PqRatchetStatePB V1State)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb) :
    optVnWeight statePb.versionNegotiation + optChainWeight statePb.chain +
      (match statePb.inner with | none => 0 | some v => v1Weight v) ≤ st.length := by
  have hf := decodeState_fullWeight_le F K mac st statePb hdec
  have hi : (match statePb.inner with | none => 0 | some v => v1Weight v) ≤
      optWeight v1FullWeight statePb.inner := by
    cases statePb.inner with
    | none => exact Nat.le_refl 0
    | some v => exact v1Weight_le_v1FullWeight v
  omega

end Symbolic.Swarm.TRREF.GrowthRecv
