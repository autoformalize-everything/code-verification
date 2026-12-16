/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Model

/-!
# Bit-Index Characterization of `bitslice`, `invBitslice`, and `shiftRows1..3` (`Fixslice64.Packing`)

Proves `bv_decide`-free bit-routing characterizations of the 64-bit fixslicing packing/unpacking
routines and `ShiftRows` powers.
-/

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing

open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Spec.Aes256
  (State subBytes invSubBytes shiftRows invShiftRows addRoundKey)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Model
  (FsState Blocks4 deltaSwap1 deltaSwap2 readReordered bitslice writeReorderedPair invBitslice
   shiftRows1 shiftRows2 shiftRows3 invShiftRows1 invShiftRows2 invShiftRows3)

/-! ## Well-Formed 4-Block Batches and 16-Byte State Extensionality -/

/-- All four lanes of `bs` are 16-byte AES states. -/
@[expose] def Blocks4.Wf (bs : Blocks4) : Prop :=
  bs.b0.length = 16 ∧ bs.b1.length = 16 ∧ bs.b2.length = 16 ∧ bs.b3.length = 16

theorem Blocks4.wf_map {f : State → State} (hf : ∀ s, s.length = 16 → (f s).length = 16)
    {bs : Blocks4} (h : Blocks4.Wf bs) : Blocks4.Wf (bs.map f) :=
  ⟨hf _ h.1, hf _ h.2.1, hf _ h.2.2.1, hf _ h.2.2.2⟩

theorem Blocks4.wf_replicate {s : State} (hs : s.length = 16) :
    Blocks4.Wf (Blocks4.replicate s) := ⟨hs, hs, hs, hs⟩

theorem state_eq_of_getD {s t : State} (hs : s.length = 16) (ht : t.length = 16)
    (h : ∀ j : Nat, j < 16 → s.getD j 0#8 = t.getD j 0#8) : s = t := by
  refine List.ext_getElem (by omega) fun j hj1 hj2 => ?_
  have h1 : s.getD j 0#8 = s[j] := by simp [List.getD_eq_getElem?_getD, hj1]
  have h2 : t.getD j 0#8 = t[j] := by simp [List.getD_eq_getElem?_getD, hj2]
  exact h1.symm.trans ((h j (by omega)).trans h2)

theorem state_eta16 {s : State} (hs : s.length = 16) :
    s = [s.getD 0 0#8, s.getD 1 0#8, s.getD 2 0#8, s.getD 3 0#8,
         s.getD 4 0#8, s.getD 5 0#8, s.getD 6 0#8, s.getD 7 0#8,
         s.getD 8 0#8, s.getD 9 0#8, s.getD 10 0#8, s.getD 11 0#8,
         s.getD 12 0#8, s.getD 13 0#8, s.getD 14 0#8, s.getD 15 0#8] := by
  refine state_eq_of_getD hs rfl fun j hj => ?_
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, hj => omega

/-! ## Pure Index-Routing Lemmas for `deltaSwap2` and `deltaSwap1` -/

private def routeSwap2Fst {α : Type} (fa fb : Fin 64 → α) (sh : Nat) (m : BitVec 64)
    (hm : ∀ k : Fin 64, m.getLsbD k.val = true → k.val + sh < 64) (k : Fin 64) : α :=
  if h : m.getLsbD k.val = true then fb ⟨k.val + sh, hm k h⟩ else fa k

private def routeSwap2Snd {α : Type} (fa fb : Fin 64 → α) (sh : Nat) (m : BitVec 64)
    (k : Fin 64) : α :=
  if sh ≤ k.val ∧ m.getLsbD (k.val - sh) = true then fa ⟨k.val - sh, by omega⟩ else fb k

private theorem route_deltaSwap2 {α : Type} (f : α → Bool) (fa fb : Fin 64 → α)
    (a b : BitVec 64) (sh : Nat) (m : BitVec 64)
    (hm : ∀ k : Fin 64, m.getLsbD k.val = true → k.val + sh < 64)
    (ha : ∀ k, a.getLsbD k.val = f (fa k)) (hb : ∀ k, b.getLsbD k.val = f (fb k)) :
    (∀ k, (deltaSwap2 a b sh m).1.getLsbD k.val = f (routeSwap2Fst fa fb sh m hm k)) ∧
    (∀ k, (deltaSwap2 a b sh m).2.getLsbD k.val = f (routeSwap2Snd fa fb sh m k)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [deltaSwap2, routeSwap2Fst, BitVec.getLsbD_xor, BitVec.getLsbD_and,
      BitVec.getLsbD_ushiftRight, Nat.add_comm sh k.val]
    split <;> rename_i h
    · rw [← hb ⟨k.val + sh, hm k h⟩, h]
      cases a.getLsbD k.val <;> cases b.getLsbD (k.val + sh) <;> rfl
    · rw [← ha k, Bool.eq_false_iff.mpr h]; simp
  · simp only [deltaSwap2, routeSwap2Snd, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, k.isLt, decide_true, Bool.true_and]
    split <;> rename_i h
    · have hs : ¬ (k.val < sh) := by omega
      rw [show sh + (k.val - sh) = k.val by omega, ← ha ⟨k.val - sh, by omega⟩, h.2]
      cases a.getLsbD (k.val - sh) <;> cases b.getLsbD k.val <;> simp [hs]
    · rw [← hb k]
      by_cases hs : k.val < sh
      · simp [hs]
      · rw [Bool.eq_false_iff.mpr fun hm' => h ⟨by omega, hm'⟩]; simp [hs]

private def routeSwap1 {α : Type} (fa : Fin 64 → α) (sh : Nat) (m : BitVec 64)
    (hm : ∀ k : Fin 64, m.getLsbD k.val = true → k.val + sh < 64) (k : Fin 64) : α :=
  if h1 : m.getLsbD k.val = true then fa ⟨k.val + sh, hm k h1⟩
  else if sh ≤ k.val ∧ m.getLsbD (k.val - sh) = true then fa ⟨k.val - sh, by omega⟩
  else fa k

private theorem route_deltaSwap1 {α : Type} (f : α → Bool) (fa : Fin 64 → α)
    (a : BitVec 64) (sh : Nat) (m : BitVec 64)
    (hm : ∀ k : Fin 64, m.getLsbD k.val = true → k.val + sh < 64)
    (hdisj : ∀ k : Fin 64, ¬ (m.getLsbD k.val = true ∧ sh ≤ k.val ∧ m.getLsbD (k.val - sh) = true))
    (ha : ∀ k, a.getLsbD k.val = f (fa k)) :
    ∀ k, (deltaSwap1 a sh m).getLsbD k.val = f (routeSwap1 fa sh m hm k) := by
  intro k
  simp only [deltaSwap1, routeSwap1, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, k.isLt, decide_true, Bool.true_and,
    Nat.add_comm sh k.val]
  split <;> rename_i h1
  · rw [← ha ⟨k.val + sh, hm k h1⟩, h1]
    by_cases hs : k.val < sh
    · cases a.getLsbD k.val <;> cases a.getLsbD (k.val + sh) <;> simp [hs]
    · have h2 : m.getLsbD (k.val - sh) = false :=
        Bool.eq_false_iff.mpr fun h => hdisj k ⟨h1, by omega, h⟩
      cases a.getLsbD k.val <;> cases a.getLsbD (k.val + sh) <;> simp [hs, h2]
  · rw [Bool.eq_false_iff.mpr h1]
    split <;> rename_i h2
    · have hs : ¬ (k.val < sh) := by omega
      rw [show sh + (k.val - sh) = k.val by omega, ← ha ⟨k.val - sh, by omega⟩, h2.2]
      cases a.getLsbD k.val <;> cases a.getLsbD (k.val - sh) <;> simp [hs]
    · rw [← ha k]
      by_cases hs : k.val < sh
      · simp [hs]
      · rw [Bool.eq_false_iff.mpr fun h => h2 ⟨by omega, h⟩]; simp [hs]

/-! ## `readReordered`, `bitslice`, `writeReorderedPair`, and `invBitslice` -/

private theorem getLsbD_zext8_shl (b : BitVec 8) (sh : Nat) (k : Fin 64) (hsh : sh % 8 = 0) :
    ((b.zeroExtend 64) <<< sh).getLsbD k.val =
      if k.val / 8 = sh / 8 then b.getLsbD (k.val % 8) else false := by
  simp only [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    k.isLt, decide_true, Bool.true_and]
  split <;> rename_i hq
  · simp [show ¬ (k.val < sh) by omega, show k.val - sh = k.val % 8 by omega,
      show k.val % 8 < 64 by omega]
  · by_cases hlt : k.val < sh
    · simp [hlt]
    · simp [hlt, BitVec.getLsbD_of_ge b (k.val - sh) (by omega)]

private theorem getLsbD_readReordered (s : State) (off : Nat) (k : Fin 64) :
    (readReordered s off).getLsbD k.val =
      (s.getD (off + (k.val / 16) + 8 * ((k.val / 8) % 2)) 0#8).getLsbD (k.val % 8) := by
  have hz : ∀ b : BitVec 8, (b.zeroExtend 64).getLsbD k.val =
      if k.val / 8 = 0 then b.getLsbD (k.val % 8) else false :=
    fun b => by simpa using getLsbD_zext8_shl b 0 k rfl
  have hq : k.val / 8 < 8 := by omega
  simp only [readReordered, BitVec.getLsbD_or, hz,
    getLsbD_zext8_shl _ 0x08 _ rfl, getLsbD_zext8_shl _ 0x10 _ rfl,
    getLsbD_zext8_shl _ 0x18 _ rfl, getLsbD_zext8_shl _ 0x20 _ rfl,
    getLsbD_zext8_shl _ 0x28 _ rfl, getLsbD_zext8_shl _ 0x30 _ rfl,
    getLsbD_zext8_shl _ 0x38 _ rfl, show k.val / 16 = (k.val / 8) / 2 from by omega]
  generalize k.val / 8 = q at hq
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  | _ + 8, hq => omega

private theorem mask_m0_ok : ∀ k : Fin 64,
    (0x5555555555555555#64).getLsbD k.val = true → k.val + 1 < 64 := by decide
private theorem mask_m1_ok : ∀ k : Fin 64,
    (0x3333333333333333#64).getLsbD k.val = true → k.val + 2 < 64 := by decide
private theorem mask_m2_ok : ∀ k : Fin 64,
    (0x0f0f0f0f0f0f0f0f#64).getLsbD k.val = true → k.val + 4 < 64 := by decide

private def swap3StageWords (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) : FsState :=
  let (t1, t0) := deltaSwap2 w1 w0 1 0x5555555555555555#64
  let (t3, t2) := deltaSwap2 w3 w2 1 0x5555555555555555#64
  let (t5, t4) := deltaSwap2 w5 w4 1 0x5555555555555555#64
  let (t7, t6) := deltaSwap2 w7 w6 1 0x5555555555555555#64
  let (t2, t0) := deltaSwap2 t2 t0 2 0x3333333333333333#64
  let (t3, t1) := deltaSwap2 t3 t1 2 0x3333333333333333#64
  let (t6, t4) := deltaSwap2 t6 t4 2 0x3333333333333333#64
  let (t7, t5) := deltaSwap2 t7 t5 2 0x3333333333333333#64
  let (t4, t0) := deltaSwap2 t4 t0 4 0x0f0f0f0f0f0f0f0f#64
  let (t5, t1) := deltaSwap2 t5 t1 4 0x0f0f0f0f0f0f0f0f#64
  let (t6, t2) := deltaSwap2 t6 t2 4 0x0f0f0f0f0f0f0f0f#64
  let (t7, t3) := deltaSwap2 t7 t3 4 0x0f0f0f0f0f0f0f0f#64
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

private def swap3StageRoute {α : Type}
    (r0 r1 r2 r3 r4 r5 r6 r7 : Fin 64 → α) : Nat → Fin 64 → α :=
  let a1 := routeSwap2Fst r1 r0 1 0x5555555555555555#64 mask_m0_ok
  let a0 := routeSwap2Snd r1 r0 1 0x5555555555555555#64
  let a3 := routeSwap2Fst r3 r2 1 0x5555555555555555#64 mask_m0_ok
  let a2 := routeSwap2Snd r3 r2 1 0x5555555555555555#64
  let a5 := routeSwap2Fst r5 r4 1 0x5555555555555555#64 mask_m0_ok
  let a4 := routeSwap2Snd r5 r4 1 0x5555555555555555#64
  let a7 := routeSwap2Fst r7 r6 1 0x5555555555555555#64 mask_m0_ok
  let a6 := routeSwap2Snd r7 r6 1 0x5555555555555555#64
  let b2 := routeSwap2Fst a2 a0 2 0x3333333333333333#64 mask_m1_ok
  let b0 := routeSwap2Snd a2 a0 2 0x3333333333333333#64
  let b3 := routeSwap2Fst a3 a1 2 0x3333333333333333#64 mask_m1_ok
  let b1 := routeSwap2Snd a3 a1 2 0x3333333333333333#64
  let b6 := routeSwap2Fst a6 a4 2 0x3333333333333333#64 mask_m1_ok
  let b4 := routeSwap2Snd a6 a4 2 0x3333333333333333#64
  let b7 := routeSwap2Fst a7 a5 2 0x3333333333333333#64 mask_m1_ok
  let b5 := routeSwap2Snd a7 a5 2 0x3333333333333333#64
  let c4 := routeSwap2Fst b4 b0 4 0x0f0f0f0f0f0f0f0f#64 mask_m2_ok
  let c0 := routeSwap2Snd b4 b0 4 0x0f0f0f0f0f0f0f0f#64
  let c5 := routeSwap2Fst b5 b1 4 0x0f0f0f0f0f0f0f0f#64 mask_m2_ok
  let c1 := routeSwap2Snd b5 b1 4 0x0f0f0f0f0f0f0f0f#64
  let c6 := routeSwap2Fst b6 b2 4 0x0f0f0f0f0f0f0f0f#64 mask_m2_ok
  let c2 := routeSwap2Snd b6 b2 4 0x0f0f0f0f0f0f0f0f#64
  let c7 := routeSwap2Fst b7 b3 4 0x0f0f0f0f0f0f0f0f#64 mask_m2_ok
  let c3 := routeSwap2Snd b7 b3 4 0x0f0f0f0f0f0f0f0f#64
  fun | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | _ => c7

private theorem swap3Stage_correct {α : Type} (f : α → Bool)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Fin 64 → α)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (h0 : ∀ k, w0.getLsbD k.val = f (r0 k)) (h1 : ∀ k, w1.getLsbD k.val = f (r1 k))
    (h2 : ∀ k, w2.getLsbD k.val = f (r2 k)) (h3 : ∀ k, w3.getLsbD k.val = f (r3 k))
    (h4 : ∀ k, w4.getLsbD k.val = f (r4 k)) (h5 : ∀ k, w5.getLsbD k.val = f (r5 k))
    (h6 : ∀ k, w6.getLsbD k.val = f (r6 k)) (h7 : ∀ k, w7.getLsbD k.val = f (r7 k)) :
    ∀ (p : Fin 8) (k : Fin 64),
      ((swap3StageWords w0 w1 w2 w3 w4 w5 w6 w7).getSlice p.val).getLsbD k.val =
        f (swap3StageRoute r0 r1 r2 r3 r4 r5 r6 r7 p.val k) := by
  dsimp only [swap3StageWords, swap3StageRoute]
  obtain ⟨ha1, ha0⟩ := route_deltaSwap2 f _ _ _ _ 1 _ mask_m0_ok h1 h0
  obtain ⟨ha3, ha2⟩ := route_deltaSwap2 f _ _ _ _ 1 _ mask_m0_ok h3 h2
  obtain ⟨ha5, ha4⟩ := route_deltaSwap2 f _ _ _ _ 1 _ mask_m0_ok h5 h4
  obtain ⟨ha7, ha6⟩ := route_deltaSwap2 f _ _ _ _ 1 _ mask_m0_ok h7 h6
  obtain ⟨hb2, hb0⟩ := route_deltaSwap2 f _ _ _ _ 2 _ mask_m1_ok ha2 ha0
  obtain ⟨hb3, hb1⟩ := route_deltaSwap2 f _ _ _ _ 2 _ mask_m1_ok ha3 ha1
  obtain ⟨hb6, hb4⟩ := route_deltaSwap2 f _ _ _ _ 2 _ mask_m1_ok ha6 ha4
  obtain ⟨hb7, hb5⟩ := route_deltaSwap2 f _ _ _ _ 2 _ mask_m1_ok ha7 ha5
  obtain ⟨hc4, hc0⟩ := route_deltaSwap2 f _ _ _ _ 4 _ mask_m2_ok hb4 hb0
  obtain ⟨hc5, hc1⟩ := route_deltaSwap2 f _ _ _ _ 4 _ mask_m2_ok hb5 hb1
  obtain ⟨hc6, hc2⟩ := route_deltaSwap2 f _ _ _ _ 4 _ mask_m2_ok hb6 hb2
  obtain ⟨hc7, hc3⟩ := route_deltaSwap2 f _ _ _ _ 4 _ mask_m2_ok hb7 hb3
  intro ⟨p, hp⟩ k
  match p, hp with
  | 0, _ => exact hc0 k | 1, _ => exact hc1 k | 2, _ => exact hc2 k | 3, _ => exact hc3 k
  | 4, _ => exact hc4 k | 5, _ => exact hc5 k | 6, _ => exact hc6 k | 7, _ => exact hc7 k
  | _ + 8, hp => omega

private def initReadRoute (lane off : Nat) (k : Fin 64) : Nat × Nat × Nat :=
  (lane, off + (k.val / 16) + 8 * ((k.val / 8) % 2), k.val % 8)

private def bitsliceRoute : Nat → Fin 64 → Nat × Nat × Nat :=
  swap3StageRoute
    (initReadRoute 0 0) (initReadRoute 1 0) (initReadRoute 2 0) (initReadRoute 3 0)
    (initReadRoute 0 4) (initReadRoute 1 4) (initReadRoute 2 4) (initReadRoute 3 4)

private theorem bitsliceRoute_eq :
    ∀ (p : Fin 8) (r c lane : Fin 4),
      bitsliceRoute p.val ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩ =
        (lane.val, r.val + 4 * c.val, p.val) := by decide

/-- Bit-index characterization of `bitslice`: slice `p`, bit `16 * r + 4 * c + lane` holds bit `p`
of byte `r + 4 * c` of block `lane`. -/
theorem getLsbD_bitslice (bs : Blocks4) (p r c lane : Nat)
    (hp : p < 8) (hr : r < 4) (hc : c < 4) (hl : lane < 4) :
    ((bitslice bs).getSlice p).getLsbD (16 * r + 4 * c + lane) =
      ((bs.getLane lane).getD (r + 4 * c) 0#8).getLsbD p := by
  let f : Nat × Nat × Nat → Bool := fun ⟨l, j, b⟩ => ((bs.getLane l).getD j 0#8).getLsbD b
  have hswap := swap3Stage_correct f
    (initReadRoute 0 0) (initReadRoute 1 0) (initReadRoute 2 0) (initReadRoute 3 0)
    (initReadRoute 0 4) (initReadRoute 1 4) (initReadRoute 2 4) (initReadRoute 3 4)
    (readReordered bs.b0 0) (readReordered bs.b1 0) (readReordered bs.b2 0) (readReordered bs.b3 0)
    (readReordered bs.b0 4) (readReordered bs.b1 4) (readReordered bs.b2 4) (readReordered bs.b3 4)
    (getLsbD_readReordered bs.b0 0) (getLsbD_readReordered bs.b1 0)
    (getLsbD_readReordered bs.b2 0) (getLsbD_readReordered bs.b3 0)
    (getLsbD_readReordered bs.b0 4) (getLsbD_readReordered bs.b1 4)
    (getLsbD_readReordered bs.b2 4) (getLsbD_readReordered bs.b3 4)
    ⟨p, hp⟩ ⟨16 * r + 4 * c + lane, by omega⟩
  exact hswap.trans (congrArg f (bitsliceRoute_eq ⟨p, hp⟩ ⟨r, hr⟩ ⟨c, hc⟩ ⟨lane, hl⟩))

private def writePairShift (j : Fin 16) : Bool × Nat :=
  (decide (j.val % 8 ≥ 4), 16 * (j.val % 4) + 8 * (j.val / 8))

private theorem writePairShift_snd_lt :
    ∀ (j : Fin 16) (p : Fin 8), (writePairShift j).2 + p.val < 64 := by decide

private theorem getLsbD_writeReorderedPair (cLo cHi : BitVec 64) (j : Fin 16) (p : Fin 8) :
    ((writeReorderedPair cLo cHi).getD j.val 0#8).getLsbD p.val =
      (if (writePairShift j).1 then cHi else cLo).getLsbD ((writePairShift j).2 + p.val) := by
  rcases j with ⟨j, hj⟩
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp [writeReorderedPair, writePairShift, BitVec.truncate,
      BitVec.getLsbD_ushiftRight, p.isLt, Nat.add_comm]
  | _ + 16, hj => omega

private def invBitsliceByteRoute (lane : Fin 4) (j : Fin 16) (p : Fin 8) : Nat × Nat :=
  swap3StageRoute
    (fun k => (0, k.val)) (fun k => (1, k.val)) (fun k => (2, k.val)) (fun k => (3, k.val))
    (fun k => (4, k.val)) (fun k => (5, k.val)) (fun k => (6, k.val)) (fun k => (7, k.val))
    (if (writePairShift j).1 then lane.val + 4 else lane.val)
    ⟨(writePairShift j).2 + p.val, writePairShift_snd_lt j p⟩

private theorem invBitsliceByteRoute_eq :
    ∀ (lane : Fin 4) (j : Fin 16) (p : Fin 8),
      invBitsliceByteRoute lane j p =
        (p.val, 16 * (j.val % 4) + 4 * (j.val / 4) + lane.val) := by decide

/-- Bit-index characterization of `invBitslice`: bit `p` of byte `j` of lane `lane` comes from
slice `p`, bit `16 * (j % 4) + 4 * (j / 4) + lane` of `st`. -/
theorem getLsbD_invBitslice (st : FsState) (lane j p : Nat)
    (hl : lane < 4) (hj : j < 16) (hp : p < 8) :
    (((invBitslice st).getLane lane).getD j 0#8).getLsbD p =
      (st.getSlice p).getLsbD (16 * (j % 4) + 4 * (j / 4) + lane) := by
  let f : Nat × Nat → Bool := fun ⟨s, k⟩ => (st.getSlice s).getLsbD k
  let u := swap3StageWords st.s0 st.s1 st.s2 st.s3 st.s4 st.s5 st.s6 st.s7
  have hswap := swap3Stage_correct f
    (fun k => (0, k.val)) (fun k => (1, k.val)) (fun k => (2, k.val)) (fun k => (3, k.val))
    (fun k => (4, k.val)) (fun k => (5, k.val)) (fun k => (6, k.val)) (fun k => (7, k.val))
    st.s0 st.s1 st.s2 st.s3 st.s4 st.s5 st.s6 st.s7
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hlane : (invBitslice st).getLane lane =
      writeReorderedPair (u.getSlice lane) (u.getSlice (lane + 4)) := by
    match lane, hl with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hl => omega
  rw [hlane, getLsbD_writeReorderedPair _ _ ⟨j, hj⟩ ⟨p, hp⟩]
  have hroute := congrArg f (invBitsliceByteRoute_eq ⟨lane, hl⟩ ⟨j, hj⟩ ⟨p, hp⟩)
  dsimp only [invBitsliceByteRoute] at hroute
  cases hhi : (writePairShift ⟨j, hj⟩).1 <;>
    simp only [hhi, Bool.false_eq_true, ite_false, ite_true] at hroute ⊢
  · exact (hswap ⟨lane, by omega⟩ ⟨_, writePairShift_snd_lt ⟨j, hj⟩ ⟨p, hp⟩⟩).trans hroute
  · exact (hswap ⟨lane + 4, by omega⟩ ⟨_, writePairShift_snd_lt ⟨j, hj⟩ ⟨p, hp⟩⟩).trans hroute

@[simp] theorem wf_invBitslice (st : FsState) : Blocks4.Wf (invBitslice st) := ⟨rfl, rfl, rfl, rfl⟩

/-- `invBitslice` is the left inverse of `bitslice` on 16-byte block batches. -/
theorem invBitslice_bitslice {bs : Blocks4} (hwf : Blocks4.Wf bs) :
    invBitslice (bitslice bs) = bs := by
  have heq : ∀ (lane : Nat) (hl : lane < 4),
      (invBitslice (bitslice bs)).getLane lane = bs.getLane lane := fun lane hl => by
    have hwfLen : ∀ (x : Blocks4), Blocks4.Wf x → (x.getLane lane).length = 16 := fun x hx => by
      match lane, hl with
      | 0, _ => exact hx.1 | 1, _ => exact hx.2.1
      | 2, _ => exact hx.2.2.1 | 3, _ => exact hx.2.2.2 | _ + 4, hl => omega
    refine state_eq_of_getD (hwfLen _ (wf_invBitslice _)) (hwfLen _ hwf) fun j hj => ?_
    refine BitVec.eq_of_getLsbD_eq fun p hp => ?_
    rw [getLsbD_invBitslice _ lane j p hl hj hp,
      getLsbD_bitslice bs p (j % 4) (j / 4) lane hp (by omega) (by omega) hl,
      show j % 4 + 4 * (j / 4) = j from by omega]
  exact Blocks4.ext (heq 0 (by omega)) (heq 1 (by omega)) (heq 2 (by omega)) (heq 3 (by omega))

/-- Extensionality criterion for proving `st = bitslice bs`: check slice `p`, bit `16*r + 4*c + lane`. -/
theorem eq_bitslice_of_getLsbD (st : FsState) (bs : Blocks4)
    (h : ∀ (p r c lane : Nat), p < 8 → r < 4 → c < 4 → lane < 4 →
      (st.getSlice p).getLsbD (16 * r + 4 * c + lane) =
        ((bs.getLane lane).getD (r + 4 * c) 0#8).getLsbD p) :
    st = bitslice bs := by
  have hs : ∀ (p : Nat) (hp : p < 8), st.getSlice p = (bitslice bs).getSlice p := fun p hp => by
    refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
    have hk_eq : 16 * (k / 16) + 4 * ((k / 4) % 4) + k % 4 = k := by omega
    rw [← hk_eq, h p (k / 16) ((k / 4) % 4) (k % 4) hp (by omega) (by omega) (by omega),
      getLsbD_bitslice bs p (k / 16) ((k / 4) % 4) (k % 4) hp (by omega) (by omega) (by omega)]
  exact FsState.ext (hs 0 (by omega)) (hs 1 (by omega)) (hs 2 (by omega)) (hs 3 (by omega))
    (hs 4 (by omega)) (hs 5 (by omega)) (hs 6 (by omega)) (hs 7 (by omega))

/-- `bitslice` is the left inverse of `invBitslice` on all `FsState`s. -/
theorem bitslice_invBitslice (st : FsState) : bitslice (invBitslice st) = st := by
  symm; refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  rw [getLsbD_invBitslice st lane (r + 4 * c) p hl (by omega) hp,
    show (r + 4 * c) % 4 = r from by omega, show (r + 4 * c) / 4 = c from by omega]

/-! ## `ShiftRows` Powers and Commutation with `bitslice` -/

/-- `ShiftRows^q`: row `r` shifts left by `(q * r) mod 4`. -/
@[expose] def shiftRowsPow (q : Nat) (s : State) : State :=
  List.ofFn fun i : Fin 16 =>
    s.getD ((i.val % 4) + 4 * (((i.val / 4) + q * (i.val % 4)) % 4)) 0#8

/-- `InvShiftRows^q = ShiftRows^((4 - q mod 4) mod 4)`. -/
@[expose] def invShiftRowsPow (q : Nat) (s : State) : State :=
  shiftRowsPow ((4 - q % 4) % 4) s

@[simp] theorem length_shiftRowsPow (q : Nat) (s : State) : (shiftRowsPow q s).length = 16 := by
  simp [shiftRowsPow]

@[simp] theorem length_invShiftRowsPow (q : Nat) (s : State) :
    (invShiftRowsPow q s).length = 16 := by simp [invShiftRowsPow]

theorem getD_shiftRowsPow (q : Nat) (s : State) (r c : Nat) (hr : r < 4) (hc : c < 4) :
    (shiftRowsPow q s).getD (r + 4 * c) 0#8 = s.getD (r + 4 * ((c + q * r) % 4)) 0#8 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show r + 4 * c < (shiftRowsPow q s).length by simp; omega)]
  simp only [shiftRowsPow, List.getElem_ofFn, Option.getD_some,
    show (r + 4 * c) % 4 = r from by omega, show (r + 4 * c) / 4 = c from by omega]

theorem shiftRowsPow_mod (q : Nat) (s : State) : shiftRowsPow (q % 4) s = shiftRowsPow q s := by
  refine state_eq_of_getD (by simp) (by simp) fun j hj => ?_
  rw [show j = (j % 4) + 4 * (j / 4) from by omega,
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega),
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega)]
  congr 2; congr 1
  have h1 : (q % 4) * (j % 4) % 4 = q * (j % 4) % 4 := by
    rw [Nat.mul_mod (q % 4), Nat.mod_mod, ← Nat.mul_mod]
  omega

theorem shiftRowsPow_zero {s : State} (hs : s.length = 16) : shiftRowsPow 0 s = s := by
  rw [state_eta16 hs]; rfl

theorem shiftRowsPow_one (s : State) : shiftRowsPow 1 s = shiftRows s := rfl

theorem invShiftRowsPow_one (s : State) : invShiftRowsPow 1 s = invShiftRows s := rfl

theorem shiftRowsPow_shiftRowsPow (q1 q2 : Nat) (s : State) :
    shiftRowsPow q1 (shiftRowsPow q2 s) = shiftRowsPow ((q1 + q2) % 4) s := by
  rw [shiftRowsPow_mod (q1 + q2)]
  refine state_eq_of_getD (by simp) (by simp) fun j hj => ?_
  rw [show j = (j % 4) + 4 * (j / 4) from by omega,
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega),
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega),
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega),
    show (((j / 4 + q1 * (j % 4)) % 4) + q2 * (j % 4)) % 4 =
      ((j / 4) + (q1 + q2) * (j % 4)) % 4 from by rw [Nat.add_mul]; omega]

private theorem shiftRowsPow_map_comm (f : BitVec 8 → BitVec 8) (q : Nat) {s : State}
    (hs : s.length = 16) : shiftRowsPow q (s.map f) = (shiftRowsPow q s).map f := by
  simp only [← shiftRowsPow_mod q]; rw [state_eta16 hs]
  have hq : q % 4 < 4 := by omega
  generalize q % 4 = a at hq
  match a, hq with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hq => omega

theorem shiftRowsPow_subBytes (q : Nat) {s : State} (hs : s.length = 16) :
    shiftRowsPow q (subBytes s) = subBytes (shiftRowsPow q s) := shiftRowsPow_map_comm _ q hs

theorem shiftRowsPow_invSubBytes (q : Nat) {s : State} (hs : s.length = 16) :
    shiftRowsPow q (invSubBytes s) = invSubBytes (shiftRowsPow q s) := shiftRowsPow_map_comm _ q hs

theorem shiftRowsPow_addRoundKey (q : Nat) (a b : State) :
    shiftRowsPow q (addRoundKey a b) = addRoundKey (shiftRowsPow q a) (shiftRowsPow q b) := by
  have hark : ∀ (x y : State) (i : Nat), i < 16 →
      (addRoundKey x y).getD i 0#8 = x.getD i 0#8 ^^^ y.getD i 0#8 := fun x y i hi => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (addRoundKey x y).length by simp [addRoundKey]; omega)]
    simp only [addRoundKey, List.getElem_ofFn, Option.getD_some]
  refine state_eq_of_getD (by simp) (by simp [addRoundKey]) fun j hj => ?_
  rw [show j = (j % 4) + 4 * (j / 4) from by omega,
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega), hark _ _ _ (by omega),
    hark _ _ _ (by omega), getD_shiftRowsPow _ _ _ _ (by omega) (by omega),
    getD_shiftRowsPow _ _ _ _ (by omega) (by omega)]

private theorem shiftRows_bitslice_of_map (q : Nat) (f : BitVec 64 → BitVec 64)
    (route : Fin 64 → Fin 64)
    (hf : ∀ (x : BitVec 64) (k : Fin 64), (f x).getLsbD k.val = x.getLsbD (route k).val)
    (hroute : ∀ (r c lane : Fin 4),
      (route ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩).val =
        16 * r.val + 4 * ((c.val + q * r.val) % 4) + lane.val)
    (bs : Blocks4) :
    (bitslice bs).map f = bitslice (bs.map (shiftRowsPow q)) := by
  refine eq_bitslice_of_getLsbD _ _ fun p r c lane hp hr hc hl => ?_
  have hmap : ((bitslice bs).map f).getSlice p = f ((bitslice bs).getSlice p) := by
    match p, hp with | 0,_|1,_|2,_|3,_|4,_|5,_|6,_|7,_ => rfl | _+8, hp => omega
  have hlane : (bs.map (shiftRowsPow q)).getLane lane = shiftRowsPow q (bs.getLane lane) := by
    match lane, hl with | 0,_|1,_|2,_|3,_ => rfl | _+4, hl => omega
  rw [hmap, hf _ ⟨16 * r + 4 * c + lane, by omega⟩, hroute ⟨r, hr⟩ ⟨c, hc⟩ ⟨lane, hl⟩,
    getLsbD_bitslice bs p r ((c + q * r) % 4) lane hp hr (by omega) hl,
    hlane, getD_shiftRowsPow q _ r c hr hc]

private theorem sr_m1a_ok : ∀ k : Fin 64,
    (0x00f000ff000f0000#64).getLsbD k.val = true → k.val + 8 < 64 := by decide
private theorem sr_m1b_ok : ∀ k : Fin 64,
    (0x0f0f00000f0f0000#64).getLsbD k.val = true → k.val + 4 < 64 := by decide
private theorem sr_m2_ok : ∀ k : Fin 64,
    (0x00ff000000ff0000#64).getLsbD k.val = true → k.val + 8 < 64 := by decide
private theorem sr_m3a_ok : ∀ k : Fin 64,
    (0x000f00ff00f00000#64).getLsbD k.val = true → k.val + 8 < 64 := by decide

private theorem shiftRows_swap2 (q : Nat) (m1 : BitVec 64)
    (hm1 : ∀ k : Fin 64, m1.getLsbD k.val = true → k.val + 8 < 64)
    (hd1 : ∀ k : Fin 64, ¬ (m1.getLsbD k.val = true ∧ 8 ≤ k.val ∧ m1.getLsbD (k.val - 8) = true))
    (hr : ∀ r c lane : Fin 4,
      (routeSwap1 (routeSwap1 id 8 m1 hm1) 4 0x0f0f00000f0f0000#64 sr_m1b_ok
        ⟨16 * r.val + 4 * c.val + lane.val, by omega⟩).val =
      16 * r.val + 4 * ((c.val + q * r.val) % 4) + lane.val)
    (bs : Blocks4) :
    (bitslice bs).map (fun x => deltaSwap1 (deltaSwap1 x 8 m1) 4 0x0f0f00000f0f0000#64) =
      bitslice (bs.map (shiftRowsPow q)) :=
  shiftRows_bitslice_of_map q _ _
    (fun x k => route_deltaSwap1 (fun j : Fin 64 => x.getLsbD j.val) _ _ 4 _ sr_m1b_ok (by decide)
      (route_deltaSwap1 (fun j : Fin 64 => x.getLsbD j.val) id x 8 _ hm1 hd1 fun _ => rfl) k) hr bs

theorem shiftRows1_bitslice (bs : Blocks4) :
    shiftRows1 (bitslice bs) = bitslice (bs.map (shiftRowsPow 1)) :=
  shiftRows_swap2 1 _ sr_m1a_ok (by decide) (by decide) bs

theorem shiftRows2_bitslice (bs : Blocks4) :
    shiftRows2 (bitslice bs) = bitslice (bs.map (shiftRowsPow 2)) :=
  shiftRows_bitslice_of_map 2 _ (routeSwap1 id 8 0x00ff000000ff0000#64 sr_m2_ok)
    (fun x k => route_deltaSwap1 (fun j : Fin 64 => x.getLsbD j.val) id x 8 _ sr_m2_ok (by decide)
      (fun _ => rfl) k) (by decide) bs

theorem shiftRows3_bitslice (bs : Blocks4) :
    shiftRows3 (bitslice bs) = bitslice (bs.map (shiftRowsPow 3)) :=
  shiftRows_swap2 3 _ sr_m3a_ok (by decide) (by decide) bs

theorem invShiftRows1_bitslice (bs : Blocks4) :
    invShiftRows1 (bitslice bs) = bitslice (bs.map (invShiftRowsPow 1)) := shiftRows3_bitslice bs

theorem invShiftRows2_bitslice (bs : Blocks4) :
    invShiftRows2 (bitslice bs) = bitslice (bs.map (invShiftRowsPow 2)) := shiftRows2_bitslice bs

theorem invShiftRows3_bitslice (bs : Blocks4) :
    invShiftRows3 (bitslice bs) = bitslice (bs.map (invShiftRowsPow 3)) := shiftRows1_bitslice bs

end LibsignalBinary.Proofs.HookDischarge.CryptoAes.Fixslice64.Packing
