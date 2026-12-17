/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccak -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.CliExec.FastCrypto.FastKeccakProof
import ProofLib.Solvers

/-!
# Forced-`BitVec 64` Bitwise Primitives and FIPS 202 Keccak Wrappers for Kernel Evaluation

Provides forced-`Nat` / forced-`BitVec 64` bitwise and array primitives (`withForcedNat`,
`withForcedBV64`, `leBytesFast`, `xor64Fast`, `and64Fast`, `not64Fast`, `add64Fast`, `shr64Fast`,
`rotr64Fast`, `forceListNat`, `forceListBV8`, `forceListBV64`, `forceArrayBV64`, `arrayOfFnFast`,
`arrayMapFast`, `arrayGetDFast`, `arraySetFast`) together with Keccak / SHA-3 / SHAKE wrappers
delegating directly to the closure-free `FastKeccak` engine.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak

open CryptoGames.SHA3 (
  KeccakState keccakAbsorb keccakExtractRate keccakF1600 keccakSqueezeBlocks sha3_256List
  sha3_512List shake256List
)
open Symbolic.BugInjection.Proofs.CliExec.FastCrypto

public section
set_option autoImplicit false

@[expose] def withForcedNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  @Nat.casesOn (fun _ => α) n (k 0) (fun m => k (Nat.add m 1))

theorem withForcedNat_eq {α : Type} (n : Nat) (k : Nat → α) : withForcedNat n k = k n := by
  cases n <;> rfl

@[expose] def withForcedBV64 {α : Type} (x : BitVec 64) (k : BitVec 64 → α) : α :=
  withForcedNat x.toNat (fun n => k (BitVec.ofNat 64 n))

theorem withForcedBV64_eq {α : Type} (x : BitVec 64) (k : BitVec 64 → α) :
    withForcedBV64 x k = k x := by
  unfold withForcedBV64
  rw [withForcedNat_eq, show BitVec.ofNat 64 x.toNat = x from
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])]

@[expose] def leBytesFast : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | n + 1, w =>
    withForcedNat (Nat.mod w 256) fun b =>
    withForcedNat (Nat.div w 256) fun w' =>
    BitVec.ofNat 8 b :: leBytesFast n w'

theorem leBytesFast_length : ∀ (n w : Nat), (leBytesFast n w).length = n
  | 0, _ => rfl
  | n + 1, w => by
    simp [leBytesFast, withForcedNat_eq, leBytesFast_length n (Nat.div w 256)]

@[expose] def xor64Fast (x y : BitVec 64) : BitVec 64 :=
  withForcedNat (Nat.xor x.toNat y.toNat) (BitVec.ofNat 64)

@[expose] def and64Fast (x y : BitVec 64) : BitVec 64 :=
  withForcedNat (Nat.land x.toNat y.toNat) (BitVec.ofNat 64)

@[expose] def not64Fast (x : BitVec 64) : BitVec 64 :=
  withForcedNat (Nat.sub 18446744073709551615 x.toNat) (BitVec.ofNat 64)

@[expose] def add64Fast (x y : BitVec 64) : BitVec 64 :=
  withForcedNat (Nat.mod (Nat.add x.toNat y.toNat) 18446744073709551616) (BitVec.ofNat 64)

@[expose] def shr64Fast (x : BitVec 64) (s : Nat) : BitVec 64 :=
  withForcedNat (Nat.shiftRight x.toNat s) (BitVec.ofNat 64)

@[expose] def u64RotrNat (a s : Nat) : Nat :=
  let p := Nat.pow 2 s
  Nat.add (Nat.div a p) (Nat.mul (Nat.mod a p) (Nat.pow 2 (Nat.sub 64 s)))

@[expose] def rotr64Fast (x : BitVec 64) (s : Nat) : BitVec 64 :=
  withForcedNat x.toNat fun a =>
    withForcedNat (u64RotrNat a s) (BitVec.ofNat 64)

theorem xor64Fast_eq (x y : BitVec 64) : xor64Fast x y = x ^^^ y := by
  unfold xor64Fast; rw [withForcedNat_eq]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 (x.toNat ^^^ y.toNat)).toNat = (x ^^^ y).toNat
  rw [BitVec.toNat_ofNat, ← BitVec.toNat_xor]
  exact Nat.mod_eq_of_lt (x ^^^ y).isLt

theorem and64Fast_eq (x y : BitVec 64) : and64Fast x y = x &&& y := by
  unfold and64Fast; rw [withForcedNat_eq]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 (x.toNat &&& y.toNat)).toNat = (x &&& y).toNat
  rw [BitVec.toNat_ofNat, ← BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (x &&& y).isLt

theorem not64Fast_eq (x : BitVec 64) : not64Fast x = ~~~x := by
  unfold not64Fast; rw [withForcedNat_eq]
  change BitVec.ofNat 64 (18446744073709551615 - x.toNat) = ~~~x
  bv_omega

theorem add64Fast_eq (x y : BitVec 64) : add64Fast x y = x + y := by
  unfold add64Fast; rw [withForcedNat_eq]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 ((x.toNat + y.toNat) % 2 ^ 64)).toNat = (x + y).toNat
  rw [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_mod]

theorem shr64Fast_eq (x : BitVec 64) (s : Nat) : shr64Fast x s = x >>> s := by
  unfold shr64Fast; rw [withForcedNat_eq]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 (x.toNat >>> s)).toNat = (x >>> s).toNat
  rw [BitVec.toNat_ofNat, ← BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (x >>> s).isLt

theorem rotr64Fast_eq (x : BitVec 64) (s : Nat) (hs : 0 < s ∧ s < 64) :
    rotr64Fast x s = x.rotateRight s := by
  unfold rotr64Fast u64RotrNat; rw [withForcedNat_eq, withForcedNat_eq]
  change BitVec.ofNat 64 (x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (64 - s)) = x.rotateRight s
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_rotateRight, Nat.mod_eq_of_lt hs.2,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs.2)]
  have h1 : x.toNat / 2 ^ s < 2 ^ (64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hpow]; exact x.isLt
  have hlt : x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (64 - s) < 2 ^ 64 := by
    have h2 := Nat.le_sub_one_of_lt (Nat.mod_lt x.toNat (Nat.two_pow_pos s))
    calc x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (64 - s)
      _ < 2 ^ (64 - s) + (2 ^ s - 1) * 2 ^ (64 - s) :=
          Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = (1 + (2 ^ s - 1)) * 2 ^ (64 - s) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ s * 2 ^ (64 - s) := by rw [Nat.add_sub_cancel' (Nat.two_pow_pos s)]
      _ = 2 ^ 64 := hpow.symm
  have ha_lt : x.toNat / 2 ^ s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hb_lt : (x.toNat % 2 ^ s) * 2 ^ (64 - s) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hm2 : (x.toNat * 2 ^ (64 - s)) % 2 ^ 64 = (x.toNat % 2 ^ s) * 2 ^ (64 - s) := by
    conv_lhs =>
      rw [← Nat.div_add_mod x.toNat (2 ^ s), Nat.add_mul, Nat.mul_right_comm (2 ^ s), ← hpow,
        Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt hb_lt
  rw [hm2, Nat.mod_eq_of_lt hlt]
  have hand0 : (BitVec.ofNat 64 (x.toNat / 2 ^ s) &&&
      BitVec.ofNat 64 ((x.toNat % 2 ^ s) * 2 ^ (64 - s))) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    change _ = 0
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 64 - s
    · rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hi]
    · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]
  have h := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand0)
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hlt] at h
  exact h

@[expose] def forceListNat {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  FastKeccak.forceListNat xs k

theorem forceListNat_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    forceListNat xs k = k xs :=
  FastKeccak.forceListNat_eq xs k

@[expose] def forceListBV8 {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) : α :=
  FastKeccak.forceListBV8 bs k

theorem forceListBV8_eq {α : Type} (bs : List (BitVec 8)) (k : List (BitVec 8) → α) :
    forceListBV8 bs k = k bs :=
  FastKeccak.forceListBV8_eq bs k

@[expose] def forceListBV64Aux {α : Type} :
    List (BitVec 64) → List (BitVec 64) → (List (BitVec 64) → α) → α
  | [], acc, k => k acc.reverse
  | w :: ws, acc, k => withForcedBV64 w fun w' => forceListBV64Aux ws (w' :: acc) k

@[expose] def forceListBV64 {α : Type} (ws : List (BitVec 64)) (k : List (BitVec 64) → α) : α :=
  forceListBV64Aux ws [] k

private theorem forceListBV64Aux_eq {α : Type} :
    ∀ (ws acc : List (BitVec 64)) (k : List (BitVec 64) → α),
      forceListBV64Aux ws acc k = k (acc.reverse ++ ws)
  | [], acc, k => by simp [forceListBV64Aux]
  | w :: ws, acc, k => by
    simp only [forceListBV64Aux, withForcedBV64_eq, forceListBV64Aux_eq ws (w :: acc) k,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem forceListBV64_eq {α : Type} (ws : List (BitVec 64)) (k : List (BitVec 64) → α) :
    forceListBV64 ws k = k ws :=
  forceListBV64Aux_eq ws [] k

@[expose] def forceArrayBV64 {α : Type} (arr : Array (BitVec 64))
    (k : Array (BitVec 64) → α) : α :=
  forceListBV64 arr.toList fun ws => k (Array.mk ws)

theorem forceArrayBV64_eq {α : Type} (arr : Array (BitVec 64)) (k : Array (BitVec 64) → α) :
    forceArrayBV64 arr k = k arr := by
  rcases arr with ⟨ws⟩
  exact forceListBV64_eq ws (fun ws => k (Array.mk ws))

@[expose] def arrayOfFnFast {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  Array.mk ((List.range n).map f)

theorem arrayOfFnFast_eq {α : Type} (n : Nat) (f : Nat → α) :
    arrayOfFnFast n f = Array.ofFn (n := n) (fun i => f i.1) := by
  ext i h1 h2 <;> simp [arrayOfFnFast]

@[expose] def arrayMapFast {α β : Type} (f : α → β) (a : Array α) : Array β :=
  Array.mk (a.toList.map f)

theorem arrayMapFast_eq {α β : Type} (f : α → β) (a : Array α) :
    arrayMapFast f a = a.map f := by
  rcases a with ⟨xs⟩
  simp [arrayMapFast]

@[expose] def arrayGetDFast {α : Type} (a : Array α) (i : Nat) (d : α) : α :=
  a.toList.getD i d

theorem arrayGetDFast_eq {α : Type} (a : Array α) (i : Nat) (d : α) :
    arrayGetDFast a i d = a.getD i d := by
  rcases a with ⟨xs⟩
  simp only [arrayGetDFast, Array.getD, List.getD_eq_getElem?_getD, Array.size]
  by_cases h : i < xs.length <;> simp [h]

@[expose] def arraySetFast {α : Type} (a : Array α) (i : Nat) (v : α) : Array α :=
  Array.mk (a.toList.set i v)

theorem arraySetFast_eq {α : Type} (a : Array α) (i : Nat) (v : α) :
    arraySetFast a i v = a.set! i v := by
  rcases a with ⟨xs⟩
  unfold arraySetFast Array.set! Array.setIfInBounds
  split
  · rfl
  · next hi => exact congrArg Array.mk (List.set_eq_of_length_le (Nat.le_of_not_lt hi))

/-! ## Keccak / SHA-3 / SHAKE Wrappers Delegating to `FastKeccak` -/

@[expose] def keccakF1600Fast (s : KeccakState) : KeccakState :=
  forceArrayBV64 s fun s =>
    (FastKeccak.fastKeccakF1600 (FastKeccak.Keccak25.ofState s)).toState

theorem keccakF1600Fast_eq (s : KeccakState) : keccakF1600Fast s = keccakF1600 s := by
  unfold keccakF1600Fast; rw [forceArrayBV64_eq]; exact FastKeccak.fastKeccakF1600_eq s

@[expose] def keccakAbsorbFast (rateLanes : Nat) (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    KeccakState :=
  forceListBV8 msg fun msg =>
  match rateLanes with
  | 9 => (FastKeccak.fastAbsorb9 dsByte msg).toState
  | 17 => (FastKeccak.fastAbsorb17 dsByte msg).toState
  | 21 => (FastKeccak.fastAbsorb21 dsByte msg).toState
  | _ => keccakAbsorb rateLanes dsByte msg

theorem keccakAbsorbFast_eq (rateLanes : Nat) (dsByte : BitVec 8) (msg : List (BitVec 8)) :
    keccakAbsorbFast rateLanes dsByte msg = keccakAbsorb rateLanes dsByte msg := by
  unfold keccakAbsorbFast; rw [forceListBV8_eq]
  split
  · exact FastKeccak.fastAbsorb9_toState dsByte msg
  · exact FastKeccak.fastAbsorb17_toState dsByte msg
  · exact FastKeccak.fastAbsorb21_toState dsByte msg
  · rfl

@[expose] def keccakExtractRateFast (rateLanes : Nat) (s : KeccakState) : List (BitVec 8) :=
  forceArrayBV64 s fun s =>
  if rateLanes == 21 then FastKeccak.extractRate21Append (FastKeccak.Keccak25.ofState s) []
  else keccakExtractRate rateLanes s

theorem keccakExtractRateFast_eq (rateLanes : Nat) (s : KeccakState) :
    keccakExtractRateFast rateLanes s = keccakExtractRate rateLanes s := by
  unfold keccakExtractRateFast; rw [forceArrayBV64_eq]
  split
  · next h =>
    have hr : rateLanes = 21 := beq_iff_eq.mp h
    subst hr
    simpa using FastKeccak.extractRate21Append_ofState s []
  · rfl

@[expose] def keccakSqueezeBlocksFast (rateLanes : Nat) (n : Nat) (s : KeccakState) :
    List (BitVec 8) :=
  forceArrayBV64 s fun s =>
  match rateLanes with
  | 21 => FastKeccak.fastSqueezeBlocks21 n (FastKeccak.Keccak25.ofState s)
  | _ => keccakSqueezeBlocks rateLanes n s

theorem keccakSqueezeBlocksFast_eq (rateLanes : Nat) (n : Nat) (s : KeccakState) :
    keccakSqueezeBlocksFast rateLanes n s = keccakSqueezeBlocks rateLanes n s := by
  unfold keccakSqueezeBlocksFast; rw [forceArrayBV64_eq]
  split
  · exact FastKeccak.fastSqueezeBlocks21_ofState n s
  · rfl

@[expose] def sha3_256Fast (msg : List (BitVec 8)) : List (BitVec 8) :=
  FastKeccak.fastSha3_256 msg

@[expose] def sha3_512Fast (msg : List (BitVec 8)) : List (BitVec 8) :=
  FastKeccak.fastSha3_512 msg

@[expose] def shake256Fast (outLen : Nat) (msg : List (BitVec 8)) : List (BitVec 8) :=
  FastKeccak.fastShake256 msg outLen

theorem sha3_256Fast_eq : sha3_256Fast = sha3_256List :=
  funext FastKeccak.fastSha3_256_eq

theorem sha3_512Fast_eq : sha3_512Fast = sha3_512List :=
  funext FastKeccak.fastSha3_512_eq

theorem shake256Fast_eq (outLen : Nat) : shake256Fast outLen = shake256List outLen :=
  funext fun msg => FastKeccak.fastShake256_eq msg outLen

end

end Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
