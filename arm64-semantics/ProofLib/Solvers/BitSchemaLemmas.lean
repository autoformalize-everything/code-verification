/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers.EncCursorLemmas
public import ProofLib.Solvers.BoundSolveLemmas
public meta import Lean

/-!
# Declarative Prefix-Free Bit/Byte Wire Schema Algebra (`ProofLib.Solvers.BitSchemaLemmas`)

- **Layer / Role**: Untrusted pure wire-schema combinator foundation (`ProofLib:Proof`, zero
  Mathlib/ISA/Iris imports, zero extra axioms).
- **Purpose**: Registers `@[bit_schema_simp]` and defines `BitSchema γ α` (prefix-free `encode` /
  `decode` pairs over arbitrary wire symbols `γ`, specializing to `Bool` bits and `BitVec 8` bytes)
  together with proved-once combinators (`unit`, `atom`, `bool`, `byte`, `bitVec`, `fixedNat`,
  `framedNat`, `prod`, `option`, `sum`, `listDelim`, `listPrefixed`, `fixedVec`, `iso`, `refine`),
  prefix uniqueness / injectivity, and exact / bounded encoded length theorems.
-/

set_option autoImplicit false

/-- Extensible simplification set for `bit_schema_norm` and `bit_schema_solve`. Downstream codecs
    (e.g. `BitCodec` instances) may tag their structural `encode`/`decode`/length equations with
    `@[bit_schema_simp]` or pass them locally via `bit_schema_solve [my_rule]`. -/
register_simp_attr bit_schema_simp

public section

namespace AtomSep.Solvers

universe u v w

/-! ## 1. Core `BitSchema` Structure & Proved-Once Generic Properties -/

/-- A prefix-free wire schema over symbol alphabet `γ` for values of type `α`. -/
structure BitSchema (γ : Type u) (α : Type v) where
  encode : α → List γ
  decode : List γ → Option (α × List γ)
  roundtrip : ∀ (x : α) (rest : List γ), decode (encode x ++ rest) = some (x, rest)

namespace BitSchema

theorem decode_encode {γ : Type u} {α : Type v} (s : BitSchema γ α) (x : α) :
    s.decode (s.encode x) = some (x, []) := by
  have h := s.roundtrip x []
  rwa [List.append_nil] at h

theorem roundtrip_assoc {γ : Type u} {α : Type v} (s : BitSchema γ α)
    (x : α) (mid rest : List γ) :
    s.decode ((s.encode x ++ mid) ++ rest) = some (x, mid ++ rest) := by
  rw [List.append_assoc]
  exact s.roundtrip x (mid ++ rest)

theorem prefix_inj {γ : Type u} {α : Type v} (s : BitSchema γ α)
    {x y : α} {r₁ r₂ : List γ} (h : s.encode x ++ r₁ = s.encode y ++ r₂) :
    x = y ∧ r₁ = r₂ := by
  have hx := s.roundtrip x r₁
  have hy := s.roundtrip y r₂
  rw [h, hy] at hx
  injection hx with hPair
  exact ⟨(Prod.mk.inj hPair).1.symm, (Prod.mk.inj hPair).2.symm⟩

theorem encode_inj {γ : Type u} {α : Type v} (s : BitSchema γ α)
    {x y : α} (h : s.encode x = s.encode y) : x = y := by
  have h' : s.encode x ++ [] = s.encode y ++ [] := by simp [h]
  exact (s.prefix_inj h').1

/-- Predicate stating that `s` encodes every value in exactly `k` symbols. -/
@[expose] def FixedLen {γ : Type u} {α : Type v} (s : BitSchema γ α) (k : Nat) : Prop :=
  ∀ x : α, (s.encode x).length = k

/-- Predicate stating that `s` encodes every value in at most `k` symbols. -/
@[expose] def BoundLen {γ : Type u} {α : Type v} (s : BitSchema γ α) (k : Nat) : Prop :=
  ∀ x : α, (s.encode x).length ≤ k

theorem BoundLen.of_fixedLen {γ : Type u} {α : Type v} {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) : s.BoundLen k :=
  fun x => Nat.le_of_eq (h x)

theorem BoundLen.mono {γ : Type u} {α : Type v} {s : BitSchema γ α} {k₁ k₂ : Nat}
    (h : s.BoundLen k₁) (hle : k₁ ≤ k₂) : s.BoundLen k₂ :=
  fun x => Nat.le_trans (h x) hle

/-! ## 2. Pure LSB-First Bit/Nat Helpers (Mathlib-Free) -/

/-- Decode LSB-first bits to `Nat`. -/
@[expose] def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Encode `Nat` to minimal LSB-first bits (`0 ↦ []`). -/
@[expose] def natToBits (n : Nat) : List Bool :=
  if h : n = 0 then []
  else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    (n % 2 == 1) :: natToBits (n / 2)
termination_by n

theorem bitsToNat_lt_two_pow : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    cases b <;> simp only [bitsToNat, List.length_cons, Nat.pow_succ, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [natToBits, bitsToNat]
    | succ k =>
      unfold natToBits
      simp only [Nat.succ_ne_zero, ↓reduceDIte, bitsToNat]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih ((k + 1) / 2) hdiv]
      have hmod : (k + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hm : (k + 1) % 2 = 1
      · simp [hm]; omega
      · have h0 : (k + 1) % 2 = 0 := by omega
        simp [h0]; omega

theorem natToBits_length_le : ∀ (k n : Nat), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, hn => by
    unfold natToBits
    simp only [Nat.succ_ne_zero, ↓reduceDIte, List.length_cons]
    have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
    have ih := natToBits_length_le k ((n + 1) / 2) hdiv
    omega

theorem bitsToNat_ofFn_testBit (w n : Nat) :
    bitsToNat (List.ofFn fun i : Fin w => n.testBit i.val) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ w ih =>
    have hbit : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]
      have hlt2 : n % 2 < 2 := Nat.mod_lt n (by decide)
      by_cases h : n % 2 = 1
      · simp [h]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    have htail :
        (List.ofFn fun i : Fin w => n.testBit (i.val + 1)) =
          List.ofFn fun i : Fin w => (n / 2).testBit i.val := by
      congr 1; funext i; exact Nat.testBit_succ n i.val
    have hdiv : n % 2 + 2 * (n / 2 % 2 ^ w) = n % (2 ^ w * 2) := by
      have h1 : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have h2 : 2 ^ w * (n / 2 / 2 ^ w) + n / 2 % 2 ^ w = n / 2 := Nat.div_add_mod (n / 2) (2 ^ w)
      have hr : n / 2 % 2 ^ w < 2 ^ w := Nat.mod_lt _ (two_pow_pos w)
      have hlt : n % 2 + 2 * (n / 2 % 2 ^ w) < 2 ^ w * 2 := by omega
      have hn : n = (n % 2 + 2 * (n / 2 % 2 ^ w)) + (2 ^ w * 2) * (n / 2 / 2 ^ w) := by
        have hmul : 2 * (2 ^ w * (n / 2 / 2 ^ w)) = (2 ^ w * 2) * (n / 2 / 2 ^ w) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ w)]
        omega
      exact Eq.trans (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]) (congrArg (· % (2 ^ w * 2)) hn.symm)
    rw [List.ofFn_succ, Fin.val_zero]
    simp only [Fin.val_succ, bitsToNat]
    rw [hbit, htail, ih (n / 2), Nat.pow_succ, hdiv]

/-! ## 3. Primitive Schemas (`unit`, `atom`, `bool`, `byte`, `bitVec`, `fixedNat`, `framedNat`) -/

/-- Empty zero-symbol schema for `Unit`. -/
@[expose] def unit {γ : Type u} : BitSchema γ Unit where
  encode _ := []
  decode bs := some ((), bs)
  roundtrip x rest := by cases x; rfl

theorem unit_encode {γ : Type u} (u : Unit) : (unit (γ := γ)).encode u = [] := rfl
theorem unit_length {γ : Type u} (u : Unit) : ((unit (γ := γ)).encode u).length = 0 := rfl
theorem unit_fixedLen {γ : Type u} : (unit (γ := γ)).FixedLen 0 := fun _ => rfl

/-- Single-symbol schema for any wire symbol `γ`. -/
@[expose] def atom {γ : Type u} : BitSchema γ γ where
  encode a := [a]
  decode
    | a :: rest => some (a, rest)
    | [] => none
  roundtrip _ _ := rfl

theorem atom_encode {γ : Type u} (a : γ) : (atom (γ := γ)).encode a = [a] := rfl
theorem atom_length {γ : Type u} (a : γ) : ((atom (γ := γ)).encode a).length = 1 := rfl
theorem atom_fixedLen {γ : Type u} : (atom (γ := γ)).FixedLen 1 := fun _ => rfl

/-- Single-bit schema (`Bool`). -/
abbrev bool : BitSchema Bool Bool := atom

/-- Single-byte schema (`BitVec 8`). -/
abbrev byte : BitSchema (BitVec 8) (BitVec 8) := atom

/-- Fixed-width `w`-bit LSB-first schema for `BitVec w`. -/
@[expose] def bitVec (w : Nat) : BitSchema Bool (BitVec w) where
  encode v := List.ofFn fun i : Fin w => v.toNat.testBit i.val
  decode bs :=
    if bs.length < w then none
    else some (BitVec.ofNat w (bitsToNat (bs.take w)), bs.drop w)
  roundtrip v rest := by
    have hlen : (List.ofFn fun i : Fin w => v.toNat.testBit i.val).length = w := List.length_ofFn
    have hge : ¬ (List.ofFn (fun i : Fin w => v.toNat.testBit i.val) ++ rest).length < w := by
      simp [hlen]
    simp only [hge, ↓reduceIte]
    rw [take_append_of_length_eq hlen, drop_append_of_length_eq hlen, bitsToNat_ofFn_testBit,
      Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem bitVec_length (w : Nat) (v : BitVec w) : ((bitVec w).encode v).length = w :=
  List.length_ofFn

theorem bitVec_fixedLen (w : Nat) : (bitVec w).FixedLen w :=
  bitVec_length w

/-- Fixed-width `w`-bit schema for `Fin (2 ^ w)`. -/
@[expose] def fixedNat (w : Nat) : BitSchema Bool (Fin (2 ^ w)) where
  encode n := List.ofFn fun i : Fin w => n.val.testBit i.val
  decode bs :=
    if bs.length < w then none
    else
      let v := bitsToNat (bs.take w)
      if hv : v < 2 ^ w then some (⟨v, hv⟩, bs.drop w) else none
  roundtrip n rest := by
    have hlen : (List.ofFn fun i : Fin w => n.val.testBit i.val).length = w := List.length_ofFn
    have hge : ¬ (List.ofFn (fun i : Fin w => n.val.testBit i.val) ++ rest).length < w := by
      simp [hlen]
    simp only [hge, ↓reduceIte]
    rw [take_append_of_length_eq hlen, drop_append_of_length_eq hlen, bitsToNat_ofFn_testBit,
      Nat.mod_eq_of_lt n.isLt]
    simp [n.isLt]

theorem fixedNat_length (w : Nat) (n : Fin (2 ^ w)) : ((fixedNat w).encode n).length = w :=
  List.length_ofFn

theorem fixedNat_fixedLen (w : Nat) : (fixedNat w).FixedLen w :=
  fixedNat_length w

/-- Self-delimiting bit-frame encoder (`2 * bs.length + 2` bits, `[true, b]` pairs + `[false, false]`). -/
@[expose] def encodeFramedBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Decoder matching `encodeFramedBits`. -/
@[expose] def decodeFramedBits : List Bool → Option (List Bool × List Bool)
  | false :: false :: rest => some ([], rest)
  | true :: b :: rest =>
    match decodeFramedBits rest with
    | some (bs, tail) => some (b :: bs, tail)
    | none => none
  | _ => none

theorem decodeFramedBits_encodeFramedBits (bs rest : List Bool) :
    decodeFramedBits (encodeFramedBits bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    have hcons : encodeFramedBits (b :: tl) ++ rest = true :: b :: (encodeFramedBits tl ++ rest) := by
      simp [encodeFramedBits]
    rw [hcons, decodeFramedBits, ih]

theorem encodeFramedBits_length (bs : List Bool) :
    (encodeFramedBits bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    change (true :: b :: (encodeFramedBits tl)).length = 2 * (tl.length + 1) + 2
    simp only [List.length_cons, ih]
    omega

/-- Self-delimiting bit schema for arbitrary `List Bool` payloads (`2 * bs.length + 2` bits). -/
@[expose] def framedBits : BitSchema Bool (List Bool) where
  encode := encodeFramedBits
  decode := decodeFramedBits
  roundtrip := decodeFramedBits_encodeFramedBits

theorem framedBits_length (bs : List Bool) :
    (framedBits.encode bs).length = 2 * bs.length + 2 :=
  encodeFramedBits_length bs

/-- Self-delimiting bit schema for arbitrary `Nat` (`2 * (natToBits n).length + 2` bits). -/
@[expose] def framedNat : BitSchema Bool Nat where
  encode n := encodeFramedBits (natToBits n)
  decode bs :=
    match decodeFramedBits bs with
    | some (bits, rest) => some (bitsToNat bits, rest)
    | none => none
  roundtrip n rest := by
    simp only [decodeFramedBits_encodeFramedBits, bitsToNat_natToBits]

theorem framedNat_length_eq (n : Nat) :
    (framedNat.encode n).length = 2 * (natToBits n).length + 2 :=
  encodeFramedBits_length (natToBits n)

theorem framedNat_length_le {k n : Nat} (hn : n < 2 ^ k) :
    (framedNat.encode n).length ≤ 2 * k + 2 := by
  rw [framedNat_length_eq]
  have h := natToBits_length_le k n hn
  omega

/-! ## 4. Algebraic Schema Combinators (`prod`, `option`, `sum`, `listDelim`, `listPrefixed`, `fixedVec`, `iso`, `refine`) -/

/-- Sequential product schema `s₁ × s₂`. -/
@[expose] def prod {γ : Type u} {α : Type v} {β : Type w}
    (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) : BitSchema γ (α × β) where
  encode p := s₁.encode p.1 ++ s₂.encode p.2
  decode bs :=
    match s₁.decode bs with
    | none => none
    | some (a, r₁) =>
      match s₂.decode r₁ with
      | none => none
      | some (b, r₂) => some ((a, b), r₂)
  roundtrip p rest := by
    rcases p with ⟨a, b⟩
    dsimp only
    rw [List.append_assoc, s₁.roundtrip]
    dsimp only
    rw [s₂.roundtrip]

theorem prod_encode {γ : Type u} {α : Type v} {β : Type w}
    (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (a : α) (b : β) :
    (s₁.prod s₂).encode (a, b) = s₁.encode a ++ s₂.encode b := rfl

theorem prod_length {γ : Type u} {α : Type v} {β : Type w}
    (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (p : α × β) :
    ((s₁.prod s₂).encode p).length = (s₁.encode p.1).length + (s₂.encode p.2).length :=
  List.length_append

theorem prod_fixedLen {γ : Type u} {α : Type v} {β : Type w}
    {s₁ : BitSchema γ α} {s₂ : BitSchema γ β} {k₁ k₂ : Nat}
    (h₁ : s₁.FixedLen k₁) (h₂ : s₂.FixedLen k₂) : (s₁.prod s₂).FixedLen (k₁ + k₂) :=
  fun p => by rw [prod_length, h₁ p.1, h₂ p.2]

theorem prod_boundLen {γ : Type u} {α : Type v} {β : Type w}
    {s₁ : BitSchema γ α} {s₂ : BitSchema γ β} {k₁ k₂ : Nat}
    (h₁ : s₁.BoundLen k₁) (h₂ : s₂.BoundLen k₂) : (s₁.prod s₂).BoundLen (k₁ + k₂) :=
  fun p => by rw [prod_length]; exact Nat.add_le_add (h₁ p.1) (h₂ p.2)

/-- Tagged `Option α` schema using distinct tag symbols `tagNone ≠ tagSome`. -/
@[expose] def option {γ : Type u} {α : Type v} [DecidableEq γ]
    (tagNone tagSome : γ) (hne : tagNone ≠ tagSome) (s : BitSchema γ α) :
    BitSchema γ (Option α) where
  encode
    | none => [tagNone]
    | some a => tagSome :: s.encode a
  decode
    | [] => none
    | t :: rest =>
      if t = tagNone then some (none, rest)
      else if t = tagSome then
        match s.decode rest with
        | none => none
        | some (a, r) => some (some a, r)
      else none
  roundtrip x rest := by
    cases x with
    | none => simp
    | some a =>
      have hne' : ¬ tagSome = tagNone := fun h => hne h.symm
      simp [hne', s.roundtrip]

/-- Bit-tagged `Option α` (`false` = `none`, `true` = `some`). -/
abbrev bitOption {α : Type v} (s : BitSchema Bool α) : BitSchema Bool (Option α) :=
  option false true (by decide) s

/-- Byte-tagged `Option α` (`0#8` = `none`, `1#8` = `some`). -/
abbrev byteOption {α : Type v} (s : BitSchema (BitVec 8) α) :
    BitSchema (BitVec 8) (Option α) :=
  option 0#8 1#8 (by decide) s

theorem option_encode_none {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tS : γ) (hne : tN ≠ tS) (s : BitSchema γ α) :
    (option tN tS hne s).encode none = [tN] := rfl

theorem option_encode_some {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tS : γ) (hne : tN ≠ tS) (s : BitSchema γ α) (a : α) :
    (option tN tS hne s).encode (some a) = tS :: s.encode a := rfl

theorem option_length_none {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tS : γ) (hne : tN ≠ tS) (s : BitSchema γ α) :
    ((option tN tS hne s).encode none).length = 1 := rfl

theorem option_length_some {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tS : γ) (hne : tN ≠ tS) (s : BitSchema γ α) (a : α) :
    ((option tN tS hne s).encode (some a)).length = (s.encode a).length + 1 := rfl

theorem option_boundLen {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tS : γ) (hne : tN ≠ tS) {s : BitSchema γ α} {k : Nat} (h : s.BoundLen k) :
    (option tN tS hne s).BoundLen (k + 1) := by
  intro x
  cases x with
  | none => simp [option_length_none]
  | some a => simp [option_length_some]; exact h a

/-- Tagged disjoint union schema `α ⊕ β` using distinct tag symbols `tagL ≠ tagR`. -/
@[expose] def sum {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tagL tagR : γ) (hne : tagL ≠ tagR) (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) :
    BitSchema γ (α ⊕ β) where
  encode
    | .inl a => tagL :: s₁.encode a
    | .inr b => tagR :: s₂.encode b
  decode
    | [] => none
    | t :: rest =>
      if t = tagL then
        match s₁.decode rest with
        | none => none
        | some (a, r) => some (.inl a, r)
      else if t = tagR then
        match s₂.decode rest with
        | none => none
        | some (b, r) => some (.inr b, r)
      else none
  roundtrip x rest := by
    cases x with
    | inl a => simp [s₁.roundtrip]
    | inr b =>
      have hne' : ¬ tagR = tagL := fun h => hne h.symm
      simp [hne', s₂.roundtrip]

/-- Bit-tagged `α ⊕ β` (`false` = `.inl`, `true` = `.inr`). -/
abbrev bitSum {α : Type v} {β : Type w} (s₁ : BitSchema Bool α) (s₂ : BitSchema Bool β) :
    BitSchema Bool (α ⊕ β) :=
  sum false true (by decide) s₁ s₂

/-- Byte-tagged `α ⊕ β` (`0#8` = `.inl`, `1#8` = `.inr`). -/
abbrev byteSum {α : Type v} {β : Type w}
    (s₁ : BitSchema (BitVec 8) α) (s₂ : BitSchema (BitVec 8) β) :
    BitSchema (BitVec 8) (α ⊕ β) :=
  sum 0#8 1#8 (by decide) s₁ s₂

theorem sum_encode_inl {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tL tR : γ) (hne : tL ≠ tR) (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (a : α) :
    (sum tL tR hne s₁ s₂).encode (.inl a) = tL :: s₁.encode a := rfl

theorem sum_encode_inr {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tL tR : γ) (hne : tL ≠ tR) (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (b : β) :
    (sum tL tR hne s₁ s₂).encode (.inr b) = tR :: s₂.encode b := rfl

theorem sum_length_inl {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tL tR : γ) (hne : tL ≠ tR) (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (a : α) :
    ((sum tL tR hne s₁ s₂).encode (.inl a)).length = (s₁.encode a).length + 1 := rfl

theorem sum_length_inr {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tL tR : γ) (hne : tL ≠ tR) (s₁ : BitSchema γ α) (s₂ : BitSchema γ β) (b : β) :
    ((sum tL tR hne s₁ s₂).encode (.inr b)).length = (s₂.encode b).length + 1 := rfl

theorem sum_boundLen {γ : Type u} {α : Type v} {β : Type w} [DecidableEq γ]
    (tL tR : γ) (hne : tL ≠ tR) {s₁ : BitSchema γ α} {s₂ : BitSchema γ β} {k₁ k₂ : Nat}
    (h₁ : s₁.BoundLen k₁) (h₂ : s₂.BoundLen k₂) :
    (sum tL tR hne s₁ s₂).BoundLen (max k₁ k₂ + 1) := by
  intro x
  cases x with
  | inl a =>
    rw [sum_length_inl]
    exact Nat.add_le_add_right (Nat.le_trans (h₁ a) (Nat.le_max_left k₁ k₂)) 1
  | inr b =>
    rw [sum_length_inr]
    exact Nat.add_le_add_right (Nat.le_trans (h₂ b) (Nat.le_max_right k₁ k₂)) 1

/-- Sequential encoder for a known number of elements `xs : List α`. -/
@[expose] def encodeMany {γ : Type u} {α : Type v} (s : BitSchema γ α) : List α → List γ
  | [] => []
  | x :: xs => s.encode x ++ encodeMany s xs

/-- Sequential decoder for exactly `n` elements of `s`. -/
@[expose] def decodeMany {γ : Type u} {α : Type v} (s : BitSchema γ α) :
    Nat → List γ → Option (List α × List γ)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match s.decode bs with
    | none => none
    | some (a, r₁) =>
      match decodeMany s n r₁ with
      | none => none
      | some (tl, r₂) => some (a :: tl, r₂)

theorem decodeMany_encodeMany {γ : Type u} {α : Type v} (s : BitSchema γ α)
    (xs : List α) (rest : List γ) :
    decodeMany s xs.length (encodeMany s xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.length_cons, encodeMany, List.append_assoc, decodeMany]
    rw [s.roundtrip]
    dsimp only
    rw [ih]

theorem encodeMany_length {γ : Type u} {α : Type v} (s : BitSchema γ α) (xs : List α) :
    (encodeMany s xs).length = (xs.map fun x => (s.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [encodeMany, List.length_append, List.map_cons, List.sum_cons, ih]

theorem encodeMany_length_of_fixedLen {γ : Type u} {α : Type v} {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) (xs : List α) :
    (encodeMany s xs).length = xs.length * k := by
  induction xs with
  | nil => simp [encodeMany]
  | cons x tl ih =>
    simp only [encodeMany, List.length_append, List.length_cons, h x, ih, Nat.succ_mul]
    omega

/-- Length-prefixed `List α` wire schema: encodes `xs.length` using `lenS`, followed by `xs`. -/
@[expose] def listPrefixed {γ : Type u} {α : Type v}
    (lenS : BitSchema γ Nat) (s : BitSchema γ α) : BitSchema γ (List α) where
  encode xs := lenS.encode xs.length ++ encodeMany s xs
  decode bs :=
    match lenS.decode bs with
    | none => none
    | some (n, r₁) => decodeMany s n r₁
  roundtrip xs rest := by
    rw [List.append_assoc, lenS.roundtrip]
    dsimp only
    rw [decodeMany_encodeMany]

theorem listPrefixed_length {γ : Type u} {α : Type v}
    (lenS : BitSchema γ Nat) (s : BitSchema γ α) (xs : List α) :
    ((listPrefixed lenS s).encode xs).length =
      (lenS.encode xs.length).length + (xs.map fun x => (s.encode x).length).sum := by
  simp only [listPrefixed, List.length_append, encodeMany_length]

theorem listPrefixed_length_of_fixedLen {γ : Type u} {α : Type v}
    (lenS : BitSchema γ Nat) {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) (xs : List α) :
    ((listPrefixed lenS s).encode xs).length = (lenS.encode xs.length).length + xs.length * k := by
  simp only [listPrefixed, List.length_append, encodeMany_length_of_fixedLen h]

/-- Fixed-count `n`-element sequence schema `{ xs : List α // xs.length = n }`. -/
@[expose] def fixedVec {γ : Type u} {α : Type v} (n : Nat) (s : BitSchema γ α) :
    BitSchema γ { xs : List α // xs.length = n } where
  encode v := encodeMany s v.1
  decode bs :=
    match decodeMany s n bs with
    | none => none
    | some (xs, rest) =>
      if h : xs.length = n then some (⟨xs, h⟩, rest) else none
  roundtrip v rest := by
    rcases v with ⟨xs, hlen⟩
    subst hlen
    dsimp only
    rw [decodeMany_encodeMany]
    simp

theorem fixedVec_length_of_fixedLen {γ : Type u} {α : Type v} (n : Nat) {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) (v : { xs : List α // xs.length = n }) :
    ((fixedVec n s).encode v).length = n * k := by
  change (encodeMany s v.1).length = n * k
  rw [encodeMany_length_of_fixedLen h, v.2]

theorem fixedVec_fixedLen {γ : Type u} {α : Type v} (n : Nat) {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) : (fixedVec n s).FixedLen (n * k) :=
  fixedVec_length_of_fixedLen n h

/-- Cons/nil-delimited `List α` encoder (`tagNil` terminates, `tagCons` precedes each item). -/
@[expose] def encodeListDelim {γ : Type u} {α : Type v}
    (tagNil tagCons : γ) (s : BitSchema γ α) : List α → List γ
  | [] => [tagNil]
  | x :: xs => tagCons :: (s.encode x ++ encodeListDelim tagNil tagCons s xs)

/-- Fuel-bounded decoder for `encodeListDelim` (always terminates structurally on `fuel`). -/
@[expose] def decodeListDelimAux {γ : Type u} {α : Type v} [DecidableEq γ]
    (tagNil tagCons : γ) (s : BitSchema γ α) :
    Nat → List γ → Option (List α × List γ)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, t :: rest =>
    if t = tagNil then some ([], rest)
    else if t = tagCons then
      match s.decode rest with
      | none => none
      | some (a, r₁) =>
        match decodeListDelimAux tagNil tagCons s fuel r₁ with
        | none => none
        | some (tl, r₂) => some (a :: tl, r₂)
    else none

theorem decodeListDelimAux_encodeListDelim {γ : Type u} {α : Type v} [DecidableEq γ]
    (tagNil tagCons : γ) (hne : tagNil ≠ tagCons) (s : BitSchema γ α)
    (xs : List α) (rest : List γ) :
    ∀ fuel, (encodeListDelim tagNil tagCons s xs ++ rest).length ≤ fuel →
      decodeListDelimAux tagNil tagCons s fuel (encodeListDelim tagNil tagCons s xs ++ rest) =
        some (xs, rest) := by
  induction xs with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeListDelim] at hfuel
    | succ f => simp [encodeListDelim, decodeListDelimAux]
  | cons x tl ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeListDelim] at hfuel
    | succ f =>
      have hne' : ¬ tagCons = tagNil := fun h => hne h.symm
      simp only [encodeListDelim, List.cons_append, decodeListDelimAux, hne', ↓reduceIte,
        List.append_assoc]
      rw [s.roundtrip]
      dsimp only
      have hlen : (encodeListDelim tagNil tagCons s tl ++ rest).length ≤ f := by
        simp only [encodeListDelim, List.cons_append, List.length_cons, List.length_append] at hfuel ⊢
        omega
      rw [ih f hlen]

/-- Cons/nil-delimited `List α` wire schema (matches `BitCodec (List α)`). -/
@[expose] def listDelim {γ : Type u} {α : Type v} [DecidableEq γ]
    (tagNil tagCons : γ) (hne : tagNil ≠ tagCons) (s : BitSchema γ α) :
    BitSchema γ (List α) where
  encode := encodeListDelim tagNil tagCons s
  decode bs := decodeListDelimAux tagNil tagCons s bs.length bs
  roundtrip xs rest :=
    decodeListDelimAux_encodeListDelim tagNil tagCons hne s xs rest _ (Nat.le_refl _)

/-- Bit-delimited `List α` (`false` = `[]`, `true` = `::`). -/
abbrev bitList {α : Type v} (s : BitSchema Bool α) : BitSchema Bool (List α) :=
  listDelim false true (by decide) s

theorem listDelim_encode_nil {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tC : γ) (hne : tN ≠ tC) (s : BitSchema γ α) :
    (listDelim tN tC hne s).encode [] = [tN] := rfl

theorem listDelim_encode_cons {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tC : γ) (hne : tN ≠ tC) (s : BitSchema γ α) (x : α) (xs : List α) :
    (listDelim tN tC hne s).encode (x :: xs) =
      tC :: (s.encode x ++ (listDelim tN tC hne s).encode xs) := rfl

theorem listDelim_length {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tC : γ) (hne : tN ≠ tC) (s : BitSchema γ α) (xs : List α) :
    ((listDelim tN tC hne s).encode xs).length =
      1 + (xs.map fun x => 1 + (s.encode x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [listDelim_encode_cons, List.length_cons, List.length_append, ih,
      List.map_cons, List.sum_cons]
    omega

theorem listDelim_length_of_fixedLen {γ : Type u} {α : Type v} [DecidableEq γ]
    (tN tC : γ) (hne : tN ≠ tC) {s : BitSchema γ α} {k : Nat}
    (h : s.FixedLen k) (xs : List α) :
    ((listDelim tN tC hne s).encode xs).length = (k + 1) * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [listDelim_encode_cons, List.length_cons, List.length_append, h x, ih, Nat.mul_succ]
    omega

/-- Retraction/isomorphism schema adapter for structs and records. -/
@[expose] def iso {γ : Type u} {α : Type v} {β : Type w}
    (s : BitSchema γ α) (to : β → α) (of : α → β) (h : ∀ b, of (to b) = b) :
    BitSchema γ β where
  encode b := s.encode (to b)
  decode bs :=
    match s.decode bs with
    | none => none
    | some (a, rest) => some (of a, rest)
  roundtrip b rest := by
    rw [s.roundtrip]
    dsimp only
    rw [h b]

theorem iso_encode {γ : Type u} {α : Type v} {β : Type w}
    (s : BitSchema γ α) (to : β → α) (of : α → β) (h : ∀ b, of (to b) = b) (b : β) :
    (s.iso to of h).encode b = s.encode (to b) := rfl

theorem iso_length {γ : Type u} {α : Type v} {β : Type w}
    (s : BitSchema γ α) (to : β → α) (of : α → β) (h : ∀ b, of (to b) = b) (b : β) :
    ((s.iso to of h).encode b).length = (s.encode (to b)).length := rfl

theorem iso_fixedLen {γ : Type u} {α : Type v} {β : Type w}
    {s : BitSchema γ α} {k : Nat} (hk : s.FixedLen k)
    (to : β → α) (of : α → β) (h : ∀ b, of (to b) = b) : (s.iso to of h).FixedLen k :=
  fun b => hk (to b)

theorem iso_boundLen {γ : Type u} {α : Type v} {β : Type w}
    {s : BitSchema γ α} {k : Nat} (hk : s.BoundLen k)
    (to : β → α) (of : α → β) (h : ∀ b, of (to b) = b) : (s.iso to of h).BoundLen k :=
  fun b => hk (to b)

/-- Subtype/predicate refinement schema (`{ a : α // p a }`). -/
@[expose] def refine {γ : Type u} {α : Type v}
    (s : BitSchema γ α) (p : α → Prop) [DecidablePred p] :
    BitSchema γ { a : α // p a } where
  encode x := s.encode x.1
  decode bs :=
    match s.decode bs with
    | none => none
    | some (a, rest) =>
      if h : p a then some (⟨a, h⟩, rest) else none
  roundtrip x rest := by
    rcases x with ⟨a, ha⟩
    dsimp only
    rw [s.roundtrip]
    simp [ha]

theorem refine_encode {γ : Type u} {α : Type v}
    (s : BitSchema γ α) (p : α → Prop) [DecidablePred p] (x : { a : α // p a }) :
    (s.refine p).encode x = s.encode x.1 := rfl

theorem refine_length {γ : Type u} {α : Type v}
    (s : BitSchema γ α) (p : α → Prop) [DecidablePred p] (x : { a : α // p a }) :
    ((s.refine p).encode x).length = (s.encode x.1).length := rfl

theorem refine_boundLen {γ : Type u} {α : Type v}
    {s : BitSchema γ α} {k : Nat} (hk : s.BoundLen k) (p : α → Prop) [DecidablePred p] :
    (s.refine p).BoundLen k :=
  fun x => hk x.1

end BitSchema

end AtomSep.Solvers
