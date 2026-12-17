/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn

/-!
# Rust `String` & `Cow<str>` Separation-Logic Representations (`VerifiedLibraries.RustStd.Proofs.Str.StringRep`)

Reusable separation-logic representations for Rust `alloc::string::String` (`24` B = `Vec<u8>`
carrying `Pure.ValidUtf8`) and `alloc::borrow::Cow<'a, str>` (`24` B niche-encoded enum with
`Cow::Borrowed` tag `-1#64` and `Cow::Owned` tag `cap < 2^63`), with conversion helpers to and
from `RustVecU8AtPtr`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## 1. `RustStringAtPtr` & `RustStringAt` (`alloc::string::String`) -/

/-- Owning separation-logic representation of an `alloc::string::String` at `strPtr` (`24` B:
    `[cap, bufPtr, len]`) with explicit `(cap, bufPtr)` and UTF-8 bytes `bs`. -/
@[expose] def RustStringAtPtr (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜Pure.ValidUtf8 bs⌝ ∗ RustVecU8AtPtr block strPtr cap bufPtr bs maxReq

/-- Existentially packaged owning `alloc::string::String` at `strPtr` (`24` B). -/
@[expose] def RustStringAt (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat), ∃ₛ (bufPtr : BitVec 64),
    RustStringAtPtr block strPtr cap bufPtr bs maxReq

theorem rustStringAtPtr_to_vecU8 {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {maxReq : Nat} :
    RustStringAtPtr block strPtr cap bufPtr bs maxReq ⊢
      ⌜Pure.ValidUtf8 bs⌝ ∗ RustVecU8AtPtr block strPtr cap bufPtr bs maxReq :=
  Entails.refl _

theorem rustStringAtPtr_of_vecU8 {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {maxReq : Nat} (hutf8 : Pure.ValidUtf8 bs) :
    RustVecU8AtPtr block strPtr cap bufPtr bs maxReq ⊢
      RustStringAtPtr block strPtr cap bufPtr bs maxReq :=
  pure_sepConj_intro_left hutf8 (Entails.refl _)

theorem rustStringAtPtr_to_rustStringAt {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    {maxReq : Nat} :
    RustStringAtPtr block strPtr cap bufPtr bs maxReq ⊢
      RustStringAt block strPtr bs maxReq := by
  unfold RustStringAt
  exact Entails.trans
    (sepExists_intro (fun b => RustStringAtPtr block strPtr cap b bs maxReq) bufPtr)
    (sepExists_intro (fun c => ∃ₛ b, RustStringAtPtr block strPtr c b bs maxReq) cap)

theorem rustStringAtPtr_new_empty {block : BitVec 64 → Nat → SepProp}
    {strPtr : BitVec 64} {maxReq : Nat}
    (hnz : strPtr ≠ 0#64) (hal : strPtr.toNat % 8 = 0) (hbnd : strPtr.toNat + 24 ≤ 2 ^ 64) :
    ptsToU64 strPtr .full 0#64 ∗
    ptsToU64 (strPtr + 8#64) .full 1#64 ∗
    ptsToU64 (strPtr + 16#64) .full 0#64 ⊢
      RustStringAtPtr block strPtr 0 1#64 [] maxReq := by
  have hutf8 : Pure.ValidUtf8 [] := ⟨[], rfl⟩
  refine pure_sepConj_intro_left hutf8 ?_
  unfold RustVecU8AtPtr RustVecAtPtr RustVecBufOwn
  dsimp only [List.length_nil]
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, rfl⟩ ?_
  have hbuf : emp ⊢
      ⌜0 ≤ 1 * 0 ∧ 1 * 0 ≤ maxReq ∧ (1#64 : BitVec 64) ≠ 0#64 ∧
        (1#64 : BitVec 64).toNat < 2 ^ 63 ∧
        (0 < 0 → (1#64 : BitVec 64).toNat % 16 = 0 ∧
          (1#64 : BitVec 64).toNat + 1 * 0 ≤ USER_VA_LIMIT ∧
          (1#64 : BitVec 64).toNat + 1 * 0 ≤ 2 ^ 64)⌝ ∗
      (if 0 < 0 then
        ptsTo 1#64 .full [] ∗
          ptsToUninit (1#64 + BitVec.ofNat 64 0) (1 * 0 - 0) ∗ block 1#64 (1 * 0)
       else ⌜([] : List (BitVec 8)) = []⌝) := by
    refine pure_sepConj_intro_left
      ⟨Nat.le_refl _, Nat.zero_le _, by decide, by decide, fun h => absurd h (Nat.lt_irrefl 0)⟩ ?_
    simp only [Nat.lt_irrefl, ↓reduceIte]
    sep_frame
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hbuf)))
  exact Entails.of_eq (by sep_perm)

/-! ## 2. `RustCowStrAt` (`alloc::borrow::Cow<'a, str>`) -/

/-- Niche-encoded separation-logic representation of `alloc::borrow::Cow<'a, str>` at `cowPtr`
    (`24` B) in `rustc 1.98.1` (`aarch64-unknown-linux-musl`):
    - `isOwned = false` (`Cow::Borrowed`): `[cowPtr] = -1#64` (`0xffffffffffffffff#64`),
      `[cowPtr + 8] = slicePtr` (non-null, `1#64` when empty), `[cowPtr + 16] = bs.length`;
      the borrowed bytes remain at `slicePtr` under caller-chosen fraction `dq`.
    - `isOwned = true` (`Cow::Owned`): literally a `RustStringAtPtr` (`cap < 2^63`, owning heap
      buffer when `cap > 0`). -/
@[expose] def RustCowStrAt (block : BitVec 64 → Nat → SepProp)
    (cowPtr : BitVec 64) (isOwned : Bool)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (dq : Dfrac := .full)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  if isOwned then
    ⌜cap < 2 ^ 63⌝ ∗ RustStringAtPtr block cowPtr cap ptr bs maxReq
  else
    ⌜Pure.ValidUtf8 bs ∧
      cowPtr ≠ 0#64 ∧ cowPtr.toNat % 8 = 0 ∧ cowPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
    ptsToU64 cowPtr .full 0xffffffffffffffff#64 ∗
    ptsToU64 (cowPtr + 8#64) .full ptr ∗
    ptsToU64 (cowPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo ptr dq bs

end VerifiedLibraries.RustStd

end
