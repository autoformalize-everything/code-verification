/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.RustReprCore
public import ProofLib.Logic
public import ProofLib.Core.ObjUnit
public import ProofLib.Specs.Allocator
public import ProofLib.ABI.Sret
public import ProofLib.ABI.RodataReloc
public import ProofLib.Sep.Tactics
public import ProofLib.SymExec.Stepper
import ProofLib.IPM.Arm64
public meta import Lean
public meta import ProofLib.Core.ObjUnit
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.SymExec.Stepper

/-!
# Rust ABI Layouts, Niche Representations, Drop Framing, & `.rodata` Jump Tables (`ProofLib.ABI.RustRepr`)

- **Layer / Role**: Untrusted Rust ABI & control-flow proof infrastructure (`ProofLib.ABI`, zero `Iris` imports).
- **Purpose**: AArch64 `SepProp` specializations of the ISA-neutral Rust ABI representations and
  niche lemmas in `ProofLib.ABI.RustReprCore`, together with AAPCS64 V1 `sret`/`drop_in_place`
  `AbiSpec` contracts and PC-relative `.rodata` jump-table `Instr.br` dispatch automation:
  1. **Slices (`&[u8]` / `&mut [u8]`)**: `RustSliceOwn` and 16-byte `[ptr, len]` `RustSliceAt`.
  2. **Owned `Vec<u8>` & `String` (`24`-byte `[cap, ptr, len]`)**: `RustVecBufOwn`, `RustVecOwn`,
     `RustVecAtPtr`, `RustVecAt`, `RustVecAnyCapAt`, `RustStringBufOwn`, `RustStringOwn`, and `RustStringAt`.
  3. **Niche `Option<T>`**: `NicheNoneSlotAt`, `NicheOptionOwn`, `NicheOptionTagAt`,
     `NicheOptionPtrAt`, `NicheOptionVecPtrAt`, and `NicheOptionVecCapMaxAt`.
  4. **Cascading Signed-Tag `Result<T, E>`**: `NicheTagEntry`, `NicheResultAt`, `NicheResultRest`,
     and `NicheResultReg`.
  5. **`SretSlotOwn` (`SretOwn`) & AAPCS64 `drop_in_place` Contracts**: `sretSlotSpec`,
     `dropInPlaceSpec`, `drop_noop_spec`, `drop_noop_ret_ok`, and `drop_option_vec_spec`.
  6. **PC-Relative `.rodata` Jump Tables**: `checkJumpTableTargets`, `step_br_table_in_ctx`,
     `case_br_table`, and `sym_br_table`.
-/

set_option autoImplicit false

public section

/-- Alias `readXReg` for `MachineRegs.readReg64` (`X0..X30`, `SP`, or `XZR`) used in `Instr.br` specs. -/
abbrev AtomSep.MachineRegs.readXReg (rb : AtomSep.MachineRegs) (rn : Arm64.Reg) : BitVec 64 :=
  rb.readReg64 rn

namespace AtomSep.ABI.Rust

open Arm64
open Arm64.Obj
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 0. Canonical User-Pointer Arithmetic Specializations -/

/-- Canonical user virtual addresses (`≤ USER_VA_LIMIT = 2 ^ 48`) strictly precede `2 ^ 63`. -/
theorem user_va_lt_two_pow_63 {ptr : BitVec 64} {n : Nat}
    (hva : ptr.toNat + n ≤ USER_VA_LIMIT) :
    ptr.toNat < 2 ^ 63 :=
  va_lt_two_pow_63 (by decide) hva

/-- Any buffer length or capacity fitting within `USER_VA_LIMIT` strictly precedes `2 ^ 63`. -/
theorem len_of_user_va_lt_two_pow_63 {ptr : BitVec 64} {n : Nat}
    (hva : ptr.toNat + n ≤ USER_VA_LIMIT) :
    n < 2 ^ 63 :=
  len_of_va_lt_two_pow_63 (by decide) hva

/-! ## 1. `RustSliceOwn` & `RustSliceAt` (`&[u8]` / `&mut [u8]`) -/

/-- In-register Rust byte-slice ownership (`&[u8]` for `dq = .discarded` / `.own q`,
    `&mut [u8]` for `dq = .full`) over fat-pointer pair `(ptr, len)`:
    `ptr` is non-null (`ptr ≠ 0#64`), `[ptr, ptr + bs.length)` fits in user VA
    (`ptr.toNat + bs.length ≤ USER_VA_LIMIT`), `bs.length = len.toNat`, and `ptsTo ptr dq bs`. -/
@[expose] def RustSliceOwn (dq : Dfrac) (ptr len : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ USER_VA_LIMIT ∧ bs.length = len.toNat⌝ ∗
  ptsTo ptr dq bs

/-- In-memory 16-byte `[ptr, len]` Rust byte-slice fat-pointer slot at `slotAddr`. -/
@[expose] def RustSliceAt (dq : Dfrac) (slotAddr : BitVec 64) (bs : List (BitVec 8))
    (slotDq : Dfrac := .full) : SepProp :=
  ∃ₛ ptr,
    ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)) ∗
    RustSliceOwn dq ptr (BitVec.ofNat 64 bs.length) bs

instance instSepPersistentRustSliceOwnDiscarded (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (RustSliceOwn .discarded ptr len bs) :=
  rustSliceOwnG_discarded_pers ptr len bs

instance instSepPersistentRustSliceAtDiscarded (slotAddr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (RustSliceAt .discarded slotAddr bs .discarded) :=
  rustSliceAtG_discarded_pers slotAddr bs

/-- `SepNoStop` instance for `RustSliceOwn`. -/
instance instSepNoStopRustSliceOwn (dq : Dfrac) (ptr len : BitVec 64) (bs : List (BitVec 8)) :
    SepNoStop (RustSliceOwn dq ptr len bs) := by
  unfold RustSliceOwn
  infer_instance

/-- `SepNoStop` instance for `RustSliceAt`. -/
instance instSepNoStopRustSliceAt (dq : Dfrac) (slotAddr : BitVec 64) (bs : List (BitVec 8))
    (slotDq : Dfrac) :
    SepNoStop (RustSliceAt dq slotAddr bs slotDq) := by
  unfold RustSliceAt
  infer_instance

theorem RustSliceOwn.pure_facts {dq : Dfrac} {ptr len : BitVec 64} {bs : List (BitVec 8)} :
    RustSliceOwn dq ptr len bs ⊢
      ⌜ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat + bs.length ≤ USER_VA_LIMIT ∧
        ptr.toNat < 2 ^ 63 ∧ bs.length = len.toNat ∧
        (0#64).slt ptr = true ∧ ptr.sle 0#64 = false⌝ :=
  RustSliceOwnG.pure_facts (by decide)

/-- Empty slice at any canonical non-null pointer (`e.g. ptr = 1#64` for `&[][..]`). -/
theorem RustSliceOwn.empty_intro {ptr : BitVec 64} (dq : Dfrac)
    (hne : ptr ≠ 0#64) (hva : ptr.toNat ≤ USER_VA_LIMIT) :
    emp ⊢ RustSliceOwn dq ptr 0#64 [] :=
  RustSliceOwnG.empty_intro dq hne hva

@[simp]
theorem RustSliceOwn.dangling_one_eq (dq : Dfrac) :
    RustSliceOwn dq 1#64 0#64 [] = emp :=
  RustSliceOwnG.dangling_one_eq dq (by decide)

/-- Split `RustSliceOwn` at byte index `k ≤ bs.length` (`split_at` / subslice prefix + suffix). -/
theorem RustSliceOwn.split {dq : Dfrac} {ptr len : BitVec 64} {bs : List (BitVec 8)}
    (k : Nat) (hk : k ≤ bs.length) :
    RustSliceOwn dq ptr len bs ⊢
      (RustSliceOwn dq ptr (BitVec.ofNat 64 k) (bs.take k) ∗
        RustSliceOwn dq (ptr + BitVec.ofNat 64 k) (BitVec.ofNat 64 (bs.length - k)) (bs.drop k)) :=
  RustSliceOwnG.split k hk

/-- Join two adjacent `RustSliceOwn` halves back into a single contiguous slice. -/
theorem RustSliceOwn.join {dq : Dfrac} {ptr len1 len2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} :
    (RustSliceOwn dq ptr len1 bs1 ∗ RustSliceOwn dq (ptr + len1) len2 bs2) ⊢
      RustSliceOwn dq ptr (len1 + len2) (bs1 ++ bs2) :=
  RustSliceOwnG.join

/-- Extract an arbitrary read-only subslice `&bs[off .. off + subLen]` from a `.discarded` `RustSliceOwn`. -/
theorem RustSliceOwn.subslice_discarded {ptr len : BitVec 64} {bs : List (BitVec 8)}
    (off subLen : Nat) (hsub : off + subLen ≤ bs.length) :
    RustSliceOwn .discarded ptr len bs ⊢
      RustSliceOwn .discarded (ptr + BitVec.ofNat 64 off) (BitVec.ofNat 64 subLen)
        ((bs.drop off).take subLen) :=
  RustSliceOwnG.subslice_discarded off subLen hsub

theorem RustSliceAt.intro {dq slotDq : Dfrac} {slotAddr ptr : BitVec 64} {bs : List (BitVec 8)} :
    (ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)) ∗
      RustSliceOwn dq ptr (BitVec.ofNat 64 bs.length) bs) ⊢
      RustSliceAt dq slotAddr bs slotDq :=
  RustSliceAtG.intro

theorem RustSliceAt.elim {dq slotDq : Dfrac} {slotAddr : BitVec 64} {bs : List (BitVec 8)}
    {Q : SepProp}
    (h : ∀ ptr,
      (ptsTo slotAddr slotDq (rustFatPtrBytes ptr (BitVec.ofNat 64 bs.length)) ∗
        RustSliceOwn dq ptr (BitVec.ofNat 64 bs.length) bs) ⊢ Q) :
    RustSliceAt dq slotAddr bs slotDq ⊢ Q :=
  RustSliceAtG.elim h

/-! ## 2. `RustVecOwn` & `RustStringOwn` (`24`-Byte `[cap, ptr, len]` Layout) -/

/-- Heap-buffer ownership for a Rust `Vec<u8>` with capacity `cap`, pointer `ptr`, and logical
    bytes `bs`, parameterized over allocator deallocation token `block : BitVec 64 → Nat → SepProp`. -/
@[expose] def RustVecBufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then
    ⌜bs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝
  else
    ⌜bs.length ≤ cap ∧ 0 < ptr.toNat ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧
      ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
    block ptr cap

/-- Register-level `Vec<u8>` ownership `(capWord, ptr, lenWord)`. -/
@[expose] def RustVecOwn (block : BitVec 64 → Nat → SepProp)
    (capWord ptr lenWord : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ⌜capWord = BitVec.ofNat 64 cap ∧ lenWord = BitVec.ofNat 64 bs.length⌝ ∗
  RustVecBufOwn block cap ptr bs

/-- In-memory `24`-byte `[cap, ptr, len]` `Vec<u8>` at `slotAddr` with exposed `ptr`. -/
@[expose] def RustVecAtPtr (block : BitVec 64 → Nat → SepProp) (slotAddr : BitVec 64)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo slotAddr .full (rustVecBytes cap ptr bs.length) ∗
  RustVecBufOwn block cap ptr bs

/-- In-memory `24`-byte `[cap, ptr, len]` `Vec<u8>` at `slotAddr`. -/
@[expose] def RustVecAt (block : BitVec 64 → Nat → SepProp) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ∃ₛ ptr, RustVecAtPtr block slotAddr cap ptr bs

/-- Existential-capacity `Vec<u8>` at `slotAddr` when callers only track the logical byte list `bs`. -/
@[expose] def RustVecAnyCapAt (block : BitVec 64 → Nat → SepProp) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ cap, RustVecAt block slotAddr bs cap

@[simp]
theorem RustVecBufOwn.zero_eq (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecBufOwn block 0 ptr bs = ⌜bs = [] ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63⌝ := rfl

theorem RustVecBufOwn.pos_eq {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} (hpos : 0 < cap) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    RustVecBufOwn block cap ptr bs =
      (⌜bs.length ≤ cap ∧ 0 < ptr.toNat ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧
        ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63⌝ ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      block ptr cap) :=
  RustVecBufOwnG.pos_eq hpos ptr bs

/-- `Vec::new()` empty dangling buffer (`cap = 0`, `ptr = 1#64`, `bs = []`). -/
theorem RustVecBufOwn.new_dangling (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ RustVecBufOwn block 0 1#64 [] :=
  RustVecBufOwnG.new_dangling block

/-- Construct `RustVecBufOwn` for a freshly allocated buffer (`0 < cap`, `bs = []`) from
    `ptsToUninit ptr cap ∗ block ptr cap`, automatically deriving `ptr.toNat < 2 ^ 63` and `cap < 2 ^ 63`
    from `ptr.toNat + cap ≤ USER_VA_LIMIT`. -/
theorem RustVecBufOwn.of_alloc (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64}
    (hcap : 0 < cap) (hne : ptr ≠ 0#64) (hva : ptr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsToUninit ptr cap ∗ block ptr cap) ⊢ RustVecBufOwn block cap ptr [] :=
  RustVecBufOwnG.of_alloc block (by decide) hcap hne hva

/-- Extract all signed pointer and capacity niche invariants directly from `RustVecBufOwn`,
    regardless of whether `cap = 0` or `0 < cap`. -/
theorem RustVecBufOwn.pure_facts {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    RustVecBufOwn block cap ptr bs ⊢
      ⌜bs.length ≤ cap ∧ ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧
        cap < 2 ^ 63 ∧ (0#64).slt ptr = true ∧ ptr.sle 0#64 = false ∧
        ptr.slt 1#64 = false ∧ BitVec.ofNat 64 cap ≠ 0xffff_ffff_ffff_ffff#64⌝ :=
  RustVecBufOwnG.pure_facts

/-- Reclaim a live `RustVecBufOwn` with `0 < cap` back into `ptsToUninit ptr cap ∗ block ptr cap`
    via basic update `|==>` prior to calling `__rust_dealloc` / `free`. -/
theorem RustVecBufOwn.reclaim_uninit {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} (hcap : 0 < cap) :
    RustVecBufOwn block cap ptr bs ⊢
      |==> (⌜ptr ≠ 0#64 ∧ 0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧ cap < 2 ^ 63⌝ ∗
        ptsToUninit ptr cap ∗ block ptr cap) :=
  RustVecBufOwnG.reclaim_uninit hcap

/-- Borrow `&mut [u8]` (`RustSliceOwn .full`) from `RustVecBufOwn` with a magic wand restoring
    `RustVecBufOwn` after in-place mutation of `bs'` (`bs'.length = bs.length`). -/
theorem RustVecBufOwn.borrow_slice_mut {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hva0 : cap = 0 → ptr.toNat ≤ USER_VA_LIMIT) :
    RustVecBufOwn block cap ptr bs ⊢
      (RustSliceOwn .full ptr (BitVec.ofNat 64 bs.length) bs ∗
        ∀ₛ bs',
          (⌜bs'.length = bs.length⌝ ∗ RustSliceOwn .full ptr (BitVec.ofNat 64 bs.length) bs') -∗
            RustVecBufOwn block cap ptr bs') :=
  RustVecBufOwnG.borrow_slice_mut hva0

/-- Generic byte-invariant refinement of `RustVecBufOwn` (e.g. UTF-8, ASCII, fixed header). -/
@[expose] def RustRefinedVecBufOwn (inv : List (BitVec 8) → Prop)
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  ⌜inv bs⌝ ∗ RustVecBufOwn block cap ptr bs

/-- Generic byte-invariant refinement of `RustVecAt`. -/
@[expose] def RustRefinedVecAt (inv : List (BitVec 8) → Prop)
    (block : BitVec 64 → Nat → SepProp) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ⌜inv bs⌝ ∗ RustVecAt block slotAddr bs cap

/-- Heap-buffer ownership for a Rust `String` (`Vec<u8>` + `IsValidUtf8Bytes bs`). -/
@[expose] def RustStringBufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) : SepProp :=
  RustRefinedVecBufOwn IsValidUtf8Bytes block cap ptr bs

/-- Register-level `String` ownership `(capWord, ptr, lenWord)`. -/
@[expose] def RustStringOwn (block : BitVec 64 → Nat → SepProp)
    (capWord ptr lenWord : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ⌜IsValidUtf8Bytes bs⌝ ∗ RustVecOwn block capWord ptr lenWord bs cap

/-- In-memory `24`-byte `[cap, ptr, len]` `String` at `slotAddr`. -/
@[expose] def RustStringAt (block : BitVec 64 → Nat → SepProp) (slotAddr : BitVec 64)
    (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  RustRefinedVecAt IsValidUtf8Bytes block slotAddr bs cap

theorem RustStringBufOwn.to_vec {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} :
    RustStringBufOwn block cap ptr bs ⊢ RustVecBufOwn block cap ptr bs :=
  RustStringBufOwnG.to_vec

theorem RustStringAt.to_vec {block : BitVec 64 → Nat → SepProp}
    {slotAddr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    RustStringAt block slotAddr bs cap ⊢ RustVecAt block slotAddr bs cap :=
  RustStringAtG.to_vec

theorem RustStringBufOwn.new_dangling (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ RustStringBufOwn block 0 1#64 [] :=
  RustStringBufOwnG.new_dangling block

/-! ## 3. `NicheOptionOwn`, `NicheOptionPtrAt`, `NicheOptionVecPtrAt`, & `NicheOptionVecCapMaxAt` -/

/-- `totalSize`-byte slot holding a 64-bit `noneTag` discriminant at `slotAddr + nicheOff` and
    uninitialized padding on `[0, nicheOff)` and `[nicheOff + 8, totalSize)`. -/
@[expose] def NicheNoneSlotAt (totalSize nicheOff : Nat) (noneTag : BitVec 64)
    (slotAddr : BitVec 64) : SepProp :=
  ⌜nicheOff + 8 ≤ totalSize⌝ ∗
  ptsToUninit slotAddr nicheOff ∗
  ptsTo (slotAddr + BitVec.ofNat 64 nicheOff) .full (Arm64.leBytes64 noneTag) ∗
  ptsToUninit (slotAddr + BitVec.ofNat 64 (nicheOff + 8)) (totalSize - (nicheOff + 8))

/-- Reclaim a `NicheNoneSlotAt` back into a contiguous `ptsToUninit slotAddr totalSize`. -/
theorem NicheNoneSlotAt.reclaim_uninit {totalSize nicheOff : Nat} {noneTag : BitVec 64}
    {slotAddr : BitVec 64} (htotal : totalSize ≤ 2 ^ 64) :
    NicheNoneSlotAt totalSize nicheOff noneTag slotAddr ⊢
      |==> ptsToUninit slotAddr totalSize :=
  NicheNoneSlotAtG.reclaim_uninit htotal

/-- In-register single-word `Option<T>` using `0#64` for `None` and `0 < regVal.toNat < 2 ^ 63`
    for `Some x` (supporting both unsigned `cbz` and signed `cmp regVal, #0; b.le` niche checks). -/
@[expose] def NicheOptionOwn {α : Type} (regVal : BitVec 64)
    (someRep : BitVec 64 → α → SepProp) : Option α → SepProp
  | none => ⌜regVal = 0#64⌝
  | some x => ⌜0 < regVal.toNat ∧ regVal.toNat < 2 ^ 63⌝ ∗ someRep regVal x

theorem NicheOptionOwn.is_none_of_sle_zero {α : Type} {regVal : BitVec 64}
    {someRep : BitVec 64 → α → SepProp} {opt : Option α}
    (hsle : regVal.sle 0#64 = true) :
    NicheOptionOwn regVal someRep opt ⊢ ⌜opt = none ∧ regVal = 0#64⌝ :=
  NicheOptionOwnG.is_none_of_sle_zero hsle

theorem NicheOptionOwn.is_some_of_sgt_zero {α : Type} {regVal : BitVec 64}
    {someRep : BitVec 64 → α → SepProp} {opt : Option α}
    (hsgt : (0#64).slt regVal = true) :
    NicheOptionOwn regVal someRep opt ⊢ ∃ₛ x, ⌜opt = some x⌝ ∗ someRep regVal x :=
  NicheOptionOwnG.is_some_of_sgt_zero hsgt

/-- Generic in-memory 64-bit niche `Option<T>` at `slotAddr` with `noneTag` at `slotAddr + nicheOff`. -/
@[expose] def NicheOptionTagAt {α : Type} (totalSize nicheOff : Nat) (noneTag : BitVec 64)
    (someRep : BitVec 64 → α → SepProp)
    (slotAddr : BitVec 64) : Option α → SepProp
  | none => NicheNoneSlotAt totalSize nicheOff noneTag slotAddr
  | some x => someRep slotAddr x

/-- In-memory `Option<T>` using non-null pointer niche (`0#64` for `None` at `slotAddr + nicheOff`). -/
@[expose] def NicheOptionPtrAt {α : Type} (totalSize nicheOff : Nat)
    (someRep : BitVec 64 → α → SepProp)
    (slotAddr : BitVec 64) (opt : Option α) : SepProp :=
  NicheOptionTagAt totalSize nicheOff 0#64 someRep slotAddr opt

@[simp]
theorem NicheOptionPtrAt_none {α : Type} (totalSize nicheOff : Nat)
    (someRep : BitVec 64 → α → SepProp) (slotAddr : BitVec 64) :
    NicheOptionPtrAt totalSize nicheOff someRep slotAddr none =
      NicheNoneSlotAt totalSize nicheOff 0#64 slotAddr := rfl

@[simp]
theorem NicheOptionPtrAt_some {α : Type} (totalSize nicheOff : Nat)
    (someRep : BitVec 64 → α → SepProp) (slotAddr : BitVec 64) (x : α) :
    NicheOptionPtrAt totalSize nicheOff someRep slotAddr (some x) =
      someRep slotAddr x := rfl

/-- Split `ptsTo slotAddr .full (rustVecBytes cap ptr len)` into its three 8-byte fields
    `[cap @ +0, ptr @ +8, len @ +16]`. -/
theorem ptsTo_rustVecBytes_split (slotAddr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    ptsTo slotAddr .full (rustVecBytes cap ptr len) =
      (ptsTo slotAddr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptr) ∗
        ptsTo (slotAddr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 len))) :=
  ptsTo_rustVecBytes_splitG slotAddr cap ptr len

/-- Reclaim a `24`-byte `RustVecAtPtr` struct slot (after its heap buffer has been freed or when
    `cap = 0`) into `ptsToUninit slotAddr 24`. -/
theorem rustVecSlot_reclaim_uninit (slotAddr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    ptsTo slotAddr .full (rustVecBytes cap ptr len) ⊢ |==> ptsToUninit slotAddr 24 :=
  rustVecSlot_reclaim_uninitG slotAddr cap ptr len

/-- `Option<Vec<u8>>` (`24` bytes) using `ptr == 0#64` at offset `+8` for `None`. -/
@[expose] def NicheOptionVecPtrAt (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (opt : Option (List (BitVec 8))) : SepProp :=
  NicheOptionPtrAt 24 8 (RustVecAnyCapAt block) slotAddr opt

/-- Remainder of `NicheOptionVecPtrAt` after focusing the 8-byte `ptrWord` at `slotAddr + 8#64`. -/
@[expose] def NicheOptionVecPtrRest (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (opt : Option (List (BitVec 8))) (ptrWord : BitVec 64) : SepProp :=
  match opt with
  | none =>
    ⌜ptrWord = 0#64⌝ ∗
    ptsToUninit slotAddr 8 ∗
    ptsToUninit (slotAddr + 16#64) 8
  | some bs =>
    ∃ₛ cap,
      ptsTo slotAddr .full (Arm64.leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (slotAddr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      RustVecBufOwn block cap ptrWord bs

/-- Unified extraction of the 64-bit `ptrWord` at `slotAddr + 8#64` from `NicheOptionVecPtrAt`
    prior to branching on `opt`. -/
theorem NicheOptionVecPtrAt.extract_ptr_word {block : BitVec 64 → Nat → SepProp}
    {slotAddr : BitVec 64} {opt : Option (List (BitVec 8))} :
    NicheOptionVecPtrAt block slotAddr opt ⊢
      ∃ₛ ptrWord,
        ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptrWord) ∗
        NicheOptionVecPtrRest block slotAddr opt ptrWord :=
  NicheOptionVecPtrAtG.extract_ptr_word

/-- **Signed `cmp ptr, #0; b.le none_branch` discrimination (`None` branch)**:
    when `ptrWord.sle 0#64 = true`, `opt` MUST be `none`, reassembling `NicheNoneSlotAt 24 8 0#64 slotAddr`. -/
theorem NicheOptionVecPtrAt.is_none_of_sle_zero {block : BitVec 64 → Nat → SepProp}
    {slotAddr ptrWord : BitVec 64} {opt : Option (List (BitVec 8))}
    (hsle : ptrWord.sle 0#64 = true) :
    (ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptrWord) ∗
      NicheOptionVecPtrRest block slotAddr opt ptrWord) ⊢
      (⌜opt = none ∧ ptrWord = 0#64⌝ ∗ NicheNoneSlotAt 24 8 0#64 slotAddr) :=
  NicheOptionVecPtrAtG.is_none_of_sle_zero hsle

/-- **Signed `cmp ptr, #0; b.le none_branch` fallthrough (`Some` branch)**:
    when `ptrWord.sle 0#64 = false` (equivalently `(0#64).slt ptrWord = true`), `opt` MUST be `some bs`,
    reassembling `RustVecAtPtr block slotAddr cap ptrWord bs`. -/
theorem NicheOptionVecPtrAt.is_some_of_sle_zero_false {block : BitVec 64 → Nat → SepProp}
    {slotAddr ptrWord : BitVec 64} {opt : Option (List (BitVec 8))}
    (hnsle : ptrWord.sle 0#64 = false) :
    (ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptrWord) ∗
      NicheOptionVecPtrRest block slotAddr opt ptrWord) ⊢
      ∃ₛ bs cap, ⌜opt = some bs⌝ ∗ RustVecAtPtr block slotAddr cap ptrWord bs :=
  NicheOptionVecPtrAtG.is_some_of_sle_zero_false hnsle

theorem NicheOptionVecPtrAt.is_some_of_sgt_zero {block : BitVec 64 → Nat → SepProp}
    {slotAddr ptrWord : BitVec 64} {opt : Option (List (BitVec 8))}
    (hsgt : (0#64).slt ptrWord = true) :
    (ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptrWord) ∗
      NicheOptionVecPtrRest block slotAddr opt ptrWord) ⊢
      ∃ₛ bs cap, ⌜opt = some bs⌝ ∗ RustVecAtPtr block slotAddr cap ptrWord bs :=
  NicheOptionVecPtrAtG.is_some_of_sgt_zero hsgt

/-- `Option<Vec<u8>>` (`24` bytes) using `cap == 0xffff_ffff_ffff_ffff#64` (`usize::MAX`) at
    offset `+0` for `None`. -/
@[expose] def NicheOptionVecCapMaxAt (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (opt : Option (List (BitVec 8))) : SepProp :=
  NicheOptionTagAt 24 0 0xffff_ffff_ffff_ffff#64 (RustVecAnyCapAt block) slotAddr opt

/-- Remainder of `NicheOptionVecCapMaxAt` after focusing the 8-byte `capWord` at `slotAddr`. -/
@[expose] def NicheOptionVecCapMaxRest (block : BitVec 64 → Nat → SepProp)
    (slotAddr : BitVec 64) (opt : Option (List (BitVec 8))) (capWord : BitVec 64) : SepProp :=
  match opt with
  | none =>
    ⌜capWord = 0xffff_ffff_ffff_ffff#64⌝ ∗
    ptsToUninit (slotAddr + 8#64) 16
  | some bs =>
    ∃ₛ cap ptr,
      ⌜capWord = BitVec.ofNat 64 cap⌝ ∗
      ptsTo (slotAddr + 8#64) .full (Arm64.leBytes64 ptr) ∗
      ptsTo (slotAddr + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      RustVecBufOwn block cap ptr bs

/-- Unified extraction of `capWord` at `slotAddr` from `NicheOptionVecCapMaxAt`. -/
theorem NicheOptionVecCapMaxAt.extract_cap_word {block : BitVec 64 → Nat → SepProp}
    {slotAddr : BitVec 64} {opt : Option (List (BitVec 8))} :
    NicheOptionVecCapMaxAt block slotAddr opt ⊢
      ∃ₛ capWord,
        ptsTo slotAddr .full (Arm64.leBytes64 capWord) ∗
        NicheOptionVecCapMaxRest block slotAddr opt capWord :=
  NicheOptionVecCapMaxAtG.extract_cap_word

/-- **`cmn cap, #1; b.eq none_branch` discrimination (`None` branch)**:
    when `(capWord + 1#64) == 0#64` holds, `opt` MUST be `none`. -/
theorem NicheOptionVecCapMaxAt.is_none_of_cmn_one_eq {block : BitVec 64 → Nat → SepProp}
    {slotAddr capWord : BitVec 64} {opt : Option (List (BitVec 8))}
    (hcmn : ((capWord + 1#64) == 0#64) = true) :
    (ptsTo slotAddr .full (Arm64.leBytes64 capWord) ∗
      NicheOptionVecCapMaxRest block slotAddr opt capWord) ⊢
      (⌜opt = none ∧ capWord = 0xffff_ffff_ffff_ffff#64⌝ ∗
        NicheNoneSlotAt 24 0 0xffff_ffff_ffff_ffff#64 slotAddr) :=
  NicheOptionVecCapMaxAtG.is_none_of_cmn_one_eq hcmn

/-- **`cmn cap, #1; b.eq none_branch` fallthrough (`Some` branch)**:
    when `((capWord + 1#64) == 0#64) = false`, `opt` MUST be `some bs`. -/
theorem NicheOptionVecCapMaxAt.is_some_of_cmn_one_ne {block : BitVec 64 → Nat → SepProp}
    {slotAddr capWord : BitVec 64} {opt : Option (List (BitVec 8))}
    (hncmn : ((capWord + 1#64) == 0#64) = false) :
    (ptsTo slotAddr .full (Arm64.leBytes64 capWord) ∗
      NicheOptionVecCapMaxRest block slotAddr opt capWord) ⊢
      ∃ₛ bs cap ptr,
        ⌜opt = some bs ∧ capWord = BitVec.ofNat 64 cap⌝ ∗
        RustVecAtPtr block slotAddr cap ptr bs :=
  NicheOptionVecCapMaxAtG.is_some_of_cmn_one_ne hncmn

/-! ## 4. Table-Driven Cascading Signed-Tag `NicheResultAt` & `NicheResultReg` -/

/-- Table entry `(errVal, nicheTagVal, payloadAtSlot)` for `NicheResultAt` / `NicheResultReg`. -/
abbrev NicheTagEntry (E : Type) : Type :=
  NicheTagEntryG SepProp E

/-- Uninitialized padding around an 8-byte discriminant at `tagOff` inside a `totalSize`-byte slot. -/
@[expose] def uninitAroundTag (totalSize tagOff : Nat) (slotAddr : BitVec 64) : SepProp :=
  ptsToUninit slotAddr tagOff ∗
  ptsToUninit (slotAddr + BitVec.ofNat 64 (tagOff + 8)) (totalSize - (tagOff + 8))

/-- Unit (payload-free) error variant entry storing `tagVal` at `slotAddr + tagOff` with
    uninitialized padding on the remaining bytes of `totalSize`. -/
@[expose] def nicheErrUnit {E : Type} (totalSize tagOff : Nat) (e : E) (tagVal : BitVec 64) :
    NicheTagEntry E :=
  (e, tagVal, uninitAroundTag totalSize tagOff)

/-- Reclaim a `ptsTo (slotAddr + tagOff) .full (leBytes64 tag) ∗ uninitAroundTag totalSize tagOff slotAddr`
    error slot back into `ptsToUninit slotAddr totalSize`. -/
theorem uninitAroundTag_reclaim_uninit {totalSize tagOff : Nat} {tag slotAddr : BitVec 64}
    (hbnd : tagOff + 8 ≤ totalSize) (htotal : totalSize ≤ 2 ^ 64) :
    (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗
      uninitAroundTag totalSize tagOff slotAddr) ⊢
      |==> ptsToUninit slotAddr totalSize :=
  uninitAroundTagG_reclaim_uninit hbnd htotal

/-- Table-driven niche `Result<T, E>` in a `totalSize`-byte slot at `slotAddr` with 64-bit
    discriminant/niche at `slotAddr + tagOff`. -/
@[expose] def NicheResultAt {E T : Type} (totalSize tagOff : Nat)
    (okRep : BitVec 64 → T → SepProp)
    (errEntries : List (NicheTagEntry E))
    (slotAddr : BitVec 64) : Except E T → SepProp
  | .ok v =>
    ∃ₛ tag rest,
      ⌜tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
        tag ∉ errEntries.map (·.2.1)⌝ ∗
      ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗
      rest ∗
      ((ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗ rest) -∗
        okRep slotAddr v)
  | .error e =>
    ∃ₛ (idx : Fin errEntries.length),
      let entry := errEntries[idx]
      ⌜tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧ entry.1 = e⌝ ∗
      ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 entry.2.1) ∗
      entry.2.2 slotAddr

/-- Remainder of `NicheResultAt` after focusing the 64-bit `tag` word at `slotAddr + tagOff`. -/
@[expose] def NicheResultRest {E T : Type} (totalSize tagOff : Nat)
    (okRep : BitVec 64 → T → SepProp)
    (errEntries : List (NicheTagEntry E))
    (slotAddr : BitVec 64) (res : Except E T) (tag : BitVec 64) : SepProp :=
  match res with
  | .ok v =>
    ∃ₛ rest,
      ⌜tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
        tag ∉ errEntries.map (·.2.1)⌝ ∗
      rest ∗
      ((ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗ rest) -∗
        okRep slotAddr v)
  | .error e =>
    ∃ₛ (idx : Fin errEntries.length),
      let entry := errEntries[idx]
      ⌜tagOff + 8 ≤ totalSize ∧ (errEntries.map (·.2.1)).Nodup ∧
        entry.1 = e ∧ entry.2.1 = tag⌝ ∗
      entry.2.2 slotAddr

/-- Construct `NicheResultAt ... (.ok v)` from a decomposition of `okRep slotAddr v` exposing
    its 64-bit word `tag` at `slotAddr + tagOff` avoiding all error tags. -/
theorem NicheResultAt.intro_ok {E T : Type} {totalSize tagOff : Nat}
    {okRep : BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr tag : BitVec 64} {rest : SepProp} {v : T}
    (hbnd : tagOff + 8 ≤ totalSize)
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (havoid : tag ∉ errEntries.map (·.2.1))
    (hpack : (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗ rest) ⊢
      okRep slotAddr v) :
    (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗ rest) ⊢
      NicheResultAt totalSize tagOff okRep errEntries slotAddr (.ok v) :=
  NicheResultAtG.intro_ok hbnd hnodup havoid hpack

/-- Specialized `NicheResultAt.intro_ok` for `Result<Vec<u8>, E>` (`totalSize = 24`, `tagOff = 8`),
    automatically proving `ptr ∉ errTags` whenever all error tags are `0#64` or negative (`msb = true`). -/
theorem NicheResultAt.intro_ok_vec_ptr {E : Type}
    {block : BitVec 64 → Nat → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (herrs_nonpos : ∀ t ∈ errEntries.map (·.2.1), t = 0#64 ∨ t.msb = true) :
    RustVecAt block slotAddr bs cap ⊢
      NicheResultAt 24 8 (RustVecAnyCapAt block) errEntries slotAddr (.ok bs) :=
  NicheResultAtG.intro_ok_vec_ptr hnodup herrs_nonpos

/-- Construct `NicheResultAt ... (.error e)` from entry `idx` in `errEntries`. -/
theorem NicheResultAt.intro_err {E T : Type} {totalSize tagOff : Nat}
    {okRep : BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr : BitVec 64} (idx : Fin errEntries.length)
    (hbnd : tagOff + 8 ≤ totalSize)
    (hnodup : (errEntries.map (·.2.1)).Nodup) :
    (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 errEntries[idx].2.1) ∗
      errEntries[idx].2.2 slotAddr) ⊢
      NicheResultAt totalSize tagOff okRep errEntries slotAddr (.error errEntries[idx].1) :=
  NicheResultAtG.intro_err (okRep := okRep) idx hbnd hnodup

/-- Extract the 64-bit discriminant/niche word `tag` at `slotAddr + tagOff` from `NicheResultAt`
    so `?`-propagation code can load `ldr xTag, [slotAddr, #tagOff]` before branching on `res`. -/
theorem extract_tag_u64 {E T : Type} {totalSize tagOff : Nat}
    {okRep : BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr : BitVec 64} {res : Except E T} :
    NicheResultAt totalSize tagOff okRep errEntries slotAddr res ⊢
      ∃ₛ tag,
        ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗
        NicheResultRest totalSize tagOff okRep errEntries slotAddr res tag :=
  extract_tag_u64G

/-- **`?`-operator `Ok` dispatch**: once branch checks establish `tag ∉ errEntries.map (·.2.1)`
    (e.g. `tag.msb = false` when all error tags are negative `-1, -2, -3`, or cascading `cmn`
    inequalities), reassemble `okRep slotAddr v` and learn `res = .ok v`. -/
theorem is_ok_of_tag_not_in_errs {E T : Type} {totalSize tagOff : Nat}
    {okRep : BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr tag : BitVec 64} {res : Except E T}
    (hnot_err : tag ∉ errEntries.map (·.2.1)) :
    (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗
      NicheResultRest totalSize tagOff okRep errEntries slotAddr res tag) ⊢
      ∃ₛ v, ⌜res = .ok v⌝ ∗ okRep slotAddr v :=
  is_ok_of_tag_not_in_errsG hnot_err

/-- **`?`-operator `Err` dispatch**: when `tag = errEntries[idx].2.1`, pairwise distinctness of
    error tags forces `res = .error errEntries[idx].1` and yields `errEntries[idx].2.2 slotAddr`. -/
theorem is_err_of_tag_eq {E T : Type} {totalSize tagOff : Nat}
    {okRep : BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {slotAddr tag : BitVec 64} {res : Except E T}
    (idx : Fin errEntries.length)
    (htag : tag = errEntries[idx].2.1) :
    (ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 tag) ∗
      NicheResultRest totalSize tagOff okRep errEntries slotAddr res tag) ⊢
      (⌜res = .error errEntries[idx].1⌝ ∗
        ptsTo (slotAddr + BitVec.ofNat 64 tagOff) .full (Arm64.leBytes64 errEntries[idx].2.1) ∗
        errEntries[idx].2.2 slotAddr) :=
  is_err_of_tag_eqG idx htag

/-- Register-returned 2-word `Result<T, E>` in `(x0, x1)` with niche discriminant in `tagSlot`
    (`default := .x0`, e.g. `Result<&[u8], E>` where `x0 = ptr` or negative error tag). -/
@[expose] def NicheResultReg {E T : Type}
    (okRegRep : BitVec 64 → BitVec 64 → T → SepProp)
    (errEntries : List (NicheTagEntry E))
    (x0 x1 : BitVec 64) (res : Except E T)
    (tagSlot : RegPairSlot := .x0) : SepProp :=
  let tag := tagSlot.getTag x0 x1
  let other := tagSlot.getOther x0 x1
  match res with
  | .ok v =>
    ⌜(errEntries.map (·.2.1)).Nodup ∧ tag ∉ errEntries.map (·.2.1)⌝ ∗
    okRegRep x0 x1 v
  | .error e =>
    ∃ₛ (idx : Fin errEntries.length),
      let entry := errEntries[idx]
      ⌜(errEntries.map (·.2.1)).Nodup ∧ entry.1 = e ∧ entry.2.1 = tag⌝ ∗
      entry.2.2 other

theorem NicheResultReg.intro_ok {E T : Type}
    {okRegRep : BitVec 64 → BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {x0 x1 : BitVec 64} {v : T} {tagSlot : RegPairSlot}
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (havoid : tagSlot.getTag x0 x1 ∉ errEntries.map (·.2.1)) :
    okRegRep x0 x1 v ⊢ NicheResultReg okRegRep errEntries x0 x1 (.ok v) tagSlot :=
  NicheResultRegG.intro_ok hnodup havoid

theorem NicheResultReg.intro_err {E T : Type}
    {okRegRep : BitVec 64 → BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {x0 x1 : BitVec 64} {tagSlot : RegPairSlot}
    (idx : Fin errEntries.length)
    (hnodup : (errEntries.map (·.2.1)).Nodup)
    (htag : errEntries[idx].2.1 = tagSlot.getTag x0 x1) :
    errEntries[idx].2.2 (tagSlot.getOther x0 x1) ⊢
      NicheResultReg okRegRep errEntries x0 x1 (.error errEntries[idx].1) tagSlot :=
  NicheResultRegG.intro_err (okRegRep := okRegRep) idx hnodup htag

theorem NicheResultReg.is_ok_of_tag_not_in_errs {E T : Type}
    {okRegRep : BitVec 64 → BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {x0 x1 : BitVec 64} {res : Except E T} {tagSlot : RegPairSlot}
    (hnot_err : tagSlot.getTag x0 x1 ∉ errEntries.map (·.2.1)) :
    NicheResultReg okRegRep errEntries x0 x1 res tagSlot ⊢
      ∃ₛ v, ⌜res = .ok v⌝ ∗ okRegRep x0 x1 v :=
  NicheResultRegG.is_ok_of_tag_not_in_errs hnot_err

theorem NicheResultReg.is_err_of_tag_eq {E T : Type}
    {okRegRep : BitVec 64 → BitVec 64 → T → SepProp}
    {errEntries : List (NicheTagEntry E)}
    {x0 x1 : BitVec 64} {res : Except E T} {tagSlot : RegPairSlot}
    (idx : Fin errEntries.length)
    (htag : tagSlot.getTag x0 x1 = errEntries[idx].2.1) :
    NicheResultReg okRegRep errEntries x0 x1 res tagSlot ⊢
      (⌜res = .error errEntries[idx].1⌝ ∗ errEntries[idx].2.2 (tagSlot.getOther x0 x1)) :=
  NicheResultRegG.is_err_of_tag_eq idx htag

/-! ## 5. `SretSlotOwn` (`SretOwn`) & Generic `drop_in_place` Framing Helpers -/

/-- Ownership of a `size`-byte indirect-result (`sret`) or stack-local Rust slot at `addr`:
    `none` is `ptsToUninit addr size` (before initialization or after `drop_in_place`),
    `some x` is `rep addr x`. -/
@[expose] def SretSlotOwn {α : Type} (addr : BitVec 64) (size : Nat)
    (rep : BitVec 64 → α → SepProp) : Option α → SepProp
  | none => ptsToUninit addr size
  | some x => rep addr x

/-- Alias for `SretSlotOwn`: ownership of an optional indirect-result (`sret`) or stack-local Rust slot at `addr`. -/
abbrev SretOwn := @SretSlotOwn

@[simp]
theorem SretSlotOwn_none {α : Type} (addr : BitVec 64) (size : Nat)
    (rep : BitVec 64 → α → SepProp) :
    SretSlotOwn addr size rep none = ptsToUninit addr size := rfl

@[simp]
theorem SretSlotOwn_some {α : Type} (addr : BitVec 64) (size : Nat)
    (rep : BitVec 64 → α → SepProp) (x : α) :
    SretSlotOwn addr size rep (some x) = rep addr x := rfl

/-- Typed `sret` `AbiSpec` built directly on `AtomSep.AbiSpec.sretUninit`: consumes
    `SretSlotOwn rb.x8 outSize rep none` (`ptsToUninit rb.x8 outSize`) and establishes
    `SretSlotOwn rb.x8 outSize rep (some (outVal rb rb')) ∗ extraPost rb rb'`. -/
@[expose] def sretSlotSpec {α : Type} (stackNeed outSize : Nat)
    (argPre : MachineRegs → SepProp)
    (rep : BitVec 64 → α → SepProp)
    (outVal : MachineRegs → MachineRegs → α)
    (extraPost : MachineRegs → MachineRegs → SepProp := fun _ _ => emp)
    (frame : SepProp := emp) : AbiSpec :=
  AtomSep.AbiSpec.sretUninit stackNeed outSize argPre
    (fun sretAddr rb rb' => SretSlotOwn sretAddr outSize rep (some (outVal rb rb')) ∗ extraPost rb rb')
    frame

theorem sretSlotSpec_frameX16 {α : Type} {stackNeed outSize : Nat}
    {argPre : MachineRegs → SepProp}
    {rep : BitVec 64 → α → SepProp}
    {outVal : MachineRegs → MachineRegs → α}
    {extraPost : MachineRegs → MachineRegs → SepProp}
    {frame : SepProp}
    (hpre : ∀ rb v, argPre { rb with x16 := v } = argPre rb := by intro _ _; rfl)
    (hout : ∀ rb rb' v, outVal { rb with x16 := v } rb' = outVal rb rb' := by intro _ _ _; rfl)
    (hextra : ∀ rb rb' v, extraPost { rb with x16 := v } rb' = extraPost rb rb' :=
      by intro _ _ _; rfl) :
    (sretSlotSpec stackNeed outSize argPre rep outVal extraPost frame).FrameX16 :=
  AtomSep.AbiSpec.sretUninit_frameX16 hpre fun rb rb' v => by
    rw [hout rb rb' v, hextra rb rb' v]

theorem sretSlotSpec_frameX30 {α : Type} {stackNeed outSize : Nat}
    {argPre : MachineRegs → SepProp}
    {rep : BitVec 64 → α → SepProp}
    {outVal : MachineRegs → MachineRegs → α}
    {extraPost : MachineRegs → MachineRegs → SepProp}
    {frame : SepProp}
    (hpre : ∀ rb v, argPre { rb with x30 := v } = argPre rb := by intro _ _; rfl)
    (hout : ∀ rb rb' v, outVal { rb with x30 := v } rb' = outVal rb rb' := by intro _ _ _; rfl)
    (hextra : ∀ rb rb' v, extraPost { rb with x30 := v } rb' = extraPost rb rb' :=
      by intro _ _ _; rfl) :
    (sretSlotSpec stackNeed outSize argPre rep outVal extraPost frame).FrameX30 :=
  AtomSep.AbiSpec.sretUninit_frameX30 hpre fun rb rb' v => by
    rw [hout rb rb' v, hextra rb rb' v]

/-- Generic AAPCS64 contract for `core::ptr::drop_in_place<T>` (`x0 = slotAddr`):
    consumes `liveRep rb.x0 ∗ heapPre` and returns `ptsToUninit rb.x0 size ∗ heapPost`
    (`= SretSlotOwn rb.x0 size rep none ∗ heapPost`), allowing caller stack slots to reunite
    immediately with `StackBelow` via `sym_stack_free` / `Reaches.free_stack_frame_uninit`. -/
@[expose] def dropInPlaceSpec (size : Nat) (liveRep : BitVec 64 → SepProp)
    (heapPre heapPost : SepProp) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre       := fun rb => liveRep rb.x0 ∗ heapPre
  post      := fun rb _rb' => ptsToUninit rb.x0 size ∗ heapPost

theorem dropInPlaceSpec_frameX16 (size : Nat) (liveRep : BitVec 64 → SepProp)
    (heapPre heapPost : SepProp) (stackNeed : Nat := 0) :
    (dropInPlaceSpec size liveRep heapPre heapPost stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropInPlaceSpec_frameX30 (size : Nat) (liveRep : BitVec 64 → SepProp)
    (heapPre heapPost : SepProp) (stackNeed : Nat := 0) :
    (dropInPlaceSpec size liveRep heapPre heapPost stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Specialized `dropInPlaceSpec` for trivial no-drop types (`heapPre = emp`, `heapPost = emp`). -/
@[expose] def drop_noop_spec (size : Nat) (liveRep : BitVec 64 → SepProp) (stackNeed : Nat := 0) : AbiSpec :=
  dropInPlaceSpec size liveRep emp emp stackNeed

theorem drop_noop_spec_frameX16 (size : Nat) (liveRep : BitVec 64 → SepProp)
    (stackNeed : Nat := 0) :
    (drop_noop_spec size liveRep stackNeed).FrameX16 :=
  dropInPlaceSpec_frameX16 size liveRep emp emp stackNeed

theorem drop_noop_spec_frameX30 (size : Nat) (liveRep : BitVec 64 → SepProp)
    (stackNeed : Nat := 0) :
    (drop_noop_spec size liveRep stackNeed).FrameX30 :=
  dropInPlaceSpec_frameX30 size liveRep emp emp stackNeed

/-- Verify a 1-instruction `RET` (`0xd65f03c0#32`) `drop_in_place` stub against `drop_noop_spec`
    whenever `liveRep addr ⊢ |==> ptsToUninit addr size`. -/
theorem drop_noop_ret_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement}
    {size : Nat} {liveRep : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hbnd : 4 ≤ atom.bytes.length := by decide)
    (hnorel : relocSiteAt atom.relocs 0 = none := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes 0) = some (.ret Reg.lr) := by decide)
    (hreclaim : ∀ addr, liveRep addr ⊢ |==> ptsToUninit addr size) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (drop_noop_spec size liveRep 0) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [drop_noop_spec, dropInPlaceSpec]
  rw [eq_atomAddr_add_zero (pl.atomAddr atom.id)]
  refine step_atom_pure_noReloc hctx (by decide) hbnd hnorel halign hdec rfl ?_
  refine Reaches.ret (Q := fun _ => StackBelow rb.sp 0 ∗ (ptsToUninit rb.x0 size ∗ emp))
    rfl (CalleeSavedPreserved.refl rb) ?_
  rw [sepConj_emp, sepConj_emp]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  have hperm :
      (regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsToUninit rb.x0 size) =
      ((regsOwn rb ∗ StackBelow rb.sp 0) ∗ ptsToUninit rb.x0 size) := by sep_perm
  have hperm0 :
      (regsOwn rb ∗ StackBelow rb.sp 0 ∗ liveRep rb.x0) =
      ((regsOwn rb ∗ StackBelow rb.sp 0) ∗ liveRep rb.x0) := by sep_perm
  rw [hperm0, hperm]
  exact Entails.trans
    (sepConj_mono_right (regsOwn rb ∗ StackBelow rb.sp 0) (hreclaim rb.x0))
    (bupd_frame_l (regsOwn rb ∗ StackBelow rb.sp 0) (ptsToUninit rb.x0 size))

/-- Ready-to-use `drop_in_place<Option<Vec<u8>>>` `AbiSpec` over `NicheOptionVecPtrAt`. -/
@[expose] def drop_option_vec_spec (heapInv : SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (stackNeed : Nat := 0) : AbiSpec :=
  dropInPlaceSpec 24 (fun addr => NicheOptionVecPtrAt block addr opt) heapInv heapInv stackNeed

theorem drop_option_vec_spec_frameX16 (heapInv : SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (stackNeed : Nat := 0) :
    (drop_option_vec_spec heapInv block opt stackNeed).FrameX16 :=
  dropInPlaceSpec_frameX16 24 (fun addr => NicheOptionVecPtrAt block addr opt) heapInv heapInv stackNeed

theorem drop_option_vec_spec_frameX30 (heapInv : SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (opt : Option (List (BitVec 8))) (stackNeed : Nat := 0) :
    (drop_option_vec_spec heapInv block opt stackNeed).FrameX30 :=
  dropInPlaceSpec_frameX30 24 (fun addr => NicheOptionVecPtrAt block addr opt) heapInv heapInv stackNeed

/-! ## 6. PC-Relative `.rodata` Jump-Table Dispatch (`checkJumpTableTargets`, `step_br_table_in_ctx`, `sym_br_table`) -/

/-- Decode the `idx`-th jump-table entry (`entryBytes ∈ {1, 2, 4}`) from `tableAtom.bytes` at
    `tableOff + entryBytes * idx` as a 64-bit word (`signExtend 64` when `signed = true`,
    `zeroExtend 64` when `signed = false`). -/
@[expose] def readJumpTableEntry (tableAtom : ObjDataAtom) (tableOff entryBytes : Nat)
    (signed : Bool) (idx : Nat) : Option (BitVec 64) :=
  let pos := tableOff + entryBytes * idx
  if pos + entryBytes ≤ tableAtom.bytes.length then
    match entryBytes with
    | 1 =>
      let b := tableAtom.bytes.getD pos 0#8
      some (if signed then b.signExtend 64 else b.zeroExtend 64)
    | 2 =>
      let h := Arm64.word16OfBytesLE tableAtom.bytes pos
      some (if signed then h.signExtend 64 else h.zeroExtend 64)
    | 4 =>
      let w := Arm64.word32OfBytesLE tableAtom.bytes pos
      some (if signed then w.signExtend 64 else w.zeroExtend 64)
    | _ => none
  else
    none

/-- Verify in `O(|tableAtom.relocs|)` (`O(1)` when `relocs = []`) that no data relocation in
    `tableAtom` overlaps `[off, off + len)`. -/
@[expose] def checkRangeNoDataReloc (tableAtom : ObjDataAtom) (off len : Nat) : Bool :=
  tableAtom.relocs.all fun r =>
    let w := match r.kind with
      | .abs64 => 8
      | .abs32 => 4
      | _      => 8
    decide (r.offset + w ≤ off ∨ off + len ≤ r.offset)

/-- Validate each expected intra-atom target offset in `expectedOffs` from index `idx`. -/
@[expose] def checkJumpTableEntries (codeLen : Nat) (tableAtom : ObjDataAtom)
    (tableOff entryBytes : Nat) (signed : Bool) (anchorOff : Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | idx, targetOff :: rest =>
    (targetOff % 4 == 0) &&
    decide (targetOff + 4 ≤ codeLen) &&
    (match readJumpTableEntry tableAtom tableOff entryBytes signed idx with
     | some entryVal =>
       ((BitVec.ofNat 64 anchorOff + (entryVal <<< 2)) == BitVec.ofNat 64 targetOff) &&
       checkJumpTableEntries codeLen tableAtom tableOff entryBytes signed anchorOff (idx + 1) rest
     | none => false)

/-- Placement-independent `.rodata` jump-table validator (`O(1)` by `decide` on concrete atoms):
    checks `entryBytes ∈ {1, 2, 4}`, `tableAtom` bounds and relocation-freedom across the table
    slice, 4-byte alignment and in-bounds `[0, codeAtom.bytes.length - 4]` of every target offset
    in `expectedOffs`, and `(BitVec.ofNat 64 anchorOff + (entryVal <<< 2)) = BitVec.ofNat 64 expectedOffs[idx]`
    for every `idx < expectedOffs.length`. -/
@[expose] def checkJumpTableTargets (codeAtom : CodeAtom) (tableAtom : ObjDataAtom)
    (tableOff entryBytes : Nat) (signed : Bool) (anchorOff : Nat)
    (expectedOffs : List Nat) : Bool :=
  (entryBytes == 1 || entryBytes == 2 || entryBytes == 4) &&
  (tableAtom.bytes.length == tableAtom.size) &&
  decide (tableOff + entryBytes * expectedOffs.length ≤ tableAtom.size) &&
  checkRangeNoDataReloc tableAtom tableOff (entryBytes * expectedOffs.length) &&
  (anchorOff % 4 == 0) &&
  decide (anchorOff ≤ codeAtom.bytes.length) &&
  checkJumpTableEntries codeAtom.bytes.length tableAtom tableOff entryBytes signed anchorOff 0 expectedOffs

private theorem checkJumpTableEntries_get {codeLen : Nat} {tableAtom : ObjDataAtom}
    {tableOff entryBytes anchorOff : Nat} {signed : Bool} :
    ∀ {startIdx k : Nat} {offs : List Nat} (hk : k < offs.length),
      checkJumpTableEntries codeLen tableAtom tableOff entryBytes signed anchorOff startIdx offs = true →
      ∃ entryVal,
        readJumpTableEntry tableAtom tableOff entryBytes signed (startIdx + k) = some entryVal ∧
        (offs[k]'hk) % 4 = 0 ∧
        (offs[k]'hk) + 4 ≤ codeLen ∧
        BitVec.ofNat 64 anchorOff + (entryVal <<< 2) = BitVec.ofNat 64 (offs[k]'hk)
  | _, _, [], hk, _ => nomatch hk
  | startIdx, 0, targetOff :: rest, _hk, hok => by
    unfold checkJumpTableEntries at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨halign, hbnd⟩, hmatch⟩ := hok
    cases he : readJumpTableEntry tableAtom tableOff entryBytes signed startIdx with
    | none => rw [he] at hmatch; cases hmatch
    | some entryVal =>
      rw [he] at hmatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rw [Nat.add_zero]
      exact ⟨entryVal, rfl, halign, hbnd, hmatch.1⟩
  | startIdx, k + 1, targetOff :: rest, hk, hok => by
    unfold checkJumpTableEntries at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨_, hmatch⟩ := hok
    cases he : readJumpTableEntry tableAtom tableOff entryBytes signed startIdx with
    | none => rw [he] at hmatch; cases hmatch
    | some entryVal =>
      rw [he] at hmatch
      simp only [Bool.and_eq_true] at hmatch
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hih := checkJumpTableEntries_get hk' hmatch.2
      have hadd : startIdx + 1 + k = startIdx + (k + 1) := by omega
      rw [hadd] at hih
      exact hih

/-- Extract the validated entry value, instruction alignment/bounds, and placement-independent
    target address equation for index `idx < expectedOffs.length`. -/
theorem checkJumpTableTargets_entry {codeAtom : CodeAtom} {tableAtom : ObjDataAtom}
    {tableOff entryBytes anchorOff idx : Nat} {signed : Bool} {expectedOffs : List Nat}
    (htable : checkJumpTableTargets codeAtom tableAtom tableOff entryBytes signed anchorOff expectedOffs = true)
    (hidx : idx < expectedOffs.length) :
    ∃ entryVal,
      readJumpTableEntry tableAtom tableOff entryBytes signed idx = some entryVal ∧
      (expectedOffs[idx]'hidx) % 4 = 0 ∧
      (expectedOffs[idx]'hidx) + 4 ≤ codeAtom.bytes.length ∧
      (∀ pl : LinkPlacement,
        (pl.atomAddr codeAtom.id + BitVec.ofNat 64 anchorOff) + (entryVal <<< 2) =
          pl.atomAddr codeAtom.id + BitVec.ofNat 64 (expectedOffs[idx]'hidx)) := by
  unfold checkJumpTableTargets at htable
  simp only [Bool.and_eq_true] at htable
  obtain ⟨_, hentries⟩ := htable
  obtain ⟨entryVal, hread, halign, hbnd, hbv⟩ := checkJumpTableEntries_get hidx hentries
  rw [Nat.zero_add] at hread
  refine ⟨entryVal, hread, halign, hbnd, fun pl => ?_⟩
  rw [BitVec.add_assoc, hbv]

/-- **PC-relative `.rodata` jump-table `Instr.br` step rule (`step_br_table_in_ctx`)**:
    steps `Instr.br rn` at `pc = pl.atomAddr codeAtom.id + brOff` when
    `rb.readXReg rn = (pl.atomAddr codeAtom.id + anchorOff) + (entryVal <<< 2)` and
    `idx < expectedOffs.length`, reducing the `Reaches` goal cleanly to
    `Reaches onExit (pl.atomAddr codeAtom.id + BitVec.ofNat 64 expectedOffs[idx]) (ctx ∗ regsOwn rb ∗ R) post`. -/
theorem step_br_table_in_ctx {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {codeAtom : CodeAtom} {tableAtom : ObjDataAtom} {pl : LinkPlacement}
    {brOff tableOff entryBytes anchorOff idx : Nat} {signed : Bool}
    {expectedOffs : List Nat}
    {rb : MachineRegs} {entryVal : BitVec 64}
    {post : BitVec 64 → SepProp}
    (rn : Reg)
    (hcode : ctx ⊢ CodeAtomLoaded codeAtom pl)
    (htable : checkJumpTableTargets codeAtom tableAtom tableOff entryBytes signed anchorOff expectedOffs = true := by decide)
    (hbr_align : brOff % 4 = 0 := by decide)
    (hbr_bound : brOff + 4 ≤ codeAtom.bytes.length := by decide)
    (hbr_norel : relocSiteAt codeAtom.relocs brOff = none := by decide)
    (halign_atom : Nat.max codeAtom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE codeAtom.bytes brOff) = some (.br rn) := by decide)
    (hidx : idx < expectedOffs.length)
    (hentry : readJumpTableEntry tableAtom tableOff entryBytes signed idx = some entryVal)
    (hrn : rb.readXReg rn = (pl.atomAddr codeAtom.id + BitVec.ofNat 64 anchorOff) + (entryVal <<< 2))
    (hcont : Reaches onExit
      (pl.atomAddr codeAtom.id + BitVec.ofNat 64 (expectedOffs[idx]'hidx))
      (ctx ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr codeAtom.id + BitVec.ofNat 64 brOff)
      (ctx ∗ regsOwn rb ∗ R) post := by
  obtain ⟨entryVal', hread', _, _, htarget⟩ := checkJumpTableTargets_entry htable hidx
  rw [hentry] at hread'
  injection hread' with heq_ev
  subst heq_ev
  have heval : evalPureInstr? (pl.atomAddr codeAtom.id + BitVec.ofNat 64 brOff) (.br rn) rb =
      some (pl.atomAddr codeAtom.id + BitVec.ofNat 64 (expectedOffs[idx]'hidx), rb) := by
    change some (rb.readReg64 rn, rb) = _
    change some (rb.readXReg rn, rb) = _
    rw [hrn, htarget pl]
  exact step_atom_pure_noReloc hcode hbr_align hbr_bound hbr_norel halign_atom hdec heval hcont

section JumpTableTactics

open Lean Meta Elab Tactic

/-- Canonicalize nested `(pl.atomAddr id + c1) ± c2` PC expressions produced by `ADR + ADD + BR`
    into `pl.atomAddr id + BitVec.ofNat 64 targetOff` so subsequent `sym_step` calls match. -/
@[expose] meta def canonNestedAtomPc (g : MVarId) : TacticM MVarId := g.withContext do
  let goalTy ← instantiateMVars (← g.getType)
  if !goalTy.isAppOfArity ``Reaches 4 then
    return g
  let pcExpr := (goalTy.getArg! 1).cleanupAnnotations
  if let some (lhsRaw, c2Raw) := AtomSep.SepTacImpl.asBv64Add? pcExpr then
    let lhs := lhsRaw.cleanupAnnotations
    if let some (baseRaw, c1Raw) := AtomSep.SepTacImpl.asBv64Add? lhs then
      if (baseRaw.cleanupAnnotations).isAppOfArity ``ObjLink.LinkPlacement.atomAddr 2 then
        if let some v1 ← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 c1Raw then
          if let some v2 ← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 c2Raw then
            let off := (v1 + v2).toNat
            let hBool := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
            let hEq := mkApp5 (mkConst ``canon_atomAddr_add_add) baseRaw c1Raw c2Raw (mkNatLit off) hBool
            let r ← g.rewrite goalTy hEq
            return (← g.replaceTargetEq r.eNew r.eqProof)
  if pcExpr.isAppOfArity ``HSub.hSub 6 then
    let lhs := (pcExpr.getArg! 4).cleanupAnnotations
    let c2Raw := pcExpr.getArg! 5
    if let some (baseRaw, c1Raw) := AtomSep.SepTacImpl.asBv64Add? lhs then
      if (baseRaw.cleanupAnnotations).isAppOfArity ``ObjLink.LinkPlacement.atomAddr 2 then
        if let some v1 ← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 c1Raw then
          if let some v2 ← AtomSep.SymExecImpl.evalClosedBitVecNat? 64 c2Raw then
            let off := (v1 - v2).toNat
            let hBool := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
            let hEq := mkApp5 (mkConst ``canon_atomAddr_add_sub) baseRaw c1Raw c2Raw (mkNatLit off) hBool
            let r ← g.rewrite goalTy hEq
            return (← g.replaceTargetEq r.eNew r.eqProof)
  return g

/-- Recursively split `hlt : x.toNat < n` into `n` ordered subgoals `x = 0#64 .. (n - 1)#64`. -/
@[expose] meta partial def splitBv64BoundGoals (g : MVarId) (xExpr hLtExpr : Expr) (n : Nat) :
    TacticM (List MVarId) := g.withContext do
  if n == 0 then
    let gTy ← g.getType
    let pf ← mkFalseElim gTy (mkApp2 (mkConst ``bv64_lt_zero_false) xExpr hLtExpr)
    g.assign pf
    return []
  else
    let k := n - 1
    let pow64 : Nat := 18446744073709551616
    unless k < pow64 do
      throwError "case_br_table: bound {n} exceeds 2 ^ 64"
    let hkProof ← mkDecideProof
      (← mkAppM ``LT.lt #[mkNatLit k, mkNatLit pow64])
    let hOr := mkApp4 (mkConst ``Iff.mp)
      (← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[xExpr], mkNatLit n])
      (← mkAppM ``Or #[
        ← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[xExpr], mkNatLit k],
        ← mkEq xExpr (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k))])
      (mkApp3 (mkConst ``bv64_lt_succ_iff) xExpr (mkNatLit k) hkProof)
      hLtExpr
    let gTy ← g.getType
    let ltKTy ← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[xExpr], mkNatLit k]
    let eqKTy ← mkEq xExpr (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k))
    let mLeft ← mkFreshExprSyntheticOpaqueMVar (← mkArrow ltKTy gTy)
    let mRight ← mkFreshExprSyntheticOpaqueMVar (← mkArrow eqKTy gTy)
    g.assign (← mkAppOptM ``Or.elim #[ltKTy, eqKTy, gTy, hOr, mLeft, mRight])
    let (fLt, gLeft) ← mLeft.mvarId!.intro `_hlt_sub
    let prefixGoals ← splitBv64BoundGoals gLeft xExpr (mkFVar fLt) k
    let (fEq, gRight0) ← mRight.mvarId!.intro `hidx_eq
    let gRight ← (do
      if xExpr.isFVar then
        try subst gRight0 fEq catch _ => Pure.pure gRight0
      else
        let r ← gRight0.rewrite (← gRight0.getType) (mkFVar fEq)
        let gR ← gRight0.replaceTargetEq r.eNew r.eqProof
        Pure.pure gR)
    return prefixGoals ++ [gRight]

/-- Step instructions in `g` up to and including the first `Instr.br` (`BR xTarget`) instruction
    (bounded by `maxSteps` to guarantee termination). -/
@[expose] meta def stepUntilAfterBr (g0 : MVarId) (maxSteps : Nat := 16) : TacticM MVarId := do
  let mut g := g0
  for _ in [0 : maxSteps] do
    let isAtBr ← g.withContext do
      let goalTy ← instantiateMVars (← g.getType)
      if !goalTy.isAppOfArity ``Reaches 4 then
        return false
      let pcExpr := goalTy.getArg! 1
      let P := goalTy.getArg! 2
      let flat ← AtomSep.flattenSepConj P
      if let some (_, atomIdExpr, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? pcExpr then
        let mut foundAtom? : Option Expr := none
        for a in flat.atoms do
          if let some ca ← AtomSep.SymExecImpl.findCodeAtomInExpr? a atomIdExpr then
            foundAtom? := some ca
            break
        if foundAtom?.isNone then
          for decl in (← getLCtx) do
            if !decl.isImplementationDetail then
              if let some ca ← AtomSep.SymExecImpl.findCodeAtomInExpr? decl.type atomIdExpr then
                foundAtom? := some ca
                break
        if let some atomExpr := foundAtom? then
          let bytesExpr := mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomExpr
          let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr (mkNatLit curOff)
          let decW ← whnf (mkApp (mkConst ``Arm64.decode) w0)
          if decW.isAppOfArity ``Option.some 2 then
            let inst := (decW.getArg! 1).cleanupAnnotations
            return inst.isAppOfArity ``Arm64.Instr.br 1
        return false
      else
        return false
    g ← AtomSep.SymExecImpl.symStepCore g
    if isAtBr then
      return (← canonNestedAtomPc g)
  throwError "sym_br_table: did not reach an `Instr.br` (`BR`) instruction within {maxSteps} steps"

/-- `case_br_table <idx> <hLt>` splits a bounded 64-bit jump-table index `<idx> : BitVec 64`
    using `<hLt> : <idx>.toNat < N` (where `N` reduces to a closed `Nat` literal) into `N` ordered
    subgoals with `<idx> = 0#64`, `<idx> = 1#64`, ..., `<idx> = (N - 1)#64` substituted in place.

    If `<hLt>` is in `BitVec.ult <idx> (N#64) = true` form from `sym_branch`, convert it to
    `<idx>.toNat < N` first (e.g. via `BitVec.ult_iff_toNat_lt` / `omega`). -/
syntax (name := caseBrTableTac) "case_br_table" ppSpace colGt term:max ppSpace colGt term:max : tactic

/-- Tactic elaborator for `case_br_table`. -/
@[tactic caseBrTableTac]
meta def evalCaseBrTable : Tactic := fun stx => withRef stx <| withMainContext do
  let `(tactic| case_br_table $xStx $hStx) := stx
    | throwUnsupportedSyntax
  let g ← getMainGoal
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let xExpr ← elabTermEnsuringType xStx bv64Ty
  let hExpr ← elabTerm hStx none
  let hTyRaw := (← instantiateMVars (← inferType hExpr)).cleanupAnnotations
  let hTy ← if hTyRaw.isAppOfArity ``LT.lt 4 then Pure.pure hTyRaw else whnf hTyRaw
  unless hTy.isAppOfArity ``LT.lt 4 do
    throwError "case_br_table: expected `{hStx}` to have type `<idx>.toNat < <N>`, got:\n  {hTyRaw}"
  let nExpr := hTy.getArg! 3
  let some n ← AtomSep.SymExecImpl.evalClosedNat? nExpr
    | throwError "case_br_table: upper bound `{nExpr}` is not a closed `Nat` literal"
  let gs ← splitBv64BoundGoals g xExpr hExpr n
  replaceMainGoal gs

/-- `sym_br_table` steps a `Reaches` goal through a PC-relative `.rodata` jump-table dispatch
    (`ADRP` + `ADD :lo12:` + `LDRB`/`LDRSB`/`LDRH`/`LDRSH`/`LDRSW` + `ADR` + `ADD ..., lsl #2` + `BR`)
    when the table index is already concrete, canonicalizing the post-`BR` PC to
    `pl.atomAddr codeAtom.id + armOff#64`. Requires `CodeAtomLoaded codeAtom pl` and the jump
    table's `RODataAtomLoaded tableAtom pl` in the spatial precondition. -/
syntax (name := symBrTableUnitTac) "sym_br_table" : tactic

/-- `sym_br_table <idx> <hLt>` splits `<hLt> : <idx>.toNat < N` (`N` a closed `Nat` literal) into
    `N` ordered arm subgoals (`0 .. N - 1`) and steps each arm through the `.rodata` table load,
    PC-relative target calculation, and `BR` instruction to `pl.atomAddr codeAtom.id + armOff#64`.
    Requires both `CodeAtomLoaded codeAtom pl` and `RODataAtomLoaded tableAtom pl` in the spatial
    precondition. -/
syntax (name := symBrTableBoundTac) "sym_br_table" ppSpace colGt term:max ppSpace colGt term:max : tactic

/-- Tactic elaborator for `sym_br_table`. -/
@[tactic symBrTableUnitTac, tactic symBrTableBoundTac]
meta def evalSymBrTable : Tactic := fun stx => withRef stx <| withMainContext do
  match stx with
  | `(tactic| sym_br_table $xStx $hStx) =>
    let g ← getMainGoal
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let xExpr ← elabTermEnsuringType xStx bv64Ty
    let hExpr ← elabTerm hStx none
    let hTyRaw := (← instantiateMVars (← inferType hExpr)).cleanupAnnotations
    let hTy ← if hTyRaw.isAppOfArity ``LT.lt 4 then Pure.pure hTyRaw else whnf hTyRaw
    unless hTy.isAppOfArity ``LT.lt 4 do
      throwError "sym_br_table: expected `{hStx}` to have type `<idx>.toNat < <N>`, got:\n  {hTyRaw}"
    let nExpr := hTy.getArg! 3
    let some n ← AtomSep.SymExecImpl.evalClosedNat? nExpr
      | throwError "sym_br_table: upper bound `{nExpr}` is not a closed `Nat` literal"
    let caseGoals ← splitBv64BoundGoals g xExpr hExpr n
    let mut outGoals : List MVarId := []
    for cg in caseGoals do
      let stepped ← stepUntilAfterBr cg
      outGoals := outGoals ++ [stepped]
    replaceMainGoal outGoals
  | `(tactic| sym_br_table) =>
    let g ← getMainGoal
    let g' ← stepUntilAfterBr g
    replaceMainGoal [g']
  | _ => throwUnsupportedSyntax

end JumpTableTactics

end AtomSep.ABI.Rust

end
