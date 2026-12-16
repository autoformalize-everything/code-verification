/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# Basic Musl String & Memory Search Proofs (`VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic`)

Placement-generic AtomSep machine-code proofs for the core byte-loop string functions
in `MuslRustAtoms` (plus shared pure byte-string models and `AbiSpec` contracts for the
SWAR and wrapper string modules):
- `strcmp` (`10` insns, `0` B stack)
- `strncmp` (`19` insns, `0` B stack)
- `__memrchr` / `memrchr` (`14` insns, `0` B stack)
- `wcslen` (`8` insns, `0` B stack)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure Byte-String Models & ABI Contracts -/

public section

/-- Unsigned-byte lexicographical difference of two NUL-free C string bodies (`strcmp`). -/
@[expose] def bytesCmp : List (BitVec 8) → List (BitVec 8) → BitVec 32
  | [], [] => 0#32
  | [], b :: _ => 0#32 - b.zeroExtend 32
  | a :: _, [] => a.zeroExtend 32 - 0#32
  | a :: xs, b :: bs =>
    if a == b then bytesCmp xs bs else a.zeroExtend 32 - b.zeroExtend 32

/-- Bounded unsigned-byte lexicographical difference up to `n` bytes (`strncmp`). -/
@[expose] def bytesNCmp : Nat → List (BitVec 8) → List (BitVec 8) → BitVec 32
  | 0, _, _ => 0#32
  | _ + 1, [], [] => 0#32
  | _ + 1, [], b :: _ => 0#32 - b.zeroExtend 32
  | _ + 1, a :: _, [] => a.zeroExtend 32 - 0#32
  | k + 1, a :: xs, b :: bs =>
    if a == b then bytesNCmp k xs bs else a.zeroExtend 32 - b.zeroExtend 32

/-- Last index `< bs.length` where `bs[i] = c`, or `none` if `c ∉ bs` (`__memrchr`). -/
@[expose] def bytesRFindIdx (bs : List (BitVec 8)) (c : BitVec 8) : Option Nat :=
  let rec go : Nat → Option Nat
    | 0 => none
    | k + 1 => if bs.getD k 0#8 == c then some k else go k
  go bs.length

/-- First index `< bs.length` where `bs[i] = c`, or `none` if `c ∉ bs` (`memchr` / `strchr`). -/
@[expose] def bytesFindIdx (bs : List (BitVec 8)) (c : BitVec 8) : Option Nat :=
  let rec go (i : Nat) : List (BitVec 8) → Option Nat
    | [] => none
    | b :: rest => if b == c then some i else go (i + 1) rest
  go 0 bs

/-- Little-endian byte encoding of a 32-bit `wchar_t` array. -/
@[expose] def wcsBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

/-- NUL-terminated C string `s` (`0#8 ∉ s`) at `ptr` (optionally followed by `tail`). -/
@[expose] def cstrPtsTo (ptr : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (tail : List (BitVec 8) := []) : SepProp :=
  ⌜0#8 ∉ s ∧ ptr.toNat + s.length + 1 + tail.length ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (s ++ [0#8] ++ tail)

/-- `AbiSpec` for `strcmp(s1, s2) -> int`. -/
@[expose] def strcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 tail1 tail2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = p1 ∧ rb.x1 = p2⌝ ∗
    cstrPtsTo p1 dq1 s1 tail1 ∗
    cstrPtsTo p2 dq2 s2 tail2
  post _ rb' :=
    ⌜rb'.x0 = (bytesCmp s1 s2).zeroExtend 64⌝ ∗
    cstrPtsTo p1 dq1 s1 tail1 ∗
    cstrPtsTo p2 dq2 s2 tail2

/-- `AbiSpec` for `strncmp(s1, s2, n) -> int`. -/
@[expose] def strncmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 tail1 tail2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ n < 2 ^ 64⌝ ∗
    cstrPtsTo p1 dq1 s1 tail1 ∗
    cstrPtsTo p2 dq2 s2 tail2
  post _ rb' :=
    ⌜rb'.x0 = (bytesNCmp n s1 s2).zeroExtend 64⌝ ∗
    cstrPtsTo p1 dq1 s1 tail1 ∗
    cstrPtsTo p2 dq2 s2 tail2

/-- `AbiSpec` for `__memrchr(s, c, n) -> void *`. -/
@[expose] def memrchrSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x2.toNat = bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗
    ptsTo ptr dq bs
  post rb0 rb' :=
    ⌜rb'.x0 = match bytesRFindIdx bs (BitVec.truncate 8 rb0.x1) with
      | some idx => ptr + BitVec.ofNat 64 idx
      | none => 0#64⌝ ∗
    ptsTo ptr dq bs

/-- `AbiSpec` for `memchr(s, c, n) -> void *` (used by `strnlen` and proved in `StrSwar`). -/
@[expose] def memchrSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x2.toNat = bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post rb0 rb' :=
    ⌜rb'.x0 = match bytesFindIdx bs (BitVec.truncate 8 rb0.x1) with
      | some idx => ptr + BitVec.ofNat 64 idx
      | none => 0#64⌝ ∗
    ptsTo ptr dq bs

/-- `AbiSpec` for `__strchrnul(s, c) -> char *` (used by `strchr` and proved in `StrSwar`). -/
@[expose] def strchrnulSpec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = ptr⌝ ∗
    cstrPaddedPtsTo ptr dq s pad
  post rb0 rb' :=
    ⌜rb'.x0 = match bytesFindIdx s (BitVec.truncate 8 rb0.x1) with
      | some idx => ptr + BitVec.ofNat 64 idx
      | none => ptr + BitVec.ofNat 64 s.length⌝ ∗
    cstrPaddedPtsTo ptr dq s pad

/-- `AbiSpec` for `wcslen(ws) -> size_t`. -/
@[expose] def wcslenSpec (ptr : BitVec 64) (dq : Dfrac) (ws : List (BitVec 32)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = ptr ∧ 0#32 ∉ ws ∧ 4 * (ws.length + 1) < 2 ^ 63 ∧
      ptr.toNat + 4 * (ws.length + 1) ≤ 2 ^ 64⌝ ∗
    ptsTo ptr dq (wcsBytes (ws ++ [0#32]))
  post _ rb' :=
    ⌜rb'.x0 = BitVec.ofNat 64 ws.length⌝ ∗
    ptsTo ptr dq (wcsBytes (ws ++ [0#32]))

/-- `AbiSpec` for `strrchr(s, c) -> char *` (`stackNeed := 32`). -/
@[expose] def strrchrSpec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = ptr ∧ 1 ≤ ptr.toNat⌝ ∗
    cstrPaddedPtsTo ptr dq s pad
  post rb0 rb' :=
    ⌜rb'.x0 = match bytesRFindIdx (s ++ [0#8]) (BitVec.truncate 8 rb0.x1) with
      | some idx => ptr + BitVec.ofNat 64 idx
      | none => 0#64⌝ ∗
    cstrPaddedPtsTo ptr dq s pad

/-- `AbiSpec` for `strnlen(s, maxlen) -> size_t` (`stackNeed := 32`). -/
@[expose] def strnlenSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre rb :=
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗
    ptsTo ptr dq bs
  post _ rb' :=
    ⌜rb'.x0 = BitVec.ofNat 64 ((bytesFindIdx bs 0#8).getD bs.length)⌝ ∗
    ptsTo ptr dq bs

/-- `AbiSpec` for `strchr(s, c) -> char *` (`stackNeed := 64`, calls `__strchrnul`). -/
@[expose] def strchrSpec (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre rb :=
    ⌜rb.x0 = ptr⌝ ∗
    cstrPaddedPtsTo ptr dq s pad
  post rb0 rb' :=
    ⌜rb'.x0 = match bytesFindIdx (s ++ [0#8]) (BitVec.truncate 8 rb0.x1) with
      | some idx => ptr + BitVec.ofNat 64 idx
      | none => 0#64⌝ ∗
    cstrPaddedPtsTo ptr dq s pad

/-- Existential interface bundle for the 4 pure leaf string functions (`strcmp`, `strncmp`,
    `__memrchr`, `wcslen`). -/
structure StrLeafIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  strcmp_ok : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
    AbiCallOk onExit (pl.symAddr "strcmp") Ctx (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2)
  strncmp_ok : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2 n,
    AbiCallOk onExit (pl.symAddr "strncmp") Ctx (strncmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n)
  memrchr_ok : ∀ ptr dq bs,
    AbiCallOk onExit (pl.symAddr "__memrchr") Ctx (memrchrSpec ptr dq bs)
  wcslen_ok : ∀ ptr dq ws,
    AbiCallOk onExit (pl.symAddr "wcslen") Ctx (wcslenSpec ptr dq ws)

attribute [instance] StrLeafIface.isPers

/-- Persistent code context for the 4 leaf string atoms. -/
@[expose] def strLeafCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded strcmpAtom pl ∗
  CodeAtomLoaded strncmpAtom pl ∗
  CodeAtomLoaded memrchrAtom pl ∗
  CodeAtomLoaded wcslenAtom pl

instance instSepPersistentStrLeafCtx (pl : LinkPlacement) : SepPersistent (strLeafCtx pl) := by
  unfold strLeafCtx; infer_instance

end

/-! ## 2. Pure Helper Lemmas -/

public theorem bytesCmp_eq_zero_iff {a b : List (BitVec 8)}
    (ha : 0#8 ∉ a) (hb : 0#8 ∉ b) : bytesCmp a b = 0#32 ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [bytesCmp]
    | cons x xs =>
      simp only [bytesCmp, List.mem_cons, not_or] at hb ⊢
      constructor
      · intro h
        have h0 : x.zeroExtend 32 = 0#32 := by
          have := congrArg (-·) h; simpa using this
        have hx : x = 0#8 := BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat h0
          dsimp only [BitVec.zeroExtend] at this
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)] at this
          simpa using this)
        exact False.elim (hb.1 hx.symm)
      · intro h; cases h
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [bytesCmp, List.mem_cons, not_or] at ha ⊢
      constructor
      · intro h
        have hx : x = 0#8 := BitVec.eq_of_toNat_eq (by
          have := congrArg BitVec.toNat h
          rw [BitVec.sub_zero, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (by have := x.isLt; omega)] at this
          simpa using this)
        exact False.elim (ha.1 hx.symm)
      · intro h; cases h
    | cons y ys =>
      simp only [bytesCmp, List.mem_cons, not_or] at ha hb ⊢
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
        exact ih ha.2 hb.2
      · simp only [beq_eq_false_iff_ne.mpr hxy, Bool.false_eq_true, ↓reduceIte,
          List.cons.injEq, hxy, false_and, iff_false]
        intro h
        have hsub : x.zeroExtend 32 = y.zeroExtend 32 := by bv_omega
        apply hxy; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat hsub
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by have := x.isLt; omega),
            Nat.mod_eq_of_lt (by have := y.isLt; omega)] at this
        exact this

public theorem bytesFindIdx_append_nul (s : List (BitVec 8)) (c : BitVec 8) (h0 : 0#8 ∉ s) :
    bytesFindIdx (s ++ [0#8]) c =
      match bytesFindIdx s c with
      | some idx => some idx
      | none => if c == 0#8 then some s.length else none := by
  unfold bytesFindIdx
  suffices ∀ (i : Nat) (l : List (BitVec 8)), 0#8 ∉ l →
      bytesFindIdx.go c i (l ++ [0#8]) =
        match bytesFindIdx.go c i l with
        | some idx => some idx
        | none => if c == 0#8 then some (i + l.length) else none by
    simpa using this 0 s h0
  intro i l hl
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append, bytesFindIdx.go, List.length_nil, Nat.add_zero]
    cases hc : (0#8 == c)
    · have hc' : (c == 0#8) = false := by
        rw [beq_eq_false_iff_ne] at hc ⊢; exact Ne.symm hc
      simp [hc']
    · have hc' : (c == 0#8) = true := by
        rw [beq_iff_eq] at hc ⊢; exact hc.symm
      simp [hc']
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hl
    simp only [List.cons_append, bytesFindIdx.go, List.length_cons]
    cases hb : (b == c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) hl.2]
      have : i + 1 + bs.length = i + (bs.length + 1) := by omega
      rw [this]
    · simp only [↓reduceIte]

private theorem list_getD_cstr (s tail : List (BitVec 8)) (i : Nat) (hi : i ≤ s.length) :
    (s ++ [0#8] ++ tail).getD i 0#8 = if h : i < s.length then s[i] else 0#8 := by
  have h1 : (s ++ [0#8] ++ tail).getD i 0#8 = (s ++ [0#8] ++ tail)[i]'(by simp; omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  rw [h1]
  by_cases hlt : i < s.length
  · simp only [hlt, ↓reduceDIte, List.append_assoc, List.getElem_append_left hlt]
  · have heq : i = s.length := by omega
    subst heq
    simp only [Nat.lt_irrefl, ↓reduceDIte, List.append_assoc]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp

private theorem wcsBytes_length (ws : List (BitVec 32)) : (wcsBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wcsBytes, List.flatMap_cons, List.length_append, List.length_cons, leBytes32]
    change 4 + (wcsBytes rest).length = 4 * (rest.length + 1)
    omega

private theorem word32OfBytesLE_wcsBytes (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length) :
    word32OfBytesLE (wcsBytes ws) (4 * i) = ws[i] := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, wcsBytes, List.flatMap_cons, List.getElem_cons_zero]
      unfold word32OfBytesLE leBytes32
      simp only [List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
      have := word32OfBytesLE_leBytes32 w
      unfold word32OfBytesLE leBytes32 at this
      simpa using this
    | succ k =>
      have hk : k < rest.length := by simp at hi; exact hi
      simp only [wcsBytes, List.flatMap_cons, List.getElem_cons_succ]
      unfold word32OfBytesLE leBytes32
      have h0 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
      simp only [h0, List.cons_append, List.nil_append, List.getD_cons_succ]
      exact ih k hk

private theorem readSlice_one_getD (bs : List (BitVec 8)) (off : Nat) :
    (readSlice bs off 1).getD 0 0#8 = bs.getD off 0#8 := by
  simp [readSlice, List.getD_eq_getElem?_getD]

private theorem readSlice_one_getElem? (bs : List (BitVec 8)) (off : Nat) :
    (readSlice bs off 1)[0]?.getD 0#8 = bs.getD off 0#8 := by
  simp [readSlice, List.getD_eq_getElem?_getD]

private theorem word32OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (readSlice bs off 4) 0 = word32OfBytesLE bs off := by
  unfold word32OfBytesLE readSlice
  simp [List.getD_eq_getElem?_getD]

private theorem bv8_zext32_inj {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega),
      Nat.mod_eq_of_lt (by have := b.isLt; omega)] at this
  exact this

private theorem bv8_zext64_eq_zero {a : BitVec 8}
    (h : BitVec.setWidth 64 a = 0#64) : a = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)] at this
  simpa using this

private theorem bv8_zext32_eq_zero {a : BitVec 8}
    (h : BitVec.setWidth 32 a = 0#32) : a = 0#8 := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := a.isLt; omega)] at this
  simpa using this

private theorem sep_add_pure {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (by sep_perm : P ⊢ emp ∗ P) (sepConj_mono (pure_intro hφ) h)

private theorem reaches_swap_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ D ∗ C ∗ E) post :=
  Reaches.mono_pre (by sep_perm) h

/-! ## 3. Machine-Code Proofs -/

private theorem strcmp_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8))
    (h01 : 0#8 ∉ s1) (h02 : 0#8 ∉ s2)
    (hb1 : p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64)
    (_hb2 : p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64)
    (rb0 : MachineRegs) (F : SepProp) :
    ∀ (rem : Nat) (i : Nat) (rb : MachineRegs),
      i ≤ s1.length → i ≤ s2.length →
      s1.length - i ≤ rem →
      rb.x0 = p1 → rb.x1 = p2 → rb.x2 = BitVec.ofNat 64 i → rb.x30 = rb0.x30 →
      CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb →
      Reaches onExit (pl.atomAddr strcmpAtom.id + 4#64)
        (CodeAtomLoaded strcmpAtom pl ∗ regsOwn rb ∗
          ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
          ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ F)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
          ⌜rb'.x0 = (bytesCmp (s1.drop i) (s2.drop i)).zeroExtend 64⌝ ∗
          ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
          ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ F) := by
  intro rem
  have hlen1 : (s1 ++ [0#8] ++ tail1).length = s1.length + 1 + tail1.length := by simp; omega
  have hlen2 : (s2 ++ [0#8] ++ tail2).length = s2.length + 1 + tail2.length := by simp; omega
  induction rem with
  | zero =>
    intro i rb hi1 hi2 hrem hx0 hx1 hx2 hx30 hcs
    have his1 : i = s1.length := by omega
    subst his1
    have hidx1 : (p1 + BitVec.ofNat 64 s1.length).toNat = p1.toNat + s1.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hidx2 : (p2 + BitVec.ofNat 64 s1.length).toNat = p2.toNat + s1.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hread1 : (s1 ++ [0#8] ++ tail1).getD s1.length 0#8 = 0#8 := by
      rw [list_getD_cstr s1 tail1 s1.length (Nat.le_refl _)]; simp
    have hread2 : (s2 ++ [0#8] ++ tail2).getD s1.length 0#8 =
        if h : s1.length < s2.length then s2[s1.length] else 0#8 :=
      list_getD_cstr s2 tail2 s1.length hi2
    have hmod : s1.length % 2 ^ 64 = s1.length := Nat.mod_eq_of_lt (by omega)
    have hrb : rb = { rb with x0 := p1, x1 := p2, x2 := BitVec.ofNat 64 s1.length, x30 := rb0.x30 } := by
      cases rb; simp_all
    have hb1' : p1.toNat + (s1 ++ [0#8] ++ tail1).length ≤ 2 ^ 64 := by rw [hlen1]; omega
    have hb2' : p2.toNat + (s2 ++ [0#8] ++ tail2).length ≤ 2 ^ 64 := by rw [hlen2]; omega
    have hlt1' : (BitVec.ofNat 64 s1.length).toNat + 1 ≤ (s1 ++ [0#8] ++ tail1).length := by
      rw [BitVec.toNat_ofNat, hmod, hlen1]; omega
    have hlt2' : (BitVec.ofNat 64 s1.length).toNat + 1 ≤ (s2 ++ [0#8] ++ tail2).length := by
      rw [BitVec.toNat_ofNat, hmod, hlen2]; omega
    rw [hrb]
    sym_steps!
    sym_branch
    · -- w4 != w3 (0 != b2)
      sym_steps; sym_ret
      simp only [readSlice_one_getD, readSlice_one_getElem?] at hbr ⊢
      have hne : (s1 ++ [0#8] ++ tail1).getD s1.length 0#8 ≠ (s2 ++ [0#8] ++ tail2).getD s1.length 0#8 := by
        intro heq; rw [heq] at hbr; simp at hbr
      rw [hread1, hread2] at hne
      have hlt2 : s1.length < s2.length := by
        by_cases h : s1.length < s2.length
        · exact h
        · simp [h] at hne
      have hread2' : (s2 ++ [0#8] ++ tail2).getD s1.length 0#8 = s2[s1.length] := by
        simpa [hlt2] using hread2
      have ha1 : s1 ++ 0#8 :: tail1 = s1 ++ [0#8] ++ tail1 := by simp
      have ha2 : s2 ++ 0#8 :: tail2 = s2 ++ [0#8] ++ tail2 := by simp
      rw [ha1, ha2, hread1, hread2', List.drop_eq_getElem_cons hlt2]
      rfl
    · -- w4 == w3 (both 0!)
      have hbr1 := hbr; clear hbr
      simp only [readSlice_one_getD] at hbr1
      sym_branch
      · -- w3 != 0: impossible since w4 = 0 and w4 = w3
        exfalso
        simp only [readSlice_one_getD] at hbr
        have heq := bv8_zext32_inj (by
          simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr1; exact hbr1)
        rw [hread1] at heq
        rw [← heq] at hbr; exact Bool.noConfusion hbr
      · -- w3 == 0: both hit NUL
        sym_steps; sym_ret
        have heq := bv8_zext32_inj (by
          simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr1; exact hbr1)
        rw [hread1, hread2] at heq
        have heq2 : s1.length = s2.length := by
          by_cases h : s1.length < s2.length
          · simp only [h, ↓reduceDIte] at heq
            exact False.elim (h02 (heq ▸ List.getElem_mem h))
          · omega
        simp only [readSlice_one_getElem?]
        have ha2 : s2 ++ 0#8 :: tail2 = s2 ++ [0#8] ++ tail2 := by simp
        have hread2' : (s2 ++ [0#8] ++ tail2).getD s1.length 0#8 = 0#8 := by
          rw [hread2]; simp [heq2]
        rw [ha2, hread2', heq2, List.drop_length]
        decide
  | succ rem' ih =>
    intro i rb hi1 hi2 hrem hx0 hx1 hx2 hx30 hcs
    by_cases hlt1 : i < s1.length
    · have hread1 : (s1 ++ [0#8] ++ tail1).getD i 0#8 = s1[i] := by
        rw [list_getD_cstr s1 tail1 i hi1]; simp [hlt1]
      have hread2 : (s2 ++ [0#8] ++ tail2).getD i 0#8 =
          if h : i < s2.length then s2[i] else 0#8 :=
        list_getD_cstr s2 tail2 i hi2
      have hmod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      have hbi : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact hmod
      have hb1_ne0 : s1[i] ≠ 0#8 := fun h => h01 (h ▸ List.getElem_mem hlt1)
      have hrb : rb = { rb with x0 := p1, x1 := p2, x2 := BitVec.ofNat 64 i, x30 := rb0.x30 } := by
        cases rb; simp_all
      rw [hrb]
      sym_steps!
      sym_branch
      · -- w4 != w3
        sym_steps; sym_ret
        simp only [readSlice_one_getD, readSlice_one_getElem?] at hbr ⊢
        have hne : s1[i] ≠ (if h : i < s2.length then s2[i] else 0#8) := by
          intro heq
          have : (s1 ++ [0#8] ++ tail1).getD i 0#8 = (s2 ++ [0#8] ++ tail2).getD i 0#8 := by
            rw [hread1, hread2, heq]
          rw [this] at hbr; simp at hbr
        have hread1' : (s1 ++ 0#8 :: tail1).getD i 0#8 = s1[i] := by simpa using hread1
        rw [hread1', List.drop_eq_getElem_cons hlt1]
        by_cases hlt2 : i < s2.length
        · have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = s2[i] := by simpa [hlt2] using hread2
          rw [hread2', List.drop_eq_getElem_cons hlt2]
          simp only [hlt2, ↓reduceDIte] at hne
          unfold bytesCmp
          simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
        · have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = 0#8 := by simpa [hlt2] using hread2
          rw [hread2', List.drop_eq_nil_iff.mpr (by omega : s2.length ≤ i)]
          rfl
      · -- w4 == w3 (nonzero!)
        have hbr1 := hbr; clear hbr
        simp only [readSlice_one_getD] at hbr1
        sym_branch
        · -- w3 != 0: loop!
          have heq : s1[i] = (if h : i < s2.length then s2[i] else 0#8) := by
            have := bv8_zext32_inj (by
              simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr1; exact hbr1)
            rwa [hread1, hread2] at this
          have hlt2 : i < s2.length := by
            by_cases h : i < s2.length
            · exact h
            · simp [h] at heq; exact False.elim (hb1_ne0 heq)
          simp only [hlt2, ↓reduceDIte] at heq
          have hdrop : bytesCmp (s1.drop i) (s2.drop i) = bytesCmp (s1.drop (i + 1)) (s2.drop (i + 1)) := by
            rw [List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons hlt2, heq]
            simp [bytesCmp]
          rw [hdrop]
          apply reaches_swap_mid
          apply ih (i + 1)
          · omega
          · omega
          · omega
          · rfl
          · rfl
          · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
          · rfl
          · exact CalleeSavedPreserved.trans hcs {}
        · -- w3 == 0: impossible since w4 = s1[i] ≠ 0 and w4 = w3
          exfalso
          simp only [readSlice_one_getD] at hbr
          have heq := bv8_zext32_inj (by
            simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr1; exact hbr1)
          have hz := bv8_zext64_eq_zero (by
            simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr; exact hbr)
          rw [hread1, hz] at heq
          exact hb1_ne0 heq
    · exact ih i rb hi1 hi2 (by omega) hx0 hx1 hx2 hx30 hcs

private theorem strcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcmpAtom.id) (CodeAtomLoaded strcmpAtom pl)
      (strcmpSpec p1 p2 dq1 dq2 s1 s2 tail1 tail2) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [strcmpSpec, cstrPtsTo]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = p1 ∧ rb0.x1 = p2⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜0#8 ∉ s1 ∧ p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨h01, hb1⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜0#8 ∉ s2 ∧ p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨h02, hb2⟩ => ?_)
  sym_step
  have hloop := strcmp_loop_ok onExit pl p1 p2 dq1 dq2 s1 s2 tail1 tail2
    h01 h02 hb1 hb2 rb0 (StackBelow rb0.sp 0) s1.length 0
    { rb0 with x2 := 0#64 }
    (Nat.zero_le _) (Nat.zero_le _) (by omega) hx0 hx1 rfl rfl {}
  refine Reaches.conseq (by sep_cancel) ?_ hloop
  intro pc'
  refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_elim_left fun hcs => ?_
  refine Entails.trans (Q := ⌜rb'.x0 = (bytesCmp (s1.drop 0) (s2.drop 0)).zeroExtend 64⌝ ∗
      (regsOwn rb' ∗ ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
        ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ StackBelow rb0.sp 0)) (by sep_perm)
    (pure_sepConj_elim_left fun hres => ?_)
  have hres' : rb'.x0 = (bytesCmp s1 s2).zeroExtend 64 := by simpa using hres
  refine Entails.trans (Q := ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
      ⌜rb'.x0 = (bytesCmp s1 s2).zeroExtend 64⌝ ∗
      ⌜0#8 ∉ s1 ∧ p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64⌝ ∗
      ⌜0#8 ∉ s2 ∧ p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64⌝ ∗
      regsOwn rb' ∗ ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
      ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ StackBelow rb0.sp 0) ?_ (by sep_perm)
  exact sep_add_pure hcs (sep_add_pure hres' (sep_add_pure ⟨h01, hb1⟩ (sep_add_pure ⟨h02, hb2⟩ (by sep_perm))))

private theorem strncmp_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8)) (n : Nat)
    (h01 : 0#8 ∉ s1) (h02 : 0#8 ∉ s2)
    (hb1 : p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64)
    (_hb2 : p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64)
    (hn0 : 1 ≤ n) (hn : n < 2 ^ 64)
    (rb0 : MachineRegs) (F : SepProp) :
    ∀ (rem : Nat) (i : Nat) (rb : MachineRegs),
      i < n → i ≤ s1.length → i ≤ s2.length →
      n - 1 - i = rem →
      rb.x0 = p1 → rb.x1 = p2 →
      rb.x2 = BitVec.ofNat 64 i →
      rb.x6 = BitVec.ofNat 64 (n - 1) → rb.x30 = rb0.x30 →
      CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb →
      Reaches onExit (pl.atomAddr strncmpAtom.id + 12#64)
        (CodeAtomLoaded strncmpAtom pl ∗ regsOwn rb ∗
          ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
          ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ F)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
          ⌜rb'.x0 = (bytesNCmp (n - i) (s1.drop i) (s2.drop i)).zeroExtend 64⌝ ∗
          ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
          ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ F) := by
  intro rem
  induction rem with
  | zero =>
    intro i rb hin hi1 hi2 hrem hx0 hx1 hx2 hx6 hx30 hcs
    have his : n - i = 1 := by omega
    have hmod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    have hread1 : (s1 ++ [0#8] ++ tail1).getD i 0#8 =
        if h : i < s1.length then s1[i] else 0#8 := list_getD_cstr s1 tail1 i hi1
    have hread2 : (s2 ++ [0#8] ++ tail2).getD i 0#8 =
        if h : i < s2.length then s2[i] else 0#8 := list_getD_cstr s2 tail2 i hi2
    have hrb : rb = { rb with x0 := p1, x1 := p2, x2 := BitVec.ofNat 64 i, x6 := BitVec.ofNat 64 (n - 1), x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps!
    sym_branch
    · -- w4 == 0 (end of s1)
      sym_steps; sym_ret
      simp only [readSlice_one_getD, readSlice_one_getElem?] at hbr ⊢
      have hb1_0 : (s1 ++ [0#8] ++ tail1).getD i 0#8 = 0#8 := bv8_zext64_eq_zero (by simpa using hbr)
      have heq1 : i = s1.length := by
        rw [hread1] at hb1_0
        by_cases h : i < s1.length
        · simp only [h, ↓reduceDIte] at hb1_0; exact False.elim (h01 (hb1_0 ▸ List.getElem_mem h))
        · omega
      rw [his, heq1, List.drop_length]
      by_cases hlt2 : s1.length < s2.length
      · have hread2' : (s2 ++ 0#8 :: tail2).getD s1.length 0#8 = s2[s1.length] := by
          simpa [heq1, hlt2] using hread2
        rw [hread2', List.drop_eq_getElem_cons hlt2]; rfl
      · have heq2 : s1.length = s2.length := by omega
        have hread2' : (s2 ++ 0#8 :: tail2).getD s1.length 0#8 = 0#8 := by
          simpa [heq1, hlt2] using hread2
        rw [hread2', heq2, List.drop_length]; decide
    · -- w4 != 0
      have hbr1 := hbr; clear hbr
      simp only [readSlice_one_getD] at hbr1
      have heqx : BitVec.ofNat 64 (n - 1) = BitVec.ofNat 64 i := by congr 1; omega
      rw [heqx]
      sym_steps; sym_ret
      simp only [readSlice_one_getElem?]
      have hlt1 : i < s1.length := by
        by_cases h : i < s1.length
        · exact h
        · exfalso
          have hz : (s1 ++ [0#8] ++ tail1).getD i 0#8 = 0#8 := by rw [hread1]; simp [h]
          rw [hz] at hbr1; exact Bool.noConfusion hbr1
      have hread1' : (s1 ++ 0#8 :: tail1).getD i 0#8 = s1[i] := by simpa [hlt1] using hread1
      rw [hread1', his, List.drop_eq_getElem_cons hlt1]
      by_cases hlt2 : i < s2.length
      · have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = s2[i] := by simpa [hlt2] using hread2
        rw [hread2', List.drop_eq_getElem_cons hlt2]
        unfold bytesNCmp
        by_cases heqb : s1[i] = s2[i]
        · simp [heqb, bytesNCmp]
        · simp only [beq_eq_false_iff_ne.mpr heqb, Bool.false_eq_true, ↓reduceIte]
      · have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = 0#8 := by simpa [hlt2] using hread2
        rw [hread2', List.drop_eq_nil_iff.mpr (by omega : s2.length ≤ i)]; rfl
  | succ rem' ih =>
    intro i rb hin hi1 hi2 hrem hx0 hx1 hx2 hx6 hx30 hcs
    have hni : n - i = (n - (i + 1)) + 1 := by omega
    have hmod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    have hbi : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact hmod
    have hlen1 : (s1 ++ [0#8] ++ tail1).length = s1.length + 1 + tail1.length := by simp; omega
    have hlen2 : (s2 ++ [0#8] ++ tail2).length = s2.length + 1 + tail2.length := by simp; omega
    have hread1 : (s1 ++ [0#8] ++ tail1).getD i 0#8 =
        if h : i < s1.length then s1[i] else 0#8 := list_getD_cstr s1 tail1 i hi1
    have hread2 : (s2 ++ [0#8] ++ tail2).getD i 0#8 =
        if h : i < s2.length then s2[i] else 0#8 := list_getD_cstr s2 tail2 i hi2
    have hrb : rb = { rb with x0 := p1, x1 := p2, x2 := BitVec.ofNat 64 i, x6 := BitVec.ofNat 64 (n - 1), x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps!
    sym_branch
    · -- w4 == 0
      sym_steps; sym_ret
      simp only [readSlice_one_getD, readSlice_one_getElem?] at hbr ⊢
      have hb1_0 : (s1 ++ [0#8] ++ tail1).getD i 0#8 = 0#8 := bv8_zext64_eq_zero (by simpa using hbr)
      have heq1 : i = s1.length := by
        rw [hread1] at hb1_0
        by_cases h : i < s1.length
        · simp only [h, ↓reduceDIte] at hb1_0; exact False.elim (h01 (hb1_0 ▸ List.getElem_mem h))
        · omega
      rw [hni, heq1, List.drop_length]
      by_cases hlt2 : s1.length < s2.length
      · have hread2' : (s2 ++ 0#8 :: tail2).getD s1.length 0#8 = s2[s1.length] := by
          simpa [heq1, hlt2] using hread2
        rw [hread2', List.drop_eq_getElem_cons hlt2]; rfl
      · have heq2 : s1.length = s2.length := by omega
        have hread2' : (s2 ++ 0#8 :: tail2).getD s1.length 0#8 = 0#8 := by
          simpa [heq1, hlt2] using hread2
        rw [hread2', heq2, List.drop_length]; simp [bytesNCmp]
    · -- w4 != 0
      have hbr1 := hbr; clear hbr
      simp only [readSlice_one_getD] at hbr1
      have hlt1 : i < s1.length := by
        by_cases h : i < s1.length
        · exact h
        · exfalso
          have hz : (s1 ++ [0#8] ++ tail1).getD i 0#8 = 0#8 := by rw [hread1]; simp [h]
          rw [hz] at hbr1; exact Bool.noConfusion hbr1
      have hne_idx : BitVec.ofNat 64 (n - 1) ≠ BitVec.ofNat 64 i := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
        omega
      sym_steps
      sym_branch
      · -- w3 != 0: both w5 != 0 and w4 == w5, loop!
        simp only [readSlice_one_getD] at hbr
        have hlt2 : i < s2.length := by
          by_cases h : i < s2.length
          · exact h
          · exfalso
            have hz2 : (s2 ++ [0#8] ++ tail2).getD i 0#8 = 0#8 := by rw [hread2]; simp [h]
            rw [hz2] at hbr
            simp [ConditionHolds, PState.ofBits4, hne_idx] at hbr
        have heqb : s1[i] = s2[i] := by
          have h32 : BitVec.setWidth 32 s1[i] = BitVec.setWidth 32 s2[i] := by
            by_cases hne32 : BitVec.setWidth 32 s1[i] = BitVec.setWidth 32 s2[i]
            · exact hne32
            · exfalso; rw [hread1, hread2] at hbr
              have hz2 : BitVec.setWidth 32 s2[i] ≠ 0#32 :=
                fun h => h02 (bv8_zext32_eq_zero h ▸ List.getElem_mem hlt2)
              simp only [hlt1, hlt2, ↓reduceDIte, BitVec.zeroExtend, ConditionHolds,
                PState.ofBits4] at hbr
              simp [hz2, subPState_z, hne_idx, hne32] at hbr
          exact bv8_zext32_inj h32
        have hdrop : bytesNCmp (n - i) (s1.drop i) (s2.drop i) =
            bytesNCmp (n - (i + 1)) (s1.drop (i + 1)) (s2.drop (i + 1)) := by
          rw [hni, List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons hlt2, heqb]
          simp [bytesNCmp]
        rw [hdrop]
        apply reaches_swap_mid
        apply ih (i + 1)
        · omega
        · omega
        · omega
        · omega
        · rfl
        · rfl
        · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
        · rfl
        · rfl
        · exact CalleeSavedPreserved.trans hcs {}
      · -- w3 == 0: either w5 == 0 or w4 != w5 (since x6 != x2)
        sym_steps; sym_ret
        simp only [readSlice_one_getD, readSlice_one_getElem?] at hbr ⊢
        have hread1' : (s1 ++ 0#8 :: tail1).getD i 0#8 = s1[i] := by simpa [hlt1] using hread1
        rw [hread1', hni, List.drop_eq_getElem_cons hlt1]
        by_cases hlt2 : i < s2.length
        · have hne : s1[i] ≠ s2[i] := by
            intro heq
            have hb2_ne0 : s2[i] ≠ 0#8 := fun h => h02 (h ▸ List.getElem_mem hlt2)
            have h32_ne0 : BitVec.setWidth 32 s2[i] ≠ 0#32 := fun h => hb2_ne0 (bv8_zext32_eq_zero h)
            rw [hread1, hread2] at hbr
            simp [hlt1, hlt2, heq, h32_ne0, hne_idx] at hbr
          have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = s2[i] := by simpa [hlt2] using hread2
          rw [hread2', List.drop_eq_getElem_cons hlt2]
          unfold bytesNCmp
          simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
        · have hread2' : (s2 ++ 0#8 :: tail2).getD i 0#8 = 0#8 := by simpa [hlt2] using hread2
          rw [hread2', List.drop_eq_nil_iff.mpr (by omega : s2.length ≤ i)]; rfl

private theorem strncmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr strncmpAtom.id) (CodeAtomLoaded strncmpAtom pl)
      (strncmpSpec p1 p2 dq1 dq2 s1 s2 tail1 tail2 n) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [strncmpSpec, cstrPtsTo]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = p1 ∧ rb0.x1 = p2 ∧ rb0.x2.toNat = n ∧ n < 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2n, hn⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜0#8 ∉ s1 ∧ p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨h01, hb1⟩ => ?_)
  refine Reaches.mono_pre (P' := ⌜0#8 ∉ s2 ∧ p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨h02, hb2⟩ => ?_)
  have hx2 : rb0.x2 = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hx2n)
  sym_branch
  · -- n == 0
    sym_steps; sym_ret
    have hn0 : n = 0 := by
      have hx20 : rb0.x2 = 0#64 := beq_iff_eq.mp hbr
      have : rb0.x2.toNat = 0 := by rw [hx20]; rfl
      omega
    subst hn0
    rfl
  · -- n >= 1
    have hn1 : 1 ≤ n := by
      cases n with
      | zero => simp [hx2] at hbr
      | succ _ => omega
    sym_step; sym_step
    have hx6 : rb0.x2 - 1#64 = BitVec.ofNat 64 (n - 1) := by
      rw [hx2]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hloop := strncmp_loop_ok onExit pl p1 p2 dq1 dq2 s1 s2 tail1 tail2 n
      h01 h02 hb1 hb2 hn1 hn rb0 (StackBelow rb0.sp 0) (n - 1) 0
      { rb0 with x6 := rb0.x2 - 1#64, x2 := 0#64 }
      (by omega) (Nat.zero_le _) (Nat.zero_le _) (by omega)
      hx0 hx1 rfl hx6 rfl {}
    refine Reaches.conseq (by sep_cancel) ?_ hloop
    intro pc'
    refine sepConj_mono (by sep_perm) (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hcs => ?_
    refine Entails.trans (Q := ⌜rb'.x0 = (bytesNCmp (n - 0) (s1.drop 0) (s2.drop 0)).zeroExtend 64⌝ ∗
        (regsOwn rb' ∗ ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
          ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ StackBelow rb0.sp 0)) (by sep_perm)
      (pure_sepConj_elim_left fun hres => ?_)
    have hres' : rb'.x0 = (bytesNCmp n s1 s2).zeroExtend 64 := by simpa using hres
    refine Entails.trans (Q := ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
        ⌜rb'.x0 = (bytesNCmp n s1 s2).zeroExtend 64⌝ ∗
        ⌜0#8 ∉ s1 ∧ p1.toNat + s1.length + 1 + tail1.length ≤ 2 ^ 64⌝ ∗
        ⌜0#8 ∉ s2 ∧ p2.toNat + s2.length + 1 + tail2.length ≤ 2 ^ 64⌝ ∗
        regsOwn rb' ∗ ptsTo p1 dq1 (s1 ++ [0#8] ++ tail1) ∗
        ptsTo p2 dq2 (s2 ++ [0#8] ++ tail2) ∗ StackBelow rb0.sp 0) ?_ (by sep_perm)
    exact sep_add_pure hcs (sep_add_pure hres' (sep_add_pure ⟨h01, hb1⟩ (sep_add_pure ⟨h02, hb2⟩ (by sep_perm))))

private theorem memrchr_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (c : BitVec 8)
    (hbound : ptr.toNat + bs.length ≤ 2 ^ 64) (hptr1 : 1 ≤ ptr.toNat)
    (rb0 : MachineRegs) (F : SepProp) :
    ∀ (k : Nat) (rb : MachineRegs),
      k ≤ bs.length →
      rb.x1 = c.zeroExtend 64 →
      rb.x2 = ptr + BitVec.ofNat 64 k - 1#64 →
      rb.x4 = ptr - 1#64 → rb.x30 = rb0.x30 →
      CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb →
      Reaches onExit (pl.atomAddr memrchrAtom.id + 16#64)
        (CodeAtomLoaded memrchrAtom pl ∗ regsOwn rb ∗ ptsTo ptr dq bs ∗ F)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
          ⌜rb'.x0 = match bytesRFindIdx.go bs c k with
            | some idx => ptr + BitVec.ofNat 64 idx
            | none => 0#64⌝ ∗
          ptsTo ptr dq bs ∗ F) := by
  intro k
  induction k with
  | zero =>
    intro rb _ hx1 hx2 hx4 hx30 hcs
    have hrb : rb = { rb with x1 := c.zeroExtend 64, x2 := ptr - 1#64, x4 := ptr - 1#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps; sym_ret
  | succ m ih =>
    intro rb hm hx1 hx2 hx4 hx30 hcs
    have hptr_m : ptr + BitVec.ofNat 64 (m + 1) - 1#64 = ptr + BitVec.ofNat 64 m := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hne : ptr + BitVec.ofNat 64 m ≠ ptr - 1#64 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
      omega
    have hrb : rb = { rb with x1 := c.zeroExtend 64, x2 := ptr + BitVec.ofNat 64 m, x4 := ptr - 1#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps
    sym_branch
    · -- x2 == x4: impossible
      exfalso; exact hne (beq_iff_eq.mp hbr)
    · -- load bs[m] and compare with c
      have hmod : m % 2 ^ 64 = m := Nat.mod_eq_of_lt (by omega)
      sym_steps!
      sym_branch
      · -- w3 != w1: continue loop with m
        simp only [readSlice_one_getD] at hbr
        have hne_c : bs.getD m 0#8 ≠ c := by
          intro heq; rw [heq] at hbr; simp at hbr
        simp only [bytesRFindIdx.go, beq_eq_false_iff_ne.mpr hne_c, Bool.false_eq_true, ↓reduceIte]
        exact ih _ (by omega) rfl rfl rfl rfl (CalleeSavedPreserved.trans hcs {})
      · -- w3 == w1: found at m!
        sym_steps; sym_ret
        simp only [readSlice_one_getD] at hbr
        have heq_c : bs.getD m 0#8 = c := bv8_zext32_inj (by
          simp only [BitVec.zeroExtend, bne_eq_false_iff_eq] at hbr; exact hbr)
        simp only [bytesRFindIdx.go, heq_c, beq_self_eq_true, ↓reduceIte]

private theorem memrchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memrchrAtom.id) (CodeAtomLoaded memrchrAtom pl)
      (memrchrSpec ptr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [memrchrSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr ∧ rb0.x2.toNat = bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ 1 ≤ ptr.toNat⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hlen, hbound, hptr1⟩ => ?_)
  sym_step; sym_step; sym_step; sym_step
  have hx1 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64)) =
      (BitVec.truncate 8 rb0.x1).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    by_cases hk8 : k < 8
    · have hk32 : k < 32 := by omega
      have hbit : (1095216660735#64).getLsbD k = true := by revert k; decide
      simp [hk, hk8, hk32, hbit]
    · by_cases hk32 : k < 32
      · have hbit : (1095216660735#64).getLsbD k = false := by revert k; decide
        rw [hbit]; simp [hk, hk8, hk32]
      · simp [hk, hk8, hk32]
  have hx2 : rb0.x0 + (rb0.x2 - 1#64) = ptr + BitVec.ofNat 64 bs.length - 1#64 := by
    have hlen' : rb0.x2 = BitVec.ofNat 64 bs.length :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlen)
    rw [hx0, hlen']
    bv_omega
  have hx4 : rb0.x0 - 1#64 = ptr - 1#64 := by rw [hx0]
  have hloop := memrchr_loop_ok onExit pl ptr dq bs (BitVec.truncate 8 rb0.x1) hbound hptr1 rb0
    (StackBelow rb0.sp 0) bs.length
    { rb0 with x2 := rb0.x0 + (rb0.x2 - 1#64), x4 := rb0.x0 - 1#64,
               x1 := BitVec.zeroExtend 64
                 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 1095216660735#64)) }
    (Nat.le_refl _) hx1 hx2 hx4 rfl {}
  exact Reaches.conseq (by sep_cancel)
    (fun _ => sepConj_mono (by sep_perm) (sepExists_elim fun rb' =>
      Entails.trans (by sep_perm) (sepExists_intro _ rb')))
    hloop

private theorem wcslen_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (ws : List (BitVec 32))
    (h0 : 0#32 ∉ ws) (hsmall : 4 * (ws.length + 1) < 2 ^ 63)
    (hbound : ptr.toNat + 4 * (ws.length + 1) ≤ 2 ^ 64)
    (rb0 : MachineRegs) (F : SepProp) :
    ∀ (rem : Nat) (i : Nat) (rb : MachineRegs),
      i ≤ ws.length → ws.length - i = rem →
      rb.x0 = ptr → rb.x1 = ptr + BitVec.ofNat 64 (4 * i) → rb.x30 = rb0.x30 →
      CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb →
      Reaches onExit (pl.atomAddr wcslenAtom.id + 4#64)
        (CodeAtomLoaded wcslenAtom pl ∗ regsOwn rb ∗ ptsTo ptr dq (wcsBytes (ws ++ [0#32])) ∗ F)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗ regsOwn rb' ∗
          ⌜rb'.x0 = BitVec.ofNat 64 ws.length⌝ ∗
          ptsTo ptr dq (wcsBytes (ws ++ [0#32])) ∗ F) := by
  intro rem
  have hlen : (wcsBytes (ws ++ [0#32])).length = 4 * (ws.length + 1) := by
    rw [wcsBytes_length, List.length_append, List.length_singleton]
  induction rem with
  | zero =>
    intro i rb hi hrem hx0 hx1 hx30 hcs
    have his : i = ws.length := by omega
    subst his
    have hmod : (4 * ws.length) % 2 ^ 64 = 4 * ws.length := Nat.mod_eq_of_lt (by omega)
    have hbi : (BitVec.ofNat 64 (4 * ws.length)).toNat = 4 * ws.length := by
      rw [BitVec.toNat_ofNat]; exact hmod
    have hload : word32OfBytesLE (wcsBytes (ws ++ [0#32])) (4 * ws.length) = 0#32 := by
      have := word32OfBytesLE_wcsBytes (ws ++ [0#32]) ws.length (by simp)
      simpa using this
    have hrb : rb = { rb with x0 := ptr, x1 := ptr + BitVec.ofNat 64 (4 * ws.length), x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps!
    sym_branch
    · -- w2 == 0: return (x1 - x0) >>s 2 = ws.length
      sym_steps; sym_ret
      simp only [show (BitfieldOp.SBFM == BitfieldOp.UBFM) = false by decide,
        show (BitfieldOp.SBFM == BitfieldOp.SBFM) = true by decide,
        Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hdiff : ptr + BitVec.ofNat 64 (4 * ws.length) - ptr = BitVec.ofNat 64 (4 * ws.length) := by
        bv_omega
      rw [hdiff]
      have hmsb : (BitVec.ofNat 64 (4 * ws.length)).msb = false := by
        rw [BitVec.msb_eq_decide]
        simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]
        omega
      rw [BitVec.toNat_sshiftRight, hmsb]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
      omega
    · -- w2 != 0: impossible
      exfalso
      simp only [word32OfBytesLE_readSlice, hload] at hbr
      exact Bool.noConfusion hbr
  | succ rem' ih =>
    intro i rb hi hrem hx0 hx1 hx30 hcs
    have hlt : i < ws.length := by omega
    have hmod : (4 * i) % 2 ^ 64 = 4 * i := Nat.mod_eq_of_lt (by omega)
    have hbi : (BitVec.ofNat 64 (4 * i)).toNat = 4 * i := by rw [BitVec.toNat_ofNat]; exact hmod
    have hload : word32OfBytesLE (wcsBytes (ws ++ [0#32])) (4 * i) = ws[i] := by
      have := word32OfBytesLE_wcsBytes (ws ++ [0#32]) i (by simp; omega)
      simpa [List.getElem_append_left hlt] using this
    have hne0 : ws[i] ≠ 0#32 := fun h => h0 (h ▸ List.getElem_mem hlt)
    have hrb : rb = { rb with x0 := ptr, x1 := ptr + BitVec.ofNat 64 (4 * i), x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    sym_steps!
    sym_branch
    · -- w2 == 0: impossible
      exfalso
      simp only [word32OfBytesLE_readSlice, hload, beq_iff_eq] at hbr
      exact hne0 hbr
    · -- w2 != 0: loop with i + 1
      sym_step; sym_step
      apply ih (i + 1)
      · omega
      · omega
      · rfl
      · apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rfl
      · exact CalleeSavedPreserved.trans hcs {}

private theorem wcslen_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (ws : List (BitVec 32)) :
    AbiCallOk onExit (pl.atomAddr wcslenAtom.id) (CodeAtomLoaded wcslenAtom pl)
      (wcslenSpec ptr dq ws) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [wcslenSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = ptr ∧ 0#32 ∉ ws ∧ 4 * (ws.length + 1) < 2 ^ 63 ∧
      ptr.toNat + 4 * (ws.length + 1) ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, h0, hsmall, hbound⟩ => ?_)
  sym_step
  have hloop := wcslen_loop_ok onExit pl ptr dq ws h0 hsmall hbound rb0 (StackBelow rb0.sp 0)
    ws.length 0 { rb0 with x1 := rb0.x0 } (Nat.zero_le _) (by omega) hx0 (by simp [hx0]) rfl {}
  exact Reaches.conseq (by sep_cancel)
    (fun _ => sepConj_mono (by sep_perm) (sepExists_elim fun rb' =>
      Entails.trans (by sep_perm) (sepExists_intro _ rb')))
    hloop

/-! ## 4. Interface Construction -/

public section

/-- Placement obligations for the 4 leaf string functions in `MuslRustAtoms`. -/
@[expose] def StrLeafPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "strcmp" = pl.atomAddr strcmpAtom.id ∧
  pl.symAddr "strncmp" = pl.atomAddr strncmpAtom.id ∧
  pl.symAddr "__memrchr" = pl.atomAddr memrchrAtom.id ∧
  pl.symAddr "wcslen" = pl.atomAddr wcslenAtom.id

/-- Construct `StrLeafIface` from placement obligations. -/
def mkStrLeafIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : StrLeafPlacement pl) : StrLeafIface onExit pl where
  Ctx := strLeafCtx pl
  strcmp_ok p1 p2 dq1 dq2 s1 s2 t1 t2 := by
    rw [hpl.1]
    exact AbiCallOk.mono_ctx (by unfold strLeafCtx; sep_cancel)
      (strcmp_atom_ok onExit pl p1 p2 dq1 dq2 s1 s2 t1 t2)
  strncmp_ok p1 p2 dq1 dq2 s1 s2 t1 t2 n := by
    rw [hpl.2.1]
    exact AbiCallOk.mono_ctx (by unfold strLeafCtx; sep_cancel)
      (strncmp_atom_ok onExit pl p1 p2 dq1 dq2 s1 s2 t1 t2 n)
  memrchr_ok ptr dq bs := by
    rw [hpl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold strLeafCtx; sep_cancel)
      (memrchr_atom_ok onExit pl ptr dq bs)
  wcslen_ok ptr dq ws := by
    rw [hpl.2.2.2]
    exact AbiCallOk.mono_ctx (by unfold strLeafCtx; sep_cancel)
      (wcslen_atom_ok onExit pl ptr dq ws)

theorem mkStrLeafIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : StrLeafPlacement pl) :
    (mkStrLeafIface onExit pl hpl).Ctx = strLeafCtx pl := by rfl

@[fn_spec "strcmp"]
theorem strcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strcmp" = pl.atomAddr strcmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strcmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx
      (strcmpSpec p1 p2 dq1 dq2 s1 s2 tail1 tail2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strcmp_atom_ok onExit pl p1 p2 dq1 dq2 s1 s2 tail1 tail2)

@[fn_spec "strncmp"]
theorem strncmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strncmp" = pl.atomAddr strncmpAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strncmpAtom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 tail1 tail2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx
      (strncmpSpec p1 p2 dq1 dq2 s1 s2 tail1 tail2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strncmp_atom_ok onExit pl p1 p2 dq1 dq2 s1 s2 tail1 tail2 n)

@[fn_spec "__memrchr"]
theorem dunder_memrchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "__memrchr" = pl.atomAddr memrchrAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memrchrAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "__memrchr") ctx
      (memrchrSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memrchr_atom_ok onExit pl ptr dq bs)

@[fn_spec "memrchr"]
theorem memrchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "memrchr" = pl.atomAddr memrchrAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded memrchrAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memrchr") ctx
      (memrchrSpec ptr dq bs) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (memrchr_atom_ok onExit pl ptr dq bs)

@[fn_spec "wcslen"]
theorem wcslen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "wcslen" = pl.atomAddr wcslenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded wcslenAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (ws : List (BitVec 32)) :
    AbiCallOk onExit (pl.symAddr "wcslen") ctx
      (wcslenSpec ptr dq ws) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (wcslen_atom_ok onExit pl ptr dq ws)

end

end VerifiedLibraries.MuslRust
