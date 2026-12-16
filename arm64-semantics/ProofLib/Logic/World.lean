/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.SepProp
public import ProofLib.Logic.WorldCore
public import ProofLib.Pure.Bytes

/-!
# Typed Scalar Memory Assertions & Stack-Frame Ownership (`ProofLib.Logic.World`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Specializes the architecture-neutral scalar memory and downward-growing stack laws
  from `ProofLib.Logic.WorldCore` to the sealed AArch64 `SepProp` carrier, adding AArch64
  instruction-word code assertions (`codeWordAt`, `codeWordsAt`) and `SepNoStop` instances.
-/

public section

namespace AtomSep

open Arm64

@[reducible] private def worldIpmLogic : AtomSep.IPM.IpmLogic SepProp where
  Entails := Entails
  emp := emp
  pure := pure
  sepConj := sepConj
  sepImp := sepImp
  sepAnd := sepAnd
  sepOr := sepOr
  pers := pers
  bupd := bupd
  sepExistsT := fun Φ => sepExists Φ
  sepForallT := fun Φ => sepForall Φ
  Persistent := SepPersistent
  ptsTo := ptsTo
  ptsToUninit := ptsToUninit
  entails_refl := Entails.refl
  entails_trans := Entails.trans
  entails_antisymm := Entails.antisymm
  sepConj_assoc := sepConj_assoc
  sepConj_comm := sepConj_comm
  emp_sepConj := emp_sepConj
  sepConj_mono := sepConj_mono
  sepConj_elim_left := sepConj_elim_left
  pure_true := pure_true
  pure_intro := pure_intro
  pure_elim := pure_elim
  pure_sepConj_elim_left := pure_sepConj_elim_left
  pure_sepConj_intro_left := pure_sepConj_intro_left
  assert_pure_left := assert_pure_left
  sepImp_intro := sepImp_intro
  sepImp_elim := sepImp_elim
  sepAnd_intro := sepAnd_intro
  sepAnd_elim_left := sepAnd_elim_left
  sepAnd_elim_right := sepAnd_elim_right
  sepOr_intro_left := sepOr_intro_left
  sepOr_intro_right := sepOr_intro_right
  sepOr_elim := sepOr_elim
  sepOr_sepConj_left := sepOr_sepConj_left
  sepOr_sepConj_right := sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => sepExists_intro Φ x
  sepExistsT_elim := fun h => sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => sepForall_intro h
  sepForallT_elim := fun Φ x => sepForall_elim Φ x
  pers_elim := pers_elim
  pers_mono := pers_mono
  pers_idem := pers_idem
  pers_emp := pers_emp
  pers_pure := pers_pure
  pers_sepConj := pers_sepConj
  pers_dup_box := pers_dup_box
  pers_eq_self := fun P h => @pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨Entails.of_eq h.symm⟩
  bupd_intro := bupd_intro
  bupd_mono := bupd_mono
  bupd_idemp := fun P => Entails.of_eq (bupd_trans P)
  bupd_frame_r := bupd_frame_r
  bupd_sepConj := bupd_sepConj
  ptsTo_nil := ptsTo_nil
  ptsTo_append := ptsTo_append
  ptsTo_length_le := ptsTo_length_le
  ptsToUninit_zero := ptsToUninit_zero
  ptsToUninit_add := ptsToUninit_add
  ptsToUninit_length_le := ptsToUninit_length_le
  vaLimit := Arm64.USER_VA_LIMIT
  vaLimit_lt := by decide
  ptsTo_va_bound := ptsTo_va_bound
  ptsToUninit_va_bound := ptsToUninit_va_bound
  ptsTo_uninit_of_full := ptsTo_uninit_of_full
  ptsTo_persist := ptsTo_persist
  ptsTo_discarded_pers := fun addr bs => by infer_instance

/-! ## Typed Little-Endian Scalar & Code Word Assertions -/

/-- Single initialized byte at `addr`. -/
@[expose] def ptsToU8 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 8) : SepProp :=
  ptsTo addr dq [v]

/-- 16-bit little-endian halfword at `[addr, addr + 2)`. -/
@[expose] def ptsToU16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) : SepProp :=
  ptsTo addr dq (leBytes16 v)

/-- 32-bit little-endian word at `[addr, addr + 4)`. -/
@[expose] def ptsToU32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) : SepProp :=
  ptsTo addr dq (leBytes32 v)

/-- 64-bit little-endian doubleword at `[addr, addr + 8)`. -/
@[expose] def ptsToU64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) : SepProp :=
  ptsTo addr dq (leBytes64 v)

/-- 128-bit little-endian quadword at `[addr, addr + 16)`. -/
@[expose] def ptsToU128 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) : SepProp :=
  ptsTo addr dq (leBytes128 v)

/-- Single 32-bit executable instruction word at `pc`. -/
@[expose] def codeWordAt (pc : BitVec 64) (word : BitVec 32) : SepProp :=
  codeAt pc (leBytes32 word)

/-- Contiguous sequence of 32-bit executable instruction words starting at `pc`. -/
@[expose] def codeWordsAt (pc : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | w :: ws => codeWordAt pc w ∗ codeWordsAt (pc + 4#64) ws

/-- Empty executable instruction word sequence (`codeWordsAt pc []`) simplifies to `emp`. -/
@[simp] theorem codeWordsAt_nil (pc : BitVec 64) : codeWordsAt pc [] = emp := rfl

/-- Unfold `codeWordsAt` on a cons list into the head `codeWordAt` and tail at `pc + 4`. -/
@[simp]
theorem codeWordsAt_cons (pc : BitVec 64) (w : BitVec 32) (ws : List (BitVec 32)) :
    codeWordsAt pc (w :: ws) = (codeWordAt pc w ∗ codeWordsAt (pc + 4#64) ws) := rfl

instance sepPersistent_ptsToU8_discarded (addr : BitVec 64) (v : BitVec 8) :
    SepPersistent (ptsToU8 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr [v]

instance sepPersistent_ptsToU16_discarded (addr : BitVec 64) (v : BitVec 16) :
    SepPersistent (ptsToU16 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (leBytes16 v)

instance sepPersistent_ptsToU32_discarded (addr : BitVec 64) (v : BitVec 32) :
    SepPersistent (ptsToU32 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (leBytes32 v)

instance sepPersistent_ptsToU64_discarded (addr : BitVec 64) (v : BitVec 64) :
    SepPersistent (ptsToU64 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (leBytes64 v)

instance sepPersistent_ptsToU128_discarded (addr : BitVec 64) (v : BitVec 128) :
    SepPersistent (ptsToU128 addr .discarded v) :=
  sepPersistent_ptsTo_discarded addr (leBytes128 v)

instance sepPersistent_codeWordAt (pc : BitVec 64) (word : BitVec 32) :
    SepPersistent (codeWordAt pc word) :=
  sepPersistent_codeAt pc (leBytes32 word)

instance sepPersistent_codeWordsAt (pc : BitVec 64) (ws : List (BitVec 32)) :
    SepPersistent (codeWordsAt pc ws) := by
  induction ws generalizing pc with
  | nil => exact sepPersistent_emp
  | cons w ws ih =>
    have : SepPersistent (codeWordsAt (pc + 4#64) ws) := ih (pc + 4#64)
    exact sepPersistent_sepConj (codeWordAt pc w) (codeWordsAt (pc + 4#64) ws)

/-- `SepNoStop` instance for `ptsToU8`. -/
instance sepNoStop_ptsToU8 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    SepNoStop (ptsToU8 addr dq v) := sepNoStop_ptsTo addr dq [v]

/-- `SepNoStop` instance for `ptsToU16`. -/
instance sepNoStop_ptsToU16 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    SepNoStop (ptsToU16 addr dq v) := sepNoStop_ptsTo addr dq (leBytes16 v)

/-- `SepNoStop` instance for `ptsToU32`. -/
instance sepNoStop_ptsToU32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    SepNoStop (ptsToU32 addr dq v) := sepNoStop_ptsTo addr dq (leBytes32 v)

/-- `SepNoStop` instance for `ptsToU64`. -/
instance sepNoStop_ptsToU64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    SepNoStop (ptsToU64 addr dq v) := sepNoStop_ptsTo addr dq (leBytes64 v)

/-- `SepNoStop` instance for `ptsToU128`. -/
instance sepNoStop_ptsToU128 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    SepNoStop (ptsToU128 addr dq v) := sepNoStop_ptsTo addr dq (leBytes128 v)

/-- `SepNoStop` instance for `codeWordAt`. -/
instance sepNoStop_codeWordAt (pc : BitVec 64) (word : BitVec 32) :
    SepNoStop (codeWordAt pc word) := sepNoStop_codeAt pc (leBytes32 word)

/-- `SepNoStop` instance for `codeWordsAt`. -/
instance sepNoStop_codeWordsAt (pc : BitVec 64) (ws : List (BitVec 32)) :
    SepNoStop (codeWordsAt pc ws) := by
  induction ws generalizing pc with
  | nil => exact sepNoStop_emp
  | cons w ws ih =>
    have : SepNoStop (codeWordsAt (pc + 4#64) ws) := ih (pc + 4#64)
    exact sepNoStop_sepConj (codeWordAt pc w) (codeWordsAt (pc + 4#64) ws)

/-- Split or combine a 64-bit scalar points-to (`ptsToU64`) into two adjacent 32-bit halves (`ptsToU32`). -/
theorem ptsToU64_split32 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU32 addr dq (v.extractLsb' 0 32) ∗ ptsToU32 (addr + 4#64) dq (v.extractLsb' 32 32)) :=
  @ptsToU64G_split32 SepProp worldIpmLogic addr dq v

/-- Split or combine a 128-bit scalar points-to (`ptsToU128`) into two adjacent 64-bit halves (`ptsToU64`). -/
theorem ptsToU128_split64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsToU128 addr dq v =
      (ptsToU64 addr dq (v.extractLsb' 0 64) ∗ ptsToU64 (addr + 8#64) dq (v.extractLsb' 64 64)) :=
  @ptsToU128G_split64 SepProp worldIpmLogic addr dq v

/-- Split or combine a contiguous `ptsTo` byte slice across a three-part append `b1 ++ b2 ++ b3`. -/
theorem ptsTo_split3 {addr : BitVec 64} {dq : Dfrac} {b1 b2 b3 : List (BitVec 8)}
    (h : b1.length + b2.length + b3.length ≤ 2 ^ 64) :
    ptsTo addr dq (b1 ++ b2 ++ b3) =
      (ptsTo addr dq b1 ∗
        ptsTo (addr + BitVec.ofNat 64 b1.length) dq b2 ∗
        ptsTo (addr + BitVec.ofNat 64 (b1.length + b2.length)) dq b3) :=
  @ptsToG_split3 SepProp worldIpmLogic addr dq b1 b2 b3 h

/-- Split `ptsTo addr dq bs` into its length-`n` prefix `bs.take n` and remaining suffix `bs.drop n`. -/
theorem ptsTo_split_prefix {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  @ptsToG_split_prefix SepProp worldIpmLogic addr dq bs n hn hbs

/-- Split `ptsTo addr dq bs` at index `n` into `bs.take n` and `bs.drop n`
    (canonical `AtomSep.ptsTo_split_at` alias of `ptsTo_split_prefix` / `ptsTo_split_at_eq`;
    `protected` to avoid colliding with downstream local helpers under `open AtomSep`). -/
protected theorem ptsTo_split_at {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsTo_split_prefix hn hbs

/-- Reclaim an exclusive 64-bit scalar cell (`ptsToU64 addr .full v`) into `ptsToUninit addr 8`
    via `|==>` (canonical `AtomSep.ptsToU64_to_uninit` alias of
    `AtomSep.IPM.EnvsEntails.ptsToU64_uninit_of_full`; `protected` to avoid colliding with
    downstream local helpers or `AtomSep.IPM.ptsToU64_to_uninit` under `open AtomSep`). -/
protected theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  ptsTo_uninit_of_full addr (leBytes64 v)

/-- Reclaim an exclusive 32-bit scalar cell (`ptsToU32 addr .full v`) into `ptsToUninit addr 4`
    via `|==>` (canonical `AtomSep.ptsToU32_to_uninit` alias of
    `AtomSep.IPM.EnvsEntails.ptsToU32_uninit_of_full`; `protected` to avoid colliding with
    downstream local helpers or `AtomSep.IPM.ptsToU32_to_uninit` under `open AtomSep`). -/
protected theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 :=
  ptsTo_uninit_of_full addr (leBytes32 v)

/-- Split or combine a 16-byte `ptsTo` of two little-endian 64-bit words into two adjacent `ptsToU64` cells. -/
theorem ptsToU64_pair_eq (addr : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    ptsTo addr dq (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr dq v1 ∗ ptsToU64 (addr + 8#64) dq v2) :=
  @ptsToU64G_pair_eq SepProp worldIpmLogic addr dq v1 v2

/-- Combine two adjacent `ptsToU64` cells into a 16-byte `ptsTo` (`ptsToU64_pair_eq.symm`). -/
theorem ptsTo_u64_pair_eq (a : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    (ptsToU64 a dq x ∗ ptsToU64 (a + 8#64) dq y) =
      ptsTo a dq (leBytes64 x ++ leBytes64 y) :=
  @ptsToG_u64_pair_eq SepProp worldIpmLogic a dq x y

/-- Split a 16-byte `ptsTo` of two little-endian 64-bit words into two adjacent `ptsToU64` cells (alias of `ptsToU64_pair_eq`). -/
theorem ptsTo_pair64_split (addr : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    ptsTo addr dq (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr dq v1 ∗ ptsToU64 (addr + 8#64) dq v2) :=
  ptsToU64_pair_eq addr dq v1 v2

/-- Split `ptsTo base dq bs` around byte `idx` (`idx < bs.length`) into its prefix, single byte,
    and suffix. -/
theorem ptsTo_split_byte {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat}
    (hidx : idx < bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take idx) ∗
        ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]] ∗
        ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))) :=
  @ptsToG_split_byte SepProp worldIpmLogic base dq bs idx hidx hbs

/-- Split or combine uninitialized writable memory (`ptsToUninit base (m + n)`) at prefix length
    `m` (`ptsToUninit_add` with explicit `(base m n)` arguments). -/
theorem ptsToUninit_split (base : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit base (m + n) =
      (ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n) :=
  @ptsToUninitG_split SepProp worldIpmLogic base m n h

/-- Split or combine uninitialized writable memory at a `BitVec.ofNat 64` offset `off`, folding
    `(base + ofNat off) + ofNat m` into `base + ofNat (off + m)`. -/
theorem ptsToUninit_split_at (base : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (m + n) =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) :=
  @ptsToUninitG_split_at SepProp worldIpmLogic base off m n h

/-- Peel a leading 32-bit instruction word (`codeWordAt`) from a byte-level `codeAt` assertion. -/
theorem codeAt_cons_word {pc : BitVec 64} {w : BitVec 32} {rest : List (BitVec 8)}
    (hlen : 4 + rest.length ≤ 2 ^ 64) :
    codeAt pc (leBytes32 w ++ rest) = (codeWordAt pc w ∗ codeAt (pc + 4#64) rest) := by
  unfold codeWordAt
  have hlen' : (leBytes32 w).length + rest.length ≤ 2 ^ 64 := hlen
  rw [codeAt_append hlen']
  rfl

/-! ## Downward-Growing AAPCS64 Stack Ownership (`StackBelow`) -/

/-- Exclusive uninitialized downward-growing stack capacity `[sp - cap, sp)` without 64-bit
    underflow (`cap ≤ sp.toNat`). -/
@[expose] def StackBelow (sp : BitVec 64) (cap : Nat) : SepProp :=
  ⌜cap ≤ sp.toNat⌝ ∗ ptsToUninit (sp - BitVec.ofNat 64 cap) cap

/-- `SepNoStop` instance for `StackBelow`. -/
instance sepNoStop_stackBelow (sp : BitVec 64) (cap : Nat) :
    SepNoStop (StackBelow sp cap) := by
  unfold StackBelow
  infer_instance

/-- `SepNoTpidr` instance for `StackBelow`. -/
instance sepNoTpidr_stackBelow (sp : BitVec 64) (cap : Nat) :
    SepNoTpidr (StackBelow sp cap) := by
  unfold StackBelow
  infer_instance

/-- Zero-byte downward stack capacity (`StackBelow sp 0`) simplifies to `emp`. -/
@[simp]
theorem stackBelow_zero (sp : BitVec 64) : StackBelow sp 0 = emp :=
  @stackBelowG_zero SepProp worldIpmLogic sp

/-- Carve out the top `need` bytes `[sp - need, sp)` from `StackBelow sp cap` (`need ≤ cap`),
    leaving the lower unused stack prefix `[sp - cap, sp - need)` as a frameable assertion. -/
theorem stackBelow_split_bottom {sp : BitVec 64} {cap need : Nat} (hle : need ≤ cap) :
    StackBelow sp cap =
      (StackBelow sp need ∗
        (⌜cap ≤ sp.toNat⌝ ∗ ptsToUninit (sp - BitVec.ofNat 64 cap) (cap - need))) :=
  @stackBelowG_split_bottom SepProp worldIpmLogic sp cap need hle

/-- Monotonically shrink `StackBelow` capacity in the affine logic. -/
theorem stackBelow_shrink {sp : BitVec 64} {need cap : Nat} (hle : need ≤ cap) :
    StackBelow sp cap ⊢ StackBelow sp need :=
  @stackBelowG_shrink SepProp worldIpmLogic sp need cap hle

/-- Prologue allocation (`SUB sp, sp, #frame`): splits `StackBelow sp cap` (`frame ≤ cap`) into
    `⌜frame ≤ sp.toNat⌝`, the remaining `StackBelow (sp - frame) (cap - frame)`, and the fresh
    frame `ptsToUninit (sp - frame) frame`. -/
theorem stackBelow_alloc {sp : BitVec 64} {cap frame : Nat} (hle : frame ≤ cap) :
    StackBelow sp cap ⊢
      (⌜frame ≤ sp.toNat⌝ ∗
        StackBelow (sp - BitVec.ofNat 64 frame) (cap - frame) ∗
        ptsToUninit (sp - BitVec.ofNat 64 frame) frame) :=
  @stackBelowG_alloc SepProp worldIpmLogic sp cap frame hle

/-- Epilogue deallocation (`ADD sp, sp, #frame`) over uninitialized frame bytes: propositionally
    reunites `StackBelow (sp - frame) rem` and `ptsToUninit (sp - frame) frame` into
    `StackBelow sp (rem + frame)`. -/
theorem stackBelow_free_uninit {sp : BitVec 64} {rem frame : Nat} (hf : frame ≤ sp.toNat) :
    (StackBelow (sp - BitVec.ofNat 64 frame) rem ∗
      ptsToUninit (sp - BitVec.ofNat 64 frame) frame) =
      StackBelow sp (rem + frame) :=
  @stackBelowG_free_uninit SepProp worldIpmLogic sp rem frame hf

/-- Epilogue deallocation (`ADD sp, sp, #frame`) over initialized `.full` frame bytes: forgets the
    frame contents via `bupd` (`ptsTo_uninit_of_full`) and reunites `StackBelow sp (rem + frame)`. -/
theorem stackBelow_free {sp : BitVec 64} {rem frame : Nat} {bs : List (BitVec 8)}
    (hlen : bs.length = frame) (hf : frame ≤ sp.toNat) :
    (StackBelow (sp - BitVec.ofNat 64 frame) rem ∗
      ptsTo (sp - BitVec.ofNat 64 frame) .full bs) ⊢
      |==> StackBelow sp (rem + frame) :=
  @stackBelowG_free SepProp worldIpmLogic sp rem frame bs hlen hf

end AtomSep
