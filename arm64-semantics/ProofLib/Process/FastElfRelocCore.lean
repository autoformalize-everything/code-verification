/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.FastElfCore
public import ProofLib.Object.ElfSliceRelocCore
public import ProofLib.Pure.Bytes

/-!
# Architecture-Neutral Fast ELF64 Relocation, Slice, & `.symtab` Checkers (`ProofLib.Process.FastElfRelocCore`)

- **Layer / Role**: Untrusted static-linking and ELF64 verification infrastructure
  (`Role::Proof`, zero ISA-specific or `Specs.Dsl` imports).
- **Purpose & Key Exports**:
  1. `AtomId`-indexed lookup (`findById`, `forall_of_findById`, `mem_of_findById`, `AtomIdTree`,
     `forall_of_atomIdTree`).
  2. WHNF-guarded `O(|atom|)` byte/word/relocation primitives (`headWord4`, `drop1`, `drop1B`,
     `drop4`, `drop8`, `relocsNonDecFor`, `fastRelocsNonDecFor`, `dropRelocsBeforeFor`,
     `headRelocAtFor`, `matchWord4AndCont`, `MatchNRes`, `fastMatchN`, `matchLE32AndCont`,
     `matchLE64AndCont`).
  3. `RelocArch`-generic streaming data-atom verifiers (`fastDataBytesSortedFor`,
     `fastDataBytesLoopFor`, `fastDataAtomRealizesSliceFor`, `fastCheckPhdrSliceRODataAtomFor`,
     `fastCheckPhdrBssDataAtomFor`) and pre-parsed `PT_LOAD` witnesses (`ParsedPhdrValidFor`,
     `fastCheckParsedPhdrValidFor`, `fastPhdrMapsWithLoadsFor_eq`, `fastCheckRODataAtomWithLoadsFor`,
     `fastCheckBssAtomWithLoadsFor`).
  4. Pure byte-level ELF64 `.symtab` and `.rodata` segment checkers (`cstrMatches`, `cstrDiffers`,
     `cstrCmp`, `TailTree`, `fastCheckSymbol`, `fastCheckUniqueSym`, `fastCheckUniqueSymsBatch`,
     `fastHasRoSegment`, `fastAllFrozenBelow`)
     and their soundness bridges against `AsmCore.Process.ElfImage.parseFor`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ObjLink

open FastElfCore (withNat withNat_eq withList withList_eq withBV64 withBV64_eq
  fastLen fastLen_eq_length fastLenBytes fastLenBytes_eq_length
  fastDrop fastDrop_eq_drop fastDropBytes fastDropBytes_eq_drop
  d64B d64B_eq drop4B drop4B_eq_drop drop8B drop8B_eq_drop
  fastMatchBytes fastMatchBytes_sound fastMatchBytes_of_prefix fastMatchBytes_isSome_eq_beq
  ParsedPtLoad parsePtLoads parsedEntryMapsFileSlice parsedEntryMapsBssRange
  parsedPtLoadEq parsedPtLoadsEq parsedPtLoadEq_eq_true parsedPtLoadsEq_eq_true
  fastPhdrMapsWithLoads fastElf64HeaderOkFor fastAnyProgramHeaderStep fastAnyProgramHeader)

/-! ## 1. `AtomId`-Indexed Lookup (`findById`, `forall_of_findById`, `AtomIdTree`) -/

/-- Look up the first element of `sup` sharing `idOf x` (`O(|sup|)` `AtomId` comparisons, zero
    `.bytes` unfolding). -/
@[expose] def findById {α : Type} (idOf : α → AtomId) (sup : List α) (x : α) : Option α :=
  sup.find? (fun y => idOf y == idOf x)

/-- Discharge `∀ x ∈ sub, P x` from `∀ x ∈ sup, P x` by checking
    `sub.map some = sub.map (findById idOf sup)`. -/
theorem forall_of_findById {α : Type} {P : α → Prop}
    (idOf : α → AtomId) {sub sup : List α} (hsup : ∀ x ∈ sup, P x)
    (heq : sub.map some = sub.map (findById idOf sup)) :
    ∀ x ∈ sub, P x := by
  induction sub with
  | nil => intro _ h; nomatch h
  | cons a as ih =>
    simp only [List.map_cons, List.cons.injEq] at heq
    intro x hx
    cases hx with
    | head => exact hsup a (List.mem_of_find?_eq_some heq.1.symm)
    | tail _ h => exact ih heq.2 x h

/-- Single-element membership witness via `findById` (`some x = findById idOf sup x` closes by `rfl`). -/
theorem mem_of_findById {α : Type} (idOf : α → AtomId) {x : α} {sup : List α}
    (heq : some x = findById idOf sup x) :
    x ∈ sup :=
  List.mem_of_find?_eq_some heq.symm

/-- Kernel-exposed `Nat` comparison using `Nat.beq` / `Nat.ble` primitives. -/
@[expose] def fastNatCmp (a b : Nat) : Ordering :=
  bif Nat.beq a b then .eq else bif Nat.ble a b then .lt else .gt

/-- Kernel-exposed `(idx, unit.utf8ByteSize)` key comparison on `AtomId`. -/
@[expose] def AtomId.keyCmp (aIdx aLen bIdx bLen : Nat) : Ordering :=
  match fastNatCmp aIdx bIdx with
  | .eq => fastNatCmp aLen bLen
  | ord => ord

/-- Binary search tree keyed by `(id.idx, id.unit.utf8ByteSize)` with an association bucket for
    same-length unit names, enabling `O(log N)` kernel-reducible `rfl` lookup without unfolding
    atom byte payloads. -/
inductive AtomIdTree (α : Type) where
  | empty
  | node (idx ulen : Nat) (bucket : List (String × α)) (left right : AtomIdTree α)
  deriving Repr, Inhabited

@[expose] def bucketFind? {α : Type} (u : String) : List (String × α) → Option α
  | [] => none
  | (k, v) :: rest => bif k == u then some v else bucketFind? u rest

@[expose] def bucketInsert {α : Type} (u : String) (v : α) :
    List (String × α) → List (String × α)
  | [] => [(u, v)]
  | (k, hv) :: rest => bif k == u then (k, hv) :: rest else (k, hv) :: bucketInsert u v rest

@[expose] def BucketAll {α : Type} (P : α → Prop) : List (String × α) → Prop
  | [] => True
  | (_, v) :: rest => P v ∧ BucketAll P rest

private theorem bucketFind?_sound {α : Type} {P : α → Prop} {u : String} :
    ∀ {b : List (String × α)} {x : α}, BucketAll P b → bucketFind? u b = some x → P x
  | [], _, _, h => by cases h
  | (k, v) :: rest, x, ⟨hp, hrest⟩, h => by
    simp only [bucketFind?] at h
    cases hk : (k == u) <;> simp only [hk, Bool.cond_true, Bool.cond_false] at h
    · exact bucketFind?_sound hrest h
    · cases h; exact hp

private theorem bucketAll_insert {α : Type} {P : α → Prop} {u : String} {v : α} (hv : P v) :
    ∀ {b : List (String × α)}, BucketAll P b → BucketAll P (bucketInsert u v b)
  | [], _ => ⟨hv, trivial⟩
  | (k, w) :: rest, ⟨hw, hrest⟩ => by
    simp only [bucketInsert]
    cases (k == u) <;> exact ⟨hw, by first | exact hrest | exact bucketAll_insert hv hrest⟩

/-- Look up `q` in `t` in `O(depth(t))` kernel-reducible `Nat` + `String.beq` steps. -/
@[expose] def AtomIdTree.find? {α : Type} : AtomIdTree α → AtomId → Option α
  | .empty, _ => none
  | .node idx ulen b l r, q =>
    match AtomId.keyCmp q.idx q.unit.utf8ByteSize idx ulen with
    | .lt => l.find? q
    | .eq => bucketFind? q.unit b
    | .gt => r.find? q

/-- Insert `(k, v)` into `t` (`O(depth(t))`; first occurrence wins, matching `List.find?`). -/
@[expose] def AtomIdTree.insert {α : Type} (k : AtomId) (v : α) : AtomIdTree α → AtomIdTree α
  | .empty => .node k.idx k.unit.utf8ByteSize [(k.unit, v)] .empty .empty
  | .node idx ulen b l r =>
    match AtomId.keyCmp k.idx k.unit.utf8ByteSize idx ulen with
    | .lt => .node idx ulen b (l.insert k v) r
    | .eq => .node idx ulen (bucketInsert k.unit v b) l r
    | .gt => .node idx ulen b l (r.insert k v)

/-- Build an `AtomIdTree` from `xs` keyed by `idOf`. -/
@[expose] def AtomIdTree.ofList {α : Type} (idOf : α → AtomId) (xs : List α) : AtomIdTree α :=
  xs.foldl (fun t x => t.insert (idOf x) x) .empty

/-- Predicate holding at every value stored in `t`. -/
@[expose] def AtomIdTree.All {α : Type} (P : α → Prop) : AtomIdTree α → Prop
  | .empty => True
  | .node _ _ b l r => BucketAll P b ∧ l.All P ∧ r.All P

theorem AtomIdTree.find?_sound {α : Type} {P : α → Prop} :
    ∀ {t : AtomIdTree α} {q : AtomId} {x : α},
      t.All P → t.find? q = some x → P x
  | .empty, _, _, _, h => by cases h
  | .node idx ulen b l r, q, x, ⟨hb, hl, hr⟩, h => by
    simp only [AtomIdTree.find?] at h
    cases hcmp : AtomId.keyCmp q.idx q.unit.utf8ByteSize idx ulen <;> simp only [hcmp] at h
    · exact AtomIdTree.find?_sound hl h
    · exact bucketFind?_sound hb h
    · exact AtomIdTree.find?_sound hr h

private theorem AtomIdTree.all_insert {α : Type} {P : α → Prop} {k : AtomId} {v : α}
    (hv : P v) :
    ∀ {t : AtomIdTree α}, t.All P → (t.insert k v).All P
  | .empty, _ => ⟨⟨hv, trivial⟩, trivial, trivial⟩
  | .node idx ulen b l r, ⟨hb, hl, hr⟩ => by
    simp only [AtomIdTree.insert]
    cases AtomId.keyCmp k.idx k.unit.utf8ByteSize idx ulen with
    | lt => exact ⟨hb, AtomIdTree.all_insert hv hl, hr⟩
    | eq => exact ⟨bucketAll_insert hv hb, hl, hr⟩
    | gt => exact ⟨hb, hl, AtomIdTree.all_insert hv hr⟩

private theorem AtomIdTree.all_foldl_insert {α : Type} {P : α → Prop} (idOf : α → AtomId) :
    ∀ (xs : List α) {t : AtomIdTree α},
      t.All P → (∀ x ∈ xs, P x) →
      (xs.foldl (fun acc x => acc.insert (idOf x) x) t).All P
  | [], _, ht, _ => ht
  | x :: xs, _, ht, hxs =>
    AtomIdTree.all_foldl_insert idOf xs
      (AtomIdTree.all_insert (hxs x List.mem_cons_self) ht)
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem AtomIdTree.all_of_forall_mem {α : Type} {P : α → Prop} (idOf : α → AtomId)
    {sup : List α} (hsup : ∀ x ∈ sup, P x) :
    (AtomIdTree.ofList idOf sup).All P :=
  AtomIdTree.all_foldl_insert idOf sup trivial hsup

/-- `O((|sup| + |sub|) log |sup|)` variant of `forall_of_findById` backed by `AtomIdTree`. -/
theorem forall_of_atomIdTree {α : Type} {P : α → Prop}
    (idOf : α → AtomId) {sub : List α} {t : AtomIdTree α}
    (ht : t.All P)
    (heq : sub.map some = sub.map (fun x => t.find? (idOf x))) :
    ∀ x ∈ sub, P x := by
  induction sub with
  | nil => intro _ h; nomatch h
  | cons a as ih =>
    simp only [List.map_cons, List.cons.injEq] at heq
    intro x hx
    cases hx with
    | head => exact AtomIdTree.find?_sound ht heq.1.symm
    | tail _ h => exact ih heq.2 x h

/-! ## 2. WHNF-Guarded Byte, Word, & Relocation-List Primitives -/

noncomputable section

/-- Extract the leading 4 bytes of `xs` as a little-endian 32-bit word via direct `List.rec`. -/
@[expose] def headWord4 (xs : List (BitVec 8)) : BitVec 32 :=
  @List.rec (BitVec 8) (fun _ => BitVec 32) (0#8 ++ 0#8 ++ 0#8 ++ 0#8) (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => BitVec 32) (0#8 ++ 0#8 ++ 0#8 ++ b0) (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => BitVec 32) (0#8 ++ 0#8 ++ b1 ++ b0) (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => BitVec 32) (0#8 ++ b2 ++ b1 ++ b0) (fun b3 _ _ =>
    b3 ++ b2 ++ b1 ++ b0)
  r3) r2) r1) xs

/-- Drop up to 1 element via `List.rec` (`drop1 xs = xs.tail`). -/
@[expose] def drop1 {α : Type} (xs : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun _ t _ => t) xs

/-- Monomorphic `BitVec 8` 1-byte drop (`drop1B xs = xs.tail`). -/
@[expose] def drop1B : List (BitVec 8) → List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun _ t _ => t)

/-- Drop up to 4 elements via `List.rec` (`drop4 xs = xs.drop 4`). -/
@[expose] def drop4 {α : Type} (xs : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun _ r1 _ =>
  @List.rec α (fun _ => List α) [] (fun _ r2 _ =>
  @List.rec α (fun _ => List α) [] (fun _ r3 _ =>
  @List.rec α (fun _ => List α) [] (fun _ r4 _ => r4)
  r3) r2) r1) xs

/-- Drop up to 8 elements (`drop8 xs = xs.drop 8`). -/
@[expose] def drop8 {α : Type} (xs : List α) : List α := drop4 (drop4 xs)

theorem drop1_eq_tail {α : Type} (xs : List α) : drop1 xs = xs.tail := by
  cases xs <;> rfl

theorem drop1B_eq_tail (xs : List (BitVec 8)) : drop1B xs = xs.tail := by
  cases xs <;> rfl

theorem drop4_eq_drop {α : Type} (xs : List α) : drop4 xs = xs.drop 4 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

theorem drop8_eq_drop {α : Type} (xs : List α) : drop8 xs = xs.drop 8 := by
  simp [drop8, drop4_eq_drop, List.drop_drop]

private theorem getD_drop_eq_zero (xs : List (BitVec 8)) (off k : Nat) :
    xs.getD (off + k) 0#8 = (xs.drop off).getD k 0#8 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem word32OfBytesLE_eq_drop_zero (xs : List (BitVec 8)) (off : Nat) :
    AsmCore.word32OfBytesLE xs off = AsmCore.word32OfBytesLE (xs.drop off) 0 := by
  simp only [AsmCore.word32OfBytesLE]
  have h0 : xs.getD off 0#8 = (xs.drop off).getD 0 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [h0, getD_drop_eq_zero xs off 1, getD_drop_eq_zero xs off 2, getD_drop_eq_zero xs off 3]

theorem headWord4_eq_word32_zero (xs : List (BitVec 8)) :
    headWord4 xs = AsmCore.word32OfBytesLE xs 0 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, tail⟩⟩⟩⟩ <;> rfl

theorem headWord4_drop (xs : List (BitVec 8)) (off : Nat) :
    headWord4 (xs.drop off) = AsmCore.word32OfBytesLE xs off := by
  rw [headWord4_eq_word32_zero, ← word32OfBytesLE_eq_drop_zero]

theorem bv8_nat_beq_eq (a b : BitVec 8) :
    Nat.beq a.toFin.val b.toFin.val = (a == b) := by
  cases h : Nat.beq a.toFin.val b.toFin.val
  · symm; rw [beq_eq_false_iff_ne]; intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  · symm; rw [beq_iff_eq]; exact BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))

theorem bv32_nat_beq_eq (a b : BitVec 32) :
    Nat.beq a.toFin.val b.toFin.val = (a == b) := by
  cases h : Nat.beq a.toFin.val b.toFin.val
  · symm; rw [beq_eq_false_iff_ne]; intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  · symm; rw [beq_iff_eq]; exact BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))

theorem bool_rec_false_eq_and (c b : Bool) :
    @Bool.rec (fun _ => Bool) false b c = (c && b) := by
  cases c <;> rfl

theorem nat_lt_of_blt_eq_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem nat_blt_eq_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-- Check whether `relocs` is sorted in non-decreasing byte-offset order. -/
@[expose] def relocsNonDecFor {RK : Type} (arch : RelocArch RK) : List arch.RelocSite → Bool :=
  @List.rec arch.RelocSite (fun _ => Bool) true
    (fun r1 rest ih =>
      @List.rec arch.RelocSite (fun _ => Bool) true
        (fun r2 _ _ =>
          @Bool.rec (fun _ => Bool) false ih (Nat.ble (arch.relOffset r1) (arch.relOffset r2)))
        rest)

/-- Step result for block-strided non-decreasing relocation-offset verification. -/
inductive RelocsNonDecResFor (RS : Type) where
  | fail
  | done
  | more (prevOff : Nat) (rest : List RS)

@[expose] def relocsNonDecFromRawFor {RK : Type} (arch : RelocArch RK) :
    List arch.RelocSite → Nat → Bool :=
  @List.rec arch.RelocSite (fun _ => Nat → Bool) (fun _ => true)
    (fun r _ ih prevOff =>
      withNat (arch.relOffset r) fun roff =>
      @Bool.rec (fun _ => Bool) false (ih roff) (Nat.ble prevOff roff))

@[expose] def relocsNonDecStep1For {RK : Type} (arch : RelocArch RK) (prevOff : Nat)
    (cur : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite :=
  @List.rec arch.RelocSite (fun _ => RelocsNonDecResFor arch.RelocSite)
    RelocsNonDecResFor.done
    (fun r rest _ =>
      withNat (arch.relOffset r) fun roff =>
      @Bool.rec (fun _ => RelocsNonDecResFor arch.RelocSite)
        RelocsNonDecResFor.fail
        (RelocsNonDecResFor.more roff rest)
        (Nat.ble prevOff roff))
    cur

@[expose] def pairRelocsNonDecFor {RS : Type}
    (step : Nat → List RS → RelocsNonDecResFor RS)
    (prevOff : Nat) (cur : List RS) : RelocsNonDecResFor RS :=
  @RelocsNonDecResFor.rec RS (fun _ => RelocsNonDecResFor RS)
    RelocsNonDecResFor.fail
    RelocsNonDecResFor.done
    (fun prev' rest => step prev' rest)
    (step prevOff cur)

@[expose] def relocsNonDec2For     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDecStep1For arch) p c
@[expose] def relocsNonDec4For     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec2For arch) p c
@[expose] def relocsNonDec8For     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec4For arch) p c
@[expose] def relocsNonDec16For    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec8For arch) p c
@[expose] def relocsNonDec32For    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec16For arch) p c
@[expose] def relocsNonDec64For    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec32For arch) p c
@[expose] def relocsNonDec128For   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec64For arch) p c
@[expose] def relocsNonDec256For   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec128For arch) p c
@[expose] def relocsNonDec512For   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec256For arch) p c
@[expose] def relocsNonDec1024For  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec512For arch) p c
@[expose] def relocsNonDec2048For  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec1024For arch) p c
@[expose] def relocsNonDec4096For  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec2048For arch) p c
@[expose] def relocsNonDec8192For  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec4096For arch) p c
@[expose] def relocsNonDec16384For {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec8192For arch) p c
@[expose] def relocsNonDec32768For {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec16384For arch) p c
@[expose] def relocsNonDec65536For {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : RelocsNonDecResFor arch.RelocSite := pairRelocsNonDecFor (relocsNonDec32768For arch) p c

@[expose] def iterRelocsNonDecFor {RS : Type}
    (step : Nat → List RS → RelocsNonDecResFor RS) :
    Nat → Nat → List RS → RelocsNonDecResFor RS :=
  @Nat.rec (fun _ => Nat → List RS → RelocsNonDecResFor RS)
    (fun prevOff cur => RelocsNonDecResFor.more prevOff cur)
    (fun _ ih prevOff cur =>
      @RelocsNonDecResFor.rec RS (fun _ => RelocsNonDecResFor RS)
        RelocsNonDecResFor.fail
        RelocsNonDecResFor.done
        (fun prev' rest => ih prev' rest)
        (step prevOff cur))

/-- Bounded-depth block-strided mirror of `relocsNonDecFor` (`O(log |relocs|)` kernel stack depth
    up to 16M relocations). -/
@[expose] def fastRelocsNonDecFor {RK : Type} (arch : RelocArch RK) (rs : List arch.RelocSite) : Bool :=
  @RelocsNonDecResFor.rec arch.RelocSite (fun _ => Bool) false true
    (fun prev' rest => relocsNonDecFromRawFor arch rest prev')
    (@RelocsNonDecResFor.rec arch.RelocSite (fun _ => RelocsNonDecResFor arch.RelocSite)
      RelocsNonDecResFor.fail RelocsNonDecResFor.done
      (fun p1 r1 =>
        @RelocsNonDecResFor.rec arch.RelocSite (fun _ => RelocsNonDecResFor arch.RelocSite)
          RelocsNonDecResFor.fail RelocsNonDecResFor.done
          (fun p2 r2 =>
            @RelocsNonDecResFor.rec arch.RelocSite (fun _ => RelocsNonDecResFor arch.RelocSite)
              RelocsNonDecResFor.fail RelocsNonDecResFor.done
              (fun p3 r3 => iterRelocsNonDecFor (relocsNonDec65536For arch) 256 p3 r3)
              (relocsNonDec4096For arch p2 r2))
          (relocsNonDec256For arch p1 r1))
      (relocsNonDec16For arch 0 rs))

private def finishRelocsNonDecFor {RK : Type} (arch : RelocArch RK)
    (res : RelocsNonDecResFor arch.RelocSite) : Bool :=
  @RelocsNonDecResFor.rec arch.RelocSite (fun _ => Bool) false true
    (fun prevOff rest => relocsNonDecFromRawFor arch rest prevOff) res

private theorem relocsNonDecStep1For_finish {RK : Type} (arch : RelocArch RK) (prevOff : Nat)
    (cur : List arch.RelocSite) :
    finishRelocsNonDecFor arch (relocsNonDecStep1For arch prevOff cur) =
      relocsNonDecFromRawFor arch cur prevOff := by
  cases cur with
  | nil => rfl
  | cons r rest =>
    change finishRelocsNonDecFor arch (withNat (arch.relOffset r) fun roff =>
        @Bool.rec (fun _ => RelocsNonDecResFor arch.RelocSite) RelocsNonDecResFor.fail
          (RelocsNonDecResFor.more roff rest) (Nat.ble prevOff roff)) =
      withNat (arch.relOffset r) (fun roff =>
        @Bool.rec (fun _ => Bool) false (relocsNonDecFromRawFor arch rest roff) (Nat.ble prevOff roff))
    simp only [withNat_eq]
    cases Nat.ble prevOff (arch.relOffset r) <;> rfl

private theorem pairRelocsNonDecFor_finish {RK : Type} {arch : RelocArch RK}
    {step : Nat → List arch.RelocSite → RelocsNonDecResFor arch.RelocSite}
    (hstep : ∀ p c, finishRelocsNonDecFor arch (step p c) = relocsNonDecFromRawFor arch c p)
    (p : Nat) (c : List arch.RelocSite) :
    finishRelocsNonDecFor arch (pairRelocsNonDecFor step p c) = relocsNonDecFromRawFor arch c p := by
  unfold pairRelocsNonDecFor
  have h1 := hstep p c
  cases hs : step p c with
  | fail => simpa [hs, finishRelocsNonDecFor] using h1
  | done => simpa [hs, finishRelocsNonDecFor] using h1
  | more p' r' =>
    rw [hs] at h1
    exact (hstep p' r').trans h1

private theorem relocsNonDec2For_finish     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec2For arch p c)     = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDecStep1For_finish arch) p c
private theorem relocsNonDec4For_finish     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec4For arch p c)     = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec2For_finish arch) p c
private theorem relocsNonDec8For_finish     {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec8For arch p c)     = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec4For_finish arch) p c
private theorem relocsNonDec16For_finish    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec16For arch p c)    = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec8For_finish arch) p c
private theorem relocsNonDec32For_finish    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec32For arch p c)    = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec16For_finish arch) p c
private theorem relocsNonDec64For_finish    {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec64For arch p c)    = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec32For_finish arch) p c
private theorem relocsNonDec128For_finish   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec128For arch p c)   = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec64For_finish arch) p c
private theorem relocsNonDec256For_finish   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec256For arch p c)   = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec128For_finish arch) p c
private theorem relocsNonDec512For_finish   {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec512For arch p c)   = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec256For_finish arch) p c
private theorem relocsNonDec1024For_finish  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec1024For arch p c)  = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec512For_finish arch) p c
private theorem relocsNonDec2048For_finish  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec2048For arch p c)  = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec1024For_finish arch) p c
private theorem relocsNonDec4096For_finish  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec4096For arch p c)  = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec2048For_finish arch) p c
private theorem relocsNonDec8192For_finish  {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec8192For arch p c)  = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec4096For_finish arch) p c
private theorem relocsNonDec16384For_finish {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec16384For arch p c) = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec8192For_finish arch) p c
private theorem relocsNonDec32768For_finish {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec32768For arch p c) = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec16384For_finish arch) p c
private theorem relocsNonDec65536For_finish {RK : Type} (arch : RelocArch RK) (p : Nat) (c : List arch.RelocSite) : finishRelocsNonDecFor arch (relocsNonDec65536For arch p c) = relocsNonDecFromRawFor arch c p := pairRelocsNonDecFor_finish (relocsNonDec32768For_finish arch) p c

private theorem iterRelocsNonDecFor_finish {RK : Type} {arch : RelocArch RK}
    {step : Nat → List arch.RelocSite → RelocsNonDecResFor arch.RelocSite}
    (hstep : ∀ p c, finishRelocsNonDecFor arch (step p c) = relocsNonDecFromRawFor arch c p) :
    ∀ (n p : Nat) (c : List arch.RelocSite),
      finishRelocsNonDecFor arch (iterRelocsNonDecFor step n p c) = relocsNonDecFromRawFor arch c p
  | 0, _, _ => rfl
  | n + 1, p, c => by
    change finishRelocsNonDecFor arch (@RelocsNonDecResFor.rec arch.RelocSite
      (fun _ => RelocsNonDecResFor arch.RelocSite)
      RelocsNonDecResFor.fail RelocsNonDecResFor.done
      (fun p' r' => iterRelocsNonDecFor step n p' r') (step p c)) = relocsNonDecFromRawFor arch c p
    have h1 := hstep p c
    cases hs : step p c with
    | fail => simpa [hs, finishRelocsNonDecFor] using h1
    | done => simpa [hs, finishRelocsNonDecFor] using h1
    | more p' r' =>
      rw [hs] at h1
      exact (iterRelocsNonDecFor_finish hstep n p' r').trans h1

private theorem relocsNonDecFromRawFor_eq_relocsNonDecFor {RK : Type} (arch : RelocArch RK) :
    ∀ (r : arch.RelocSite) (rs : List arch.RelocSite),
      relocsNonDecFromRawFor arch rs (arch.relOffset r) = relocsNonDecFor arch (r :: rs)
  | _, [] => rfl
  | r1, r2 :: rs => by
    change withNat (arch.relOffset r2) (fun roff =>
        @Bool.rec (fun _ => Bool) false (relocsNonDecFromRawFor arch rs roff)
          (Nat.ble (arch.relOffset r1) roff)) =
      @Bool.rec (fun _ => Bool) false (relocsNonDecFor arch (r2 :: rs))
        (Nat.ble (arch.relOffset r1) (arch.relOffset r2))
    rw [withNat_eq, relocsNonDecFromRawFor_eq_relocsNonDecFor arch r2 rs]

private theorem relocsNonDecFromRawFor_zero_eq {RK : Type} (arch : RelocArch RK)
    (rs : List arch.RelocSite) :
    relocsNonDecFromRawFor arch rs 0 = relocsNonDecFor arch rs := by
  cases rs with
  | nil => rfl
  | cons r rest =>
    change withNat (arch.relOffset r) (fun roff =>
        @Bool.rec (fun _ => Bool) false (relocsNonDecFromRawFor arch rest roff) (Nat.ble 0 roff)) =
      relocsNonDecFor arch (r :: rest)
    rw [withNat_eq, Nat.ble_eq_true_of_le (Nat.zero_le _)]
    exact relocsNonDecFromRawFor_eq_relocsNonDecFor arch r rest

theorem fastRelocsNonDecFor_eq {RK : Type} (arch : RelocArch RK) (rs : List arch.RelocSite) :
    fastRelocsNonDecFor arch rs = relocsNonDecFor arch rs := by
  rw [← relocsNonDecFromRawFor_zero_eq]
  change finishRelocsNonDecFor arch _ = _
  have h1 := relocsNonDec16For_finish arch 0 rs
  cases hs1 : relocsNonDec16For arch 0 rs with
  | fail => simpa [hs1, finishRelocsNonDecFor] using h1
  | done => simpa [hs1, finishRelocsNonDecFor] using h1
  | more p1 r1 =>
    rw [hs1] at h1
    dsimp only
    have h2 := relocsNonDec256For_finish arch p1 r1
    cases hs2 : relocsNonDec256For arch p1 r1 with
    | fail => simpa [hs2, finishRelocsNonDecFor] using h2.trans h1
    | done => simpa [hs2, finishRelocsNonDecFor] using h2.trans h1
    | more p2 r2 =>
      rw [hs2] at h2
      dsimp only
      have h3 := relocsNonDec4096For_finish arch p2 r2
      cases hs3 : relocsNonDec4096For arch p2 r2 with
      | fail => simpa [hs3, finishRelocsNonDecFor] using h3.trans (h2.trans h1)
      | done => simpa [hs3, finishRelocsNonDecFor] using h3.trans (h2.trans h1)
      | more p3 r3 =>
        rw [hs3] at h3
        dsimp only
        exact (iterRelocsNonDecFor_finish (relocsNonDec65536For_finish arch) 256 p3 r3).trans
          (h3.trans (h2.trans h1))

/-- Drop leading relocations with `arch.relOffset r < minOff`. -/
@[expose] def dropRelocsBeforeFor {RK : Type} (arch : RelocArch RK) (minOff : Nat) :
    List arch.RelocSite → List arch.RelocSite :=
  @List.rec arch.RelocSite (fun _ => List arch.RelocSite) []
    (fun r rs ih =>
      @Bool.rec (fun _ => List arch.RelocSite) (r :: rs) ih (Nat.blt (arch.relOffset r) minOff))

/-- `O(1)` head relocation lookup at `off` on a `dropRelocsBeforeFor arch off`-trimmed list. -/
@[expose] def headRelocAtFor {RK : Type} (arch : RelocArch RK) (off : Nat) :
    List arch.RelocSite → Option arch.RelocSite :=
  @List.rec arch.RelocSite (fun _ => Option arch.RelocSite) none
    (fun r _ _ =>
      @Bool.rec (fun _ => Option arch.RelocSite) none (some r) (Nat.beq (arch.relOffset r) off))

theorem relocsNonDecFor_tail {RK : Type} {arch : RelocArch RK} :
    ∀ {r : arch.RelocSite} {rs : List arch.RelocSite},
      relocsNonDecFor arch (r :: rs) = true → relocsNonDecFor arch rs = true
  | _, [], _ => rfl
  | r1, r2 :: _, h => by
    change @Bool.rec (fun _ => Bool) false (relocsNonDecFor arch (r2 :: _))
        (Nat.ble (arch.relOffset r1) (arch.relOffset r2)) = true at h
    cases hle : Nat.ble (arch.relOffset r1) (arch.relOffset r2)
    · rw [hle] at h; cases h
    · rw [hle] at h; exact h

theorem relocSiteAtFor_eq_none_of_lt_head {RK : Type} {arch : RelocArch RK} :
    ∀ {r : arch.RelocSite} {rs : List arch.RelocSite} {off : Nat},
      relocsNonDecFor arch (r :: rs) = true → off < arch.relOffset r →
      relocSiteAtFor arch (r :: rs) off = none
  | r, [], off, _, hlt => by
    simp only [relocSiteAtFor, List.find?_cons, List.find?_nil]
    have hne : (arch.relOffset r == off) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hne]
  | r1, r2 :: rs, off, hnd, hlt => by
    change @Bool.rec (fun _ => Bool) false (relocsNonDecFor arch (r2 :: rs))
        (Nat.ble (arch.relOffset r1) (arch.relOffset r2)) = true at hnd
    cases hle : Nat.ble (arch.relOffset r1) (arch.relOffset r2)
    · rw [hle] at hnd; cases hnd
    · rw [hle] at hnd
      have h12 : arch.relOffset r1 ≤ arch.relOffset r2 := Nat.le_of_ble_eq_true hle
      have hne : (arch.relOffset r1 == off) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [relocSiteAtFor, List.find?_cons, hne]
      exact relocSiteAtFor_eq_none_of_lt_head hnd (by omega)

theorem relocSiteAtFor_dropRelocsBeforeFor {RK : Type} {arch : RelocArch RK}
    {minOff q : Nat} (hq : minOff ≤ q) :
    ∀ (rs : List arch.RelocSite),
      relocSiteAtFor arch (dropRelocsBeforeFor arch minOff rs) q = relocSiteAtFor arch rs q
  | [] => rfl
  | r :: rs => by
    change relocSiteAtFor arch (@Bool.rec (fun _ => List arch.RelocSite) (r :: rs)
        (dropRelocsBeforeFor arch minOff rs) (Nat.blt (arch.relOffset r) minOff)) q =
      relocSiteAtFor arch (r :: rs) q
    cases hlt : Nat.blt (arch.relOffset r) minOff
    · rfl
    · have hrlt : arch.relOffset r < minOff := nat_lt_of_blt_eq_true hlt
      have hne : (arch.relOffset r == q) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [relocSiteAtFor, List.find?_cons, hne]
      exact relocSiteAtFor_dropRelocsBeforeFor hq rs

theorem dropRelocsBeforeFor_idem_le {RK : Type} {arch : RelocArch RK}
    {a b : Nat} (hab : a ≤ b) :
    ∀ (rs : List arch.RelocSite),
      dropRelocsBeforeFor arch b (dropRelocsBeforeFor arch a rs) = dropRelocsBeforeFor arch b rs
  | [] => rfl
  | r :: rs => by
    change dropRelocsBeforeFor arch b (@Bool.rec (fun _ => List arch.RelocSite) (r :: rs)
        (dropRelocsBeforeFor arch a rs) (Nat.blt (arch.relOffset r) a)) = _
    cases ha : Nat.blt (arch.relOffset r) a
    · rfl
    · have hra : arch.relOffset r < a := nat_lt_of_blt_eq_true ha
      have hb : Nat.blt (arch.relOffset r) b = true := nat_blt_eq_true_of_lt (by omega)
      rw [dropRelocsBeforeFor_idem_le hab rs]
      change _ = @Bool.rec (fun _ => List arch.RelocSite) (r :: rs)
        (dropRelocsBeforeFor arch b rs) (Nat.blt (arch.relOffset r) b)
      rw [hb]

theorem relocsNonDecFor_dropRelocsBeforeFor {RK : Type} (arch : RelocArch RK) (minOff : Nat) :
    ∀ {rs : List arch.RelocSite},
      relocsNonDecFor arch rs = true → relocsNonDecFor arch (dropRelocsBeforeFor arch minOff rs) = true
  | [], _ => rfl
  | r :: rs, h => by
    change relocsNonDecFor arch (@Bool.rec (fun _ => List arch.RelocSite) (r :: rs)
        (dropRelocsBeforeFor arch minOff rs) (Nat.blt (arch.relOffset r) minOff)) = true
    cases Nat.blt (arch.relOffset r) minOff
    · exact h
    · exact relocsNonDecFor_dropRelocsBeforeFor arch minOff (relocsNonDecFor_tail h)

theorem head_ge_of_dropRelocsBeforeFor {RK : Type} {arch : RelocArch RK} {minOff : Nat} :
    ∀ {rs : List arch.RelocSite} {r : arch.RelocSite} {rest : List arch.RelocSite},
      dropRelocsBeforeFor arch minOff rs = r :: rest → minOff ≤ arch.relOffset r
  | [], _, _, h => by cases h
  | r0 :: rs0, r, rest, h => by
    change @Bool.rec (fun _ => List arch.RelocSite) (r0 :: rs0)
        (dropRelocsBeforeFor arch minOff rs0) (Nat.blt (arch.relOffset r0) minOff) = r :: rest at h
    cases hlt : Nat.blt (arch.relOffset r0) minOff
    · rw [hlt] at h
      injection h with hr _
      subst hr
      exact Nat.not_lt.mp (fun hc => by
        rw [nat_blt_eq_true_of_lt hc] at hlt; cases hlt)
    · rw [hlt] at h
      exact head_ge_of_dropRelocsBeforeFor h

theorem headRelocAtFor_dropRelocsBeforeFor_eq {RK : Type} {arch : RelocArch RK}
    {off : Nat} {rs : List arch.RelocSite}
    (hnd : relocsNonDecFor arch rs = true) :
    headRelocAtFor arch off (dropRelocsBeforeFor arch off rs) = relocSiteAtFor arch rs off := by
  rw [← relocSiteAtFor_dropRelocsBeforeFor (Nat.le_refl off) rs]
  have hnd' := relocsNonDecFor_dropRelocsBeforeFor arch off hnd
  cases hd : dropRelocsBeforeFor arch off rs with
  | nil => rfl
  | cons r rest =>
    have hge : off ≤ arch.relOffset r := head_ge_of_dropRelocsBeforeFor hd
    rw [hd] at hnd'
    change @Bool.rec (fun _ => Option arch.RelocSite) none (some r) (Nat.beq (arch.relOffset r) off) =
      relocSiteAtFor arch (r :: rest) off
    cases hbeq : Nat.beq (arch.relOffset r) off
    · have hne : arch.relOffset r ≠ off := fun heq => by
        subst heq; rw [Nat.beq_refl] at hbeq; cases hbeq
      exact (relocSiteAtFor_eq_none_of_lt_head hnd' (by omega)).symm
    · have heq : arch.relOffset r = off := Nat.eq_of_beq_eq_true hbeq
      simp [relocSiteAtFor, heq]

/-! ## 3. WHNF-Guarded 4-Byte & Exact-`n` Byte Matchers -/

theorem word32_zero_beq_eq_take4_beq {cs es : List (BitVec 8)}
    (hcs : 4 ≤ cs.length) (hes : 4 ≤ es.length) :
    (AsmCore.word32OfBytesLE es 0 == AsmCore.word32OfBytesLE cs 0) =
      (es.take 4 == cs.take 4) := by
  have h1 : AsmCore.leBytes32 (AsmCore.word32OfBytesLE cs 0) = cs.take 4 := by
    simpa using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := cs) (off := 0) hcs
  have h2 : AsmCore.leBytes32 (AsmCore.word32OfBytesLE es 0) = es.take 4 := by
    simpa using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := es) (off := 0) hes
  cases hw : (AsmCore.word32OfBytesLE es 0 == AsmCore.word32OfBytesLE cs 0)
  · symm; rw [beq_eq_false_iff_ne]; intro ht
    have hweq : AsmCore.word32OfBytesLE es 0 = AsmCore.word32OfBytesLE cs 0 := by
      have h := congrArg (fun bs => AsmCore.word32OfBytesLE bs 0) ht
      rw [← h2, ← h1, AtomSep.Pure.word32OfBytesLE_leBytes32,
          AtomSep.Pure.word32OfBytesLE_leBytes32] at h
      exact h
    rw [beq_eq_false_iff_ne] at hw; exact hw hweq
  · symm; rw [beq_iff_eq]
    rw [beq_iff_eq] at hw
    rw [← h2, ← h1, hw]

theorem list_beq_split4 {cs es : List (BitVec 8)}
    (hcs : 4 ≤ cs.length) (hes : 4 ≤ es.length) :
    ((es.take 4 == cs.take 4) && (es.drop 4 == cs.drop 4)) = (es == cs) := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, cs4⟩⟩⟩⟩ <;> try (simp at hcs; done)
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es4⟩⟩⟩⟩ <;> try (simp at hes; done)
  change ((e0 == c0 && (e1 == c1 && (e2 == c2 && (e3 == c3 && true)))) && (es4 == cs4)) =
    (e0 == c0 && (e1 == c1 && (e2 == c2 && (e3 == c3 && (es4 == cs4)))))
  cases (e0 == c0) <;> cases (e1 == c1) <;> cases (e2 == c2) <;>
    cases (e3 == c3) <;> cases (es4 == cs4) <;> rfl

/-- Peel and compare 4 unrelocated bytes of `cs` and `es` via closed `List.rec` + `Bool.rec`. -/
@[expose] def matchWord4AndCont (cs es : List (BitVec 8))
    (k : List (BitVec 8) → List (BitVec 8) → Bool) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) false (fun c0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun c1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun c2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun c3 cs4 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun e0 s1 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun e1 s2 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun e2 s3 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun e3 es4 _ =>
    @Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false
          (@Bool.rec (fun _ => Bool) false
            (k cs4 es4)
            (Nat.beq e3.toFin.val c3.toFin.val))
          (Nat.beq e2.toFin.val c2.toFin.val))
        (Nat.beq e1.toFin.val c1.toFin.val))
      (Nat.beq e0.toFin.val c0.toFin.val))
  s3) s2) s1) es)
  r3) r2) r1) cs

theorem matchWord4AndCont_eq {cs es : List (BitVec 8)}
    (k : List (BitVec 8) → List (BitVec 8) → Bool)
    (hcs : 4 ≤ cs.length) (hes : 4 ≤ es.length) :
    matchWord4AndCont cs es k =
      ((AsmCore.word32OfBytesLE es 0 == AsmCore.word32OfBytesLE cs 0) &&
        k (cs.drop 4) (es.drop 4)) := by
  rw [word32_zero_beq_eq_take4_beq hcs hes]
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, cs4⟩⟩⟩⟩ <;> try (simp at hcs; done)
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es4⟩⟩⟩⟩ <;> try (simp at hes; done)
  change @Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool) false
          (@Bool.rec (fun _ => Bool) false (k cs4 es4)
            (Nat.beq e3.toFin.val c3.toFin.val))
          (Nat.beq e2.toFin.val c2.toFin.val))
        (Nat.beq e1.toFin.val c1.toFin.val))
      (Nat.beq e0.toFin.val c0.toFin.val) =
    ((e0 == c0 && (e1 == c1 && (e2 == c2 && (e3 == c3 && true)))) && k cs4 es4)
  rw [bv8_nat_beq_eq, bv8_nat_beq_eq, bv8_nat_beq_eq, bv8_nat_beq_eq]
  cases (e0 == c0) <;> cases (e1 == c1) <;> cases (e2 == c2) <;> cases (e3 == c3) <;> rfl

/-- Step result for bounded-depth exact-`n` byte-prefix matching between `atomRest` and `sliceRest`. -/
inductive MatchNRes where
  | fail
  | ok (ar sr : List (BitVec 8))

local macro "matchN1B%" a:term:max r:term:max k:term:max : term =>
  `(@List.rec (BitVec 8) (fun _ => MatchNRes)
      MatchNRes.fail
      (fun x a' _ =>
        @List.rec (BitVec 8) (fun _ => MatchNRes)
          MatchNRes.fail
          (fun y r' _ =>
            @Bool.rec (fun _ => MatchNRes)
              MatchNRes.fail
              ($k a' r')
              (Nat.beq y.toFin.val x.toFin.val))
          $r)
      $a)

/-- Exact-`n` byte-prefix matcher compiled directly to `Nat.rec` + `List.rec` + `Bool.rec`. -/
@[expose] def matchN1Iter : Nat → List (BitVec 8) → List (BitVec 8) → MatchNRes :=
  @Nat.rec (fun _ => List (BitVec 8) → List (BitVec 8) → MatchNRes)
    (fun a r => MatchNRes.ok a r)
    (fun _ ih a r => matchN1B% a r ih)

/-- Unrolled 8-byte exact matcher for literal runs between data relocations. -/
@[expose] def matchN8B (a r : List (BitVec 8)) : MatchNRes :=
  matchN1B% a r (fun a1 r1 =>
  matchN1B% a1 r1 (fun a2 r2 =>
  matchN1B% a2 r2 (fun a3 r3 =>
  matchN1B% a3 r3 (fun a4 r4 =>
  matchN1B% a4 r4 (fun a5 r5 =>
  matchN1B% a5 r5 (fun a6 r6 =>
  matchN1B% a6 r6 (fun a7 r7 =>
  matchN1B% a7 r7 (fun a8 r8 => MatchNRes.ok a8 r8))))))))

/-- Sequence an exact-length matcher twice while forcing the midpoint to WHNF via `MatchNRes.rec`. -/
@[expose] def pairMatchN (step : List (BitVec 8) → List (BitVec 8) → MatchNRes)
    (a r : List (BitVec 8)) : MatchNRes :=
  @MatchNRes.rec (fun _ => MatchNRes)
    MatchNRes.fail
    (fun a' r' => step a' r')
    (step a r)

@[expose] def matchN16B    (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN8B a r
@[expose] def matchN32B    (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN16B a r
@[expose] def matchN64B    (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN32B a r
@[expose] def matchN128B   (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN64B a r
@[expose] def matchN256B   (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN128B a r
@[expose] def matchN512B   (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN256B a r
@[expose] def matchN1024B  (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN512B a r
@[expose] def matchN2048B  (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN1024B a r
@[expose] def matchN4096B  (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN2048B a r
@[expose] def matchN8192B  (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN4096B a r
@[expose] def matchN16384B (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN8192B a r
@[expose] def matchN32768B (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN16384B a r
@[expose] def matchN65536B (a r : List (BitVec 8)) : MatchNRes := pairMatchN matchN32768B a r

/-- Iterate an exact-length matcher `m` times via `Nat.rec`, forcing each block boundary to WHNF. -/
@[expose] def iterMatchN (step : List (BitVec 8) → List (BitVec 8) → MatchNRes) :
    Nat → List (BitVec 8) → List (BitVec 8) → MatchNRes :=
  @Nat.rec (fun _ => List (BitVec 8) → List (BitVec 8) → MatchNRes)
    (fun a r => MatchNRes.ok a r)
    (fun _ ih a r =>
      @MatchNRes.rec (fun _ => MatchNRes)
        MatchNRes.fail
        (fun a' r' => ih a' r')
        (step a r))

/-- Bounded-depth exact-`n` byte matcher with fast paths for `n = 0`, `n = 8`, `n < 32`, and
    block-strided `O(log n)` depth (`64 KiB / 4 KiB / 256 B / 32 B / 1 B`). -/
@[expose] def fastMatchN (n : Nat) (a r : List (BitVec 8)) : MatchNRes :=
  @Bool.rec (fun _ => MatchNRes)
    (@MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail
      (fun a0 r0 =>
        withNat (n % 65536) fun rem0 =>
        @MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail
          (fun a1 r1 =>
            withNat (rem0 % 4096) fun rem1 =>
            @MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail
              (fun a2 r2 =>
                withNat (rem1 % 256) fun rem2 =>
                @MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail
                  (fun a3 r3 => matchN1Iter (rem2 % 32) a3 r3)
                  (iterMatchN matchN32B (rem2 / 32) a2 r2))
              (iterMatchN matchN256B (rem1 / 256) a1 r1))
          (iterMatchN matchN4096B (rem0 / 4096) a0 r0))
      (iterMatchN matchN65536B (n / 65536) a r))
    (@Bool.rec (fun _ => MatchNRes)
      (@Bool.rec (fun _ => MatchNRes)
        (matchN1Iter n a r)
        (matchN8B a r)
        (Nat.beq n 8))
      (MatchNRes.ok a r)
      (Nat.beq n 0))
    (Nat.blt n 32)

private def bindMatchN (res : MatchNRes) (k : List (BitVec 8) → List (BitVec 8) → MatchNRes) :
    MatchNRes :=
  @MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail k res

private theorem matchN1Iter_add :
    ∀ (m n : Nat) (a r : List (BitVec 8)),
      bindMatchN (matchN1Iter m a r) (matchN1Iter n) = matchN1Iter (m + n) a r
  | 0, _, _, _ => by rw [Nat.zero_add]; rfl
  | m + 1, n, [], _ => by rw [show m + 1 + n = (m + n) + 1 by omega]; rfl
  | m + 1, n, _ :: _, [] => by rw [show m + 1 + n = (m + n) + 1 by omega]; rfl
  | m + 1, n, x :: a', y :: r' => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    change bindMatchN (@Bool.rec (fun _ => MatchNRes) MatchNRes.fail (matchN1Iter m a' r')
        (Nat.beq y.toFin.val x.toFin.val)) (matchN1Iter n) =
      @Bool.rec (fun _ => MatchNRes) MatchNRes.fail (matchN1Iter (m + n) a' r')
        (Nat.beq y.toFin.val x.toFin.val)
    cases Nat.beq y.toFin.val x.toFin.val
    · rfl
    · exact matchN1Iter_add m n a' r'

private theorem matchN1B_eq_succ {k : List (BitVec 8) → List (BitVec 8) → MatchNRes} {n : Nat}
    (hk : ∀ a r, k a r = matchN1Iter n a r) (a r : List (BitVec 8)) :
    matchN1B% a r k = matchN1Iter (n + 1) a r := by
  cases a with
  | nil => rfl
  | cons x a' =>
    cases r with
    | nil => rfl
    | cons y r' =>
      change @Bool.rec (fun _ => MatchNRes) MatchNRes.fail (k a' r')
          (Nat.beq y.toFin.val x.toFin.val) =
        @Bool.rec (fun _ => MatchNRes) MatchNRes.fail (matchN1Iter n a' r')
          (Nat.beq y.toFin.val x.toFin.val)
      cases Nat.beq y.toFin.val x.toFin.val
      · rfl
      · exact hk a' r'

private theorem matchN8B_eq (a r : List (BitVec 8)) : matchN8B a r = matchN1Iter 8 a r := by
  unfold matchN8B
  repeat apply matchN1B_eq_succ; intro _ _
  rfl

private theorem pairMatchN_eq {step : List (BitVec 8) → List (BitVec 8) → MatchNRes} {k : Nat}
    (hstep : ∀ a r, step a r = matchN1Iter k a r) (a r : List (BitVec 8)) :
    pairMatchN step a r = matchN1Iter (2 * k) a r := by
  change bindMatchN (step a r) step = matchN1Iter (2 * k) a r
  have hfun : step = matchN1Iter k := funext fun x => funext (hstep x)
  rw [hfun, matchN1Iter_add, show k + k = 2 * k by omega]

private theorem matchN16B_eq    (a r : List (BitVec 8)) : matchN16B a r    = matchN1Iter 16 a r    := pairMatchN_eq matchN8B_eq a r
private theorem matchN32B_eq    (a r : List (BitVec 8)) : matchN32B a r    = matchN1Iter 32 a r    := pairMatchN_eq matchN16B_eq a r
private theorem matchN64B_eq    (a r : List (BitVec 8)) : matchN64B a r    = matchN1Iter 64 a r    := pairMatchN_eq matchN32B_eq a r
private theorem matchN128B_eq   (a r : List (BitVec 8)) : matchN128B a r   = matchN1Iter 128 a r   := pairMatchN_eq matchN64B_eq a r
private theorem matchN256B_eq   (a r : List (BitVec 8)) : matchN256B a r   = matchN1Iter 256 a r   := pairMatchN_eq matchN128B_eq a r
private theorem matchN512B_eq   (a r : List (BitVec 8)) : matchN512B a r   = matchN1Iter 512 a r   := pairMatchN_eq matchN256B_eq a r
private theorem matchN1024B_eq  (a r : List (BitVec 8)) : matchN1024B a r  = matchN1Iter 1024 a r  := pairMatchN_eq matchN512B_eq a r
private theorem matchN2048B_eq  (a r : List (BitVec 8)) : matchN2048B a r  = matchN1Iter 2048 a r  := pairMatchN_eq matchN1024B_eq a r
private theorem matchN4096B_eq  (a r : List (BitVec 8)) : matchN4096B a r  = matchN1Iter 4096 a r  := pairMatchN_eq matchN2048B_eq a r
private theorem matchN8192B_eq  (a r : List (BitVec 8)) : matchN8192B a r  = matchN1Iter 8192 a r  := pairMatchN_eq matchN4096B_eq a r
private theorem matchN16384B_eq (a r : List (BitVec 8)) : matchN16384B a r = matchN1Iter 16384 a r := pairMatchN_eq matchN8192B_eq a r
private theorem matchN32768B_eq (a r : List (BitVec 8)) : matchN32768B a r = matchN1Iter 32768 a r := pairMatchN_eq matchN16384B_eq a r
private theorem matchN65536B_eq (a r : List (BitVec 8)) : matchN65536B a r = matchN1Iter 65536 a r := pairMatchN_eq matchN32768B_eq a r

private theorem iterMatchN_eq {step : List (BitVec 8) → List (BitVec 8) → MatchNRes} {k : Nat}
    (hstep : ∀ a r, step a r = matchN1Iter k a r) :
    ∀ (m : Nat) (a r : List (BitVec 8)), iterMatchN step m a r = matchN1Iter (m * k) a r
  | 0, _, _ => by rw [Nat.zero_mul]; rfl
  | m + 1, a, r => by
    change bindMatchN (step a r) (iterMatchN step m) = matchN1Iter ((m + 1) * k) a r
    have hfun : iterMatchN step m = matchN1Iter (m * k) :=
      funext fun x => funext (iterMatchN_eq hstep m x)
    rw [hstep a r, hfun, matchN1Iter_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem bindMatchN_eq_rec (res : MatchNRes)
    (k : List (BitVec 8) → List (BitVec 8) → MatchNRes) :
    @MatchNRes.rec (fun _ => MatchNRes) MatchNRes.fail k res = bindMatchN res k := rfl

theorem fastMatchN_eq (n : Nat) (a r : List (BitVec 8)) :
    fastMatchN n a r = matchN1Iter n a r := by
  unfold fastMatchN
  cases Nat.blt n 32
  · dsimp only
    simp only [withNat_eq, iterMatchN_eq matchN32B_eq, iterMatchN_eq matchN256B_eq,
      iterMatchN_eq matchN4096B_eq, iterMatchN_eq matchN65536B_eq,
      bindMatchN_eq_rec, matchN1Iter_add]
    congr 1; omega
  · dsimp only
    cases h0 : Nat.beq n 0
    · dsimp only
      cases h8 : Nat.beq n 8
      · rfl
      · have hn : n = 8 := Nat.eq_of_beq_eq_true h8
        subst hn; exact matchN8B_eq a r
    · have hn : n = 0 := Nat.eq_of_beq_eq_true h0
      subst hn; rfl

/-- Peel 4 bytes from `sr`, verify they equal `AsmCore.leBytes32 w` via a single `Nat.beq`,
    and pass the remaining tail `sr4` to `k`. -/
@[expose] def matchLE32AndCont (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → Bool) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b3 sr4 _ =>
    @Bool.rec (fun _ => Bool) false (k sr4)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)))
        wVal))
  r3) r2) r1) sr

/-- Peel 8 bytes from `sr`, verify they equal `AsmCore.leBytes64 w` via a single `Nat.beq`,
    and pass the remaining tail `sr8` to `k`. -/
@[expose] def matchLE64AndCont (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → Bool) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b3 r4 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b4 r5 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b5 r6 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b6 r7 _ =>
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b7 sr8 _ =>
    @Bool.rec (fun _ => Bool) false (k sr8)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
         256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
        wVal))
  r7) r6) r5) r4) r3) r2) r1) sr

theorem matchLE32AndCont_eq (w : BitVec 32) (sr : List (BitVec 8))
    (k : List (BitVec 8) → Bool) :
    matchLE32AndCont w.toFin.val sr k =
      ((sr.take 4 == AsmCore.leBytes32 w) && k (sr.drop 4)) := by
  rcases sr with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, sr4⟩⟩⟩⟩
  · rfl
  · simp [matchLE32AndCont, AsmCore.leBytes32]
  · simp [matchLE32AndCont, AsmCore.leBytes32]
  · simp [matchLE32AndCont, AsmCore.leBytes32]
  · change @Bool.rec (fun _ => Bool) false (k sr4)
        (Nat.beq (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)))
          w.toFin.val) =
      (([b0, b1, b2, b3] == AsmCore.leBytes32 w) && k sr4)
    have hEq :
        Nat.beq (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)))
          w.toFin.val =
        ([b0, b1, b2, b3] == AsmCore.leBytes32 w) := by
      rw [Bool.eq_iff_iff]
      simp only [Nat.beq_eq, beq_iff_eq, AsmCore.leBytes32, List.cons.injEq, and_true,
        BitVec.val_toFin, BitVec.toNat_eq, BitVec.extractLsb', BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
      have hw := w.isLt
      omega
    rw [hEq]
    exact bool_rec_false_eq_and _ _

theorem matchLE64AndCont_eq (w : BitVec 64) (sr : List (BitVec 8))
    (k : List (BitVec 8) → Bool) :
    matchLE64AndCont w.toFin.val sr k =
      ((sr.take 8 == AsmCore.leBytes64 w) && k (sr.drop 8)) := by
  rcases sr with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, sr8⟩⟩⟩⟩⟩⟩⟩⟩
  · rfl
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · simp [matchLE64AndCont, AsmCore.leBytes64]
  · change @Bool.rec (fun _ => Bool) false (k sr8)
        (Nat.beq
          (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
           256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
          w.toFin.val) =
      (([b0, b1, b2, b3, b4, b5, b6, b7] == AsmCore.leBytes64 w) && k sr8)
    have hEq :
        Nat.beq
          (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
           256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
          w.toFin.val =
        ([b0, b1, b2, b3, b4, b5, b6, b7] == AsmCore.leBytes64 w) := by
      rw [Bool.eq_iff_iff]
      simp only [Nat.beq_eq, beq_iff_eq, AsmCore.leBytes64, List.cons.injEq, and_true,
        BitVec.val_toFin, BitVec.toNat_eq, BitVec.extractLsb', BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
      have h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
      have hw := w.isLt
      omega
    rw [hEq]
    exact bool_rec_false_eq_and _ _

/-! ## 4. `RelocArch`-Generic Streaming Data-Atom Checkers -/

private theorem dataAtomRealizesBytesFor_no_relocs_from {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n fuel off : Nat) (ar sr : List (BitVec 8)),
      off + n = arch.dataSize atom →
      n ≤ fuel →
      ar.length = n →
      sr.length = n →
      (∀ q, off ≤ q → q < arch.dataSize atom → relocSiteAtFor arch (arch.dataRelocs atom) q = none) →
      dataAtomRealizesBytesFor arch atom pl base fuel off ar sr = (sr == ar)
  | 0, fuel, off, ar, sr, hoff, _, har, hsr, _ => by
    rw [List.eq_nil_of_length_eq_zero har, List.eq_nil_of_length_eq_zero hsr]
    cases fuel with
    | zero => unfold dataAtomRealizesBytesFor; simp; omega
    | succ f => unfold dataAtomRealizesBytesFor; simp; omega
  | n + 1, 0, _, _, _, _, hfuel, _, _, _ => by omega
  | n + 1, fuel + 1, off, ar, sr, hoff, hfuel, har, hsr, hnone => by
    rcases ar with _ | ⟨a, as⟩
    · simp at har
    · rcases sr with _ | ⟨s, ss⟩
      · simp at hsr
      · have hnotge : ¬(off ≥ arch.dataSize atom) := by omega
        have hn0 : relocSiteAtFor arch (arch.dataRelocs atom) off = none := hnone off (Nat.le_refl off) (by omega)
        simp only [dataAtomRealizesBytesFor, hnotge, ↓reduceIte, hn0, List.headD_cons, List.tail_cons]
        rw [dataAtomRealizesBytesFor_no_relocs_from arch atom pl base n fuel (off + 1) as ss
          (by omega) (by omega) (by simp at har; exact har) (by simp at hsr; exact hsr)
          (fun q hq1 hq2 => hnone q (by omega) hq2)]
        rfl

private theorem dataAtomRealizesBytesFor_matchN1Iter {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n fuel off : Nat) (ar sr : List (BitVec 8))
      (k : List (BitVec 8) → List (BitVec 8) → Bool),
      off + n ≤ arch.dataSize atom →
      n ≤ fuel →
      n ≤ ar.length →
      n ≤ sr.length →
      (∀ q, off ≤ q → q < off + n → relocSiteAtFor arch (arch.dataRelocs atom) q = none) →
      k (ar.drop n) (sr.drop n) =
        dataAtomRealizesBytesFor arch atom pl base (fuel - n) (off + n) (ar.drop n) (sr.drop n) →
      @MatchNRes.rec (fun _ => Bool) false k (matchN1Iter n ar sr) =
        dataAtomRealizesBytesFor arch atom pl base fuel off ar sr
  | 0, fuel, off, ar, sr, k, _, _, _, _, _, hk => by
    change k ar sr = dataAtomRealizesBytesFor arch atom pl base fuel off ar sr
    simpa using hk
  | n + 1, 0, _, _, _, _, _, hfuel, _, _, _, _ => by omega
  | n + 1, fuel + 1, off, ar, sr, k, hoff, hfuel, har, hsr, hnone, hk => by
    rcases ar with _ | ⟨a, as⟩
    · simp at har
    · rcases sr with _ | ⟨s, ss⟩
      · simp at hsr
      · have hnotge : ¬(off ≥ arch.dataSize atom) := by omega
        have hn0 : relocSiteAtFor arch (arch.dataRelocs atom) off = none := hnone off (Nat.le_refl off) (by omega)
        simp only [dataAtomRealizesBytesFor, hnotge, ↓reduceIte, hn0, List.headD_cons, List.tail_cons]
        change @MatchNRes.rec (fun _ => Bool) false k
            (@Bool.rec (fun _ => MatchNRes) MatchNRes.fail (matchN1Iter n as ss)
              (Nat.beq s.toFin.val a.toFin.val)) = _
        rw [← bv8_nat_beq_eq s a]
        cases hbeq : Nat.beq s.toFin.val a.toFin.val
        · rfl
        · dsimp only
          refine dataAtomRealizesBytesFor_matchN1Iter arch atom pl base n fuel (off + 1) as ss k
            (by omega) (by omega) (by simp at har; omega) (by simp at hsr; omega)
            (fun q hq1 hq2 => hnone q (by omega) (by omega)) ?_
          simpa [Nat.add_assoc, Nat.add_comm 1 n, Nat.succ_sub_succ] using hk

/-- Specification baseline and tail fallback beyond 16M relocations for sorted-relocation
    `O(|atom| + |relocs|)` data-byte verification parameterized by `arch`. -/
@[expose] def fastDataBytesSortedRawFor {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    List arch.RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  @List.rec arch.RelocSite (fun _ => Nat → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun _ ar sr => (fastMatchBytes sr ar).isSome)
    (fun r _ ih off ar sr =>
      withNat (arch.relOffset r) fun roff =>
      @Bool.rec (fun _ => Bool)
        (@Bool.rec (fun _ => Bool)
          (withNat (roff - off) fun gap =>
           @MatchNRes.rec (fun _ => Bool) false
             (fun ar' sr' =>
               match arch.dataRelocClass (arch.relKind r) with
               | .abs64 =>
                 @Bool.rec (fun _ => Bool) false
                   (withNat (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val fun tv =>
                    matchLE64AndCont tv sr' fun sr8 =>
                    withList (drop8B ar') fun ar8 =>
                    withNat (roff + 8) fun off8 =>
                    ih off8 ar8 sr8)
                   (Nat.ble (roff + 8) atomSize)
               | .abs32 =>
                 @Bool.rec (fun _ => Bool) false
                   (withNat ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296) fun tv =>
                    matchLE32AndCont tv sr' fun sr4 =>
                    withList (drop4B ar') fun ar4 =>
                    withNat (roff + 4) fun off4 =>
                    ih off4 ar4 sr4)
                   (Nat.ble (roff + 4) atomSize)
               | .prel32 =>
                 @Bool.rec (fun _ => Bool) false
                   (withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
                    withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                    @Bool.rec (fun _ => Bool) false
                      (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                       matchLE32AndCont tv sr' fun sr4 =>
                       withList (drop4B ar') fun ar4 =>
                       withNat (roff + 4) fun off4 =>
                       ih off4 ar4 sr4)
                      (prel32InRangeBV pc t))
                   (Nat.ble (roff + 4) atomSize)
               | .none => false)
             (fastMatchN gap ar sr))
          ((fastMatchBytes sr ar).isSome)
          (Nat.ble atomSize roff))
        (ih off ar sr)
        (Nat.blt roff off))

private theorem fastDataBytesSortedRawFor_eq {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (cur : List arch.RelocSite) (fuel off : Nat) (ar sr : List (BitVec 8)),
      relocsNonDecFor arch cur = true →
      (∀ q, off ≤ q → relocSiteAtFor arch cur q = relocSiteAtFor arch (arch.dataRelocs atom) q) →
      off ≤ arch.dataSize atom →
      arch.dataSize atom - off ≤ fuel →
      ar.length = arch.dataSize atom - off →
      sr.length = arch.dataSize atom - off →
      fastDataBytesSortedRawFor arch (arch.dataSize atom) pl base cur off ar sr =
        dataAtomRealizesBytesFor arch atom pl base fuel off ar sr
  | [], fuel, off, ar, sr, _, hcur, hoff, hfuel, har, hsr => by
    change (fastMatchBytes sr ar).isSome = dataAtomRealizesBytesFor arch atom pl base fuel off ar sr
    rw [fastMatchBytes_isSome_eq_beq (by omega),
        dataAtomRealizesBytesFor_no_relocs_from arch atom pl base (arch.dataSize atom - off) fuel off ar sr
          (by omega) hfuel har hsr (fun q hq _ => (hcur q hq).symm)]
  | r :: rest, fuel, off, ar, sr, hnd, hcur, hoff, hfuel, har, hsr => by
    have hnd_rest : relocsNonDecFor arch rest = true := relocsNonDecFor_tail hnd
    change withNat (arch.relOffset r) (fun roff =>
      @Bool.rec (fun _ => Bool)
        (@Bool.rec (fun _ => Bool)
          (withNat (roff - off) fun gap =>
           @MatchNRes.rec (fun _ => Bool) false
             (fun ar' sr' =>
               match arch.dataRelocClass (arch.relKind r) with
               | .abs64 =>
                 @Bool.rec (fun _ => Bool) false
                   (withNat (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val fun tv =>
                    matchLE64AndCont tv sr' fun sr8 =>
                    withList (drop8B ar') fun ar8 =>
                    withNat (roff + 8) fun off8 =>
                    fastDataBytesSortedRawFor arch (arch.dataSize atom) pl base rest off8 ar8 sr8)
                   (Nat.ble (roff + 8) (arch.dataSize atom))
               | .abs32 =>
                 @Bool.rec (fun _ => Bool) false
                   (withNat ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296) fun tv =>
                    matchLE32AndCont tv sr' fun sr4 =>
                    withList (drop4B ar') fun ar4 =>
                    withNat (roff + 4) fun off4 =>
                    fastDataBytesSortedRawFor arch (arch.dataSize atom) pl base rest off4 ar4 sr4)
                   (Nat.ble (roff + 4) (arch.dataSize atom))
               | .prel32 =>
                 @Bool.rec (fun _ => Bool) false
                   (withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
                    withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                    @Bool.rec (fun _ => Bool) false
                      (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                       matchLE32AndCont tv sr' fun sr4 =>
                       withList (drop4B ar') fun ar4 =>
                       withNat (roff + 4) fun off4 =>
                       fastDataBytesSortedRawFor arch (arch.dataSize atom) pl base rest off4 ar4 sr4)
                      (prel32InRangeBV pc t))
                   (Nat.ble (roff + 4) (arch.dataSize atom))
               | .none => false)
             (fastMatchN gap ar sr))
          ((fastMatchBytes sr ar).isSome)
          (Nat.ble (arch.dataSize atom) roff))
        (fastDataBytesSortedRawFor arch (arch.dataSize atom) pl base rest off ar sr)
        (Nat.blt roff off)) = _
    rw [withNat_eq]
    cases hlt : Nat.blt (arch.relOffset r) off
    · dsimp only
      have hge_off : off ≤ arch.relOffset r := Nat.not_lt.mp fun hc => by
        rw [nat_blt_eq_true_of_lt hc] at hlt; cases hlt
      cases hge_sz : Nat.ble (arch.dataSize atom) (arch.relOffset r)
      · dsimp only
        have hlt_sz : arch.relOffset r < arch.dataSize atom := Nat.lt_of_not_le fun hc => by
          rw [Nat.ble_eq_true_of_le hc] at hge_sz; cases hge_sz
        rw [withNat_eq, fastMatchN_eq]
        refine dataAtomRealizesBytesFor_matchN1Iter arch atom pl base (arch.relOffset r - off) fuel off ar sr _
          (by omega) (by omega) (by omega) (by omega) ?_ ?_
        · intro q hq1 hq2
          rw [← hcur q hq1]
          exact relocSiteAtFor_eq_none_of_lt_head hnd (by omega)
        · have hsub : off + (arch.relOffset r - off) = arch.relOffset r := by omega
          rw [hsub]
          have hfuel_pos : 1 ≤ fuel - (arch.relOffset r - off) := by omega
          obtain ⟨fuel', hfuel'⟩ : ∃ fuel', fuel - (arch.relOffset r - off) = fuel' + 1 :=
            ⟨fuel - (arch.relOffset r - off) - 1, by omega⟩
          rw [hfuel']
          have hnotge : ¬(arch.relOffset r ≥ arch.dataSize atom) := by omega
          have hreloc : relocSiteAtFor arch (arch.dataRelocs atom) (arch.relOffset r) = some r := by
            rw [← hcur (arch.relOffset r) hge_off]
            simp [relocSiteAtFor]
          simp only [dataAtomRealizesBytesFor, hnotge, ↓reduceIte, hreloc]
          have hrest_cur : ∀ q, arch.relOffset r < q →
              relocSiteAtFor arch rest q = relocSiteAtFor arch (arch.dataRelocs atom) q := by
            intro q hq
            have hne : (arch.relOffset r == q) = false := beq_eq_false_iff_ne.mpr (by omega)
            have hq' := hcur q (by omega)
            simp only [relocSiteAtFor, List.find?_cons, hne] at hq'
            exact hq'
          cases hk : arch.dataRelocClass (arch.relKind r) <;> dsimp only
          · -- abs64
            cases hle8 : Nat.ble (arch.relOffset r + 8) (arch.dataSize atom)
            · have hnot8 : ¬(arch.relOffset r + 8 ≤ arch.dataSize atom) := fun hc => by
                rw [Nat.ble_eq_true_of_le hc] at hle8; cases hle8
              simp [hnot8]
            · have h8 : arch.relOffset r + 8 ≤ arch.dataSize atom := Nat.le_of_ble_eq_true hle8
              simp only [h8, decide_true, Bool.true_and, withNat_eq, withList_eq, drop8B_eq_drop]
              rw [matchLE64AndCont_eq]
              congr 1
              exact fastDataBytesSortedRawFor_eq arch atom pl base rest fuel' (arch.relOffset r + 8) _ _ hnd_rest
                (fun q hq => hrest_cur q (by omega)) (by omega) (by omega)
                (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
          · -- abs32
            cases hle4 : Nat.ble (arch.relOffset r + 4) (arch.dataSize atom)
            · have hnot4 : ¬(arch.relOffset r + 4 ≤ arch.dataSize atom) := fun hc => by
                rw [Nat.ble_eq_true_of_le hc] at hle4; cases hle4
              simp [hnot4]
            · have h4 : arch.relOffset r + 4 ≤ arch.dataSize atom := Nat.le_of_ble_eq_true hle4
              have hmod : (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296 =
                  ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).setWidth 32).toFin.val := by
                simp [BitVec.val_toFin]
              simp only [h4, decide_true, Bool.true_and, withNat_eq, withList_eq, drop4B_eq_drop,
                hmod]
              rw [matchLE32AndCont_eq]
              congr 1
              exact fastDataBytesSortedRawFor_eq arch atom pl base rest fuel' (arch.relOffset r + 4) _ _ hnd_rest
                (fun q hq => hrest_cur q (by omega)) (by omega) (by omega)
                (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
          · -- prel32
            cases hle4 : Nat.ble (arch.relOffset r + 4) (arch.dataSize atom)
            · have hnot4 : ¬(arch.relOffset r + 4 ≤ arch.dataSize atom) := fun hc => by
                rw [Nat.ble_eq_true_of_le hc] at hle4; cases hle4
              simp [hnot4]
            · have h4 : arch.relOffset r + 4 ≤ arch.dataSize atom := Nat.le_of_ble_eq_true hle4
              simp only [h4, decide_true, Bool.true_and, withBV64_eq, withNat_eq, withList_eq,
                drop4B_eq_drop]
              cases prel32InRangeBV (base + BitVec.ofNat 64 (arch.relOffset r))
                  (pl.resolveTarget (arch.relTarget r) (arch.relAddend r))
              · rfl
              · dsimp only
                rw [matchLE32AndCont_eq, Bool.true_and]
                congr 1
                exact fastDataBytesSortedRawFor_eq arch atom pl base rest fuel' (arch.relOffset r + 4) _ _ hnd_rest
                  (fun q hq => hrest_cur q (by omega)) (by omega) (by omega)
                  (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)
      · dsimp only
        have hsz_le : arch.dataSize atom ≤ arch.relOffset r := Nat.le_of_ble_eq_true hge_sz
        rw [fastMatchBytes_isSome_eq_beq (by omega),
            dataAtomRealizesBytesFor_no_relocs_from arch atom pl base (arch.dataSize atom - off) fuel off ar sr
              (by omega) hfuel har hsr ?_]
        intro q hq1 hq2
        rw [← hcur q hq1]
        exact relocSiteAtFor_eq_none_of_lt_head hnd (by omega)
    · dsimp only
      have hrlt : arch.relOffset r < off := nat_lt_of_blt_eq_true hlt
      refine fastDataBytesSortedRawFor_eq arch atom pl base rest fuel off ar sr hnd_rest ?_ hoff hfuel har hsr
      intro q hq
      have hne : (arch.relOffset r == q) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hq' := hcur q hq
      simp only [relocSiteAtFor, List.find?_cons, hne] at hq'
      exact hq'

/-- Step result for block-strided sorted-relocation data verification. -/
inductive DataRelocResFor (RS : Type) where
  | fail
  | done
  | more (cur : List RS) (off : Nat) (ar sr : List (BitVec 8))

@[expose] def matchLE32AndContResFor {RS : Type} (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → DataRelocResFor RS) : DataRelocResFor RS :=
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b3 sr4 _ =>
    @Bool.rec (fun _ => DataRelocResFor RS) DataRelocResFor.fail (k sr4)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)))
        wVal))
  r3) r2) r1) sr

@[expose] def matchLE64AndContResFor {RS : Type} (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → DataRelocResFor RS) : DataRelocResFor RS :=
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b3 r4 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b4 r5 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b5 r6 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b6 r7 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResFor RS) DataRelocResFor.fail (fun b7 sr8 _ =>
    @Bool.rec (fun _ => DataRelocResFor RS) DataRelocResFor.fail (k sr8)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
         256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
        wVal))
  r7) r6) r5) r4) r3) r2) r1) sr

@[expose] def fastDataRelocStep1For {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (cur : List arch.RelocSite) (off : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite :=
  @List.rec arch.RelocSite (fun _ => DataRelocResFor arch.RelocSite)
    (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail DataRelocResFor.done
      (fastMatchBytes sr ar).isSome)
    (fun r rest _ =>
      withNat (arch.relOffset r) fun roff =>
      @Bool.rec (fun _ => DataRelocResFor arch.RelocSite)
        (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite)
          (withNat (roff - off) fun gap =>
           @MatchNRes.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
             (fun ar' sr' =>
               match arch.dataRelocClass (arch.relKind r) with
               | .abs64 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withNat (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val fun tv =>
                    matchLE64AndContResFor tv sr' fun sr8 =>
                    withList (drop8B ar') fun ar8 =>
                    withNat (roff + 8) fun off8 =>
                    DataRelocResFor.more rest off8 ar8 sr8)
                   (Nat.ble (roff + 8) atomSize)
               | .abs32 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withNat ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296) fun tv =>
                    matchLE32AndContResFor tv sr' fun sr4 =>
                    withList (drop4B ar') fun ar4 =>
                    withNat (roff + 4) fun off4 =>
                    DataRelocResFor.more rest off4 ar4 sr4)
                   (Nat.ble (roff + 4) atomSize)
               | .prel32 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
                    withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                    @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                      (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                       matchLE32AndContResFor tv sr' fun sr4 =>
                       withList (drop4B ar') fun ar4 =>
                       withNat (roff + 4) fun off4 =>
                       DataRelocResFor.more rest off4 ar4 sr4)
                      (prel32InRangeBV pc t))
                   (Nat.ble (roff + 4) atomSize)
               | .none => DataRelocResFor.fail)
             (fastMatchN gap ar sr))
          (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail DataRelocResFor.done
            (fastMatchBytes sr ar).isSome)
          (Nat.ble atomSize roff))
        (DataRelocResFor.more rest off ar sr)
        (Nat.blt roff off))
    cur

@[expose] def pairDataRelocFor {RS : Type}
    (step : List RS → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor RS)
    (cur : List RS) (off : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor RS :=
  @DataRelocResFor.rec RS (fun _ => DataRelocResFor RS)
    DataRelocResFor.fail
    DataRelocResFor.done
    (fun cur' off' ar' sr' => step cur' off' ar' sr')
    (step cur off ar sr)

@[expose] def dataReloc2For     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (fastDataRelocStep1For arch a p b) c o ar sr
@[expose] def dataReloc4For     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc2For arch a p b) c o ar sr
@[expose] def dataReloc8For     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc4For arch a p b) c o ar sr
@[expose] def dataReloc16For    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc8For arch a p b) c o ar sr
@[expose] def dataReloc32For    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc16For arch a p b) c o ar sr
@[expose] def dataReloc64For    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc32For arch a p b) c o ar sr
@[expose] def dataReloc128For   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc64For arch a p b) c o ar sr
@[expose] def dataReloc256For   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc128For arch a p b) c o ar sr
@[expose] def dataReloc512For   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc256For arch a p b) c o ar sr
@[expose] def dataReloc1024For  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc512For arch a p b) c o ar sr
@[expose] def dataReloc2048For  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc1024For arch a p b) c o ar sr
@[expose] def dataReloc4096For  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc2048For arch a p b) c o ar sr
@[expose] def dataReloc8192For  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc4096For arch a p b) c o ar sr
@[expose] def dataReloc16384For {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc8192For arch a p b) c o ar sr
@[expose] def dataReloc32768For {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc16384For arch a p b) c o ar sr
@[expose] def dataReloc65536For {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResFor arch.RelocSite := pairDataRelocFor (dataReloc32768For arch a p b) c o ar sr

@[expose] def iterDataRelocFor {RS : Type}
    (step : List RS → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor RS) :
    Nat → List RS → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor RS :=
  @Nat.rec (fun _ => List RS → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor RS)
    (fun cur off ar sr => DataRelocResFor.more cur off ar sr)
    (fun _ ih cur off ar sr =>
      @DataRelocResFor.rec RS (fun _ => DataRelocResFor RS)
        DataRelocResFor.fail
        DataRelocResFor.done
        (fun cur' off' ar' sr' => ih cur' off' ar' sr')
        (step cur off ar sr))

/-- Bounded-depth block-strided `O(|atom| + |relocs|)` sorted-relocation data-byte verifier. -/
@[expose] def fastDataBytesSortedFor {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (relocs : List arch.RelocSite) (off : Nat) (ar sr : List (BitVec 8)) : Bool :=
  @DataRelocResFor.rec arch.RelocSite (fun _ => Bool) false true
    (fun cur' off' ar' sr' => fastDataBytesSortedRawFor arch atomSize pl base cur' off' ar' sr')
    (@DataRelocResFor.rec arch.RelocSite (fun _ => DataRelocResFor arch.RelocSite)
      DataRelocResFor.fail DataRelocResFor.done
      (fun cur1 off1 ar1 sr1 =>
        @DataRelocResFor.rec arch.RelocSite (fun _ => DataRelocResFor arch.RelocSite)
          DataRelocResFor.fail DataRelocResFor.done
          (fun cur2 off2 ar2 sr2 =>
            @DataRelocResFor.rec arch.RelocSite (fun _ => DataRelocResFor arch.RelocSite)
              DataRelocResFor.fail DataRelocResFor.done
              (fun cur3 off3 ar3 sr3 =>
                iterDataRelocFor (dataReloc65536For arch atomSize pl base) 256 cur3 off3 ar3 sr3)
              (dataReloc4096For arch atomSize pl base cur2 off2 ar2 sr2))
          (dataReloc256For arch atomSize pl base cur1 off1 ar1 sr1))
      (dataReloc16For arch atomSize pl base relocs off ar sr))

private def finishDataRelocFor {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (res : DataRelocResFor arch.RelocSite) : Bool :=
  @DataRelocResFor.rec arch.RelocSite (fun _ => Bool) false true
    (fun cur off ar sr => fastDataBytesSortedRawFor arch atomSize pl base cur off ar sr) res

private theorem mapFail_matchLE32For {RS : Type} (f : DataRelocResFor RS → Bool)
    (hf : f DataRelocResFor.fail = false)
    (wVal : Nat) (sr : List (BitVec 8)) (k : List (BitVec 8) → DataRelocResFor RS) :
    f (matchLE32AndContResFor wVal sr k) = matchLE32AndCont wVal sr (fun sr4 => f (k sr4)) := by
  rcases sr with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, sr4⟩⟩⟩⟩
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · unfold matchLE32AndContResFor matchLE32AndCont
    dsimp only
    cases Nat.beq (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val))) wVal
    · exact hf
    · rfl

private theorem mapFail_matchLE64For {RS : Type} (f : DataRelocResFor RS → Bool)
    (hf : f DataRelocResFor.fail = false)
    (wVal : Nat) (sr : List (BitVec 8)) (k : List (BitVec 8) → DataRelocResFor RS) :
    f (matchLE64AndContResFor wVal sr k) = matchLE64AndCont wVal sr (fun sr8 => f (k sr8)) := by
  rcases sr with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, sr8⟩⟩⟩⟩⟩⟩⟩⟩
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · exact hf
  · unfold matchLE64AndContResFor matchLE64AndCont
    dsimp only
    cases Nat.beq
      (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
       256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
      wVal
    · exact hf
    · rfl

private theorem mapRes_boolFor {RS : Type} (f : DataRelocResFor RS → Bool)
    (a b : DataRelocResFor RS) (c : Bool) :
    f (@Bool.rec (fun _ => DataRelocResFor RS) a b c) = @Bool.rec (fun _ => Bool) (f a) (f b) c := by
  cases c <;> rfl

private theorem mapRes_matchNFor {RS : Type} (f : DataRelocResFor RS → Bool)
    (hf : f DataRelocResFor.fail = false)
    (k : List (BitVec 8) → List (BitVec 8) → DataRelocResFor RS) (m : MatchNRes) :
    f (@MatchNRes.rec (fun _ => DataRelocResFor RS) DataRelocResFor.fail k m) =
      @MatchNRes.rec (fun _ => Bool) false (fun a r => f (k a r)) m := by
  cases m with
  | fail => exact hf
  | ok _ _ => rfl

private theorem fastDataRelocStep1For_finish {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (cur : List arch.RelocSite) (off : Nat) (ar sr : List (BitVec 8)) :
    finishDataRelocFor arch atomSize pl base (fastDataRelocStep1For arch atomSize pl base cur off ar sr) =
      fastDataBytesSortedRawFor arch atomSize pl base cur off ar sr := by
  let f := finishDataRelocFor arch atomSize pl base
  have hf_fail : f DataRelocResFor.fail = false := rfl
  have hf_done : f DataRelocResFor.done = true := rfl
  cases cur with
  | nil =>
    change f (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail DataRelocResFor.done
      (fastMatchBytes sr ar).isSome) = (fastMatchBytes sr ar).isSome
    rw [mapRes_boolFor f, hf_fail, hf_done]
    cases (fastMatchBytes sr ar).isSome <;> rfl
  | cons r rest =>
    change f (withNat (arch.relOffset r) fun roff =>
      @Bool.rec (fun _ => DataRelocResFor arch.RelocSite)
        (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite)
          (withNat (roff - off) fun gap =>
           @MatchNRes.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
             (fun ar' sr' =>
               match arch.dataRelocClass (arch.relKind r) with
               | .abs64 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withNat (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val fun tv =>
                    matchLE64AndContResFor tv sr' fun sr8 =>
                    withList (drop8B ar') fun ar8 =>
                    withNat (roff + 8) fun off8 =>
                    DataRelocResFor.more rest off8 ar8 sr8)
                   (Nat.ble (roff + 8) atomSize)
               | .abs32 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withNat ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296) fun tv =>
                    matchLE32AndContResFor tv sr' fun sr4 =>
                    withList (drop4B ar') fun ar4 =>
                    withNat (roff + 4) fun off4 =>
                    DataRelocResFor.more rest off4 ar4 sr4)
                   (Nat.ble (roff + 4) atomSize)
               | .prel32 =>
                 @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                   (withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
                    withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                    @Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail
                      (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                       matchLE32AndContResFor tv sr' fun sr4 =>
                       withList (drop4B ar') fun ar4 =>
                       withNat (roff + 4) fun off4 =>
                       DataRelocResFor.more rest off4 ar4 sr4)
                      (prel32InRangeBV pc t))
                   (Nat.ble (roff + 4) atomSize)
               | .none => DataRelocResFor.fail)
             (fastMatchN gap ar sr))
          (@Bool.rec (fun _ => DataRelocResFor arch.RelocSite) DataRelocResFor.fail DataRelocResFor.done
            (fastMatchBytes sr ar).isSome)
          (Nat.ble atomSize roff))
        (DataRelocResFor.more rest off ar sr)
        (Nat.blt roff off)) =
      withNat (arch.relOffset r) (fun roff =>
        @Bool.rec (fun _ => Bool)
          (@Bool.rec (fun _ => Bool)
            (withNat (roff - off) fun gap =>
             @MatchNRes.rec (fun _ => Bool) false
               (fun ar' sr' =>
                 match arch.dataRelocClass (arch.relKind r) with
                 | .abs64 =>
                   @Bool.rec (fun _ => Bool) false
                     (withNat (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val fun tv =>
                      matchLE64AndCont tv sr' fun sr8 =>
                      withList (drop8B ar') fun ar8 =>
                      withNat (roff + 8) fun off8 =>
                      f (DataRelocResFor.more rest off8 ar8 sr8))
                     (Nat.ble (roff + 8) atomSize)
                 | .abs32 =>
                   @Bool.rec (fun _ => Bool) false
                     (withNat ((pl.resolveTarget (arch.relTarget r) (arch.relAddend r)).toFin.val % 4294967296) fun tv =>
                      matchLE32AndCont tv sr' fun sr4 =>
                      withList (drop4B ar') fun ar4 =>
                      withNat (roff + 4) fun off4 =>
                      f (DataRelocResFor.more rest off4 ar4 sr4))
                     (Nat.ble (roff + 4) atomSize)
                 | .prel32 =>
                   @Bool.rec (fun _ => Bool) false
                     (withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
                      withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                      @Bool.rec (fun _ => Bool) false
                        (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                         matchLE32AndCont tv sr' fun sr4 =>
                         withList (drop4B ar') fun ar4 =>
                         withNat (roff + 4) fun off4 =>
                         f (DataRelocResFor.more rest off4 ar4 sr4))
                        (prel32InRangeBV pc t))
                     (Nat.ble (roff + 4) atomSize)
                 | .none => false)
               (fastMatchN gap ar sr))
            ((fastMatchBytes sr ar).isSome)
            (Nat.ble atomSize roff))
          (f (DataRelocResFor.more rest off ar sr))
          (Nat.blt roff off))
    rw [withNat_eq, withNat_eq, mapRes_boolFor f]
    congr 1
    rw [mapRes_boolFor f]
    congr 1
    · rw [mapRes_matchNFor f hf_fail]
      congr 1
      funext ar' sr'
      cases arch.dataRelocClass (arch.relKind r) <;> dsimp only
      · -- abs64
        rw [mapRes_boolFor f, hf_fail]
        congr 1; simp only [withNat_eq]
        rw [mapFail_matchLE64For f hf_fail]
        congr 1; funext sr8; simp only [withList_eq]
      · -- abs32
        rw [mapRes_boolFor f, hf_fail]
        congr 1; simp only [withNat_eq]
        rw [mapFail_matchLE32For f hf_fail]
        congr 1; funext sr4; simp only [withList_eq]
      · -- prel32
        rw [mapRes_boolFor f, hf_fail]
        congr 1; simp only [withBV64_eq]
        rw [mapRes_boolFor f, hf_fail]
        congr 1; simp only [withNat_eq]
        rw [mapFail_matchLE32For f hf_fail]
        congr 1; funext sr4; simp only [withList_eq]
      · exact hf_fail
    · rw [mapRes_boolFor f, hf_fail, hf_done]
      cases (fastMatchBytes sr ar).isSome <;> rfl

private theorem pairDataRelocFor_finish {RK : Type} {arch : RelocArch RK}
    {atomSize : Nat} {pl : LinkPlacement} {base : BitVec 64}
    {step : List arch.RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor arch.RelocSite}
    (hstep : ∀ c o ar sr, finishDataRelocFor arch atomSize pl base (step c o ar sr) =
      fastDataBytesSortedRawFor arch atomSize pl base c o ar sr)
    (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) :
    finishDataRelocFor arch atomSize pl base (pairDataRelocFor step c o ar sr) =
      fastDataBytesSortedRawFor arch atomSize pl base c o ar sr := by
  unfold pairDataRelocFor
  have h1 := hstep c o ar sr
  cases hs : step c o ar sr with
  | fail => simpa [hs, finishDataRelocFor] using h1
  | done => simpa [hs, finishDataRelocFor] using h1
  | more c' o' ar' sr' =>
    rw [hs] at h1
    exact (hstep c' o' ar' sr').trans h1

private theorem dataReloc2For_finish     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc2For arch a p b c o ar sr)     = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (fastDataRelocStep1For_finish arch a p b) c o ar sr
private theorem dataReloc4For_finish     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc4For arch a p b c o ar sr)     = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc2For_finish arch a p b) c o ar sr
private theorem dataReloc8For_finish     {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc8For arch a p b c o ar sr)     = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc4For_finish arch a p b) c o ar sr
private theorem dataReloc16For_finish    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc16For arch a p b c o ar sr)    = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc8For_finish arch a p b) c o ar sr
private theorem dataReloc32For_finish    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc32For arch a p b c o ar sr)    = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc16For_finish arch a p b) c o ar sr
private theorem dataReloc64For_finish    {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc64For arch a p b c o ar sr)    = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc32For_finish arch a p b) c o ar sr
private theorem dataReloc128For_finish   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc128For arch a p b c o ar sr)   = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc64For_finish arch a p b) c o ar sr
private theorem dataReloc256For_finish   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc256For arch a p b c o ar sr)   = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc128For_finish arch a p b) c o ar sr
private theorem dataReloc512For_finish   {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc512For arch a p b c o ar sr)   = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc256For_finish arch a p b) c o ar sr
private theorem dataReloc1024For_finish  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc1024For arch a p b c o ar sr)  = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc512For_finish arch a p b) c o ar sr
private theorem dataReloc2048For_finish  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc2048For arch a p b c o ar sr)  = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc1024For_finish arch a p b) c o ar sr
private theorem dataReloc4096For_finish  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc4096For arch a p b c o ar sr)  = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc2048For_finish arch a p b) c o ar sr
private theorem dataReloc8192For_finish  {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc8192For arch a p b c o ar sr)  = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc4096For_finish arch a p b) c o ar sr
private theorem dataReloc16384For_finish {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc16384For arch a p b c o ar sr) = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc8192For_finish arch a p b) c o ar sr
private theorem dataReloc32768For_finish {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc32768For arch a p b c o ar sr) = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc16384For_finish arch a p b) c o ar sr
private theorem dataReloc65536For_finish {RK : Type} (arch : RelocArch RK) (a : Nat) (p : LinkPlacement) (b : BitVec 64) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)) : finishDataRelocFor arch a p b (dataReloc65536For arch a p b c o ar sr) = fastDataBytesSortedRawFor arch a p b c o ar sr := pairDataRelocFor_finish (dataReloc32768For_finish arch a p b) c o ar sr

private theorem iterDataRelocFor_finish {RK : Type} {arch : RelocArch RK}
    {atomSize : Nat} {pl : LinkPlacement} {base : BitVec 64}
    {step : List arch.RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResFor arch.RelocSite}
    (hstep : ∀ c o ar sr, finishDataRelocFor arch atomSize pl base (step c o ar sr) =
      fastDataBytesSortedRawFor arch atomSize pl base c o ar sr) :
    ∀ (n : Nat) (c : List arch.RelocSite) (o : Nat) (ar sr : List (BitVec 8)),
      finishDataRelocFor arch atomSize pl base (iterDataRelocFor step n c o ar sr) =
        fastDataBytesSortedRawFor arch atomSize pl base c o ar sr
  | 0, _, _, _, _ => rfl
  | n + 1, c, o, ar, sr => by
    change finishDataRelocFor arch atomSize pl base
      (@DataRelocResFor.rec arch.RelocSite (fun _ => DataRelocResFor arch.RelocSite)
        DataRelocResFor.fail DataRelocResFor.done
        (fun c' o' ar' sr' => iterDataRelocFor step n c' o' ar' sr')
        (step c o ar sr)) = _
    have h1 := hstep c o ar sr
    cases hs : step c o ar sr with
    | fail => simpa [hs, finishDataRelocFor] using h1
    | done => simpa [hs, finishDataRelocFor] using h1
    | more c' o' ar' sr' =>
      rw [hs] at h1
      exact (iterDataRelocFor_finish hstep n c' o' ar' sr').trans h1

private theorem fastDataBytesSortedFor_eq_raw {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (relocs : List arch.RelocSite) (off : Nat) (ar sr : List (BitVec 8)) :
    fastDataBytesSortedFor arch atomSize pl base relocs off ar sr =
      fastDataBytesSortedRawFor arch atomSize pl base relocs off ar sr := by
  change finishDataRelocFor arch atomSize pl base _ = _
  have h1 := dataReloc16For_finish arch atomSize pl base relocs off ar sr
  cases hs1 : dataReloc16For arch atomSize pl base relocs off ar sr with
  | fail => simpa [hs1, finishDataRelocFor] using h1
  | done => simpa [hs1, finishDataRelocFor] using h1
  | more c1 o1 ar1 sr1 =>
    rw [hs1] at h1
    dsimp only
    have h2 := dataReloc256For_finish arch atomSize pl base c1 o1 ar1 sr1
    cases hs2 : dataReloc256For arch atomSize pl base c1 o1 ar1 sr1 with
    | fail => simpa [hs2, finishDataRelocFor] using h2.trans h1
    | done => simpa [hs2, finishDataRelocFor] using h2.trans h1
    | more c2 o2 ar2 sr2 =>
      rw [hs2] at h2
      dsimp only
      have h3 := dataReloc4096For_finish arch atomSize pl base c2 o2 ar2 sr2
      cases hs3 : dataReloc4096For arch atomSize pl base c2 o2 ar2 sr2 with
      | fail => simpa [hs3, finishDataRelocFor] using h3.trans (h2.trans h1)
      | done => simpa [hs3, finishDataRelocFor] using h3.trans (h2.trans h1)
      | more c3 o3 ar3 sr3 =>
        rw [hs3] at h3
        dsimp only
        exact (iterDataRelocFor_finish (dataReloc65536For_finish arch atomSize pl base) 256 c3 o3 ar3 sr3).trans
          (h3.trans (h2.trans h1))

private theorem fastDataBytesSortedFor_eq {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64)
    (cur : List arch.RelocSite) (fuel off : Nat) (ar sr : List (BitVec 8))
    (hnd : relocsNonDecFor arch cur = true)
    (hcur : ∀ q, off ≤ q → relocSiteAtFor arch cur q = relocSiteAtFor arch (arch.dataRelocs atom) q)
    (hoff : off ≤ arch.dataSize atom) (hfuel : arch.dataSize atom - off ≤ fuel)
    (har : ar.length = arch.dataSize atom - off) (hsr : sr.length = arch.dataSize atom - off) :
    fastDataBytesSortedFor arch (arch.dataSize atom) pl base cur off ar sr =
      dataAtomRealizesBytesFor arch atom pl base fuel off ar sr := by
  rw [fastDataBytesSortedFor_eq_raw]
  exact fastDataBytesSortedRawFor_eq arch atom pl base cur fuel off ar sr hnd hcur hoff hfuel har hsr

@[expose] def fastDataBytesLoopStepFor {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (ih : Nat → List arch.RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (off : Nat) (cur : List arch.RelocSite) (atomRest sliceRest : List (BitVec 8)) : Bool :=
  @Bool.rec (fun _ => Bool)
    (withList (dropRelocsBeforeFor arch off cur) fun cur' =>
     @Option.rec arch.RelocSite (fun _ => Bool)
       (sliceRest.headD 0#8 == atomRest.headD 0#8 &&
         withList (drop1B atomRest) fun ar1 =>
         withList (drop1B sliceRest) fun sr1 =>
         withNat (off + 1) fun off1 =>
         ih off1 cur' ar1 sr1)
       (fun r =>
         match arch.dataRelocClass (arch.relKind r) with
         | .abs64 =>
           withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
           decide (off + 8 ≤ atomSize) &&
           sliceRest.take 8 == AsmCore.leBytes64 t &&
           withList (drop8B atomRest) fun ar8 =>
           withList (drop8B sliceRest) fun sr8 =>
           withNat (off + 8) fun off8 =>
           ih off8 cur' ar8 sr8
         | .abs32 =>
           withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
           decide (off + 4 ≤ atomSize) &&
           sliceRest.take 4 == AsmCore.leBytes32 (t.setWidth 32) &&
           withList (drop4B atomRest) fun ar4 =>
           withList (drop4B sliceRest) fun sr4 =>
           withNat (off + 4) fun off4 =>
           ih off4 cur' ar4 sr4
         | .prel32 =>
           withBV64 (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)) fun t =>
           withBV64 (base + BitVec.ofNat 64 off) fun pc =>
           decide (off + 4 ≤ atomSize) &&
           prel32InRangeBV pc t &&
           sliceRest.take 4 == AsmCore.leBytes32 ((t - pc).setWidth 32) &&
           withList (drop4B atomRest) fun ar4 =>
           withList (drop4B sliceRest) fun sr4 =>
           withNat (off + 4) fun off4 =>
           ih off4 cur' ar4 sr4
         | .none => false)
       (relocSiteAtFor arch cur' off))
    true
    (Nat.ble atomSize off)

/-- Streaming `O(|atom|)` mirror of `dataAtomRealizesBytesFor` compiled directly to `Nat.rec`. -/
@[expose] def fastDataBytesLoopFor {RK : Type} (arch : RelocArch RK)
    (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List arch.RelocSite → List (BitVec 8) → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => Nat → List arch.RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun off _ _ _ => Nat.ble atomSize off)
    (fun _ ih => fastDataBytesLoopStepFor arch atomSize pl base ih)

private theorem fastDataBytesLoopFor_eq {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (fuel off : Nat) (cur : List arch.RelocSite) (atomRest sliceRest : List (BitVec 8)),
      (∀ q, off ≤ q → relocSiteAtFor arch cur q = relocSiteAtFor arch (arch.dataRelocs atom) q) →
      fastDataBytesLoopFor arch (arch.dataSize atom) pl base fuel off cur atomRest sliceRest =
        dataAtomRealizesBytesFor arch atom pl base fuel off atomRest sliceRest
  | 0, off, _, _, _, _ => by
    change Nat.ble (arch.dataSize atom) off = decide (off ≥ arch.dataSize atom)
    cases h : Nat.ble (arch.dataSize atom) off
    · symm; rw [decide_eq_false_iff_not]; intro hge
      rw [Nat.ble_eq_true_of_le hge] at h; cases h
    · symm; rw [decide_eq_true_eq]; exact Nat.le_of_ble_eq_true h
  | fuel + 1, off, cur, atomRest, sliceRest, hcur => by
    change fastDataBytesLoopStepFor arch (arch.dataSize atom) pl base
      (fastDataBytesLoopFor arch (arch.dataSize atom) pl base fuel) off cur atomRest sliceRest = _
    unfold fastDataBytesLoopStepFor dataAtomRealizesBytesFor
    by_cases hge : off ≥ arch.dataSize atom
    · rw [Nat.ble_eq_true_of_le hge]
      simp [hge]
    · have hble : Nat.ble (arch.dataSize atom) off = false := by
        cases hb : Nat.ble (arch.dataSize atom) off
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) hge
      rw [hble]
      simp only [hge, ↓reduceIte, withList_eq]
      have hcur' : ∀ q, off ≤ q →
          relocSiteAtFor arch (dropRelocsBeforeFor arch off cur) q =
            relocSiteAtFor arch (arch.dataRelocs atom) q := by
        intro q hq
        rw [relocSiteAtFor_dropRelocsBeforeFor hq cur, hcur q hq]
      rw [hcur' off (Nat.le_refl off)]
      cases relocSiteAtFor arch (arch.dataRelocs atom) off with
      | none =>
        dsimp only
        simp only [withNat_eq, drop1B_eq_tail]
        rw [fastDataBytesLoopFor_eq arch atom pl base fuel (off + 1) _ _ _
          (fun q hq => hcur' q (by omega))]
      | some r =>
        dsimp only
        cases arch.dataRelocClass (arch.relKind r) <;>
          simp only [withBV64_eq, withNat_eq, drop8B_eq_drop, drop4B_eq_drop] <;>
          try rfl
        all_goals
          rw [fastDataBytesLoopFor_eq arch atom pl base fuel _ _ _ _ (fun q hq => hcur' q (by omega))]

@[expose] def fastDataAtomRealizesSliceWithBaseFor {RK : Type} (arch : RelocArch RK)
    (base : BitVec 64) (atom : arch.ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes slice) fun sLen =>
  let align := Nat.max (arch.dataAlign atom) 1
  sLen == arch.dataSize atom &&
  base.toNat % align == 0 &&
  decide (base.toNat + arch.dataSize atom ≤ 2 ^ 48) &&
  (bif Nat.beq (fastLenBytes (arch.dataBytes atom)) (arch.dataSize atom) &&
       fastRelocsNonDecFor arch (arch.dataRelocs atom) then
     fastDataBytesSortedFor arch (arch.dataSize atom) pl base (arch.dataRelocs atom) 0 (arch.dataBytes atom) slice
   else
     fastDataBytesLoopFor arch (arch.dataSize atom) pl base (arch.dataSize atom) 0 (arch.dataRelocs atom) (arch.dataBytes atom) slice)

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `dataAtomRealizesSliceFor`. -/
@[expose] def fastDataAtomRealizesSliceFor {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withBV64 (pl.atomAddr (arch.dataId atom)) fun base =>
  fastDataAtomRealizesSliceWithBaseFor arch base atom pl slice

theorem fastDataAtomRealizesSliceFor_eq {RK : Type} (arch : RelocArch RK)
    (atom : arch.ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) :
    fastDataAtomRealizesSliceFor arch atom pl slice = dataAtomRealizesSliceFor arch atom pl slice := by
  unfold fastDataAtomRealizesSliceFor fastDataAtomRealizesSliceWithBaseFor dataAtomRealizesSliceFor
  simp only [withBV64_eq, withNat_eq, fastLenBytes_eq_length, fastRelocsNonDecFor_eq]
  cases hs : (slice.length == arch.dataSize atom)
  · simp [Bool.false_and]
  · have hslen : slice.length = arch.dataSize atom := beq_iff_eq.mp hs
    cases hf : (Nat.beq (arch.dataBytes atom).length (arch.dataSize atom) &&
        relocsNonDecFor arch (arch.dataRelocs atom))
    · simp only [Bool.cond_false]
      rw [fastDataBytesLoopFor_eq arch atom pl (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom) 0
        (arch.dataRelocs atom) (arch.dataBytes atom) slice (fun _ _ => rfl)]
    · simp only [Bool.cond_true]
      rw [Bool.and_eq_true] at hf
      have halen : (arch.dataBytes atom).length = arch.dataSize atom := Nat.eq_of_beq_eq_true hf.1
      rw [fastDataBytesSortedFor_eq arch atom pl (pl.atomAddr (arch.dataId atom)) (arch.dataRelocs atom)
        (arch.dataSize atom) 0 (arch.dataBytes atom) slice hf.2 (fun _ _ => rfl) (Nat.zero_le _)
        (by omega) (by omega) (by omega)]

theorem fastDataAtomRealizesSliceFor_sound {RK : Type} {arch : RelocArch RK}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastDataAtomRealizesSliceFor arch atom pl slice = true) :
    dataAtomRealizesSliceFor arch atom pl slice = true := by
  rwa [← fastDataAtomRealizesSliceFor_eq]

/-! ## 5. Architecture-Neutral `PT_LOAD` Witness Checkers & Pre-Parsed Loads -/

theorem fastElf64HeaderOkFor_eq (eMachine : Nat) (hdrBytes : List (BitVec 8)) (ePhnum : Nat) :
    fastElf64HeaderOkFor eMachine hdrBytes ePhnum = elf64HeaderOkFor eMachine hdrBytes ePhnum := by
  unfold fastElf64HeaderOkFor elf64HeaderOkFor
  simp only [withNat_eq, fastLenBytes_eq_length]

theorem fastAnyProgramHeader_eq (p : List (BitVec 8) → Bool) :
    ∀ (n : Nat) (phTable : List (BitVec 8)),
      fastAnyProgramHeader p n phTable = anyProgramHeader p n phTable
  | 0, _ => rfl
  | n + 1, phTable => by
    change fastAnyProgramHeaderStep p (fastAnyProgramHeader p n) phTable =
      anyProgramHeader p (n + 1) phTable
    unfold fastAnyProgramHeaderStep anyProgramHeader
    rw [withList_eq, fastDropBytes_eq_drop, fastAnyProgramHeader_eq p n]

/-- WHNF-guarded mirror of `phdrMapsFileSliceFor`. -/
@[expose] def fastPhdrMapsFileSliceFor (eMachine : Nat) (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) : Bool :=
  fastElf64HeaderOkFor eMachine hdrBytes ePhnum &&
  withList (d64B hdrBytes) fun ph0 =>
  fastAnyProgramHeader (phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags)
    ePhnum ph0

theorem fastPhdrMapsFileSliceFor_eq (eMachine : Nat) (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags := by
  unfold fastPhdrMapsFileSliceFor phdrMapsFileSliceFor
  simp only [fastElf64HeaderOkFor_eq, withList_eq, d64B_eq, fastAnyProgramHeader_eq]

theorem fastPhdrMapsFileSliceFor_sound {eMachine : Nat} {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rwa [← fastPhdrMapsFileSliceFor_eq]

/-- `O(|atom|)` WHNF-guarded mirror of `checkPhdrSliceRODataAtomFor`. -/
@[expose] def fastCheckPhdrSliceRODataAtomFor {RK : Type} (arch : RelocArch RK)
    (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : arch.ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (AsmCore.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  withBV64 (pl.atomAddr (arch.dataId atom)) fun base =>
  (arch.dataKind atom).isReadOnly &&
  fastPhdrMapsFileSliceFor arch.eMachine hdrBytes ePhnum fileOff base (arch.dataSize atom) 4 2 &&
  fastDataAtomRealizesSliceWithBaseFor arch base atom pl slice

theorem fastCheckPhdrSliceRODataAtomFor_sound {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice =
      (let ePhnum := AsmCore.Process.listReadU16LE hdrBytes 56
       (arch.dataKind atom).isReadOnly &&
       fastPhdrMapsFileSliceFor arch.eMachine hdrBytes ePhnum fileOff (pl.atomAddr (arch.dataId atom))
         (arch.dataSize atom) 4 2 &&
       fastDataAtomRealizesSliceFor arch atom pl slice) := by
    unfold fastCheckPhdrSliceRODataAtomFor fastDataAtomRealizesSliceFor
    simp only [withNat_eq, withBV64_eq]
  rw [h1] at h
  unfold checkPhdrSliceRODataAtomFor
  simp only [fastPhdrMapsFileSliceFor_eq, fastDataAtomRealizesSliceFor_eq] at h
  exact h

/-- `O(ePhnum)` WHNF-guarded mirror of `checkPhdrBssDataAtomFor`. -/
@[expose] def fastCheckPhdrBssDataAtomFor {RK : Type} (arch : RelocArch RK)
    (hdrBytes : List (BitVec 8)) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Bool :=
  withNat (AsmCore.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  withBV64 (pl.atomAddr (arch.dataId atom)) fun base =>
  let align := Nat.max (arch.dataAlign atom) 1
  arch.dataKind atom == .bss &&
  base.toNat % align == 0 &&
  decide (base.toNat + arch.dataSize atom ≤ 2 ^ 48) &&
  fastElf64HeaderOkFor arch.eMachine hdrBytes ePhnum &&
  withList (d64B hdrBytes) fun ph0 =>
  fastAnyProgramHeader (phdrEntryMapsBssRange base (arch.dataSize atom)) ePhnum ph0

theorem fastCheckPhdrBssDataAtomFor_sound {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckPhdrBssDataAtomFor arch hdrBytes atom pl = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  unfold fastCheckPhdrBssDataAtomFor at h
  unfold checkPhdrBssDataAtomFor
  simp only [withNat_eq, withBV64_eq, withList_eq, d64B_eq,
    fastElf64HeaderOkFor_eq, fastAnyProgramHeader_eq] at h
  exact h

theorem parsePtLoads_any_mapsFileSlice (fileOff : Nat) (vaddr : BitVec 64)
    (len wantFlags forbidFlags : Nat) :
    ∀ (n : Nat) (ph : List (BitVec 8)),
      (parsePtLoads n ph).any
        (parsedEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags) =
      anyProgramHeader
        (phdrEntryMapsFileSlice fileOff vaddr len wantFlags forbidFlags) n ph
  | 0, _ => rfl
  | n + 1, ph => by
    simp only [parsePtLoads, anyProgramHeader, withList_eq, fastDropBytes_eq_drop]
    have ih :=
      parsePtLoads_any_mapsFileSlice fileOff vaddr len wantFlags forbidFlags n (ph.drop 56)
    dsimp only [phdrEntryMapsFileSlice]
    cases h : (AsmCore.Process.listReadU32LE ph 0 == 1)
    · simp only [Bool.cond_false, Bool.false_and, Bool.false_or, ih]
    · simp only [Bool.cond_true, List.any_cons, parsedEntryMapsFileSlice, Bool.true_and, ih]

theorem parsePtLoads_any_mapsBssRange (vaddr : BitVec 64) (len : Nat) :
    ∀ (n : Nat) (ph : List (BitVec 8)),
      (parsePtLoads n ph).any (parsedEntryMapsBssRange vaddr len) =
      anyProgramHeader (phdrEntryMapsBssRange vaddr len) n ph
  | 0, _ => rfl
  | n + 1, ph => by
    simp only [parsePtLoads, anyProgramHeader, withList_eq, fastDropBytes_eq_drop]
    have ih := parsePtLoads_any_mapsBssRange vaddr len n (ph.drop 56)
    dsimp only [phdrEntryMapsBssRange]
    cases h : (AsmCore.Process.listReadU32LE ph 0 == 1)
    · simp only [Bool.cond_false, Bool.false_and, Bool.false_or, ih]
    · simp only [Bool.cond_true, List.any_cons, parsedEntryMapsBssRange, Bool.true_and, ih]

/-- Validated ELF64 header and pre-parsed `PT_LOAD` table witness for `hdrBytes` and `eMachine`. -/
structure ParsedPhdrValidFor (eMachine : Nat) (hdrBytes : List (BitVec 8)) (ePhnum : Nat)
    (loads : List ParsedPtLoad) : Prop where
  hdr_ok : elf64HeaderOkFor eMachine hdrBytes ePhnum = true
  phnum_eq : AsmCore.Process.listReadU16LE hdrBytes 56 = ePhnum
  loads_eq : parsePtLoads ePhnum (hdrBytes.drop 64) = loads

@[expose] def fastCheckParsedPhdrValidFor (eMachine : Nat) (hdrBytes : List (BitVec 8))
    (ePhnum : Nat) (loads : List ParsedPtLoad) : Bool :=
  fastElf64HeaderOkFor eMachine hdrBytes ePhnum &&
  AsmCore.Process.listReadU16LE hdrBytes 56 == ePhnum &&
  withList (d64B hdrBytes) fun ph0 =>
  parsedPtLoadsEq (parsePtLoads ePhnum ph0) loads

theorem fastParsedPhdrValidFor_sound {eMachine : Nat} {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad}
    (h : fastCheckParsedPhdrValidFor eMachine hdrBytes ePhnum loads = true) :
    ParsedPhdrValidFor eMachine hdrBytes ePhnum loads := by
  unfold fastCheckParsedPhdrValidFor at h
  rw [withList_eq, d64B_eq] at h
  have ⟨h1, hloads⟩ := Bool.and_eq_true _ _ |>.mp h
  have ⟨hhdr, hph⟩ := Bool.and_eq_true _ _ |>.mp h1
  rw [fastElf64HeaderOkFor_eq] at hhdr
  exact ⟨hhdr, beq_iff_eq.mp hph, parsedPtLoadsEq_eq_true hloads⟩

theorem fastPhdrMapsWithLoadsFor_eq {eMachine : Nat} {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor eMachine hdrBytes ePhnum loads)
    (fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags := by
  unfold fastPhdrMapsWithLoads phdrMapsFileSliceFor
  rw [withBV64_eq, hv.hdr_ok, Bool.true_and, ← hv.loads_eq, parsePtLoads_any_mapsFileSlice]

theorem fastPhdrMapsWithLoadsFor_sound {eMachine : Nat} {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValidFor eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSliceFor eMachine hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true := by
  rwa [← fastPhdrMapsWithLoadsFor_eq hv]

@[expose] def fastCheckRODataAtomWithLoadsFor {RK : Type} (arch : RelocArch RK)
    (loads : List ParsedPtLoad) (fileOff : Nat) (atom : arch.ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withBV64 (pl.atomAddr (arch.dataId atom)) fun base =>
  (arch.dataKind atom).isReadOnly &&
  loads.any (parsedEntryMapsFileSlice fileOff base (arch.dataSize atom) 4 2) &&
  fastDataAtomRealizesSliceWithBaseFor arch base atom pl slice

theorem fastCheckRODataAtomWithLoadsFor_sound {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {loads : List ParsedPtLoad}
    (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : arch.ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckRODataAtomWithLoadsFor arch loads fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtomFor arch hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckRODataAtomWithLoadsFor arch loads fileOff atom pl slice =
      ((arch.dataKind atom).isReadOnly &&
       fastPhdrMapsWithLoads loads fileOff (pl.atomAddr (arch.dataId atom)) (arch.dataSize atom) 4 2 &&
       fastDataAtomRealizesSliceFor arch atom pl slice) := by
    unfold fastCheckRODataAtomWithLoadsFor fastPhdrMapsWithLoads fastDataAtomRealizesSliceFor
    simp only [withBV64_eq]
  rw [h1] at h
  unfold checkPhdrSliceRODataAtomFor
  dsimp only
  rw [hv.phnum_eq]
  simp only [fastPhdrMapsWithLoadsFor_eq hv, fastDataAtomRealizesSliceFor_eq] at h
  exact h

@[expose] def fastCheckBssAtomWithLoadsFor {RK : Type} (arch : RelocArch RK)
    (loads : List ParsedPtLoad) (atom : arch.ObjDataAtom) (pl : LinkPlacement) : Bool :=
  withBV64 (pl.atomAddr (arch.dataId atom)) fun base =>
  let align := Nat.max (arch.dataAlign atom) 1
  arch.dataKind atom == .bss &&
  base.toNat % align == 0 &&
  decide (base.toNat + arch.dataSize atom ≤ 2 ^ 48) &&
  loads.any (parsedEntryMapsBssRange base (arch.dataSize atom))

theorem fastCheckBssAtomWithLoadsFor_sound {RK : Type} {arch : RelocArch RK}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat} {loads : List ParsedPtLoad}
    (hv : ParsedPhdrValidFor arch.eMachine hdrBytes ePhnum loads)
    {atom : arch.ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckBssAtomWithLoadsFor arch loads atom pl = true) :
    checkPhdrBssDataAtomFor arch hdrBytes atom pl = true := by
  unfold fastCheckBssAtomWithLoadsFor at h
  simp only [withBV64_eq] at h
  unfold checkPhdrBssDataAtomFor
  dsimp only
  rw [hv.phnum_eq, hv.hdr_ok, Bool.and_true, ← parsePtLoads_any_mapsBssRange, hv.loads_eq]
  exact h

end

end AtomSep.ObjLink

/-! ## 6. Pure ELF64 `.symtab` & `.rodata` Segment Byte Checkers -/

namespace AtomSep.DslBridge

open AsmCore AsmCore.Process FastElfCore

private theorem except_ite_err_ok_sym {ε α : Type} {c : Prop} [Decidable c]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if c then Except.error msg else k) = Except.ok v) :
    ¬ c ∧ k = Except.ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_bind_ok_sym {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem char_ofNat_toNat_lt256 {n : Nat} (hn : n < 256) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

private theorem char_ofNat_bv8_inj {a b : BitVec 8}
    (h : Char.ofNat a.toNat = Char.ofNat b.toNat) : a = b := by
  have h1 := char_ofNat_toNat_lt256 a.isLt
  have h2 := char_ofNat_toNat_lt256 b.isLt
  exact BitVec.eq_of_toNat_eq (by rw [← h1, ← h2, h])

private theorem list_map_char_ofNat_bv8_inj {xs ys : List (BitVec 8)}
    (h : xs.map (fun b => Char.ofNat b.toNat) = ys.map (fun b => Char.ofNat b.toNat)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      injection h with h1 h2
      rw [char_ofNat_bv8_inj h1, ih h2]

private theorem string_ofList_inj {cs1 cs2 : List Char}
    (h : String.ofList cs1 = String.ofList cs2) : cs1 = cs2 := by
  have := congrArg String.toList h
  simpa only [String.toList_ofList] using this

/-- Byte-level exact NUL-terminated C-string match against `target` within `rem` bytes. -/
@[expose] def cstrMatches : Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | _ + 1, b :: _, [] => b == 0#8
  | rem + 1, b :: bs, t :: ts =>
    b != 0#8 && b == t && cstrMatches rem bs ts

/-- Byte-level disequality witness between a NUL-terminated C-string and `target` within `rem` bytes. -/
@[expose] def cstrDiffers : Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | _ + 1, b :: _, [] => b != 0#8
  | rem + 1, b :: bs, t :: ts =>
    if b == 0#8 then true
    else if b != t then true
    else cstrDiffers rem bs ts

/-- Single-pass byte comparison of a NUL-terminated `.strtab` suffix `s` (bounded by `rem`)
    against `target`: `some true` iff `cstrMatches`, `some false` iff `cstrDiffers`, `none`
    if truncated before NUL. Checks `b != t` first so non-matching symbols exit in 1 byte test. -/
@[expose] def cstrCmp : Nat → List (BitVec 8) → List (BitVec 8) → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, b :: _, [] => some (b == 0#8)
  | rem + 1, b :: bs, t :: ts =>
    if b != t then some false
    else if b == 0#8 then some false
    else cstrCmp rem bs ts

theorem cstrCmp_eq_some_true :
    ∀ (rem : Nat) (s target : List (BitVec 8)),
      cstrCmp rem s target = some true →
      cstrMatches rem s target = true
  | 0, _, _, h => by simp [cstrCmp] at h
  | _ + 1, [], _, h => by simp [cstrCmp] at h
  | _ + 1, b :: _, [], h => by
    simp only [cstrCmp, Option.some.injEq] at h
    simpa [cstrMatches] using h
  | rem + 1, b :: bs, t :: ts, h => by
    unfold cstrCmp at h
    unfold cstrMatches
    by_cases hne : (b != t) = true
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hz : (b == 0#8) = true
      · simp [hz] at h
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        have hbt : (b == t) = true := by simpa [bne] using hne
        have hbz : (b != 0#8) = true := by simp [bne, hz]
        simp [hbz, hbt, cstrCmp_eq_some_true rem bs ts h]

theorem cstrCmp_eq_some_false :
    ∀ (rem : Nat) (s target : List (BitVec 8)),
      cstrCmp rem s target = some false →
      cstrMatches rem s target = false ∧ cstrDiffers rem s target = true
  | 0, _, _, h => by simp [cstrCmp] at h
  | _ + 1, [], _, h => by simp [cstrCmp] at h
  | _ + 1, b :: _, [], h => by
    simp only [cstrCmp, Option.some.injEq] at h
    simp [cstrMatches, cstrDiffers, bne, h]
  | rem + 1, b :: bs, t :: ts, h => by
    unfold cstrCmp at h
    unfold cstrMatches cstrDiffers
    by_cases hne : (b != t) = true
    · have hbt : (b == t) = false := by simpa [bne] using hne
      by_cases hz : (b == 0#8) = true
      · simp [hbt, hz]
      · simp [hbt, hz, hne]
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hz : (b == 0#8) = true
      · simp [bne, hz]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨hm, hd⟩ := cstrCmp_eq_some_false rem bs ts h
        simp [hz, hne, hm, hd]

/-- Drop 256 bytes in four `d64B` hops without branch overhead. -/
@[expose] noncomputable def d256B (xs : List (BitVec 8)) : List (BitVec 8) :=
  d64B (d64B (d64B (d64B xs)))

/-- Balanced binary index of 256-byte-strided tails of a `.strtab` byte list for `O(log N)`
    symbol-name lookup during kernel reduction. -/
inductive TailTree where
  | empty
  | leaf (tail : List (BitVec 8))
  | node (left right : TailTree)

/-- Build a depth-`d` `TailTree` over `xs` in one linear pass (`256 * 2 ^ d` bytes covered). -/
@[expose] noncomputable def buildTailTree : Nat → List (BitVec 8) → TailTree × List (BitVec 8)
  | _, [] => (.empty, [])
  | 0, xs => (.leaf xs, d256B xs)
  | d + 1, xs =>
    match buildTailTree d xs with
    | (l, xs1) =>
      match buildTailTree d xs1 with
      | (r, xs2) => (.node l r, xs2)

/-- `O(d)` lookup of `xs.drop (256 * idx)` inside a depth-`d` `TailTree` (`half = 2 ^ d / 2`). -/
@[expose] def lookupTailTree : Nat → Nat → TailTree → Nat → List (BitVec 8)
  | _, _, .empty, _ => []
  | 0, _, .leaf xs, _ => xs
  | d + 1, half, .node l r, idx =>
    if idx < half then lookupTailTree d (half / 2) l idx
    else lookupTailTree d (half / 2) r (idx - half)
  | _, _, _, _ => []

/-- `O(log N)` drop into `strtab` using prebuilt depth-12 `TailTree` (1 MiB fast path). -/
@[expose] noncomputable def tailTreeDrop (tree : TailTree) (strtab : List (BitVec 8))
    (off : Nat) : List (BitVec 8) :=
  if off < 1048576 then
    fastDropBytes (off % 256) (lookupTailTree 12 2048 tree (off / 256))
  else
    fastDropBytes off strtab

/-- Outcome of scanning a slice of `SHT_SYMTAB` entries for `target` at address `expected`. -/
inductive FastSymScanResult where
  | foundMatch
  | foundMismatch
  | notFound
  | failed
  deriving DecidableEq

/-- Fast byte-level scan of `n` `SHT_SYMTAB` entries checking whether the first `STT_FUNC`
    entry matching `target` has `st_value = expected` (or `target` is absent from all `n` entries). -/
@[expose] noncomputable def fastFindSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64) :
    Nat → List (BitVec 8) → FastSymScanResult
  | 0, _ => .notFound
  | n + 1, sym =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindSymEntry tree strtab strSize target expected n nextSym
      else if stName ≥ strSize then
        .failed
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if BitVec.ofNat 64 (listReadU64LE sym 8) == expected then .foundMatch else .foundMismatch
        else if cstrDiffers rem s target then
          fastFindSymEntry tree strtab strSize target expected n nextSym
        else
          .failed
    else
      fastFindSymEntry tree strtab strSize target expected n nextSym

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries confirming that at least one defined
    `STT_FUNC` entry matches `target` and every matching entry has `st_value = expected`. -/
@[expose] noncomputable def fastFindUnambigSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64)
    (found : Bool) : Nat → List (BitVec 8) → Bool
  | 0, _ => found
  | n + 1, sym =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if BitVec.ofNat 64 (listReadU64LE sym 8) == expected then
            fastFindUnambigSymEntry tree strtab strSize target expected true n nextSym
          else
            false
        else if cstrDiffers rem s target then
          fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym
        else
          false
    else
      fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` defines `target` with `STT_FUNC`
    address `expected` (global/weak first; unambiguous `STB_LOCAL` fallback). -/
@[expose] noncomputable def fastCheckSymbol (bytes : List (BitVec 8))
    (target : List (BitVec 8)) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShoff == 0 || eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (_shFlags, shOffset, shSize, shLink, shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 then false
      else
        withNat (shSize / 24) fun totalEntries =>
        if shInfo > totalEntries || shLink ≥ eShnum then false
        else
          withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
          withNat (listReadU32LE strSh 4) fun strType =>
          withNat (listReadU64LE strSh 24) fun strOffset =>
          withNat (listReadU64LE strSh 32) fun strSize =>
          if strType != 3 then false
          else
            withList (fastDropBytes (shOffset + shInfo * 24) bytes) fun globalSymtab =>
            withList (fastDropBytes strOffset bytes) fun strtab =>
            match buildTailTree 12 strtab with
            | (tree, _) =>
              match fastFindSymEntry tree strtab strSize target expected
                  (totalEntries - shInfo) globalSymtab with
              | .foundMatch => true
              | .notFound =>
                withList (fastDropBytes shOffset bytes) fun localSymtab =>
                fastFindUnambigSymEntry tree strtab strSize target expected false shInfo localSymtab
              | _ => false

theorem cstrMatches_sound :
    ∀ (rem : Nat) (s target : List (BitVec 8)) (acc : List Char),
      cstrMatches rem s target = true →
      readStrtabCString rem s acc =
        some (String.ofList (acc.reverse ++ target.map (fun b => Char.ofNat b.toNat)))
  | 0, _, _, _, h => by simp [cstrMatches] at h
  | _ + 1, [], _, _, h => by simp [cstrMatches] at h
  | _ + 1, b :: _, [], acc, h => by
    simp only [cstrMatches] at h
    simp [readStrtabCString, h]
  | rem + 1, b :: bs, t :: ts, acc, h => by
    simp only [cstrMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨hne, rfl⟩, hrest⟩
    have hfalse : (b == 0#8) = false := beq_false_of_ne hne
    unfold readStrtabCString
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [cstrMatches_sound rem bs ts (Char.ofNat b.toNat :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem readStrtabCString_differs :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char) (name : String),
      readStrtabCString rem s acc = some name →
      ∃ bs : List (BitVec 8),
        name = String.ofList (acc.reverse ++ bs.map (fun b => Char.ofNat b.toNat)) ∧
        (∀ target : List (BitVec 8), cstrDiffers rem s target = true → bs ≠ target)
  | 0, _, _, _, h => by simp [readStrtabCString] at h
  | _ + 1, [], _, _, h => by simp [readStrtabCString] at h
  | rem + 1, b :: bs, acc, name, h => by
    unfold readStrtabCString at h
    cases hb : (b == 0#8) with
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨[], by simp, fun target hd => ?_⟩
      cases target with
      | nil =>
        have hb0 : b = 0#8 := beq_iff_eq.mp hb
        simp [cstrDiffers, hb0] at hd
      | cons _ _ => intro hc; cases hc
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨bs', hname, hdiff⟩ :=
        readStrtabCString_differs rem bs (Char.ofNat b.toNat :: acc) name h
      refine ⟨b :: bs', ?_, fun target hd => ?_⟩
      · rw [hname]; simp [List.reverse_cons, List.append_assoc]
      · cases target with
        | nil => intro hc; cases hc
        | cons t ts =>
          simp only [cstrDiffers, hb, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hbt : b = t
          · subst hbt
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
            intro hc; injection hc with _ hts
            exact hdiff ts hd hts
          · intro hc; injection hc with hb'; exact hbt hb'

theorem cstrDiffers_sound {rem : Nat} {s target : List (BitVec 8)} {name : String}
    (hread : readStrtabCString rem s [] = some name)
    (hdiff : cstrDiffers rem s target = true) :
    name ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat)) := by
  obtain ⟨bs, hname, hne⟩ := readStrtabCString_differs rem s [] name hread
  intro heq
  rw [hname, List.reverse_nil, List.nil_append] at heq
  exact hne target hdiff (list_map_char_ofNat_bv8_inj (string_ofList_inj heq))

private theorem parseSymtabEntries_prefix (strtab : List (BitVec 8)) (strSize : Nat) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      ∃ tail, syms = acc.reverse ++ tail
  | 0, _, acc, syms, h => by
    simp only [parseSymtabEntries, Except.ok.injEq] at h
    exact ⟨[], by rw [← h, List.append_nil]⟩
  | n + 1, sym, acc, syms, h => by
    unfold parseSymtabEntries at h
    dsimp only at h
    split at h
    · split at h
      · exact parseSymtabEntries_prefix strtab strSize n (sym.drop 24) acc syms h
      · split at h
        · cases h
        · cases hr : readStrtabCString (strSize - listReadU32LE sym 0)
            (strtab.drop (listReadU32LE sym 0)) [] with
          | none => rw [hr] at h; cases h
          | some name =>
            rw [hr] at h
            obtain ⟨tail, ht⟩ :=
              parseSymtabEntries_prefix strtab strSize n (sym.drop 24)
                ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms h
            exact ⟨(name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: tail, by
              rw [ht, List.reverse_cons, List.append_assoc]; rfl⟩
    · exact parseSymtabEntries_prefix strtab strSize n (sym.drop 24) acc syms h

private theorem list_find?_append_of_none {α : Type} {p : α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, p x = false) :
    (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem d256B_eq (xs : List (BitVec 8)) : d256B xs = xs.drop 256 := by
  simp only [d256B, d64B_eq, List.drop_drop]

private theorem buildTailTree_snd :
    ∀ (d : Nat) (xs : List (BitVec 8)), (buildTailTree d xs).2 = xs.drop (256 * 2 ^ d)
  | _, [] => by simp [buildTailTree]
  | 0, x :: xs => by
    change d256B (x :: xs) = (x :: xs).drop 256
    exact d256B_eq _
  | d + 1, x :: xs => by
    have h1 := buildTailTree_snd d (x :: xs)
    have h2 := buildTailTree_snd d (buildTailTree d (x :: xs)).2
    change (buildTailTree d (buildTailTree d (x :: xs)).2).2 = _
    rw [h2, h1, List.drop_drop]
    congr 1
    rw [Nat.pow_succ]; omega

private theorem lookupTailTree_build :
    ∀ (d : Nat) (xs : List (BitVec 8)) (idx : Nat),
      idx < 2 ^ d →
      lookupTailTree d (2 ^ d / 2) (buildTailTree d xs).1 idx = xs.drop (256 * idx)
  | _, [], _, _ => by simp [buildTailTree, lookupTailTree]
  | 0, x :: xs, idx, hidx => by
    have h0 : idx = 0 := by omega
    subst h0; rfl
  | d + 1, x :: xs, idx, hidx => by
    have hpow : 2 ^ (d + 1) / 2 = 2 ^ d := by
      rw [Nat.pow_succ]; omega
    change (if idx < 2 ^ (d + 1) / 2 then
        lookupTailTree d ((2 ^ (d + 1) / 2) / 2) (buildTailTree d (x :: xs)).1 idx
      else
        lookupTailTree d ((2 ^ (d + 1) / 2) / 2) (buildTailTree d (buildTailTree d (x :: xs)).2).1
          (idx - 2 ^ (d + 1) / 2)) = (x :: xs).drop (256 * idx)
    rw [hpow]
    by_cases hlt : idx < 2 ^ d
    · simp only [hlt, ↓reduceIte]
      exact lookupTailTree_build d (x :: xs) idx hlt
    · simp only [hlt, ↓reduceIte]
      have hidx' : idx - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
      rw [lookupTailTree_build d (buildTailTree d (x :: xs)).2 (idx - 2 ^ d) hidx',
        buildTailTree_snd, List.drop_drop]
      congr 1; omega

theorem tailTreeDrop_build (strtab : List (BitVec 8)) (off : Nat) :
    tailTreeDrop (buildTailTree 12 strtab).1 strtab off = strtab.drop off := by
  unfold tailTreeDrop
  by_cases hlt : off < 1048576
  · simp only [hlt, ↓reduceIte, fastDropBytes_eq_drop]
    have hdiv : off / 256 < 2 ^ 12 := by omega
    have hlu := lookupTailTree_build 12 strtab (off / 256) hdiv
    change (lookupTailTree 12 (2 ^ 12 / 2) (buildTailTree 12 strtab).1 (off / 256)).drop (off % 256) = _
    rw [hlu, List.drop_drop]
    congr 1; omega
  · simp only [hlt, ↓reduceIte, fastDropBytes_eq_drop]

private theorem list_find?_append_of_some {α : Type} {p : α → Bool} {xs ys : List α} {x : α}
    (h : xs.find? p = some x) :
    (xs ++ ys).find? p = some x :=
  List.find?_eq_some_iff_append.mpr <| by
    obtain ⟨hpx, as, bs, hxs, hnone⟩ := List.find?_eq_some_iff_append.mp h
    exact ⟨hpx, as, bs ++ ys, by rw [hxs, List.append_assoc, List.cons_append], hnone⟩

private theorem fastFindSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected n sym = .foundMatch →
      (syms.find? (fun p => p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat)))).map
        Prod.snd = some expected
  | 0, _, _, _, _, _, hf => by simp [fastFindSymEntry] at hf
  | n + 1, sym, acc, syms, hacc, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            split at hf
            · rename_i heq
              have heq' : BitVec.ofNat 64 (listReadU64LE sym 8) = expected := beq_iff_eq.mp heq
              have hread := cstrMatches_sound (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target [] hmatch
              simp only [List.reverse_nil, List.nil_append] at hread
              rw [hread, heq'] at hparse
              obtain ⟨tail, hsyms⟩ :=
                parseSymtabEntries_prefix strtab strSize n (sym.drop 24)
                  ((targetStr, expected) :: acc) syms hparse
              rw [hsyms, List.reverse_cons, List.append_assoc]
              have hnone : ∀ p ∈ acc.reverse, (p.1 == targetStr) = false := by
                intro p hp
                exact beq_false_of_ne (hacc p (List.mem_reverse.mp hp))
              rw [list_find?_append_of_none hnone]
              simp
            · cases hf
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24)
                  ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ hparse hf
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hne
                · exact hacc p hp'

private theorem fastFindSymEntry_notFound_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected n sym = .notFound →
      ∀ p ∈ syms, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))
  | 0, _, acc, syms, hacc, hparse, _ => by
    simp only [parseSymtabEntries, Except.ok.injEq] at hparse
    subst hparse
    intro p hp
    exact hacc p (List.mem_reverse.mp hp)
  | n + 1, sym, acc, syms, hacc, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            split at hf <;> cases hf
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24)
                  ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ hparse hf
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hne
                · exact hacc p hp'

private theorem fastFindUnambigSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) → p.2 = expected) →
      (found = true →
        ∃ p ∈ acc, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) ∧ p.2 = expected) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindUnambigSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected found n sym = true →
      (∀ q ∈ syms, q.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) → q.2 = expected) ∧
      (∃ p ∈ syms, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) ∧ p.2 = expected)
  | 0, _, found, acc, syms, hagree, hfound, hparse, hf => by
    simp only [parseSymtabEntries, Except.ok.injEq] at hparse
    simp only [fastFindUnambigSymEntry] at hf
    subst hparse
    refine ⟨fun q hq => hagree q (List.mem_reverse.mp hq), ?_⟩
    obtain ⟨p, hp, hname, hval⟩ := hfound hf
    exact ⟨p, List.mem_reverse.mpr hp, hname, hval⟩
  | n + 1, sym, found, acc, syms, hagree, hfound, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindUnambigSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
        found acc syms hagree hfound hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
          found acc syms hagree hfound hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            cases hval : (BitVec.ofNat 64 (listReadU64LE sym 8) == expected) with
            | false => simp [hval] at hf
            | true =>
              simp only [hval, ↓reduceIte] at hf
              have hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] = some targetStr := by
                simpa [targetStr] using cstrMatches_sound (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) target [] hmatch
              rw [hread] at hparse
              have hvalEq : BitVec.ofNat 64 (listReadU64LE sym 8) = expected := beq_iff_eq.mp hval
              refine fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
                true ((targetStr, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ ?_ hparse hf
              · intro p hp hp1
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hvalEq
                · exact hagree p hp' hp1
              · intro _
                exact ⟨(targetStr, BitVec.ofNat 64 (listReadU64LE sym 8)), List.mem_cons_self, rfl, hvalEq⟩
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
                  found ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ ?_ hparse hf
                · intro p hp hp1
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact absurd hp1 hne
                  · exact hagree p hp' hp1
                · intro hf'
                  obtain ⟨p, hp, hp1, hp2⟩ := hfound hf'
                  exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

private theorem find?_filterUnambiguousSymbols_of_agree {syms : List (String × BitVec 64)}
    {sym : String} {expected : BitVec 64}
    (hagree : ∀ q ∈ syms, q.1 = sym → q.2 = expected)
    (hex : ∃ p ∈ syms, p.1 = sym ∧ p.2 = expected) :
    ((filterUnambiguousSymbols syms).find? (fun p => p.1 == sym)).map Prod.snd = some expected := by
  cases hfind : (filterUnambiguousSymbols syms).find? (fun p => p.1 == sym) with
  | none =>
    obtain ⟨p, hp, hp1, hp2⟩ := hex
    have hfilt : p ∈ filterUnambiguousSymbols syms := by
      unfold filterUnambiguousSymbols
      refine List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr fun q hq => ?_⟩
      by_cases hq1 : q.1 = p.1
      · have hq2 : q.2 = expected := hagree q hq (hq1.trans hp1)
        simp [hq2, hp2]
      · simp [bne_iff_ne, hq1]
    have hfalse := List.find?_eq_none.mp hfind p hfilt
    simp [hp1] at hfalse
  | some r =>
    have hr_mem : r ∈ syms := (List.mem_filter.mp (List.mem_of_find?_eq_some hfind)).1
    have hr_name : r.1 = sym := by simpa using List.find?_some hfind
    simp [hagree r hr_mem hr_name]

theorem fastFindSymtabShdr_eq_core :
    ∀ (n : Nat) (sh : List (BitVec 8)),
      fastFindSymtabShdr n sh = findSymtabShdr n sh
  | 0, _ => rfl
  | n + 1, sh => by
    simp only [fastFindSymtabShdr, findSymtabShdr, withNat_eq, withList_eq, d64B_eq]
    by_cases h : (listReadU32LE sh 4 == 2) = true
    · simp [h]
    · simp [h, fastFindSymtabShdr_eq_core n (sh.drop 64)]

theorem elfImage_parseFor_symbols {cfg : ElfArchConfig} {elfBytes : List (BitVec 8)}
    {img : ElfImage} (hparse : ElfImage.parseFor cfg elfBytes = .ok img) :
    parseSymtab elfBytes elfBytes.length (listReadU64LE elfBytes 40)
      (listReadU16LE elfBytes 58) (listReadU16LE elfBytes 60) = .ok img.symbols := by
  unfold ElfImage.parseFor at hparse
  dsimp only at hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  obtain ⟨_, _, hrest⟩ := except_bind_ok_sym hparse
  obtain ⟨syms, hsym, hfinal⟩ := except_bind_ok_sym hrest
  have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
  subst hfinal
  exact hsym

/-- Pure ELF64 soundness of `fastCheckSymbol` against `ElfImage.parseFor cfg`. -/
theorem findSymbolAddrFor_of_fastCheckSymbol {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hcheck : fastCheckSymbol elfBytes target expected = true) :
    (img.symbols.find? (fun p =>
      p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat)))).map Prod.snd =
      some expected := by
  have hsym := elfImage_parseFor_symbols hparse
  unfold fastCheckSymbol at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_core] at hcheck
  unfold parseSymtab at hsym
  dsimp only at hsym hcheck
  by_cases hshoff : (listReadU64LE elfBytes 40 == 0) = true
  · simp [hshoff] at hcheck
  simp only [hshoff, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsym hcheck
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hsh0] at hcheck
  | false =>
    simp only [hsh0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsym hcheck
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hshent] at hcheck
    | false =>
      simp only [hshent, Bool.false_eq_true, ↓reduceIte] at hsym hcheck
      have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨_shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
        simp only [hfind] at hsym hcheck
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        cases h24 : (shEntsize != 24 || shSize % 24 != 0) with
        | true => simp [h24] at hcheck
        | false =>
          simp only [h24, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hinf : (decide (shInfo > shSize / 24) || decide (shLink ≥ listReadU16LE elfBytes 60)) with
          | true => simp [hinf] at hcheck
          | false =>
            simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hcheck
            split at hcheck
            · cases hcheck
            · obtain ⟨gsyms, hg, hsym2⟩ := except_bind_ok_sym hsym
              obtain ⟨lsyms, hl, hpure⟩ := except_bind_ok_sym hsym2
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hpure
              have hdrop_link : (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) =
                  elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64) := List.drop_drop
              rw [hdrop_link] at hg hl hcheck
              rw [← hpure]
              cases hglob : fastFindSymEntry
                  (buildTailTree 12 (elfBytes.drop (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 24))).1
                  (elfBytes.drop (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 24))
                  (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 32)
                  target expected (shSize / 24 - shInfo) (elfBytes.drop (shOffset + shInfo * 24)) with
              | foundMatch =>
                have hfg := fastFindSymEntry_sound _ _ target expected _ _ [] gsyms
                  (fun _ h => nomatch h) hg hglob
                cases hgf : gsyms.find? (fun p => p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat))) with
                | none => rw [hgf] at hfg; cases hfg
                | some pair =>
                  rw [list_find?_append_of_some hgf]
                  simpa [hgf] using hfg
              | notFound =>
                rw [hglob] at hcheck
                have habsent := fastFindSymEntry_notFound_sound _ _ target expected _ _ [] gsyms
                  (fun _ h => nomatch h) hg hglob
                have hnone : ∀ p ∈ gsyms,
                    (p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat))) = false :=
                  fun p hp => beq_false_of_ne (habsent p hp)
                rw [list_find?_append_of_none hnone]
                obtain ⟨hagree, hex⟩ := fastFindUnambigSymEntry_sound _ _ target expected _ _
                  false [] lsyms (fun _ h => nomatch h) (fun h => by cases h) hl hcheck
                exact find?_filterUnambiguousSymbols_of_agree hagree hex
              | foundMismatch => rw [hglob] at hcheck; cases hcheck
              | failed => rw [hglob] at hcheck; cases hcheck

/-! ### Fast `.rodata` & Frozen-Segment Checkers -/

/-- Walk `n` 56-byte program headers checking if any `PT_LOAD` segment produces a `Perm.ro` region
    starting at `segStart` of byte length `segLen`. -/
@[expose] noncomputable def fastFindRoSegment (segStart segLen : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => false
  | n + 1, ph =>
    withNat (listReadU32LE ph 0) fun pType =>
    withNat (listReadU32LE ph 4) fun pFlags =>
    withNat (listReadU64LE ph 16) fun pVaddr =>
    withNat (listReadU64LE ph 40) fun pMemsz =>
    if pType == 1 && pMemsz != 0 &&
       ((pFlags &&& 4) != 0) && ((pFlags &&& 2) == 0) && ((pFlags &&& 1) == 0) &&
       pageAlignDown pVaddr == segStart &&
       pageAlignUp (pVaddr + pMemsz) - pageAlignDown pVaddr == segLen then
      true
    else
      withList (fastDropBytes 56 ph) fun nextPh =>
      fastFindRoSegment segStart segLen n nextPh

/-- Fast kernel checker verifying that `bytes` has a `Perm.ro` `PT_LOAD` segment covering
    `[segStart, segStart + segLen)`. -/
@[expose] noncomputable def fastHasRoSegment (bytes : List (BitVec 8))
    (segStart segLen : Nat) : Bool :=
  withNat (listReadU64LE bytes 32) fun ePhoff =>
  withNat (listReadU16LE bytes 56) fun ePhnum =>
  withList (fastDropBytes ePhoff bytes) fun phTable =>
  fastFindRoSegment segStart segLen ePhnum phTable

private theorem insertRegionSorted_mem_self_or (reg : Snapshot.Region) :
    ∀ (regs : List Snapshot.Region),
      reg ∈ insertRegionSorted reg regs ∧ (∀ r ∈ regs, r ∈ insertRegionSorted reg regs)
  | [] => ⟨List.mem_cons_self, fun _ h => nomatch h⟩
  | q :: qs => by
    unfold insertRegionSorted
    split
    · exact ⟨List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ hr⟩
    · have ih := insertRegionSorted_mem_self_or reg qs
      refine ⟨List.mem_cons_of_mem _ ih.1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 r hr')

private theorem parseProgramHeaderFor_preserves_mem (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (fileSize ePhoff ePhBytes : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (h : parseProgramHeaderFor cfg bytes fileSize ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ accRegs, r ∈ regs' := by
  unfold parseProgramHeaderFor at h
  dsimp only at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · rw [h0] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at h0; rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (listReadU32LE ph 0 == 2) = true
  · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h2; rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (listReadU32LE ph 0 == 3) = true
  · rw [h3] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h3; rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (listReadU32LE ph 0 == 6) = true
  · rw [h6] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at h6; rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hst : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [hst] at h; simp only [↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at hst; rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hign : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 ||
      (cfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = true
  · rw [hign] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at hign; rw [hign] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (listReadU32LE ph 0 == 1) = true
  · rw [h1] at h; simp only [↓reduceIte] at h
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · rw [hmz] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ fun _ hr => hr
    simp only [Bool.not_eq_true] at hmz; rw [hmz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact (insertRegionSorted_mem_self_or _ accRegs).2
  · simp only [Bool.not_eq_true] at h1; rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseProgramHeadersFor_preserves_mem (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (fileSize ePhoff ePhBytes : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      ∀ r ∈ accRegs, r ∈ regs'
  | 0, _, accRegs, _, _, _, _, _, h => by
    simp only [parseProgramHeadersFor, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', h => by
    unfold parseProgramHeadersFor at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    intro r hr
    exact parseProgramHeadersFor_preserves_mem cfg bytes fileSize ePhoff ePhBytes n (phTable.drop 56)
      r1 regs' p1 phdr' m1 mx' h2 r (parseProgramHeaderFor_preserves_mem _ _ _ _ _ _ _ _ _ _ _ _ h1 r hr)

private theorem parseProgramHeaderFor_ro_seg (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (ePhoff ePhBytes segStart segLen : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (h1 : listReadU32LE ph 0 = 1)
    (hmz : listReadU64LE ph 40 ≠ 0)
    (hr : (listReadU32LE ph 4 &&& 4) ≠ 0)
    (hw : (listReadU32LE ph 4 &&& 2) = 0)
    (hx : (listReadU32LE ph 4 &&& 1) = 0)
    (hstart : pageAlignDown (listReadU64LE ph 16) = segStart)
    (hlen : pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) -
      pageAlignDown (listReadU64LE ph 16) = segLen)
    (h : parseProgramHeaderFor cfg bytes bytes.length ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∃ reg ∈ regs', reg.perm = Perm.ro ∧ reg.start.toNat = segStart ∧ reg.bytes.length = segLen := by
  unfold parseProgramHeaderFor at h
  dsimp only at h
  have h1b : (listReadU32LE ph 0 == 1) = true := beq_iff_eq.mpr h1
  have h0b : (listReadU32LE ph 0 == 0) = false := by rw [h1]; rfl
  have h2b : (listReadU32LE ph 0 == 2) = false := by rw [h1]; rfl
  have h3b : (listReadU32LE ph 0 == 3) = false := by rw [h1]; rfl
  have h6b : (listReadU32LE ph 0 == 6) = false := by rw [h1]; rfl
  have hstb : (listReadU32LE ph 0 == 0x6474e551) = false := by rw [h1]; rfl
  have hignb : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 ||
      (cfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = false := by
    rw [h1]; cases cfg.acceptArmExidx <;> rfl
  have hmzb : (listReadU64LE ph 40 == 0) = false := beq_false_of_ne hmz
  simp only [h0b, h2b, h3b, h6b, hstb, hignb, h1b, hmzb, Bool.false_eq_true, ↓reduceIte] at h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨hfle, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨hro_eq, h⟩ := except_ite_err_ok_sym h
  have ⟨hva_ok, h⟩ := except_ite_err_ok_sym h
  have hva_lt : cfg.vaLimit.toNat < 2 ^ 64 := cfg.vaLimit.isLt
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  refine ⟨_, (insertRegionSorted_mem_self_or _ accRegs).1, ?_, ?_, ?_⟩
  · have hrb : (listReadU32LE ph 4 &&& 4 != 0) = true := bne_iff_ne.mpr hr
    have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [hw]
    have hxb : (listReadU32LE ph 4 &&& 1 != 0) = false := by simp [hx]
    simp only [hrb, hwb, hxb]; rfl
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have h1d : pageAlignDown (listReadU64LE ph 16) ≤ listReadU64LE ph 16 := by
        unfold pageAlignDown Obj.pageSize; omega
      have h2u : listReadU64LE ph 16 + listReadU64LE ph 40 ≤
          pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) := by
        unfold pageAlignUp Obj.pageSize; omega
      omega), hstart]
  · have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [hw]
    have hfm_eq : listReadU64LE ph 32 = listReadU64LE ph 40 := by
      simp only [hwb, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hro_eq
      omega
    have hfm_b : (listReadU64LE ph 32 == listReadU64LE ph 40) = true := beq_iff_eq.mpr hfm_eq
    simp only [hfm_b, ↓reduceIte]
    have hlen_fn : ∀ (rs fs : Nat),
        (if (rs - Nat.min rs (bytes.length - fs) == 0) = true then
          (bytes.drop fs).take (Nat.min rs (bytes.length - fs))
        else
          (bytes.drop fs).take (Nat.min rs (bytes.length - fs)) ++
            List.replicate (rs - Nat.min rs (bytes.length - fs)) 0#8).length = rs := by
      intro rs fs
      have h1m : Nat.min rs (bytes.length - fs) ≤ rs := Nat.min_le_left _ _
      have h2m : Nat.min rs (bytes.length - fs) ≤ bytes.length - fs := Nat.min_le_right _ _
      by_cases hpad : (rs - Nat.min rs (bytes.length - fs) == 0) = true
      · simp only [hpad, ↓reduceIte, List.length_take, List.length_drop]
        simp only [beq_iff_eq] at hpad; omega
      · simp only [Bool.not_eq_true] at hpad
        simp only [hpad, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_take,
          List.length_drop, List.length_replicate]; omega
    rw [hlen_fn, hlen]

private theorem fastFindRoSegment_sound_for (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (ePhoff ePhBytes segStart segLen : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      parseProgramHeadersFor cfg bytes bytes.length ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      fastFindRoSegment segStart segLen n phTable = true →
      ∃ reg ∈ regs', reg.perm = Perm.ro ∧ reg.start.toNat = segStart ∧ reg.bytes.length = segLen
  | 0, _, _, _, _, _, _, _, _, hf => by simp [fastFindRoSegment] at hf
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', h, hf => by
    unfold fastFindRoSegment at hf
    simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hf
    unfold parseProgramHeadersFor at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    split at hf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨ht, hmz⟩, hr⟩, hw⟩, hx⟩, hstart⟩, hlen⟩
      obtain ⟨reg, hrm, hperm, hs, hl⟩ :=
        parseProgramHeaderFor_ro_seg cfg bytes ePhoff ePhBytes segStart segLen phTable
          accRegs r1 accPhdr p1 accMax m1 ht hmz hr hw hx hstart hlen h1
      exact ⟨reg, parseProgramHeadersFor_preserves_mem cfg _ _ _ _ _ _ _ _ _ _ _ _ h2 reg hrm,
        hperm, hs, hl⟩
    · exact fastFindRoSegment_sound_for cfg bytes ePhoff ePhBytes segStart segLen n (phTable.drop 56)
        r1 regs' p1 phdr' m1 mx' h2 hf

/-- Pure ELF64 soundness of `fastHasRoSegment` against `ElfImage.parseFor cfg`. -/
theorem hasRoSegmentFor_of_fastHasRoSegment {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {segStart segLen : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hcheck : fastHasRoSegment elfBytes segStart segLen = true) :
    ∃ reg ∈ img.segments,
      reg.perm = Perm.ro ∧ reg.start.toNat = segStart ∧ reg.bytes.length = segLen := by
  have hph : ∃ phdr maxEnd,
      parseProgramHeadersFor cfg elfBytes elfBytes.length (listReadU64LE elfBytes 32)
        (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 = .ok (img.segments, phdr, maxEnd) := by
    unfold ElfImage.parseFor at hparse; dsimp only at hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    obtain ⟨⟨regs, phdr, maxEnd⟩, h1, hrest⟩ := except_bind_ok_sym hparse
    obtain ⟨_, _, hfinal⟩ := except_bind_ok_sym hrest
    have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
    subst hfinal
    exact ⟨phdr, maxEnd, h1⟩
  obtain ⟨phdr, maxEnd, hph⟩ := hph
  unfold fastHasRoSegment at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hcheck
  exact fastFindRoSegment_sound_for cfg elfBytes (listReadU64LE elfBytes 32)
    (listReadU16LE elfBytes 56 * 56) segStart segLen (listReadU16LE elfBytes 56)
    (elfBytes.drop (listReadU64LE elfBytes 32)) [] img.segments 0#64 phdr 0 maxEnd hph hcheck

/-- Walk `n` 56-byte program headers checking that every non-writable `PT_LOAD` segment ends at or
    below `hi`. -/
@[expose] noncomputable def fastCheckFrozenBelow (hi : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | n + 1, ph =>
    withNat (listReadU32LE ph 0) fun pType =>
    withNat (listReadU32LE ph 4) fun pFlags =>
    withNat (listReadU64LE ph 16) fun pVaddr =>
    withNat (listReadU64LE ph 40) fun pMemsz =>
    let ok :=
      if pType == 1 && pMemsz != 0 && ((pFlags &&& 2) == 0) then
        decide (pageAlignUp (pVaddr + pMemsz) ≤ hi)
      else true
    ok && withList (fastDropBytes 56 ph) (fastCheckFrozenBelow hi n)

/-- Fast kernel checker verifying that every `Perm.rx` / `Perm.ro` `PT_LOAD` segment in `bytes`
    ends at or below `hi`. -/
@[expose] noncomputable def fastAllFrozenBelow (bytes : List (BitVec 8)) (hi : Nat) : Bool :=
  withNat (listReadU64LE bytes 32) fun ePhoff =>
  withNat (listReadU16LE bytes 56) fun ePhnum =>
  withList (fastDropBytes ePhoff bytes) fun phTable =>
  fastCheckFrozenBelow hi ePhnum phTable

private theorem insertRegionSorted_mem_elim {reg : Snapshot.Region} {regs : List Snapshot.Region}
    {r : Snapshot.Region} (hr : r ∈ insertRegionSorted reg regs) :
    r = reg ∨ r ∈ regs := by
  induction regs with
  | nil => simpa [insertRegionSorted] using hr
  | cons q qs ih =>
    unfold insertRegionSorted at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hrest with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq)

private theorem parseProgramHeaderFor_frozen_below (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (ePhoff ePhBytes hi : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (hacc : ∀ r ∈ accRegs, (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi)
    (hok : (if (listReadU32LE ph 0 == 1 && listReadU64LE ph 40 != 0 && (listReadU32LE ph 4 &&& 2 == 0)) = true then
      decide (pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) ≤ hi) else true) = true)
    (h : parseProgramHeaderFor cfg bytes bytes.length ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ regs', (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi := by
  unfold parseProgramHeaderFor at h
  dsimp only at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · rw [h0] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h0; rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (listReadU32LE ph 0 == 2) = true
  · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h2; rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (listReadU32LE ph 0 == 3) = true
  · rw [h3] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h3; rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (listReadU32LE ph 0 == 6) = true
  · rw [h6] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h6; rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hst : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [hst] at h; simp only [↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hst; rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hign : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 ||
      (cfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = true
  · rw [hign] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hign; rw [hign] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (listReadU32LE ph 0 == 1) = true
  · rw [h1] at h; simp only [↓reduceIte] at h
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · rw [hmz] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ hacc
    simp only [Bool.not_eq_true] at hmz; rw [hmz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨hfle, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨hro_eq, h⟩ := except_ite_err_ok_sym h; have ⟨hva_ok, h⟩ := except_ite_err_ok_sym h
    have hva_lt : cfg.vaLimit.toNat < 2 ^ 64 := cfg.vaLimit.isLt
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    intro r hr hrxro
    rw [← h.1] at hr
    rcases insertRegionSorted_mem_elim hr with rfl | hq
    · have hw0 : (listReadU32LE ph 4 &&& 2 == 0) = true := by
        have hw_f : (listReadU32LE ph 4 &&& 2 != 0) = false := by
          rcases hrxro with hrx | hro
          · exact congrArg (·.w) hrx
          · exact congrArg (·.w) hro
        simpa [bne] using hw_f
      have hmz_ne : (listReadU64LE ph 40 != 0) = true := by simp [bne, hmz]
      simp only [h1, hmz_ne, hw0, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hok
      have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [bne, hw0]
      have hfm_eq : listReadU64LE ph 32 = listReadU64LE ph 40 := by
        simp only [hwb, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hro_eq
        omega
      have hfm_b : (listReadU64LE ph 32 == listReadU64LE ph 40) = true := beq_iff_eq.mpr hfm_eq
      dsimp only
      have h1d : pageAlignDown (listReadU64LE ph 16) ≤ listReadU64LE ph 16 := by
        unfold pageAlignDown Obj.pageSize; omega
      have h2u : listReadU64LE ph 16 + listReadU64LE ph 40 ≤
          pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) := by
        unfold pageAlignUp Obj.pageSize; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [hfm_b, ↓reduceIte]
      have hlen_fn : ∀ (rs fs : Nat),
          (if (rs - Nat.min rs (bytes.length - fs) == 0) = true then
            (bytes.drop fs).take (Nat.min rs (bytes.length - fs))
          else
            (bytes.drop fs).take (Nat.min rs (bytes.length - fs)) ++
              List.replicate (rs - Nat.min rs (bytes.length - fs)) 0#8).length = rs := by
        intro rs fs
        have h1m : Nat.min rs (bytes.length - fs) ≤ rs := Nat.min_le_left _ _
        have h2m : Nat.min rs (bytes.length - fs) ≤ bytes.length - fs := Nat.min_le_right _ _
        by_cases hpad : (rs - Nat.min rs (bytes.length - fs) == 0) = true
        · simp only [hpad, ↓reduceIte, List.length_take, List.length_drop]
          simp only [beq_iff_eq] at hpad; omega
        · simp only [Bool.not_eq_true] at hpad
          simp only [hpad, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_take,
            List.length_drop, List.length_replicate]; omega
      rw [hlen_fn]; omega
    · exact hacc r hq hrxro
  · simp only [Bool.not_eq_true] at h1; rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem fastCheckFrozenBelow_sound_for (cfg : ElfArchConfig) (bytes : List (BitVec 8))
    (ePhoff ePhBytes hi : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      (∀ r ∈ accRegs, (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi) →
      parseProgramHeadersFor cfg bytes bytes.length ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      fastCheckFrozenBelow hi n phTable = true →
      ∀ r ∈ regs', (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi
  | 0, _, accRegs, _, _, _, _, _, hacc, h, _ => by
    simp only [parseProgramHeadersFor, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', hacc, h, hf => by
    unfold fastCheckFrozenBelow at hf
    simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hf
    have ⟨hf1, hf2⟩ := (Bool.and_eq_true _ _).mp hf
    unfold parseProgramHeadersFor at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    exact fastCheckFrozenBelow_sound_for cfg bytes ePhoff ePhBytes hi n (phTable.drop 56)
      r1 regs' p1 phdr' m1 mx'
      (parseProgramHeaderFor_frozen_below cfg bytes ePhoff ePhBytes hi phTable accRegs r1 accPhdr p1
        accMax m1 hacc hf1 h1)
      h2 hf2

/-- Pure ELF64 soundness of `fastAllFrozenBelow` against `ElfImage.parseFor cfg`. -/
theorem frozenSegmentsFor_below_of_fastAllFrozenBelow {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {img : ElfImage} {hi : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hcheck : fastAllFrozenBelow elfBytes hi = true) :
    ∀ reg ∈ img.segments, (reg.perm = Perm.rx ∨ reg.perm = Perm.ro) →
      reg.start.toNat + reg.bytes.length ≤ hi := by
  have hph : ∃ phdr maxEnd,
      parseProgramHeadersFor cfg elfBytes elfBytes.length (listReadU64LE elfBytes 32)
        (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 = .ok (img.segments, phdr, maxEnd) := by
    unfold ElfImage.parseFor at hparse; dsimp only at hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    obtain ⟨⟨regs, phdr, maxEnd⟩, h1, hrest⟩ := except_bind_ok_sym hparse
    obtain ⟨_, _, hfinal⟩ := except_bind_ok_sym hrest
    have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
    subst hfinal
    exact ⟨phdr, maxEnd, h1⟩
  obtain ⟨phdr, maxEnd, hph⟩ := hph
  unfold fastAllFrozenBelow at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hcheck
  exact fastCheckFrozenBelow_sound_for cfg elfBytes (listReadU64LE elfBytes 32)
    (listReadU16LE elfBytes 56 * 56) hi (listReadU16LE elfBytes 56)
    (elfBytes.drop (listReadU64LE elfBytes 32)) [] img.segments 0#64 phdr 0 maxEnd
    (fun _ h => nomatch h) hph hcheck

/-! ### Fast Full-`.symtab` Unique Raw Symbol Checker & `.strtab` Char Reader -/

theorem readStrtabCString_isSome_of_last_zero_core :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char),
      0 < rem →
      (s.drop (rem - 1)).head? = some 0#8 →
      ∃ name : String, readStrtabCString rem s acc = some name
  | 0, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, [], _, _, hlast => by simp at hlast
  | 1, b :: _, acc, _, hlast => by
    simp only [Nat.sub_self, List.drop_zero, List.head?_cons, Option.some.injEq] at hlast
    subst hlast
    exact ⟨String.ofList acc.reverse, by simp [readStrtabCString]⟩
  | k + 2, [], _, _, hlast => by simp at hlast
  | k + 2, b :: bs, acc, _, hlast => by
    unfold readStrtabCString
    by_cases hb : (b == 0#8) = true
    · exact ⟨String.ofList acc.reverse, by simp [hb]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hlast' : (bs.drop ((k + 1) - 1)).head? = some 0#8 := by
        simpa [Nat.add_sub_cancel, List.drop_succ_cons] using hlast
      exact readStrtabCString_isSome_of_last_zero_core (k + 1) bs (Char.ofNat b.toNat :: acc)
        (Nat.succ_pos k) hlast'

/-- Read a NUL-terminated `.strtab` entry directly into `List Char` without `String` UTF-8
    encoding overhead during kernel reduction. -/
@[expose] def readStrtabChars : Nat → List (BitVec 8) → List Char → Option (List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | rem + 1, b :: bs, acc =>
    if b == 0#8 then some acc.reverse
    else readStrtabChars rem bs (Char.ofNat b.toNat :: acc)

theorem readStrtabCString_eq_map_chars :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char),
      readStrtabCString rem s acc = (readStrtabChars rem s acc).map String.ofList
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | rem + 1, b :: bs, acc => by
    unfold readStrtabCString readStrtabChars
    by_cases hb : (b == 0#8) = true
    · simp [hb]
    · simp [hb, readStrtabCString_eq_map_chars rem bs (Char.ofNat b.toNat :: acc)]

theorem readStrtabChars_prefix_len :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc cs : List Char),
      readStrtabChars rem s acc = some cs →
      ∃ tail, cs = acc.reverse ++ tail
  | 0, _, _, _, h => by simp [readStrtabChars] at h
  | _ + 1, [], _, _, h => by simp [readStrtabChars] at h
  | rem + 1, b :: bs, acc, cs, h => by
    unfold readStrtabChars at h
    by_cases hb : (b == 0#8) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      exact ⟨[], by rw [← h, List.append_nil]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨tail, ht⟩ := readStrtabChars_prefix_len rem bs (Char.ofNat b.toNat :: acc) cs h
      exact ⟨Char.ofNat b.toNat :: tail, by rw [ht, List.reverse_cons, List.append_assoc]; rfl⟩

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries confirming that **exactly one** defined
    `STT_FUNC` entry equals `target` and has `st_value = expected`. -/
@[expose] noncomputable def fastFindUniqueSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64) :
    Nat → List (BitVec 8) → Bool → Bool
  | 0, _, found => found
  | n + 1, sym, found =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if found then false
          else
            BitVec.ofNat 64 (listReadU64LE sym 8) == expected &&
            fastFindUniqueSymEntry tree strtab strSize target expected n nextSym true
        else if cstrDiffers rem s target then
          fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found
        else
          false
    else
      fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` defines **uniquely** one
    `STT_FUNC` symbol with raw name `target` and address `expected`. -/
@[expose] noncomputable def fastCheckUniqueSym (bytes : List (BitVec 8))
    (target : List (BitVec 8)) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShoff == 0 || eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (_shFlags, shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shLink ≥ eShnum then false
      else
        withNat (shSize / 24) fun totalEntries =>
        withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
        withNat (listReadU32LE strSh 4) fun strType =>
        withNat (listReadU64LE strSh 24) fun strOffset =>
        withNat (listReadU64LE strSh 32) fun strSize =>
        if strType != 3 || strSize == 0 then false
        else
          withList (fastDropBytes shOffset bytes) fun symtab =>
          withList (fastDropBytes strOffset bytes) fun strtab =>
          match buildTailTree 12 strtab with
          | (tree, _) =>
            if (tailTreeDrop tree strtab (strSize - 1)).head? != some 0#8 then false
            else
              fastFindUniqueSymEntry tree strtab strSize target expected totalEntries symtab false

/-- Tail-recursive per-`.symtab`-entry update for `fastFindUniqueSymBatch`. Compares the current
    entry's `.strtab` suffix `s` (bounded by `rem`) against every `(target, expected, found)` in
    `todo` using a single-pass `cstrCmp`, reading `st_value` lazily only when a target matches.
    Returns `none` immediately on duplicate match, mismatched `st_value`, or truncated `.strtab`. -/
@[expose] noncomputable def fastStepUniqueSymTargets (rem : Nat) (s sym : List (BitVec 8)) :
    List (List (BitVec 8) × BitVec 64 × Bool) →
    List (List (BitVec 8) × BitVec 64 × Bool) →
    Option (List (List (BitVec 8) × BitVec 64 × Bool))
  | [], acc => some acc
  | (target, expected, found) :: rest, acc =>
    match cstrCmp rem s target with
    | none => none
    | some false =>
      fastStepUniqueSymTargets rem s sym rest ((target, expected, found) :: acc)
    | some true =>
      if found then none
      else if BitVec.ofNat 64 (listReadU64LE sym 8) == expected then
        fastStepUniqueSymTargets rem s sym rest ((target, expected, true) :: acc)
      else none

/-- Fast single-pass byte-level scan of all `n` `SHT_SYMTAB` entries confirming that every
    `(target, expected, false)` in `st` occurs as **uniquely one** defined `STT_FUNC` entry with
    `st_value = expected`. Decodes `stName`, `tailTreeDrop`, and `rem` once per `STT_FUNC` entry. -/
@[expose] noncomputable def fastFindUniqueSymBatch (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) :
    Nat → List (BitVec 8) → List (List (BitVec 8) × BitVec 64 × Bool) → Bool
  | 0, _, st => st.all fun (_, _, found) => found
  | n + 1, sym, st =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindUniqueSymBatch tree strtab strSize n nextSym st
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        match fastStepUniqueSymTargets rem s sym st [] with
        | none => false
        | some st' => fastFindUniqueSymBatch tree strtab strSize n nextSym st'
    else
      fastFindUniqueSymBatch tree strtab strSize n nextSym st

/-- Batched kernel checker verifying that `SHT_SYMTAB` in `bytes` defines **uniquely** one
    `STT_FUNC` symbol for every `(target, expected)` in `targets`, parsing section headers,
    `.symtab`/`.strtab` slices, and `buildTailTree 12 strtab` **once** for the whole batch. -/
@[expose] noncomputable def fastCheckUniqueSymsBatch (bytes : List (BitVec 8))
    (targets : List (List (BitVec 8) × BitVec 64)) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShoff == 0 || eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (_shFlags, shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shLink ≥ eShnum then false
      else
        withNat (shSize / 24) fun totalEntries =>
        withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
        withNat (listReadU32LE strSh 4) fun strType =>
        withNat (listReadU64LE strSh 24) fun strOffset =>
        withNat (listReadU64LE strSh 32) fun strSize =>
        if strType != 3 || strSize == 0 then false
        else
          withList (fastDropBytes shOffset bytes) fun symtab =>
          withList (fastDropBytes strOffset bytes) fun strtab =>
          match buildTailTree 12 strtab with
          | (tree, _) =>
            if (tailTreeDrop tree strtab (strSize - 1)).head? != some 0#8 then false
            else
              fastFindUniqueSymBatch tree strtab strSize totalEntries symtab
                (targets.map fun (t, e) => (t, e, false))

private theorem fastStepUniqueSymTargets_mem (rem : Nat) (s sym : List (BitVec 8)) :
    ∀ (todo acc st' : List (List (BitVec 8) × BitVec 64 × Bool)),
      fastStepUniqueSymTargets rem s sym todo acc = some st' →
      (∀ x ∈ acc, x ∈ st') ∧
      (∀ target expected found, (target, expected, found) ∈ todo →
        (cstrMatches rem s target = true ∧
          found = false ∧
          BitVec.ofNat 64 (listReadU64LE sym 8) = expected ∧
          (target, expected, true) ∈ st') ∨
        (cstrMatches rem s target = false ∧
          cstrDiffers rem s target = true ∧
          (target, expected, found) ∈ st'))
  | [], acc, st', h => by
    simp only [fastStepUniqueSymTargets, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ _ _ hm => nomatch hm⟩
  | (t0, e0, f0) :: rest, acc, st', h => by
    unfold fastStepUniqueSymTargets at h
    cases hcmp : cstrCmp rem s t0 with
    | none => simp [hcmp] at h
    | some b =>
      cases b with
      | false =>
        simp only [hcmp] at h
        obtain ⟨hacc, hrest⟩ := fastStepUniqueSymTargets_mem rem s sym rest ((t0, e0, f0) :: acc) st' h
        refine ⟨fun x hx => hacc x (List.mem_cons_of_mem _ hx), ?_⟩
        intro target expected found hm
        rcases List.mem_cons.mp hm with hEq | hm'
        · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          have ⟨hnm, hdiff⟩ := cstrCmp_eq_some_false rem s target hcmp
          exact Or.inr ⟨hnm, hdiff, hacc _ (List.mem_cons_self)⟩
        · exact hrest target expected found hm'
      | true =>
        simp only [hcmp] at h
        cases f0 with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hval : (BitVec.ofNat 64 (listReadU64LE sym 8) == e0) with
          | false => simp [hval] at h
          | true =>
            simp only [hval, ↓reduceIte] at h
            obtain ⟨hacc, hrest⟩ := fastStepUniqueSymTargets_mem rem s sym rest ((t0, e0, true) :: acc) st' h
            refine ⟨fun x hx => hacc x (List.mem_cons_of_mem _ hx), ?_⟩
            intro target expected found hm
            rcases List.mem_cons.mp hm with hEq | hm'
            · rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
              rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
              exact Or.inl ⟨cstrCmp_eq_some_true rem s target hcmp, rfl,
                beq_iff_eq.mp hval, hacc _ (List.mem_cons_self)⟩
            · exact hrest target expected found hm'

private theorem fastFindUniqueSymEntry_of_batch (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (st : List (List (BitVec 8) × BitVec 64 × Bool)),
      fastFindUniqueSymBatch tree strtab strSize n sym st = true →
      ∀ target expected found, (target, expected, found) ∈ st →
        fastFindUniqueSymEntry tree strtab strSize target expected n sym found = true
  | 0, _, st, h, target, expected, found, hm => by
    unfold fastFindUniqueSymBatch at h
    unfold fastFindUniqueSymEntry
    exact List.all_eq_true.mp h (target, expected, found) hm
  | n + 1, sym, st, h, target, expected, found, hm => by
    unfold fastFindUniqueSymBatch at h
    unfold fastFindUniqueSymEntry
    simp only [withList_eq, withNat_eq] at h ⊢
    by_cases hfunc : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) = true
    · simp only [hfunc, ↓reduceIte] at h ⊢
      by_cases hname0 : (listReadU32LE sym 0 == 0) = true
      · simp only [hname0, ↓reduceIte] at h ⊢
        exact fastFindUniqueSymEntry_of_batch tree strtab strSize n (fastDropBytes 24 sym) st h
          target expected found hm
      · simp only [hname0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at h
        · simp only [hge, ↓reduceIte] at h ⊢
          cases hstep : fastStepUniqueSymTargets (strSize - listReadU32LE sym 0)
              (tailTreeDrop tree strtab (listReadU32LE sym 0)) sym st [] with
          | none => simp [hstep] at h
          | some st' =>
            simp only [hstep] at h
            obtain ⟨_, hmem'⟩ := fastStepUniqueSymTargets_mem _ _ _ _ _ _ hstep
            rcases hmem' target expected found hm with ⟨hmatch, rfl, hval, hst'⟩ | ⟨hnomatch, hdiff, hst'⟩
            · simp only [hmatch, ↓reduceIte, Bool.false_eq_true, hval, beq_self_eq_true, Bool.true_and]
              exact fastFindUniqueSymEntry_of_batch tree strtab strSize n (fastDropBytes 24 sym) st' h
                target expected true hst'
            · simp only [hnomatch, Bool.false_eq_true, ↓reduceIte, hdiff]
              exact fastFindUniqueSymEntry_of_batch tree strtab strSize n (fastDropBytes 24 sym) st' h
                target expected found hst'
    · simp only [hfunc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact fastFindUniqueSymEntry_of_batch tree strtab strSize n (fastDropBytes 24 sym) st h
        target expected found hm

/-- Every `(target, expected)` pair in a verified `fastCheckUniqueSymsBatch` satisfies the
    single-symbol `fastCheckUniqueSym` checker. -/
theorem fastCheckUniqueSym_of_batch {bytes : List (BitVec 8)}
    {targets : List (List (BitVec 8) × BitVec 64)}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hbatch : fastCheckUniqueSymsBatch bytes targets = true)
    (hmem : (target, expected) ∈ targets) :
    fastCheckUniqueSym bytes target expected = true := by
  unfold fastCheckUniqueSymsBatch at hbatch
  unfold fastCheckUniqueSym
  simp only [withNat_eq, withList_eq] at hbatch ⊢
  by_cases h1 : (listReadU64LE bytes 40 == 0 || listReadU16LE bytes 60 == 0 ||
      listReadU16LE bytes 58 != 64) = true
  · simp [h1] at hbatch
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hbatch ⊢
    cases hfind : fastFindSymtabShdr (listReadU16LE bytes 60)
        (fastDropBytes (listReadU64LE bytes 40) bytes) with
    | none => simp [hfind] at hbatch
    | some tup =>
      rcases tup with ⟨shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
      simp only [hfind] at hbatch ⊢
      by_cases h2 : (shEntsize != 24 || shSize % 24 != 0 || decide (shLink ≥ listReadU16LE bytes 60)) = true
      · simp [h2] at hbatch
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hbatch ⊢
        generalize fastDropBytes (shLink * 64) (fastDropBytes (listReadU64LE bytes 40) bytes) = strSh
          at hbatch ⊢
        by_cases h3 : (listReadU32LE strSh 4 != 3 || listReadU64LE strSh 32 == 0) = true
        · simp [h3] at hbatch
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hbatch ⊢
          cases htree : buildTailTree 12 (fastDropBytes (listReadU64LE strSh 24) bytes) with
          | mk tree tail =>
            simp only [htree] at hbatch ⊢
            by_cases h4 : ((tailTreeDrop tree (fastDropBytes (listReadU64LE strSh 24) bytes)
                (listReadU64LE strSh 32 - 1)).head? != some 0#8) = true
            · simp [h4] at hbatch
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hbatch ⊢
              exact fastFindUniqueSymEntry_of_batch tree _ _ _ _ _ hbatch target expected false
                (List.mem_map.mpr ⟨(target, expected), hmem, rfl⟩)

theorem parseSymtab_shdr_bounds_for {cfg : ElfArchConfig} {elfBytes : List (BitVec 8)}
    {img : ElfImage} {shFlags shOffset shSize shLink shInfo shEntsize : Nat}
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (hshoff : (listReadU64LE elfBytes 40 == 0) = false)
    (hsh0 : (listReadU16LE elfBytes 60 == 0) = false)
    (hshent : (listReadU16LE elfBytes 58 != 64) = false)
    (hfind : findSymtabShdr (listReadU16LE elfBytes 60)
      (elfBytes.drop (listReadU64LE elfBytes 40)) =
      some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize)) :
    ¬ (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 > elfBytes.length) ∧
    (shFlags &&& 0x800 != 0) = false ∧
    ¬ (shOffset + shSize > elfBytes.length) ∧
    (listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 8 &&& 0x800 != 0) = false ∧
    ¬ (listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
        listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
        elfBytes.length) := by
  have hsym := elfImage_parseFor_symbols hparse
  unfold parseSymtab at hsym
  dsimp only at hsym
  simp only [hshoff, hsh0, hshent, Bool.false_eq_true, ↓reduceIte] at hsym
  have ⟨h1, hsym⟩ := except_ite_err_ok_sym hsym
  rw [hfind] at hsym
  have ⟨hcomp, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨h2, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨hscomp, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨h3, _⟩ := except_ite_err_ok_sym hsym
  exact ⟨h1, Bool.eq_false_iff.mpr hcomp, h2, Bool.eq_false_iff.mpr hscomp, h3⟩

end AtomSep.DslBridge

end
