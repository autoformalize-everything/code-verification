/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public meta import Lean

/-!
# ISA-Agnostic Kernel-Speed ELF64 Loader, `ByteTree` / `SliceTree` Carver, & `PT_LOAD` Primitives (`ProofLib.Process.FastElfCore`)

- **Layer / Role**: Untrusted, 100% pure, ISA-agnostic static ELF64 linking infrastructure
  (`ProofLib.Process`, depending only on `AsmCore.Process.Elf64` and `Lean` — zero ISA-specific
  and zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Call-by-value WHNF guards (`withNat`, `withList`, `withBV64`), the `exact_refl_true` tactic,
     and bounded-depth strided list & closed-lambda `BitVec 8` primitives (`fastDrop`,
     `fastDropBytes`, `fastLen`, `fastLenBytes`, `fastLenAndDrop`, `fastLenAndDropBytes`,
     `fastTake`, `fastBytesEq`, `fastGet?`, `skipBytes`, `fastMatchBytes`).
  2. Balanced `ByteTree` (`ByteTree.extractSlice`, `ByteTree.extractSlice_eq_drop_take`) for
     `O(log N + len)` indexed byte-slice extraction.
  3. Symbol-table-free ELF64 descriptor parser and checker parameterized over
     `cfg : AsmCore.Process.ElfArchConfig` (`FastSegDesc`, `FastElfDesc`, `fastParseDescFor`,
     `fastCheckElfDescFor`, `fastCheckElfParseFor`, `exists_parseFor_of_fastCheckDesc`,
     `exists_parseFor_of_fastCheck`, `parseFor_ok_of_fastCheckElfDesc`) slicing `.symtab` once
     and walking symbol entries linearly in `O(|symtab|)` without allocating `String` names.
  4. Single-pass `O(|seg|)` batch subslice verifiers (`checkSortedSubslices`,
     `checkSegDescSubslices`, and balanced `SliceTree` / `checkSliceTree` / `AllSlicesMatch`).
  5. Architecture-agnostic ELF64 header and pre-parsed `PT_LOAD` witness primitives
     (`fastElf64HeaderOkFor`, `fastAnyProgramHeader`, `ParsedPtLoad`, `parsePtLoads`,
     `parsedEntryMapsFileSlice`, `parsedEntryMapsBssRange`, `parsedPtLoadEq`, `parsedPtLoadsEq`,
     `fastPhdrMapsWithLoads`).
-/

public noncomputable section

set_option autoImplicit false

namespace FastElfCore

open AsmCore AsmCore.Process

/-! ## 1. Call-by-Value WHNF Guards & Bounded-Depth List Primitives -/

/-- Force `n` to a ground `Nat` literal in kernel WHNF (`Nat.casesOn (n + 1)`) before invoking `k`,
    preventing call-by-name duplication of unevaluated arithmetic thunks. Definitionally `k n`. -/
@[expose] def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n + 1 with
  | 0 => k 0
  | m + 1 => k m

@[simp] theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := rfl

/-- Force `xs` to head-normal form (`[]` or `x :: xs'`) once before invoking `k`, preventing
    call-by-name duplication of `List.drop` / `fastDrop` thunks across multiple reads in `k`. -/
@[expose] def withList {α β : Type} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => k (x :: xs)

@[simp] theorem withList_eq {α β : Type} (xs : List α) (k : List α → β) :
    withList xs k = k xs := by
  cases xs <;> rfl

/-- Force `v : BitVec 64` to a ground `BitVec.ofNat 64 n` literal in kernel WHNF before invoking `k`. -/
@[expose] def withBV64 {α : Type} (v : BitVec 64) (k : BitVec 64 → α) : α :=
  withNat v.toNat fun n => k (BitVec.ofNat 64 n)

@[simp] theorem withBV64_eq {α : Type} (v : BitVec 64) (k : BitVec 64 → α) :
    withBV64 v k = k v := by
  simp [withBV64]

/-- Implementation for `exact_refl_true`: close a boolean equality goal definitionally equal to
    `true = true` by assigning `@Eq.refl Bool true` directly, deferring boolean reduction to Lean's
    parallel C++ kernel without redundant single-threaded `Meta.isDefEq` evaluation. -/
meta def evalExactReflTrue : Lean.Elab.Tactic.Tactic := fun _ => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one])
    (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  Lean.Elab.Tactic.replaceMainGoal []

/-- Drop up to 4 elements directly via primitive `List.rec` (`0` `_sparseCasesOn` terms, `0`
    `List.cons` allocations, `0` `Nat` counters, symbolic WHNF depth `1`). -/
@[expose] def drop4Raw {α : Type} (xs : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun _ x1 _ =>
  @List.rec α (fun _ => List α) [] (fun _ x2 _ =>
  @List.rec α (fun _ => List α) [] (fun _ x3 _ =>
  @List.rec α (fun _ => List α) [] (fun _ x4 _ => x4)
  x3) x2) x1) xs

private theorem drop4Raw_eq_drop {α : Type} (xs : List α) :
    drop4Raw xs = xs.drop 4 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, xs⟩⟩⟩⟩ <;> rfl

/-- Sequence `step` twice while forcing the midpoint to WHNF first via `List.rec` so C++ kernel
    stack depth is `log₂(K)` on both concrete and symbolic lists. -/
@[expose] def pairStep {α : Type} (step : List α → List α) (xs : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun h t _ => step (h :: t)) (step xs)

private theorem pairStep_eq {α : Type} {step : List α → List α} {k : Nat}
    (hstep : ∀ ys : List α, step ys = ys.drop k) (xs : List α) :
    pairStep step xs = xs.drop (2 * k) := by
  unfold pairStep
  rw [hstep xs]
  cases hd : xs.drop k with
  | nil =>
    have h : (xs.drop k).drop k = [] := by simp [hd]
    rw [List.drop_drop, show k + k = 2 * k by omega] at h
    exact h.symm
  | cons h t =>
    dsimp only
    rw [hstep (h :: t), ← hd, List.drop_drop]
    congr 1; omega

@[expose] def drop8StepRaw  {α : Type} (xs : List α) : List α := pairStep drop4Raw xs
@[expose] def drop16Raw     {α : Type} (xs : List α) : List α := pairStep drop8StepRaw xs
@[expose] def drop32Raw     {α : Type} (xs : List α) : List α := pairStep drop16Raw xs
@[expose] def drop64Raw     {α : Type} (xs : List α) : List α := pairStep drop32Raw xs
@[expose] def drop128Raw    {α : Type} (xs : List α) : List α := pairStep drop64Raw xs
@[expose] def drop256Raw    {α : Type} (xs : List α) : List α := pairStep drop128Raw xs
@[expose] def drop512Raw    {α : Type} (xs : List α) : List α := pairStep drop256Raw xs
@[expose] def drop1024Raw   {α : Type} (xs : List α) : List α := pairStep drop512Raw xs
@[expose] def drop2048Raw   {α : Type} (xs : List α) : List α := pairStep drop1024Raw xs
@[expose] def drop4096Raw   {α : Type} (xs : List α) : List α := pairStep drop2048Raw xs
@[expose] def drop8192Raw   {α : Type} (xs : List α) : List α := pairStep drop4096Raw xs
@[expose] def drop16384Raw  {α : Type} (xs : List α) : List α := pairStep drop8192Raw xs
@[expose] def drop32768Raw  {α : Type} (xs : List α) : List α := pairStep drop16384Raw xs
@[expose] def drop65536Raw  {α : Type} (xs : List α) : List α := pairStep drop32768Raw xs

private theorem drop8StepRaw_eq  {α : Type} (xs : List α) : drop8StepRaw xs  = xs.drop 8     := pairStep_eq drop4Raw_eq_drop xs
private theorem drop16Raw_eq_drop {α : Type} (xs : List α) : drop16Raw xs     = xs.drop 16    := pairStep_eq drop8StepRaw_eq xs
private theorem drop32Raw_eq     {α : Type} (xs : List α) : drop32Raw xs     = xs.drop 32    := pairStep_eq drop16Raw_eq_drop xs
theorem drop64Raw_eq             {α : Type} (xs : List α) : drop64Raw xs     = xs.drop 64    := pairStep_eq drop32Raw_eq xs
private theorem drop128Raw_eq    {α : Type} (xs : List α) : drop128Raw xs    = xs.drop 128   := pairStep_eq drop64Raw_eq xs
private theorem drop256Raw_eq    {α : Type} (xs : List α) : drop256Raw xs    = xs.drop 256   := pairStep_eq drop128Raw_eq xs
private theorem drop512Raw_eq    {α : Type} (xs : List α) : drop512Raw xs    = xs.drop 512   := pairStep_eq drop256Raw_eq xs
private theorem drop1024Raw_eq   {α : Type} (xs : List α) : drop1024Raw xs   = xs.drop 1024  := pairStep_eq drop512Raw_eq xs
private theorem drop2048Raw_eq   {α : Type} (xs : List α) : drop2048Raw xs   = xs.drop 2048  := pairStep_eq drop1024Raw_eq xs
private theorem drop4096Raw_eq   {α : Type} (xs : List α) : drop4096Raw xs   = xs.drop 4096  := pairStep_eq drop2048Raw_eq xs
private theorem drop8192Raw_eq   {α : Type} (xs : List α) : drop8192Raw xs   = xs.drop 8192  := pairStep_eq drop4096Raw_eq xs
private theorem drop16384Raw_eq  {α : Type} (xs : List α) : drop16384Raw xs  = xs.drop 16384 := pairStep_eq drop8192Raw_eq xs
private theorem drop32768Raw_eq  {α : Type} (xs : List α) : drop32768Raw xs  = xs.drop 32768 := pairStep_eq drop16384Raw_eq xs
private theorem drop65536Raw_eq  {α : Type} (xs : List α) : drop65536Raw xs  = xs.drop 65536 := pairStep_eq drop32768Raw_eq xs

/-- Apply `step` `q` times via primitive `Nat.rec` (`0` `Nat.brecOn`), forcing each intermediate
    list to WHNF. -/
@[expose] def iterDropRaw {α : Type} (step : List α → List α) :
    Nat → List α → List α :=
  @Nat.rec (fun _ => List α → List α)
    (fun xs => xs)
    (fun _ ih xs => @List.rec α (fun _ => List α) [] (fun h t _ => ih (h :: t)) (step xs))

private theorem iterDropRaw_eq {α : Type} {step : List α → List α} {k : Nat}
    (hstep : ∀ ys : List α, step ys = ys.drop k) :
    ∀ (q : Nat) (xs : List α), iterDropRaw step q xs = xs.drop (q * k)
  | 0, xs => by change xs = xs.drop (0 * k); simp
  | q + 1, xs => by
    change @List.rec α (fun _ => List α) [] (fun h t _ => iterDropRaw step q (h :: t)) (step xs) =
      xs.drop ((q + 1) * k)
    rw [hstep xs]
    cases hd : xs.drop k with
    | nil =>
      have h : (xs.drop k).drop (q * k) = [] := by simp [hd]
      rw [List.drop_drop, show k + q * k = (q + 1) * k by rw [Nat.succ_mul, Nat.add_comm]] at h
      exact h.symm
    | cons h t =>
      dsimp only
      rw [iterDropRaw_eq hstep q (h :: t), ← hd, List.drop_drop]
      congr 1
      rw [Nat.succ_mul, Nat.add_comm]

/-- Bounded-depth strided list drop (`fastDrop n xs = xs.drop n`, default `maxRecDepth` on
    multi-MiB lists). -/
@[expose] def fastDrop {α : Type} (n : Nat) (xs : List α) : List α :=
  let xs0 := iterDropRaw drop65536Raw (n / 65536) xs
  let r0  := n % 65536
  let xs1 := iterDropRaw drop16384Raw (r0 / 16384) xs0
  let r1  := r0 % 16384
  let xs2 := iterDropRaw drop4096Raw (r1 / 4096) xs1
  let r2  := r1 % 4096
  let xs3 := iterDropRaw drop1024Raw (r2 / 1024) xs2
  let r3  := r2 % 1024
  let xs4 := iterDropRaw drop256Raw (r3 / 256) xs3
  let r4  := r3 % 256
  let xs5 := iterDropRaw drop64Raw (r4 / 64) xs4
  let r5  := r4 % 64
  let xs6 := iterDropRaw drop16Raw (r5 / 16) xs5
  List.drop (r5 % 16) xs6

theorem fastDrop_eq_drop {α : Type} (n : Nat) (xs : List α) :
    fastDrop n xs = xs.drop n := by
  simp only [fastDrop, iterDropRaw_eq drop65536Raw_eq, iterDropRaw_eq drop16384Raw_eq,
    iterDropRaw_eq drop4096Raw_eq, iterDropRaw_eq drop1024Raw_eq,
    iterDropRaw_eq drop256Raw_eq, iterDropRaw_eq drop64Raw_eq,
    iterDropRaw_eq drop16Raw_eq_drop, List.drop_drop]
  congr 1; omega

@[expose] def countBlocks {α : Type} (step : List α → List α) (k : Nat) :
    Nat → Nat → List α → Nat × List α :=
  @Nat.rec (fun _ => Nat → List α → Nat × List α)
    (fun acc xs => (acc, xs))
    (fun _ ih acc xs =>
      @List.rec α (fun _ => Nat × List α)
        (acc, xs)
        (fun h t _ => withNat (acc + k) fun acc' => ih acc' (h :: t))
        (step xs))

private theorem countBlocks_inv {α : Type} {step : List α → List α} {k : Nat}
    (hstep : ∀ ys : List α, step ys = ys.drop k) :
    ∀ (fuel acc : Nat) (xs : List α),
      (countBlocks step k fuel acc xs).1 + (countBlocks step k fuel acc xs).2.length =
        acc + xs.length
  | 0, acc, xs => rfl
  | fuel + 1, acc, xs => by
    change (@List.rec α (fun _ => Nat × List α) (acc, xs)
      (fun h t _ => withNat (acc + k) fun acc' => countBlocks step k fuel acc' (h :: t))
      (step xs)).1 +
      (@List.rec α (fun _ => Nat × List α) (acc, xs)
      (fun h t _ => withNat (acc + k) fun acc' => countBlocks step k fuel acc' (h :: t))
      (step xs)).2.length = acc + xs.length
    rw [hstep xs]
    cases hd : xs.drop k with
    | nil => rfl
    | cons h t =>
      simp only [withNat_eq, countBlocks_inv hstep fuel (acc + k) (h :: t)]
      have hlen : (xs.drop k).length = xs.length - k := List.length_drop
      rw [hd, List.length_cons] at hlen
      rw [List.length_cons]
      omega

/-- Bounded-depth block-strided list length (`fastLen xs = xs.length`, default `maxRecDepth` up to
    `16 MiB`). -/
@[expose] def fastLen {α : Type} (xs : List α) : Nat :=
  let (a0, r0) := countBlocks drop65536Raw 65536 256 0 xs
  let (a1, r1) := countBlocks drop4096Raw  4096  16  a0 r0
  let (a2, r2) := countBlocks drop256Raw   256   16  a1 r1
  let (a3, r3) := countBlocks drop16Raw    16    16  a2 r2
  a3 + r3.length

theorem fastLen_eq_length {α : Type} (xs : List α) : fastLen xs = xs.length := by
  unfold fastLen
  have h0 := countBlocks_inv (α := α) drop65536Raw_eq 256 0 xs
  cases hc0 : countBlocks drop65536Raw 65536 256 0 xs with | mk a0 r0 =>
  rw [hc0] at h0
  dsimp only at h0 ⊢
  have h1 := countBlocks_inv (α := α) drop4096Raw_eq 16 a0 r0
  cases hc1 : countBlocks drop4096Raw 4096 16 a0 r0 with | mk a1 r1 =>
  rw [hc1] at h1
  dsimp only at h1 ⊢
  have h2 := countBlocks_inv (α := α) drop256Raw_eq 16 a1 r1
  cases hc2 : countBlocks drop256Raw 256 16 a1 r1 with | mk a2 r2 =>
  rw [hc2] at h2
  dsimp only at h2 ⊢
  have h3 := countBlocks_inv (α := α) drop16Raw_eq_drop 16 a2 r2
  cases hc3 : countBlocks drop16Raw 16 16 a2 r2 with | mk a3 r3 =>
  rw [hc3] at h3
  dsimp only at h3 ⊢
  omega

/-- Compute `(bytes.length, bytes.drop off)` in a single pass whenever `off < bytes.length`. -/
@[expose] noncomputable def fastLenAndDrop {α : Type} (off : Nat) (bytes : List α) :
    Nat × List α :=
  withList (fastDrop off bytes) fun tail =>
  match tail with
  | [] => (fastLen bytes, [])
  | b :: bs => (off + (fastLen bs + 1), b :: bs)

theorem fastLenAndDrop_eq {α : Type} (off : Nat) (bytes : List α) :
    fastLenAndDrop off bytes = (bytes.length, bytes.drop off) := by
  unfold fastLenAndDrop
  rw [withList_eq, fastDrop_eq_drop]
  cases hd : bytes.drop off with
  | nil => dsimp only; rw [fastLen_eq_length]
  | cons b bs =>
    dsimp only
    rw [fastLen_eq_length]
    have hlen : (bytes.drop off).length = bytes.length - off := List.length_drop
    rw [hd, List.length_cons] at hlen
    exact Prod.ext (by omega) rfl

/-! ### Monomorphic `BitVec 8` Closed-Lambda Kernel Primitives (`has_loose_bvars() == false`) -/

local macro "peel4B%" x:term:max body:term:max : term =>
  `(@List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x1 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x2 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x3 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x4 _ => $body x4)
    x3) x2) x1) $x)

local macro "peel8B%" x:term:max body:term:max : term =>
  `(@List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x1 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x2 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x3 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x4 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x5 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x6 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x7 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) (@List.nil (BitVec 8)) (fun _ x8 _ => $body x8)
    x7) x6) x5) x4) x3) x2) x1) $x)

private theorem peel8B_cont_eq (k : List (BitVec 8) → List (BitVec 8)) (hk : k [] = [])
    (xs : List (BitVec 8)) :
    (peel8B% xs k) = k (xs.drop 8) := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | exact hk.symm

@[expose] def drop4B (xs : List (BitVec 8)) : List (BitVec 8) :=
  peel4B% xs (fun y4 => y4)

@[expose] def drop8B (xs : List (BitVec 8)) : List (BitVec 8) :=
  peel8B% xs (fun y8 => y8)

@[expose] def drop32B (xs : List (BitVec 8)) : List (BitVec 8) :=
  peel8B% xs (fun y8 => peel8B% y8 (fun y16 => peel8B% y16 (fun y24 => peel8B% y24 (fun y32 => y32))))

@[expose] def seqB (step : List (BitVec 8) → List (BitVec 8))
    (xs : List (BitVec 8)) : List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun h t _ => step (h :: t)) (step xs)

@[expose] def drop16B (xs : List (BitVec 8)) : List (BitVec 8) := seqB drop8B xs

@[expose] def drop24B (xs : List (BitVec 8)) : List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun h t _ => drop8B (h :: t)) (drop16B xs)

@[expose] def d64B    (xs : List (BitVec 8)) : List (BitVec 8) := seqB drop32B xs
@[expose] def d128B   (xs : List (BitVec 8)) : List (BitVec 8) := seqB d64B xs
@[expose] def d256B   (xs : List (BitVec 8)) : List (BitVec 8) := seqB d128B xs
@[expose] def d512B   (xs : List (BitVec 8)) : List (BitVec 8) := seqB d256B xs
@[expose] def d1024B  (xs : List (BitVec 8)) : List (BitVec 8) := seqB d512B xs
@[expose] def d2048B  (xs : List (BitVec 8)) : List (BitVec 8) := seqB d1024B xs
@[expose] def d4096B  (xs : List (BitVec 8)) : List (BitVec 8) := seqB d2048B xs
@[expose] def d8192B  (xs : List (BitVec 8)) : List (BitVec 8) := seqB d4096B xs
@[expose] def d16384B (xs : List (BitVec 8)) : List (BitVec 8) := seqB d8192B xs
@[expose] def d32768B (xs : List (BitVec 8)) : List (BitVec 8) := seqB d16384B xs
@[expose] def d65536B (xs : List (BitVec 8)) : List (BitVec 8) := seqB d32768B xs

theorem drop4B_eq_drop (xs : List (BitVec 8)) : drop4B xs = xs.drop 4 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

theorem drop8B_eq_drop (xs : List (BitVec 8)) : drop8B xs = xs.drop 8 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem drop32B_eq_drop (xs : List (BitVec 8)) : drop32B xs = xs.drop 32 := by
  unfold drop32B
  rw [peel8B_cont_eq _ rfl, peel8B_cont_eq _ rfl, peel8B_cont_eq _ rfl, peel8B_cont_eq _ rfl]
  simp only [List.drop_drop]

theorem drop16B_eq_drop (xs : List (BitVec 8)) : drop16B xs = xs.drop 16 :=
  pairStep_eq (α := BitVec 8) drop8B_eq_drop xs

theorem drop24B_eq_drop (xs : List (BitVec 8)) : drop24B xs = xs.drop 24 := by
  unfold drop24B
  rw [drop16B_eq_drop xs]
  cases hd : xs.drop 16 with
  | nil =>
    have h : (xs.drop 16).drop 8 = [] := by simp [hd]
    rw [List.drop_drop] at h
    exact h.symm
  | cons h t =>
    dsimp only
    rw [drop8B_eq_drop, ← hd, List.drop_drop]

theorem d64B_eq            (xs : List (BitVec 8)) : d64B xs    = xs.drop 64    := pairStep_eq drop32B_eq_drop xs
private theorem d128B_eq   (xs : List (BitVec 8)) : d128B xs   = xs.drop 128   := pairStep_eq d64B_eq xs
private theorem d256B_eq   (xs : List (BitVec 8)) : d256B xs   = xs.drop 256   := pairStep_eq d128B_eq xs
private theorem d512B_eq   (xs : List (BitVec 8)) : d512B xs   = xs.drop 512   := pairStep_eq d256B_eq xs
private theorem d1024B_eq  (xs : List (BitVec 8)) : d1024B xs  = xs.drop 1024  := pairStep_eq d512B_eq xs
private theorem d2048B_eq  (xs : List (BitVec 8)) : d2048B xs  = xs.drop 2048  := pairStep_eq d1024B_eq xs
private theorem d4096B_eq  (xs : List (BitVec 8)) : d4096B xs  = xs.drop 4096  := pairStep_eq d2048B_eq xs
private theorem d8192B_eq  (xs : List (BitVec 8)) : d8192B xs  = xs.drop 8192  := pairStep_eq d4096B_eq xs
private theorem d16384B_eq (xs : List (BitVec 8)) : d16384B xs = xs.drop 16384 := pairStep_eq d8192B_eq xs
private theorem d32768B_eq (xs : List (BitVec 8)) : d32768B xs = xs.drop 32768 := pairStep_eq d16384B_eq xs
private theorem d65536B_eq (xs : List (BitVec 8)) : d65536B xs = xs.drop 65536 := pairStep_eq d32768B_eq xs

@[expose] def drop1IterB : Nat → List (BitVec 8) → List (BitVec 8) :=
  @Nat.rec (fun _ => List (BitVec 8) → List (BitVec 8))
    (fun xs => xs)
    (fun _ ih xs => @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun _ t _ => ih t) xs)

private theorem drop1IterB_eq : ∀ (r : Nat) (xs : List (BitVec 8)),
    drop1IterB r xs = xs.drop r
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | r + 1, _ :: t => drop1IterB_eq r t

/-- Monomorphic `BitVec 8` strided drop (`fastDropBytes n xs = xs.drop n`) with closed inner
    `List.rec` lambdas (`0` `instantiate_rev` allocations per byte in kernel WHNF). -/
@[expose] def fastDropBytes (n : Nat) (xs : List (BitVec 8)) : List (BitVec 8) :=
  let xs0 := iterDropRaw d65536B (n / 65536) xs
  let r0  := n % 65536
  let xs1 := iterDropRaw d4096B (r0 / 4096) xs0
  let r1  := r0 % 4096
  let xs2 := iterDropRaw d256B (r1 / 256) xs1
  let r2  := r1 % 256
  let xs3 := iterDropRaw drop32B (r2 / 32) xs2
  drop1IterB (r2 % 32) xs3

theorem fastDropBytes_eq_drop (n : Nat) (xs : List (BitVec 8)) :
    fastDropBytes n xs = xs.drop n := by
  simp only [fastDropBytes, iterDropRaw_eq d65536B_eq, iterDropRaw_eq d4096B_eq,
    iterDropRaw_eq d256B_eq, iterDropRaw_eq drop32B_eq_drop, drop1IterB_eq, List.drop_drop]
  congr 1; omega

/-- Monomorphic `BitVec 8` block-strided length (`fastLenBytes xs = xs.length`). -/
@[expose] def fastLenBytes (xs : List (BitVec 8)) : Nat :=
  let (a0, r0) := countBlocks d65536B 65536 256 0 xs
  let (a1, r1) := countBlocks d4096B  4096  16  a0 r0
  let (a2, r2) := countBlocks d256B   256   16  a1 r1
  let (a3, r3) := countBlocks drop32B 32    8   a2 r2
  a3 + r3.length

theorem fastLenBytes_eq_length (xs : List (BitVec 8)) : fastLenBytes xs = xs.length := by
  unfold fastLenBytes
  have h0 := countBlocks_inv (α := BitVec 8) d65536B_eq 256 0 xs
  cases hc0 : countBlocks d65536B 65536 256 0 xs with | mk a0 r0 =>
  rw [hc0] at h0; dsimp only at h0 ⊢
  have h1 := countBlocks_inv (α := BitVec 8) d4096B_eq 16 a0 r0
  cases hc1 : countBlocks d4096B 4096 16 a0 r0 with | mk a1 r1 =>
  rw [hc1] at h1; dsimp only at h1 ⊢
  have h2 := countBlocks_inv (α := BitVec 8) d256B_eq 16 a1 r1
  cases hc2 : countBlocks d256B 256 16 a1 r1 with | mk a2 r2 =>
  rw [hc2] at h2; dsimp only at h2 ⊢
  have h3 := countBlocks_inv (α := BitVec 8) drop32B_eq_drop 8 a2 r2
  cases hc3 : countBlocks drop32B 32 8 a2 r2 with | mk a3 r3 =>
  rw [hc3] at h3; dsimp only at h3 ⊢
  omega

/-- Monomorphic `BitVec 8` single-pass `(bytes.length, bytes.drop off)` helper. -/
@[expose] def fastLenAndDropBytes (off : Nat) (bytes : List (BitVec 8)) :
    Nat × List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => Nat × List (BitVec 8))
    (fastLenBytes bytes, [])
    (fun b bs _ => (off + (fastLenBytes bs + 1), b :: bs))
    (fastDropBytes off bytes)

theorem fastLenAndDropBytes_eq (off : Nat) (bytes : List (BitVec 8)) :
    fastLenAndDropBytes off bytes = (bytes.length, bytes.drop off) := by
  unfold fastLenAndDropBytes
  rw [fastDropBytes_eq_drop]
  cases hd : bytes.drop off with
  | nil => dsimp only; rw [fastLenBytes_eq_length]
  | cons b bs =>
    dsimp only
    rw [fastLenBytes_eq_length]
    have hlen : (bytes.drop off).length = bytes.length - off := List.length_drop
    rw [hd, List.length_cons] at hlen
    exact Prod.ext (by omega) rfl

/-- Tail-recursive prefix accumulator (`O(1)` kernel stack depth). -/
@[expose] def fastTakeAux {α : Type} : Nat → List α → List α → List α
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, x :: xs, acc => fastTakeAux n xs (x :: acc)

/-- Tail-recursive prefix take (`fastTake n xs = xs.take n`). -/
@[expose] def fastTake {α : Type} (n : Nat) (xs : List α) : List α :=
  fastTakeAux n xs []

private theorem fastTakeAux_eq {α : Type} : ∀ (n : Nat) (xs acc : List α),
    fastTakeAux n xs acc = acc.reverse ++ xs.take n
  | 0, _, acc => by simp [fastTakeAux]
  | _ + 1, [], acc => by simp [fastTakeAux]
  | n + 1, x :: xs, acc => by
    simp [fastTakeAux, fastTakeAux_eq n xs (x :: acc), List.append_assoc]

theorem fastTake_eq_take {α : Type} (n : Nat) (xs : List α) :
    fastTake n xs = xs.take n := by
  simp [fastTake, fastTakeAux_eq]

/-- Tail-recursive byte-list equality check using primitive C++ `Nat.beq` in kernel WHNF. -/
@[expose] def fastBytesEq : List (BitVec 8) → List (BitVec 8) → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    bif Nat.beq x.toFin.val y.toFin.val then fastBytesEq xs ys else false
  | _, _ => false

theorem fastBytesEq_iff : ∀ {xs ys : List (BitVec 8)},
    fastBytesEq xs ys = true ↔ xs = ys
  | [], [] => by simp [fastBytesEq]
  | [], _ :: _ => by simp [fastBytesEq]
  | _ :: _, [] => by simp [fastBytesEq]
  | x :: xs, y :: ys => by
    unfold fastBytesEq
    cases hxy : Nat.beq x.toFin.val y.toFin.val
    · have hne : x ≠ y := fun h => by
        subst h
        rw [Nat.beq_refl] at hxy
        cases hxy
      rw [Bool.cond_false]
      simp [hne]
    · have heq : x = y := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hxy))
      subst heq
      rw [Bool.cond_true]
      simp [fastBytesEq_iff]

theorem fastBytesEq_sound {xs ys : List (BitVec 8)} (h : fastBytesEq xs ys = true) : xs = ys :=
  fastBytesEq_iff.mp h

/-- Tail-recursive list index lookup (`fastGet? xs i = xs[i]?`). -/
@[expose] def fastGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => fastGet? xs n

theorem fastGet?_eq_getElem? {α : Type} : ∀ (xs : List α) (i : Nat),
    fastGet? xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => fastGet?_eq_getElem? xs n

theorem fastGet?_mem {α : Type} : ∀ {xs : List α} {idx : Nat} {x : α},
    fastGet? xs idx = some x → x ∈ xs
  | [], _, _, h => by cases h
  | y :: _, 0, _, h => by
    cases h
    exact List.Mem.head _
  | _ :: ys, n + 1, _, h => List.Mem.tail _ (fastGet?_mem h)

/-! ## 2. Balanced `ByteTree` for `O(log N + len)` Segment & File Slice Extraction -/

/-- Balanced binary tree of byte chunks cached with `(leftSize, totalSize)` at internal nodes for
    `O(log N + len)` random-access slice extraction. -/
inductive ByteTree where
  | leaf (bytes : List (BitVec 8))
  | node (leftSize totalSize : Nat) (left right : ByteTree)
  deriving Repr, Inhabited

/-- Cached byte count of `t`. -/
@[expose] def ByteTree.size : ByteTree → Nat
  | .leaf bs => bs.length
  | .node _ tot _ _ => tot

/-- Concatenated flat byte list represented by `t`. -/
@[expose] def ByteTree.toList : ByteTree → List (BitVec 8)
  | .leaf bs => bs
  | .node _ _ l r => l.toList ++ r.toList

/-- Structural size-caching invariant on `ByteTree`. -/
@[expose] def ByteTree.WF : ByteTree → Prop
  | .leaf _ => True
  | .node lsz tot l r => l.WF ∧ r.WF ∧ lsz = l.size ∧ tot = lsz + r.size

theorem ByteTree.toList_length : ∀ {t : ByteTree}, t.WF → t.toList.length = t.size
  | .leaf _, _ => rfl
  | .node _ _ _ _, ⟨hl, hr, rfl, rfl⟩ => by
    simp [ByteTree.toList, ByteTree.size, ByteTree.toList_length hl, ByteTree.toList_length hr]

/-- Extract bytes `[off, off + len)` from `t` in `O(depth(t) + len)` steps. -/
@[expose] noncomputable def ByteTree.extractSlice : ByteTree → Nat → Nat → List (BitVec 8)
  | _, _, 0 => []
  | .leaf bs, off, len => fastTake len (fastDrop off bs)
  | .node lsz tot l r, off, len =>
    if off ≥ tot then []
    else if off + len ≤ lsz then
      l.extractSlice off len
    else if lsz ≤ off then
      withNat (off - lsz) fun roff =>
      r.extractSlice roff len
    else
      withNat (lsz - off) fun llen =>
      withNat (len - llen) fun rlen =>
      l.extractSlice off llen ++ r.extractSlice 0 rlen

theorem ByteTree.extractSlice_eq_drop_take :
    ∀ {t : ByteTree}, t.WF → ∀ (off len : Nat),
      t.extractSlice off len = (t.toList.drop off).take len
  | .leaf bs, _, off, 0 => by simp [ByteTree.extractSlice]
  | .leaf bs, _, off, len + 1 => by
    simp [ByteTree.extractSlice, ByteTree.toList, fastTake_eq_take, fastDrop_eq_drop]
  | .node lsz tot l r, ⟨hl, hr, hlsz, htot⟩, off, 0 => by
    simp [ByteTree.extractSlice]
  | .node lsz tot l r, ⟨hl, hr, hlsz, htot⟩, off, len + 1 => by
    have hllen : l.toList.length = lsz := (ByteTree.toList_length hl).trans hlsz.symm
    have hrlen : r.toList.length = r.size := ByteTree.toList_length hr
    simp only [ByteTree.extractSlice, ByteTree.toList, withNat_eq]
    by_cases hge : off ≥ tot
    · simp only [hge, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by rw [List.length_append, hllen, hrlen]; omega), List.take_nil]
    · simp only [hge, ↓reduceIte]
      by_cases hleft : off + (len + 1) ≤ lsz
      · simp only [hleft, ↓reduceIte, ByteTree.extractSlice_eq_drop_take hl off (len + 1)]
        rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by rw [List.length_drop, hllen]; omega)]
      · simp only [hleft, ↓reduceIte]
        by_cases hright : lsz ≤ off
        · simp only [hright, ↓reduceIte,
            ByteTree.extractSlice_eq_drop_take hr (off - lsz) (len + 1)]
          have hdl : l.toList.drop off = [] := List.drop_eq_nil_of_le (by omega)
          rw [List.drop_append, hdl, List.nil_append, hllen]
        · simp only [hright, ↓reduceIte,
            ByteTree.extractSlice_eq_drop_take hl off (lsz - off),
            ByteTree.extractSlice_eq_drop_take hr 0 (len + 1 - (lsz - off)), List.drop_zero]
          have hdl_len : (l.toList.drop off).length = lsz - off := by
            rw [List.length_drop, hllen]
          have htake_self : (l.toList.drop off).take (lsz - off) = l.toList.drop off :=
            List.take_of_length_le (by omega)
          have htake_full : (l.toList.drop off).take (len + 1) = l.toList.drop off :=
            List.take_of_length_le (by omega)
          rw [List.drop_append_of_le_length (by omega), htake_self,
              List.take_append, hdl_len, htake_full]

/-- Read byte at `off` from `t` (`0` when out of range), matching `listGetByte`. -/
@[expose] noncomputable def ByteTree.getByte (t : ByteTree) (off : Nat) : Nat :=
  listGetByte (t.extractSlice off 1) 0

/-- Read little-endian `u16` at `off` from `t`, matching `listReadU16LE`. -/
@[expose] noncomputable def ByteTree.readU16LE (t : ByteTree) (off : Nat) : Nat :=
  listReadU16LE (t.extractSlice off 2) 0

/-- Read little-endian `u32` at `off` from `t`, matching `listReadU32LE`. -/
@[expose] noncomputable def ByteTree.readU32LE (t : ByteTree) (off : Nat) : Nat :=
  listReadU32LE (t.extractSlice off 4) 0

/-- Read little-endian `u64` at `off` from `t`, matching `listReadU64LE`. -/
@[expose] noncomputable def ByteTree.readU64LE (t : ByteTree) (off : Nat) : Nat :=
  listReadU64LE (t.extractSlice off 8) 0

/-! ## 3. Symbol-Table-Free `FastElfDesc` & Single-Slice `O(|symtab|)` `fastCheckElfDescFor` -/

/-- Compact scalar descriptor of a page-aligned `PT_LOAD` region emitted by `ElfImage.parseFor`. -/
structure FastSegDesc where
  start      : BitVec 64
  perm       : Perm
  regionSize : Nat
  fileStart  : Nat
  fileLen    : Nat
  padLen     : Nat
  nonAnonLen : Nat
  deriving DecidableEq, Repr

/-- Realize the segment byte slice of `d` from `bytes` using lazy `drop` / `take` / `replicate`
    matching `AsmCore.Process.parseProgramHeaderFor`. -/
@[expose] def FastSegDesc.toBytes (bytes : List (BitVec 8)) (d : FastSegDesc) : List (BitVec 8) :=
  if d.fileLen == 0 then
    List.replicate d.padLen 0#8
  else
    let fileBytes := (bytes.drop d.fileStart).take d.fileLen
    if d.padLen == 0 then fileBytes else fileBytes ++ List.replicate d.padLen 0#8

/-- Realize `d` as a `Snapshot.Region` over `bytes`. -/
@[expose] def FastSegDesc.toRegion (bytes : List (BitVec 8)) (d : FastSegDesc) : Snapshot.Region :=
  { start      := d.start
    perm       := d.perm
    bytes      := d.toBytes bytes
    nonAnonLen := d.nonAnonLen }

/-- Scalar invariant guaranteeing `(d.toBytes bytes).length = d.regionSize`. -/
def FastSegDesc.ValidFor (fileSize : Nat) (d : FastSegDesc) : Prop :=
  d.fileStart + d.fileLen ≤ fileSize ∧ d.fileLen + d.padLen = d.regionSize

theorem FastSegDesc.toBytes_length {bytes : List (BitVec 8)} {d : FastSegDesc}
    (hv : d.ValidFor bytes.length) :
    (d.toBytes bytes).length = d.regionSize := by
  rcases hv with ⟨hfile, hsum⟩
  unfold FastSegDesc.toBytes
  by_cases hfl : (d.fileLen == 0) = true
  · have hfl0 : d.fileLen = 0 := beq_iff_eq.mp hfl
    simp [hfl0] at hsum ⊢
    exact hsum
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    have htake_len : ((bytes.drop d.fileStart).take d.fileLen).length = d.fileLen := by
      rw [List.length_take, List.length_drop]
      omega
    by_cases hpad : (d.padLen == 0) = true
    · simp [hpad, htake_len]
      have hpad0 : d.padLen = 0 := beq_iff_eq.mp hpad
      omega
    · simp [hpad, List.length_append, htake_len, List.length_replicate, hsum]

/-- Unconditional `take ++ replicate` representation of `FastSegDesc.toBytes`. -/
theorem FastSegDesc.toBytes_eq_append (bytes : List (BitVec 8)) (d : FastSegDesc) :
    d.toBytes bytes = (bytes.drop d.fileStart).take d.fileLen ++ List.replicate d.padLen 0#8 := by
  unfold FastSegDesc.toBytes
  by_cases hfl : (d.fileLen == 0) = true
  · have hfl0 : d.fileLen = 0 := beq_iff_eq.mp hfl
    simp [hfl0]
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hpad : (d.padLen == 0) = true
    · have hpad0 : d.padLen = 0 := beq_iff_eq.mp hpad
      simp [hpad0]
    · simp [hpad]

/-- Compact scalar descriptor of a parsed `ElfImage` (with `symbols := []`). -/
structure FastElfDesc where
  entry     : BitVec 64
  phdrVaddr : BitVec 64
  phent     : Nat := 56
  phnum     : Nat
  segments  : List FastSegDesc
  brkStart  : BitVec 64
  deriving DecidableEq, Repr

/-- Realize `desc` as an `ElfImage` (with `symbols := []`) over `bytes`. -/
@[expose] def FastElfDesc.toElfImage (desc : FastElfDesc) (bytes : List (BitVec 8)) : ElfImage :=
  { entry     := desc.entry
    phdrVaddr := desc.phdrVaddr
    phent     := desc.phent
    phnum     := desc.phnum
    segments  := desc.segments.map (FastSegDesc.toRegion bytes)
    brkStart  := desc.brkStart
    symbols   := [] }

/-- Insert a `FastSegDesc` ordered by ascending `start.toNat`, mirroring `insertRegionSorted`. -/
@[expose] def insertSegDescSorted (d : FastSegDesc) : List FastSegDesc → List FastSegDesc
  | [] => [d]
  | q :: qs =>
    if d.start.toNat ≤ q.start.toNat then d :: q :: qs
    else q :: insertSegDescSorted d qs

private theorem insertSegDescSorted_map (bytes : List (BitVec 8)) (d : FastSegDesc) :
    ∀ (ds : List FastSegDesc),
      (insertSegDescSorted d ds).map (FastSegDesc.toRegion bytes) =
        insertRegionSorted (d.toRegion bytes) (ds.map (FastSegDesc.toRegion bytes))
  | [] => rfl
  | q :: qs => by
    simp only [insertSegDescSorted, List.map_cons, insertRegionSorted]
    by_cases h : d.start.toNat ≤ q.start.toNat
    · simp [h, FastSegDesc.toRegion]
    · simp [h, FastSegDesc.toRegion, insertSegDescSorted_map bytes d qs]

private theorem insertSegDescSorted_valid {fileSize : Nat} {d : FastSegDesc}
    (hd : d.ValidFor fileSize) :
    ∀ {ds : List FastSegDesc},
      (∀ x ∈ ds, x.ValidFor fileSize) →
      ∀ r ∈ insertSegDescSorted d ds, r.ValidFor fileSize
  | [], _ => by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact hd
  | q0 :: qs, hds => by
    intro r hr
    simp only [insertSegDescSorted] at hr
    by_cases hle : d.start.toNat ≤ q0.start.toNat
    · simp only [hle, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | rfl | hmem
      · exact hd
      · exact hds r List.mem_cons_self
      · exact hds r (List.mem_cons_of_mem _ hmem)
    · simp only [hle, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | hmem
      · exact hds r List.mem_cons_self
      · exact insertSegDescSorted_valid hd (fun x hx => hds x (List.mem_cons_of_mem _ hx)) r hmem

/-- `O(1)` descriptor mirror of `regionAlignedValidFor cfg` (never calls `List.length`). -/
@[expose] def fastRegionAlignedValidDescFor (cfg : ElfArchConfig) (d : FastSegDesc) : Bool :=
  let len := d.regionSize
  d.start.toNat ≥ Obj.pageSize &&
  d.start.toNat % Obj.pageSize == 0 &&
  len > 0 &&
  len % Obj.pageSize == 0 &&
  d.start.toNat + len ≤ cfg.vaLimit.toNat &&
  !(d.perm.w && d.perm.x) &&
  (d.perm.r || d.perm.w || d.perm.x)

@[expose] def fastRegionsDisjointDescFor (cfg : ElfArchConfig) : List FastSegDesc → Bool
  | [] => true
  | [d] => fastRegionAlignedValidDescFor cfg d
  | d1 :: d2 :: rest =>
    fastRegionAlignedValidDescFor cfg d1 &&
    d1.start.toNat + d1.regionSize ≤ d2.start.toNat &&
    fastRegionsDisjointDescFor cfg (d2 :: rest)

@[expose] def fastEntryInExecDescFor (cfg : ElfArchConfig) (entry : BitVec 64)
    (segs : List FastSegDesc) : Bool :=
  (cfg.entryAlign == 0 || entry.toNat % cfg.entryAlign == 0) &&
  segs.any fun d =>
    d.perm.x &&
    d.start.toNat ≤ entry.toNat &&
    entry.toNat + cfg.entryMinBytes ≤ d.start.toNat + d.regionSize

/-- `O(|segments|)` descriptor mirror of `ElfImage.WellFormedFor cfg`. -/
@[expose] def fastWellFormedDescFor (cfg : ElfArchConfig) (desc : FastElfDesc) : Bool :=
  !desc.segments.isEmpty &&
  desc.phent == 56 &&
  fastRegionsDisjointDescFor cfg desc.segments &&
  fastEntryInExecDescFor cfg desc.entry desc.segments &&
  desc.brkStart.toNat % Obj.pageSize == 0 &&
  desc.segments.all (fun d => d.start.toNat + d.regionSize ≤ desc.brkStart.toNat)

private theorem fastRegionAlignedValidDescFor_eq (cfg : ElfArchConfig) {bytes : List (BitVec 8)}
    {d : FastSegDesc} (hv : d.ValidFor bytes.length) :
    fastRegionAlignedValidDescFor cfg d = regionAlignedValidFor cfg (d.toRegion bytes) := by
  unfold fastRegionAlignedValidDescFor regionAlignedValidFor FastSegDesc.toRegion
  dsimp only
  rw [FastSegDesc.toBytes_length hv]

private theorem fastRegionsDisjointDescFor_eq (cfg : ElfArchConfig) {bytes : List (BitVec 8)} :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.ValidFor bytes.length) →
      fastRegionsDisjointDescFor cfg ds =
        regionsDisjointAndAlignedFor cfg (ds.map (FastSegDesc.toRegion bytes))
  | [], _ => rfl
  | [d], hds => fastRegionAlignedValidDescFor_eq cfg (hds d List.mem_cons_self)
  | d1 :: d2 :: rest, hds => by
    have hd1 : d1.ValidFor bytes.length := hds d1 List.mem_cons_self
    have htail : ∀ d ∈ d2 :: rest, d.ValidFor bytes.length :=
      fun d hd => hds d (List.mem_cons_of_mem _ hd)
    simp only [fastRegionsDisjointDescFor, List.map_cons, regionsDisjointAndAlignedFor,
      fastRegionAlignedValidDescFor_eq cfg hd1, FastSegDesc.toBytes_length hd1,
      fastRegionsDisjointDescFor_eq cfg htail, FastSegDesc.toRegion]

private theorem fastEntryAnyDescFor_eq (cfg : ElfArchConfig) {bytes : List (BitVec 8)}
    (entry : BitVec 64) :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.ValidFor bytes.length) →
      (ds.any fun d =>
        d.perm.x && decide (d.start.toNat ≤ entry.toNat) &&
          decide (entry.toNat + cfg.entryMinBytes ≤ d.start.toNat + d.regionSize)) =
      ((ds.map (FastSegDesc.toRegion bytes)).any fun r =>
        r.perm.x && decide (r.start.toNat ≤ entry.toNat) &&
          decide (entry.toNat + cfg.entryMinBytes ≤ r.start.toNat + r.bytes.length))
  | [], _ => rfl
  | d :: ds, hds => by
    have hd : d.ValidFor bytes.length := hds d List.mem_cons_self
    have htail : ∀ x ∈ ds, x.ValidFor bytes.length := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.any_cons, FastSegDesc.toRegion,
      FastSegDesc.toBytes_length hd, fastEntryAnyDescFor_eq cfg entry htail]

private theorem fastEntryInExecDescFor_eq (cfg : ElfArchConfig) {bytes : List (BitVec 8)}
    (entry : BitVec 64) {ds : List FastSegDesc} (hds : ∀ d ∈ ds, d.ValidFor bytes.length) :
    fastEntryInExecDescFor cfg entry ds =
      entryInExecRegionFor cfg entry (ds.map (FastSegDesc.toRegion bytes)) := by
  unfold fastEntryInExecDescFor entryInExecRegionFor
  rw [fastEntryAnyDescFor_eq cfg entry hds]

private theorem fastAllBrkDesc_eq {bytes : List (BitVec 8)} (brkStart : BitVec 64) :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.ValidFor bytes.length) →
      (ds.all fun d => decide (d.start.toNat + d.regionSize ≤ brkStart.toNat)) =
        ((ds.map (FastSegDesc.toRegion bytes)).all fun r =>
          decide (r.start.toNat + r.bytes.length ≤ brkStart.toNat))
  | [], _ => rfl
  | d :: ds, hds => by
    have hd : d.ValidFor bytes.length := hds d List.mem_cons_self
    have htail : ∀ x ∈ ds, x.ValidFor bytes.length := fun x hx => hds x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.all_cons, FastSegDesc.toRegion,
      FastSegDesc.toBytes_length hd, fastAllBrkDesc_eq brkStart htail]

theorem fastWellFormedDescFor_eq (cfg : ElfArchConfig) {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hv : ∀ d ∈ desc.segments, d.ValidFor bytes.length) :
    fastWellFormedDescFor cfg desc = (desc.toElfImage bytes).WellFormedFor cfg := by
  unfold fastWellFormedDescFor ElfImage.WellFormedFor FastElfDesc.toElfImage
  have hempty : desc.segments.isEmpty = (desc.segments.map (FastSegDesc.toRegion bytes)).isEmpty := by
    cases desc.segments <;> rfl
  simp only [hempty, fastRegionsDisjointDescFor_eq cfg hv,
    fastEntryInExecDescFor_eq cfg desc.entry hv, fastAllBrkDesc_eq desc.brkStart hv]

/-- Parse and validate a single 56-byte program header into a scalar `FastSegDesc` without slicing
    `bytes`, parameterized by `cfg : ElfArchConfig`. -/
@[expose] def fastParseProgramHeaderFor (cfg : ElfArchConfig) (fileSize : Nat)
    (ph : List (BitVec 8)) (ePhoff ePhBytes : Nat) (accSegs : List FastSegDesc)
    (accPhdrVaddr : BitVec 64) (accMaxEnd : Nat) :
    Option (List FastSegDesc × BitVec 64 × Nat) :=
  withNat (listReadU32LE ph 0) fun pType =>
  withNat (listReadU32LE ph 4) fun pFlags =>
  withNat (listReadU64LE ph 8) fun pOffset =>
  withNat (listReadU64LE ph 16) fun pVaddr =>
  withNat (listReadU64LE ph 32) fun pFilesz =>
  withNat (listReadU64LE ph 40) fun pMemsz =>
  if pType == 0 then
    some (accSegs, accPhdrVaddr, accMaxEnd)
  else if pType == 2 then
    none
  else if pType == 3 then
    none
  else if pType == 6 then
    some (accSegs, BitVec.ofNat 64 pVaddr, accMaxEnd)
  else if pType == 0x6474e551 then
    if (pFlags &&& 1) != 0 then none else some (accSegs, accPhdrVaddr, accMaxEnd)
  else if pType == 4 || pType == 7 || pType == 0x6474e550 || pType == 0x6474e552 ||
          pType == 0x6474e553 || (cfg.acceptArmExidx && pType == 0x70000002) then
    some (accSegs, accPhdrVaddr, accMaxEnd)
  else if pType == 1 then
    if pMemsz == 0 then
      some (accSegs, accPhdrVaddr, accMaxEnd)
    else if pOffset + pFilesz > fileSize then none
    else if pFilesz > pMemsz then none
    else if pVaddr < Obj.pageSize then none
    else if pVaddr % Obj.pageSize != pOffset % Obj.pageSize then none
    else
      let perm : Perm :=
        { r := (pFlags &&& 4) != 0
          w := (pFlags &&& 2) != 0
          x := (pFlags &&& 1) != 0 }
      if perm.w && perm.x then none
      else if !(perm.r || perm.w || perm.x) then none
      else if pFilesz < pMemsz && !perm.w then none
      else
        withNat (pageAlignDown pVaddr) fun pageStart =>
        withNat (pVaddr - pageStart) fun lead =>
        withNat (pageAlignUp (pVaddr + pMemsz)) fun pageEnd =>
        if pageEnd > cfg.vaLimit.toNat then none
        else
          withNat (pageEnd - pageStart) fun regionSize =>
          let (fileStart, fileLen, padLen) :=
            if pFilesz == pMemsz then
              let fs := pOffset - lead
              let avail := Nat.min regionSize (fileSize - fs)
              (fs, avail, regionSize - avail)
            else if pFilesz > 0 then
              let fs := pOffset - lead
              let fl := (pOffset + pFilesz) - fs
              (fs, fl, pageEnd - (pVaddr + pFilesz))
            else
              (0, 0, regionSize)
          let nonAnonLen := if pFilesz > 0 then pageAlignUp (pVaddr + pFilesz) - pageStart else 0
          let seg : FastSegDesc :=
            { start      := BitVec.ofNat 64 pageStart
              perm       := perm
              regionSize := regionSize
              fileStart  := fileStart
              fileLen    := fileLen
              padLen     := padLen
              nonAnonLen := nonAnonLen }
          let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
          let fileMapEnd   := pOffset + pFilesz
          let phdrVaddr' :=
            if accPhdrVaddr != 0#64 then accPhdrVaddr
            else if fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
              BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
                (if fileMapStart == pOffset then lead else 0))
            else 0#64
          some (insertSegDescSorted seg accSegs, phdrVaddr', Nat.max accMaxEnd pageEnd)
  else
    none

private theorem fastParseProgramHeaderFor_sound (cfg : ElfArchConfig) {bytes ph : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat}
    {accSegs accSegs' : List FastSegDesc} {accPhdr phdr' : BitVec 64} {accMax max' : Nat}
    (hfs : fileSize = bytes.length)
    (hacc : ∀ d ∈ accSegs, d.ValidFor fileSize)
    (h : fastParseProgramHeaderFor cfg fileSize ph ePhoff ePhBytes accSegs accPhdr accMax =
      some (accSegs', phdr', max')) :
    (∀ d ∈ accSegs', d.ValidFor fileSize) ∧
    parseProgramHeaderFor cfg bytes fileSize ph ePhoff ePhBytes
      (accSegs.map (FastSegDesc.toRegion bytes)) accPhdr accMax =
      .ok (accSegs'.map (FastSegDesc.toRegion bytes), phdr', max') := by
  unfold fastParseProgramHeaderFor at h
  simp only [withNat_eq] at h
  unfold parseProgramHeaderFor
  generalize listReadU32LE ph 0 = pType at h ⊢
  generalize listReadU32LE ph 4 = pFlags at h ⊢
  generalize listReadU64LE ph 8 = pOffset at h ⊢
  generalize listReadU64LE ph 16 = pVaddr at h ⊢
  generalize listReadU64LE ph 32 = pFilesz at h ⊢
  generalize listReadU64LE ph 40 = pMemsz at h ⊢
  by_cases ht0 : (pType == 0) = true
  · simp only [ht0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [ht0, ↓reduceIte]
    exact ⟨hacc, rfl⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases ht2 : (pType == 2) = true
    · simp only [ht2, ↓reduceIte] at h; nomatch h
    · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases ht3 : (pType == 3) = true
      · simp only [ht3, ↓reduceIte] at h; nomatch h
      · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases ht6 : (pType == 6) = true
        · simp only [ht6, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [ht6, ↓reduceIte]
          exact ⟨hacc, rfl⟩
        · simp only [ht6, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases htStack : (pType == 0x6474e551) = true
          · simp only [htStack, ↓reduceIte] at h ⊢
            by_cases hpf : ((pFlags &&& 1) != 0) = true
            · simp only [hpf, ↓reduceIte] at h; nomatch h
            · simp only [hpf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              simp only [hpf, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hacc, rfl⟩
          · simp only [htStack, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases htOther : (pType == 4 || pType == 7 || pType == 0x6474e550 ||
                pType == 0x6474e552 || pType == 0x6474e553 ||
                (cfg.acceptArmExidx && pType == 0x70000002)) = true
            · simp only [htOther, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              simp only [htOther, ↓reduceIte]
              exact ⟨hacc, rfl⟩
            · simp only [htOther, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases ht1 : (pType == 1) = true
              · simp only [ht1, ↓reduceIte] at h ⊢
                by_cases hmz0 : (pMemsz == 0) = true
                · simp only [hmz0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  simp only [hmz0, ↓reduceIte]
                  exact ⟨hacc, rfl⟩
                · simp only [hmz0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hc1 : pOffset + pFilesz > fileSize
                  · simp only [hc1, ↓reduceIte] at h; nomatch h
                  · simp only [hc1, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
                    by_cases hc2 : pFilesz > pMemsz
                    · simp only [hc2, ↓reduceIte] at h; nomatch h
                    · simp only [hc2, ↓reduceIte] at h ⊢
                      by_cases hc3 : pVaddr < Obj.pageSize
                      · simp only [hc3, ↓reduceIte] at h; nomatch h
                      · simp only [hc3, ↓reduceIte] at h ⊢
                        by_cases hc4 : (pVaddr % Obj.pageSize != pOffset % Obj.pageSize) = true
                        · simp only [hc4, ↓reduceIte] at h; nomatch h
                        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          by_cases hc5 : (((pFlags &&& 2) != 0) && ((pFlags &&& 1) != 0)) = true
                          · simp only [hc5, ↓reduceIte] at h; nomatch h
                          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            by_cases hc6 : (!(((pFlags &&& 4) != 0) || ((pFlags &&& 2) != 0) ||
                                ((pFlags &&& 1) != 0))) = true
                            · simp only [hc6, ↓reduceIte] at h; nomatch h
                            · simp only [hc6, Bool.false_eq_true, ↓reduceIte] at h ⊢
                              by_cases hc7 : (decide (pFilesz < pMemsz) && !((pFlags &&& 2) != 0)) = true
                              · simp only [hc7, ↓reduceIte] at h; nomatch h
                              · simp only [hc7, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                generalize hps_def : pageAlignDown pVaddr = pageStart at h ⊢
                                generalize hlead_def : pVaddr - pageStart = lead at h ⊢
                                generalize hpe_def : pageAlignUp (pVaddr + pMemsz) = pageEnd at h ⊢
                                by_cases hc8 : pageEnd > cfg.vaLimit.toNat
                                · simp only [hc8, ↓reduceIte] at h; nomatch h
                                · simp only [hc8, ↓reduceIte,
                                    Option.some.injEq, Prod.mk.injEq] at h ⊢
                                  rcases h with ⟨hsegs, hphdr, hmax⟩
                                  subst hsegs hphdr hmax
                                  let perm : Perm :=
                                    { r := (pFlags &&& 4) != 0
                                      w := (pFlags &&& 2) != 0
                                      x := (pFlags &&& 1) != 0 }
                                  have hmz_pos : 0 < pMemsz := by
                                    simp only [beq_iff_eq] at hmz0
                                    omega
                                  have hpage_sz : Obj.pageSize = 4096 := rfl
                                  have hcong : pVaddr % 4096 = pOffset % 4096 := by
                                    have hc4' : ¬(pVaddr % Obj.pageSize != pOffset % Obj.pageSize) = true := hc4
                                    rw [hpage_sz] at hc4'
                                    simp only [bne_iff_ne, ne_eq, Classical.not_not] at hc4'
                                    exact hc4'
                                  have hps_eq : pageStart = (pVaddr / 4096) * 4096 := by
                                    rw [← hps_def]; unfold pageAlignDown; rw [hpage_sz]
                                  have hps_le : pageStart ≤ pVaddr := by omega
                                  have hpe_ge : pVaddr + pMemsz ≤ pageEnd := by
                                    rw [← hpe_def]; unfold pageAlignUp; rw [hpage_sz]; omega
                                  have hlead_le : lead ≤ pOffset := by omega
                                  let regionSize := pageEnd - pageStart
                                  have hrs_pos : 0 < regionSize := by dsimp only [regionSize]; omega
                                  let tup :=
                                    if pFilesz == pMemsz then
                                      let fs := pOffset - lead
                                      let avail := Nat.min regionSize (fileSize - fs)
                                      (fs, avail, regionSize - avail)
                                    else if pFilesz > 0 then
                                      let fs := pOffset - lead
                                      let fl := (pOffset + pFilesz) - fs
                                      (fs, fl, pageEnd - (pVaddr + pFilesz))
                                    else
                                      (0, 0, regionSize)
                                  let seg : FastSegDesc :=
                                    { start      := BitVec.ofNat 64 pageStart
                                      perm       := perm
                                      regionSize := regionSize
                                      fileStart  := tup.1
                                      fileLen    := tup.2.1
                                      padLen     := tup.2.2
                                      nonAnonLen := if pFilesz > 0 then pageAlignUp (pVaddr + pFilesz) - pageStart else 0 }
                                  have hseg_valid_and_bytes :
                                      seg.ValidFor fileSize ∧
                                      seg.toBytes bytes =
                                        (if pFilesz == pMemsz then
                                          let fileStart := pOffset - lead
                                          let avail := Nat.min regionSize (fileSize - fileStart)
                                          let fileBytes := (bytes.drop fileStart).take avail
                                          let padLen := regionSize - avail
                                          if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
                                        else if pFilesz > 0 then
                                          let fileStart := pOffset - lead
                                          let fileLen := (pOffset + pFilesz) - fileStart
                                          let fileBytes := (bytes.drop fileStart).take fileLen
                                          let tailLen := pageEnd - (pVaddr + pFilesz)
                                          if tailLen == 0 then fileBytes else fileBytes ++ List.replicate tailLen 0#8
                                        else
                                          List.replicate regionSize 0#8) := by
                                    by_cases hfm : (pFilesz == pMemsz) = true
                                    · have hfm_eq : pFilesz = pMemsz := beq_iff_eq.mp hfm
                                      have havail_pos : 0 < Nat.min regionSize (fileSize - (pOffset - lead)) := by
                                        dsimp only [regionSize]; rw [Nat.min_eq_min]; omega
                                      have havail_nz : (Nat.min regionSize (fileSize - (pOffset - lead)) == 0) = false := by
                                        rw [beq_eq_false_iff_ne]; omega
                                      refine ⟨⟨by dsimp [FastSegDesc.ValidFor, seg, tup, regionSize]; simp only [hfm, ↓reduceIte, Nat.min_eq_min]; omega,
                                               by dsimp [FastSegDesc.ValidFor, seg, tup, regionSize]; simp only [hfm, ↓reduceIte, Nat.min_eq_min]; omega⟩, ?_⟩
                                      dsimp only [seg, tup, FastSegDesc.toBytes]
                                      simp [hfm, havail_nz]
                                    · by_cases hfp : pFilesz > 0
                                      · have hfl_nz : (((pOffset + pFilesz) - (pOffset - lead)) == 0) = false := by
                                          rw [beq_eq_false_iff_ne]; omega
                                        refine ⟨⟨by dsimp [FastSegDesc.ValidFor, seg, tup]; simp [hfm, hfp]; omega,
                                                 by dsimp [FastSegDesc.ValidFor, seg, tup, regionSize] at *; simp [hfm, hfp]; omega⟩, ?_⟩
                                        dsimp only [seg, tup, FastSegDesc.toBytes]
                                        simp [hfm, hfp, hfl_nz]
                                      · refine ⟨⟨by dsimp [FastSegDesc.ValidFor, seg, tup]; simp [hfm, hfp],
                                                 by dsimp [FastSegDesc.ValidFor, seg, tup]; simp [hfm, hfp]⟩, ?_⟩
                                        dsimp only [seg, tup, FastSegDesc.toBytes]
                                        simp [hfm, hfp]
                                  refine ⟨insertSegDescSorted_valid hseg_valid_and_bytes.1 hacc, ?_⟩
                                  rw [insertSegDescSorted_map]
                                  congr 3
                                  unfold FastSegDesc.toRegion
                                  rw [hseg_valid_and_bytes.2]
              · simp [ht1] at h

/-- Tail-recursively parse `ePhnum` 56-byte program headers into `FastSegDesc` records. -/
@[expose] noncomputable def fastParseProgramHeadersFor (cfg : ElfArchConfig)
    (fileSize ePhoff ePhBytes : Nat) :
    Nat → List (BitVec 8) → List FastSegDesc → BitVec 64 → Nat →
    Option (List FastSegDesc × BitVec 64 × Nat)
  | 0, _, segs, phdr, mx => some (segs, phdr, mx)
  | n + 1, phTable, segs, phdr, mx =>
    match fastParseProgramHeaderFor cfg fileSize phTable ePhoff ePhBytes segs phdr mx with
    | none => none
    | some (segs', phdr', mx') =>
      withList (fastDropBytes 56 phTable) fun nextPh =>
      fastParseProgramHeadersFor cfg fileSize ePhoff ePhBytes n nextPh segs' phdr' mx'

private theorem fastParseProgramHeadersFor_sound (cfg : ElfArchConfig) {bytes : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat} (hfs : fileSize = bytes.length) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (segs segs' : List FastSegDesc)
      (phdr phdr' : BitVec 64) (mx max' : Nat),
      (∀ d ∈ segs, d.ValidFor fileSize) →
      fastParseProgramHeadersFor cfg fileSize ePhoff ePhBytes n phTable segs phdr mx =
        some (segs', phdr', max') →
      (∀ d ∈ segs', d.ValidFor fileSize) ∧
      parseProgramHeadersFor cfg bytes fileSize ePhoff ePhBytes n phTable
        (segs.map (FastSegDesc.toRegion bytes)) phdr mx =
        .ok (segs'.map (FastSegDesc.toRegion bytes), phdr', max')
  | 0, _, segs, segs', phdr, phdr', mx, max', hacc, h => by
    simp only [fastParseProgramHeadersFor, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hacc, rfl⟩
  | n + 1, phTable, segs, segs', phdr, phdr', mx, max', hacc, h => by
    simp only [fastParseProgramHeadersFor] at h
    cases hstep : fastParseProgramHeaderFor cfg fileSize phTable ePhoff ePhBytes segs phdr mx with
    | none => simp [hstep] at h
    | some res =>
      rcases res with ⟨segs1, phdr1, mx1⟩
      simp only [hstep, withList_eq] at h
      rcases fastParseProgramHeaderFor_sound cfg hfs hacc hstep with ⟨hacc1, hok1⟩
      rw [fastDropBytes_eq_drop] at h
      rcases fastParseProgramHeadersFor_sound cfg hfs n (phTable.drop 56) segs1 segs'
        phdr1 phdr' mx1 max' hacc1 h with ⟨hacc', hok'⟩
      refine ⟨hacc', ?_⟩
      simp only [parseProgramHeadersFor, hok1, Bind.bind, Except.bind]
      exact hok'

/-- Drop up to 8 elements directly via primitive `List.rec`. -/
@[expose] def drop8Raw {α : Type} (xs : List α) : List α :=
  drop8StepRaw xs

private theorem drop8Raw_eq_drop {α : Type} (xs : List α) : drop8Raw xs = xs.drop 8 :=
  drop8StepRaw_eq xs

/-- Drop up to 24 elements (one ELF64 `Elf64_Sym` entry) while forcing the 16-byte midpoint. -/
@[expose] def drop24Raw {α : Type} (xs : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun h t _ => drop8StepRaw (h :: t)) (drop16Raw xs)

private theorem drop24Raw_eq_drop {α : Type} (xs : List α) : drop24Raw xs = xs.drop 24 := by
  unfold drop24Raw
  rw [drop16Raw_eq_drop xs]
  cases hd : xs.drop 16 with
  | nil =>
    have h : (xs.drop 16).drop 8 = [] := by simp [hd]
    rw [List.drop_drop] at h
    exact h.symm
  | cons h t =>
    dsimp only
    rw [drop8StepRaw_eq, ← hd, List.drop_drop]

private theorem readStrtabCString_isSome_of_last_zero :
    ∀ (rem : Nat) (bs : List (BitVec 8)) (acc : List Char),
      0 < rem →
      (bs.drop (rem - 1)).head? = some 0#8 →
      ∃ s : String, readStrtabCString rem bs acc = some s
  | 0, _, _, hpos, _ => by omega
  | 1, bs, acc, _, hlast => by
    cases bs with
    | nil => simp at hlast
    | cons b bs' =>
      simp only [Nat.sub_self, List.drop_zero, List.head?_cons, Option.some.injEq] at hlast
      subst hlast
      exact ⟨String.ofList acc.reverse, by simp [readStrtabCString]⟩
  | k + 2, bs, acc, _, hlast => by
    cases bs with
    | nil => simp at hlast
    | cons b bs' =>
      simp only [readStrtabCString]
      by_cases hb0 : (b == 0#8) = true
      · exact ⟨String.ofList acc.reverse, by simp [hb0]⟩
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        have hlast' : (bs'.drop k).head? = some 0#8 := by
          simpa [Nat.add_sub_cancel] using hlast
        exact readStrtabCString_isSome_of_last_zero (k + 1) bs' (Char.ofNat b.toNat :: acc)
          (by omega) (by simpa using hlast')

@[expose] def drop2B (xs : List (BitVec 8)) : List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun _ x1 _ =>
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun _ x2 _ => x2) x1) xs

@[expose] def drop3B (xs : List (BitVec 8)) : List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) [] (fun _ x1 _ => drop2B x1) xs

private theorem drop2B_eq_drop (xs : List (BitVec 8)) : drop2B xs = xs.drop 2 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

private theorem drop3B_eq_drop (xs : List (BitVec 8)) : drop3B xs = xs.drop 3 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl

@[expose] def appBytesBool (f : List (BitVec 8) → Bool) (xs : List (BitVec 8)) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) (f []) (fun h t _ => f (h :: t)) xs

@[simp] private theorem appBytesBool_eq (f : List (BitVec 8) → Bool) (xs : List (BitVec 8)) :
    appBytesBool f xs = f xs := by
  cases xs <;> rfl

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h : Nat.beq a b
  · symm; rw [beq_eq_false_iff_ne]; intro heq; subst heq; rw [Nat.beq_refl] at h; cases h
  · symm; rw [beq_iff_eq]; exact Nat.eq_of_beq_eq_true h

@[expose] def headU16NonZeroB (s6 : List (BitVec 8)) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool) false (fun b6 s7 _ =>
    @List.rec (BitVec 8) (fun _ => Bool) (!Nat.beq b6.toFin.val 0) (fun b7 _ _ =>
      !Nat.beq (b6.toFin.val ||| (b7.toFin.val <<< 8)) 0)
    s7) s6

private theorem headU16NonZeroB_drop6 (sym : List (BitVec 8)) :
    headU16NonZeroB (sym.drop 6) = (listReadU16LE sym 6 != 0) := by
  unfold headU16NonZeroB listReadU16LE
  rcases sym.drop 6 with _ | ⟨b6, _ | ⟨b7, _⟩⟩
  · rfl
  · change (!Nat.beq b6.toFin.val 0) = (!(b6.toNat == 0))
    rw [← nat_beq_eq_beq]; rfl
  · change (!Nat.beq (b6.toFin.val ||| (b7.toFin.val <<< 8)) 0) =
      (!((b6.toNat ||| (b7.toNat <<< 8)) == 0))
    rw [← nat_beq_eq_beq]; rfl

@[expose] def headU32B (xs : List (BitVec 8)) : Nat :=
  @List.rec (BitVec 8) (fun _ => Nat) (0 ||| (0 <<< 16)) (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => Nat) (b0.toFin.val ||| (0 <<< 16)) (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => Nat)
    ((b0.toFin.val ||| (b1.toFin.val <<< 8)) ||| (0 <<< 16)) (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => Nat)
    ((b0.toFin.val ||| (b1.toFin.val <<< 8)) ||| (b2.toFin.val <<< 16))
    (fun b3 _ _ =>
      b0.toFin.val ||| (b1.toFin.val <<< 8) ||| (b2.toFin.val <<< 16) ||| (b3.toFin.val <<< 24))
  r3) r2) r1) xs

private theorem headU32B_eq (xs : List (BitVec 8)) : headU32B xs = listReadU32LE xs 0 := by
  unfold headU32B listReadU32LE listReadU16LE
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _⟩⟩⟩⟩ <;> rfl

@[expose] def fastSymStepB (strSize : Nat) (ih : List (BitVec 8) → Bool)
    (sym : List (BitVec 8)) : Bool :=
  @List.rec (BitVec 8) (fun _ => Bool)
    (ih [])
    (fun b4 s5 _ =>
      @Bool.rec (fun _ => Bool)
        (appBytesBool ih (drop16B (drop3B s5)))
        (@List.rec (BitVec 8) (fun _ => Bool)
          (ih [])
          (fun _ s6 _ =>
            @Bool.rec (fun _ => Bool)
              (appBytesBool ih (drop16B (drop2B s6)))
              (withNat (headU32B sym) fun stName =>
                @Bool.rec (fun _ => Bool)
                  false
                  (appBytesBool ih (drop16B (drop2B s6)))
                  (Nat.beq stName 0 || Nat.blt stName strSize))
              (headU16NonZeroB s6))
          s5)
        (Nat.beq (b4.toFin.val &&& 0xf) 2))
    (drop4B sym)

private theorem fastSymStepB_eq (strSize : Nat) (ih : List (BitVec 8) → Bool)
    (sym : List (BitVec 8)) :
    fastSymStepB strSize ih sym =
      if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
        if listReadU32LE sym 0 == 0 then ih (sym.drop 24)
        else if listReadU32LE sym 0 ≥ strSize then false
        else ih (sym.drop 24)
      else
        ih (sym.drop 24) := by
  unfold fastSymStepB
  rw [drop4B_eq_drop]
  cases hd4 : sym.drop 4 with
  | nil =>
    have hd24 : sym.drop 24 = [] := by
      have h : (sym.drop 4).drop 20 = sym.drop 24 := by rw [List.drop_drop]
      rw [hd4] at h; exact h.symm
    have hgb : listGetByte sym 4 = 0 := by simp [listGetByte, hd4]
    simp [hgb, hd24]
  | cons b4 s5 =>
    dsimp only
    have hgb : listGetByte sym 4 = b4.toFin.val := by unfold listGetByte; rw [hd4]; rfl
    have hd24_s5 : s5.drop 19 = sym.drop 24 := by
      have h : (sym.drop 4).drop 20 = sym.drop 24 := by rw [List.drop_drop]
      rw [hd4] at h; exact h
    cases hb4 : Nat.beq (b4.toFin.val &&& 0xf) 2
    · have hb4' : ((listGetByte sym 4 &&& 0xf) == 2) = false := by
        rw [hgb, ← nat_beq_eq_beq, hb4]
      simp [hb4', drop16B_eq_drop, drop3B_eq_drop, List.drop_drop, hd24_s5]
    · dsimp only
      have hb4' : ((listGetByte sym 4 &&& 0xf) == 2) = true := by
        rw [hgb, ← nat_beq_eq_beq, hb4]
      cases hs5 : s5 with
      | nil =>
        subst hs5
        have hd6 : sym.drop 6 = [] := by
          have h : (sym.drop 4).drop 2 = sym.drop 6 := by rw [List.drop_drop]
          rw [hd4] at h; exact h.symm
        have hu16 : (listReadU16LE sym 6 != 0) = false := by simp [listReadU16LE, hd6]
        simp [hb4', hu16, ← hd24_s5]
      | cons _ s6 =>
        subst hs5
        dsimp only
        have hd6 : s6 = sym.drop 6 := by
          have h : (sym.drop 4).drop 2 = sym.drop 6 := by rw [List.drop_drop]
          rw [hd4] at h; exact h
        have hd24_s6 : drop16B (drop2B s6) = sym.drop 24 := by
          rw [drop16B_eq_drop, drop2B_eq_drop, List.drop_drop]
          exact hd24_s5
        rw [appBytesBool_eq, hd24_s6, withNat_eq, headU32B_eq,
            hd6, headU16NonZeroB_drop6]
        cases hu16 : (listReadU16LE sym 6 != 0)
        · simp [hb4']
        · simp only [hb4', Bool.and_self, ↓reduceIte]
          generalize listReadU32LE sym 0 = stName
          by_cases hn0 : (stName == 0) = true
          · have hb0 : Nat.beq stName 0 = true := by rwa [nat_beq_eq_beq]
            simp [hn0, hb0]
          · have hb0 : Nat.beq stName 0 = false :=
              Bool.eq_false_iff.mpr (by rwa [nat_beq_eq_beq])
            simp only [hn0, hb0, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            by_cases hge : stName ≥ strSize
            · have hblt : Nat.blt stName strSize = false := by
                change Nat.ble (stName + 1) strSize = false
                cases hb : Nat.ble (stName + 1) strSize
                · rfl
                · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
              simp [hge, hblt]
            · have hblt : Nat.blt stName strSize = true :=
                Nat.ble_eq_true_of_le (by omega)
              simp [hge, hblt]

/-- Walk `numEntries` 24-byte `SHT_SYMTAB` entries linearly in `O(|symtab|)` over a pre-sliced
    `.symtab` byte list via `Nat.rec` + single-pass `List.rec` peeling, verifying `st_name < strSize`
    without `List.drop` thunks, `_sparseCasesOn`, or `String` allocations. -/
@[expose] noncomputable def fastCheckSymtabEntries (strSize : Nat) : Nat → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => List (BitVec 8) → Bool)
    (fun _ => true)
    (fun _ ih sym => fastSymStepB strSize ih sym)

private theorem fastCheckSymtabEntries_sound {strtab : List (BitVec 8)} {strSize : Nat}
    (hstr : (strSize == 0 || (strtab.drop (strSize - 1)).head? == some 0#8) = true) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc : List (String × BitVec 64)),
      fastCheckSymtabEntries strSize n sym = true →
      ∃ syms : List (String × BitVec 64),
        parseSymtabEntries strtab strSize n sym acc = .ok syms
  | 0, _, acc, _ => ⟨acc.reverse, rfl⟩
  | n + 1, sym, acc, h => by
    change fastSymStepB strSize (fastCheckSymtabEntries strSize n) sym = true at h
    rw [fastSymStepB_eq] at h
    simp only [parseSymtabEntries]
    by_cases hfunc : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) = true
    · simp only [hfunc, ↓reduceIte] at h ⊢
      generalize listReadU32LE sym 0 = stName at h ⊢
      by_cases hname0 : (stName == 0) = true
      · simp only [hname0, ↓reduceIte] at h ⊢
        exact fastCheckSymtabEntries_sound hstr n (sym.drop 24) acc h
      · simp only [hname0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hge : stName ≥ strSize
        · simp [hge] at h
        · simp only [hge, ↓reduceIte] at h ⊢
          have hlt : stName < strSize := by omega
          have hsz_nz : (strSize == 0) = false := by rw [beq_eq_false_iff_ne]; omega
          have hlast0 : (strtab.drop (strSize - 1)).head? = some 0#8 := by
            simp only [hsz_nz, Bool.false_or, beq_iff_eq] at hstr
            exact hstr
          have hdrop_eq : ((strtab.drop stName).drop ((strSize - stName) - 1)).head? = some 0#8 := by
            rw [List.drop_drop, show stName + (strSize - stName - 1) = strSize - 1 by omega]
            exact hlast0
          rcases readStrtabCString_isSome_of_last_zero (strSize - stName) (strtab.drop stName) []
            (by omega) hdrop_eq with ⟨name, hread⟩
          rw [hread]
          exact fastCheckSymtabEntries_sound hstr n (sym.drop 24)
            ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) h
    · simp only [hfunc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact fastCheckSymtabEntries_sound hstr n (sym.drop 24) acc h

/-- Tail-recursively scan `eShnum` 64-byte section headers in `shTable` for `SHT_SYMTAB`. -/
@[expose] noncomputable def fastFindSymtabShdr : Nat → List (BitVec 8) → Option (Nat × Nat × Nat × Nat × Nat × Nat)
  | 0, _ => none
  | n + 1, sh =>
    if listReadU32LE sh 4 == 2 then
      withNat (listReadU64LE sh 8) fun shFlags =>
      withNat (listReadU64LE sh 24) fun shOffset =>
      withNat (listReadU64LE sh 32) fun shSize =>
      withNat (listReadU32LE sh 40) fun shLink =>
      withNat (listReadU32LE sh 44) fun shInfo =>
      withNat (listReadU64LE sh 56) fun shEntsize =>
      some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize)
    else
      withList (d64B sh) fun nextSh =>
      fastFindSymtabShdr n nextSh

private theorem fastFindSymtabShdr_eq :
    ∀ (n : Nat) (sh : List (BitVec 8)),
      fastFindSymtabShdr n sh = findSymtabShdr n sh
  | 0, _ => rfl
  | n + 1, sh => by
    simp only [fastFindSymtabShdr, findSymtabShdr, withNat_eq, withList_eq, d64B_eq]
    by_cases h : (listReadU32LE sh 4 == 2) = true
    · simp [h]
    · simp [h, fastFindSymtabShdr_eq n (sh.drop 64)]

private theorem fastCheckSymtabEntries_add (strSize : Nat) :
    ∀ (a b : Nat) (sym : List (BitVec 8)),
      fastCheckSymtabEntries strSize (a + b) sym = true →
      fastCheckSymtabEntries strSize a sym = true ∧
      fastCheckSymtabEntries strSize b (sym.drop (a * 24)) = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, sym, h => by
    have h1 : fastSymStepB strSize (fastCheckSymtabEntries strSize (a + b)) sym = true := by
      have heq : a + 1 + b = (a + b) + 1 := by omega
      rw [heq] at h
      exact h
    rw [fastSymStepB_eq] at h1
    change fastSymStepB strSize (fastCheckSymtabEntries strSize a) sym = true ∧ _
    rw [fastSymStepB_eq]
    have hdrop : (sym.drop 24).drop (a * 24) = sym.drop ((a + 1) * 24) := by
      rw [List.drop_drop]; congr 1; omega
    by_cases hfunc : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) = true
    · simp only [hfunc, ↓reduceIte] at h1 ⊢
      by_cases hname0 : (listReadU32LE sym 0 == 0) = true
      · simp only [hname0, ↓reduceIte] at h1 ⊢
        have ⟨ha, hb⟩ := fastCheckSymtabEntries_add strSize a b (sym.drop 24) h1
        exact ⟨ha, hdrop ▸ hb⟩
      · simp only [hname0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at h1
        · simp only [hge, ↓reduceIte] at h1 ⊢
          have ⟨ha, hb⟩ := fastCheckSymtabEntries_add strSize a b (sym.drop 24) h1
          exact ⟨ha, hdrop ▸ hb⟩
    · simp only [hfunc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      have ⟨ha, hb⟩ := fastCheckSymtabEntries_add strSize a b (sym.drop 24) h1
      exact ⟨ha, hdrop ▸ hb⟩

/-- Drop to `shOffset` and validate both `.strtab`'s trailing NUL byte and all `STT_FUNC`
    entries (both local and global) in one linear `O(|symtab|)` pass. -/
@[expose] noncomputable def fastCheckSymAndStrSlice (bytes : List (BitVec 8))
    (strOffset strSize shOffset totalEntries : Nat) : Bool :=
  withList (fastDropBytes shOffset bytes) fun allSyms =>
  if strSize == 0 then
    fastCheckSymtabEntries 0 totalEntries allSyms
  else
    withNat (strOffset + (strSize - 1)) fun strLast =>
    let strNullOk :=
      if shOffset ≤ strLast then
        (fastDropBytes (strLast - shOffset) allSyms).head? == some 0#8
      else
        (fastDropBytes strLast bytes).head? == some 0#8
    strNullOk && fastCheckSymtabEntries strSize totalEntries allSyms

private theorem fastCheckSymAndStrSlice_eq (bytes : List (BitVec 8))
    (strOffset strSize shOffset totalEntries : Nat) :
    fastCheckSymAndStrSlice bytes strOffset strSize shOffset totalEntries =
      ((strSize == 0 || (bytes.drop (strOffset + (strSize - 1))).head? == some 0#8) &&
       fastCheckSymtabEntries strSize totalEntries (bytes.drop shOffset)) := by
  unfold fastCheckSymAndStrSlice
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop]
  by_cases h0 : strSize = 0
  · subst h0
    simp
  · have h0b : (strSize == 0) = false := beq_eq_false_iff_ne.mpr h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    by_cases hle : shOffset ≤ strOffset + (strSize - 1)
    · simp only [hle, ↓reduceIte, List.drop_drop,
        show shOffset + (strOffset + (strSize - 1) - shOffset) =
          strOffset + (strSize - 1) by omega]
    · simp only [hle, ↓reduceIte]

/-- Check `SHT_SYMTAB` / `SHT_STRTAB` using a pre-dropped `shTable = bytes.drop eShoff`. -/
@[expose] noncomputable def fastCheckSymtabWithSh (bytes shTable : List (BitVec 8))
    (fileSize eShoff eShentsize eShnum : Nat) : Bool :=
  if eShoff == 0 then
    true
  else if eShnum == 0 then
    false
  else if eShentsize != 64 then
    false
  else
    withNat (eShnum * 64) fun eShBytes =>
    if eShoff + eShBytes > fileSize then
      false
    else
      match fastFindSymtabShdr eShnum shTable with
      | none => true
      | some (shFlags, shOffset, shSize, shLink, shInfo, shEntsize) =>
        if (shFlags &&& 0x800) != 0 then false
        else if shEntsize != 24 then false
        else if shOffset + shSize > fileSize then false
        else if shSize % 24 != 0 then false
        else
          withNat (shSize / 24) fun totalEntries =>
          if shInfo > totalEntries then false
          else if shLink ≥ eShnum then false
          else
            withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
            withNat (listReadU32LE strSh 4) fun strType =>
            withNat (listReadU64LE strSh 8) fun strFlags =>
            withNat (listReadU64LE strSh 24) fun strOffset =>
            withNat (listReadU64LE strSh 32) fun strSize =>
            if strType != 3 then false
            else if (strFlags &&& 0x800) != 0 then false
            else if strOffset + strSize > fileSize then false
            else
              fastCheckSymAndStrSlice bytes strOffset strSize shOffset totalEntries

private theorem fastCheckSymtabWithSh_sound {bytes : List (BitVec 8)}
    {fileSize eShoff eShentsize eShnum : Nat}
    (h : fastCheckSymtabWithSh bytes (bytes.drop eShoff) fileSize eShoff eShentsize eShnum = true) :
    ∃ syms : List (String × BitVec 64),
      parseSymtab bytes fileSize eShoff eShentsize eShnum = .ok syms := by
  unfold fastCheckSymtabWithSh at h
  simp only [withNat_eq, withList_eq, fastFindSymtabShdr_eq] at h
  unfold parseSymtab
  dsimp only at h ⊢
  by_cases hshoff0 : (eShoff == 0) = true
  · exact ⟨[], by simp [hshoff0, Pure.pure, Except.pure]⟩
  · simp only [hshoff0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hsh0 : (eShnum == 0) = true
    · simp [hsh0] at h
    · simp only [hsh0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hshent : (eShentsize != 64) = true
      · simp [hshent] at h
      · simp only [hshent, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
          Pure.pure, Except.pure] at h ⊢
        by_cases hshb : eShoff + eShnum * 64 > fileSize
        · simp [hshb] at h
        · simp only [hshb, ↓reduceIte, fastDropBytes_eq_drop] at h ⊢
          cases hfind : findSymtabShdr eShnum (bytes.drop eShoff) with
          | none => exact ⟨[], rfl⟩
          | some info =>
            rcases info with ⟨shFlags, shOffset, shSize, shLink, shInfo, shEntsize⟩
            simp only [hfind] at h ⊢
            by_cases hcomp : ((shFlags &&& 0x800) != 0) = true
            · simp [hcomp] at h
            · simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hent : (shEntsize != 24) = true
              · simp [hent] at h
              · simp only [hent, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hsz : shOffset + shSize > fileSize
                · simp [hsz] at h
                · simp only [hsz, ↓reduceIte] at h ⊢
                  by_cases hmod : (shSize % 24 != 0) = true
                  · simp [hmod] at h
                  · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hinfo : shInfo > shSize / 24
                    · simp [hinfo] at h
                    · simp only [hinfo, ↓reduceIte] at h ⊢
                      by_cases hlink : shLink ≥ eShnum
                      · simp [hlink] at h
                      · simp only [hlink, ↓reduceIte] at h ⊢
                        generalize (bytes.drop eShoff).drop (shLink * 64) = strSh at h ⊢
                        generalize listReadU32LE strSh 4 = strType at h ⊢
                        generalize listReadU64LE strSh 8 = strFlags at h ⊢
                        generalize listReadU64LE strSh 24 = strOffset at h ⊢
                        generalize listReadU64LE strSh 32 = strSize at h ⊢
                        by_cases hstype : (strType != 3) = true
                        · simp [hstype] at h
                        · simp only [hstype, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          by_cases hscomp : ((strFlags &&& 0x800) != 0) = true
                          · simp [hscomp] at h
                          · simp only [hscomp, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            by_cases hsfile : strOffset + strSize > fileSize
                            · simp [hsfile] at h
                            · simp only [hsfile, ↓reduceIte] at h ⊢
                              rw [fastCheckSymAndStrSlice_eq bytes strOffset strSize shOffset (shSize / 24),
                                  Bool.and_eq_true] at h
                              rcases h with ⟨hb, hentries⟩
                              have hstr : (strSize == 0 ||
                                  ((bytes.drop strOffset).drop (strSize - 1)).head? == some 0#8) = true := by
                                rw [List.drop_drop]
                                exact hb
                              have htot : shInfo + (shSize / 24 - shInfo) = shSize / 24 := by omega
                              rw [← htot] at hentries
                              have ⟨hloc, hglob⟩ :=
                                fastCheckSymtabEntries_add strSize shInfo (shSize / 24 - shInfo)
                                  (bytes.drop shOffset) hentries
                              rw [List.drop_drop] at hglob
                              obtain ⟨gsyms, hg⟩ :=
                                fastCheckSymtabEntries_sound hstr (shSize / 24 - shInfo)
                                  (bytes.drop (shOffset + shInfo * 24)) [] hglob
                              obtain ⟨lsyms, hl⟩ :=
                                fastCheckSymtabEntries_sound hstr shInfo (bytes.drop shOffset) [] hloc
                              exact ⟨gsyms ++ filterUnambiguousSymbols lsyms, by simp [hg, hl]⟩

/-- Parse and validate `bytes` into a scalar `FastElfDesc` under `cfg : ElfArchConfig` without
    slicing `PT_LOAD` segment bytes or allocating `.symtab` `String`s. -/
@[expose] noncomputable def fastParseDescFor (cfg : ElfArchConfig) (bytes : List (BitVec 8)) :
    Option FastElfDesc :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  match fastLenAndDropBytes eShoff bytes with
  | (fileSize0, shTable0) =>
  withNat fileSize0 fun fileSize =>
  withList shTable0 fun shTable =>
  if fileSize < 64 then none
  else if listGetByte bytes 0 != 0x7f || listGetByte bytes 1 != 0x45 ||
          listGetByte bytes 2 != 0x4c || listGetByte bytes 3 != 0x46 then none
  else if listGetByte bytes 4 != 2 then none
  else if listGetByte bytes 5 != 1 then none
  else if listGetByte bytes 6 != 1 then none
  else
    withNat (listReadU16LE bytes 16) fun eType =>
    withNat (listReadU16LE bytes 18) fun eMachine =>
    withNat (listReadU32LE bytes 20) fun eVersion =>
    withNat (listReadU64LE bytes 24) fun eEntry =>
    withNat (listReadU64LE bytes 32) fun ePhoff =>
    withNat (listReadU16LE bytes 54) fun ePhentsize =>
    withNat (listReadU16LE bytes 56) fun ePhnum =>
    withNat (listReadU16LE bytes 58) fun eShentsize =>
    withNat (listReadU16LE bytes 60) fun eShnum =>
    if eType != 2 then none
    else if eMachine != cfg.eMachine.toNat then none
    else if eVersion != 1 then none
    else if ePhentsize != 56 then none
    else if ePhnum == 0 then none
    else if ePhnum == 0xffff then none
    else if ePhoff == 0 then none
    else
      withNat (ePhnum * 56) fun ePhBytes =>
      if ePhoff + ePhBytes > fileSize then none
      else
        withList (fastDropBytes ePhoff bytes) fun phTable =>
        match fastParseProgramHeadersFor cfg fileSize ePhoff ePhBytes ePhnum
                phTable [] 0#64 0 with
        | none => none
        | some (segs, phdrVaddr, maxEnd) =>
          if !fastCheckSymtabWithSh bytes shTable fileSize eShoff eShentsize eShnum then none
          else
            let desc : FastElfDesc :=
              { entry     := BitVec.ofNat 64 eEntry
                phdrVaddr := phdrVaddr
                phent     := 56
                phnum     := ePhnum
                segments  := segs
                brkStart  := BitVec.ofNat 64 maxEnd }
            if !fastWellFormedDescFor cfg desc then none
            else some desc

theorem fastParseDescFor_sound {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastParseDescFor cfg bytes = some desc) :
    (∀ d ∈ desc.segments, d.ValidFor bytes.length) ∧
    (desc.toElfImage bytes).WellFormedFor cfg = true ∧
    ∃ syms : List (String × BitVec 64),
      ElfImage.parseFor cfg bytes = .ok { desc.toElfImage bytes with symbols := syms } := by
  unfold fastParseDescFor at h
  simp only [withNat_eq, withList_eq, fastLenAndDropBytes_eq] at h
  unfold ElfImage.parseFor
  dsimp only at h ⊢
  generalize hfs_def : bytes.length = fileSize at h ⊢
  by_cases hc1 : fileSize < 64
  · simp [hc1] at h
  · simp only [hc1, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
    by_cases hc2 : (listGetByte bytes 0 != 0x7f || listGetByte bytes 1 != 0x45 ||
        listGetByte bytes 2 != 0x4c || listGetByte bytes 3 != 0x46) = true
    · simp [hc2] at h
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hc3 : (listGetByte bytes 4 != 2) = true
      · simp [hc3] at h
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc4 : (listGetByte bytes 5 != 1) = true
        · simp [hc4] at h
        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hc5 : (listGetByte bytes 6 != 1) = true
          · simp [hc5] at h
          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hc6 : (listReadU16LE bytes 16 != 2) = true
            · simp [hc6] at h
            · simp only [hc6, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hc7 : (listReadU16LE bytes 18 != cfg.eMachine.toNat) = true
              · simp [hc7] at h
              · simp only [hc7, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hc7b : (listReadU32LE bytes 20 != 1) = true
                · simp [hc7b] at h
                simp only [hc7b, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hc8 : (listReadU16LE bytes 54 != 56) = true
                · simp [hc8] at h
                · simp only [hc8, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hc9 : (listReadU16LE bytes 56 == 0) = true
                  · simp [hc9] at h
                  · simp only [hc9, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hc9b : (listReadU16LE bytes 56 == 0xffff) = true
                    · simp [hc9b] at h
                    simp only [hc9b, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hc9c : (listReadU64LE bytes 32 == 0) = true
                    · simp [hc9c] at h
                    simp only [hc9c, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hc10 : listReadU64LE bytes 32 + listReadU16LE bytes 56 * 56 > fileSize
                    · simp [hc10] at h
                    · simp only [hc10, ↓reduceIte, fastDropBytes_eq_drop] at h ⊢
                      cases hph : fastParseProgramHeadersFor cfg fileSize (listReadU64LE bytes 32)
                          (listReadU16LE bytes 56 * 56) (listReadU16LE bytes 56)
                          (bytes.drop (listReadU64LE bytes 32)) [] 0#64 0 with
                      | none => simp [hph] at h
                      | some phRes =>
                        rcases phRes with ⟨segs, phdrVaddr, maxEnd⟩
                        simp only [hph] at h
                        have ⟨hsegs_valid, hph_ok⟩ := fastParseProgramHeadersFor_sound cfg (bytes := bytes)
                          hfs_def.symm (listReadU16LE bytes 56) (bytes.drop (listReadU64LE bytes 32))
                          [] segs 0#64 phdrVaddr 0 maxEnd (fun _ hd => nomatch hd) hph
                        change parseProgramHeadersFor cfg bytes fileSize _ _ _ _ [] 0#64 0 = _ at hph_ok
                        rw [hph_ok]
                        simp only []
                        by_cases hsym_neg : (!fastCheckSymtabWithSh bytes
                            (bytes.drop (listReadU64LE bytes 40)) fileSize
                            (listReadU64LE bytes 40) (listReadU16LE bytes 58)
                            (listReadU16LE bytes 60)) = true
                        · simp [hsym_neg] at h
                        · simp only [hsym_neg, Bool.false_eq_true, ↓reduceIte] at h
                          have hsym : fastCheckSymtabWithSh bytes
                              (bytes.drop (listReadU64LE bytes 40)) fileSize
                              (listReadU64LE bytes 40) (listReadU16LE bytes 58)
                              (listReadU16LE bytes 60) = true := by
                            cases hb : fastCheckSymtabWithSh bytes
                              (bytes.drop (listReadU64LE bytes 40)) fileSize
                              (listReadU64LE bytes 40) (listReadU16LE bytes 58)
                              (listReadU16LE bytes 60)
                            · simp [hb] at hsym_neg
                            · rfl
                          rcases fastCheckSymtabWithSh_sound hsym with ⟨syms, hsym_ok⟩
                          rw [hsym_ok]
                          dsimp only [Bind.bind, Except.bind]
                          generalize hcand :
                            ({ entry     := BitVec.ofNat 64 (listReadU64LE bytes 24)
                               phdrVaddr := phdrVaddr
                               phent     := 56
                               phnum     := listReadU16LE bytes 56
                               segments  := segs
                               brkStart  := BitVec.ofNat 64 maxEnd } : FastElfDesc) = cand at h
                          by_cases hwf_neg : (!fastWellFormedDescFor cfg cand) = true
                          · simp only [hwf_neg, ↓reduceIte] at h; nomatch h
                          · simp only [hwf_neg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                            subst h hcand hfs_def
                            have hwf_desc : fastWellFormedDescFor cfg
                                { entry     := BitVec.ofNat 64 (listReadU64LE bytes 24)
                                  phdrVaddr := phdrVaddr
                                  phent     := 56
                                  phnum     := listReadU16LE bytes 56
                                  segments  := segs
                                  brkStart  := BitVec.ofNat 64 maxEnd } = true := by
                              cases hb : fastWellFormedDescFor cfg
                                { entry     := BitVec.ofNat 64 (listReadU64LE bytes 24)
                                  phdrVaddr := phdrVaddr
                                  phent     := 56
                                  phnum     := listReadU16LE bytes 56
                                  segments  := segs
                                  brkStart  := BitVec.ofNat 64 maxEnd }
                              · simp [hb] at hwf_neg
                              · rfl
                            let cand0 : FastElfDesc :=
                              { entry     := BitVec.ofNat 64 (listReadU64LE bytes 24)
                                phdrVaddr := phdrVaddr
                                phent     := 56
                                phnum     := listReadU16LE bytes 56
                                segments  := segs
                                brkStart  := BitVec.ofNat 64 maxEnd }
                            have hwf_base : (cand0.toElfImage bytes).WellFormedFor cfg = true := by
                              rw [← fastWellFormedDescFor_eq cfg hsegs_valid]
                              exact hwf_desc
                            have hwf_img : ({ cand0.toElfImage bytes with symbols := syms }).WellFormedFor cfg = true :=
                              hwf_base
                            refine ⟨hsegs_valid, hwf_base, syms, ?_⟩
                            change (if !({ cand0.toElfImage bytes with symbols := syms }).WellFormedFor cfg
                                    then _ else _) = _
                            simp only [hwf_img, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            rfl

/-- Kernel-exposed field-wise equality on `FastSegDesc` (avoids module-private derived `decEq`). -/
@[expose] def FastSegDesc.beq (a b : FastSegDesc) : Bool :=
  a.start == b.start && a.perm == b.perm && a.regionSize == b.regionSize &&
  a.fileStart == b.fileStart && a.fileLen == b.fileLen &&
  a.padLen == b.padLen && a.nonAnonLen == b.nonAnonLen

private theorem FastSegDesc.beq_eq {a b : FastSegDesc} (h : FastSegDesc.beq a b = true) : a = b := by
  cases a; cases b
  simp only [FastSegDesc.beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

/-- Kernel-exposed list equality on `List FastSegDesc`. -/
@[expose] def fastSegListEq : List FastSegDesc → List FastSegDesc → Bool
  | [], [] => true
  | a :: as, b :: bs => FastSegDesc.beq a b && fastSegListEq as bs
  | _, _ => false

private theorem fastSegListEq_eq :
    ∀ {as bs : List FastSegDesc}, fastSegListEq as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [fastSegListEq] at h
  | _ :: _, [], h => by simp [fastSegListEq] at h
  | a :: as, b :: bs, h => by
    simp only [fastSegListEq, Bool.and_eq_true] at h
    rw [FastSegDesc.beq_eq h.1, fastSegListEq_eq h.2]

/-- Kernel-exposed field-wise equality on `FastElfDesc`. -/
@[expose] def FastElfDesc.beq (a b : FastElfDesc) : Bool :=
  a.entry == b.entry && a.phdrVaddr == b.phdrVaddr && a.phent == b.phent &&
  a.phnum == b.phnum && a.brkStart == b.brkStart && fastSegListEq a.segments b.segments

private theorem FastElfDesc.beq_eq {a b : FastElfDesc} (h : FastElfDesc.beq a b = true) : a = b := by
  cases a; cases b
  simp only [FastElfDesc.beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hs⟩
  rw [fastSegListEq_eq hs]

/-- Zero-segment-scan scalar ELF64 parse checker against a `FastElfDesc` under `cfg`. -/
@[expose] noncomputable def fastCheckElfDescFor (cfg : ElfArchConfig)
    (bytes : List (BitVec 8)) (desc : FastElfDesc) : Bool :=
  match fastParseDescFor cfg bytes with
  | none => false
  | some d => FastElfDesc.beq d desc

theorem fastCheckElfDescFor_sound {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastCheckElfDescFor cfg bytes desc = true) : fastParseDescFor cfg bytes = some desc := by
  unfold fastCheckElfDescFor at h
  cases hp : fastParseDescFor cfg bytes with
  | none => simp [hp] at h
  | some d =>
    simp only [hp] at h
    rw [FastElfDesc.beq_eq h]

theorem exists_parseFor_of_fastCheckDesc
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastCheckElfDescFor cfg bytes desc = true) :
    ∃ syms : List (String × BitVec 64),
      ElfImage.parseFor cfg bytes = .ok { desc.toElfImage bytes with symbols := syms } :=
  (fastParseDescFor_sound (fastCheckElfDescFor_sound h)).2.2

/-- Every segment descriptor in `desc.segments` satisfies `d.ValidFor bytes.length` once
    `fastCheckElfDescFor cfg bytes desc = true`. -/
theorem FastSegDesc.validFor_of_fastCheckDescFor
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hp : fastCheckElfDescFor cfg bytes desc = true)
    {d : FastSegDesc} (hmem : d ∈ desc.segments) :
    d.ValidFor bytes.length :=
  (fastParseDescFor_sound (fastCheckElfDescFor_sound hp)).1 d hmem

/-- Indexed variant of `FastSegDesc.validFor_of_fastCheckDescFor`. -/
theorem FastSegDesc.validFor_of_fastCheckDescFor_get?
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc} {segIdx : Nat}
    {d : FastSegDesc}
    (hp : fastCheckElfDescFor cfg bytes desc = true)
    (hseg : fastGet? desc.segments segIdx = some d) :
    d.ValidFor bytes.length :=
  FastSegDesc.validFor_of_fastCheckDescFor hp (fastGet?_mem hseg)

/-- Tail-recursively compare a list of `Snapshot.Region`s against `FastSegDesc`s over `bytes`. -/
@[expose] def fastSegmentsMatch (bytes : List (BitVec 8)) :
    List Snapshot.Region → List FastSegDesc → Bool
  | [], [] => true
  | r :: rs, d :: ds =>
    if r.start == d.start && r.perm == d.perm && r.nonAnonLen == d.nonAnonLen &&
       fastBytesEq r.bytes (d.toBytes bytes) then
      fastSegmentsMatch bytes rs ds
    else
      false
  | _, _ => false

private theorem fastSegmentsMatch_sound {bytes : List (BitVec 8)} :
    ∀ {rs : List Snapshot.Region} {ds : List FastSegDesc},
      fastSegmentsMatch bytes rs ds = true →
      ds.map (FastSegDesc.toRegion bytes) = rs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [fastSegmentsMatch] at h
  | _ :: _, [], h => by simp [fastSegmentsMatch] at h
  | r :: rs, d :: ds, h => by
    simp only [fastSegmentsMatch] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨hstart, hperm⟩, hna⟩, hbytes⟩
      have hb : r.bytes = d.toBytes bytes := fastBytesEq_iff.mp hbytes
      have hr : FastSegDesc.toRegion bytes d = r := by
        cases r
        simp only [FastSegDesc.toRegion] at *
        subst hstart hperm hna hb
        rfl
      simp [hr, fastSegmentsMatch_sound h]
    · cases h

/-- Tail-recursive boolean checker verifying that `ElfImage.parseFor cfg bytes` succeeds and equals
    `{ imgBase with symbols := syms }` for some `.symtab` list `syms`, without allocating symbol
    strings. -/
@[expose] noncomputable def fastCheckElfParseFor (cfg : ElfArchConfig)
    (bytes : List (BitVec 8)) (imgBase : ElfImage) : Bool :=
  match fastParseDescFor cfg bytes with
  | none => false
  | some desc =>
    imgBase.entry == desc.entry &&
    imgBase.phdrVaddr == desc.phdrVaddr &&
    imgBase.phent == desc.phent &&
    imgBase.phnum == desc.phnum &&
    imgBase.brkStart == desc.brkStart &&
    fastSegmentsMatch bytes imgBase.segments desc.segments

theorem fastCheckElfParseFor_of_fastCheckDesc
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : fastCheckElfDescFor cfg bytes desc = true) :
    fastCheckElfParseFor cfg bytes (desc.toElfImage bytes) = true := by
  have hp := fastCheckElfDescFor_sound h
  unfold fastCheckElfParseFor
  rw [hp]
  have hseg : ∀ ds : List FastSegDesc,
      fastSegmentsMatch bytes (ds.map (FastSegDesc.toRegion bytes)) ds = true := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      simp [fastSegmentsMatch, FastSegDesc.toRegion, fastBytesEq_iff, ih]
  simp [FastElfDesc.toElfImage, hseg]

theorem exists_parseFor_of_fastCheck
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {imgBase : ElfImage}
    (h : fastCheckElfParseFor cfg bytes imgBase = true) :
    ∃ syms : List (String × BitVec 64),
      ElfImage.parseFor cfg bytes = .ok { imgBase with symbols := syms } := by
  unfold fastCheckElfParseFor at h
  cases hp : fastParseDescFor cfg bytes with
  | none => simp [hp] at h
  | some desc =>
    simp only [hp, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨he, hph⟩, hphent⟩, hphnum⟩, hbrk⟩, hsegs⟩
    have hmap := fastSegmentsMatch_sound hsegs
    rcases (fastParseDescFor_sound hp).2.2 with ⟨syms, hparse⟩
    refine ⟨syms, ?_⟩
    cases imgBase
    simp only [FastElfDesc.toElfImage] at *
    subst he hph hphent hphnum hbrk hmap
    exact hparse

/-- Direct summary bridge for static carving: `fastCheckElfDescFor` yields a well-formed `ElfImage`
    with the descriptor's exact scalar header fields and `brkStart ≤ bound`. -/
theorem parseFor_ok_of_fastCheckElfDesc
    {cfg : ElfArchConfig} {bytes : List (BitVec 8)} {desc : FastElfDesc} {bound : Nat}
    (hcheck : fastCheckElfDescFor cfg bytes desc = true)
    (hbrk : decide (desc.brkStart.toNat ≤ bound) = true) :
    ∃ img,
      ElfImage.parseFor cfg bytes = .ok img ∧
      img.WellFormedFor cfg = true ∧
      img.entry = desc.entry ∧
      img.phdrVaddr = desc.phdrVaddr ∧
      img.phent = desc.phent ∧
      img.phnum = desc.phnum ∧
      img.brkStart.toNat ≤ bound := by
  have hp := fastCheckElfDescFor_sound hcheck
  rcases fastParseDescFor_sound hp with ⟨_, hwf, syms, hparse⟩
  refine ⟨{ desc.toElfImage bytes with symbols := syms }, hparse, hwf,
    rfl, rfl, rfl, rfl, of_decide_eq_true hbrk⟩

/-- Bridge `fastBytesEq hdr (fastTake n bytes) = true` to `hdr = List.take n bytes`. -/
theorem hdr_eq_of_fastBytesEq {hdr bytes : List (BitVec 8)} {n : Nat}
    (h : fastBytesEq hdr (fastTake n bytes) = true) :
    hdr = List.take n bytes := by
  rw [fastBytesEq_iff, fastTake_eq_take] at h
  exact h

/-! ## 4. Single-Pass `O(|seg|)` Subslice Checkers (`checkSortedSubslices`, `SliceTree`) -/

/-- Advance `k` bytes in `rem` using `fastDropBytes` + primitive `Nat.rec` / `List.rec`
    (`O(log k)` stack depth, zero `Nat.brecOn`, zero `_sparseCasesOn`), returning `none` if
    `rem.length < k`. -/
@[expose] def skipBytes (k : Nat) (rem : List (BitVec 8)) : Option (List (BitVec 8)) :=
  @Nat.rec (fun _ => Option (List (BitVec 8)))
    (some rem)
    (fun m _ =>
      @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8)))
        none
        (fun _ xs _ => some xs)
        (fastDropBytes m rem))
    k

theorem skipBytes_eq (k : Nat) (rem : List (BitVec 8)) :
    skipBytes k rem = if k ≤ rem.length then some (rem.drop k) else none := by
  cases k with
  | zero =>
    change some rem = if 0 ≤ rem.length then some (rem.drop 0) else none
    simp
  | succ m =>
    change @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8))) none (fun _ xs _ => some xs)
        (fastDropBytes m rem) =
      if m + 1 ≤ rem.length then some (rem.drop (m + 1)) else none
    rw [fastDropBytes_eq_drop]
    have hlen : (rem.drop m).length = rem.length - m := List.length_drop
    cases hd : rem.drop m with
    | nil =>
      rw [hd, List.length_nil] at hlen
      have hnot : ¬(m + 1 ≤ rem.length) := by omega
      simp [hnot]
    | cons _ xs =>
      rw [hd, List.length_cons] at hlen
      have hle : m + 1 ≤ rem.length := by omega
      have hdrop1 : rem.drop (m + 1) = xs := by
        rw [← List.drop_drop, hd]
        rfl
      simp [hle, hdrop1]

theorem skipBytes_sound (k : Nat) {rem rem1 : List (BitVec 8)}
    (h : skipBytes k rem = some rem1) :
    ∃ pfx : List (BitVec 8), pfx.length = k ∧ rem = pfx ++ rem1 := by
  rw [skipBytes_eq] at h
  by_cases hle : k ≤ rem.length
  · simp only [hle, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨rem.take k, List.length_take_of_le hle, (List.take_append_drop k rem).symm⟩
  · simp [hle] at h

/-- Tail-recursively verify that `slice` is a prefix of `rem`, accumulating `pos + slice.length`
    and returning `some (endPos, remAfterSlice)` in a single pass. -/
@[expose] def matchPrefixAt :
    Nat → List (BitVec 8) → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | pos, [], xs => some (pos, xs)
  | _, _ :: _, [] => none
  | pos, b :: bs, x :: xs =>
    if b == x then withNat (pos + 1) fun pos' => matchPrefixAt pos' bs xs else none

theorem matchPrefixAt_of_prefix :
    ∀ (slice : List (BitVec 8)) (pos : Nat) (rem' : List (BitVec 8)),
      matchPrefixAt pos slice (slice ++ rem') = some (pos + slice.length, rem')
  | [], pos, rem' => by simp [matchPrefixAt]
  | b :: bs, pos, rem' => by
    simp only [List.cons_append, matchPrefixAt, beq_self_eq_true, ↓reduceIte, withNat_eq,
      matchPrefixAt_of_prefix bs (pos + 1) rem', List.length_cons]
    congr 1
    exact Prod.ext (by omega) rfl

theorem matchPrefixAt_sound :
    ∀ (slice : List (BitVec 8)) {pos : Nat} {rem rem' : List (BitVec 8)} {endPos : Nat},
      matchPrefixAt pos slice rem = some (endPos, rem') →
      endPos = pos + slice.length ∧ rem = slice ++ rem'
  | [], _, _, _, _, h => by
    simp only [matchPrefixAt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | _ :: _, _, [], _, _, h => by cases h
  | b :: bs, pos, x :: xs, _, _, h => by
    simp only [matchPrefixAt, withNat_eq] at h
    by_cases hbx : (b == x) = true
    · simp only [hbx, ↓reduceIte] at h
      have heq : b = x := beq_iff_eq.mp hbx
      subst heq
      rcases matchPrefixAt_sound bs h with ⟨hend, hs⟩
      rw [hs]
      exact ⟨by simp [hend]; omega, rfl⟩
    · simp [hbx] at h

/-- Cursor scan from byte offset `pos` with remaining segment tail `rem`. -/
@[expose] noncomputable def scanSubslices :
    Nat → List (BitVec 8) → List (Nat × List (BitVec 8)) → Bool
  | _, _, [] => true
  | pos, rem, (off, slice) :: rest =>
    if pos ≤ off then
      withNat (off - pos) fun gap =>
      match skipBytes gap rem with
      | none => false
      | some rem1 =>
        match matchPrefixAt off slice rem1 with
        | none => false
        | some (endPos, rem2) => scanSubslices endPos rem2 rest
    else
      false

/-- Single-pass `O(|segBytes|)` batch subslice checker over `segBytes`.
    Walks `segBytes` at most once (halting early once `items` is exhausted), verifying
    non-overlapping sorted order, segment bounds, and `(segBytes.drop off).take slice.length = slice`
    for every `(off, slice) ∈ items`. -/
@[expose] noncomputable def checkSortedSubslices (segBytes : List (BitVec 8))
    (items : List (Nat × List (BitVec 8))) : Bool :=
  scanSubslices 0 segBytes items

private theorem scanSubslices_mem_sound {segBytes : List (BitVec 8)} :
    ∀ (items : List (Nat × List (BitVec 8))) {pos : Nat},
      pos ≤ segBytes.length →
      scanSubslices pos (segBytes.drop pos) items = true →
      ∀ {off : Nat} {slice : List (BitVec 8)},
        (off, slice) ∈ items →
        off + slice.length ≤ segBytes.length ∧ (segBytes.drop off).take slice.length = slice
  | [], _, _, _, _, _, hmem => nomatch hmem
  | (off0, slice0) :: rest, pos, hpos, hscan, _, _, hmem => by
    simp only [scanSubslices, withNat_eq] at hscan
    by_cases hle : pos ≤ off0
    · simp only [hle, ↓reduceIte] at hscan
      cases hskip : skipBytes (off0 - pos) (segBytes.drop pos) with
      | none => simp [hskip] at hscan
      | some rem1 =>
        simp only [hskip] at hscan
        rcases skipBytes_sound (off0 - pos) hskip with ⟨pfx, hpfx_len, hpfx_eq⟩
        have hrem1_eq : rem1 = segBytes.drop off0 := by
          have hdrop_pfx : (segBytes.drop pos).drop (off0 - pos) = rem1 := by
            rw [hpfx_eq, ← hpfx_len, List.drop_left]
          rw [← hdrop_pfx, List.drop_drop, show pos + (off0 - pos) = off0 by omega]
        cases hmatch : matchPrefixAt off0 slice0 rem1 with
        | none => simp [hmatch] at hscan
        | some pair =>
          rcases pair with ⟨endPos, rem2⟩
          simp only [hmatch] at hscan
          rcases matchPrefixAt_sound slice0 hmatch with ⟨hend, hslice_eq⟩
          have hoff0_bnd : off0 + slice0.length ≤ segBytes.length := by
            have h1 : (segBytes.drop off0).length = segBytes.length - off0 := List.length_drop
            have h2 : pfx.length + rem1.length = (segBytes.drop pos).length := by
              rw [← List.length_append, ← hpfx_eq]
            have h3 : (segBytes.drop pos).length = segBytes.length - pos := List.length_drop
            have h4 : slice0.length + rem2.length = rem1.length := by
              rw [← List.length_append, ← hslice_eq]
            omega
          have hslice0_take : (segBytes.drop off0).take slice0.length = slice0 := by
            rw [← hrem1_eq, hslice_eq, List.take_left]
          have hrem2_eq : rem2 = segBytes.drop endPos := by
            have hdrop_s : rem1.drop slice0.length = rem2 := by
              rw [hslice_eq, List.drop_left]
            rw [← hdrop_s, hrem1_eq, List.drop_drop, ← hend]
          rcases List.mem_cons.mp hmem with hhead | htail
          · cases hhead
            exact ⟨hoff0_bnd, hslice0_take⟩
          · rw [hrem2_eq] at hscan
            exact scanSubslices_mem_sound rest (by omega) hscan htail
    · simp [hle] at hscan

/-- Core membership soundness of `checkSortedSubslices`. -/
theorem checkSortedSubslices_mem_sound {segBytes : List (BitVec 8)}
    {items : List (Nat × List (BitVec 8))}
    (h : checkSortedSubslices segBytes items = true)
    {off : Nat} {slice : List (BitVec 8)}
    (hmem : (off, slice) ∈ items) :
    off + slice.length ≤ segBytes.length ∧ (segBytes.drop off).take slice.length = slice :=
  scanSubslices_mem_sound items (Nat.zero_le _) (by simpa [checkSortedSubslices] using h) hmem

/-- Indexed soundness of `checkSortedSubslices` via `fastGet?`. -/
theorem checkSortedSubslices_get?_sound {segBytes : List (BitVec 8)}
    {items : List (Nat × List (BitVec 8))} {idx off : Nat} {slice : List (BitVec 8)}
    (h : checkSortedSubslices segBytes items = true)
    (hget : fastGet? items idx = some (off, slice)) :
    off + slice.length ≤ segBytes.length ∧ (segBytes.drop off).take slice.length = slice :=
  checkSortedSubslices_mem_sound h (fastGet?_mem hget)

private theorem scanSubslices_cons_of_slice {segBytes : List (BitVec 8)}
    {pos off : Nat} {slice : List (BitVec 8)} {rest : List (Nat × List (BitVec 8))}
    (hle : pos ≤ off)
    (hbnd : off + slice.length ≤ segBytes.length)
    (htake : (segBytes.drop off).take slice.length = slice)
    (hrest : scanSubslices (off + slice.length) (segBytes.drop (off + slice.length)) rest = true) :
    scanSubslices pos (segBytes.drop pos) ((off, slice) :: rest) = true := by
  have hgap_le : off - pos ≤ (segBytes.drop pos).length := by
    rw [List.length_drop]; omega
  have hrem1 : (segBytes.drop pos).drop (off - pos) = segBytes.drop off := by
    rw [List.drop_drop, show pos + (off - pos) = off by omega]
  have hrem_split : segBytes.drop off = slice ++ segBytes.drop (off + slice.length) := by
    have htd := List.take_append_drop slice.length (segBytes.drop off)
    rw [htake, List.drop_drop] at htd
    exact htd.symm
  unfold scanSubslices
  simp only [hle, ↓reduceIte, withNat_eq, skipBytes_eq, hgap_le]
  rw [hrem1, hrem_split, matchPrefixAt_of_prefix]
  exact hrest

/-- Match `slice` starting at segment offset `pos` against `fileRem` for offsets `< fileLen` and
    `0#8` zero-padding for offsets `≥ fileLen`. -/
@[expose] def matchSegSliceAt (fileLen : Nat) :
    Nat → List (BitVec 8) → List (BitVec 8) → Option (Nat × List (BitVec 8))
  | pos, fileRem, [] => some (pos, fileRem)
  | pos, fileRem, b :: bs =>
    if pos < fileLen then
      match fileRem with
      | [] => none
      | x :: xs =>
        if b == x then
          withNat (pos + 1) fun pos' => matchSegSliceAt fileLen pos' xs bs
        else
          none
    else
      if b == 0#8 then
        withNat (pos + 1) fun pos' => matchSegSliceAt fileLen pos' fileRem bs
      else
        none

/-- Cursor scan for `checkSegDescSubslices`. -/
@[expose] noncomputable def scanSegDescSubslices (fileLen regionSize : Nat) :
    Nat → List (BitVec 8) → List (Nat × List (BitVec 8)) → Bool
  | _, _, [] => true
  | pos, fileRem, (off, slice) :: rest =>
    if pos ≤ off then
      withNat (min off fileLen - min pos fileLen) fun fileGap =>
      match skipBytes fileGap fileRem with
      | none => false
      | some fileRem1 =>
        match matchSegSliceAt fileLen off fileRem1 slice with
        | none => false
        | some (endPos, fileRem2) =>
          if endPos ≤ regionSize then
            scanSegDescSubslices fileLen regionSize endPos fileRem2 rest
          else
            false
    else
      false

/-- Single-pass batch subslice checker directly over raw ELF `bytes` and a `FastSegDesc` `d`
    (never materializes `d.toBytes bytes` in the kernel). -/
@[expose] noncomputable def checkSegDescSubslices (bytes : List (BitVec 8)) (d : FastSegDesc)
    (items : List (Nat × List (BitVec 8))) : Bool :=
  if items.isEmpty then
    true
  else if d.fileLen == 0 then
    scanSegDescSubslices 0 d.regionSize 0 [] items
  else
    withList (fastDrop d.fileStart bytes) fun fileStartBytes =>
    scanSegDescSubslices d.fileLen d.regionSize 0 fileStartBytes items

private theorem matchSegSliceAt_endPos (fileLen : Nat) :
    ∀ (slice : List (BitVec 8)) {pos endPos : Nat} {fileRem fileRem' : List (BitVec 8)},
      matchSegSliceAt fileLen pos fileRem slice = some (endPos, fileRem') →
      endPos = pos + slice.length
  | [], _, _, _, _, h => by
    simp only [matchSegSliceAt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; simp
  | b :: bs, pos, _, fileRem, _, h => by
    simp only [matchSegSliceAt, withNat_eq] at h
    by_cases hlt : pos < fileLen
    · simp only [hlt, ↓reduceIte] at h
      cases fileRem with
      | nil => simp at h
      | cons x xs =>
        simp only at h
        by_cases hbx : (b == x) = true
        · simp only [hbx, ↓reduceIte] at h
          have ih := matchSegSliceAt_endPos fileLen bs h
          simp [ih]; omega
        · simp [hbx] at h
    · simp only [hlt, ↓reduceIte] at h
      by_cases hb0 : (b == 0#8) = true
      · simp only [hb0, ↓reduceIte] at h
        have ih := matchSegSliceAt_endPos fileLen bs h
        simp [ih]; omega
      · simp [hb0] at h

private theorem seg_drop_cons_of_lt {bytes : List (BitVec 8)}
    {fileStart fileLen padLen pos : Nat} {x : BitVec 8} {xs : List (BitVec 8)}
    (hfile : fileStart + fileLen ≤ bytes.length)
    (hlt : pos < fileLen)
    (hrem : bytes.drop (fileStart + pos) = x :: xs) :
    ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop pos =
      x :: ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop (pos + 1) := by
  have hflen : ((bytes.drop fileStart).take fileLen).length = fileLen :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have h1 := List.drop_append_of_le_length (l₁ := (bytes.drop fileStart).take fileLen)
    (l₂ := List.replicate padLen 0#8) (i := pos) (by omega)
  have h2 := List.drop_append_of_le_length (l₁ := (bytes.drop fileStart).take fileLen)
    (l₂ := List.replicate padLen 0#8) (i := pos + 1) (by omega)
  have hxs : bytes.drop (fileStart + (pos + 1)) = xs := by
    have hd : (bytes.drop (fileStart + pos)).drop 1 = xs := by rw [hrem]; rfl
    rwa [List.drop_drop, show fileStart + pos + 1 = fileStart + (pos + 1) by omega] at hd
  have ht1 : ((bytes.drop fileStart).take fileLen).drop pos =
      x :: xs.take (fileLen - (pos + 1)) := by
    rw [List.drop_take, List.drop_drop, hrem,
      show fileLen - pos = (fileLen - (pos + 1)) + 1 by omega, List.take_succ_cons]
  have ht2 : ((bytes.drop fileStart).take fileLen).drop (pos + 1) =
      xs.take (fileLen - (pos + 1)) := by
    rw [List.drop_take, List.drop_drop, hxs]
  rw [h1, h2, ht1, ht2, List.cons_append]

private theorem seg_drop_cons_of_ge {bytes : List (BitVec 8)}
    {fileStart fileLen padLen pos : Nat}
    (hfile : fileStart + fileLen ≤ bytes.length)
    (hge : fileLen ≤ pos)
    (hlt : pos < fileLen + padLen) :
    ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop pos =
      0#8 :: ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop (pos + 1) := by
  have hflen : ((bytes.drop fileStart).take fileLen).length = fileLen :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  have hd1 : ((bytes.drop fileStart).take fileLen).drop pos = [] :=
    List.drop_eq_nil_of_le (by omega)
  have hd2 : ((bytes.drop fileStart).take fileLen).drop (pos + 1) = [] :=
    List.drop_eq_nil_of_le (by omega)
  have hs1 : ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop pos =
      List.replicate (padLen - (pos - fileLen)) 0#8 := by
    rw [List.drop_append, hd1, List.nil_append, hflen, List.drop_replicate]
  have hs2 : ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop (pos + 1) =
      List.replicate (padLen - ((pos + 1) - fileLen)) 0#8 := by
    rw [List.drop_append, hd2, List.nil_append, hflen, List.drop_replicate]
  rw [hs1, hs2,
    show padLen - (pos - fileLen) = (padLen - ((pos + 1) - fileLen)) + 1 by omega,
    List.replicate_succ]

private theorem matchSegSliceAt_sound {bytes : List (BitVec 8)}
    {fileStart fileLen padLen : Nat}
    (hfile : fileStart + fileLen ≤ bytes.length) :
    ∀ (slice : List (BitVec 8)) {pos endPos : Nat} {fileRem fileRem' : List (BitVec 8)},
      (0 < fileLen → fileRem = bytes.drop (fileStart + min pos fileLen)) →
      matchSegSliceAt fileLen pos fileRem slice = some (endPos, fileRem') →
      endPos ≤ fileLen + padLen →
      (0 < fileLen → fileRem' = bytes.drop (fileStart + min endPos fileLen)) ∧
      (((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop pos).take slice.length = slice
  | [], _, _, _, _, hinv, hmatch, _ => by
    simp only [matchSegSliceAt, Option.some.injEq, Prod.mk.injEq] at hmatch
    rcases hmatch with ⟨rfl, rfl⟩
    exact ⟨hinv, by simp⟩
  | b :: bs, pos, endPos, fileRem, fileRem', hinv, hmatch, hend_le => by
    have hend_eq := matchSegSliceAt_endPos fileLen (b :: bs) hmatch
    simp only [List.length_cons] at hend_eq
    simp only [matchSegSliceAt, withNat_eq] at hmatch
    by_cases hlt : pos < fileLen
    · simp only [hlt, ↓reduceIte] at hmatch
      have hfl_pos : 0 < fileLen := by omega
      have hrem_eq : fileRem = bytes.drop (fileStart + pos) := by
        rw [hinv hfl_pos, Nat.min_eq_left (Nat.le_of_lt hlt)]
      cases hfr : fileRem with
      | nil => simp [hfr] at hmatch
      | cons x xs =>
        simp only [hfr] at hmatch
        by_cases hbx : (b == x) = true
        · simp only [hbx, ↓reduceIte] at hmatch
          have hbx_eq : b = x := beq_iff_eq.mp hbx
          subst hbx_eq
          have hdrop_pos : bytes.drop (fileStart + pos) = b :: xs := hrem_eq.symm.trans hfr
          have hxs_inv : 0 < fileLen → xs = bytes.drop (fileStart + min (pos + 1) fileLen) := by
            intro _
            have hd : (bytes.drop (fileStart + pos)).drop 1 = xs := by rw [hdrop_pos]; rfl
            rw [List.drop_drop, show fileStart + pos + 1 = fileStart + (pos + 1) by omega] at hd
            rw [Nat.min_eq_left (by omega)]
            exact hd.symm
          rcases matchSegSliceAt_sound hfile bs hxs_inv hmatch hend_le with ⟨hinv', htake'⟩
          refine ⟨hinv', ?_⟩
          rw [seg_drop_cons_of_lt hfile hlt hdrop_pos, List.length_cons, List.take_succ_cons, htake']
        · simp [hbx] at hmatch
    · simp only [hlt, ↓reduceIte] at hmatch
      by_cases hb0 : (b == 0#8) = true
      · simp only [hb0, ↓reduceIte] at hmatch
        have hb0_eq : b = 0#8 := beq_iff_eq.mp hb0
        subst hb0_eq
        have hge : fileLen ≤ pos := by omega
        have hlt_tot : pos < fileLen + padLen := by omega
        have hinv_next : 0 < fileLen → fileRem = bytes.drop (fileStart + min (pos + 1) fileLen) := by
          intro hfl_pos
          rw [hinv hfl_pos, Nat.min_eq_right hge, Nat.min_eq_right (by omega)]
        rcases matchSegSliceAt_sound hfile bs hinv_next hmatch hend_le with ⟨hinv', htake'⟩
        refine ⟨hinv', ?_⟩
        rw [seg_drop_cons_of_ge hfile hge hlt_tot, List.length_cons, List.take_succ_cons, htake']
      · simp [hb0] at hmatch

private theorem scanSegDescSubslices_sound {bytes : List (BitVec 8)}
    {fileStart fileLen padLen regionSize : Nat}
    (hfile : fileStart + fileLen ≤ bytes.length)
    (hsum : fileLen + padLen = regionSize) :
    ∀ (items : List (Nat × List (BitVec 8))) {pos : Nat} {fileRem : List (BitVec 8)},
      (0 < fileLen → fileRem = bytes.drop (fileStart + min pos fileLen)) →
      scanSegDescSubslices fileLen regionSize pos fileRem items = true →
      scanSubslices pos
        (((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).drop pos)
        items = true
  | [], _, _, _, _ => rfl
  | (off, slice) :: rest, pos, fileRem, hinv, hscan => by
    simp only [scanSegDescSubslices, withNat_eq] at hscan
    by_cases hle : pos ≤ off
    · simp only [hle, ↓reduceIte] at hscan
      cases hskip : skipBytes (min off fileLen - min pos fileLen) fileRem with
      | none => simp [hskip] at hscan
      | some fileRem1 =>
        simp only [hskip] at hscan
        rcases skipBytes_sound (min off fileLen - min pos fileLen) hskip with ⟨pfx, hpfx_len, hpfx_eq⟩
        have hinv1 : 0 < fileLen → fileRem1 = bytes.drop (fileStart + min off fileLen) := by
          intro hfl_pos
          have hdrop : fileRem.drop (min off fileLen - min pos fileLen) = fileRem1 := by
            rw [hpfx_eq, ← hpfx_len, List.drop_left]
          rw [hinv hfl_pos, List.drop_drop, show fileStart + min pos fileLen +
            (min off fileLen - min pos fileLen) = fileStart + min off fileLen by omega] at hdrop
          exact hdrop.symm
        cases hmatch : matchSegSliceAt fileLen off fileRem1 slice with
        | none => simp [hmatch] at hscan
        | some pair =>
          rcases pair with ⟨endPos, fileRem2⟩
          simp only [hmatch] at hscan
          by_cases hend : endPos ≤ regionSize
          · simp only [hend, ↓reduceIte] at hscan
            have hend_eq := matchSegSliceAt_endPos fileLen slice hmatch
            have hend_pad : endPos ≤ fileLen + padLen := by omega
            rcases matchSegSliceAt_sound hfile slice hinv1 hmatch hend_pad with ⟨hinv2, htake⟩
            have hseg_len : ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).length =
                regionSize := by
              rw [List.length_append, List.length_take_of_le (by rw [List.length_drop]; omega),
                List.length_replicate, hsum]
            have hbnd : off + slice.length ≤
                ((bytes.drop fileStart).take fileLen ++ List.replicate padLen 0#8).length := by
              omega
            have ih := scanSegDescSubslices_sound hfile hsum rest hinv2 hscan
            rw [hend_eq] at ih
            exact scanSubslices_cons_of_slice hle hbnd htake ih
          · simp [hend] at hscan
    · simp [hle] at hscan

/-- Bridge theorem: `checkSegDescSubslices bytes d items = true` implies
    `checkSortedSubslices (d.toBytes bytes) items = true` without forcing `d.toBytes bytes` in the
    kernel. -/
theorem checkSortedSubslices_of_checkSegDescSubslices
    {bytes : List (BitVec 8)} {d : FastSegDesc} {items : List (Nat × List (BitVec 8))}
    (hv : d.ValidFor bytes.length)
    (h : checkSegDescSubslices bytes d items = true) :
    checkSortedSubslices (d.toBytes bytes) items = true := by
  rcases hv with ⟨hfile, hsum⟩
  unfold checkSortedSubslices
  rw [FastSegDesc.toBytes_eq_append]
  unfold checkSegDescSubslices at h
  cases items with
  | nil => rfl
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, withList_eq, fastDrop_eq_drop] at h
    by_cases hfl : (d.fileLen == 0) = true
    · simp only [hfl, ↓reduceIte] at h
      have hfl0 : d.fileLen = 0 := beq_iff_eq.mp hfl
      have hinv : 0 < 0 → ([] : List (BitVec 8)) = bytes.drop (d.fileStart + min 0 0) :=
        fun h0 => nomatch h0
      have hs := scanSegDescSubslices_sound (bytes := bytes) (fileStart := d.fileStart)
        (fileLen := 0) (padLen := d.padLen) (regionSize := d.regionSize)
        (by omega) (by omega) (hd :: tl) hinv h
      simpa [hfl0] using hs
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h
      have hinv : 0 < d.fileLen →
          bytes.drop d.fileStart = bytes.drop (d.fileStart + min 0 d.fileLen) := by
        intro _; simp
      exact scanSegDescSubslices_sound hfile hsum (hd :: tl) hinv h

/-- Balanced binary tree of monotonic `(fileOff, len, slice)` witnesses for single-pass `O(|seg|)`
    verification combined with `O(log N)` proof projection (`AllSlicesMatch`). -/
inductive SliceTree where
  | empty
  | leaf (off len : Nat) (slice : List (BitVec 8))
  | node (left right : SliceTree)
  deriving Repr, Inhabited

/-- Step result for block-strided byte-prefix matching (`fail`, `done rem`, or `more slice' rem'`). -/
inductive MatchStepRes where
  | fail
  | done (rem : List (BitVec 8))
  | more (slice' rem' : List (BitVec 8))

/-- Closed primitive `List.rec` + `Bool.rec` byte-prefix matcher returning the remaining tail after
    `slice` (`0` `.defnInfo` unfoldings per byte, `0` `.match_1` constants, `0` loose type bvars in
    kernel WHNF). Used as the specification baseline and tail fallback beyond `64 MiB`. -/
@[expose] def fastMatchBytesRaw : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8)) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8) → Option (List (BitVec 8)))
    (fun rem => some rem)
    (fun a _ ih rem =>
      @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8)))
        none
        (fun b r' _ =>
          @Bool.rec (fun _ => Option (List (BitVec 8)))
            none
            (ih r')
            (Nat.beq a.toFin.val b.toFin.val))
        rem)

private theorem fastMatchBytesRaw_sound :
    ∀ (slice : List (BitVec 8)) {rem rem' : List (BitVec 8)},
      fastMatchBytesRaw slice rem = some rem' → rem = slice ++ rem'
  | [], _, _, h => Option.some.inj h
  | _ :: _, [], _, h => by cases h
  | a :: bs, b :: r', _, h => by
    change @Bool.rec (fun _ => Option (List (BitVec 8))) none (fastMatchBytesRaw bs r')
        (Nat.beq a.toFin.val b.toFin.val) = some _ at h
    cases hbx : Nat.beq a.toFin.val b.toFin.val
    · rw [hbx] at h; cases h
    · rw [hbx] at h
      have heq : a = b := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true hbx))
      subst heq
      rw [fastMatchBytesRaw_sound bs h]; rfl

private theorem fastMatchBytesRaw_of_prefix :
    ∀ (slice rem' : List (BitVec 8)),
      fastMatchBytesRaw slice (slice ++ rem') = some rem'
  | [], _ => rfl
  | a :: bs, rem' => by
    change @Bool.rec (fun _ => Option (List (BitVec 8))) none (fastMatchBytesRaw bs (bs ++ rem'))
        (Nat.beq a.toFin.val a.toFin.val) = some rem'
    rw [Nat.beq_refl]
    exact fastMatchBytesRaw_of_prefix bs rem'

local macro "matchStep1B%" s:term:max r:term:max k:term:max : term =>
  `(@List.rec (BitVec 8) (fun _ => MatchStepRes)
      (MatchStepRes.done $r)
      (fun a s' _ =>
        @List.rec (BitVec 8) (fun _ => MatchStepRes)
          MatchStepRes.fail
          (fun b r' _ =>
            @Bool.rec (fun _ => MatchStepRes)
              MatchStepRes.fail
              ($k s' r')
              (Nat.beq a.toFin.val b.toFin.val))
          $r)
      $s)

/-- Unrolled 16-byte primitive matcher aligned with `IncludeBytes.cons16` chunks. -/
@[expose] def match16B (s r : List (BitVec 8)) : MatchStepRes :=
  matchStep1B% s r (fun s1 r1 =>
  matchStep1B% s1 r1 (fun s2 r2 =>
  matchStep1B% s2 r2 (fun s3 r3 =>
  matchStep1B% s3 r3 (fun s4 r4 =>
  matchStep1B% s4 r4 (fun s5 r5 =>
  matchStep1B% s5 r5 (fun s6 r6 =>
  matchStep1B% s6 r6 (fun s7 r7 =>
  matchStep1B% s7 r7 (fun s8 r8 =>
  matchStep1B% s8 r8 (fun s9 r9 =>
  matchStep1B% s9 r9 (fun s10 r10 =>
  matchStep1B% s10 r10 (fun s11 r11 =>
  matchStep1B% s11 r11 (fun s12 r12 =>
  matchStep1B% s12 r12 (fun s13 r13 =>
  matchStep1B% s13 r13 (fun s14 r14 =>
  matchStep1B% s14 r14 (fun s15 r15 =>
  matchStep1B% s15 r15 (fun s16 r16 => MatchStepRes.more s16 r16))))))))))))))))

/-- Sequence `step` twice while forcing the midpoint to WHNF via `MatchStepRes.rec`, doubling block
    stride with `+1` C++ kernel recursion depth. -/
@[expose] def pairMatch (step : List (BitVec 8) → List (BitVec 8) → MatchStepRes)
    (s r : List (BitVec 8)) : MatchStepRes :=
  @MatchStepRes.rec (fun _ => MatchStepRes)
    MatchStepRes.fail
    (fun rem => MatchStepRes.done rem)
    (fun s' r' => step s' r')
    (step s r)

@[expose] def match32B     (s r : List (BitVec 8)) : MatchStepRes := pairMatch match16B s r
@[expose] def match64B     (s r : List (BitVec 8)) : MatchStepRes := pairMatch match32B s r
@[expose] def match128B    (s r : List (BitVec 8)) : MatchStepRes := pairMatch match64B s r
@[expose] def match256B    (s r : List (BitVec 8)) : MatchStepRes := pairMatch match128B s r
@[expose] def match512B    (s r : List (BitVec 8)) : MatchStepRes := pairMatch match256B s r
@[expose] def match1024B   (s r : List (BitVec 8)) : MatchStepRes := pairMatch match512B s r
@[expose] def match2048B   (s r : List (BitVec 8)) : MatchStepRes := pairMatch match1024B s r
@[expose] def match4096B   (s r : List (BitVec 8)) : MatchStepRes := pairMatch match2048B s r
@[expose] def match8192B   (s r : List (BitVec 8)) : MatchStepRes := pairMatch match4096B s r
@[expose] def match16384B  (s r : List (BitVec 8)) : MatchStepRes := pairMatch match8192B s r
@[expose] def match32768B  (s r : List (BitVec 8)) : MatchStepRes := pairMatch match16384B s r
@[expose] def match65536B  (s r : List (BitVec 8)) : MatchStepRes := pairMatch match32768B s r
@[expose] def match131072B (s r : List (BitVec 8)) : MatchStepRes := pairMatch match65536B s r
@[expose] def match262144B (s r : List (BitVec 8)) : MatchStepRes := pairMatch match131072B s r

/-- Iterate a block matcher up to `n` times via primitive `Nat.rec`, forcing each block boundary to
    WHNF so large slices up to `n * blockSize` verify at bounded kernel recursion depth. -/
@[expose] def iterMatch (step : List (BitVec 8) → List (BitVec 8) → MatchStepRes) :
    Nat → List (BitVec 8) → List (BitVec 8) → MatchStepRes :=
  @Nat.rec (fun _ => List (BitVec 8) → List (BitVec 8) → MatchStepRes)
    (fun s r => MatchStepRes.more s r)
    (fun _ ih s r =>
      @MatchStepRes.rec (fun _ => MatchStepRes)
        MatchStepRes.fail
        (fun rem => MatchStepRes.done rem)
        (fun s' r' => ih s' r')
        (step s r))

/-- Bounded-depth block-strided byte-prefix matcher (`O(log N)` C++ kernel stack depth up to
    `64 MiB`, tiered `64 B` / `4 KiB` / `64 KiB` / `256 KiB × 256` so small slices stay shallow). -/
@[expose] def fastMatchBytes (slice rem : List (BitVec 8)) : Option (List (BitVec 8)) :=
  @MatchStepRes.rec (fun _ => Option (List (BitVec 8)))
    none
    (fun rem' => some rem')
    (fun s' r' => fastMatchBytesRaw s' r')
    (@MatchStepRes.rec (fun _ => MatchStepRes)
      MatchStepRes.fail
      (fun rem' => MatchStepRes.done rem')
      (fun s1 r1 =>
        @MatchStepRes.rec (fun _ => MatchStepRes)
          MatchStepRes.fail
          (fun rem' => MatchStepRes.done rem')
          (fun s2 r2 =>
            @MatchStepRes.rec (fun _ => MatchStepRes)
              MatchStepRes.fail
              (fun rem' => MatchStepRes.done rem')
              (fun s3 r3 => iterMatch match262144B 256 s3 r3)
              (match65536B s2 r2))
          (match4096B s1 r1))
      (match64B slice rem))

private def finishMatch : MatchStepRes → Option (List (BitVec 8))
  | .fail => none
  | .done rem => some rem
  | .more s' r' => fastMatchBytesRaw s' r'

private theorem matchStep1B_finish
    {k : List (BitVec 8) → List (BitVec 8) → MatchStepRes}
    (hk : ∀ s' r', finishMatch (k s' r') = fastMatchBytesRaw s' r')
    (s r : List (BitVec 8)) :
    finishMatch (matchStep1B% s r k) = fastMatchBytesRaw s r := by
  cases s with
  | nil => rfl
  | cons a s' =>
    cases r with
    | nil => rfl
    | cons b r' =>
      change finishMatch (@Bool.rec (fun _ => MatchStepRes) MatchStepRes.fail (k s' r')
          (Nat.beq a.toFin.val b.toFin.val)) =
        @Bool.rec (fun _ => Option (List (BitVec 8))) none (fastMatchBytesRaw s' r')
          (Nat.beq a.toFin.val b.toFin.val)
      cases Nat.beq a.toFin.val b.toFin.val
      · rfl
      · exact hk s' r'

private theorem match16B_finish (s r : List (BitVec 8)) :
    finishMatch (match16B s r) = fastMatchBytesRaw s r := by
  unfold match16B
  repeat apply matchStep1B_finish; intro _ _
  rfl

private theorem pairMatch_finish
    {step : List (BitVec 8) → List (BitVec 8) → MatchStepRes}
    (hstep : ∀ s r, finishMatch (step s r) = fastMatchBytesRaw s r)
    (s r : List (BitVec 8)) :
    finishMatch (pairMatch step s r) = fastMatchBytesRaw s r := by
  unfold pairMatch
  have h1 := hstep s r
  cases hs : step s r with
  | fail => simpa [hs, finishMatch] using h1
  | done rem => simpa [hs, finishMatch] using h1
  | more s' r' =>
    rw [hs] at h1
    exact (hstep s' r').trans h1

private theorem match32B_finish     (s r : List (BitVec 8)) : finishMatch (match32B s r)     = fastMatchBytesRaw s r := pairMatch_finish match16B_finish s r
private theorem match64B_finish     (s r : List (BitVec 8)) : finishMatch (match64B s r)     = fastMatchBytesRaw s r := pairMatch_finish match32B_finish s r
private theorem match128B_finish    (s r : List (BitVec 8)) : finishMatch (match128B s r)    = fastMatchBytesRaw s r := pairMatch_finish match64B_finish s r
private theorem match256B_finish    (s r : List (BitVec 8)) : finishMatch (match256B s r)    = fastMatchBytesRaw s r := pairMatch_finish match128B_finish s r
private theorem match512B_finish    (s r : List (BitVec 8)) : finishMatch (match512B s r)    = fastMatchBytesRaw s r := pairMatch_finish match256B_finish s r
private theorem match1024B_finish   (s r : List (BitVec 8)) : finishMatch (match1024B s r)   = fastMatchBytesRaw s r := pairMatch_finish match512B_finish s r
private theorem match2048B_finish   (s r : List (BitVec 8)) : finishMatch (match2048B s r)   = fastMatchBytesRaw s r := pairMatch_finish match1024B_finish s r
private theorem match4096B_finish   (s r : List (BitVec 8)) : finishMatch (match4096B s r)   = fastMatchBytesRaw s r := pairMatch_finish match2048B_finish s r
private theorem match8192B_finish   (s r : List (BitVec 8)) : finishMatch (match8192B s r)   = fastMatchBytesRaw s r := pairMatch_finish match4096B_finish s r
private theorem match16384B_finish  (s r : List (BitVec 8)) : finishMatch (match16384B s r)  = fastMatchBytesRaw s r := pairMatch_finish match8192B_finish s r
private theorem match32768B_finish  (s r : List (BitVec 8)) : finishMatch (match32768B s r)  = fastMatchBytesRaw s r := pairMatch_finish match16384B_finish s r
private theorem match65536B_finish  (s r : List (BitVec 8)) : finishMatch (match65536B s r)  = fastMatchBytesRaw s r := pairMatch_finish match32768B_finish s r
private theorem match131072B_finish (s r : List (BitVec 8)) : finishMatch (match131072B s r) = fastMatchBytesRaw s r := pairMatch_finish match65536B_finish s r
private theorem match262144B_finish (s r : List (BitVec 8)) : finishMatch (match262144B s r) = fastMatchBytesRaw s r := pairMatch_finish match131072B_finish s r

private theorem iterMatch_finish
    {step : List (BitVec 8) → List (BitVec 8) → MatchStepRes}
    (hstep : ∀ s r, finishMatch (step s r) = fastMatchBytesRaw s r) :
    ∀ (n : Nat) (s r : List (BitVec 8)),
      finishMatch (iterMatch step n s r) = fastMatchBytesRaw s r
  | 0, _, _ => rfl
  | n + 1, s, r => by
    change finishMatch (@MatchStepRes.rec (fun _ => MatchStepRes)
      MatchStepRes.fail (fun rem => MatchStepRes.done rem)
      (fun s' r' => iterMatch step n s' r') (step s r)) = fastMatchBytesRaw s r
    have h1 := hstep s r
    cases hs : step s r with
    | fail => simpa [hs, finishMatch] using h1
    | done rem => simpa [hs, finishMatch] using h1
    | more s' r' =>
      rw [hs] at h1
      exact (iterMatch_finish hstep n s' r').trans h1

private theorem fastMatchBytes_eq_raw (slice rem : List (BitVec 8)) :
    fastMatchBytes slice rem = fastMatchBytesRaw slice rem := by
  unfold fastMatchBytes
  have h0 := match64B_finish slice rem
  cases hm0 : match64B slice rem with
  | fail => simpa [hm0, finishMatch] using h0
  | done r0 => simpa [hm0, finishMatch] using h0
  | more s1 r1 =>
    simp only [hm0, finishMatch] at h0 ⊢
    rw [← h0]
    have h1 := match4096B_finish s1 r1
    cases hm1 : match4096B s1 r1 with
    | fail => simpa [hm1, finishMatch] using h1
    | done r2 => simpa [hm1, finishMatch] using h1
    | more s2 r2 =>
      simp only [hm1, finishMatch] at h1 ⊢
      rw [← h1]
      have h2 := match65536B_finish s2 r2
      cases hm2 : match65536B s2 r2 with
      | fail => simpa [hm2, finishMatch] using h2
      | done r3 => simpa [hm2, finishMatch] using h2
      | more s3 r3 =>
        simp only [hm2, finishMatch] at h2 ⊢
        rw [← h2]
        have h3 := iterMatch_finish match262144B_finish 256 s3 r3
        cases hm3 : iterMatch match262144B 256 s3 r3 with
        | fail => simpa [hm3, finishMatch] using h3
        | done r4 => simpa [hm3, finishMatch] using h3
        | more s4 r4 => simpa [hm3, finishMatch] using h3

theorem fastMatchBytes_sound :
    ∀ (slice : List (BitVec 8)) {rem rem' : List (BitVec 8)},
      fastMatchBytes slice rem = some rem' → rem = slice ++ rem' := by
  intro slice rem rem' h
  rw [fastMatchBytes_eq_raw] at h
  exact fastMatchBytesRaw_sound slice h

theorem fastMatchBytes_of_prefix :
    ∀ (slice rem' : List (BitVec 8)),
      fastMatchBytes slice (slice ++ rem') = some rem' := by
  intro slice rem'
  rw [fastMatchBytes_eq_raw]
  exact fastMatchBytesRaw_of_prefix slice rem'

theorem fastMatchBytes_isSome_eq_beq {slice rem : List (BitVec 8)}
    (hlen : slice.length = rem.length) :
    (fastMatchBytes slice rem).isSome = (slice == rem) := by
  cases hm : fastMatchBytes slice rem with
  | none =>
    symm
    change (slice == rem) = false
    rw [beq_eq_false_iff_ne]
    intro heq
    subst heq
    have h := fastMatchBytes_of_prefix slice []
    rw [List.append_nil] at h
    rw [h] at hm
    cases hm
  | some rem' =>
    have hp := fastMatchBytes_sound slice hm
    have hl : rem.length = slice.length + rem'.length := by rw [hp, List.length_append]
    have hr0 : rem'.length = 0 := by omega
    have hnil : rem' = [] := List.eq_nil_of_length_eq_zero hr0
    subst hnil
    rw [List.append_nil] at hp
    subst hp
    simp

/-- Continuation-passing single-pass cursor scan over `SliceTree` compiled directly to
    `SliceTree.rec` + `Bool.rec` + `Option.rec` (`0` intermediate `Option (Nat × List _)` heap
    allocations, `O(log N)` balanced recursion depth). -/
@[expose] def scanSliceTreeCPS :
    SliceTree → Nat → List (BitVec 8) → (Nat → List (BitVec 8) → Bool) → Bool :=
  @SliceTree.rec (fun _ => Nat → List (BitVec 8) → (Nat → List (BitVec 8) → Bool) → Bool)
    (fun pos rem k => k pos rem)
    (fun off len slice pos rem k =>
      @Bool.rec (fun _ => Bool) false
        (withNat (off - pos) fun gap =>
          @Option.rec (List (BitVec 8)) (fun _ => Bool) false
            (fun rem1 =>
              @Bool.rec (fun _ => Bool) false
                (@Option.rec (List (BitVec 8)) (fun _ => Bool) false
                  (fun rem2 => withNat (off + len) fun endPos => k endPos rem2)
                  (fastMatchBytes slice rem1))
                (Nat.beq (fastLenBytes slice) len))
            (skipBytes gap rem))
        (Nat.ble pos off))
    (fun _ _ ihl ihr pos rem k =>
      ihl pos rem (fun pos1 rem1 => ihr pos1 rem1 k))

/-- Single-pass `O(|PT_LOAD|)` boolean checker for a monotonic `SliceTree`. -/
@[expose] def checkSliceTree (bytes : List (BitVec 8)) (t : SliceTree) : Bool :=
  scanSliceTreeCPS t 0 bytes (fun _ _ => true)

/-- Tree-structured conjunction of `(slice.length = len ∧ slice = (bytes.drop off).take len)`
    allowing `O(depth)` `And.left` / `And.right` projections with zero unfolding of `bytes` or
    `slice`. -/
@[expose] def AllSlicesMatch (bytes : List (BitVec 8)) : SliceTree → Prop
  | .empty => True
  | .leaf off len slice => slice.length = len ∧ slice = (bytes.drop off).take len
  | .node l r => AllSlicesMatch bytes l ∧ AllSlicesMatch bytes r

private theorem scanSliceTreeCPS_sound {bytes : List (BitVec 8)} :
    ∀ (t : SliceTree) {pos : Nat} {k : Nat → List (BitVec 8) → Bool},
      pos ≤ bytes.length →
      scanSliceTreeCPS t pos (bytes.drop pos) k = true →
      ∃ endPos : Nat, endPos ≤ bytes.length ∧
        AllSlicesMatch bytes t ∧
        k endPos (bytes.drop endPos) = true
  | .empty, pos, _, hpos, hscan => ⟨pos, hpos, trivial, hscan⟩
  | .leaf off len slice, pos, k, hpos, hscan => by
    change @Bool.rec (fun _ => Bool) false _ (Nat.ble pos off) = true at hscan
    cases hble : Nat.ble pos off
    · rw [hble] at hscan; cases hscan
    · rw [hble] at hscan
      dsimp only [withNat_eq] at hscan
      have hle : pos ≤ off := Nat.le_of_ble_eq_true hble
      cases hskip : skipBytes (off - pos) (bytes.drop pos) with
      | none => rw [hskip] at hscan; cases hscan
      | some rem1 =>
        rw [hskip] at hscan
        dsimp only at hscan
        rcases skipBytes_sound (off - pos) hskip with ⟨pfx, hpfx_len, hpfx_eq⟩
        have hrem1_eq : rem1 = bytes.drop off := by
          have hd : (bytes.drop pos).drop (off - pos) = rem1 := by
            rw [hpfx_eq, ← hpfx_len, List.drop_left]
          rw [← hd, List.drop_drop, show pos + (off - pos) = off by omega]
        cases hlen_b : Nat.beq (fastLenBytes slice) len
        · rw [hlen_b] at hscan; cases hscan
        · rw [hlen_b] at hscan
          dsimp only at hscan
          have hslen : slice.length = len := by
            rw [← fastLenBytes_eq_length]
            exact Nat.eq_of_beq_eq_true hlen_b
          cases hmatch : fastMatchBytes slice rem1 with
          | none => rw [hmatch] at hscan; cases hscan
          | some rm =>
            rw [hmatch] at hscan
            dsimp only [withNat_eq] at hscan
            have hslice_eq := fastMatchBytes_sound slice hmatch
            have hep_bnd : off + len ≤ bytes.length := by
              have h1 : pfx.length + rem1.length = (bytes.drop pos).length := by
                rw [← List.length_append, ← hpfx_eq]
              have h2 : (bytes.drop pos).length = bytes.length - pos := List.length_drop
              have h3 : slice.length + rm.length = rem1.length := by
                rw [← List.length_append, ← hslice_eq]
              omega
            have hrm_eq : rm = bytes.drop (off + len) := by
              have hd : rem1.drop slice.length = rm := by rw [hslice_eq, List.drop_left]
              rw [← hd, hrem1_eq, List.drop_drop, hslen]
            have htake : slice = (bytes.drop off).take len := by
              rw [← hrem1_eq, hslice_eq, ← hslen, List.take_left]
            rw [hrm_eq] at hscan
            exact ⟨off + len, hep_bnd, ⟨hslen, htake⟩, hscan⟩
  | .node l r, _, _, hpos, hscan => by
    change scanSliceTreeCPS l _ _ _ = true at hscan
    rcases scanSliceTreeCPS_sound l hpos hscan with ⟨pos1, hpos1, hml, hr⟩
    rcases scanSliceTreeCPS_sound r hpos1 hr with ⟨endPos, hend, hmr, hk⟩
    exact ⟨endPos, hend, ⟨hml, hmr⟩, hk⟩

/-- Soundness of `checkSliceTree`: a single kernel-evaluated `Eq.refl true` proof yields
    `AllSlicesMatch bytes t` across every leaf in `t`. -/
theorem checkSliceTree_sound {bytes : List (BitVec 8)} {t : SliceTree}
    (h : checkSliceTree bytes t = true) :
    AllSlicesMatch bytes t := by
  unfold checkSliceTree at h
  rcases scanSliceTreeCPS_sound t (Nat.zero_le _) (by simpa using h) with ⟨_, _, hm, _⟩
  exact hm

/-! ## 5. Architecture-Agnostic ELF64 Header & Pre-Parsed `PT_LOAD` Primitives -/

/-- Bounded-depth ELF64 header validator parameterized by `eMachine : Nat` (e.g., `183` for AArch64),
    using `fastLenBytes`. -/
@[expose] def fastElf64HeaderOkFor (eMachine : Nat) (hdrBytes : List (BitVec 8))
    (ePhnum : Nat) : Bool :=
  withNat (fastLenBytes hdrBytes) fun hLen =>
  decide (hLen ≥ 64 + 56 * ePhnum) &&
  decide (ePhnum > 0) &&
  listGetByte hdrBytes 0 == 0x7f &&
  listGetByte hdrBytes 1 == 0x45 &&
  listGetByte hdrBytes 2 == 0x4c &&
  listGetByte hdrBytes 3 == 0x46 &&
  listGetByte hdrBytes 4 == 2 &&
  listGetByte hdrBytes 5 == 1 &&
  listReadU16LE hdrBytes 16 == 2 &&
  listReadU16LE hdrBytes 18 == eMachine &&
  listReadU64LE hdrBytes 32 == 64 &&
  listReadU16LE hdrBytes 54 == 56 &&
  listReadU16LE hdrBytes 56 == ePhnum

/-- WHNF-guarded mirror of `anyProgramHeader` compiled via `Nat.rec`. -/
@[expose] def fastAnyProgramHeaderStep (p : List (BitVec 8) → Bool)
    (ih : List (BitVec 8) → Bool) (phTable : List (BitVec 8)) : Bool :=
  p phTable ||
    withList (fastDropBytes 56 phTable) fun nextPh =>
    ih nextPh

@[expose] def fastAnyProgramHeader (p : List (BitVec 8) → Bool) :
    Nat → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => List (BitVec 8) → Bool)
    (fun _ => false)
    (fun _ ih => fastAnyProgramHeaderStep p ih)

/-- Pre-parsed `PT_LOAD` program header entry (`p_type == 1`), used so per-atom placement
    theorems check segment bounds against a few `Nat` records instead of re-scanning `hdrBytes`. -/
structure ParsedPtLoad where
  pFlags : Nat
  pOffset : Nat
  pVaddr : Nat
  pFilesz : Nat
  pMemsz : Nat
  deriving DecidableEq, Repr

/-- Extract all `PT_LOAD` (`p_type == 1`) program headers from `n` 56-byte entries in `phTable`. -/
@[expose] def parsePtLoads : Nat → List (BitVec 8) → List ParsedPtLoad
  | 0, _ => []
  | n + 1, ph =>
    withList (fastDropBytes 56 ph) fun nextPh =>
    let rest := parsePtLoads n nextPh
    bif (listReadU32LE ph 0 == 1) then
      { pFlags := listReadU32LE ph 4
        pOffset := listReadU64LE ph 8
        pVaddr := listReadU64LE ph 16
        pFilesz := listReadU64LE ph 32
        pMemsz := listReadU64LE ph 40 } :: rest
    else
      rest

@[expose] def parsedEntryMapsFileSlice (fileOff : Nat) (vaddr : BitVec 64)
    (len wantFlags forbidFlags : Nat) (seg : ParsedPtLoad) : Bool :=
  (seg.pFlags &&& wantFlags) == wantFlags &&
  (seg.pFlags &&& forbidFlags) == 0 &&
  decide (seg.pMemsz > 0) &&
  decide (seg.pVaddr ≤ vaddr.toNat) &&
  decide ((vaddr.toNat - seg.pVaddr) + len ≤ seg.pFilesz) &&
  decide (seg.pFilesz ≤ seg.pMemsz) &&
  fileOff == seg.pOffset + (vaddr.toNat - seg.pVaddr)

@[expose] def parsedEntryMapsBssRange (vaddr : BitVec 64) (len : Nat)
    (seg : ParsedPtLoad) : Bool :=
  (seg.pFlags &&& 6) == 6 &&
  (seg.pFlags &&& 1) == 0 &&
  decide (seg.pMemsz > 0) &&
  decide (seg.pFilesz ≤ seg.pMemsz) &&
  decide (seg.pVaddr + seg.pFilesz ≤ vaddr.toNat) &&
  decide ((vaddr.toNat - seg.pVaddr) + len ≤ seg.pMemsz)

@[expose] def parsedPtLoadEq (a b : ParsedPtLoad) : Bool :=
  Nat.beq a.pFlags b.pFlags &&
  Nat.beq a.pOffset b.pOffset &&
  Nat.beq a.pVaddr b.pVaddr &&
  Nat.beq a.pFilesz b.pFilesz &&
  Nat.beq a.pMemsz b.pMemsz

@[expose] def parsedPtLoadsEq : List ParsedPtLoad → List ParsedPtLoad → Bool
  | [], [] => true
  | a :: as, b :: bs => parsedPtLoadEq a b && parsedPtLoadsEq as bs
  | _, _ => false

theorem parsedPtLoadEq_eq_true {a b : ParsedPtLoad}
    (h : parsedPtLoadEq a b = true) : a = b := by
  cases a; cases b
  unfold parsedPtLoadEq at h
  simp only [Bool.and_eq_true] at h
  congr 1
  · exact Nat.eq_of_beq_eq_true h.1.1.1.1
  · exact Nat.eq_of_beq_eq_true h.1.1.1.2
  · exact Nat.eq_of_beq_eq_true h.1.1.2
  · exact Nat.eq_of_beq_eq_true h.1.2
  · exact Nat.eq_of_beq_eq_true h.2

theorem parsedPtLoadsEq_eq_true :
    ∀ {xs ys : List ParsedPtLoad}, parsedPtLoadsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | a :: as, b :: bs, h => by
    simp only [parsedPtLoadsEq, Bool.and_eq_true] at h
    rw [parsedPtLoadEq_eq_true h.1, parsedPtLoadsEq_eq_true h.2]

@[expose] def fastPhdrMapsWithLoads (loads : List ParsedPtLoad)
    (fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) : Bool :=
  withBV64 vaddr fun v =>
  loads.any (parsedEntryMapsFileSlice fileOff v len wantFlags forbidFlags)

end FastElfCore
