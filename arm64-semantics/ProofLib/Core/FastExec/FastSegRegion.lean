/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec.Data
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Process.FastElfCore
public import AsmCore.Memory
public import AsmCore.Process.Elf64
public import AsmCore.Process.Types

/-!
# Lazy 1 KiB ELF Segment Regions & Initial `FastMem` Construction (`ProofLib.Core.FastExec.FastSegRegion`)

- **Layer / Role**: ISA-agnostic, pure kernel-reducible ELF segment loader bridge
  (`ProofLibFastExecCore`, zero target-ISA or `Iris` dependencies).
- **Purpose & Key Exports**:
  1. Computable bounded-depth byte-list drop helpers (`drop1024`, `dropBytes`) and lazy 1 KiB
     `ByteTree` builders (`takeSmallChunk`, `takeOct`, `takeChunks`, `take1024`,
     `takeBlocks1024`, `takeSmallBytesTree`, `takeBytesTree`) with unconditional `ByteTree.Matches`
     soundness theorems (`takeBytesTree_matches`) that avoid flattening large file segments into
     lists and leave untouched 1 KiB blocks unforced until read.
  2. Descriptor-to-`FastRegion` conversion (`FastSegDesc.toByteTree`, `FastSegDesc.toFastRegion`,
     `FastElfDesc.toFastRegions`, `forceFastRegions`) pairing lazy 1 KiB file subtrees with
     DAG-shared `ByteTree.zeroTree` `.bss` padding, plus loader-field accessors and shell image
     helpers (`FastElfDesc.initialBrk`, `FastElfDesc.ePhnum`, `FastElfDesc.entry`,
     `FastElfDesc.phdrVaddr`, `FastElfDesc.shellImg`, `buildInitialStackFor_desc`).
  3. Exact cell-for-cell soundness theorems connecting `FastElfDesc.toFastRegions` to
     `AsmCore.Process.ElfImage.parseFor` and `AsmCore.Snapshot.loadCellAt`
     (`FastSegDesc.lookup_toFastRegion_eq_loadCellAt`,
     `FastElfDesc.lookup_toFastRegions_of_fastCheckElfDescFor`,
     `FastElfDesc.lookup_toFastRegions_eq_parseFor`,
     `FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor`,
     `FastRegion.lookup_ofFileAndBss_eq_loadCellAt`).
  4. Turnkey initial `FastMem` constructors (`initElfFastMem`, `initElfStackFastMem`) with
     extensional `Agrees`, `PermSound`, `NoLazyFree`, and cross-input `Mem.KeepsFrozen`
     theorems (`initElfFastMem_agrees`, `initElfFastMem_agrees_of_fastCheck`,
     `initElfFastMem_permSound`, `initElfFastMem_noLazyFree`, `loadState_mem_keepsFrozen`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.FastExec

open AsmCore AsmCore.Process

/-! ## 1. Computable Bounded-Depth Byte Drops & Lazy 1 KiB `ByteTree` Builders -/

local macro "peel8Drop%" x:term:max body:term:max : term =>
  `(List.casesOn (motive := fun _ => List (BitVec 8)) $x [] fun _ x1 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x1 [] fun _ x2 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x2 [] fun _ x3 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x3 [] fun _ x4 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x4 [] fun _ x5 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x5 [] fun _ x6 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x6 [] fun _ x7 =>
    List.casesOn (motive := fun _ => List (BitVec 8)) x7 [] fun _ x8 => $body x8)

private theorem peel8Drop_cont_eq (k : List (BitVec 8) → List (BitVec 8)) (hk : k [] = [])
    (xs : List (BitVec 8)) :
    (peel8Drop% xs k) = k (xs.drop 8) := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | rfl | exact hk.symm

/-- Peel up to 32 bytes from `xs` via direct `List.casesOn` (computable, closed monomorphic
    lambdas, zero `Nat` counters, zero `List.cons` allocations). -/
@[expose] def drop32 (xs : List (BitVec 8)) : List (BitVec 8) :=
  peel8Drop% xs fun y8 => peel8Drop% y8 fun y16 => peel8Drop% y16 fun y24 =>
    peel8Drop% y24 fun y32 => y32

/-- Sequence `step` twice while forcing the midpoint to WHNF via `List.casesOn` so both kernel
    reduction and compiled code have `O(log K)` stack depth. -/
@[expose] def seqDrop (step : List (BitVec 8) → List (BitVec 8))
    (xs : List (BitVec 8)) : List (BitVec 8) :=
  List.casesOn (motive := fun _ => List (BitVec 8)) (step xs) [] fun h t => step (h :: t)

@[expose] def drop64    (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop32 xs
@[expose] def drop128   (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop64 xs
@[expose] def drop256   (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop128 xs
@[expose] def drop512   (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop256 xs
/-- Computable bounded-depth 1 KiB byte-list drop (`drop1024 xs = xs.drop 1024`). -/
@[expose] def drop1024  (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop512 xs
@[expose] def drop2048  (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop1024 xs
@[expose] def drop4096  (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop2048 xs
@[expose] def drop8192  (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop4096 xs
@[expose] def drop16384 (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop8192 xs
@[expose] def drop32768 (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop16384 xs
@[expose] def drop65536 (xs : List (BitVec 8)) : List (BitVec 8) := seqDrop drop32768 xs

/-- Apply `step` `q` times while forcing each intermediate tail to WHNF via `List.casesOn`. -/
@[expose] def iterDrop (step : List (BitVec 8) → List (BitVec 8)) :
    Nat → List (BitVec 8) → List (BitVec 8)
  | 0, xs => xs
  | q + 1, xs =>
    List.casesOn (motive := fun _ => List (BitVec 8)) (step xs) [] fun h t =>
      iterDrop step q (h :: t)

/-- Drop `r` leading bytes via tail-recursive structural recursion on `r`. -/
@[expose] def dropSmall : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, xs => xs
  | _ + 1, [] => []
  | r + 1, _ :: t => dropSmall r t

/-- Computable bounded-depth strided drop (`dropBytes n xs = xs.drop n`). -/
@[expose] def dropBytes (n : Nat) (xs : List (BitVec 8)) : List (BitVec 8) :=
  let xs0 := iterDrop drop65536 (n / 65536) xs
  let r0  := n % 65536
  let xs1 := iterDrop drop4096 (r0 / 4096) xs0
  let r1  := r0 % 4096
  let xs2 := iterDrop drop256 (r1 / 256) xs1
  let r2  := r1 % 256
  let xs3 := iterDrop drop32 (r2 / 32) xs2
  dropSmall (r2 % 32) xs3

private theorem drop32_eq_drop (xs : List (BitVec 8)) : drop32 xs = xs.drop 32 := by
  let k3 : List (BitVec 8) → List (BitVec 8) := fun y24 => peel8Drop% y24 fun y32 => y32
  let k2 : List (BitVec 8) → List (BitVec 8) := fun y16 => peel8Drop% y16 k3
  let k1 : List (BitVec 8) → List (BitVec 8) := fun y8 => peel8Drop% y8 k2
  calc
    drop32 xs = peel8Drop% xs k1 := rfl
    _ = k1 (xs.drop 8) := peel8Drop_cont_eq k1 rfl xs
    _ = k2 ((xs.drop 8).drop 8) := peel8Drop_cont_eq k2 rfl _
    _ = k3 (((xs.drop 8).drop 8).drop 8) := peel8Drop_cont_eq k3 rfl _
    _ = ((((xs.drop 8).drop 8).drop 8).drop 8) := peel8Drop_cont_eq (fun y32 => y32) rfl _
    _ = xs.drop 32 := by simp only [List.drop_drop]

private theorem seqDrop_eq_drop {step : List (BitVec 8) → List (BitVec 8)} {k : Nat}
    (hstep : ∀ ys : List (BitVec 8), step ys = ys.drop k) (xs : List (BitVec 8)) :
    seqDrop step xs = xs.drop (2 * k) := by
  unfold seqDrop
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

private theorem drop64_eq    (xs : List (BitVec 8)) : drop64 xs    = xs.drop 64    := seqDrop_eq_drop drop32_eq_drop xs
private theorem drop128_eq   (xs : List (BitVec 8)) : drop128 xs   = xs.drop 128   := seqDrop_eq_drop drop64_eq xs
private theorem drop256_eq   (xs : List (BitVec 8)) : drop256 xs   = xs.drop 256   := seqDrop_eq_drop drop128_eq xs
private theorem drop512_eq   (xs : List (BitVec 8)) : drop512 xs   = xs.drop 512   := seqDrop_eq_drop drop256_eq xs
theorem drop1024_eq          (xs : List (BitVec 8)) : drop1024 xs  = xs.drop 1024  := seqDrop_eq_drop drop512_eq xs
private theorem drop2048_eq  (xs : List (BitVec 8)) : drop2048 xs  = xs.drop 2048  := seqDrop_eq_drop drop1024_eq xs
private theorem drop4096_eq  (xs : List (BitVec 8)) : drop4096 xs  = xs.drop 4096  := seqDrop_eq_drop drop2048_eq xs
private theorem drop8192_eq  (xs : List (BitVec 8)) : drop8192 xs  = xs.drop 8192  := seqDrop_eq_drop drop4096_eq xs
private theorem drop16384_eq (xs : List (BitVec 8)) : drop16384 xs = xs.drop 16384 := seqDrop_eq_drop drop8192_eq xs
private theorem drop32768_eq (xs : List (BitVec 8)) : drop32768 xs = xs.drop 32768 := seqDrop_eq_drop drop16384_eq xs
private theorem drop65536_eq (xs : List (BitVec 8)) : drop65536 xs = xs.drop 65536 := seqDrop_eq_drop drop32768_eq xs

private theorem iterDrop_eq {step : List (BitVec 8) → List (BitVec 8)} {k : Nat}
    (hstep : ∀ ys : List (BitVec 8), step ys = ys.drop k) :
    ∀ (q : Nat) (xs : List (BitVec 8)), iterDrop step q xs = xs.drop (q * k)
  | 0, xs => by simp [iterDrop]
  | q + 1, xs => by
    unfold iterDrop
    rw [hstep xs]
    cases hd : xs.drop k with
    | nil =>
      have h : (xs.drop k).drop (q * k) = [] := by simp [hd]
      rw [List.drop_drop, show k + q * k = (q + 1) * k by rw [Nat.succ_mul, Nat.add_comm]] at h
      exact h.symm
    | cons h t =>
      dsimp only
      rw [iterDrop_eq hstep q (h :: t), ← hd, List.drop_drop]
      congr 1
      rw [Nat.succ_mul, Nat.add_comm]

private theorem dropSmall_eq : ∀ (r : Nat) (xs : List (BitVec 8)),
    dropSmall r xs = xs.drop r
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | r + 1, _ :: t => dropSmall_eq r t

theorem dropBytes_eq_drop (n : Nat) (xs : List (BitVec 8)) :
    dropBytes n xs = xs.drop n := by
  simp only [dropBytes, iterDrop_eq drop65536_eq, iterDrop_eq drop4096_eq,
    iterDrop_eq drop256_eq, iterDrop_eq drop32_eq_drop, dropSmall_eq, List.drop_drop]
  congr 1; omega

/-- Build a leaf `ByteTree` over `r < 8` leading bytes of `xs`. -/
@[expose] def takeSmallChunk : Nat → List (BitVec 8) → ByteTree
  | 0, _ => .empty
  | 1, b0 :: _ => .chunk 1 [b0]
  | 2, b0 :: b1 :: _ => .chunk 2 [b0, b1]
  | 3, b0 :: b1 :: b2 :: _ => .chunk 3 [b0, b1, b2]
  | 4, b0 :: b1 :: b2 :: b3 :: _ => .chunk 4 [b0, b1, b2, b3]
  | 5, b0 :: b1 :: b2 :: b3 :: b4 :: _ => .chunk 5 [b0, b1, b2, b3, b4]
  | 6, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: _ => .chunk 6 [b0, b1, b2, b3, b4, b5]
  | 7, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: _ => .chunk 7 [b0, b1, b2, b3, b4, b5, b6]
  | _, _ => .empty

/-- Peel one unboxed 8-byte `Chunk8` leaf and return the remaining tail of `xs`. -/
@[expose] def takeOct : List (BitVec 8) → ByteTree × List (BitVec 8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (.oct ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, rest)
  | _ => (.empty, [])

/-- Linear fallback building `q` consecutive `Chunk8` leaves when balanced fuel is exhausted. -/
@[expose] def takeChunksLinear : Nat → List (BitVec 8) → ByteTree × List (BitVec 8)
  | 0, xs => (.empty, xs)
  | 1, xs => takeOct xs
  | q + 2, xs =>
    Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
      (takeOct xs) fun l xs1 =>
      Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
        (takeChunksLinear (q + 1) xs1) fun r xs2 =>
        (.node 8 l r, xs2)

/-- Build a balanced `ByteTree` over `q` 8-byte chunks (`q * 8` bytes), returning `(tree, rest)`. -/
@[expose] def takeChunks : Nat → Nat → List (BitVec 8) → ByteTree × List (BitVec 8)
  | _, 0, xs => (.empty, xs)
  | _, 1, xs => takeOct xs
  | 0, q + 2, xs => takeChunksLinear (q + 2) xs
  | fuel + 1, q + 2, xs =>
    let qTot := q + 2
    let qL := qTot / 2
    let qR := qTot - qL
    Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
      (takeChunks fuel qL xs) fun l xs1 =>
      Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
        (takeChunks fuel qR xs1) fun r xs2 =>
        (.node (qL * 8) l r, xs2)

/-- Build a balanced `ByteTree` for one 1 KiB block (`128` `Chunk8` leaves). Kept non-inlined so
    outer 1 KiB block trees leave individual blocks unforced until accessed. -/
@[expose] def take1024 (xs : List (BitVec 8)) : ByteTree :=
  (takeChunks 7 128 xs).1

/-- Linear fallback building `b` consecutive lazy 1 KiB blocks when balanced fuel is exhausted. -/
@[expose] def takeBlocks1024Linear :
    Nat → List (BitVec 8) → ByteTree × List (BitVec 8)
  | 0, xs => (.empty, xs)
  | 1, xs => (take1024 xs, drop1024 xs)
  | b + 2, xs =>
    forceList (drop1024 xs) fun xs1 =>
      Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
        (takeBlocks1024Linear (b + 1) xs1) fun r xs2 =>
        (.node 1024 (take1024 xs) r, xs2)

/-- Build a balanced `ByteTree` over `b * 1024` bytes lazily at 1 KiB granularity:
    the outer tree advances `xs` via `drop1024` (forcing each block-boundary tail once
    via `forceList`) and leaves each 1 KiB `take1024 xs` subtree unforced until `ByteTree.get?`
    or `ByteTree.get4?` descends into that block. -/
@[expose] def takeBlocks1024 :
    Nat → Nat → List (BitVec 8) → ByteTree × List (BitVec 8)
  | _, 0, xs => (.empty, xs)
  | _, 1, xs => (take1024 xs, drop1024 xs)
  | 0, b + 2, xs => takeBlocks1024Linear (b + 2) xs
  | fuel + 1, b + 2, xs =>
    let bTot := b + 2
    let bL := bTot / 2
    let bR := bTot - bL
    Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
      (takeBlocks1024 fuel bL xs) fun l xs1 =>
      forceList xs1 fun xs1' =>
        Prod.casesOn (motive := fun _ => ByteTree × List (BitVec 8))
          (takeBlocks1024 fuel bR xs1') fun r xs2 =>
          (.node (bL * 1024) l r, xs2)

/-- Build a balanced `ByteTree` over `n < 1024` leading bytes of `xs`. -/
@[expose] def takeSmallBytesTree (n : Nat) (xs : List (BitVec 8)) : ByteTree :=
  let q := n / 8
  let r := n % 8
  cond (q == 0)
    (takeSmallChunk r xs)
    (cond (r == 0)
      (takeChunks 7 q xs).1
      (Prod.casesOn (motive := fun _ => ByteTree) (takeChunks 7 q xs) fun t rest =>
        .node (q * 8) t (takeSmallChunk r rest)))

/-- Build a lazy 1 KiB-block balanced `ByteTree` over `n` leading bytes of `xs` without flattening
    `xs.take n` into a list (balanced up to `1 GiB` with unconditional linear fallback beyond). -/
@[expose] def takeBytesTree (n : Nat) (xs : List (BitVec 8)) : ByteTree :=
  let b := n / 1024
  let rem := n % 1024
  cond (b == 0)
    (takeSmallBytesTree rem xs)
    (cond (rem == 0)
      (takeBlocks1024 20 b xs).1
      (Prod.casesOn (motive := fun _ => ByteTree) (takeBlocks1024 20 b xs) fun t rest =>
        forceList rest fun rest' =>
          .node (b * 1024) t (takeSmallBytesTree rem rest')))

/-- Force the spine of a `List FastRegion` and each region's root `ByteTree` constructor to WHNF
    (materializing the outer 1 KiB block skeleton once while leaving individual 1 KiB leaves
    unforced) before invoking `k`. -/
@[expose] def forceFastRegions {α : Type} : List FastRegion → (List FastRegion → α) → α
  | [], k => k []
  | r :: rs, k =>
    ByteTree.casesOn (motive := fun _ => α) r.tree
      (forceFastRegions rs fun rs' => k ({ r with tree := .empty } :: rs'))
      (fun c => forceFastRegions rs fun rs' => k ({ r with tree := .oct c } :: rs'))
      (fun l bs => forceFastRegions rs fun rs' => k ({ r with tree := .chunk l bs } :: rs'))
      (fun ll lt rt => forceFastRegions rs fun rs' => k ({ r with tree := .node ll lt rt } :: rs'))

@[simp] theorem forceFastRegions_eq {α : Type} (rs : List FastRegion) (k : List FastRegion → α) :
    forceFastRegions rs k = k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨st, len, perm, na, tree⟩
    cases tree <;> simp [forceFastRegions, ih]

/-! ## 2. Unconditional `ByteTree.Matches` Soundness Proofs -/

private theorem takeSmallChunk_matches {r : Nat} {xs : List (BitVec 8)}
    (hr : r < 8) (hle : r ≤ xs.length) :
    (takeSmallChunk r xs).Matches (xs.take r) := by
  match r with
  | 0 => simp [takeSmallChunk, ByteTree.matches_empty]
  | 1 =>
    rcases xs with _ | ⟨b0, _⟩
    · simp at hle
    · exact ByteTree.matches_chunk [b0]
  | 2 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _⟩⟩
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1]
  | 3 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _⟩⟩⟩
    · simp at hle
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1, b2]
  | 4 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _⟩⟩⟩⟩
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1, b2, b3]
  | 5 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _⟩⟩⟩⟩⟩
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1, b2, b3, b4]
  | 6 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _⟩⟩⟩⟩⟩⟩
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1, b2, b3, b4, b5]
  | 7 =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _⟩⟩⟩⟩⟩⟩⟩
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · simp at hle
    · exact ByteTree.matches_chunk [b0, b1, b2, b3, b4, b5, b6]
  | _ + 8 => omega

private theorem takeOct_matches {xs : List (BitVec 8)} (hle : 8 ≤ xs.length) :
    (takeOct xs).1.Matches (xs.take 8) ∧ (takeOct xs).2 = xs.drop 8 := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · simp at hle
  · exact ⟨ByteTree.matches_oct ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, rfl⟩

private theorem take_add_drop {α : Type} (xs : List α) (a b : Nat) :
    xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a' => simp [Nat.succ_add, ih]

private theorem takeChunksLinear_matches :
    ∀ (q : Nat) (xs : List (BitVec 8)),
      q * 8 ≤ xs.length →
      (takeChunksLinear q xs).1.Matches (xs.take (q * 8)) ∧
      (takeChunksLinear q xs).2 = xs.drop (q * 8)
  | 0, xs, _ => by simp [takeChunksLinear, ByteTree.matches_empty]
  | 1, xs, hlen => by simpa [takeChunksLinear] using takeOct_matches hlen
  | q + 2, xs, hlen => by
    have h8 : 8 ≤ xs.length := by omega
    have hL := takeOct_matches h8
    have hlenR : (q + 1) * 8 ≤ (takeOct xs).2.length := by
      rw [hL.2, List.length_drop]; omega
    have hR := takeChunksLinear_matches (q + 1) (takeOct xs).2 hlenR
    simp only [takeChunksLinear]
    cases hOct : takeOct xs with | mk l xs1 =>
    cases hRec : takeChunksLinear (q + 1) xs1 with | mk r xs2 =>
    rw [hOct] at hL hR; dsimp only at hL hR
    rw [hRec] at hR; dsimp only at hR
    refine ⟨?_, ?_⟩
    · have hlen_take : (xs.take 8).length = 8 := by rw [List.length_take]; omega
      have hnode := ByteTree.matches_node hL.1 hR.1
      rw [hlen_take, hL.2, take_add_drop, show 8 + (q + 1) * 8 = (q + 2) * 8 by omega] at hnode
      exact hnode
    · rw [hR.2, hL.2, List.drop_drop, show 8 + (q + 1) * 8 = (q + 2) * 8 by omega]

private theorem takeChunks_matches :
    ∀ (fuel q : Nat) (xs : List (BitVec 8)),
      q * 8 ≤ xs.length →
      (takeChunks fuel q xs).1.Matches (xs.take (q * 8)) ∧
      (takeChunks fuel q xs).2 = xs.drop (q * 8)
  | fuel, 0, xs, _ => by cases fuel <;> simp [takeChunks, ByteTree.matches_empty]
  | fuel, 1, xs, hlen => by cases fuel <;> simpa [takeChunks] using takeOct_matches hlen
  | 0, q + 2, xs, hlen => takeChunksLinear_matches (q + 2) xs hlen
  | fuel + 1, q + 2, xs, hlen => by
    let qL := (q + 2) / 2
    let qR := (q + 2) - qL
    have hlenL : qL * 8 ≤ xs.length := by omega
    have ihL := takeChunks_matches fuel qL xs hlenL
    have hlenR : qR * 8 ≤ (takeChunks fuel qL xs).2.length := by
      rw [ihL.2, List.length_drop]; omega
    have ihR := takeChunks_matches fuel qR (takeChunks fuel qL xs).2 hlenR
    simp only [takeChunks]
    cases hL : takeChunks fuel qL xs with | mk l xs1 =>
    cases hR : takeChunks fuel qR xs1 with | mk r xs2 =>
    rw [hL] at ihL ihR; dsimp only at ihL ihR
    rw [hR] at ihR; dsimp only at ihR
    refine ⟨?_, ?_⟩
    · have hlen_take : (xs.take (qL * 8)).length = qL * 8 := by rw [List.length_take]; omega
      have hnode := ByteTree.matches_node ihL.1 ihR.1
      rw [hlen_take, ihL.2, take_add_drop, show qL * 8 + qR * 8 = (q + 2) * 8 by omega] at hnode
      exact hnode
    · rw [ihR.2, ihL.2, List.drop_drop, show qL * 8 + qR * 8 = (q + 2) * 8 by omega]

private theorem take1024_matches {xs : List (BitVec 8)} (hle : 1024 ≤ xs.length) :
    (take1024 xs).Matches (xs.take 1024) :=
  (takeChunks_matches 7 128 xs (by omega)).1

private theorem takeBlocks1024Linear_matches :
    ∀ (b : Nat) (xs : List (BitVec 8)),
      b * 1024 ≤ xs.length →
      (takeBlocks1024Linear b xs).1.Matches (xs.take (b * 1024)) ∧
      (takeBlocks1024Linear b xs).2 = xs.drop (b * 1024)
  | 0, xs, _ => by simp [takeBlocks1024Linear, ByteTree.matches_empty]
  | 1, xs, hlen =>
    ⟨by simpa [takeBlocks1024Linear] using take1024_matches (xs := xs) (by omega),
     by simp [takeBlocks1024Linear, drop1024_eq]⟩
  | b + 2, xs, hlen => by
    have hsum : 1024 + (b + 1) * 1024 = (b + 2) * 1024 := by omega
    have h1024 : 1024 ≤ xs.length := Nat.le_trans (by omega) hlen
    have hlenR : (b + 1) * 1024 ≤ (drop1024 xs).length := by
      rw [drop1024_eq, List.length_drop]
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm, hsum]; exact hlen)
    have hL := take1024_matches (xs := xs) h1024
    have ihR := takeBlocks1024Linear_matches (b + 1) (drop1024 xs) hlenR
    simp only [takeBlocks1024Linear, forceList_eq]
    cases hRec : takeBlocks1024Linear (b + 1) (drop1024 xs) with | mk r xs2 =>
    rw [hRec] at ihR; dsimp only at ihR
    rw [drop1024_eq] at ihR
    refine ⟨?_, ?_⟩
    · have hlen_take : (xs.take 1024).length = 1024 := by rw [List.length_take]; omega
      have hnode := ByteTree.matches_node hL ihR.1
      rw [hlen_take, take_add_drop, hsum] at hnode
      exact hnode
    · rw [ihR.2, List.drop_drop, hsum]

private theorem takeBlocks1024_matches :
    ∀ (fuel b : Nat) (xs : List (BitVec 8)),
      b * 1024 ≤ xs.length →
      (takeBlocks1024 fuel b xs).1.Matches (xs.take (b * 1024)) ∧
      (takeBlocks1024 fuel b xs).2 = xs.drop (b * 1024)
  | fuel, 0, xs, _ => by cases fuel <;> simp [takeBlocks1024, ByteTree.matches_empty]
  | fuel, 1, xs, hlen => by
    have hc := take1024_matches (xs := xs) (by omega)
    cases fuel with
    | zero => exact ⟨by simpa [takeBlocks1024] using hc, by simp [takeBlocks1024, drop1024_eq]⟩
    | succ _ => exact ⟨by simpa [takeBlocks1024] using hc, by simp [takeBlocks1024, drop1024_eq]⟩
  | 0, b + 2, xs, hlen => takeBlocks1024Linear_matches (b + 2) xs hlen
  | fuel + 1, b + 2, xs, hlen => by
    let bL := (b + 2) / 2
    let bR := (b + 2) - bL
    have hlenL : bL * 1024 ≤ xs.length :=
      Nat.le_trans (Nat.mul_le_mul_right 1024 (Nat.div_le_self _ _)) hlen
    have ihL := takeBlocks1024_matches fuel bL xs hlenL
    have hsum : bL * 1024 + bR * 1024 = (b + 2) * 1024 := by
      rw [← Nat.add_mul]; congr 1; omega
    have hlenR : bR * 1024 ≤ (takeBlocks1024 fuel bL xs).2.length := by
      rw [ihL.2, List.length_drop]
      have hlen' := hlen
      rw [← hsum] at hlen'
      exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hlen')
    have ihR := takeBlocks1024_matches fuel bR (takeBlocks1024 fuel bL xs).2 hlenR
    simp only [takeBlocks1024]
    cases hL : takeBlocks1024 fuel bL xs with | mk l xs1 =>
    simp only [forceList_eq]
    cases hR : takeBlocks1024 fuel bR xs1 with | mk r xs2 =>
    rw [hL] at ihL ihR; dsimp only at ihL ihR
    rw [hR] at ihR; dsimp only at ihR
    refine ⟨?_, ?_⟩
    · have hlen_take : (xs.take (bL * 1024)).length = bL * 1024 := by rw [List.length_take]; omega
      have hnode := ByteTree.matches_node ihL.1 ihR.1
      rw [hlen_take, ihL.2, take_add_drop, hsum] at hnode
      exact hnode
    · rw [ihR.2, ihL.2, List.drop_drop, hsum]

private theorem takeSmallBytesTree_matches {n : Nat} {xs : List (BitVec 8)}
    (hlt : n < 1024) (hle : n ≤ xs.length) :
    (takeSmallBytesTree n xs).Matches (xs.take n) := by
  unfold takeSmallBytesTree
  dsimp only
  have hmod : n % 8 < 8 := Nat.mod_lt _ (by omega)
  have hdiv : (n / 8) * 8 + n % 8 = n := by omega
  by_cases hq0 : n / 8 = 0
  · have hn_eq : n = n % 8 := by omega
    simp only [hq0, beq_self_eq_true, Bool.cond_true]
    rw [← hn_eq]
    exact takeSmallChunk_matches (by omega) hle
  · have hqf : (n / 8 == 0) = false := beq_false_of_ne hq0
    simp only [hqf, Bool.cond_false]
    have hchunks := takeChunks_matches 7 (n / 8) xs (by omega)
    by_cases hr0 : n % 8 = 0
    · have hn_eq : (n / 8) * 8 = n := by omega
      simp only [hr0, beq_self_eq_true, Bool.cond_true]
      rw [hn_eq] at hchunks; exact hchunks.1
    · have hrf : (n % 8 == 0) = false := beq_false_of_ne hr0
      simp only [hrf, Bool.cond_false]
      cases htc : takeChunks 7 (n / 8) xs with | mk t rest =>
      rw [htc] at hchunks; dsimp only at hchunks
      have hrest_len : n % 8 ≤ rest.length := by rw [hchunks.2, List.length_drop]; omega
      have hnode := ByteTree.matches_node hchunks.1 (takeSmallChunk_matches hmod hrest_len)
      have htake_len : (xs.take ((n / 8) * 8)).length = (n / 8) * 8 := by rw [List.length_take]; omega
      rw [htake_len, hchunks.2, take_add_drop, hdiv] at hnode
      simpa [hchunks.2] using hnode

/-- Unconditional correctness of `takeBytesTree` for any byte count `n ≤ xs.length`. -/
theorem takeBytesTree_matches {n : Nat} {xs : List (BitVec 8)}
    (hle : n ≤ xs.length) :
    (takeBytesTree n xs).Matches (xs.take n) := by
  unfold takeBytesTree
  dsimp only
  have hmod : n % 1024 < 1024 := Nat.mod_lt _ (by omega)
  have hdiv : (n / 1024) * 1024 + n % 1024 = n := by omega
  by_cases hb0 : n / 1024 = 0
  · have hn_eq : n = n % 1024 := by omega
    simp only [hb0, beq_self_eq_true, Bool.cond_true]
    rw [← hn_eq]
    exact takeSmallBytesTree_matches (by omega) hle
  · have hbf : (n / 1024 == 0) = false := beq_false_of_ne hb0
    simp only [hbf, Bool.cond_false]
    have hle_blk : (n / 1024) * 1024 ≤ xs.length := by
      have h1 : 1024 * (n / 1024) ≤ n := Nat.mul_div_le n 1024
      rw [Nat.mul_comm] at h1
      exact Nat.le_trans h1 hle
    have hblks := takeBlocks1024_matches 20 (n / 1024) xs hle_blk
    by_cases hr0 : n % 1024 = 0
    · have hn_eq : (n / 1024) * 1024 = n := by
        have h1 := Nat.div_add_mod n 1024
        rw [hr0, Nat.add_zero, Nat.mul_comm] at h1
        exact h1
      simp only [hr0, beq_self_eq_true, Bool.cond_true]
      rw [hn_eq] at hblks; exact hblks.1
    · have hrf : (n % 1024 == 0) = false := beq_false_of_ne hr0
      simp only [hrf, Bool.cond_false]
      cases htc : takeBlocks1024 20 (n / 1024) xs with | mk t rest =>
      simp only [forceList_eq]
      rw [htc] at hblks; dsimp only at hblks
      have hrest_len : n % 1024 ≤ rest.length := by rw [hblks.2, List.length_drop]; omega
      have hnode := ByteTree.matches_node hblks.1 (takeSmallBytesTree_matches hmod hrest_len)
      have htake_len : (xs.take ((n / 1024) * 1024)).length = (n / 1024) * 1024 := by
        rw [List.length_take]; omega
      rw [htake_len, hblks.2, take_add_drop, hdiv] at hnode
      rw [← hblks.2] at hnode
      exact hnode

/-! ## 3. `FastRegion.lookup` & `Snapshot.loadCellAt` Structural Lemmas -/

theorem FastRegion.lookup_append (xs ys : List FastRegion) (a : BitVec 64) :
    FastRegion.lookup (xs ++ ys) a =
      match FastRegion.lookup xs a with
      | some c => some c
      | none => FastRegion.lookup ys a := by
  induction xs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.cons_append, FastRegion.lookup]
    by_cases hi : (a - r.start).toNat < r.len
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      exact ih

theorem Snapshot.loadCellAt_append (xs ys : List Snapshot.Region) (a : BitVec 64) :
    Snapshot.loadCellAt (xs ++ ys) a =
      match Snapshot.loadCellAt xs a with
      | some c => some c
      | none => Snapshot.loadCellAt ys a := by
  induction xs with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.cons_append, Snapshot.loadCellAt, List.findSome?_cons]
    split
    · rfl
    · simpa [Snapshot.loadCellAt] using ih

/-- Soundness of `FastRegion.ofFileAndBss` against `Snapshot.loadCellAt` for a single file-plus-`.bss`
    region. -/
theorem FastRegion.lookup_ofFileAndBss_eq_loadCellAt (start : BitVec 64) (totalLen : Nat)
    (perm : Perm) (nonAnonLen : Nat) (fileBytes : List (BitVec 8))
    (hle : fileBytes.length ≤ totalLen) (a : BitVec 64) :
    FastRegion.lookup [FastRegion.ofFileAndBss start totalLen perm nonAnonLen fileBytes] a =
      Snapshot.loadCellAt
        [{ start := start
           perm := perm
           bytes := fileBytes ++ List.replicate (totalLen - fileBytes.length) 0#8
           nonAnonLen := nonAnonLen }] a := by
  have hm := FastRegion.ofFileAndBss_tree_matches (start := start) (totalLen := totalLen)
    (perm := perm) (nonAnonLen := nonAnonLen) hle
  have hlen : (fileBytes ++ List.replicate (totalLen - fileBytes.length) 0#8).length = totalLen := by
    rw [List.length_append, List.length_replicate]; omega
  simp only [FastRegion.lookup, Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil]
  change (if (a - start).toNat < totalLen then
      some (some (perm, ({ lazyFree := false, anon := !((a - start).toNat < nonAnonLen) } : LinuxVmMeta)),
        optByteZero ((FastRegion.ofFileAndBss start totalLen perm nonAnonLen fileBytes).tree.get?
          (a - start).toNat))
    else none) = _
  by_cases hi : (a - start).toNat < totalLen
  · have hi' : (a - start).toNat <
        (fileBytes ++ List.replicate (totalLen - fileBytes.length) 0#8).length := by omega
    have hg := hm.2 (a - start).toNat
    rw [List.getElem?_eq_getElem hi'] at hg
    simp only [hi, hi', ↓reduceIte, ↓reduceDIte, hg, optByteZero]
    congr 2; split <;> simp_all
  · have hi' : ¬ ((a - start).toNat <
        (fileBytes ++ List.replicate (totalLen - fileBytes.length) 0#8).length) := by omega
    simp only [hi, hi', ↓reduceIte, ↓reduceDIte]

end ProofLib.Core.FastExec

/-! ## 4. `FastElfCore.FastSegDesc` & `FastElfCore.FastElfDesc` Lazy Region Bridges -/

namespace FastElfCore

open AsmCore AsmCore.Process ProofLib.Core.FastExec

/-- Build a lazy 1 KiB-block `ProofLib.Core.FastExec.ByteTree` for `PT_LOAD` descriptor `d` over
    `elfBytes`, using DAG-shared `ByteTree.zeroTree` for `.bss` padding without flattening either
    file bytes or zero padding into lists. -/
@[expose] def FastSegDesc.toByteTree (d : FastSegDesc)
    (elfBytes : List (BitVec 8)) : ProofLib.Core.FastExec.ByteTree :=
  cond (d.fileLen == 0)
    (ProofLib.Core.FastExec.ByteTree.zeroTree d.padLen)
    (forceList (dropBytes d.fileStart elfBytes) fun src =>
      let ft := takeBytesTree d.fileLen src
      cond (d.padLen == 0) ft
        (.node d.fileLen ft (ProofLib.Core.FastExec.ByteTree.zeroTree d.padLen)))

/-- Convert `PT_LOAD` descriptor `d` over `elfBytes` into a lazy `FastRegion`. -/
@[expose] def FastSegDesc.toFastRegion (d : FastSegDesc)
    (elfBytes : List (BitVec 8)) : FastRegion :=
  { start      := d.start
    len        := d.regionSize
    perm       := d.perm
    nonAnonLen := d.nonAnonLen
    tree       := d.toByteTree elfBytes }

/-- Convert all `PT_LOAD` segment descriptors in `desc` into lazy `FastRegion`s over `elfBytes`. -/
@[expose] def FastElfDesc.toFastRegions (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) : List FastRegion :=
  desc.segments.map (FastSegDesc.toFastRegion · elfBytes)

/-- Initial program break (`mm->start_brk`), matching `ElfImage.brkStart`. -/
@[expose, inline] def FastElfDesc.initialBrk (desc : FastElfDesc) : BitVec 64 :=
  desc.brkStart

/-- Program header entry count (`e_phnum`), matching `ElfImage.phnum`. -/
@[expose, inline] def FastElfDesc.ePhnum (desc : FastElfDesc) : Nat :=
  desc.phnum

/-- Lightweight `ElfImage` shell sharing `entry`, `phdrVaddr`, `phent`, `phnum`, and `brkStart`
    with `desc` while leaving `segments := []` and `symbols := []`. -/
@[expose] def FastElfDesc.shellImg (desc : FastElfDesc) : ElfImage :=
  { entry     := desc.entry
    phdrVaddr := desc.phdrVaddr
    phent     := desc.phent
    phnum     := desc.phnum
    segments  := []
    brkStart  := desc.brkStart
    symbols   := [] }

@[simp] theorem FastElfDesc.initialBrk_eq_brkStart (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) :
    desc.initialBrk = (desc.toElfImage elfBytes).brkStart := rfl

@[simp] theorem FastElfDesc.ePhnum_eq_phnum (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) :
    desc.ePhnum = (desc.toElfImage elfBytes).phnum := rfl

@[simp] theorem FastElfDesc.entry_eq (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) :
    desc.entry = (desc.toElfImage elfBytes).entry := rfl

@[simp] theorem FastElfDesc.phdrVaddr_eq (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) :
    desc.phdrVaddr = (desc.toElfImage elfBytes).phdrVaddr := rfl

/-- Transparent scalar bounds invariant guaranteeing that `d`'s file slice fits inside an ELF
    binary of length `fileSize` and `d.fileLen + d.padLen = d.regionSize`. -/
@[expose] def FastSegDesc.BoundsOk (fileSize : Nat) (d : FastSegDesc) : Prop :=
  d.fileStart + d.fileLen ≤ fileSize ∧ d.fileLen + d.padLen = d.regionSize

theorem FastSegDesc.toBytes_length_of_boundsOk {elfBytes : List (BitVec 8)} {d : FastSegDesc}
    (hv : d.BoundsOk elfBytes.length) :
    (d.toBytes elfBytes).length = d.regionSize := by
  rcases hv with ⟨hfile, hsum⟩
  rw [FastSegDesc.toBytes_eq_append, List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  omega

private theorem insertSegDescSorted_boundsOk {fileSize : Nat} {d : FastSegDesc}
    (hd : d.BoundsOk fileSize) :
    ∀ {ds : List FastSegDesc},
      (∀ x ∈ ds, x.BoundsOk fileSize) →
      ∀ r ∈ insertSegDescSorted d ds, r.BoundsOk fileSize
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
      · exact insertSegDescSorted_boundsOk hd (fun x hx => hds x (List.mem_cons_of_mem _ hx)) r hmem

private theorem fastParseProgramHeaderFor_boundsOk (cfg : ElfArchConfig) {ph : List (BitVec 8)}
    {fileSize ePhoff ePhBytes : Nat}
    {accSegs accSegs' : List FastSegDesc} {accPhdr phdr' : BitVec 64} {accMax max' : Nat}
    (hacc : ∀ d ∈ accSegs, d.BoundsOk fileSize)
    (h : fastParseProgramHeaderFor cfg fileSize ph ePhoff ePhBytes accSegs accPhdr accMax =
      some (accSegs', phdr', max')) :
    ∀ d ∈ accSegs', d.BoundsOk fileSize := by
  unfold fastParseProgramHeaderFor at h
  simp only [withNat_eq] at h
  generalize listReadU32LE ph 0 = pType at h
  generalize listReadU32LE ph 4 = pFlags at h
  generalize listReadU64LE ph 8 = pOffset at h
  generalize listReadU64LE ph 16 = pVaddr at h
  generalize listReadU64LE ph 32 = pFilesz at h
  generalize listReadU64LE ph 40 = pMemsz at h
  by_cases ht0 : (pType == 0) = true
  · simp only [ht0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩; exact hacc
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht2 : (pType == 2) = true
    · simp only [ht2, ↓reduceIte] at h; nomatch h
    · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht3 : (pType == 3) = true
      · simp only [ht3, ↓reduceIte] at h; nomatch h
      · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht6 : (pType == 6) = true
        · simp only [ht6, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _, _⟩; exact hacc
        · simp only [ht6, Bool.false_eq_true, ↓reduceIte] at h
          by_cases htStack : (pType == 0x6474e551) = true
          · simp only [htStack, ↓reduceIte] at h
            by_cases hpf : ((pFlags &&& 1) != 0) = true
            · simp only [hpf, ↓reduceIte] at h; nomatch h
            · simp only [hpf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩; exact hacc
          · simp only [htStack, Bool.false_eq_true, ↓reduceIte] at h
            by_cases htOther : (pType == 4 || pType == 7 || pType == 0x6474e550 ||
                pType == 0x6474e552 || pType == 0x6474e553 ||
                (cfg.acceptArmExidx && pType == 0x70000002)) = true
            · simp only [htOther, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _, _⟩; exact hacc
            · simp only [htOther, Bool.false_eq_true, ↓reduceIte] at h
              by_cases ht1 : (pType == 1) = true
              · simp only [ht1, ↓reduceIte] at h
                by_cases hmz0 : (pMemsz == 0) = true
                · simp only [hmz0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _, _⟩; exact hacc
                · simp only [hmz0, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hc1 : pOffset + pFilesz > fileSize
                  · simp only [hc1, ↓reduceIte] at h; nomatch h
                  · simp only [hc1, ↓reduceIte] at h
                    by_cases hc2 : pFilesz > pMemsz
                    · simp only [hc2, ↓reduceIte] at h; nomatch h
                    · simp only [hc2, ↓reduceIte] at h
                      by_cases hc3 : pVaddr < Obj.pageSize
                      · simp only [hc3, ↓reduceIte] at h; nomatch h
                      · simp only [hc3, ↓reduceIte] at h
                        by_cases hc4 : (pVaddr % Obj.pageSize != pOffset % Obj.pageSize) = true
                        · simp only [hc4, ↓reduceIte] at h; nomatch h
                        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases hc5 : (((pFlags &&& 2) != 0) && ((pFlags &&& 1) != 0)) = true
                          · simp only [hc5, ↓reduceIte] at h; nomatch h
                          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases hc6 : (!(((pFlags &&& 4) != 0) || ((pFlags &&& 2) != 0) ||
                                ((pFlags &&& 1) != 0))) = true
                            · simp only [hc6, ↓reduceIte] at h; nomatch h
                            · simp only [hc6, Bool.false_eq_true, ↓reduceIte] at h
                              by_cases hc7 : (decide (pFilesz < pMemsz) && !((pFlags &&& 2) != 0)) = true
                              · simp only [hc7, ↓reduceIte] at h; nomatch h
                              · simp only [hc7, Bool.false_eq_true, ↓reduceIte] at h
                                generalize hps_def : AsmCore.Process.pageAlignDown pVaddr = pageStart at h
                                generalize hlead_def : pVaddr - pageStart = lead at h
                                generalize hpe_def : AsmCore.Process.pageAlignUp (pVaddr + pMemsz) = pageEnd at h
                                by_cases hc8 : pageEnd > cfg.vaLimit.toNat
                                · simp only [hc8, ↓reduceIte] at h; nomatch h
                                · simp only [hc8, ↓reduceIte,
                                    Option.some.injEq, Prod.mk.injEq] at h
                                  rcases h with ⟨hsegs, _, _⟩
                                  subst hsegs
                                  have hpage_sz : Obj.pageSize = 4096 := rfl
                                  have hcong : pVaddr % 4096 = pOffset % 4096 := by
                                    have hc4' : ¬(pVaddr % Obj.pageSize != pOffset % Obj.pageSize) = true := hc4
                                    rw [hpage_sz] at hc4'
                                    simp only [bne_iff_ne, ne_eq, Classical.not_not] at hc4'
                                    exact hc4'
                                  have hps_eq : pageStart = (pVaddr / 4096) * 4096 := by
                                    rw [← hps_def]; unfold AsmCore.Process.pageAlignDown; rw [hpage_sz]
                                  have hps_le : pageStart ≤ pVaddr := by omega
                                  have hpe_ge : pVaddr + pMemsz ≤ pageEnd := by
                                    rw [← hpe_def]; unfold AsmCore.Process.pageAlignUp; rw [hpage_sz]; omega
                                  have hlead_le : lead ≤ pOffset := by omega
                                  apply insertSegDescSorted_boundsOk _ hacc
                                  by_cases hfm : (pFilesz == pMemsz) = true
                                  · have hfm_eq : pFilesz = pMemsz := beq_iff_eq.mp hfm
                                    refine ⟨?_, ?_⟩
                                    · dsimp only [FastSegDesc.BoundsOk]
                                      simp only [hfm, ↓reduceIte, Nat.min_eq_min]; omega
                                    · dsimp only [FastSegDesc.BoundsOk]
                                      simp only [hfm, ↓reduceIte, Nat.min_eq_min]; omega
                                  · by_cases hfp : pFilesz > 0
                                    · refine ⟨?_, ?_⟩
                                      · dsimp only [FastSegDesc.BoundsOk]
                                        simp only [hfm, hfp, Bool.false_eq_true, ↓reduceIte]; omega
                                      · dsimp only [FastSegDesc.BoundsOk]
                                        simp only [hfm, hfp, Bool.false_eq_true, ↓reduceIte]; omega
                                    · refine ⟨?_, ?_⟩
                                      · dsimp only [FastSegDesc.BoundsOk]
                                        simp only [hfm, hfp, Bool.false_eq_true, ↓reduceIte]; omega
                                      · dsimp only [FastSegDesc.BoundsOk]
                                        simp only [hfm, hfp, Bool.false_eq_true, ↓reduceIte]; omega
              · simp [ht1] at h

private theorem fastParseProgramHeadersFor_boundsOk (cfg : ElfArchConfig)
    {fileSize ePhoff ePhBytes : Nat} :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (segs segs' : List FastSegDesc)
      (phdr phdr' : BitVec 64) (mx max' : Nat),
      (∀ d ∈ segs, d.BoundsOk fileSize) →
      fastParseProgramHeadersFor cfg fileSize ePhoff ePhBytes n phTable segs phdr mx =
        some (segs', phdr', max') →
      ∀ d ∈ segs', d.BoundsOk fileSize
  | 0, _, segs, segs', _, _, _, _, hacc, h => by
    simp only [fastParseProgramHeadersFor, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    exact hacc
  | n + 1, phTable, segs, segs', phdr, phdr', mx, max', hacc, h => by
    simp only [fastParseProgramHeadersFor] at h
    cases hstep : fastParseProgramHeaderFor cfg fileSize phTable ePhoff ePhBytes segs phdr mx with
    | none => simp [hstep] at h
    | some res =>
      rcases res with ⟨segs1, phdr1, mx1⟩
      simp only [hstep, withList_eq] at h
      have hacc1 := fastParseProgramHeaderFor_boundsOk cfg hacc hstep
      exact fastParseProgramHeadersFor_boundsOk cfg n (fastDropBytes 56 phTable) segs1 segs'
        phdr1 phdr' mx1 max' hacc1 h

/-- Every segment descriptor produced by `fastParseDescFor cfg elfBytes = some desc` satisfies
    `d.BoundsOk elfBytes.length`. -/
theorem FastElfDesc.boundsOk_of_fastParseDescFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (hp : fastParseDescFor cfg elfBytes = some desc) :
    ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length := by
  unfold fastParseDescFor at hp
  simp only [withNat_eq, withList_eq, fastLenAndDropBytes_eq] at hp
  by_cases hc1 : elfBytes.length < 64
  · simp [hc1] at hp
  · simp only [hc1, ↓reduceIte] at hp
    by_cases hc2 : (listGetByte elfBytes 0 != 0x7f || listGetByte elfBytes 1 != 0x45 ||
        listGetByte elfBytes 2 != 0x4c || listGetByte elfBytes 3 != 0x46) = true
    · simp [hc2] at hp
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hc3 : (listGetByte elfBytes 4 != 2) = true
      · simp [hc3] at hp
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hc4 : (listGetByte elfBytes 5 != 1) = true
        · simp [hc4] at hp
        · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hc5 : (listGetByte elfBytes 6 != 1) = true
          · simp [hc5] at hp
          · simp only [hc5, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hc6 : (listReadU16LE elfBytes 16 != 2) = true
            · simp [hc6] at hp
            · simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hp
              by_cases hc7 : (listReadU16LE elfBytes 18 != cfg.eMachine.toNat) = true
              · simp [hc7] at hp
              · simp only [hc7, Bool.false_eq_true, ↓reduceIte] at hp
                by_cases hc7b : (listReadU32LE elfBytes 20 != 1) = true
                · simp [hc7b] at hp
                simp only [hc7b, Bool.false_eq_true, ↓reduceIte] at hp
                by_cases hc8 : (listReadU16LE elfBytes 54 != 56) = true
                · simp [hc8] at hp
                · simp only [hc8, Bool.false_eq_true, ↓reduceIte] at hp
                  by_cases hc9 : (listReadU16LE elfBytes 56 == 0) = true
                  · simp [hc9] at hp
                  · simp only [hc9, Bool.false_eq_true, ↓reduceIte] at hp
                    by_cases hc9b : (listReadU16LE elfBytes 56 == 0xffff) = true
                    · simp [hc9b] at hp
                    simp only [hc9b, Bool.false_eq_true, ↓reduceIte] at hp
                    by_cases hc9c : (listReadU64LE elfBytes 32 == 0) = true
                    · simp [hc9c] at hp
                    simp only [hc9c, Bool.false_eq_true, ↓reduceIte] at hp
                    by_cases hc10 : listReadU64LE elfBytes 32 + listReadU16LE elfBytes 56 * 56 > elfBytes.length
                    · simp [hc10] at hp
                    · simp only [hc10, ↓reduceIte] at hp
                      cases hph : fastParseProgramHeadersFor cfg elfBytes.length
                          (listReadU64LE elfBytes 32) (listReadU16LE elfBytes 56 * 56)
                          (listReadU16LE elfBytes 56)
                          (fastDropBytes (listReadU64LE elfBytes 32) elfBytes) [] 0#64 0 with
                      | none => simp [hph] at hp
                      | some phRes =>
                        rcases phRes with ⟨segs, phdrVaddr, maxEnd⟩
                        simp only [hph] at hp
                        split at hp
                        · cases hp
                        · split at hp
                          · cases hp
                          · injection hp with hdesc
                            subst hdesc
                            exact fastParseProgramHeadersFor_boundsOk cfg
                              (listReadU16LE elfBytes 56)
                              (fastDropBytes (listReadU64LE elfBytes 32) elfBytes)
                              [] segs 0#64 phdrVaddr 0 maxEnd (fun _ h => nomatch h) hph

/-- Every segment descriptor in `desc.segments` satisfies `d.BoundsOk elfBytes.length` once
    `fastCheckElfDescFor cfg elfBytes desc = true`. -/
theorem FastElfDesc.boundsOk_of_fastCheckElfDescFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (hc : fastCheckElfDescFor cfg elfBytes desc = true) :
    ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length :=
  FastElfDesc.boundsOk_of_fastParseDescFor (fastCheckElfDescFor_sound hc)

theorem FastSegDesc.toByteTree_matches {d : FastSegDesc} {elfBytes : List (BitVec 8)}
    (hv : d.BoundsOk elfBytes.length) :
    (d.toByteTree elfBytes).Matches (d.toBytes elfBytes) := by
  rcases hv with ⟨hfile, hsum⟩
  unfold FastSegDesc.toByteTree FastSegDesc.toBytes
  by_cases hfl : d.fileLen = 0
  · simp only [hfl, beq_self_eq_true, Bool.cond_true, ↓reduceIte]
    exact ProofLib.Core.FastExec.ByteTree.zeroTree_matches d.padLen
  · have hflf : (d.fileLen == 0) = false := beq_false_of_ne hfl
    simp only [hflf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, forceList_eq,
      dropBytes_eq_drop]
    have htake := takeBytesTree_matches (n := d.fileLen) (xs := elfBytes.drop d.fileStart)
      (by rw [List.length_drop]; omega)
    by_cases hpad : d.padLen = 0
    · simp only [hpad, beq_self_eq_true, Bool.cond_true, ↓reduceIte]
      exact htake
    · have hpadf : (d.padLen == 0) = false := beq_false_of_ne hpad
      simp only [hpadf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      have hpadTree := ProofLib.Core.FastExec.ByteTree.zeroTree_matches d.padLen
      have htake_len : ((elfBytes.drop d.fileStart).take d.fileLen).length = d.fileLen := by
        rw [List.length_take, List.length_drop]; omega
      have hnode := ProofLib.Core.FastExec.ByteTree.matches_node htake hpadTree
      rwa [htake_len] at hnode

theorem FastSegDesc.toFastRegion_tree_isSome {d : FastSegDesc} {elfBytes : List (BitVec 8)}
    (hv : d.BoundsOk elfBytes.length) :
    ∀ i < (d.toFastRegion elfBytes).len, ((d.toFastRegion elfBytes).tree.get? i).isSome := by
  intro i hi
  have hm := FastSegDesc.toByteTree_matches hv
  have hg := hm.2 i
  have hlen : (d.toBytes elfBytes).length = d.regionSize := FastSegDesc.toBytes_length_of_boundsOk hv
  dsimp only [FastSegDesc.toFastRegion] at hi ⊢
  rw [hg, List.getElem?_eq_getElem (by omega)]
  rfl

theorem FastSegDesc.lookup_toFastRegion_eq_loadCellAt {elfBytes : List (BitVec 8)}
    (ds : List FastSegDesc)
    (hvalid : ∀ d ∈ ds, d.BoundsOk elfBytes.length)
    (a : BitVec 64) :
    FastRegion.lookup (ds.map (FastSegDesc.toFastRegion · elfBytes)) a =
      Snapshot.loadCellAt (ds.map (FastSegDesc.toRegion elfBytes)) a := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd_v := hvalid d (List.Mem.head _)
    have hm := FastSegDesc.toByteTree_matches hd_v
    have hlen : (d.toBytes elfBytes).length = d.regionSize := FastSegDesc.toBytes_length_of_boundsOk hd_v
    simp only [List.map_cons, FastRegion.lookup, FastSegDesc.toFastRegion, FastRegion.vmetaAt,
      FastSegDesc.toRegion, Snapshot.loadCellAt, List.findSome?_cons]
    by_cases hi : (a - d.start).toNat < d.regionSize
    · have hg := hm.2 (a - d.start).toNat
      have hi' : (a - d.start).toNat < (d.toBytes elfBytes).length := by omega
      rw [List.getElem?_eq_getElem hi'] at hg
      simp only [hi, hi', ↓reduceIte, ↓reduceDIte, hg, optByteZero]
      congr 2; split <;> simp_all
    · have hi' : ¬ ((a - d.start).toNat < (d.toBytes elfBytes).length) := by omega
      simp only [hi, hi', ↓reduceIte, ↓reduceDIte]
      exact ih (fun q hq => hvalid q (List.Mem.tail _ hq))

/-- Exact equivalence between lazy 1 KiB `FastSegDesc.toFastRegion` and eager
    `FastRegion.ofFileAndBss` on the same segment descriptor. -/
theorem FastSegDesc.toFastRegion_lookup_eq_ofFileAndBss {d : FastSegDesc}
    {elfBytes : List (BitVec 8)} (hv : d.BoundsOk elfBytes.length) (a : BitVec 64) :
    FastRegion.lookup [d.toFastRegion elfBytes] a =
      FastRegion.lookup
        [FastRegion.ofFileAndBss d.start d.regionSize d.perm d.nonAnonLen
          ((elfBytes.drop d.fileStart).take d.fileLen)] a := by
  have h1 := FastSegDesc.lookup_toFastRegion_eq_loadCellAt [d]
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hv) a
  simp only [List.map_cons, List.map_nil] at h1
  rw [h1]
  have htake_len : ((elfBytes.drop d.fileStart).take d.fileLen).length = d.fileLen := by
    rw [List.length_take, List.length_drop]; rcases hv with ⟨hfile, _⟩; omega
  have hle : ((elfBytes.drop d.fileStart).take d.fileLen).length ≤ d.regionSize := by
    rcases hv with ⟨_, hsum⟩; omega
  have hsub : d.regionSize - ((elfBytes.drop d.fileStart).take d.fileLen).length = d.padLen := by
    rcases hv with ⟨_, hsum⟩; omega
  rw [FastRegion.lookup_ofFileAndBss_eq_loadCellAt d.start d.regionSize d.perm d.nonAnonLen
    ((elfBytes.drop d.fileStart).take d.fileLen) hle a, hsub]
  simp only [FastSegDesc.toRegion, FastSegDesc.toBytes_eq_append]

theorem FastElfDesc.lookup_toFastRegions_eq_loadCellAt {desc : FastElfDesc}
    {elfBytes : List (BitVec 8)}
    (hvalid : ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length)
    (a : BitVec 64) :
    FastRegion.lookup (desc.toFastRegions elfBytes) a =
      Snapshot.loadCellAt (desc.toElfImage elfBytes).segments a :=
  FastSegDesc.lookup_toFastRegion_eq_loadCellAt desc.segments hvalid a

theorem FastElfDesc.lookup_toFastRegions_of_fastParseDescFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (hp : fastParseDescFor cfg elfBytes = some desc) (a : BitVec 64) :
    FastRegion.lookup (desc.toFastRegions elfBytes) a =
      Snapshot.loadCellAt (desc.toElfImage elfBytes).segments a :=
  desc.lookup_toFastRegions_eq_loadCellAt (FastElfDesc.boundsOk_of_fastParseDescFor hp) a

theorem FastElfDesc.lookup_toFastRegions_of_fastCheckElfDescFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (hc : fastCheckElfDescFor cfg elfBytes desc = true) (a : BitVec 64) :
    FastRegion.lookup (desc.toFastRegions elfBytes) a =
      Snapshot.loadCellAt (desc.toElfImage elfBytes).segments a :=
  desc.lookup_toFastRegions_of_fastParseDescFor (fastCheckElfDescFor_sound hc) a

theorem FastElfDesc.fields_eq_of_parseFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc} {img : ElfImage}
    (hc : fastCheckElfDescFor cfg elfBytes desc = true)
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img) :
    img.entry = desc.entry ∧
    img.phdrVaddr = desc.phdrVaddr ∧
    img.phent = desc.phent ∧
    img.phnum = desc.ePhnum ∧
    img.brkStart = desc.initialBrk ∧
    img.segments = desc.segments.map (FastSegDesc.toRegion elfBytes) := by
  obtain ⟨syms, hok⟩ := exists_parseFor_of_fastCheckDesc hc
  rw [hok] at hparse
  injection hparse with himg
  subst himg
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FastElfDesc.lookup_toFastRegions_eq_parseFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc} {img : ElfImage}
    (hc : fastCheckElfDescFor cfg elfBytes desc = true)
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (a : BitVec 64) :
    FastRegion.lookup (desc.toFastRegions elfBytes) a =
      Snapshot.loadCellAt img.segments a := by
  have hfields := desc.fields_eq_of_parseFor hc hparse
  rw [hfields.2.2.2.2.2]
  exact desc.lookup_toFastRegions_of_fastCheckElfDescFor hc a

theorem FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor {cfg : ElfArchConfig}
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (hc : fastCheckElfDescFor cfg elfBytes desc = true) :
    ∃ img : ElfImage,
      ElfImage.parseFor cfg elfBytes = .ok img ∧
      img.entry = desc.entry ∧
      img.phdrVaddr = desc.phdrVaddr ∧
      img.phent = desc.phent ∧
      img.phnum = desc.ePhnum ∧
      img.brkStart = desc.initialBrk ∧
      img.WellFormedFor cfg = true ∧
      (∀ a, FastRegion.lookup (desc.toFastRegions elfBytes) a =
        Snapshot.loadCellAt img.segments a) := by
  have hp := fastCheckElfDescFor_sound hc
  have hbounds := FastElfDesc.boundsOk_of_fastParseDescFor hp
  obtain ⟨_, hwf, syms, hok⟩ := fastParseDescFor_sound hp
  refine ⟨{ desc.toElfImage elfBytes with symbols := syms }, hok,
    rfl, rfl, rfl, rfl, rfl, hwf, ?_⟩
  intro a
  exact desc.lookup_toFastRegions_eq_loadCellAt hbounds a

end FastElfCore

/-! ## 5. Re-Exports, Initial Stack Shell, & Turnkey `initElfFastMem` -/

namespace ProofLib.Core.FastExec

open AsmCore AsmCore.Process

export FastElfCore (FastSegDesc FastElfDesc)

namespace FastSegDesc
export FastElfCore.FastSegDesc (
  mk start perm regionSize fileStart fileLen padLen nonAnonLen
  toBytes toRegion ValidFor BoundsOk toBytes_length toBytes_length_of_boundsOk toBytes_eq_append beq
  toByteTree toFastRegion
  toByteTree_matches toFastRegion_tree_isSome
  lookup_toFastRegion_eq_loadCellAt toFastRegion_lookup_eq_ofFileAndBss
)
end FastSegDesc

namespace FastElfDesc
export FastElfCore.FastElfDesc (
  mk entry phdrVaddr phent phnum segments brkStart toElfImage beq
  initialBrk ePhnum shellImg toFastRegions
  initialBrk_eq_brkStart ePhnum_eq_phnum entry_eq phdrVaddr_eq
  boundsOk_of_fastParseDescFor boundsOk_of_fastCheckElfDescFor
  lookup_toFastRegions_eq_loadCellAt
  lookup_toFastRegions_of_fastParseDescFor
  lookup_toFastRegions_of_fastCheckElfDescFor
  fields_eq_of_parseFor
  lookup_toFastRegions_eq_parseFor
  parseFor_and_lookup_of_fastCheckElfDescFor
)
end FastElfDesc

/-- `buildInitialStackFor` depends only on the scalar metadata of `desc` (never forcing segment
    bytes or symbols). -/
theorem buildInitialStackFor_desc (cfg : ElfArchConfig) (desc : FastElfDesc)
    (elfBytes : List (BitVec 8)) (syms : List (String × BitVec 64))
    (inputs : ProcessInputs) :
    buildInitialStackFor cfg desc.shellImg inputs =
      buildInitialStackFor cfg { desc.toElfImage elfBytes with symbols := syms } inputs :=
  rfl

/-- `fastWellFormedDescFor` agrees with `ElfImage.WellFormedFor` regardless of `symbols`. -/
theorem fastWellFormedDescFor_eq_with_symbols (cfg : ElfArchConfig)
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (syms : List (String × BitVec 64))
    (hv : ∀ d ∈ desc.segments, d.ValidFor elfBytes.length) :
    FastElfCore.fastWellFormedDescFor cfg desc =
      ({ desc.toElfImage elfBytes with symbols := syms }).WellFormedFor cfg :=
  FastElfCore.fastWellFormedDescFor_eq cfg hv

private theorem fastRegionAlignedValidDescFor_eq_of_boundsOk (cfg : ElfArchConfig)
    {elfBytes : List (BitVec 8)} {d : FastSegDesc} (hv : d.BoundsOk elfBytes.length) :
    FastElfCore.fastRegionAlignedValidDescFor cfg d =
      regionAlignedValidFor cfg (d.toRegion elfBytes) := by
  unfold FastElfCore.fastRegionAlignedValidDescFor regionAlignedValidFor FastSegDesc.toRegion
  dsimp only
  rw [FastSegDesc.toBytes_length_of_boundsOk hv]

private theorem fastRegionsDisjointDescFor_eq_of_boundsOk (cfg : ElfArchConfig)
    {elfBytes : List (BitVec 8)} :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.BoundsOk elfBytes.length) →
      FastElfCore.fastRegionsDisjointDescFor cfg ds =
        regionsDisjointAndAlignedFor cfg (ds.map (FastSegDesc.toRegion elfBytes))
  | [], _ => rfl
  | [d], hds => fastRegionAlignedValidDescFor_eq_of_boundsOk cfg (hds d List.mem_cons_self)
  | d1 :: d2 :: rest, hds => by
    have hd1 : d1.BoundsOk elfBytes.length := hds d1 List.mem_cons_self
    have htail : ∀ d ∈ d2 :: rest, d.BoundsOk elfBytes.length :=
      fun d hd => hds d (List.mem_cons_of_mem _ hd)
    simp only [FastElfCore.fastRegionsDisjointDescFor, List.map_cons, regionsDisjointAndAlignedFor,
      fastRegionAlignedValidDescFor_eq_of_boundsOk cfg hd1,
      FastSegDesc.toBytes_length_of_boundsOk hd1,
      fastRegionsDisjointDescFor_eq_of_boundsOk cfg htail, FastSegDesc.toRegion]

private theorem fastEntryAnyDescFor_eq_of_boundsOk (cfg : ElfArchConfig)
    {elfBytes : List (BitVec 8)} (entry : BitVec 64) :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.BoundsOk elfBytes.length) →
      (ds.any fun d =>
        d.perm.x && decide (d.start.toNat ≤ entry.toNat) &&
          decide (entry.toNat + cfg.entryMinBytes ≤ d.start.toNat + d.regionSize)) =
      ((ds.map (FastSegDesc.toRegion elfBytes)).any fun r =>
        r.perm.x && decide (r.start.toNat ≤ entry.toNat) &&
          decide (entry.toNat + cfg.entryMinBytes ≤ r.start.toNat + r.bytes.length))
  | [], _ => rfl
  | d :: ds, hds => by
    have hd : d.BoundsOk elfBytes.length := hds d List.mem_cons_self
    have htail : ∀ x ∈ ds, x.BoundsOk elfBytes.length :=
      fun x hx => hds x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.any_cons, FastSegDesc.toRegion,
      FastSegDesc.toBytes_length_of_boundsOk hd, fastEntryAnyDescFor_eq_of_boundsOk cfg entry htail]

private theorem fastAllBrkDesc_eq_of_boundsOk {elfBytes : List (BitVec 8)} (brkStart : BitVec 64) :
    ∀ {ds : List FastSegDesc},
      (∀ d ∈ ds, d.BoundsOk elfBytes.length) →
      (ds.all fun d => decide (d.start.toNat + d.regionSize ≤ brkStart.toNat)) =
        ((ds.map (FastSegDesc.toRegion elfBytes)).all fun r =>
          decide (r.start.toNat + r.bytes.length ≤ brkStart.toNat))
  | [], _ => rfl
  | d :: ds, hds => by
    have hd : d.BoundsOk elfBytes.length := hds d List.mem_cons_self
    have htail : ∀ x ∈ ds, x.BoundsOk elfBytes.length :=
      fun x hx => hds x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.all_cons, FastSegDesc.toRegion,
      FastSegDesc.toBytes_length_of_boundsOk hd, fastAllBrkDesc_eq_of_boundsOk brkStart htail]

/-- `fastWellFormedDescFor` agrees with `ElfImage.WellFormedFor` under transparent `BoundsOk`. -/
theorem fastWellFormedDescFor_eq_of_boundsOk (cfg : ElfArchConfig)
    {elfBytes : List (BitVec 8)} {desc : FastElfDesc}
    (syms : List (String × BitVec 64))
    (hv : ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length) :
    FastElfCore.fastWellFormedDescFor cfg desc =
      ({ desc.toElfImage elfBytes with symbols := syms }).WellFormedFor cfg := by
  unfold FastElfCore.fastWellFormedDescFor ElfImage.WellFormedFor FastElfDesc.toElfImage
    FastElfCore.fastEntryInExecDescFor entryInExecRegionFor
  have hempty : desc.segments.isEmpty =
      (desc.segments.map (FastSegDesc.toRegion elfBytes)).isEmpty := by
    cases desc.segments <;> rfl
  simp only [hempty, fastRegionsDisjointDescFor_eq_of_boundsOk cfg hv,
    fastEntryAnyDescFor_eq_of_boundsOk cfg desc.entry hv,
    fastAllBrkDesc_eq_of_boundsOk desc.brkStart hv]

/-- Any `FastMem.init baseSegs stackBase stackLen .none` whose `baseSegs` match
    `Snapshot.loadCellAt regions` equals `(⟨Snapshot.loadCellAt regions⟩ : Memory).mapZero stackBase stackLen`. -/
theorem fastMem_init_toMem_eq_of_lookup
    (baseSegs : List FastRegion) (regions : List Snapshot.Region)
    (hlookup : ∀ a, FastRegion.lookup baseSegs a = Snapshot.loadCellAt regions a)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (FastMem.init baseSegs stackBase stackLen .none).toMem =
      (⟨Snapshot.loadCellAt regions⟩ : Memory).mapZero stackBase stackLen := by
  apply Mem.ext
  funext a
  have ⟨c, hc⟩ : ∃ c, Snapshot.loadCellAt regions a = c := ⟨_, rfl⟩
  simp only [FastMem.toMem, FastMem.lookup, DirtyMap.get?_none, Mem.mapZero, Mem.perm, hlookup a, hc]
  rcases c with _ | ⟨_ | ⟨p, v⟩, b⟩
  · simp [fallbackStack, Option.mapped, VmMeta.defaultMeta]
  · simp [fallbackStack, Option.mapped, VmMeta.defaultMeta]
  · simp [fallbackStack, Option.mapped]

theorem fastMem_init_agrees_of_lookup
    (baseSegs : List FastRegion) (regions : List Snapshot.Region)
    (hlookup : ∀ a, FastRegion.lookup baseSegs a = Snapshot.loadCellAt regions a)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (FastMem.init baseSegs stackBase stackLen .none).Agrees
      ((⟨Snapshot.loadCellAt regions⟩ : Memory).mapZero stackBase stackLen) :=
  (FastMem.agrees_iff_toMem_eq _ _).mpr
    (fastMem_init_toMem_eq_of_lookup baseSegs regions hlookup stackBase stackLen)

/-- Initialize a `FastMem` directly from a `FastElfDesc` and raw ELF bytes using lazy 1 KiB
    segment trees, DAG-shared `.bss` zero trees, and a lazy zero-initialized RW stack
    `[stackBase, stackBase + stackLen)`. -/
@[expose] def initElfFastMem (desc : FastElfDesc) (elfBytes : List (BitVec 8))
    (stackBase : BitVec 64) (stackLen : Nat) : FastMem :=
  FastMem.init (desc.toFastRegions elfBytes) stackBase stackLen .none

theorem initElfFastMem_toMem {desc : FastElfDesc} {elfBytes : List (BitVec 8)}
    (hvalid : ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfFastMem desc elfBytes stackBase stackLen).toMem =
      (⟨Snapshot.loadCellAt (desc.toElfImage elfBytes).segments⟩ : Memory).mapZero stackBase stackLen :=
  fastMem_init_toMem_eq_of_lookup (desc.toFastRegions elfBytes) (desc.toElfImage elfBytes).segments
    (desc.lookup_toFastRegions_eq_loadCellAt hvalid) stackBase stackLen

theorem initElfFastMem_agrees {desc : FastElfDesc} {elfBytes : List (BitVec 8)}
    (hvalid : ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfFastMem desc elfBytes stackBase stackLen).Agrees
      ((⟨Snapshot.loadCellAt (desc.toElfImage elfBytes).segments⟩ : Memory).mapZero stackBase stackLen) :=
  (FastMem.agrees_iff_toMem_eq _ _).mpr (initElfFastMem_toMem hvalid stackBase stackLen)

theorem initElfFastMem_agrees_of_fastCheck {cfg : ElfArchConfig}
    {desc : FastElfDesc} {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hc : FastElfCore.fastCheckElfDescFor cfg elfBytes desc = true)
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfFastMem desc elfBytes stackBase stackLen).Agrees
      ((⟨Snapshot.loadCellAt img.segments⟩ : Memory).mapZero stackBase stackLen) :=
  fastMem_init_agrees_of_lookup (desc.toFastRegions elfBytes) img.segments
    (desc.lookup_toFastRegions_eq_parseFor hc hparse) stackBase stackLen

theorem initElfFastMem_permSound (desc : FastElfDesc) (elfBytes : List (BitVec 8))
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfFastMem desc elfBytes stackBase stackLen).PermSound :=
  FastMem.permSound_init_empty (desc.toFastRegions elfBytes) stackBase stackLen

theorem initElfFastMem_noLazyFree (desc : FastElfDesc) (elfBytes : List (BitVec 8))
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfFastMem desc elfBytes stackBase stackLen).NoLazyFree :=
  FastMem.noLazyFree_init_empty (desc.toFastRegions elfBytes) stackBase stackLen

/-- Initialize a `FastMem` matching the full ELF process loader: pre-built `baseSegs` (e.g.
    `desc.toFastRegions elfBytes`), the populated initial stack frame `stackRegion` from
    `buildInitialStackFor`, and the zero-initialized RW stack `[stackBase, stackBase + stackLen)`. -/
@[expose] def initElfStackFastMem (baseSegs : List FastRegion) (stackRegion : Snapshot.Region)
    (stackBase : BitVec 64) (stackLen : Nat) : FastMem :=
  FastMem.init (baseSegs ++ [FastRegion.ofRegion stackRegion]) stackBase stackLen .none

theorem initElfStackFastMem_toMem_of_lookup
    (baseSegs : List FastRegion) (regions : List Snapshot.Region)
    (hlookup : ∀ a, FastRegion.lookup baseSegs a = Snapshot.loadCellAt regions a)
    (stackRegion : Snapshot.Region) (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem baseSegs stackRegion stackBase stackLen).toMem =
      (⟨Snapshot.loadCellAt (regions ++ [stackRegion])⟩ : Memory).mapZero stackBase stackLen := by
  refine fastMem_init_toMem_eq_of_lookup _ _ (fun a => ?_) stackBase stackLen
  rw [FastRegion.lookup_append, Snapshot.loadCellAt_append, hlookup a]
  have hstk := FastRegion.lookup_eq_loadCellAt [stackRegion] a
  simp only [List.map_cons, List.map_nil] at hstk
  cases Snapshot.loadCellAt regions a <;> simp [hstk]

theorem initElfStackFastMem_agrees_of_lookup
    (baseSegs : List FastRegion) (regions : List Snapshot.Region)
    (hlookup : ∀ a, FastRegion.lookup baseSegs a = Snapshot.loadCellAt regions a)
    (stackRegion : Snapshot.Region) (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem baseSegs stackRegion stackBase stackLen).Agrees
      ((⟨Snapshot.loadCellAt (regions ++ [stackRegion])⟩ : Memory).mapZero stackBase stackLen) :=
  (FastMem.agrees_iff_toMem_eq _ _).mpr
    (initElfStackFastMem_toMem_of_lookup baseSegs regions hlookup stackRegion stackBase stackLen)

theorem initElfStackFastMem_agrees {desc : FastElfDesc} {elfBytes : List (BitVec 8)}
    (hvalid : ∀ d ∈ desc.segments, d.BoundsOk elfBytes.length)
    (stackRegion : Snapshot.Region) (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion stackBase stackLen).Agrees
      ((⟨Snapshot.loadCellAt ((desc.toElfImage elfBytes).segments ++ [stackRegion])⟩ : Memory).mapZero
        stackBase stackLen) :=
  initElfStackFastMem_agrees_of_lookup (desc.toFastRegions elfBytes)
    (desc.toElfImage elfBytes).segments (desc.lookup_toFastRegions_eq_loadCellAt hvalid)
    stackRegion stackBase stackLen

theorem initElfStackFastMem_agrees_of_fastCheck {cfg : ElfArchConfig}
    {desc : FastElfDesc} {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hc : FastElfCore.fastCheckElfDescFor cfg elfBytes desc = true)
    (hparse : ElfImage.parseFor cfg elfBytes = .ok img)
    (stackRegion : Snapshot.Region) (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion stackBase stackLen).Agrees
      ((⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
        stackBase stackLen) :=
  initElfStackFastMem_agrees_of_lookup (desc.toFastRegions elfBytes) img.segments
    (desc.lookup_toFastRegions_eq_parseFor hc hparse) stackRegion stackBase stackLen

theorem initElfStackFastMem_permSound (baseSegs : List FastRegion) (stackRegion : Snapshot.Region)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem baseSegs stackRegion stackBase stackLen).PermSound :=
  FastMem.permSound_init_empty (baseSegs ++ [FastRegion.ofRegion stackRegion]) stackBase stackLen

theorem initElfStackFastMem_noLazyFree (baseSegs : List FastRegion) (stackRegion : Snapshot.Region)
    (stackBase : BitVec 64) (stackLen : Nat) :
    (initElfStackFastMem baseSegs stackRegion stackBase stackLen).NoLazyFree :=
  FastMem.noLazyFree_init_empty (baseSegs ++ [FastRegion.ofRegion stackRegion]) stackBase stackLen

/-! ## 6. Cross-Input Frozen Code Preservation (`loadState_mem_keepsFrozen`) -/

private theorem mapZero_perm_frozen_false {m : Memory} {a sb : BitVec 64} {sl : Nat}
    (h : (m.perm a).frozen = false) :
    ((m.mapZero sb sl).perm a).frozen = false := by
  unfold Mem.mapZero
  unfold Mem.perm at h ⊢
  cases hcell : m.cells a with
  | none =>
    simp only [hcell, Option.mapped]
    cases decide ((a - sb).toNat < sl) <;> rfl
  | some c =>
    rcases c with ⟨_ | ⟨p, v⟩, b⟩
    · simp only [hcell, Option.mapped]
      cases decide ((a - sb).toNat < sl) <;> rfl
    · simp only [hcell] at h ⊢
      simp [Option.mapped, h]

private theorem mapZero_cells_of_some {m : Memory} {a sb : BitVec 64} {sl : Nat}
    {p : Perm} {v : LinuxVmMeta} {b : BitVec 8}
    (h : m.cells a = some (some (p, v), b)) :
    (m.mapZero sb sl).cells a = some (some (p, v), b) := by
  unfold Mem.mapZero
  have hm : (m.perm a).mapped = true := by simp [Mem.perm, h, Option.mapped]
  simp [hm, h]

/-- Two initial process memories loaded from the same ELF `segs` with different RW stack frames
    preserve every frozen executable/read-only byte (allowing cross-input instruction decode cache
    reuse). -/
theorem loadState_mem_keepsFrozen
    (segs : List Snapshot.Region) (stk₁ stk₂ : Snapshot.Region)
    (hstk₁ : stk₁.perm = Perm.rw)
    (sb₁ sb₂ : BitVec 64) (sl₁ sl₂ : Nat) :
    ((⟨Snapshot.loadCellAt (segs ++ [stk₁])⟩ : Memory).mapZero sb₁ sl₁).KeepsFrozen
      ((⟨Snapshot.loadCellAt (segs ++ [stk₂])⟩ : Memory).mapZero sb₂ sl₂) := by
  intro a hf
  unfold Mem.Frozen at hf
  cases hc : Snapshot.loadCellAt segs a with
  | none =>
    have hnf : (({ cells := Snapshot.loadCellAt (segs ++ [stk₁]) } : Memory).perm a).frozen = false := by
      simp only [Mem.perm, Snapshot.loadCellAt_append, hc]
      simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil]
      by_cases hhit : (a - stk₁.start).toNat < stk₁.bytes.length
      · simp only [hhit, ↓reduceDIte, hstk₁, Option.frozen, Perm.rw, Perm.frozen]; rfl
      · simp only [hhit, ↓reduceDIte, Option.frozen]
    exact absurd hf (by rw [mapZero_perm_frozen_false hnf]; decide)
  | some cell =>
    rcases cell with ⟨_ | ⟨p, v⟩, b⟩
    · have hnf : (({ cells := Snapshot.loadCellAt (segs ++ [stk₁]) } : Memory).perm a).frozen = false := by
        simp [Mem.perm, Snapshot.loadCellAt_append, hc, Option.frozen]
      exact absurd hf (by rw [mapZero_perm_frozen_false hnf]; decide)
    · have hc1 : ({ cells := Snapshot.loadCellAt (segs ++ [stk₁]) } : Memory).cells a =
          some (some (p, v), b) := by
        simp [Snapshot.loadCellAt_append, hc]
      have hc2 : ({ cells := Snapshot.loadCellAt (segs ++ [stk₂]) } : Memory).cells a =
          some (some (p, v), b) := by
        simp [Snapshot.loadCellAt_append, hc]
      simp [Mem.read8, Mem.perm, Mem.vmMeta,
        mapZero_cells_of_some hc1, mapZero_cells_of_some hc2]

end ProofLib.Core.FastExec
