/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.CAbiArch
public import ProofLib.IPM.Memory
import ProofLib.IPM.CorePkg

/-!
# Architecture-Neutral Heap Allocator Contracts & Interfaces (`ProofLib.Specs.AllocatorCore`)

- **Layer / Role**: Untrusted reusable verification infrastructure (`ProofLib:Proof`, zero
  ISA-specific imports).
- **Purpose**: Parameterizes both unbudgeted (`AllocIfaceG`) and physical/slot-budgeted
  (`BudgetAllocIfaceG`) C/Rust heap-allocator contracts over any `(A : CAbiArch Prop_)`,
  sharing all `malloc` / `realloc` / `calloc` / `free` `GenericCallSpec`s and derived
  consequence / reclamation theorems across ISA backends (such as `arm64CAbiArch`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Specs

open AtomSep AtomSep.IPM AtomSep.ABI.V2

/-! ## 1. Unbudgeted C ABI Allocator Contracts & `AllocIfaceG` -/

/-- Architecture-neutral `malloc(size_t n)` contract (`a0 = n`, `r0 = ptr`):
    either returns `0#64` preserving `heapInv`, or returns a 16-byte-aligned non-null pointer
    `ptr` (`ptr.toNat + n ≤ 2 ^ 64`) with `ptsToUninit ptr n` and `allocBlock ptr n`. -/
@[expose, reducible] def mallocCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (allocBlock : BitVec 64 → Nat → Prop_) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1 stackNeed
    (fun _ => heapInv)
    (fun nWord ptr =>
      let n := nWord.toNat
      L.sepOr
        (L.sepConj (L.pure (ptr = 0#64)) heapInv)
        (L.sepConj (L.pure (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + n ≤ 2 ^ 64))
          (L.sepConj (L.ptsToUninit ptr n)
            (L.sepConj (allocBlock ptr n) heapInv))))

/-- Architecture-neutral `free(void *ptr)` contract (`a0 = ptr`):
    `free(0)` is a no-op; `free(ptr)` for `ptr ≠ 0#64` consumes `ptsToUninit ptr cap ∗ allocBlock ptr cap`. -/
@[expose, reducible] def freeCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (allocBlock : BitVec 64 → Nat → Prop_) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun ptr =>
      L.sepConj heapInv
        (L.sepOr
          (L.pure (ptr = 0#64))
          (L.sepExistsT fun cap : Nat =>
            L.sepConj (L.pure (ptr ≠ 0#64))
              (L.sepConj (L.ptsToUninit ptr cap) (allocBlock ptr cap)))))
    (fun _ => heapInv)

/-- Specialized `free(NULL)` contract when the caller statically knows `a0 = 0#64`. -/
@[expose, reducible] def freeNullCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (stackNeed : Nat := 0) : GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun ptr => L.sepConj (L.pure (ptr = 0#64)) heapInv)
    (fun _ => heapInv)

/-- Specialized `free(ptr)` contract for a known non-null allocation `(ptr, cap)`. -/
@[expose, reducible] def freeBlockCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (allocBlock : BitVec 64 → Nat → Prop_)
    (ptr : BitVec 64) (cap : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun arg =>
      L.sepConj (L.pure (arg = ptr ∧ ptr ≠ 0#64))
        (L.sepConj (L.ptsToUninit ptr cap)
          (L.sepConj (allocBlock ptr cap) heapInv)))
    (fun _ => heapInv)

/-- Architecture-neutral `calloc(size_t nmemb, size_t size)` contract (`total = a0 * a1`):
    either returns `0#64` preserving `heapInv`, or returns a 16-byte-aligned non-null pointer
    `ptr` with zero-initialized `ptsTo ptr .full (List.replicate total 0#8)` and `allocBlock ptr total`. -/
@[expose, reducible] def callocCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heapInv : Prop_) (allocBlock : BitVec 64 → Nat → Prop_) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2 stackNeed
    (fun _ _ => heapInv)
    (fun nmemb size ptr =>
      let total := nmemb.toNat * size.toNat
      L.sepOr
        (L.sepConj (L.pure (ptr = 0#64)) heapInv)
        (L.sepConj
          (L.pure (ptr ≠ 0#64 ∧ total < 2 ^ 64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + total ≤ 2 ^ 64))
          (L.sepConj (L.ptsTo ptr .full (List.replicate total 0#8))
            (L.sepConj (allocBlock ptr total) heapInv))))

/-- Architecture-neutral existential C/Rust heap-allocator interface over any `(A : CAbiArch Prop_)`. -/
structure AllocIfaceG {Prop_ : Type} (A : CAbiArch Prop_) (envCtx : A.EnvCtx) where
  Ctx : Prop_
  [isPers : @IsPersistent Prop_ A.logic Ctx]
  HeapInv : Prop_
  AllocBlock : BitVec 64 → Nat → Prop_
  mallocAddr : BitVec 64
  freeAddr : BitVec 64
  mallocStackNeed : Nat := 0
  freeStackNeed : Nat := 0
  malloc_ok : A.logic.Entails Ctx
    (A.FnSpecAt envCtx mallocAddr (mallocCallSpec A HeapInv AllocBlock mallocStackNeed))
  free_ok : A.logic.Entails Ctx
    (A.FnSpecAt envCtx freeAddr (freeCallSpec A HeapInv AllocBlock freeStackNeed))

attribute [instance] AllocIfaceG.isPers

namespace AllocIfaceG

/-- Shorthand for `a`'s `malloc` `GenericCallSpec`. -/
@[expose, reducible] def mallocSpec {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) : GenericCallSpec A.CallSig Prop_ :=
  mallocCallSpec A a.HeapInv a.AllocBlock a.mallocStackNeed

/-- Shorthand for `a`'s `free` `GenericCallSpec`. -/
@[expose, reducible] def freeSpec {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) : GenericCallSpec A.CallSig Prop_ :=
  freeCallSpec A a.HeapInv a.AllocBlock a.freeStackNeed

/-- Lift `a.malloc_ok` into any stronger persistent caller context `ctx ⊢ a.Ctx`. -/
theorem malloc_ok_in_ctx {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ctx : Prop_} (hctx : A.logic.Entails ctx a.Ctx) :
    A.logic.Entails ctx (A.FnSpecAt envCtx a.mallocAddr a.mallocSpec) :=
  A.logic.entails_trans hctx a.malloc_ok

/-- Lift `a.free_ok` into any stronger persistent caller context `ctx ⊢ a.Ctx`. -/
theorem free_ok_in_ctx {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ctx : Prop_} (hctx : A.logic.Entails ctx a.Ctx) :
    A.logic.Entails ctx (A.FnSpecAt envCtx a.freeAddr a.freeSpec) :=
  A.logic.entails_trans hctx a.free_ok

/-- Derived `FnSpecAt` for `free(NULL)` (`a0 = 0#64`) requiring no `AllocBlock`. -/
theorem free_null_ok {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ctx : Prop_} (hctx : A.logic.Entails ctx a.Ctx) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx a.freeAddr (freeNullCallSpec A a.HeapInv a.freeStackNeed)) := by
  refine A.fnSpecAt_cSig_mono_ctx (Nat.le_refl _) (fun args => ?_)
    (fun _ _ => A.logic.entails_refl _) (a.free_ok_in_ctx hctx)
  dsimp only [freeSpec, freeCallSpec, freeNullCallSpec, CAbiArch.fn1_void]
  ipm enter as [pure hnull, hHeap]
  ipm goal split left [hHeap]
  · ipm goal exact hHeap
  · ipm goal left
    ipm goal pure
    exact hnull

/-- Derived `FnSpecAt` for `free(ptr)` on a known non-null allocation `(ptr, cap)`. -/
theorem free_block_ok {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ctx : Prop_} (ptr : BitVec 64) (cap : Nat)
    (hctx : A.logic.Entails ctx a.Ctx) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx a.freeAddr (freeBlockCallSpec A a.HeapInv a.AllocBlock ptr cap a.freeStackNeed)) := by
  refine A.fnSpecAt_cSig_mono_ctx (Nat.le_refl _) (fun args => ?_)
    (fun _ _ => A.logic.entails_refl _) (a.free_ok_in_ctx hctx)
  dsimp only [freeSpec, freeCallSpec, freeBlockCallSpec, CAbiArch.fn1_void]
  ipm enter as [pure harg, hUninit, hBlk, hHeap]
  rcases harg with ⟨heq, hne⟩
  rw [heq]
  ipm goal split left [hHeap]
  · ipm goal exact hHeap
  · ipm goal right
    ipm goal exists cap
    ipm goal split left []
    · ipm goal pure; exact hne
    · ipm frame

/-- Basic update converting initialized `ptsTo ptr .full bs` (`bs.length = cap`) back into
    `ptsToUninit ptr cap ∗ a.AllocBlock ptr cap` prior to calling `free`. -/
theorem reclaim_ptsTo {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ptr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hlen : bs.length = cap) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo ptr .full bs) (a.AllocBlock ptr cap))
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit ptr cap) (a.AllocBlock ptr cap))) := by
  subst hlen
  ipm enter as [hBuf, hBlk]
  ipm update hUninit consuming hBuf by ptsTo_reclaim (L := A.logic)
  ipm update intro
  ipm frame

/-- Basic update converting a `Vec`-shaped buffer (`bs.length ≤ cap` initialized prefix plus
    `cap - bs.length` uninitialized tail) into `ptsToUninit ptr cap ∗ a.AllocBlock ptr cap`. -/
theorem reclaim_vec_prefix {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    (a : AllocIfaceG A envCtx) {ptr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) (hbound : cap ≤ 2 ^ 64) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo ptr .full bs)
        (A.logic.sepConj (A.logic.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
          (a.AllocBlock ptr cap)))
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit ptr cap) (a.AllocBlock ptr cap))) := by
  ipm enter as [hBuf, hTail, hBlk]
  ipm update hUninit consuming [hBuf, hTail] by ptsTo_reclaim_vec_prefix (L := A.logic) hle hbound
  ipm update intro
  ipm frame

end AllocIfaceG

/-! ## 2. Budget-Aware Non-OOM C ABI Allocator Cost Model & `BudgetAllocIfaceG` -/

/-- Pure physical-memory and VA-slot cost model for a non-OOM budgeted allocator
    (instantiated e.g. by `VerifiedLibraries.Mallocng.Pure`). -/
structure AllocCostModel where
  maxReq : Nat
  mallocPhysCost : Nat → Nat
  mallocSlotsCost : Nat → Nat
  reallocPhysCost : Nat → Nat
  reallocSlotsCost : Nat → Nat
  freePhysRefund : Nat → Nat

/-- Non-OOM C ABI contract for `malloc(req)` (`a0 = req`, `r0 = ptr`) over any `(A : CAbiArch Prop_)`. -/
@[expose, reducible] def mallocNonOomCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1 stackNeed
    (fun reqWord =>
      let req := reqWord.toNat
      L.sepConj
        (L.pure (1 ≤ req ∧ req ≤ cost.maxReq ∧
          cost.mallocPhysCost req ≤ physAvail ∧ cost.mallocSlotsCost req ≤ slotsAvail))
        (heap physAvail slotsAvail))
    (fun reqWord ptr =>
      let req := reqWord.toNat
      L.sepConj
        (L.pure (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ L.vaLimit ∧ ptr.toNat + req ≤ 2 ^ 64))
        (L.sepConj (L.ptsToUninit ptr req)
          (L.sepConj (block ptr req)
            (heap (physAvail - cost.mallocPhysCost req) (slotsAvail - cost.mallocSlotsCost req)))))

/-- Non-OOM C ABI contract for `realloc(NULL, req)` (`a0 = 0#64`, `a1 = req`, `r0 = ptr`). -/
@[expose, reducible] def reallocNullNonOomCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2 stackNeed
    (fun pWord reqWord =>
      let req := reqWord.toNat
      L.sepConj
        (L.pure (pWord = 0#64 ∧ 1 ≤ req ∧ req ≤ cost.maxReq ∧
          cost.mallocPhysCost req ≤ physAvail ∧ cost.mallocSlotsCost req ≤ slotsAvail))
        (heap physAvail slotsAvail))
    (fun _ reqWord ptr =>
      let req := reqWord.toNat
      L.sepConj
        (L.pure (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ L.vaLimit ∧ ptr.toNat + req ≤ 2 ^ 64))
        (L.sepConj (L.ptsToUninit ptr req)
          (L.sepConj (block ptr req)
            (heap (physAvail - cost.mallocPhysCost req) (slotsAvail - cost.mallocSlotsCost req)))))

/-- Non-OOM C ABI contract for `realloc(ptr, newReq)` growing a `Vec`-shaped live block
    (`bs.length ≤ oldReq ≤ newReq`). -/
@[expose, reducible] def reallocGrowCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2 stackNeed
    (fun pWord newReqWord =>
      let newReq := newReqWord.toNat
      L.sepConj
        (L.pure (pWord = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ cost.maxReq ∧
          cost.reallocPhysCost newReq ≤ physAvail ∧ cost.reallocSlotsCost newReq ≤ slotsAvail))
        (L.sepConj (L.ptsTo ptr .full bs)
          (L.sepConj (L.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length))
            (L.sepConj (block ptr oldReq) (heap physAvail slotsAvail)))))
    (fun _ newReqWord newPtr =>
      let newReq := newReqWord.toNat
      L.sepConj
        (L.pure (newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ L.vaLimit ∧ newPtr.toNat + newReq ≤ 2 ^ 64))
        (L.sepConj (L.ptsTo newPtr .full bs)
          (L.sepConj (L.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length))
            (L.sepConj (block newPtr newReq)
              (heap (physAvail - cost.reallocPhysCost newReq + cost.freePhysRefund oldReq)
                (slotsAvail - cost.reallocSlotsCost newReq))))))

/-- Specialized C ABI contract for `realloc(ptr, newReq)` over a fully initialized buffer
    (`oldReq = bs.length`). -/
@[expose, reducible] def reallocFullCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (stackNeed : Nat := 0) : GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn2 stackNeed
    (fun pWord newReqWord =>
      let newReq := newReqWord.toNat
      L.sepConj
        (L.pure (pWord = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ newReq ∧
          1 ≤ newReq ∧ newReq ≤ cost.maxReq ∧
          cost.reallocPhysCost newReq ≤ physAvail ∧ cost.reallocSlotsCost newReq ≤ slotsAvail))
        (L.sepConj (L.ptsTo ptr .full bs)
          (L.sepConj (block ptr bs.length) (heap physAvail slotsAvail))))
    (fun _ newReqWord newPtr =>
      let newReq := newReqWord.toNat
      L.sepConj
        (L.pure (newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ L.vaLimit ∧ newPtr.toNat + newReq ≤ 2 ^ 64))
        (L.sepConj (L.ptsTo newPtr .full bs)
          (L.sepConj (L.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length))
            (L.sepConj (block newPtr newReq)
              (heap (physAvail - cost.reallocPhysCost newReq + cost.freePhysRefund bs.length)
                (slotsAvail - cost.reallocSlotsCost newReq))))))

/-- Budget-refunding C ABI contract for `free(ptr)` on a known non-null live block `(ptr, oldReq)`. -/
@[expose, reducible] def freeBudgetCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (ptr : BitVec 64) (oldReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun pWord =>
      L.sepConj (L.pure (pWord = ptr ∧ ptr ≠ 0#64))
        (L.sepConj (L.ptsToUninit ptr oldReq)
          (L.sepConj (block ptr oldReq) (heap physAvail slotsAvail))))
    (fun _ => heap (physAvail + cost.freePhysRefund oldReq) slotsAvail)

/-- Budget-preserving C ABI contract for `free(NULL)` (`a0 = 0#64`). -/
@[expose, reducible] def freeNullBudgetCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (heap : Nat → Nat → Prop_) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun pWord => L.sepConj (L.pure (pWord = 0#64)) (heap physAvail slotsAvail))
    (fun _ => heap physAvail slotsAvail)

/-- Disjunctive budget-refunding C ABI contract for `free(ptr)` handling both `NULL` (`refund = 0`)
    and any live non-null block `(ptr, req)` (`refund = cost.freePhysRefund req`). -/
@[expose, reducible] def freeAnyBudgetCallSpec {Prop_ : Type} (A : CAbiArch Prop_)
    (cost : AllocCostModel) (heap : Nat → Nat → Prop_) (block : BitVec 64 → Nat → Prop_)
    (refund physAvail slotsAvail : Nat) (stackNeed : Nat := 0) :
    GenericCallSpec A.CallSig Prop_ :=
  let L := A.logic
  A.fn1_void stackNeed
    (fun ptr =>
      L.sepConj (heap physAvail slotsAvail)
        (L.sepOr
          (L.pure (ptr = 0#64 ∧ refund = 0))
          (L.sepExistsT fun req : Nat =>
            L.sepConj (L.pure (ptr ≠ 0#64 ∧ refund = cost.freePhysRefund req))
              (L.sepConj (L.ptsToUninit ptr req) (block ptr req)))))
    (fun _ => heap (physAvail + refund) slotsAvail)

/-- Architecture-neutral existential budgeted allocator interface over any `(A : CAbiArch Prop_)`.
    Unifies architecture-specific allocator interfaces (such as AArch64 `MallocngIface`) onto one
    shared V2 `CAbiArch` surface. -/
structure BudgetAllocIfaceG {Prop_ : Type} (A : CAbiArch Prop_) (envCtx : A.EnvCtx)
    (cost : AllocCostModel) (errnoOwn : Prop_)
    (mallocAddr reallocAddr freeAddr : BitVec 64) where
  Ctx : Prop_
  [ctx_pers : @IsPersistent Prop_ A.logic Ctx]
  HeapCore : Nat → Nat → Prop_
  Block : BitVec 64 → Nat → Prop_
  mallocStackNeed : Nat
  reallocStackNeed : Nat
  freeStackNeed : Nat
  block_va_limit : ∀ (p : BitVec 64) (cap : Nat),
    A.logic.Entails (Block p cap)
      (A.logic.sepConj (A.logic.pure (p.toNat + cap ≤ A.logic.vaLimit)) (Block p cap))
  heapCore_mono : ∀ {p1 p2 s1 s2 : Nat}, p2 ≤ p1 → s2 ≤ s1 →
    A.logic.Entails (HeapCore p1 s1) (HeapCore p2 s2)
  malloc_non_oom_ok : ∀ (physAvail slotsAvail : Nat),
    A.logic.Entails Ctx
      (A.FnSpecAt envCtx mallocAddr
        (mallocNonOomCallSpec A cost (fun p s => A.logic.sepConj (HeapCore p s) errnoOwn)
          Block physAvail slotsAvail mallocStackNeed))
  realloc_null_ok : ∀ (physAvail slotsAvail : Nat),
    A.logic.Entails Ctx
      (A.FnSpecAt envCtx reallocAddr
        (reallocNullNonOomCallSpec A cost (fun p s => A.logic.sepConj (HeapCore p s) errnoOwn)
          Block physAvail slotsAvail reallocStackNeed))
  realloc_grow_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat),
    A.logic.Entails Ctx
      (A.FnSpecAt envCtx reallocAddr
        (reallocGrowCallSpec A cost (fun p s => A.logic.sepConj (HeapCore p s) errnoOwn)
          Block ptr bs oldReq physAvail slotsAvail reallocStackNeed))
  free_ok : ∀ (ptr : BitVec 64) (oldReq physAvail slotsAvail : Nat),
    A.logic.Entails Ctx
      (A.FnSpecAt envCtx freeAddr
        (freeBudgetCallSpec A cost (fun p s => A.logic.sepConj (HeapCore p s) errnoOwn)
          Block ptr oldReq physAvail slotsAvail freeStackNeed))
  free_null_ok : ∀ (physAvail slotsAvail : Nat),
    A.logic.Entails Ctx
      (A.FnSpecAt envCtx freeAddr
        (freeNullBudgetCallSpec A (fun p s => A.logic.sepConj (HeapCore p s) errnoOwn)
          physAvail slotsAvail freeStackNeed))

attribute [instance] BudgetAllocIfaceG.ctx_pers

namespace BudgetAllocIfaceG

/-- Combined heap + `errnoOwn` resource threaded across budgeted allocator calls. -/
@[expose, reducible] def Heap {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {errnoOwn : Prop_} {mA rA fA : BitVec 64}
    (m : BudgetAllocIfaceG A envCtx cost errnoOwn mA rA fA) (phys slots : Nat) : Prop_ :=
  A.logic.sepConj (m.HeapCore phys slots) errnoOwn

/-- Monotonicity of `m.Heap` in physical bytes and VA slots. -/
theorem heap_mono {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {errnoOwn : Prop_} {mA rA fA : BitVec 64}
    (m : BudgetAllocIfaceG A envCtx cost errnoOwn mA rA fA)
    {p1 p2 s1 s2 : Nat} (hp : p2 ≤ p1) (hs : s2 ≤ s1) :
    A.logic.Entails (m.Heap p1 s1) (m.Heap p2 s2) :=
  A.logic.sepConj_mono (m.heapCore_mono hp hs) (A.logic.entails_refl errnoOwn)

/-- Derived `realloc(ptr, newReq)` over a fully initialized buffer (`oldReq = bs.length`). -/
theorem realloc_full_ok {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {errnoOwn : Prop_} {mA rA fA : BitVec 64}
    (m : BudgetAllocIfaceG A envCtx cost errnoOwn mA rA fA)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    A.logic.Entails m.Ctx
      (A.FnSpecAt envCtx rA
        (reallocFullCallSpec A cost m.Heap m.Block ptr bs physAvail slotsAvail m.reallocStackNeed)) := by
  refine A.fnSpecAt_cSig_mono_ctx (Nat.le_refl _) (fun args => ?_)
    (fun _ _ => A.logic.entails_refl _)
    (m.realloc_grow_ok ptr bs bs.length physAvail slotsAvail)
  dsimp only [reallocGrowCallSpec, reallocFullCallSpec, CAbiArch.fn2]
  rw [Nat.sub_self, A.logic.ptsToUninit_zero, A.logic.emp_sepConj]
  ipm enter as [pure hpre, hBuf, hBlk, hHeap]
  rcases hpre with ⟨hp, hne, hle, h1, hmax, hphys, hslots⟩
  ipm goal split left []
  · ipm goal pure
    exact ⟨hp, hne, Nat.le_refl _, hle, h1, hmax, hphys, hslots⟩
  · ipm frame

/-- Derive `freeBudgetCallSpec` for a known non-null block from a single `freeAnyBudgetCallSpec`. -/
theorem free_block_of_freeAny {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {heap : Nat → Nat → Prop_} {block : BitVec 64 → Nat → Prop_}
    {ctx : Prop_} {freeAddr : BitVec 64} {stackNeed : Nat}
    (ptr : BitVec 64) (oldReq physAvail slotsAvail : Nat)
    (hfree : A.logic.Entails ctx
      (A.FnSpecAt envCtx freeAddr
        (freeAnyBudgetCallSpec A cost heap block (cost.freePhysRefund oldReq)
          physAvail slotsAvail stackNeed))) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx freeAddr
        (freeBudgetCallSpec A cost heap block ptr oldReq physAvail slotsAvail stackNeed)) := by
  refine A.fnSpecAt_cSig_mono_ctx (Nat.le_refl _) (fun args => ?_)
    (fun _ _ => A.logic.entails_refl _) hfree
  dsimp only [freeAnyBudgetCallSpec, freeBudgetCallSpec, CAbiArch.fn1_void]
  ipm enter as [pure harg, hUninit, hBlk, hHeap]
  rcases harg with ⟨heq, hne⟩
  rw [heq]
  ipm goal split left [hHeap]
  · ipm goal exact hHeap
  · ipm goal right
    ipm goal exists oldReq
    ipm goal split left []
    · ipm goal pure; exact ⟨hne, rfl⟩
    · ipm frame

/-- Derive `freeNullBudgetCallSpec` from a single `freeAnyBudgetCallSpec` (`refund = 0`). -/
theorem free_null_of_freeAny {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {heap : Nat → Nat → Prop_} {block : BitVec 64 → Nat → Prop_}
    {ctx : Prop_} {freeAddr : BitVec 64} {stackNeed : Nat}
    (physAvail slotsAvail : Nat)
    (hfree : A.logic.Entails ctx
      (A.FnSpecAt envCtx freeAddr
        (freeAnyBudgetCallSpec A cost heap block 0 physAvail slotsAvail stackNeed))) :
    A.logic.Entails ctx
      (A.FnSpecAt envCtx freeAddr
        (freeNullBudgetCallSpec A heap physAvail slotsAvail stackNeed)) := by
  refine A.fnSpecAt_cSig_mono_ctx (Nat.le_refl _) (fun args => ?_)
    (fun _ _ => ?_) hfree
  · dsimp only [freeAnyBudgetCallSpec, freeNullBudgetCallSpec, CAbiArch.fn1_void]
    ipm enter as [pure hnull, hHeap]
    ipm goal split left [hHeap]
    · ipm goal exact hHeap
    · ipm goal left
      ipm goal pure
      exact ⟨hnull, rfl⟩
  · dsimp only [freeAnyBudgetCallSpec, freeNullBudgetCallSpec, CAbiArch.fn1_void]
    rw [Nat.add_zero]
    exact A.logic.entails_refl _

/-- Basic update converting initialized `ptsTo ptr .full bs` (`bs.length = cap`) back into
    `ptsToUninit ptr cap ∗ m.Block ptr cap` prior to calling `free`. -/
theorem reclaim_ptsTo {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {errnoOwn : Prop_} {mA rA fA : BitVec 64}
    (m : BudgetAllocIfaceG A envCtx cost errnoOwn mA rA fA)
    {ptr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} (hlen : bs.length = cap) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo ptr .full bs) (m.Block ptr cap))
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit ptr cap) (m.Block ptr cap))) := by
  subst hlen
  ipm enter as [hBuf, hBlk]
  ipm update hUninit consuming hBuf by ptsTo_reclaim (L := A.logic)
  ipm update intro
  ipm frame

/-- Basic update converting a `Vec`-shaped buffer (`bs.length ≤ cap` initialized prefix plus
    `cap - bs.length` uninitialized tail) into `ptsToUninit ptr cap ∗ m.Block ptr cap`. -/
theorem reclaim_vec_prefix {Prop_ : Type} {A : CAbiArch Prop_} {envCtx : A.EnvCtx}
    {cost : AllocCostModel} {errnoOwn : Prop_} {mA rA fA : BitVec 64}
    (m : BudgetAllocIfaceG A envCtx cost errnoOwn mA rA fA)
    {ptr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) (hbound : cap ≤ 2 ^ 64) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo ptr .full bs)
        (A.logic.sepConj (A.logic.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length))
          (m.Block ptr cap)))
      (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit ptr cap) (m.Block ptr cap))) := by
  ipm enter as [hBuf, hTail, hBlk]
  ipm update hUninit consuming [hBuf, hTail] by ptsTo_reclaim_vec_prefix (L := A.logic) hle hbound
  ipm update intro
  ipm frame

end BudgetAllocIfaceG

end AtomSep.Specs
