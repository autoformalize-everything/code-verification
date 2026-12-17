/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsBase

/-!
# Shared State-Threaded Contracts for `std::env::args_os` (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOsLoop`)

Provides shared contracts and arithmetic/spatial helpers for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`:
1. Generic state-threaded `___rust_alloc` contract (`rustAllocStateSpec`) specializing definitionally
   to `rdlAllocSpec` via `argsOsHeapValid` / `argsOsHeapStep`,
2. Element-wise and whole-list allocator validity predicates (`argsOsElemsValid`, `argsOsStateValid`),
3. Shared spatial/arithmetic helpers (`argsOs_dup_code_ctx`, `ptsToU64_pair_eq`, `sp0_off_al_bnd`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-- Mangled symbol name for `std::env::args_os`. -/
abbrev stdEnvArgsOsSym : String := "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"

/-- Generated `CodeAtom` for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`. -/
abbrev stdEnvArgsOsAtom : CodeAtom := rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom

/-! ## 1. State-Threaded `___rust_alloc` Contract -/

/-- Generic state-threaded AAPCS64 contract for `___rust_alloc(req, align)` returning a fresh
    16-byte-aligned buffer of `req` uninitialized bytes and advancing `pool st` to
    `pool (stepAlloc req st)`. -/
@[expose] def rustAllocStateSpec {State : Type}
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State)
    (validAlloc : Nat → Nat → State → Prop)
    (st : State) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜validAlloc req align st⌝ ∗
    pool st
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool (stepAlloc req st)

#derive_abi_frames rustAllocStateSpec

/-- Standard `(physAvail, slotsAvail)` validity predicate matching `rdlAllocSpec`. -/
@[expose] def argsOsHeapValid (req align : Nat) (ps : Nat × Nat) : Prop :=
  1 ≤ req ∧
  req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  align ≤ 16 ∧
  align ≤ req ∧
  Mallocng.Pure.mallocPhysCost req ≤ ps.1 ∧
  Mallocng.Pure.mallocSlotsCost req ≤ ps.2

theorem rustAllocStateSpec_heap_eq (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    rustAllocStateSpec (fun ps : Nat × Nat => heap ps.1 ps.2) block
      argsOsHeapStep argsOsHeapValid (physAvail, slotsAvail) stackNeed =
    rdlAllocSpec heap block physAvail slotsAvail stackNeed := rfl

/-- Recursive per-element allocator validity along `argsOsStepElems`. -/
@[expose] def argsOsElemsValid {State : Type}
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop) :
    List (List (BitVec 8)) → State → Prop
  | [], _ => True
  | arg :: rest, st =>
    (0 < arg.length → validAlloc arg.length 1 st) ∧
    argsOsElemsValid stepAlloc validAlloc rest (argsOsStepElem stepAlloc arg st)

/-- Complete allocator validity for `std::env::args_os` on `args` starting at `st`. -/
@[expose] def argsOsStateValid {State : Type}
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (args : List (List (BitVec 8))) (st : State) : Prop :=
  if 0 < args.length then
    validAlloc (24 * args.length) 8 st ∧
    argsOsElemsValid stepAlloc validAlloc args (stepAlloc (24 * args.length) st)
  else
    True

theorem argsOsElemsValid_heap {rem : List (List (BitVec 8))} {phys slots : Nat}
    (hmax : ∀ arg ∈ rem, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hphys : argsOsElemsPhysCost rem ≤ phys)
    (hslots : argsOsElemsSlotsCost rem ≤ slots) :
    argsOsElemsValid argsOsHeapStep argsOsHeapValid rem (phys, slots) := by
  induction rem generalizing phys slots with
  | nil => trivial
  | cons arg rest ih =>
    have hmax_head : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hmax arg List.mem_cons_self
    have hmax_tail : ∀ a ∈ rest, a.length ≤ Arm64.Process.MAX_ARG_STRLEN :=
      fun a ha => hmax a (List.mem_cons_of_mem arg ha)
    obtain ⟨_, harg_le_req, _⟩ := max_arg_strlen_le_max_malloc_req
    dsimp only [argsOsElemsPhysCost, argsOsElemsSlotsCost,
      argsOsElemPhysCost, argsOsElemSlotsCost] at hphys hslots
    refine ⟨fun hpos => ?_, ?_⟩
    · simp only [hpos, ↓reduceIte] at hphys hslots
      exact ⟨by omega, by omega, by decide, by omega, by omega, by omega⟩
    · dsimp only [argsOsStepElem]
      by_cases hpos : 0 < arg.length
      · simp only [hpos, ↓reduceIte, argsOsHeapStep]
        simp only [hpos, ↓reduceIte] at hphys hslots
        exact ih hmax_tail (by omega) (by omega)
      · simp only [hpos, ↓reduceIte]
        simp only [hpos, ↓reduceIte, Nat.zero_add] at hphys hslots
        exact ih hmax_tail hphys hslots

theorem argsOsStateValid_heap {args : List (List (BitVec 8))} {phys slots : Nat}
    (hbuf_max : 24 * args.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hmax : ∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hphys : argsOsPhysCost args ≤ phys)
    (hslots : argsOsSlotsCost args ≤ slots) :
    argsOsStateValid argsOsHeapStep argsOsHeapValid args (phys, slots) := by
  unfold argsOsStateValid argsOsPhysCost argsOsSlotsCost at *
  by_cases hpos : 0 < args.length
  · simp only [hpos, ↓reduceIte] at hphys hslots ⊢
    refine ⟨⟨by omega, hbuf_max, by decide, by omega, by omega, by omega⟩, ?_⟩
    exact argsOsElemsValid_heap hmax (by omega) (by omega)
  · simp [hpos]

/-! ## 2. Spatial & Arithmetic Helpers -/

theorem argsOs_dup_code_ctx {ctx code : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ code) : ctx ⊢ code ∗ ctx := by
  have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
  conv => lhs; rw [hd]
  exact sepConj_mono_left ctx hcode

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ

theorem sp0_off_al_bnd {sp0 : BitVec 64} (k sz : Nat) (kbv : BitVec 64)
    (hkbv : kbv.toNat = k)
    (hsp0_al : sp0.toNat % 16 = 0) (hsp0_bnd : sp0.toNat + 128 ≤ 2 ^ 64)
    (hk8 : k % 8 = 0) (hsz : 1 ≤ sz) (hksz : k + sz ≤ 128) :
    (sp0 + kbv).toNat % 8 = 0 ∧ (sp0 + kbv).toNat + sz ≤ 2 ^ 64 := by
  let M := 2 ^ 64
  have _ : sp0.toNat + 128 ≤ M := hsp0_bnd
  have hk : (sp0 + kbv).toNat = sp0.toNat + k := by
    rw [BitVec.toNat_add, hkbv]
    exact Nat.mod_eq_of_lt (by change sp0.toNat + k < M; omega)
  change (sp0 + kbv).toNat % 8 = 0 ∧ (sp0 + kbv).toNat + sz ≤ M
  omega

end VerifiedLibraries.RustStd
end
