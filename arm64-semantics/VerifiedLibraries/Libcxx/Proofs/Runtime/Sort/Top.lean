/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Find
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.InsertionSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.PartialSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.BitsetPartition
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Sort

/-!
# Umbrella & Bundled End-to-End Theorems for LLVM 22 `libc++` `std::sort<uint16_t*>` & `std::find<uint16_t*>`

Re-exports all 6 ProofLib V5 canonical byte-matched `libc++` `<__algorithm/sort.h>` and
`<__algorithm/find.h>` runtime proofs (`Find`, `InsertionSort`, `PartialSort`, `BitsetPartition`,
`Introsort`, `Sort`) and provides turnkey bundled theorems (`libcxx_std_introsort_u16_bundled_*`
and `libcxx_std_sort_u16_bundled_*`) that wire all internal callees automatically from the
downstream binary's carved `CodeAtom`s.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-- Bundled placement-generic `FnSpecAt` for `std::__1::__introsort<uint16_t*>` wiring
    `__bitset_partition`, `__partial_sort_impl`, and `__insertion_sort_incomplete` directly from
    their byte-matched carved `CodeAtom`s. -/
theorem libcxx_std_introsort_u16_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 16) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU16Atom introsortAtom introsortSym bitsetSym partialSym insSym = true)
    (hMatchBitset : isStdBitsetPartitionU16Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU16Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU16Atom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.symAddr bitsetSym = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.symAddr partialSym = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.symAddr insSym = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr introsortAtom.id)
      (stdIntrosortU16Spec xs depth leftmost dqSent sentVal stackNeed) :=
  libcxx_std_introsort_u16_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
    introsortSym bitsetSym partialSym insSym hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakBitset hWeakPartial hWeakIns
    (fun ys => by
      rw [hBitsetAddr]
      exact libcxx_std_bitset_partition_u16_fnSpecAt onExit pl ctx bitsetAtom ys 0 hMatchBitset hCodeBitset)
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u16_fnSpecAt onExit pl ctx partialAtom ys 0 hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u16_fnSpecAt onExit pl ctx insAtom ys 0 hMatchIns hCodeIns)

/-- Bundled placement-generic `AbiCallOk` for `std::__1::__introsort<uint16_t*>`. -/
theorem libcxx_std_introsort_u16_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 16) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatchIntrosort : isStdIntrosortU16Atom introsortAtom introsortSym bitsetSym partialSym insSym = true)
    (hMatchBitset : isStdBitsetPartitionU16Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU16Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU16Atom insAtom = true)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.symAddr bitsetSym = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.symAddr partialSym = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.symAddr insSym = pl.atomAddr insAtom.id)
    (hWeakSelf : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false) :
    AbiCallOk onExit (pl.atomAddr introsortAtom.id) ctx
      (stdIntrosortU16Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  libcxx_std_introsort_u16_abi_ok xs depth leftmost dqSent sentVal stackNeed
    introsortSym bitsetSym partialSym insSym hDepth hStack hMatchIntrosort
    hCodeIntrosort hVenIntrosort hSelfAddr hWeakSelf hWeakBitset hWeakPartial hWeakIns
    (fun ys => by
      rw [hBitsetAddr]
      exact libcxx_std_bitset_partition_u16_fnSpecAt onExit pl ctx bitsetAtom ys 0 hMatchBitset hCodeBitset)
    (fun ys => by
      rw [hPartialAddr]
      exact libcxx_std_partial_sort_impl_u16_fnSpecAt onExit pl ctx partialAtom ys 0 hMatchPartial hCodePartial)
    (fun ys => by
      rw [hInsAddr]
      exact libcxx_std_insertion_sort_incomplete_u16_fnSpecAt onExit pl ctx insAtom ys 0 hMatchIns hCodeIns)

/-- Bundled end-to-end `FnSpecAt` for `std::__1::__sort<uint16_t*>` wiring `__introsort`,
    `__bitset_partition`, `__partial_sort_impl`, and `__insertion_sort_incomplete` directly from
    their byte-matched carved `CodeAtom`s (`12192 ≤ stackNeed`, since `96 * 127 = 12192`). -/
theorem libcxx_std_sort_u16_bundled_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {sortAtom introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hStack : 96 * 127 ≤ stackNeed)
    (hMatchSort : isStdSortU16Atom sortAtom introsortSym = true)
    (hMatchIntrosort : isStdIntrosortU16Atom introsortAtom introsortSym bitsetSym partialSym insSym = true)
    (hMatchBitset : isStdBitsetPartitionU16Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU16Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU16Atom insAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ AtomVeneersLoaded sortAtom pl)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hIntrosortAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.symAddr bitsetSym = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.symAddr partialSym = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.symAddr insSym = pl.atomAddr insAtom.id)
    (hWeakIntrosort : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr sortAtom.id) (stdSortU16Spec xs stackNeed) :=
  libcxx_std_sort_u16_fnSpecAt xs stackNeed introsortSym hMatchSort hCodeSort hVenSort hWeakIntrosort
    (fun depth hDepth127 => by
      rw [hIntrosortAddr]
      exact libcxx_std_introsort_u16_bundled_fnSpecAt xs depth true .full 0#16 stackNeed
        introsortSym bitsetSym partialSym insSym (by omega) (by omega)
        hMatchIntrosort hMatchBitset hMatchPartial hMatchIns
        hCodeIntrosort hVenIntrosort hCodeBitset hCodePartial hCodeIns
        hIntrosortAddr hBitsetAddr hPartialAddr hInsAddr
        hWeakIntrosort hWeakBitset hWeakPartial hWeakIns)

/-- Bundled end-to-end `AbiCallOk` for `std::__1::__sort<uint16_t*>`. -/
theorem libcxx_std_sort_u16_bundled_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {sortAtom introsortAtom bitsetAtom partialAtom insAtom : CodeAtom}
    (hStack : 96 * 127 ≤ stackNeed)
    (hMatchSort : isStdSortU16Atom sortAtom introsortSym = true)
    (hMatchIntrosort : isStdIntrosortU16Atom introsortAtom introsortSym bitsetSym partialSym insSym = true)
    (hMatchBitset : isStdBitsetPartitionU16Atom bitsetAtom = true)
    (hMatchPartial : isStdPartialSortU16Atom partialAtom = true)
    (hMatchIns : isStdInsertionSortU16Atom insAtom = true)
    (hCodeSort : ctx ⊢ CodeAtomLoaded sortAtom pl)
    (hVenSort : ctx ⊢ AtomVeneersLoaded sortAtom pl)
    (hCodeIntrosort : ctx ⊢ CodeAtomLoaded introsortAtom pl)
    (hVenIntrosort : ctx ⊢ AtomVeneersLoaded introsortAtom pl)
    (hCodeBitset : ctx ⊢ CodeAtomLoaded bitsetAtom pl)
    (hCodePartial : ctx ⊢ CodeAtomLoaded partialAtom pl)
    (hCodeIns : ctx ⊢ CodeAtomLoaded insAtom pl)
    (hIntrosortAddr : pl.symAddr introsortSym = pl.atomAddr introsortAtom.id)
    (hBitsetAddr : pl.symAddr bitsetSym = pl.atomAddr bitsetAtom.id)
    (hPartialAddr : pl.symAddr partialSym = pl.atomAddr partialAtom.id)
    (hInsAddr : pl.symAddr insSym = pl.atomAddr insAtom.id)
    (hWeakIntrosort : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false) :
    AbiCallOk onExit (pl.atomAddr sortAtom.id) ctx (stdSortU16Spec xs stackNeed).toAbiSpec .sysv :=
  libcxx_std_sort_u16_abi_ok xs stackNeed introsortSym hMatchSort hCodeSort hVenSort hWeakIntrosort
    (fun depth hDepth127 => by
      rw [hIntrosortAddr]
      exact libcxx_std_introsort_u16_bundled_fnSpecAt xs depth true .full 0#16 stackNeed
        introsortSym bitsetSym partialSym insSym (by omega) (by omega)
        hMatchIntrosort hMatchBitset hMatchPartial hMatchIns
        hCodeIntrosort hVenIntrosort hCodeBitset hCodePartial hCodeIns
        hIntrosortAddr hBitsetAddr hPartialAddr hInsAddr
        hWeakIntrosort hWeakBitset hWeakPartial hWeakIns)

end VerifiedLibraries.Libcxx.Sort

end
