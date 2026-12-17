/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Atoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Defs
import ProofLib.Arm64.V5
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.IntrosortOuter
import VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-!
# V5 Proof of `std::__1::__introsort<uint16_t*>`

Verifies `std::__1::__introsort<_ClassicAlgPolicy, std::__1::ranges::less, uint16_t*, true>`
(`397` insns, `frameSize = 96`, `1` 16-byte stack alloca, self-recursive with external calls to
`__bitset_partition`, `__insertion_sort_incomplete`, and `__partial_sort_impl`) on ProofLib V5
Tier 0 (`MidProg`) via depth-indexed `Arm64ProgLinkedDepth` and `wpProgCallN_introsort`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU16Decomp

/-! ## 1. Placement Retagging & Symbol-Map Pullback Helpers -/

private theorem introsort_retag_parts
    {atom : CodeAtom} {introsortSym bitsetSym partialSym insSym : String}
    (hMatch : isStdIntrosortU16Atom atom introsortSym bitsetSym partialSym insSym = true) :
    atom.bytes = stdIntrosortU16CanonAtom.bytes ∧
    atom.relocs = stdIntrosortU16CanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdIntrosortU16Id atom.id)
        (introsortSymMap introsortSym bitsetSym partialSym insSym)) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdIntrosortU16Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩

private theorem introsortSymMap_self (sI sB sP sN : String) :
    introsortSymMap sI sB sP sN stdIntrosortU16Sym = sI := by
  simp [introsortSymMap]

private theorem introsortSymMap_bitset (sI sB sP sN : String) :
    introsortSymMap sI sB sP sN stdBitsetPartitionU16Sym = sB := by
  unfold introsortSymMap
  have h1 : (stdBitsetPartitionU16Sym == stdIntrosortU16Sym) = false := by decide
  simp [h1]

private theorem introsortSymMap_partial (sI sB sP sN : String) :
    introsortSymMap sI sB sP sN stdPartialSortU16Sym = sP := by
  unfold introsortSymMap
  have h1 : (stdPartialSortU16Sym == stdIntrosortU16Sym) = false := by decide
  have h2 : (stdPartialSortU16Sym == stdBitsetPartitionU16Sym) = false := by decide
  simp [h1, h2]

private theorem introsortSymMap_ins (sI sB sP sN : String) :
    introsortSymMap sI sB sP sN stdInsertionSortU16Sym = sN := by
  unfold introsortSymMap
  have h1 : (stdInsertionSortU16Sym == stdIntrosortU16Sym) = false := by decide
  have h2 : (stdInsertionSortU16Sym == stdBitsetPartitionU16Sym) = false := by decide
  have h3 : (stdInsertionSortU16Sym == stdPartialSortU16Sym) = false := by decide
  simp [h1, h2, h3]

private theorem introsort_pullPlacement_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (sI sB sP sN : String) :
    (pullPlacement0 pl (sortIdMap1 canonStdIntrosortU16Id atomId)
      (introsortSymMap sI sB sP sN)).atomAddr stdIntrosortU16CanonAtom.id = pl.atomAddr atomId := by
  have hId : stdIntrosortU16CanonAtom.id = canonStdIntrosortU16Id := rfl
  rw [hId]
  simp [pullPlacement0, sortIdMap1]

private theorem introsort_pullPlacement_resolveSym (pl : LinkPlacement) (atomId : AtomId)
    (sI sB sP sN canonSym realSym : String)
    (hMap : introsortSymMap sI sB sP sN canonSym = realSym) :
    (pullPlacement0 pl (sortIdMap1 canonStdIntrosortU16Id atomId)
      (introsortSymMap sI sB sP sN)).resolveTarget (.sym canonSym true) 0 = pl.symAddr realSym := by
  change (pullPlacement0 pl (sortIdMap1 canonStdIntrosortU16Id atomId)
    (introsortSymMap sI sB sP sN)).symAddr canonSym + 0#64 = pl.symAddr realSym
  rw [BitVec.add_zero]
  simp only [pullPlacement0, hMap]

private theorem introsort_pullPlacement_undefWeak (pl : LinkPlacement) (atomId : AtomId)
    (sI sB sP sN canonSym realSym : String)
    (hMap : introsortSymMap sI sB sP sN canonSym = realSym) :
    (pullPlacement0 pl (sortIdMap1 canonStdIntrosortU16Id atomId)
      (introsortSymMap sI sB sP sN)).isUndefWeakTarget (.sym canonSym true) =
      pl.isUndefWeakTarget (.sym realSym true) := by
  simp only [pullPlacement0, LinkPlacement.isUndefWeakTarget, hMap]

/-! ## 2. Public `FnSpecAt` & `AbiCallOk` Contracts -/

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<uint16_t*>`, verified on ProofLib V5
    Tier 0 (`MidProg`) with depth-indexed self-recursion (`96 * (depth + 1) ≤ stackNeed`). -/
theorem libcxx_std_introsort_u16_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 16) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {atom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU16Atom atom introsortSym bitsetSym partialSym insSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr atom.id)
    (hWeakSelf : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false)
    (hBitset : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr bitsetSym) (stdBitsetPartitionU16Spec ys 0))
    (hPartial : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr partialSym) (stdPartialSortImplU16Spec ys 0))
    (hIns : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSym) (stdInsertionSortIncompleteU16Spec ys 0)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (stdIntrosortU16Spec xs depth leftmost dqSent sentVal stackNeed) := by
  let idMap := sortIdMap1 canonStdIntrosortU16Id atom.id
  let symMap := introsortSymMap introsortSym bitsetSym partialSym insSym
  let pl' := pullPlacement0 pl idMap symMap
  have ⟨hBytes, hRels, hAlign⟩ := introsort_retag_parts hMatch
  have hCanonId : atom.id = idMap stdIntrosortU16CanonAtom.id := by
    have hId : stdIntrosortU16CanonAtom.id = canonStdIntrosortU16Id := rfl
    rw [hId]; simp [idMap, sortIdMap1]
  have hCode' : ctx ⊢ CodeAtomLoaded stdIntrosortU16CanonAtom pl' :=
    Entails.trans hCode
      (codeAtomLoaded_of_retag0_match hCanonId rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdIntrosortU16CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0 hCanonId hRels)
  have hLookup1 : stdIntrosortU16_ccTable.lookup 1 = some (aapcs64CallConv 2 2 0 0 false) := by decide
  have hLookup2 : stdIntrosortU16_ccTable.lookup 2 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLookup3 : stdIntrosortU16_ccTable.lookup 3 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  have hLookup4 : stdIntrosortU16_ccTable.lookup 4 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr bitsetSym
    else if s == 1 then pl.symAddr insSym
    else if s == 2 then pl.atomAddr atom.id
    else pl.symAddr partialSym
  let extCalls : SymId → CallConvId → V4CallSpec SepProp → Prop := fun s cc sp =>
    (s = 0 ∧ cc = 1 ∧ ∃ ys : List (BitVec 16),
      sp = V4CallSpec.ofCallSpecExact 1 2 2 (stdBitsetPartitionU16Spec ys 0)) ∨
    (s = 1 ∧ cc = 2 ∧ ∃ ys : List (BitVec 16),
      sp = V4CallSpec.ofCallSpecExact 2 2 1 (stdInsertionSortIncompleteU16Spec ys 0)) ∨
    (s = 3 ∧ cc = 4 ∧ ∃ ys : List (BitVec 16),
      sp = V4CallSpec.ofCallSpecExact 4 3 1 (stdPartialSortImplU16Spec ys 0))
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr
      calls := extCalls
      callsInd := fun _ _ _ => False
      callConvs := stdIntrosortU16_ccTable }
  have hExtCalls : IntrosortExtCalls ext :=
    ⟨fun ys => Or.inl ⟨rfl, rfl, ys, rfl⟩,
     fun ys => Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩),
     fun ys => Or.inr (Or.inr ⟨rfl, rfl, ys, rfl⟩)⟩
  let stackOf : Nat → SymId → Nat := fun d s => if s == 2 then 96 * d else 0
  have hLinked : Arm64ProgLinkedDepth onExit ctx introsortProg ext stackOf .sysv :=
    arm64ProgLinkedDepth_single
      (hExt := by
        intro d s cId c sig sp hCall hLk hSig
        rcases hCall with ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, ys, rfl⟩ | ⟨rfl, rfl, ys, rfl⟩
        · dsimp only [ext] at hLk
          rw [hLookup1] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 2) (nRets := 2) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hBitset ys)
        · dsimp only [ext] at hLk
          rw [hLookup2] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 2) (nArgs := 2) (nRets := 1) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hIns ys)
        · dsimp only [ext] at hLk
          rw [hLookup4] at hLk; cases hLk
          simp [stackOf] at hSig
          subst hSig
          exact fnSpecAt_ofCallSpecExact (ccId := 4) (nArgs := 3) (nRets := 1) (sn := 0)
            (stackNeed := 0) rfl (Nat.le_refl 0) (hPartial ys))
      (hCc := hLookup3)
      (hLower := by
        intro d envCtx _ _ _ hEnvCalls
        have hLo := stdIntrosortU16_lowerSoundWith onExit pl' ctx envCtx (96 * d)
          (fun desc => stackOf d desc.sym) hCode' hVen'
          (by
            intro desc hMem
            simp only [stdIntrosortU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl <;> dsimp [stackOf] <;> omega)
          (by
            intro desc calleeCc sig spec hMem hLk hSig hCall
            simp only [stdIntrosortU16_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl
            · -- sym 0: __bitset_partition
              refine ⟨?_, ?_⟩
              · exact (introsort_pullPlacement_undefWeak pl atom.id
                  introsortSym bitsetSym partialSym insSym stdBitsetPartitionU16Sym bitsetSym
                  (introsortSymMap_bitset _ _ _ _)).trans hWeakBitset
              · have hSpec := hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdBitsetPartitionU16Sym true) 0 = ext.symAddr 0 :=
                  introsort_pullPlacement_resolveSym pl atom.id
                    introsortSym bitsetSym partialSym insSym stdBitsetPartitionU16Sym bitsetSym
                    (introsortSymMap_bitset _ _ _ _)
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdBitsetPartitionU16Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 1: __insertion_sort_incomplete
              refine ⟨?_, ?_⟩
              · exact (introsort_pullPlacement_undefWeak pl atom.id
                  introsortSym bitsetSym partialSym insSym stdInsertionSortU16Sym insSym
                  (introsortSymMap_ins _ _ _ _)).trans hWeakIns
              · have hSpec := hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdInsertionSortU16Sym true) 0 = ext.symAddr 1 :=
                  introsort_pullPlacement_resolveSym pl atom.id
                    introsortSym bitsetSym partialSym insSym stdInsertionSortU16Sym insSym
                    (introsortSymMap_ins _ _ _ _)
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdInsertionSortU16Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 2: self-recursive __introsort
              refine ⟨?_, ?_⟩
              · exact (introsort_pullPlacement_undefWeak pl atom.id
                  introsortSym bitsetSym partialSym insSym stdIntrosortU16Sym introsortSym
                  (introsortSymMap_self _ _ _ _)).trans hWeakSelf
              · have hSpec := hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdIntrosortU16Sym true) 0 = ext.symAddr 2 := by
                  refine (introsort_pullPlacement_resolveSym pl atom.id
                    introsortSym bitsetSym partialSym insSym stdIntrosortU16Sym introsortSym
                    (introsortSymMap_self _ _ _ _)).trans ?_
                  exact hSelfAddr
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdIntrosortU16Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec
            · -- sym 3: __partial_sort_impl
              refine ⟨?_, ?_⟩
              · exact (introsort_pullPlacement_undefWeak pl atom.id
                  introsortSym bitsetSym partialSym insSym stdPartialSortU16Sym partialSym
                  (introsortSymMap_partial _ _ _ _)).trans hWeakPartial
              · have hSpec := hEnvCalls 3 4 calleeCc sig spec hLk hSig hCall
                have hAddr : pl'.resolveTarget (.sym stdPartialSortU16Sym true) 0 = ext.symAddr 3 :=
                  introsort_pullPlacement_resolveSym pl atom.id
                    introsortSym bitsetSym partialSym insSym stdPartialSortU16Sym partialSym
                    (introsortSymMap_partial _ _ _ _)
                change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdPartialSortU16Sym true) 0)
                  (V4CallSpec.toCallSpec sig spec)
                rw [hAddr]; exact hSpec)
        have hEntryEq : pl'.atomAddr stdIntrosortU16CanonAtom.id = ext.symAddr 2 := by
          change pl'.atomAddr stdIntrosortU16CanonAtom.id = pl.atomAddr atom.id
          exact introsort_pullPlacement_atomAddr pl atom.id introsortSym bitsetSym partialSym insSym
        have hCcEq : stdIntrosortU16_cc = aapcs64CallConv 5 0 0 0 false := by decide
        have hSnEq : stdIntrosortU16_hints.frameSize + 96 * d = stackOf (d + 1) 2 := by
          dsimp [stdIntrosortU16_hints, stackOf]; omega
        simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget)
  let topSpec := stdIntrosortU16Spec xs depth leftmost dqSent sentVal stackNeed
  have hAbi : AbiCallOk onExit (ext.symAddr 2) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 5 0 0 0 false) (stackOf (depth + 1) 2)
        (V4CallSpec.ofCallSpecExact 3 5 0 topSpec)) .sysv := by
    refine abiCallOk_of_wpProgCallN_noTpidr hLinked (depth + 1) hLookup3
      (callConvToCallSig?_aapcs64C 5 0 (stackOf (depth + 1) 2) .sysv (by omega) (by omega)) ?_
    intro args
    dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, topSpec, stdIntrosortU16Spec,
      CallSpec.fn5_void]
    refine matchGprList_elim 5 args _
      (fun a => wpProgCallN arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
        (fun o _ => onExit o) (depth + 1) 2 3 a
        (fun rets => matchGprList 5 a fun xs_1 => matchGprList 0 rets fun _ =>
          ∃ₛ sorted, ⌜sorted.Perm xs ∧ sorted.Pairwise (· ≤ ·)⌝ ∗
            ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) .full (u16ListBytes sorted) ∗
            (if leftmost = true then emp
              else ptsTo (CallSpec.a64 (xs_1.map AbiVal.gpr) 0 - 2#64) dqSent (Arm64.leBytes16 sentVal))))
      fun argVals hLen => ?_
    rcases argVals with _ | ⟨first, _ | ⟨last, _ | ⟨comp, _ | ⟨aDepth, _ | ⟨lmVal, _ | _⟩⟩⟩⟩⟩
    all_goals try (simp at hLen)
    dsimp only [List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, matchGprList]
    refine pure_sepConj_elim_left fun ⟨hLast, hDepthEq, hLm, hSentLe⟩ => ?_
    subst hDepthEq
    have hWp := wpProgCallN_introsort (onExit := onExit) hExtCalls depth
      xs first last comp lmVal leftmost dqSent sentVal depth emp
      (Nat.le_refl depth) hDepth hLast hLm hSentLe
    refine Entails.trans (by sep_perm) (Entails.trans hWp ?_)
    refine wpProgCallN_mono_k arm64V4Arch .erased introsortProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) (depth + 1) ?_ 2 3 _
    intro rets
    change (⌜rets = []⌝ ∗ _) ⊢ _
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [matchGprList]
    refine sepExists_elim fun sorted => ?_
    refine pure_sepConj_elim_left fun hSort => ?_
    refine Entails.trans ?_ (sepExists_intro _ sorted)
    exact pure_sepConj_intro_left hSort (by sep_perm)
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 3) (nArgs := 5) (nRets := 0)
    (sn := stackNeed) (stackNeed := stackOf (depth + 1) 2) (spec := topSpec)
    rfl (by dsimp [stackOf]; exact hStack) hAbi

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<uint16_t*>`, derived in 1 line from
    `libcxx_std_introsort_u16_fnSpecAt`. -/
theorem libcxx_std_introsort_u16_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 16)) (depth : Nat) (leftmost : Bool)
    (dqSent : Dfrac) (sentVal : BitVec 16) (stackNeed : Nat)
    (introsortSym : String := stdIntrosortU16Sym)
    (bitsetSym : String := stdBitsetPartitionU16Sym)
    (partialSym : String := stdPartialSortU16Sym)
    (insSym : String := stdInsertionSortU16Sym)
    {atom : CodeAtom}
    (hDepth : depth < 2 ^ 64)
    (hStack : 96 * (depth + 1) ≤ stackNeed)
    (hMatch : isStdIntrosortU16Atom atom introsortSym bitsetSym partialSym insSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr atom.id)
    (hWeakSelf : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakBitset : pl.isUndefWeakTarget (.sym bitsetSym true) = false)
    (hWeakPartial : pl.isUndefWeakTarget (.sym partialSym true) = false)
    (hWeakIns : pl.isUndefWeakTarget (.sym insSym true) = false)
    (hBitset : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr bitsetSym) (stdBitsetPartitionU16Spec ys 0))
    (hPartial : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr partialSym) (stdPartialSortImplU16Spec ys 0))
    (hIns : ∀ ys : List (BitVec 16),
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSym) (stdInsertionSortIncompleteU16Spec ys 0)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stdIntrosortU16Spec xs depth leftmost dqSent sentVal stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_u16_fnSpecAt xs depth leftmost dqSent sentVal stackNeed
      introsortSym bitsetSym partialSym insSym hDepth hStack hMatch hCode hVen hSelfAddr
      hWeakSelf hWeakBitset hWeakPartial hWeakIns hBitset hPartial hIns)

end

end VerifiedLibraries.Libcxx.Sort
