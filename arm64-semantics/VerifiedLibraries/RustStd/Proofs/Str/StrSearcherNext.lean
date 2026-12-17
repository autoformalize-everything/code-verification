/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.StrSearchPure
public import VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNew
public import VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNextLoop

import ProofLib.Solvers

/-!
# Crate-Emitted `<StrSearcher as Searcher>::next` Template (`VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNext`)

Verifies the canonical 197-instruction (`788 B`, zero live callees, zero live ROData relocations)
crate-emitted AArch64 monomorphization of
`<core::str::pattern::StrSearcher as core::str::pattern::Searcher>::next` in the `TwoWay` variant
for any `CodeAtom` satisfying `StrSearcherNextAtomOk`:

1. **`strSearcherNext_twoWay_abi_ok`**: placement-polymorphic `AbiCallOk` template theorem over
   `(strSearcherNextTwoWaySpec ...).toAbiSpec`;
2. **`strSearcherNext_twoWay_atom_ok`**: placement-polymorphic V2 `FnSpecAt` template theorem over
   `strSearcherNextTwoWaySpec` (requiring only `CodeAtomLoaded`, with zero veneer requirements).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Two-Way Entry Proof (`Head + 0x000`) -/

private theorem strSearcherNext_twoWay_canon_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hbody_addr : pl.atomAddr strSearcherNextCanonBodyAtom.id =
      pl.atomAddr strSearcherNextCanonHeadAtom.id + 0xc8#64)
    (sretPtr selfPtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hayBs needleBs : List (BitVec 8)) (st : Pure.TwoWaySearcherState) :
    AbiCallOk onExit (pl.atomAddr strSearcherNextCanonHeadAtom.id)
      (CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
       CodeAtomLoaded strSearcherNextCanonBodyAtom pl)
      (strSearcherNextTwoWaySpec sretPtr selfPtr dqHay dqNeedle hayBs needleBs st).toAbiSpec := by
  dsimp only [strSearcherNextTwoWaySpec, CallSpec.toAbiSpec, CallSpec.sret1, CallSig.sret,
    CallSig.readArgs, CallSig.readRets, CallSpec.a64]
  sym_open_inv as ⟨hsret, hself, hwf⟩
  change rb0.x8 = sretPtr at hsret
  change rb0.x0 = selfPtr at hself
  have hsp0 : rb0.sp.toNat % 16 = 0 := hsp
  have hsp_al0 := AtomSep.spAligned_of_mod16 hsp0
  sym_stack_alloc 48
  have hsp48 : 48 ≤ rb0.sp.toNat := hsp_bound
  stack_frame split (rb0.sp - 48#64) [16, 16, 16]
  rcases hwf with ⟨hhayLen, hneedLen, hneed_pos, hcrit_le, hper_pos, hper_le,
    hpos_le, hmem_wf, hhayBound, hneedBound, hlenSum64⟩
  dsimp only [TwoWaySearcherOwn]
  rw [hhayLen, hneedLen]
  norm_regs
  conv => arg 3; simp only [hsret, hself]
  -- Entry: save x29..x19, check tag == 1 (falls through), check position == hayBs.length (`+0x000..+0x028`)
  sym_steps to 0x028
  sym_branch hdone
  · -- Done: st.position = hayBs.length → `+0x080..+0x084` → `Body + 0x21c`
    have hpos_eq : st.position = hayBs.length := by
      have hnat := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.position < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hayBs.length < 2 ^ 64)] at hnat
      exact hnat
    stack_frame split sretPtr [8, 16]
    sym_steps to 0x084
    sym_step
    have hpc_ep : pl.atomAddr strSearcherNextCanonHeadAtom.id + 0x2e4#64 =
        pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x21c#64 := by
      rw [hbody_addr]; bv_solve
    rw [hpc_ep]
    sym_generalize_regs rbEp keeping [sp, x8, x9, x23, x24, x25, x26, x27, x28,
      v8, v9, v10, v11, v12, v13, v14, v15]
    refine Reaches.mono_pre ?_
      (strSearcherNext_epilogue_21c (tagVal := 2#64)
        (R := CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
              ptsToUninit (sretPtr + 8#64) 16 ∗
              ptsTo selfPtr .full (leBytes64 1#64) ∗
              ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
              ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
              ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
              ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
              ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 st.position)) ∗
              ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
              ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
              ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
              ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
              ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
              ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
              ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
              ptsTo st.hayPtr dqHay hayBs ∗
              ptsTo st.needlePtr dqNeedle needleBs)
        hsp0 hsp48 rbEp
        ⟨‹rbEp.sp = _›, by constructor <;> simp [*]⟩
        ‹rbEp.x8 = _› (by rw [‹rbEp.x9 = _›]; rfl) ?_)
    · dsimp only [strSearcherNextStackFrame]; sep_perm
    · intro rb' _
      refine Entails.trans (by sep_perm :
        _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
          (ptsTo sretPtr .full (leBytes64 2#64) ∗
           ptsToUninit (sretPtr + 8#64) 16 ∗
           ptsTo selfPtr .full (leBytes64 1#64) ∗
           ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
           ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
           ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
           ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
           ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 st.position)) ∗
           ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
           ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
           ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
           ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
           ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
           ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
           ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
           ptsTo st.hayPtr dqHay hayBs ∗
           ptsTo st.needlePtr dqNeedle needleBs)) ?_
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [Pure.twoWayNextPure, TwoWaySearcherOwn]
      simp only [hpos_eq, ↓reduceIte, SearchStepOwn_done, hhayLen, hneedLen]
      sep_perm
  · -- st.position < hayBs.length → check if needle fits (`+0x02c..+0x044`)
    have hpos_lt : st.position < hayBs.length := by
      have hne : BitVec.ofNat 64 st.position ≠ BitVec.ofNat 64 hayBs.length := beq_eq_false_iff_ne.mp hdone
      have : st.position ≠ hayBs.length := fun h => hne (by rw [h])
      omega
    have hneed_m1 : BitVec.ofNat 64 needleBs.length - 1#64 = BitVec.ofNat 64 (needleBs.length - 1) := by
      have : needleBs.length = (needleBs.length - 1) + 1 := by omega
      rw [this]; exact strSearcherNext_bv64_sub_one (by omega)
    have hend_bv : BitVec.ofNat 64 st.position + BitVec.ofNat 64 (needleBs.length - 1) =
        BitVec.ofNat 64 (st.position + (needleBs.length - 1)) :=
      strSearcherNext_bv64_add _ _
    sym_steps to 0x044
    rw [hneed_m1, hend_bv]
    sym_branch hnofit
    · -- Needle doesn't fit: `st.position + needleBs.length > hayBs.length` → `Body + 0x1cc`
      have hgt_hay : st.position + needleBs.length > hayBs.length := by
        simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : st.position + (needleBs.length - 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : hayBs.length < 2 ^ 64)] at hnofit
        omega
      have hpc_ceil : pl.atomAddr strSearcherNextCanonHeadAtom.id + 0x294#64 =
          pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x1cc#64 := by
        rw [hbody_addr]; bv_solve
      rw [hpc_ceil]
      sym_generalize_regs rbC keeping [sp, x0, x8, x9, x10, x11, x12,
        x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      refine Reaches.mono_pre ?_
        (strSearcherNext_ceil_entry_1cc (oldPos := BitVec.ofNat 64 st.position) (dqHay := dqHay)
          (R := CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                ptsTo selfPtr .full (leBytes64 1#64) ∗
                ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
                ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
                ptsTo st.needlePtr dqNeedle needleBs)
          hsp0 hsp48 (by omega) hhayBound (by omega) (Nat.le_refl _) rbC
          ⟨‹rbC.sp = _›, by constructor <;> simp [*]⟩
          ‹rbC.x0 = _› ‹rbC.x8 = _› ‹rbC.x9 = _› ‹rbC.x10 = _› ‹rbC.x11 = _› ‹rbC.x12 = _› ?_)
      · dsimp only [strSearcherNextStackFrame]; sep_perm
      · intro rb' _
        have hceil_len : Pure.ceilUtf8Boundary hayBs hayBs.length = hayBs.length := by
          unfold Pure.ceilUtf8Boundary; simp
        dsimp only []
        rw [hceil_len]
        refine Entails.trans (by sep_perm :
          _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
            (SearchStepOwn sretPtr (.reject st.position hayBs.length) ∗
             ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
             ptsTo st.hayPtr dqHay hayBs ∗
             ptsTo selfPtr .full (leBytes64 1#64) ∗
             ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
             ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
             ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
             ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
             ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
             ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
             ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
             ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
             ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
             ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
             ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
             ptsTo st.needlePtr dqNeedle needleBs)) ?_
        refine Entails.trans (sepConj_elim_right _ _) ?_
        dsimp only [Pure.twoWayNextPure, TwoWaySearcherOwn]
        simp only [show st.position ≠ hayBs.length by omega, hgt_hay, ↓reduceIte, hhayLen, hneedLen]
        sep_perm
    · -- Fits: `st.position + needleBs.length ≤ hayBs.length` → load fields & jump to `Body + 0x02c`
      have hfit : st.position + needleBs.length ≤ hayBs.length := by
        simp only [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : st.position + (needleBs.length - 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : hayBs.length < 2 ^ 64)] at hnofit
        omega
      have h18_20 :
          (ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
           ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset)) =
          ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period) ++ leBytes64 st.byteset) := by
        rw [strSearcherNext_split_pair8 (selfPtr + 0x18#64)]
        have : selfPtr + 0x18#64 + 8#64 = selfPtr + 0x20#64 := by bv_solve
        rw [this]
      sep_rw [h18_20]
      sym_steps to 0x074
      sym_step
      sep_rw [← h18_20]
      have hpc_body : pl.atomAddr strSearcherNextCanonHeadAtom.id + 0xf4#64 =
          pl.atomAddr strSearcherNextCanonBodyAtom.id + 0x02c#64 := by
        rw [hbody_addr]; bv_solve
      rw [hpc_body]
      -- `Body + 0x02c`: `cmp x10, x9; b.ne 0x1cc` (falls through since x10 == x9 == st.position)
      -- `Body + 0x034`: byteset lookup on `hayBs[st.position + needleBs.length - 1]`
      let lastIdx := st.position + (needleBs.length - 1)
      have hlastIdx_lt : lastIdx < hayBs.length := by omega
      have hlastIdx_eq : st.position + needleBs.length - 1 = lastIdx := by omega
      ptsTo_focus st.hayPtr lastIdx 1
      sep_rw [show ptsTo (st.hayPtr + BitVec.ofNat 64 lastIdx) dqHay (AtomSep.Pure.readSlice hayBs lastIdx 1) =
          ptsTo (st.hayPtr + BitVec.ofNat 64 lastIdx) dqHay [hayBs[lastIdx]'hlastIdx_lt] by
        rw [strSearcherNext_readSlice_one hlastIdx_lt]]
      sym_steps to 0x03c
      ptsTo_unfocus st.hayPtr
      sep_rw [show ptsTo st.hayPtr dqHay (AtomSep.Pure.writeSlice hayBs lastIdx [hayBs[lastIdx]'hlastIdx_lt]) =
          ptsTo st.hayPtr dqHay hayBs by rw [strSearcherNext_writeSlice_one]]
      have hmod_last : (BitVec.zeroExtend 64 (hayBs[lastIdx]'hlastIdx_lt)).toNat % 64 =
          (hayBs[lastIdx]'hlastIdx_lt).toNat % 64 := by
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
        have := (hayBs[lastIdx]'hlastIdx_lt).isLt
        rw [Nat.mod_eq_of_lt (by omega : (hayBs[lastIdx]'hlastIdx_lt).toNat < 2 ^ 64)]
      sym_branch hbit0
      · -- Bad-character shift (`Body + 0x000`): `!inByteset`
        have hin_false : (st.byteset >>> ((hayBs[lastIdx]'hlastIdx_lt).toNat % 64)).getLsbD 0 = false := by
          rw [hmod_last] at hbit0
          cases h : (st.byteset >>> ((hayBs[lastIdx]'hlastIdx_lt).toNat % 64)).getLsbD 0 <;> simp_all
        have hadd_pos : BitVec.ofNat 64 st.position + BitVec.ofNat 64 needleBs.length =
            BitVec.ofNat 64 (st.position + needleBs.length) :=
          strSearcherNext_bv64_add _ _
        sym_steps to 0x00c
        sym_branch hlong
        · rw [strSearcherNext_mem_cmn1_eq] at hlong
          sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
            x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre ?_
            (strSearcherNext_after_shift_020
              (oldPos := BitVec.ofNat 64 st.position + BitVec.ofNat 64 needleBs.length)
              (dqHay := dqHay) (origPos := st.position) (pos1 := st.position + needleBs.length)
              (R := CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                    ptsTo selfPtr .full (leBytes64 1#64) ∗
                    ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                    ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                    ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                    ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                    ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                    ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
                    ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                    ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                    ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                    ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                    ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
                    ptsTo st.needlePtr dqNeedle needleBs)
              hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) hfit rbSh
              ⟨‹rbSh.sp = _›, by constructor <;> simp [*]⟩
              ‹rbSh.x0 = _› ‹rbSh.x8 = _› (by rw [‹rbSh.x9 = _›, hadd_pos]) ‹rbSh.x10 = _›
              ‹rbSh.x11 = _› ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
          · dsimp only [strSearcherNextStackFrame]; sep_perm
          · intro rb' _
            let shifted := if st.position + needleBs.length + needleBs.length > hayBs.length
              then hayBs.length else st.position + needleBs.length
            let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
            refine Entails.trans (by sep_perm :
              _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                (SearchStepOwn sretPtr (.reject st.position rejectEnd) ∗
                 ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
                 ptsTo st.hayPtr dqHay hayBs ∗
                 ptsTo selfPtr .full (leBytes64 1#64) ∗
                 ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                 ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                 ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                 ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                 ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                 ptsTo (selfPtr + 0x38#64) .full (leBytes64 st.memory) ∗
                 ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                 ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                 ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                 ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                 ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
                 ptsTo st.needlePtr dqNeedle needleBs)) ?_
            refine Entails.trans (sepConj_elim_right _ _) ?_
            dsimp only [Pure.twoWayNextPure, TwoWaySearcherOwn]
            simp only [show st.position ≠ hayBs.length by omega,
              show ¬(st.position + needleBs.length > hayBs.length) by omega, ↓reduceIte,
              hlastIdx_eq, strSearcherNext_getD_eq_getElem hlastIdx_lt,
              hin_false, Bool.not_false, hlong, hhayLen, hneedLen]
            sep_perm
        · rw [strSearcherNext_mem_cmn1_eq] at hlong
          sym_steps to 0x020
          sym_generalize_regs rbSh keeping [sp, x0, x8, x9, x10, x11, x12, x13,
            x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
          refine Reaches.mono_pre ?_
            (strSearcherNext_after_shift_020
              (oldPos := BitVec.ofNat 64 st.position + BitVec.ofNat 64 needleBs.length)
              (dqHay := dqHay) (origPos := st.position) (pos1 := st.position + needleBs.length)
              (R := CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                    ptsTo selfPtr .full (leBytes64 1#64) ∗
                    ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                    ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                    ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                    ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                    ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                    ptsTo (selfPtr + 0x38#64) .full (leBytes64 0#64) ∗
                    ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                    ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                    ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                    ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                    ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
                    ptsTo st.needlePtr dqNeedle needleBs)
              hsp0 hsp48 hlenSum64 hhayBound hneed_pos (by omega) hfit rbSh
              ⟨‹rbSh.sp = _›, by constructor <;> simp [*]⟩
              ‹rbSh.x0 = _› ‹rbSh.x8 = _› (by rw [‹rbSh.x9 = _›, hadd_pos]) ‹rbSh.x10 = _›
              ‹rbSh.x11 = _› ‹rbSh.x12 = _› ‹rbSh.x13 = _› ?_)
          · dsimp only [strSearcherNextStackFrame]; sep_perm
          · intro rb' _
            let shifted := if st.position + needleBs.length + needleBs.length > hayBs.length
              then hayBs.length else st.position + needleBs.length
            let rejectEnd := Pure.ceilUtf8Boundary hayBs shifted
            refine Entails.trans (by sep_perm :
              _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                (SearchStepOwn sretPtr (.reject st.position rejectEnd) ∗
                 ptsTo (selfPtr + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rejectEnd)) ∗
                 ptsTo st.hayPtr dqHay hayBs ∗
                 ptsTo selfPtr .full (leBytes64 1#64) ∗
                 ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                 ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                 ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                 ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                 ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                 ptsTo (selfPtr + 0x38#64) .full (leBytes64 0#64) ∗
                 ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                 ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                 ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                 ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                 ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)) ∗
                 ptsTo st.needlePtr dqNeedle needleBs)) ?_
            refine Entails.trans (sepConj_elim_right _ _) ?_
            dsimp only [Pure.twoWayNextPure, TwoWaySearcherOwn]
            simp only [show st.position ≠ hayBs.length by omega,
              show ¬(st.position + needleBs.length > hayBs.length) by omega, ↓reduceIte,
              hlastIdx_eq, strSearcherNext_getD_eq_getElem hlastIdx_lt,
              hin_false, Bool.not_false, hlong, Bool.false_eq_true, hhayLen, hneedLen]
            sep_perm
      · -- In-byteset (`Body + 0x040..0x064`): compute `startI` and enter `strSearcherNext_right_loop_064`
        have hin_true : (st.byteset >>> ((hayBs[lastIdx]'hlastIdx_lt).toNat % 64)).getLsbD 0 = true := by
          rw [hmod_last] at hbit0
          cases h : (st.byteset >>> ((hayBs[lastIdx]'hlastIdx_lt).toNat % 64)).getLsbD 0 <;> simp_all
        let isLong := decide (st.memory = 0xffffffffffffffff#64)
        let startI := if isLong then st.critPos else max st.critPos st.memory.toNat
        have hstartI_ge : st.critPos ≤ startI := by
          dsimp only [startI]; split <;> omega
        have hstartI_le : startI ≤ needleBs.length := by
          dsimp only [startI, isLong]
          rcases hmem_wf with hm | hm
          · simp [hm, hcrit_le]
          · split <;> omega
        sym_steps to 0x064
        have hx19_startI :
            (if (st.memory + 1#64 == 0#64) = true
             then BitVec.ofNat 64 st.critPos
             else if decide (BitVec.ofNat 64 st.critPos < st.memory) = true
             then st.memory else BitVec.ofNat 64 st.critPos) = BitVec.ofNat 64 startI := by
          dsimp only [startI, isLong]
          rw [strSearcherNext_mem_cmn1_eq]
          by_cases hm : st.memory = 0xffffffffffffffff#64
          · simp [hm]
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.lt_def,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : st.critPos < 2 ^ 64)]
            by_cases hgt : st.critPos < st.memory.toNat
            · simp only [hgt, decide_true, ↓reduceIte, Nat.max_eq_right (by omega : st.critPos ≤ st.memory.toNat)]
              exact strSearcherNext_bv64_ofNat_toNat st.memory
            · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte,
                Nat.max_eq_left (by omega : st.memory.toNat ≤ st.critPos)]
        have hsub_per : BitVec.ofNat 64 needleBs.length - BitVec.ofNat 64 st.period =
            BitVec.ofNat 64 (needleBs.length - st.period) := by
          apply BitVec.eq_of_toNat_eq
          have hle : BitVec.ofNat 64 st.period ≤ BitVec.ofNat 64 needleBs.length := by
            rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
          rw [BitVec.toNat_sub_of_le hle]; simp only [BitVec.toNat_ofNat]; omega
        have hadd_per : BitVec.ofNat 64 st.period + BitVec.ofNat 64 st.position =
            BitVec.ofNat 64 (st.position + st.period) := by
          rw [strSearcherNext_bv64_add, Nat.add_comm]
        have hadd_end : BitVec.ofNat 64 st.position + BitVec.ofNat 64 needleBs.length =
            BitVec.ofNat 64 (st.position + needleBs.length) :=
          strSearcherNext_bv64_add _ _
        have hx9_eq :
            (BitVec.ofNat 64 st.position - BitVec.ofNat 64 st.critPos) + BitVec.ofNat 64 startI =
            BitVec.ofNat 64 (st.position + (startI - st.critPos)) := by
          have : BitVec.ofNat 64 startI = BitVec.ofNat 64 st.critPos + BitVec.ofNat 64 (startI - st.critPos) := by
            rw [strSearcherNext_bv64_add, Nat.add_sub_cancel' hstartI_ge]
          rw [this, ← BitVec.add_assoc, BitVec.sub_add_cancel, strSearcherNext_bv64_add]
        have hx19_add :
            BitVec.ofNat 64 st.position + BitVec.ofNat 64 startI =
            BitVec.ofNat 64 (st.position + startI) :=
          strSearcherNext_bv64_add _ _
        have hx20_eq :
            (if decide (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 startI) = true
             then 0#64
             else BitVec.ofNat 64 needleBs.length - BitVec.ofNat 64 startI) =
            BitVec.ofNat 64 (needleBs.length - startI) := by
          have hlo_f : decide (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 startI) = false := by
            simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : needleBs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : startI < 2 ^ 64)]
            omega
          rw [hlo_f]; simp only [Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have hle : BitVec.ofNat 64 startI ≤ BitVec.ofNat 64 needleBs.length := by
            rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
          rw [BitVec.toNat_sub_of_le hle]; simp only [BitVec.toNat_ofNat]; omega
        sym_generalize_regs rbR keeping [sp, x0, x1, x2, x3, x5, x6, x7, x8, x9, x10, x11, x12,
          x13, x14, x15, x16, x18, x19, x20, x23, x24, x25, x26, x27, x28,
          v8, v9, v10, v11, v12, v13, v14, v15]
        refine Reaches.mono_pre ?_
          (strSearcherNext_right_loop_064 (dqHay := dqHay) (dqNeedle := dqNeedle)
            (R := CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗
                  ptsTo selfPtr .full (leBytes64 1#64) ∗
                  ptsTo (selfPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
                  ptsTo (selfPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
                  ptsTo (selfPtr + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
                  ptsTo (selfPtr + 0x20#64) .full (leBytes64 st.byteset) ∗
                  ptsTo (selfPtr + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
                  ptsTo (selfPtr + 0x40#64) .full (leBytes64 st.memoryBack) ∗
                  ptsTo (selfPtr + 0x48#64) .full (leBytes64 st.hayPtr) ∗
                  ptsTo (selfPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayBs.length)) ∗
                  ptsTo (selfPtr + 0x58#64) .full (leBytes64 st.needlePtr) ∗
                  ptsTo (selfPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 needleBs.length)))
            hsp0 hsp48 hlenSum64 hhayBound hneedBound hneed_pos hcrit_le hper_pos hper_le
            hfit hmem_wf ?_
            (needleBs.length - startI) startI rbR hstartI_ge (by omega) rfl
            ⟨‹rbR.sp = _›, by constructor <;> simp [*]⟩
            ‹rbR.x0 = _› ‹rbR.x1 = _›
            (by rw [‹rbR.x2 = _›, hsub_per])
            (by rw [‹rbR.x3 = _›, hadd_per])
            ‹rbR.x5 = _› ‹rbR.x6 = _›
            (by rw [‹rbR.x7 = _›, hx19_startI])
            ‹rbR.x8 = _›
            (by rw [‹rbR.x9 = _›, hx19_startI, hx9_eq])
            ‹rbR.x10 = _› ‹rbR.x11 = _› ‹rbR.x12 = _› ‹rbR.x13 = _›
            (by rw [‹rbR.x14 = _›, hadd_end])
            ‹rbR.x15 = _› ‹rbR.x16 = _› ‹rbR.x18 = _›
            (by rw [‹rbR.x19 = _›, hx19_startI, hx19_add])
            (by rw [‹rbR.x20 = _›, hx19_startI, hx20_eq]))
        · dsimp only [strSearcherNextStackFrame]; sep_perm
        · intro rb' _
          dsimp only [Pure.twoWayNextPure, TwoWaySearcherOwn]
          simp only [show st.position ≠ hayBs.length by omega,
            show ¬(st.position + needleBs.length > hayBs.length) by omega, ↓reduceIte,
            hlastIdx_eq, strSearcherNext_getD_eq_getElem hlastIdx_lt,
            hin_true, Bool.not_true, Bool.false_eq_true, hhayLen, hneedLen]
          cases Pure.twoWayFindRightMismatch hayBs needleBs st.position startI with
          | some misI =>
            dsimp only []
            refine Entails.trans (by sep_perm :
              _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗ _) (sepConj_elim_right _ _)
          | none =>
            dsimp only []
            cases Pure.twoWayFindLeftMismatch hayBs needleBs st.position (if isLong then 0 else st.memory.toNat) st.critPos with
            | none =>
              dsimp only []
              refine Entails.trans (by sep_perm :
                _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗ _) (sepConj_elim_right _ _)
            | some _ =>
              dsimp only []
              refine Entails.trans (by sep_perm :
                _ ⊢ CodeAtomLoaded strSearcherNextCanonHeadAtom pl ∗ _) (sepConj_elim_right _ _)

/-! ## 2. Placement-Polymorphic Template Theorems (`AbiCallOk` & V2 `FnSpecAt`) -/

/-- Placement-polymorphic `AbiCallOk` template theorem for any crate's 197-instruction (`788 B`)
    `<core::str::pattern::StrSearcher as Searcher>::next` atom matching `StrSearcherNextAtomOk`. -/
theorem strSearcherNext_twoWay_abi_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (atom : CodeAtom) (hok : StrSearcherNextAtomOk atom)
    (sretPtr selfPtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hayBs needleBs : List (BitVec 8)) (st : Pure.TwoWaySearcherState) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strSearcherNextTwoWaySpec sretPtr selfPtr dqHay dqNeedle hayBs needleBs st).toAbiSpec := by
  let pl' := strSearcherNextTplPlacement pl atom.id
  have hhead_addr : pl'.atomAddr strSearcherNextCanonHeadAtom.id = pl.atomAddr atom.id := by
    simp [pl', strSearcherNextTplPlacement, strSearcherNextCanonHeadAtom]
  have hbody_addr : pl'.atomAddr strSearcherNextCanonBodyAtom.id =
      pl'.atomAddr strSearcherNextCanonHeadAtom.id + 0xc8#64 := by
    simp [pl', strSearcherNextTplPlacement, strSearcherNextCanonHeadAtom, strSearcherNextCanonBodyAtom,
      strSearcherNextCanonHeadAtomId, strSearcherNextCanonBodyAtomId]
  rw [← hhead_addr]
  exact AbiCallOk.mono_ctx (strSearcherNext_canon_entails hok)
    (strSearcherNext_twoWay_canon_ok onExit pl' hbody_addr
      sretPtr selfPtr dqHay dqNeedle hayBs needleBs st)

/-- Placement-polymorphic V2 `FnSpecAt` template theorem for any crate's 197-instruction (`788 B`)
    `<core::str::pattern::StrSearcher as Searcher>::next` atom matching `StrSearcherNextAtomOk`
    (zero live callees, zero veneer requirements). -/
theorem strSearcherNext_twoWay_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (hok : StrSearcherNextAtomOk atom)
    (sretPtr selfPtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hayBs needleBs : List (BitVec 8)) (st : Pure.TwoWaySearcherState)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (strSearcherNextTwoWaySpec sretPtr selfPtr dqHay dqNeedle hayBs needleBs st) :=
  fnSpecAt_of_abiCallOk
    (AbiCallOk.mono_ctx hcode
      (strSearcherNext_twoWay_abi_ok onExit pl atom hok
        sretPtr selfPtr dqHay dqNeedle hayBs needleBs st))

end VerifiedLibraries.RustStd

end
