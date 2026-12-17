/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimalSound
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Contracts
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParseWpV4

/-!
# `core::num::imp::dec2flt::decimal_seq::parse_decimal_seq` (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParse`)

Verifies `core::num::dec2flt::decimal_seq::parse_decimal_seq` (`parse_decimal_seq_atom_ok`,
`parse_decimal_seq_sym_ok`) in `RustStdAtoms` against `pureParseDecimalSeq` and `DecimalSeqAt`
via ProofLib V4.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

private theorem dec2fltMemsetAtom_eq : dec2fltMemsetAtom = memsetAtom := rfl
private theorem dec2fltMemcpyAtom_eq : dec2fltMemcpyAtom = memcpyAtom := rfl

private theorem readCallConvArgs_ccSret2 (rb : MachineRegs) :
    readCallConvArgs ccSret2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl

/-! ## `parse_decimal_seq` (`848` B stack) -/

/-- Contract for `core::num::dec2flt::decimal_seq::parse_decimal_seq(s) -> DecimalSeq`. -/
@[expose] def parseDecimalSeqSpec (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 848
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 62 ∧ sretPtr.toNat + 784 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 784 ∗
    ptsTo slicePtr dq bs
  post := fun _ _ =>
    DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
    ptsTo slicePtr dq bs ∗
    ⌜(pureParseDecimalSeq bs).WF⌝

#derive_abi_frames parseDecimalSeqSpec

/-- `parse_decimal_seqAtom` satisfies `parseDecimalSeqSpec`. -/
theorem parse_decimal_seq_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : Dec2FltDecimalPlacement pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr parseDecimalSeqAtom.id)
      (CodeAtomLoaded dec2fltMemsetAtom pl ∗
       CodeAtomLoaded dec2fltMemcpyAtom pl ∗
       CodeAtomLoaded parseDecimalSeqAtom pl)
      (parseDecimalSeqSpec sretPtr slicePtr dq bs) := by
  let ctx : SepProp :=
    CodeAtomLoaded dec2fltMemsetAtom pl ∗
    CodeAtomLoaded dec2fltMemcpyAtom pl ∗
    CodeAtomLoaded parseDecimalSeqAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 16 ∧
          (spec = memsetUninitV4Spec ∨ ∃ oldBs : List (BitVec 8), spec = memsetV4Spec oldBs)) ∨
        (sym = 1 ∧ cc = 16 ∧
          ∃ prefixBs : List (BitVec 8), spec = memcpyUninitTrailingPadV4Spec prefixBs 3)
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        ⌜args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
          bs.length < 2 ^ 62 ∧ sretPtr.toNat + 784 ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 784 ∗
        ptsTo slicePtr dq bs
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        DecimalSeqAt sretPtr .full (pureParseDecimalSeq bs) ∗
        ptsTo slicePtr dq bs ∗
        ⌜(pureParseDecimalSeq bs).WF⌝ }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr parseDecimalSeqAtom.id) ctx envCtx
        ccSret2 848 .sysv parseDecimalSeq_l2 := by
    refine parseDecimalSeq_lower_l2 onExit pl ctx envCtx hpl
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)) ?_ ?_
    · intro spec hcall
      dsimp only [envCtx] at hcall
      rcases hcall with ⟨_, _, rfl | ⟨oldBs, rfl⟩⟩ | ⟨h01, _, _⟩
      · refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [dec2fltMemsetAtom_eq]
        exact memsetUninit_fnSpecAt_of_abiCallOk (memset_uninit_sym_ok hpl.sym_memset)
      · refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [dec2fltMemsetAtom_eq]
        exact memset_fnSpecAt_of_abiCallOk oldBs (memset_sym_ok oldBs hpl.sym_memset)
      · cases h01
    · intro spec hcall
      dsimp only [envCtx] at hcall
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, ⟨prefixBs, rfl⟩⟩
      · cases h10
      · refine Entails.trans (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)) ?_
        rw [dec2fltMemcpyAtom_eq]
        exact memcpyUninitTrailingPad_fnSpecAt_of_abiCallOk prefixBs 3
          (fun srcBs => memcpy_uninit_sym_ok .full srcBs hpl.sym_memcpy)
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr (U := SepProp) (stSpec := shallowStateOfSep)
    (rv := { entry := parseDecimalSeq_l2.entry, bodyBlocks := [], exits := [] })
    (pre := fun ab args w =>
      args = [.int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 sretPtr] ∧
      bs.length < 2 ^ 62 ∧ sretPtr.toNat + 784 ≤ 2 ^ 64 ∧
      w = ⟨memStateEmpty,
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs ∗ allocaRes parseDecimalSeq_l2.allocas ab⟩)
    (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
    (Nat.le_refl 848) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    dsimp only [parseDecimalSeqSpec, v4Spec]
    rw [readCallConvArgs_ccSret2]
    refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hbs_lt, hsret_va, _⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro ⟨by rw [hx0, hx1, hx8], hbs_lt, hsret_va⟩) (Entails.refl _))
  · intro _ _
    dsimp only [parseDecimalSeqSpec, v4Spec]
    exact sepConj_elim_right _ _
  · intro args ab
    dsimp only [v4Spec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hargs, hbs_lt, hsret_va⟩ => ?_
    refine Entails.trans ?_
      (sepExists_intro _ ⟨memStateEmpty,
        ptsToUninit sretPtr 784 ∗ ptsTo slicePtr dq bs ∗ allocaRes parseDecimalSeq_l2.allocas ab⟩)
    refine pure_sepConj_intro_left ⟨hargs, hbs_lt, hsret_va, rfl⟩ ?_
    rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
    dsimp only
    sep_perm
  · intro args ab w0 ⟨hargs, hbs_lt, hsret_va, hw0⟩
    subst hargs hw0
    dsimp only [v4Spec]
    refine regionLiftTerm_of_wpFnTerm_sep ?_
    exact Entails.trans
      (parseDecimalSeq_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
        (fun oldBs => Or.inl ⟨rfl, rfl, Or.inr ⟨oldBs, rfl⟩⟩)
        (fun prefixBs => Or.inr ⟨rfl, rfl, ⟨prefixBs, rfl⟩⟩)
        sretPtr slicePtr dq bs hbs_lt hsret_va)
      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } parseDecimalSeq_l2 ab
        (fun _ => Entails.refl _)
        (fun _ => pure_elim fun h => h.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seq17parse_decimal_seq"]
theorem parse_decimal_seq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltDecimalPlacement pl)
    (hctx : ctx ⊢
      CodeAtomLoaded dec2fltMemsetAtom pl ∗
      CodeAtomLoaded dec2fltMemcpyAtom pl ∗
      CodeAtomLoaded parseDecimalSeqAtom pl)
    (sretPtr slicePtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seq17parse_decimal_seq")
      ctx (parseDecimalSeqSpec sretPtr slicePtr dq bs) := by
  rw [hpl.sym_parse_decimal_seq]
  exact AbiCallOk.mono_ctx hctx (parse_decimal_seq_atom_ok onExit pl hpl sretPtr slicePtr dq bs)

end VerifiedLibraries.RustStd

end
