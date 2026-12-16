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
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltRoundV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltDecimalV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltRightShiftV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltRightShiftWpV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLeftShiftV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLeftShiftWpV4

/-!
# `core::num::imp::dec2flt::decimal_seq` Bigint Fallback (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltDecimal`)

Verifies the `DecimalSeq` fallback routines in `RustStdAtoms` against their pure models in
`VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltDecimal` via ProofLib V4:
1. `DecimalSeq::round` (`decimal_seq_round_atom_ok`, `decimal_seq_round_sym_ok`).
2. `DecimalSeq::right_shift` (`decimal_seq_right_shift_atom_ok`, `decimal_seq_right_shift_sym_ok`).
3. `DecimalSeq::left_shift` (`decimal_seq_left_shift_atom_ok`, `decimal_seq_left_shift_sym_ok`).
   (Shared atoms, `DecimalSeqAt`, and 8-lane SWAR helpers live in
   `VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase`, re-exported publicly here;
   `parse_decimal_seq` is verified in `VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParse`.)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

private theorem readCallConvArgs_cc1_1 (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvRets_cc1_1 (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvArgs_cc2_0 (rb : MachineRegs) :
    readCallConvArgs cc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

/-! ## 1. `DecimalSeq::round` (`0` B stack) -/

/-- Contract for `DecimalSeq::round(&self)` (`0` B stack, read-only over `DecimalSeqAt`). -/
@[expose] def decimalRoundSpec (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr dq ds
  post := fun _ rb' =>
    ⌜rb'.x0 = pureDecimalRound ds⌝ ∗
    DecimalSeqAt ptr dq ds

#derive_abi_frames decimalRoundSpec

/-- `decSeqRoundAtom` satisfies `decimalRoundSpec`. -/
theorem decimal_seq_round_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) :
    AbiCallOk onExit
      (pl.atomAddr decSeqRoundAtom.id)
      (CodeAtomLoaded decSeqRoundAtom pl)
      (decimalRoundSpec ptr dq ds) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 ptr] ∧ ds.WF⌝ ∗ DecimalSeqAt ptr dq ds
      post := fun _ rets =>
        ⌜rets = [.int .w64 (pureDecimalRound ds)]⌝ ∗ DecimalSeqAt ptr dq ds }
  have hLower := decSeqRound_lower_l2 onExit pl (CodeAtomLoaded decSeqRoundAtom pl) envCtx
    (Entails.refl _)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec)
    (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [decimalRoundSpec, v4Spec]
    rw [readCallConvArgs_cc1_1]
    refine pure_sepConj_elim_left fun ⟨hx0, hwf⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro ⟨by rw [hx0], hwf⟩) (Entails.refl _))
  · intro _ rb'
    dsimp only [decimalRoundSpec, v4Spec]
    rw [readCallConvRets_cc1_1]
    refine pure_sepConj_elim_left fun hret => ?_
    have hx0' : rb'.x0 = pureDecimalRound ds := by
      injection hret with h1
      injection h1
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro hx0') (Entails.refl _))
  · intro tp args ab
    dsimp only [v4Spec]
    have halloc : allocaRes decSeqRound_l2.allocas ab = emp := rfl
    rw [halloc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hargs, hwf⟩ => ?_
    subst hargs
    refine Entails.trans (by sep_perm : DecimalSeqAt ptr dq ds ∗ emp ⊢ DecimalSeqAt ptr dq ds) ?_
    exact Entails.trans
      (decSeqRound_wp_ok envCtx { tlsBase := tp } ab (fun out _ => onExit out) ptr dq ds hwf)
      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } decSeqRound_l2 ab
        (fun _ => Entails.refl _)
        (fun _ => pure_elim fun h => h.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq5round"]
theorem decimal_seq_round_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltDecimalPlacement pl)
    (hctx : ctx ⊢ CodeAtomLoaded decSeqRoundAtom pl)
    (ptr : BitVec 64) (dq : Dfrac) (ds : PureDecSeq) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq5round")
      ctx (decimalRoundSpec ptr dq ds) := by
  rw [hpl.sym_round]
  exact AbiCallOk.mono_ctx hctx (decimal_seq_round_atom_ok onExit pl ptr dq ds)

/-! ## 2. `DecimalSeq::right_shift` (`16` B stack) -/

/-- Contract for `DecimalSeq::right_shift(&mut self, shift)` (`16` B stack, `1 ≤ shift ≤ 60`). -/
@[expose] def decimalRightShiftSpec (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 shift ∧ 1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr .full ds
  post := fun _ _ =>
    DecimalSeqAt ptr .full (pureDecimalRightShift ds shift) ∗
    ⌜(pureDecimalRightShift ds shift).WF⌝

#derive_abi_frames decimalRightShiftSpec

/-- `decSeqRightShiftAtom` satisfies `decimalRightShiftSpec`. -/
theorem decimal_seq_right_shift_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) :
    AbiCallOk onExit
      (pl.atomAddr decSeqRightShiftAtom.id)
      (CodeAtomLoaded decSeqRightShiftAtom pl)
      (decimalRightShiftSpec ptr ds shift) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args =>
        ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] ∧
          1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗ DecimalSeqAt ptr .full ds
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        (DecimalSeqAt ptr .full (pureDecimalRightShift ds shift) ∗
         ⌜(pureDecimalRightShift ds shift).WF⌝) }
  have hLower := decSeqRightShift_lower_l2 onExit pl (CodeAtomLoaded decSeqRightShiftAtom pl) envCtx
    (Entails.refl _)
  refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr (U := SepProp) (stSpec := shallowStateOfSep)
    (rv := { entry := decSeqRightShift_l2.entry, bodyBlocks := [], exits := [] })
    (pre := fun _ args w =>
      args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] ∧
      1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF ∧ w = ⟨memStateEmpty, DecimalSeqAt ptr .full ds⟩)
    (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
    (Nat.le_refl 16) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
  · intro rb
    dsimp only [decimalRightShiftSpec, v4Spec]
    rw [readCallConvArgs_cc2_0]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hs1, hs60, hwf⟩ => ?_
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (pure_intro ⟨by rw [hx0, hx1], hs1, hs60, hwf⟩) (Entails.refl _))
  · intro _ _
    dsimp only [decimalRightShiftSpec, v4Spec]
    exact sepConj_elim_right _ _
  · intro args ab
    dsimp only [v4Spec]
    have halloc : allocaRes decSeqRightShift_l2.allocas ab = emp := rfl
    rw [halloc, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hargs, hs1, hs60, hwf⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ ⟨memStateEmpty, DecimalSeqAt ptr .full ds⟩)
    refine pure_sepConj_intro_left ⟨hargs, hs1, hs60, hwf, rfl⟩ ?_
    rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
    exact sepConj_elim_left _ _
  · intro args ab w0 ⟨hargs, hs1, hs60, hwf, hw0⟩
    subst hargs hw0
    refine regionLiftTerm_of_wpFnTerm_sep ?_
    exact Entails.trans
      (decSeqRightShift_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        ptr ds shift hs1 hs60 hwf)
      (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } decSeqRightShift_l2 ab
        (fun _ => Entails.refl _)
        (fun _ => pure_elim fun h => h.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq11right_shift"]
theorem decimal_seq_right_shift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltDecimalPlacement pl)
    (hctx : ctx ⊢ CodeAtomLoaded decSeqRightShiftAtom pl)
    (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq11right_shift")
      ctx (decimalRightShiftSpec ptr ds shift) := by
  rw [hpl.sym_right_shift]
  exact AbiCallOk.mono_ctx hctx (decimal_seq_right_shift_atom_ok onExit pl ptr ds shift)

/-! ## 3. `DecimalSeq::left_shift` (`16` B stack) -/

/-- Contract for `DecimalSeq::left_shift(&mut self, shift)` (`16` B stack, `1 ≤ shift ≤ 60`). -/
@[expose] def decimalLeftShiftSpec (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 shift ∧ 1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗
    DecimalSeqAt ptr .full ds
  post := fun _ _ =>
    DecimalSeqAt ptr .full (pureDecimalLeftShift ds shift) ∗
    ⌜(pureDecimalLeftShift ds shift).WF⌝

#derive_abi_frames decimalLeftShiftSpec

/-- `decSeqLeftShiftAtom` satisfies `decimalLeftShiftSpec`. -/
theorem decimal_seq_left_shift_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) :
    AbiCallOk onExit
      (pl.atomAddr decSeqLeftShiftAtom.id)
      (CodeAtomLoaded decSeqLeftShiftAtom pl ∗
       RODataAtomLoaded leftShiftOffs270Atom pl ∗
       RODataAtomLoaded leftShiftDigits271Atom pl)
      (decimalLeftShiftSpec ptr ds shift) := by
  let roCtx : SepProp :=
    RODataAtomLoaded leftShiftOffs270Atom pl ∗ RODataAtomLoaded leftShiftDigits271Atom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr leftShiftOffs270Atom.id
        else pl.atomAddr leftShiftDigits271Atom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args =>
        ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] ∧
          1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗
        (roCtx ∗ DecimalSeqAt ptr .full ds)
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        (DecimalSeqAt ptr .full (pureDecimalLeftShift ds shift) ∗
         ⌜(pureDecimalLeftShift ds shift).WF⌝) }
  have hLower := decSeqLeftShift_lower_l2 onExit pl (CodeAtomLoaded decSeqLeftShiftAtom pl) envCtx
    (Entails.refl _) rfl rfl
  have hWithRo :
      AbiCallOk onExit (pl.atomAddr decSeqLeftShiftAtom.id)
        (CodeAtomLoaded decSeqLeftShiftAtom pl)
        (AbiSpec.withPersCtx roCtx (decimalLeftShiftSpec ptr ds shift)) := by
    refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidr (U := SepProp) (stSpec := shallowStateOfSep)
      (rv := { entry := decSeqLeftShift_l2.entry, bodyBlocks := [], exits := [] })
      (pre := fun _ args w =>
        args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 shift)] ∧
        1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF ∧
        w = ⟨memStateEmpty,
          RODataAtomLoaded leftShiftOffs270Atom pl ∗
          RODataAtomLoaded leftShiftDigits271Atom pl ∗
          DecimalSeqAt ptr .full ds⟩)
      (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
      (Nat.le_refl 16) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
    · intro rb
      dsimp only [AbiSpec.withPersCtx, decimalLeftShiftSpec, v4Spec]
      rw [readCallConvArgs_cc2_0]
      refine Entails.trans (by sep_perm :
          roCtx ∗ ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 shift ∧ 1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗
            DecimalSeqAt ptr .full ds ⊢
          ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 shift ∧ 1 ≤ shift ∧ shift ≤ 60 ∧ ds.WF⌝ ∗
            (roCtx ∗ DecimalSeqAt ptr .full ds)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hs1, hs60, hwf⟩ => ?_
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono (pure_intro ⟨by rw [hx0, hx1], hs1, hs60, hwf⟩) (Entails.refl _))
    · intro _ _
      dsimp only [AbiSpec.withPersCtx, decimalLeftShiftSpec, v4Spec]
      exact sepConj_elim_right _ _
    · intro args ab
      dsimp only [v4Spec, roCtx]
      have halloc : allocaRes decSeqLeftShift_l2.allocas ab = emp := rfl
      rw [halloc, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hs1, hs60, hwf⟩ => ?_
      refine Entails.trans ?_
        (sepExists_intro _ ⟨memStateEmpty,
          RODataAtomLoaded leftShiftOffs270Atom pl ∗
          RODataAtomLoaded leftShiftDigits271Atom pl ∗
          DecimalSeqAt ptr .full ds⟩)
      refine pure_sepConj_intro_left ⟨hargs, hs1, hs60, hwf, rfl⟩ ?_
      rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
      dsimp only
      exact Entails.trans (sepConj_elim_left _ _) (by sep_perm)
    · intro args ab w0 ⟨hargs, hs1, hs60, hwf, hw0⟩
      subst hargs hw0
      refine regionLiftTerm_of_wpFnTerm_sep ?_
      exact Entails.trans
        (decSeqLeftShift_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          pl ptr ds shift hs1 hs60 hwf rfl rfl)
        (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } decSeqLeftShift_l2 ab
          (fun _ => Entails.refl _)
          (fun _ => pure_elim fun h => h.elim)
          (fun _ _ h => h) _)
  exact AbiCallOk.mono_ctx (by dsimp only [roCtx]; sep_perm) (AbiCallOk.absorb_pers_ctx hWithRo)

@[fn_spec "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq10left_shift"]
theorem decimal_seq_left_shift_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : Dec2FltDecimalPlacement pl)
    (hctx : ctx ⊢
      CodeAtomLoaded decSeqLeftShiftAtom pl ∗
      RODataAtomLoaded leftShiftOffs270Atom pl ∗
      RODataAtomLoaded leftShiftDigits271Atom pl)
    (ptr : BitVec 64) (ds : PureDecSeq) (shift : Nat) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq10left_shift")
      ctx (decimalLeftShiftSpec ptr ds shift) := by
  rw [hpl.sym_left_shift]
  exact AbiCallOk.mono_ctx hctx (decimal_seq_left_shift_atom_ok onExit pl ptr ds shift)

end VerifiedLibraries.RustStd

end
