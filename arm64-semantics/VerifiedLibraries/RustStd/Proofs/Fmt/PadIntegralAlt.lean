/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralV4

/-!
# `core::fmt::Formatter::pad_integral` With Arbitrary `ALTERNATE` Flag (`{:#}`)

Extends `VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral` to drop the
`flags &&& 0x800000#32 = 0#32` (`ALTERNATE = 0`) precondition so callers formatting integers
under `{:#}` can invoke `Formatter::pad_integral` directly.

When `ALTERNATE` (bit 23) is set and `prefix.len = 0`, `Formatter::pad_integral` branches to
`+0xc0`, skips counting the empty prefix, and passes `(prefix.ptr, 0)` to `write_prefix`, which
tail-calls `vt.writeStrFn(dataPtr, prefix.ptr, 0)` when `prefix.ptr ≠ 0` (e.g., `1#64` from
`<usize as Display>::fmt`) before emitting `digits`. Under `EmptyWriteNeutral vt.onWrite s digits`,
this produces the exact same `vt.onWrite s digits s' failed` postcondition as the non-alternate path.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

public section

/-- Condition under which an empty `write_str("")` prefix write (emitted by `Formatter::pad_integral`
    when `ALTERNATE` bit 23 is set) preserves `onWrite` for `digits`:
    empty writes fail only when writing `digits` would fail with the same state, and succeeding
    empty writes compose transparently with writing `digits`. -/
@[expose] def EmptyWriteNeutral {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (s : σ) (digits : List (BitVec 8)) : Prop :=
  ∀ (s0 : σ) (f0 : Bool), onWrite s [] s0 f0 →
    (f0 = true → onWrite s digits s0 true) ∧
    (f0 = false → ∀ s' f, onWrite s0 digits s' f → onWrite s digits s' f)

theorem EmptyWriteNeutral.of_noop {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {s : σ} {digits : List (BitVec 8)}
    (h : ∀ s0 f0, onWrite s [] s0 f0 → s0 = s ∧ f0 = false) :
    EmptyWriteNeutral onWrite s digits := by
  intro s0 f0 h0
  rcases h s0 f0 h0 with ⟨rfl, rfl⟩
  exact ⟨fun hf => Bool.noConfusion hf, fun _ _ _ h1 => h1⟩

/-! ## `Formatter::pad_integral` Specification (Any `ALTERNATE` Bit) -/

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    fast path (`SIGN_PLUS` bit 21 = 0, `width = 0#16`, `w1 = 1#32`, `x3 = 0#64`), supporting
    both `ALTERNATE = 0` and `ALTERNATE = 1` (any bit 23 of `flags`). -/
@[expose] def padIntegralAltSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max 48 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x3 = 0#64 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s digits s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

end

#derive_abi_frames padIntegralAltSpec

/-! ## Private Shallow Memory Models & Bitwise Helpers -/

private theorem flags_bit21_zero_and {flags : BitVec 32}
    (h21 : flags &&& 0x200000#32 = 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = 0#32 := by
  have htr : (BitVec.zeroExtend 64 flags &&& 0x200000#64).truncate 32 = flags &&& 0x200000#32 := by
    bv_solve
  rw [htr, h21]

private theorem flags_bit23_ne_zero {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 ≠ 0#32) :
    (BitVec.zeroExtend 64 flags &&& 0x800000#64 != 0#64) = true := by
  have htr : BitVec.zeroExtend 64 flags &&& 0x800000#64 =
      BitVec.zeroExtend 64 (flags &&& 0x800000#32) := by
    bv_solve
  rw [htr]
  apply bne_iff_ne.mpr
  intro h
  apply h23
  have h2 := congrArg (BitVec.truncate 32) h
  simpa using h2

private theorem bit0_and_ne_zero_of_trunc32 {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) != 0#64) = b := by
  have hbit : (x &&& 1#64) = BitVec.zeroExtend 64 (x.truncate 32 &&& 1#32) := by bv_solve
  rw [hbit, h]
  cases b <;> decide

private theorem vtable_slot_nw {vtPtr : BitVec 64} (hb : vtPtr.toNat + 0x20 ≤ 2 ^ 64) :
    (vtPtr + 0x18#64).toNat + 8 ≤ 2 ^ 64 := by
  have hadd : (vtPtr + 0x18#64).toNat = vtPtr.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vtPtr.toNat + 24 < 2 ^ 64; omega)]
    rfl
  omega

private def padIntegralAltMem (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) : MemState :=
  memState2
    ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ (formatterBytes dataPtr vtPtr flags width prec)
    ⟨.immut .discarded, ⟨vtPtr + 0x18#64, 8⟩⟩ (leBytes64 writeStrFn)

private theorem padIntegralAltMem_wellSized (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | _ + 2 => simp at h

private theorem padIntegralAltMem_load_flags (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w32 ⟨0, 16, 4⟩ =
      .int .w32 flags := by
  refine loadVal_w32_eq ?_
  simp [padIntegralAltMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralAltMem_load_width (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w16 ⟨0, 20, 2⟩ =
      .int .w16 width := by
  refine loadVal_w16_eq ?_
  simp [padIntegralAltMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralAltMem_load_dataPtr (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨0, 0, 8⟩ =
      .int .w64 dataPtr := by
  refine loadVal_w64_eq ?_
  simp [padIntegralAltMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralAltMem_load_vtPtr (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨0, 8, 8⟩ =
      .int .w64 vtPtr := by
  refine loadVal_w64_eq ?_
  simp [padIntegralAltMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralAltMem_load_writeStrFn (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralAltMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨1, 0, 8⟩ =
      .int .w64 writeStrFn := by
  refine loadVal_w64_eq ?_
  simp [padIntegralAltMem, memState2, memStateOfEntries, MemState.readSlice, leBytes64]

private def writePrefixEmptySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (s : σ) : AbiSpec where
  stackNeed := Nat.max 48 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧
      rb.x2.truncate 32 = 0xffffffff#32 ∧ rb.x4 = 0#64⌝ ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ∃ₛ failed0 : Bool, ∃ₛ s0 : σ,
      ⌜((failed0 = false ∧ s0 = s) ∨ vt.onWrite s [] s0 failed0) ∧
        rb'.x0.truncate 32 = (if failed0 then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s0 failed0

private theorem write_prefix_empty_str_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (dataPtr : BitVec 64) (s : σ)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      ctx (writePrefixEmptySpec vt dataPtr s) := by
  let writeStrEmptyV4Spec (prefPtr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 dataPtr, .int .w64 prefPtr, .int .w64 0#64]⌝ ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ∃ₛ failed0 : Bool, ∃ₛ s0 : σ,
        ⌜vt.onWrite s [] s0 failed0 ∧
          (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed0 then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s0 failed0
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun fnPtr cc spec =>
      fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ ∃ prefPtr, spec = writeStrEmptyV4Spec prefPtr
  }
  have hLower := writePrefixFull_lower_l2 (onExit := onExit) pl ctx envCtx
    (vt.stackNeed - 48) 0 vt.stackNeed (Nat.zero_le _) (by omega) hcode_wp
    (fun _ _ _ _ hCall => by rcases hCall with ⟨_, hcc, _⟩; simp [ccId_gpr] at hcc)
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨rfl, _, prefPtr, rfl⟩
      exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
        (fun rb => by
          dsimp only [writeStrEmptyV4Spec, fmtWriteStrSpec, readCallConvArgs, cc3_1,
            aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          rw [ptsTo_nil, emp_sepConj]
          refine sepConj_mono_left _ (pure_elim fun heq => ?_)
          injection heq with h0 hrest
          injection hrest with h1 hrest2
          injection hrest2 with h2 _
          injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
          exact pure_intro ⟨h0, h1, h2, by simp; omega⟩)
        (fun rb rb' => by
          dsimp only [writeStrEmptyV4Spec, fmtWriteStrSpec, readCallConvRets, cc3_1,
            aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          rw [ptsTo_nil, emp_sepConj]
          exact Entails.refl _)
        (vt.hwrite_str dataPtr prefPtr .full [] s))
  let abiSpec := writePrefixEmptySpec vt dataPtr s
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 5 1
    pre := fun args =>
      ctx ∗
      ⌜(args.getD 0 (.int .w64 0#64)).as64 = dataPtr ∧
        (args.getD 1 (.int .w64 0#64)).as64 = vt.vtablePtr ∧
        (args.getD 2 (.int .w64 0#64)).as64.truncate 32 = 0xffffffff#32 ∧
        (args.getD 4 (.int .w64 0#64)).as64 = 0#64 ∧
        ∃ x0 x1 x2 x3 x4 : BitVec 64,
          args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4]⌝ ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      ∃ₛ failed0 : Bool, ∃ₛ s0 : σ,
        ⌜((failed0 = false ∧ s0 = s) ∨ vt.onWrite s [] s0 failed0) ∧
          (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed0 then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s0 failed0
  }
  let abiSpecCtx : AbiSpec := {
    stackNeed := abiSpec.stackNeed
    pre := fun rb => ctx ∗ abiSpec.pre rb
    post := abiSpec.post
  }
  have hokCtx : AbiCallOk onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      ctx abiSpecCtx := by
    refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) rfl
      (hStack := by
        dsimp only [abiSpecCtx, abiSpec, writePrefixEmptySpec]
        simp only [Nat.max_def]; split <;> omega)
      (hPre := fun rb => by
        dsimp only [abiSpecCtx, abiSpec, writePrefixEmptySpec, v4Spec,
          readCallConvArgs, cc5_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun ⟨h0, h1, h2, h4⟩ =>
          pure_intro ⟨h0, h1, h2, h4, rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rfl⟩)))
      (hPost := fun _ rb' => by
        dsimp only [abiSpecCtx, abiSpec, writePrefixEmptySpec, v4Spec,
          readCallConvRets, cc5_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        exact Entails.refl _)
      hLower ?_
    intro args ab
    dsimp only [v4Spec]
    rw [sepConj_comm ctx _, sepConj_assoc]
    refine pure_sepConj_elim_left ?_
    rintro ⟨hx0, hx1, hw2, hx4, x0, x1, x2, x3, x4, rfl⟩
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.as64] at hx0 hx1 hw2 hx4
    subst x0; subst x1; subst x4
    let mem0 := memStateSingleImmut .discarded (vt.vtablePtr + 0x18#64) (leBytes64 vt.writeStrFn)
    let world0 : WorldState SepProp := { mem := mem0, user := vt.recv dataPtr s false }
    have hWs0 : mem0.WellSized :=
      memStateSingleImmut_wellSized .discarded (vt.vtablePtr + 0x18#64) (leBytes64 vt.writeStrFn)
    have hVtSlotNw : (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64 :=
      vtable_slot_nw vt.hvtable_bound
    have hLoadWs : mem0.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 vt.writeStrFn := by
      refine loadVal_w64_eq ?_
      simp [mem0, memStateSingleImmut, memStateOfEntries, MemState.readSlice, leBytes64]
    have hPack : (vt.recv dataPtr s false ∗ ctx) ⊢
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp) := by
      refine Entails.trans (sepConj_mono_right _ vt.hvtable_slot) ?_
      change _ ⊢ ((ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
        vt.recv dataPtr s false) ∗ emp
      sep_perm
    refine Entails.trans hPack ?_
    -- Block 0 -> Block 3
    wp_erased_steps
    simp only [BitVec.zero_or, hw2, show ((0xffffffff#32 + 1#32) == 0#32) = true by decide,
      ↓reduceIte]
    -- Block 3: check x3 == 0#64
    wp_erased_steps
    by_cases hx3 : x3 = 0#64
    · simp only [hx3, beq_self_eq_true, ↓reduceIte]
      -- Block 5: return 0#64
      wp_erased_steps
      change ((ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
        vt.recv dataPtr s false) ∗ emp ⊢ _
      refine Entails.trans (Q := vt.recv dataPtr s false) ?_ ?_
      · refine Entails.trans (sepConj_elim_left _ emp) (sepConj_elim_right _ _)
      · refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ s)
        exact pure_sepConj_intro_left ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩ (Entails.refl _)
    · have hbeq : (x3 == 0#64) = false := beq_false_of_ne hx3
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      -- Block 4: load writeStrFn and tail-call write_str(dataPtr, x3, 0)
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 0) rfl hVtSlotNw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
      rw [hLoadWs]
      wp_erased_steps
      refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (spec := writeStrEmptyV4Spec x3) (F := emp)
        rfl ⟨rfl, rfl, x3, rfl⟩
        (by
          dsimp only [writeStrEmptyV4Spec]
          change ((ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
            vt.recv dataPtr s false) ∗ emp ⊢ _
          refine Entails.trans (Q := vt.recv dataPtr s false ∗ emp) ?_ ?_
          · refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) (Entails.refl _)
          · exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [BitVec.zero_or]) (Entails.refl _)))
        fun retVals => ?_
      dsimp only [writeStrEmptyV4Spec]
      change (_ ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun failed0 => sepExists_elim fun s0 => ?_
      refine Entails.trans ?_ (sepExists_intro _ failed0)
      refine Entails.trans ?_ (sepExists_intro _ s0)
      refine sepConj_mono_left _ (pure_elim fun ⟨hw0, hr0⟩ => pure_intro ⟨Or.inr hw0, hr0⟩)
  intro rb cap hsp hcap
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
  dsimp only [abiSpecCtx]
  sep_perm

public section

/-- Atom-level verification of `core::fmt::Formatter::pad_integral` supporting both
    `ALTERNATE = 0` and `ALTERNATE = 1`. -/
theorem pad_integral_alt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 → EmptyWriteNeutral vt.onWrite s digits)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralAltSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  by_cases hf23 : flags &&& 0x800000#32 = 0#32
  · -- Non-alternate fast path (`ALTERNATE = 0`): delegate directly to `pad_integral_atom_ok`.
    have hbase := pad_integral_atom_ok onExit pl ctx vt
      fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s hcode_pad hcode_wp hven_wp
    intro rb cap hsp hcap
    have hcap' : (padIntegralSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s).stackNeed ≤ cap := by
      dsimp only [padIntegralSpec, padIntegralAltSpec] at hcap ⊢
      have h160 : 160 ≤ 112 + Nat.max 48 vt.stackNeed :=
        Nat.add_le_add_left (Nat.le_max_left 48 vt.stackNeed) 112
      have hvt : vt.stackNeed ≤ 112 + Nat.max 48 vt.stackNeed :=
        Nat.le_trans (Nat.le_max_right 48 vt.stackNeed) (Nat.le_add_left _ 112)
      exact Nat.le_trans (Nat.max_le.mpr ⟨h160, hvt⟩) hcap
    refine Reaches.mono_pre ?_ (hbase rb cap hsp hcap')
    dsimp only [padIntegralAltSpec, padIntegralSpec]
    ipm enter as [hctx, hregs, hstk, [pure h, hfmt, hdig, hrecv]]
    ipm frame!
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      by omega, by omega, h.2.2.2.2.2.2.2.2, hf23⟩
  · -- Alternate path (`ALTERNATE = 1`, bit 23 = 1) via `padIntegral_l2`.
    have hEmpty' := hEmpty hf23
    let wpV4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 5 1
      pre := fun args =>
        ⌜(args.getD 0 (.int .w64 0#64)).as64 = dataPtr ∧
          (args.getD 1 (.int .w64 0#64)).as64 = vt.vtablePtr ∧
          (args.getD 2 (.int .w64 0#64)).as64.truncate 32 = 0xffffffff#32 ∧
          (args.getD 4 (.int .w64 0#64)).as64 = 0#64⌝ ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ∃ₛ failed0 : Bool, ∃ₛ s0 : σ,
          ⌜((failed0 = false ∧ s0 = s) ∨ vt.onWrite s [] s0 failed0) ∧
            ∃ rv : BitVec 64, rets = [.int .w64 rv] ∧
              rv.truncate 32 = (if failed0 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s0 failed0
    }
    let writeStrV4Spec (s0 : σ) : V4CallSpec SepProp := {
      cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 dataPtr, .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
        ptsTo digitsPtr ddq digits ∗
        vt.recv dataPtr s0 false
      post := fun _ rets =>
        ptsTo digitsPtr ddq digits ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s0 digits s' failed ∧
            (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    }
    let envCtx : Arm64EnvCtx := {
      symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 5 1 ∧ spec = wpV4Spec
      callsInd := fun fnPtr cc spec =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ ∃ s0, spec = writeStrV4Spec s0
    }
    have hLower := padIntegral_lower_l2 (onExit := onExit) pl ctx envCtx
      (Nat.max 48 vt.stackNeed) (Nat.max 48 vt.stackNeed) vt.stackNeed
      (Nat.le_refl _)
      (Nat.le_trans (Nat.le_max_right 48 vt.stackNeed) (Nat.le_add_left _ 112))
      hcode_pad hven_wp
      (fun sig spec hSig hCall => by
        rcases hCall with ⟨_, _, rfl⟩
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        have hId : rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId =
            rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id := rfl
        rw [hId]
        exact fnSpecAt_of_abiCallOk_v4 (abiSpec := writePrefixEmptySpec vt dataPtr s)
          hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [wpV4Spec, writePrefixEmptySpec, readCallConvArgs, cc5_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            exact Entails.refl _)
          (fun rb rb' => by
            dsimp only [wpV4Spec, writePrefixEmptySpec, readCallConvRets, cc5_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            refine sepExists_elim fun failed0 => sepExists_elim fun s0 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed0)
            refine Entails.trans ?_ (sepExists_intro _ s0)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw0, hr0⟩ => pure_intro ?_)
            exact ⟨hw0, rb'.x0, rfl, hr0⟩)
          (write_prefix_empty_str_atom_ok onExit pl ctx vt dataPtr s hcode_wp))
      (fun sig fnPtr spec hSig hCall => by
        rcases hCall with ⟨rfl, _, s0, rfl⟩
        exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvArgs, cc3_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun ⟨heq, hbnd⟩ => ?_)
            injection heq with h0 hrest
            injection hrest with h1 hrest2
            injection hrest2 with h2 _
            injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
            exact pure_intro ⟨h0, h1, h2, hbnd⟩)
          (fun rb rb' => by
            dsimp only [writeStrV4Spec, fmtWriteStrSpec, readCallConvRets, cc3_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            exact Entails.refl _)
          (vt.hwrite_str dataPtr digitsPtr ddq digits s0))
    let abiSpec := padIntegralAltSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s
    let v4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 6 1
      pre := fun args =>
        ctx ∗
        ⌜(args.getD 0 (.int .w64 0#64)).as64 = fmtPtr ∧
          (args.getD 1 (.int .w64 0#64)).as64.truncate 32 = 1#32 ∧
          (args.getD 3 (.int .w64 0#64)).as64 = 0#64 ∧
          (args.getD 4 (.int .w64 0#64)).as64 = digitsPtr ∧
          (args.getD 5 (.int .w64 0#64)).as64 = BitVec.ofNat 64 digits.length ∧
          fmtPtr.toNat % 8 = 0 ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧
          ∃ x0 x1 x2 x3 x4 x5 : BitVec 64,
            args = [.int .w64 x0, .int .w64 x1, .int .w64 x2,
                    .int .w64 x3, .int .w64 x4, .int .w64 x5]⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo digitsPtr ddq digits ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s digits s' failed ∧
            (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    }
    let abiSpecCtx : AbiSpec := {
      stackNeed := abiSpec.stackNeed
      pre := fun rb => ctx ∗ abiSpec.pre rb
      post := abiSpec.post
    }
    have hokCtx : AbiCallOk onExit
        (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
        ctx abiSpecCtx := by
      refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) rfl
        (hStack := Nat.le_refl _)
        (hPre := fun rb => by
          dsimp only [abiSpecCtx, abiSpec, padIntegralAltSpec, v4Spec,
            readCallConvArgs, cc6_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun h => pure_intro ?_))
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2,
            rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rfl⟩)
        (hPost := fun _ rb' => by
          dsimp only [abiSpecCtx, abiSpec, padIntegralAltSpec, v4Spec,
            readCallConvRets, cc6_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        hLower ?_
      intro args ab
      dsimp only [v4Spec]
      rw [sepConj_comm ctx _, sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      rintro ⟨hx0, hw1, hx3, hx4, hx5, hfmt_al, hfmt_bnd, hdig_bnd, hf21,
        x0, x1, x2, x3, x4, x5, rfl⟩
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.as64] at hx0 hw1 hx3 hx4 hx5
      subst x0; subst x3; subst x4; subst x5
      let mem0 := padIntegralAltMem fmtPtr dataPtr vt.vtablePtr vt.writeStrFn fdq flags 0#16 prec
      let world0 : WorldState SepProp :=
        { mem := mem0, user := ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false }
      have hWs0 : mem0.WellSized :=
        padIntegralAltMem_wellSized fmtPtr dataPtr vt.vtablePtr vt.writeStrFn fdq flags 0#16 prec
      have hVtSlotNw : (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64 :=
        vtable_slot_nw vt.hvtable_bound
      have hPack :
          ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false) ∗ ctx) ⊢
          (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp) := by
        refine Entails.trans (sepConj_mono_right _ vt.hvtable_slot) ?_
        change _ ⊢ ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
          (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false)) ∗ emp
        sep_perm
      refine Entails.trans hPack ?_
      -- Block 0: load flags at [fmtPtr + 16], ALTERNATE = 1 -> Block 4
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 16) rfl hfmt_bnd hWs0 rfl (by change 16 + 4 ≤ 24; decide) ?_
      rw [padIntegralAltMem_load_flags]
      wp_erased_steps
      have h21_and := flags_bit21_zero_and hf21
      have h23_ne := flags_bit23_ne_zero hf23
      simp only [BitVec.zero_or, h21_and, hw1, h23_ne, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, show ((1#32 : BitVec 32) != 0#32) = true from rfl,
        show BitVec.zeroExtend 64 (0xffffffff#32 : BitVec 32) = 0xffffffff#64 from rfl]
      -- Block 4 -> Block 5 -> Block 9 -> Block 12
      wp_erased_steps
      simp only [BitVec.zero_or, show ((32#64 : BitVec 64).ule 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      simp only [beq_self_eq_true, ↓reduceIte]
      wp_erased_steps
      wp_erased_steps
      -- Block 12: load width = 0#16 at [fmtPtr + 20] -> uge true -> Block 2
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 20) rfl hfmt_bnd hWs0 rfl (by change 20 + 2 ≤ 24; decide) ?_
      rw [padIntegralAltMem_load_width]
      wp_erased_steps
      simp only [show BitVec.zeroExtend 64 (0#16 : BitVec 16) = 0#64 from rfl,
        show ∀ x : BitVec 64, (0#64 : BitVec 64).ule x = true from fun x => by simp [BitVec.ule],
        ↓reduceIte]
      -- Block 2: load dataPtr, vtPtr, call write_prefix(dataPtr, vtPtr, 0xffffffff, x2, 0)
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 0) rfl hfmt_bnd hWs0 (by simp) (by change 0 + 8 ≤ 24; decide) ?_
      rw [padIntegralAltMem_load_dataPtr]
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 8) rfl hfmt_bnd hWs0 rfl (by change 8 + 8 ≤ 24; decide) ?_
      rw [padIntegralAltMem_load_vtPtr]
      wp_erased_steps
      refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
        (spec := wpV4Spec)
        (F' := Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsTo digitsPtr ddq digits)
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [wpV4Spec]
          change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
          refine Entails.trans (Q := vt.recv dataPtr s false ∗
              (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsTo digitsPtr ddq digits))
            (by sep_perm) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [BitVec.zero_or]) (Entails.refl _)))
        fun retVals => ?_
      dsimp only [wpV4Spec]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun failed0 => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun s0 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      rintro ⟨hw0, rv, rfl, hr0⟩
      wp_erased_steps
      rw [bit0_and_ne_zero_of_trunc32 hr0]
      cases failed0 with
      | true =>
        -- Block 14: return [1#64] with vt.onWrite s digits s0 true
        simp only [↓reduceIte]
        have hw_err : vt.onWrite s digits s0 true := by
          rcases hw0 with ⟨habs, _⟩ | hw0
          · exact Bool.noConfusion habs
          · exact (hEmpty' s0 true hw0).1 rfl
        wp_erased_steps
        change vt.recv dataPtr s0 true ∗
          ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
            ptsTo digitsPtr ddq digits) ⊢ _
        refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s0 true) ?_ ?_
        · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (affine_elim _)))) ?_
          sep_perm
        · refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ true)
          refine Entails.trans ?_ (sepExists_intro _ s0)
          exact pure_sepConj_intro_left ⟨hw_err, rfl⟩ (Entails.refl _)
      | false =>
        -- Block 3: load writeStrFn and tail-call write_str(dataPtr, digitsPtr, digits.length) from s0
        simp only [Bool.false_eq_true, ↓reduceIte]
        let world1 : WorldState SepProp :=
          { mem := mem0, user := ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s0 false }
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
          (by change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
                (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s0 false)) ∗ emp
              sep_perm) ?_
        wp_erased_steps
        refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
          (oid := 1) (off := 0) rfl hVtSlotNw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
        rw [padIntegralAltMem_load_writeStrFn]
        wp_erased_steps
        refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (spec := writeStrV4Spec s0)
          (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          rfl ⟨rfl, rfl, s0, rfl⟩
          (by
            dsimp only [writeStrV4Spec]
            change ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
              (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s0 false)) ∗ emp ⊢ _
            refine Entails.trans (Q := (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s0 false) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec)) ?_ ?_
            · refine Entails.trans (sepConj_elim_left _ emp) ?_
              refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (affine_elim _))) ?_
              sep_perm
            · exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [BitVec.zero_or, hdig_bnd]) (Entails.refl _)))
          fun retVals2 => ?_
        dsimp only [writeStrV4Spec]
        change (_ ∗ _) ⊢ _
        refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digitsPtr ddq digits ∗
              (∃ₛ failed : Bool, ∃ₛ s' : σ,
                ⌜vt.onWrite s0 digits s' failed ∧
                  (retVals2.getD 0 (.int .w64 0#64)).as64.truncate 32 =
                    (if failed then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s' failed)) (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
        refine Entails.trans ?_ (sepExists_intro _ failed)
        refine Entails.trans ?_ (sepExists_intro _ s')
        refine sepConj_mono_left _ (pure_elim fun ⟨hw1, hr1⟩ => pure_intro ⟨?_, hr1⟩)
        rcases hw0 with ⟨_, rfl⟩ | hw0
        · exact hw1
        · exact (hEmpty' s0 false hw0).2 rfl s' failed hw1
    intro rb cap hsp hcap
    apply Reaches.dupl_pers (C := ctx)
    refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
    dsimp only [abiSpecCtx]
    sep_perm

/-- Symbol-level `AbiCallOk` for `_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral`
    supporting both `ALTERNATE = 0` and `ALTERNATE = 1`. -/
theorem pad_integral_alt_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 → EmptyWriteNeutral vt.onWrite s digits)
    (hsym : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
      ctx
      (padIntegralAltSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  rw [hsym]
  exact pad_integral_alt_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hEmpty hcode_pad hcode_wp hven_wp

end

end VerifiedLibraries.RustStd
