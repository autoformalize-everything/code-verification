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

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegral
import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralV4

/-!
# Signed & Generalized Unpadded `core::fmt::Formatter::pad_integral`

Backwards-compatible companion to `WritePrefix.lean` and `PadIntegral.lean`:

1. `FmtWriteStrCharVtable`: extends `FmtWriteVtable` with the `write_char` vtable slot at
   `vtablePtr + 0x20` for ASCII characters (`ch.toNat < 0x80`).
2. `write_prefix_signed_atom_ok`: verifies `Formatter::pad_integral::write_prefix` for both
   non-negative (`w2 = 0xffffffff#32`) and negative (`w2 = 0x2d#32`, emitting `'-'`) sign
   characters when `x3 = 0#64` (empty radix prefix, arbitrary `x4`).
3. `pad_integral_unpadded_atom_ok`: generalizes `pad_integral_atom_ok` to allow arbitrary
   `(x2, x3)` radix-prefix arguments when `ALTERNATE` (bit 23) is clear, using only
   `FmtWriteVtable`.
4. `pad_integral_signed_atom_ok`: verifies `Formatter::pad_integral` for both non-negative
   (`w1 = 1#32`) and negative (`w1 = 0#32`, writing `'-'` before digits) signed integers when
   `SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`, and arbitrary `(x2, x3)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

public section

/-! ## 1. `core::fmt::Write::write_char` Callback Contract & Vtable Extension -/

/-- AAPCS64 specification for a `core::fmt::Write::write_char` vtable method on an ASCII
    character (`ch.toNat < 0x80`): writes `[ch.truncate 8]`, updates receiver state
    `recv dataPtr s false` to `recv dataPtr s' failed` satisfying
    `onWrite s [ch.truncate 8] s' failed`, and returns `w0 = 0#32` (`Ok`) or `w0 = 1#32` (`Err`). -/
@[expose] def fmtWriteCharSpec {σ : Type} (stackNeed : Nat)
    (recv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (dataPtr : BitVec 64) (ch : BitVec 32) (s : σ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1.truncate 32 = ch⌝ ∗
    recv dataPtr s false
  post := fun _ rb' =>
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onWrite s [ch.truncate 8] s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      recv dataPtr s' failed

#derive_abi_frames fmtWriteCharSpec

/-- Callback bundle extending `FmtWriteVtable` with the `write_char` method at
    `vtablePtr + 0x20` for ASCII characters (`ch.toNat < 0x80`). -/
structure FmtWriteStrCharVtable (onExit : ProcessOutcome → Prop) (ctx : SepProp) (σ : Type)
    extends FmtWriteVtable onExit ctx σ where
  writeCharFn        : BitVec 64
  writeCharStackNeed : Nat
  hvtable_char_bound : vtablePtr.toNat + 0x28 ≤ 2 ^ 64
  hvtable_char_slot  : ctx ⊢ ptsTo (vtablePtr + 0x20#64) .discarded (leBytes64 writeCharFn)
  hwrite_char        : ∀ (dataPtr : BitVec 64) (ch : BitVec 32) (s : σ),
    ch.toNat < 0x80 →
    AbiCallOk onExit writeCharFn ctx
      (fmtWriteCharSpec writeCharStackNeed recv onWrite dataPtr ch s)

theorem FmtWriteStrCharVtable.char_slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {σ : Type} (vt : FmtWriteStrCharVtable onExit ctx σ) :
    (vt.vtablePtr + 0x20#64).toNat % 8 = 0 := by
  have hb := vt.hvtable_char_bound
  have ha := vt.hvtable_align
  have hadd : (vt.vtablePtr + 0x20#64).toNat = vt.vtablePtr.toNat + 32 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 32 < 2 ^ 64; omega)]
    rfl
  omega

/-- State-transition relation for `Formatter::pad_integral` with signedness flag `isNonNeg`:
    when `isNonNeg = true`, writes `digits` directly; when `isNonNeg = false`, writes `'-'`
    (`0x2d#8`) via `write_char` and, on success, writes `digits` via `write_str`. -/
@[expose] def PadIntegralSignedRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (isNonNeg : Bool) (digits : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  if isNonNeg then
    onWrite s digits s_out failed
  else
    (failed = true ∧ onWrite s [0x2d#8] s_out true) ∨
    ∃ s_mid : σ, onWrite s [0x2d#8] s_mid false ∧ onWrite s_mid digits s_out failed

@[simp]
theorem PadIntegralSignedRel_true {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (digits : List (BitVec 8)) (s s_out : σ) (failed : Bool) :
    PadIntegralSignedRel onWrite true digits s s_out failed ↔
      onWrite s digits s_out failed := by
  simp [PadIntegralSignedRel]

end

/-! ## 2. Private Shallow Memory Models & Bitwise Helpers -/

private theorem flags_bit23_zero_and {flags : BitVec 32}
    (h23 : flags &&& 0x800000#32 = 0#32) :
    BitVec.zeroExtend 64 flags &&& 0x800000#64 = 0#64 := by
  have htr : BitVec.zeroExtend 64 flags &&& 0x800000#64 =
      BitVec.zeroExtend 64 (flags &&& 0x800000#32) := by
    bv_solve
  rw [htr, h23]; rfl

private theorem bit0_and_eq_zero_of_trunc32 {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) == 0#64) = !b := by
  have hbit : (x &&& 1#64) = BitVec.zeroExtend 64 (x.truncate 32 &&& 1#32) := by bv_solve
  rw [hbit, h]
  cases b <;> decide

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

private theorem vtable_char_slot_nw {vtPtr : BitVec 64} (hb : vtPtr.toNat + 0x28 ≤ 2 ^ 64) :
    (vtPtr + 0x20#64).toNat + 8 ≤ 2 ^ 64 := by
  have hadd : (vtPtr + 0x20#64).toNat = vtPtr.toNat + 32 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vtPtr.toNat + 32 < 2 ^ 64; omega)]
    rfl
  omega

private def padIntegralSignedMem (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) : MemState :=
  memState2
    ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ (formatterBytes dataPtr vtPtr flags width prec)
    ⟨.immut .discarded, ⟨vtPtr + 0x18#64, 8⟩⟩ (leBytes64 writeStrFn)

private theorem padIntegralSignedMem_wellSized (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | 1 => simp at h; rcases h with ⟨rfl, rfl⟩; rfl
  | _ + 2 => simp at h

private theorem padIntegralSignedMem_load_flags (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w32 ⟨0, 16, 4⟩ =
      .int .w32 flags := by
  refine loadVal_w32_eq ?_
  simp [padIntegralSignedMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralSignedMem_load_width (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w16 ⟨0, 20, 2⟩ =
      .int .w16 width := by
  refine loadVal_w16_eq ?_
  simp [padIntegralSignedMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralSignedMem_load_dataPtr (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨0, 0, 8⟩ =
      .int .w64 dataPtr := by
  refine loadVal_w64_eq ?_
  simp [padIntegralSignedMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralSignedMem_load_vtPtr (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨0, 8, 8⟩ =
      .int .w64 vtPtr := by
  refine loadVal_w64_eq ?_
  simp [padIntegralSignedMem, memState2, memStateOfEntries, MemState.readSlice,
    formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem padIntegralSignedMem_load_writeStrFn (fmtPtr dataPtr vtPtr writeStrFn : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    (padIntegralSignedMem fmtPtr dataPtr vtPtr writeStrFn fdq flags width prec).loadVal .w64 ⟨1, 0, 8⟩ =
      .int .w64 writeStrFn := by
  refine loadVal_w64_eq ?_
  simp [padIntegralSignedMem, memState2, memStateOfEntries, MemState.readSlice, leBytes64]

public section

/-! ## 3. Signed `Formatter::pad_integral::write_prefix` -/

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral::write_prefix` when the
    radix prefix pointer is null (`x3 = 0#64`, arbitrary `x4`), handling both non-negative
    (`w2 = 0xffffffff#32`) and negative (`w2 = 0x2d#32`, calling `vt.writeCharFn` with `'-'`). -/
@[expose] def writePrefixSignedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (dataPtr : BitVec 64) (isNonNeg : Bool) (s : σ) : AbiSpec where
  stackNeed := 48 + vt.writeCharStackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧
      rb.x1 = vt.vtablePtr ∧
      rb.x2.truncate 32 = (if isNonNeg then 0xffffffff#32 else 0x2d#32) ∧
      rb.x3 = 0#64⌝ ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    if isNonNeg then
      ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr s false
    else
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜vt.onWrite s [0x2d#8] s' failed ∧
          rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed

#derive_abi_frames writePrefixSignedSpec

/-- Atom-level verification of `core::fmt::Formatter::pad_integral::write_prefix` for both
    non-negative (`isNonNeg = true`) and negative (`isNonNeg = false`, emitting `'-'`) sign
    characters when `x3 = 0#64`. -/
theorem write_prefix_signed_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (dataPtr : BitVec 64) (isNonNeg : Bool) (s : σ)
    (hcode : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      ctx
      (writePrefixSignedSpec vt dataPtr isNonNeg s) := by
  cases isNonNeg with
  | true =>
    have hwp := write_prefix_atom_ok onExit pl ctx hcode
    intro rb cap hsp hcap
    have hcap' : writePrefixSpec.stackNeed ≤ cap := by
      dsimp only [writePrefixSpec, writePrefixSignedSpec] at hcap ⊢; omega
    have hfr := AbiCallOk.frame (R := vt.recv dataPtr s false) hwp rb cap hsp hcap'
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hfr)
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [writePrefixSpec, writePrefixSignedSpec, AbiSpec.frame]
      simp only [↓reduceIte]
      refine sepConj_mono_left _ (pure_elim fun hx0 => pure_intro (by rw [hx0]; rfl))
    · dsimp only [writePrefixSpec, writePrefixSignedSpec, AbiSpec.frame]
      simp only [↓reduceIte]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_elim fun ⟨_, _, h2, h3⟩ => pure_intro ⟨h2, h3⟩))))
  | false =>
    let writeCharV4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 dataPtr, .int .w64 0x2d#64]⌝ ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s [0x2d#8] s' failed ∧
            ∃ rv : BitVec 64, rets = [.int .w64 rv] ∧
              rv.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    }
    let envCtx : Arm64EnvCtx := {
      symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        fnPtr = vt.writeCharFn ∧ cc = ccId_gpr 2 1 ∧ spec = writeCharV4Spec
    }
    have hLower := writePrefixFull_lower_l2 (onExit := onExit) pl ctx envCtx
      vt.writeCharStackNeed vt.writeCharStackNeed 0 (Nat.le_refl _) (Nat.zero_le _) hcode
      (fun sig fnPtr spec hSig hCall => by
        rcases hCall with ⟨rfl, _, rfl⟩
        exact fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [writeCharV4Spec, fmtWriteCharSpec, readCallConvArgs, cc2_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun heq => ?_)
            injection heq with h0 hrest
            injection hrest with h1 _
            injection h0 with _ h0; injection h1 with _ h1
            change rb.x1 = 0x2d#64 at h1
            exact pure_intro ⟨h0, by rw [h1]; rfl⟩)
          (fun rb rb' => by
            dsimp only [writeCharV4Spec, fmtWriteCharSpec, readCallConvRets, cc2_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed)
            refine Entails.trans ?_ (sepExists_intro _ s')
            refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ?_)
            exact ⟨hw, rb'.x0, rfl, hr⟩)
          (vt.hwrite_char dataPtr 0x2d#32 s (by decide)))
      (fun _ _ _ _ hCall => by rcases hCall with ⟨_, hcc, _⟩; simp [ccId_gpr] at hcc)
    let abiSpec := writePrefixSignedSpec vt dataPtr false s
    let v4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 5 1
      pre := fun args =>
        ctx ∗
        ⌜(args.getD 0 (.int .w64 0#64)).as64 = dataPtr ∧
          (args.getD 1 (.int .w64 0#64)).as64 = vt.vtablePtr ∧
          (args.getD 2 (.int .w64 0#64)).as64.truncate 32 = 0x2d#32 ∧
          (args.getD 3 (.int .w64 0#64)).as64 = 0#64 ∧
          ∃ x0 x1 x2 x3 x4 : BitVec 64,
            args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4]⌝ ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s [0x2d#8] s' failed ∧
            (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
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
        (hStack := Nat.le_refl _)
        (hPre := fun rb => by
          dsimp only [abiSpecCtx, abiSpec, writePrefixSignedSpec, v4Spec,
            readCallConvArgs, cc5_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun ⟨h0, h1, h2, h3⟩ =>
            pure_intro ⟨h0, h1, h2, h3, rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rfl⟩)))
        (hPost := fun _ rb' => by
          dsimp only [abiSpecCtx, abiSpec, writePrefixSignedSpec, v4Spec,
            readCallConvRets, cc5_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Entails.refl _)
        hLower ?_
      intro args ab
      dsimp only [v4Spec]
      rw [sepConj_comm ctx _, sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      rintro ⟨hx0, hx1, hw2, hx3, x0, x1, x2, x3, x4, rfl⟩
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.as64] at hx0 hx1 hw2 hx3
      subst x0; subst x1; subst x3
      let mem0 := memStateSingleImmut .discarded (vt.vtablePtr + 0x20#64) (leBytes64 vt.writeCharFn)
      let world0 : WorldState SepProp := { mem := mem0, user := vt.recv dataPtr s false }
      have hWs0 : mem0.WellSized :=
        memStateSingleImmut_wellSized .discarded (vt.vtablePtr + 0x20#64) (leBytes64 vt.writeCharFn)
      have hCharSlotNw : (vt.vtablePtr + 0x20#64).toNat + 8 ≤ 2 ^ 64 :=
        vtable_char_slot_nw vt.hvtable_char_bound
      have hLoadWc : mem0.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 vt.writeCharFn := by
        refine loadVal_w64_eq ?_
        simp [mem0, memStateSingleImmut, memStateOfEntries, MemState.readSlice, leBytes64]
      have hPack : (vt.recv dataPtr s false ∗ ctx) ⊢
          (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp) := by
        refine Entails.trans (sepConj_mono_right _ vt.hvtable_char_slot) ?_
        change _ ⊢ ((ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗ emp) ∗
          vt.recv dataPtr s false) ∗ emp
        sep_perm
      refine Entails.trans hPack ?_
      -- Block 0 -> condBr false -> Block 1
      wp_erased_steps
      simp only [BitVec.zero_or, hw2, show ((0x2d#32 + 1#32) == 0#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      -- Block 1: load vt.writeCharFn from [vt.vtablePtr + 0x20], callInd write_char(dataPtr, 0x2d)
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 0) rfl hCharSlotNw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
      rw [hLoadWc]
      wp_erased_steps
      refine wpOps_cons_callInd_world_erased (stSpec := shallowStateOfSep) (world := world0)
        (tgt := vt.writeCharFn) (spec := writeCharV4Spec) (F' := emp)
        rfl ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [writeCharV4Spec]
          change ((ptsTo (vt.vtablePtr + 0x20#64) .discarded (leBytes64 vt.writeCharFn) ∗ emp) ∗
            vt.recv dataPtr s false) ∗ emp ⊢ _
          refine Entails.trans (Q := vt.recv dataPtr s false ∗ emp)
            (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left
            (by simp [BitVec.zero_or, hw2, show BitVec.zeroExtend 64 (0x2d#32 : BitVec 32) = 0x2d#64 from rfl])
            (Entails.refl _)))
        fun retVals => ?_
      dsimp only [writeCharV4Spec]
      change (_ ∗ emp) ⊢ _
      rw [sepConj_emp]
      refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
      refine pure_sepConj_elim_left ?_
      rintro ⟨hw, rv, rfl, hr⟩
      wp_erased_steps
      rw [bit0_and_eq_zero_of_trunc32 hr]
      cases failed with
      | true =>
        -- Block 2: return 1#64
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        wp_erased_steps
        refine Entails.trans ?_ (sepExists_intro _ true)
        refine Entails.trans ?_ (sepExists_intro _ s')
        exact pure_sepConj_intro_left ⟨hw, rfl⟩ (Entails.refl _)
      | false =>
        -- Block 3: prefPtr = 0 -> Block 5: return 0#64
        simp only [Bool.not_false, ↓reduceIte]
        wp_erased_steps
        simp only [beq_self_eq_true, ↓reduceIte]
        wp_erased_steps
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ s')
        exact pure_sepConj_intro_left ⟨hw, rfl⟩ (Entails.refl _)
    intro rb cap hsp hcap
    apply Reaches.dupl_pers (C := ctx)
    refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
    dsimp only [abiSpecCtx]
    sep_perm

/-! ## 4. Generalized Non-Negative Unpadded `Formatter::pad_integral` -/

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    fast path (`SIGN_PLUS` bit 21 = 0, `ALTERNATE` bit 23 = 0, `width = 0#16`, `w1 = 1#32`)
    with **arbitrary** `(x2, x3)` prefix arguments (used by `UpperHex` / `LowerHex` callers that
    pass `"0x"` / `2`). Requires only `FmtWriteVtable` (no `write_char` slot). -/
@[expose] def padIntegralUnpaddedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max 160 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = 1#32 ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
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

#derive_abi_frames padIntegralUnpaddedSpec

/-- Atom-level verification of `core::fmt::Formatter::pad_integral` on the unpadded non-negative
    fast path with arbitrary `(x2, x3)` prefix arguments. -/
theorem pad_integral_unpadded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralUnpaddedSpec vt fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) :=
  pad_integral_any_prefix_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    digitsPtr ddq digits s hcode_pad hcode_wp hven_wp

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
  from pad_integral_unpadded_atom_ok as pad_integral_unpadded_sym_ok

/-! ## 5. Signed Unpadded `Formatter::pad_integral` -/

/-- AAPCS64 specification for `core::fmt::Formatter::pad_integral` on the unpadded fast path
    (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`, arbitrary `(x2, x3)`) handling both
    non-negative (`isNonNeg = true`, `w1 = 1#32`) and negative (`isNonNeg = false`, `w1 = 0#32`,
    writing `'-'` via `vt.writeCharFn` before writing `digits`). -/
@[expose] def padIntegralSignedSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (isNonNeg : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ) : AbiSpec where
  stackNeed := Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = fmtPtr ∧
      rb.x1.truncate 32 = (if isNonNeg then 1#32 else 0#32) ∧
      rb.x4 = digitsPtr ∧
      rb.x5 = BitVec.ofNat 64 digits.length ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr ddq digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite isNonNeg digits s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames padIntegralSignedSpec

/-- Atom-level verification of `core::fmt::Formatter::pad_integral` handling both non-negative
    (`w1 = 1#32`) and negative (`w1 = 0#32`, writing `'-'`) signed values on the unpadded
    fast path. -/
theorem pad_integral_signed_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (isNonNeg : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (ddq : Dfrac) (digits : List (BitVec 8)) (s : σ)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx
      (padIntegralSignedSpec vt isNonNeg fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s) := by
  cases isNonNeg with
  | true =>
    have hbase := pad_integral_any_prefix_atom_ok onExit pl ctx vt.toFmtWriteVtable
      fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s hcode_pad hcode_wp hven_wp
    intro rb cap hsp hcap
    have hcap' : (padIntegralAnyPrefixSpec vt.toFmtWriteVtable fmtPtr dataPtr fdq flags prec
        digitsPtr ddq digits s).stackNeed ≤ cap := by
      dsimp only [padIntegralAnyPrefixSpec, padIntegralSignedSpec] at hcap ⊢
      simp only [Nat.max_def] at hcap ⊢; split at hcap <;> split <;> omega
    refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ (hbase rb cap hsp hcap'))
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [padIntegralAnyPrefixSpec, padIntegralSignedSpec]
      simp only [PadIntegralSignedRel_true]
      exact Entails.refl _
    · dsimp only [padIntegralAnyPrefixSpec, padIntegralSignedSpec]
      simp only [↓reduceIte]
      exact Entails.refl _
  | false =>
    let wpNegV4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 5 1
      pre := fun args =>
        ⌜(args.getD 0 (.int .w64 0#64)).as64 = dataPtr ∧
          (args.getD 1 (.int .w64 0#64)).as64 = vt.vtablePtr ∧
          (args.getD 2 (.int .w64 0#64)).as64.truncate 32 = 0x2d#32 ∧
          (args.getD 3 (.int .w64 0#64)).as64 = 0#64⌝ ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ∃ₛ failed1 : Bool, ∃ₛ s1 : σ,
          ⌜vt.onWrite s [0x2d#8] s1 failed1 ∧
            ∃ rv : BitVec 64, rets = [.int .w64 rv] ∧
              rv.truncate 32 = (if failed1 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s1 failed1
    }
    let writeStrV4Spec (s1 : σ) : V4CallSpec SepProp := {
      cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 dataPtr, .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64⌝ ∗
        ptsTo digitsPtr ddq digits ∗
        vt.recv dataPtr s1 false
      post := fun _ rets =>
        ptsTo digitsPtr ddq digits ∗
        ∃ₛ failed2 : Bool, ∃ₛ s2 : σ,
          ⌜vt.onWrite s1 digits s2 failed2 ∧
            (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed2 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s2 failed2
    }
    let envCtx : Arm64EnvCtx := {
      symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 5 1 ∧ spec = wpNegV4Spec
      callsInd := fun fnPtr cc spec =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ ∃ s1, spec = writeStrV4Spec s1
    }
    have hLower := padIntegral_lower_l2 (onExit := onExit) pl ctx envCtx
      (Nat.max (48 + vt.writeCharStackNeed) (vt.stackNeed - 112))
      (48 + vt.writeCharStackNeed) vt.stackNeed
      (Nat.le_max_left _ _)
      (by simp only [Nat.max_def]; split <;> omega)
      hcode_pad hven_wp
      (fun sig spec hSig hCall => by
        rcases hCall with ⟨_, _, rfl⟩
        refine ⟨rfl, ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        have hId : rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId =
            rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id := rfl
        rw [hId]
        exact fnSpecAt_of_abiCallOk_v4 (abiSpec := writePrefixSignedSpec vt dataPtr false s)
          hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [wpNegV4Spec, writePrefixSignedSpec, readCallConvArgs, cc5_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Entails.refl _)
          (fun rb rb' => by
            dsimp only [wpNegV4Spec, writePrefixSignedSpec, readCallConvRets, cc5_1,
              aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine sepExists_elim fun failed1 => sepExists_elim fun s1 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed1)
            refine Entails.trans ?_ (sepExists_intro _ s1)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw1, hr1⟩ => pure_intro ?_)
            exact ⟨hw1, rb'.x0, rfl, hr1⟩)
          (write_prefix_signed_atom_ok onExit pl ctx vt dataPtr false s hcode_wp))
      (fun sig fnPtr spec hSig hCall => by
        rcases hCall with ⟨rfl, _, s1, rfl⟩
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
          (vt.hwrite_str dataPtr digitsPtr ddq digits s1))
    let abiSpec := padIntegralSignedSpec vt false fmtPtr dataPtr fdq flags prec digitsPtr ddq digits s
    let v4Spec : V4CallSpec SepProp := {
      cc := ccId_gpr 6 1
      pre := fun args =>
        ctx ∗
        ⌜(args.getD 0 (.int .w64 0#64)).as64 = fmtPtr ∧
          (args.getD 1 (.int .w64 0#64)).as64.truncate 32 = 0#32 ∧
          (args.getD 4 (.int .w64 0#64)).as64 = digitsPtr ∧
          (args.getD 5 (.int .w64 0#64)).as64 = BitVec.ofNat 64 digits.length ∧
          fmtPtr.toNat % 8 = 0 ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧
          flags &&& 0x800000#32 = 0#32 ∧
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
          ⌜PadIntegralSignedRel vt.onWrite false digits s s' failed ∧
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
        (hStack := by
          dsimp only [abiSpecCtx, abiSpec, padIntegralSignedSpec]
          simp only [Nat.max_def]; split <;> split <;> omega)
        (hPre := fun rb => by
          dsimp only [abiSpecCtx, abiSpec, padIntegralSignedSpec, v4Spec,
            readCallConvArgs, cc6_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun h => pure_intro ?_))
          exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2,
            rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rfl⟩)
        (hPost := fun _ rb' => by
          dsimp only [abiSpecCtx, abiSpec, padIntegralSignedSpec, v4Spec,
            readCallConvRets, cc6_1, aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
          exact Entails.refl _)
        hLower ?_
      intro args ab
      dsimp only [v4Spec]
      rw [sepConj_comm ctx _, sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      rintro ⟨hx0, hw1, hx4, hx5, hfmt_al, hfmt_bnd, hdig_bnd, hf21, hf23,
        x0, x1, x2, x3, x4, x5, rfl⟩
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Val.as64] at hx0 hw1 hx4 hx5
      subst x0; subst x4; subst x5
      let mem0 := padIntegralSignedMem fmtPtr dataPtr vt.vtablePtr vt.writeStrFn fdq flags 0#16 prec
      let world0 : WorldState SepProp :=
        { mem := mem0, user := ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false }
      have hWs0 : mem0.WellSized :=
        padIntegralSignedMem_wellSized fmtPtr dataPtr vt.vtablePtr vt.writeStrFn fdq flags 0#16 prec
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
      -- Block 0: load flags at [fmtPtr + 16], isNonNeg = 0 -> sign = 0x2d ('-'), ALTERNATE = 0 -> Block 1
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 16) rfl hfmt_bnd hWs0 rfl (by change 16 + 4 ≤ 24; decide) ?_
      rw [padIntegralSignedMem_load_flags]
      wp_erased_steps
      have h23_and := flags_bit23_zero_and hf23
      simp only [BitVec.zero_or, hw1, h23_and, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, show BitVec.zeroExtend 64 (0x2d#32 : BitVec 32) = 0x2d#64 from rfl]
      -- Block 1: load width = 0#16 at [fmtPtr + 20], check len < 0 -> false -> Block 2
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 20) rfl hfmt_bnd hWs0 rfl (by change 20 + 2 ≤ 24; decide) ?_
      rw [padIntegralSignedMem_load_width]
      wp_erased_steps
      simp only [show BitVec.zeroExtend 64 (0#16 : BitVec 16) = 0#64 from rfl,
        show ∀ x : BitVec 64, x.ult 0#64 = false from fun x => by simp [BitVec.ult],
        Bool.false_eq_true, ↓reduceIte]
      -- Block 2: load dataPtr, vtPtr, call write_prefix(dataPtr, vtPtr, 0x2d, 0, x3)
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 0) rfl hfmt_bnd hWs0 (by simp) (by change 0 + 8 ≤ 24; decide) ?_
      rw [padIntegralSignedMem_load_dataPtr]
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
        (oid := 0) (off := 8) rfl hfmt_bnd hWs0 rfl (by change 8 + 8 ≤ 24; decide) ?_
      rw [padIntegralSignedMem_load_vtPtr]
      wp_erased_steps
      refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
        (spec := wpNegV4Spec)
        (F' := Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsTo digitsPtr ddq digits)
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [wpNegV4Spec]
          change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
          refine Entails.trans (Q := vt.recv dataPtr s false ∗
              (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsTo digitsPtr ddq digits))
            (by sep_perm) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [BitVec.zero_or]) (Entails.refl _)))
        fun retVals => ?_
      dsimp only [wpNegV4Spec]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun failed1 => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun s1 => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left ?_
      rintro ⟨hw1', rv, rfl, hr1⟩
      wp_erased_steps
      rw [bit0_and_ne_zero_of_trunc32 hr1]
      cases failed1 with
      | true =>
        -- Block 14: return 1#64
        simp only [↓reduceIte]
        wp_erased_steps
        change vt.recv dataPtr s1 true ∗
          ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
            ptsTo digitsPtr ddq digits) ⊢ _
        refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s1 true) ?_ ?_
        · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_right _ (affine_elim _)))) ?_
          sep_perm
        · refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
          refine Entails.trans ?_ (sepExists_intro _ true)
          refine Entails.trans ?_ (sepExists_intro _ s1)
          refine pure_sepConj_intro_left ?_ (Entails.refl _)
          refine ⟨?_, rfl⟩
          dsimp only [PadIntegralSignedRel]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Or.inl ⟨trivial, hw1'⟩
      | false =>
        -- Block 3: tail-call write_str(dataPtr, digitsPtr, digits.length) from s1
        simp only [Bool.false_eq_true, ↓reduceIte]
        let world1 : WorldState SepProp :=
          { mem := mem0, user := ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s1 false }
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
          (by change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
                (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s1 false)) ∗ emp
              sep_perm) ?_
        wp_erased_steps
        refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
          (oid := 1) (off := 0) rfl hVtSlotNw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
        rw [padIntegralSignedMem_load_writeStrFn]
        wp_erased_steps
        refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (spec := writeStrV4Spec s1)
          (F := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          rfl ⟨rfl, rfl, s1, rfl⟩
          (by
            dsimp only [writeStrV4Spec]
            change ((ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗ emp) ∗
              (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s1 false)) ∗ emp ⊢ _
            refine Entails.trans (Q := (ptsTo digitsPtr ddq digits ∗ vt.recv dataPtr s1 false) ∗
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
              (∃ₛ failed2 : Bool, ∃ₛ s2 : σ,
                ⌜vt.onWrite s1 digits s2 failed2 ∧
                  (retVals2.getD 0 (.int .w64 0#64)).as64.truncate 32 =
                    (if failed2 then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s2 failed2)) (by sep_perm) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        refine sepExists_elim fun failed2 => sepExists_elim fun s2 => ?_
        refine Entails.trans ?_ (sepExists_intro _ failed2)
        refine Entails.trans ?_ (sepExists_intro _ s2)
        refine sepConj_mono_left _ (pure_elim fun ⟨hw2, hr2⟩ => pure_intro ?_)
        refine ⟨?_, hr2⟩
        dsimp only [PadIntegralSignedRel]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨s1, hw1', hw2⟩
    intro rb cap hsp hcap
    apply Reaches.dupl_pers (C := ctx)
    refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
    dsimp only [abiSpecCtx]
    sep_perm

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral"
  from pad_integral_signed_atom_ok as pad_integral_signed_sym_ok

end

end VerifiedLibraries.RustStd
