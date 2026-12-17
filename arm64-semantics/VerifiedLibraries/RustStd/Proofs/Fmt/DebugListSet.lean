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
import ProofLib.Core.V4.L2.Base
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.DebugListSetV4

/-!
# `core::fmt::builders::{DebugList, DebugSet}` (`VerifiedLibraries.RustStd.Proofs.Fmt.DebugListSet`)

ProofLib V4 machine-code verification of the compact (`!alternate`, `flags &&& 0x00800000#32 = 0#32`)
paths of the list/set debug-formatting builders over an abstract `FmtWriteVtable`:
- `Formatter::debug_list` (`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_list"]`)
- `Formatter::debug_set` (`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_set"]`)
- `DebugSet::entry` & ICF alias `DebugList::entry`
  (`@[fn_spec "_RNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entry"]`,
   `@[fn_spec "_RNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList5entry"]`)
- `DebugList::finish` (`@[fn_spec "_RNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finish"]`)
- `DebugSet::finish` (`@[fn_spec "_RNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finish"]`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

public section

/-! ## Shared `&dyn core::fmt::Debug` Callback Contract & Builder Invariants -/

/-- AAPCS64 callback contract for `<T as core::fmt::Debug>::fmt(&self, &mut Formatter)`
    invoked by `DebugList` / `DebugSet` / `DebugMap` builders on a `Formatter` at `fmtPtr`. -/
@[expose] def fmtDebugFnSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (stackNeed : Nat)
    (valRes : SepProp) (onFmt : σ → σ → Bool → Prop)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗
    valRes ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    valRes ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜onFmt s s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtDebugFnSpec

/-- Abstract callback bundle for a `&dyn core::fmt::Debug` trait-object vtable (`vtablePtr`),
    whose `+0x18` slot holds `fmtFn` satisfying `fmtDebugFnSpec`. -/
structure DebugFmtVtable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) where
  vtablePtr     : BitVec 64
  fmtFn         : BitVec 64
  stackNeed     : Nat
  valRes        : SepProp
  onFmt         : σ → σ → Bool → Prop
  hvtable_bound : vtablePtr.toNat + 0x20 ≤ 2 ^ 64
  hvtable_align : vtablePtr.toNat % 8 = 0
  hvtable_slot  : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 fmtFn)
  hfmt          : ∀ (s : σ),
    AbiCallOk onExit fmtFn ctx
      (fmtDebugFnSpec vt stackNeed valRes onFmt valPtr fmtPtr dataPtr fdq flags width prec s)

theorem DebugFmtVtable.slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    {vt : FmtWriteVtable onExit ctx σ}
    {valPtr fmtPtr dataPtr : BitVec 64} {fdq : Dfrac}
    {flags : BitVec 32} {width prec : BitVec 16}
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec) :
    (dvt.vtablePtr + 0x18#64).toNat % 8 = 0 := by
  have hb := dvt.hvtable_bound
  have ha := dvt.hvtable_align
  have hadd : (dvt.vtablePtr + 0x18#64).toNat = dvt.vtablePtr.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change dvt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]
    rfl
  omega

/-- Spatial ownership of a 16-byte `core::fmt::builders::DebugList` at `ptr`:
    `[+0x00] = fmtPtr`, `[+0x08] = failed` (`0` = `Ok`, `1` = `Err`),
    `[+0x09] = hasFields`, `[+0x0a..+0x10) = 6-byte padding`. -/
@[expose] def DebugListOwn (ptr fmtPtr : BitVec 64) (failed hasFields : Bool) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full fmtPtr ∗
  ptsToU8 (ptr + 8#64) .full (if failed then 1#8 else 0#8) ∗
  ptsToU8 (ptr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
  ptsToUninit (ptr + 10#64) 6

/-- Spatial ownership of a 16-byte `core::fmt::builders::DebugSet` at `ptr`
    (identical ABI layout to `DebugList`). -/
abbrev DebugSetOwn (ptr fmtPtr : BitVec 64) (failed hasFields : Bool) : SepProp :=
  DebugListOwn ptr fmtPtr failed hasFields

/-- Non-vacuity witness for `DebugListOwn` from initial 16-byte builder fields. -/
theorem DebugListOwn_init (ptr fmtPtr : BitVec 64) (failed hasFields : Bool)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 8 = 0) (hbnd : ptr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full fmtPtr ∗
      ptsToU8 (ptr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (ptr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToUninit (ptr + 10#64) 6) ⊢
      DebugListOwn ptr fmtPtr failed hasFields :=
  pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ Entails.rfl

/-- Non-vacuity witness for `DebugSetOwn` from initial 16-byte builder fields. -/
theorem DebugSetOwn_init (ptr fmtPtr : BitVec 64) (failed hasFields : Bool)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 8 = 0) (hbnd : ptr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full fmtPtr ∗
      ptsToU8 (ptr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (ptr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToUninit (ptr + 10#64) 6) ⊢
      DebugSetOwn ptr fmtPtr failed hasFields :=
  DebugListOwn_init ptr fmtPtr failed hasFields hne hal hbnd

/-- State-transition relation for `DebugList::finish`, `DebugSet::finish`, and `DebugMap::finish`:
    if already `failed = true`, no writes occur; otherwise writes `closeBytes`. -/
@[expose] def DebugFinishRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (closeBytes : List (BitVec 8))
    (failed : Bool) (s s_out : σ) (failed_out : Bool) : Prop :=
  if failed then s_out = s ∧ failed_out = true
  else onWrite s closeBytes s_out failed_out

/-- Compact (`!alternate`) state-transition relation for `DebugList::entry` / `DebugSet::entry`:
    - if already `failed = true`, no writes occur and `(s_out, failed_out) = (s, true)`;
    - if `failed = false` and `hasFields = false`, invokes `onFmt s s_out failed_out`;
    - if `failed = false` and `hasFields = true`, writes `", "` (`[0x2c#8, 0x20#8]`) and, on
      success, invokes `onFmt`. -/
@[expose] def DebugListEntryRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (onFmt : σ → σ → Bool → Prop)
    (failed hasFields : Bool) (s s_out : σ) (failed_out : Bool) : Prop :=
  if failed then
    s_out = s ∧ failed_out = true
  else if hasFields then
    (failed_out = true ∧ onWrite s [0x2c#8, 0x20#8] s_out true) ∨
    ∃ s_mid : σ, onWrite s [0x2c#8, 0x20#8] s_mid false ∧ onFmt s_mid s_out failed_out
  else
    onFmt s s_out failed_out

/-! ## Shared Pure Byte-Slice & Flag Helpers -/

theorem formatterBytes_take16 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (formatterBytes dataPtr vtablePtr flags width prec).take 16 =
      leBytes64 dataPtr ++ leBytes64 vtablePtr := by
  unfold formatterBytes leBytes64 leBytes32 leBytes16
  rfl

theorem formatterBytes_focus_pair64 (fmtPtr dataPtr vtablePtr : BitVec 64)
    (fdq : Dfrac) (flags : BitVec 32) (width prec : BitVec 16) :
    ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec) ⊢
      ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
      ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) ∗
      (ptsTo fmtPtr fdq (leBytes64 dataPtr) ∗
       ptsTo (fmtPtr + 8#64) fdq (leBytes64 vtablePtr) -∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vtablePtr flags width prec)) := by
  have heq : formatterBytes dataPtr vtablePtr flags width prec =
      (leBytes64 dataPtr ++ leBytes64 vtablePtr) ++
      (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec)) := by
    unfold formatterBytes; simp [List.append_assoc]
  rw [heq]
  have hsp := @ptsTo_split3 fmtPtr fdq (leBytes64 dataPtr) (leBytes64 vtablePtr)
    (leBytes32 flags ++ (leBytes16 width ++ leBytes16 prec))
    (by simp [leBytes64, leBytes32, leBytes16])
  have hlen1 : BitVec.ofNat 64 (leBytes64 dataPtr).length = 8#64 := rfl
  rw [hlen1] at hsp
  rw [hsp]
  ipm enter as [h0, [h8, htail]]
  ipm goal split left [h0]
  · ipm goal exact h0
  · ipm goal split left [h8]
    · ipm goal exact h8
    · ipm intro [h0', h8']
      ipm goal split left [h0']
      · ipm goal exact h0'
      · ipm goal split left [h8']
        · ipm goal exact h8'
        · ipm goal exact htail

theorem formatterBytes_slice18 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    ((formatterBytes dataPtr vtablePtr flags width prec).drop 18).take 1 =
      [(flags >>> 16).truncate 8] := by
  unfold formatterBytes leBytes64 leBytes32 leBytes16
  rfl

theorem flags_alternate_clear_bit7 (flags : BitVec 32)
    (h : flags &&& 0x00800000#32 = 0#32) :
    ((((flags >>> 16).truncate 8).zeroExtend 32).zeroExtend 64).getLsbD 7 = false := by
  bv_solve

theorem bv_trunc8_of_trunc32_bool {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    x.truncate 8 = if b then 1#8 else 0#8 := by
  have h8 := congrArg (BitVec.truncate 8) h
  cases b <;> simpa [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le] using h8

theorem bv_bit0_of_trunc32_bool {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    x.getLsbD 0 = b := by
  have h0 := congrArg (fun v => v.getLsbD 0) h
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    show (0 : Nat) < 32 by omega, decide_true, Bool.true_and] at h0
  cases b <;> simpa using h0

theorem ptsTo_addr_bound_of_va {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ :=
  Entails.trans (ptsTo_va_bound hne) (pure_elim fun h =>
    pure_intro (Nat.le_trans h (by decide)))

theorem roDataAtom_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement}
    (hok : checkRODataRelocs atom = true := by decide)
    (hbytes : realizeRODataBytes atom pl = atom.bytes := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  rw [← hbytes]
  exact roDataAtomLoaded_realizes_bytes atom pl hok

/-- AAPCS64 `sret` contract for `core::fmt::Formatter::debug_list(&mut self) -> DebugList`.
    Writes `"["` (`[0x5b#8]`) via `vt.writeStrFn` and initializes the 16-byte `DebugList` at
    `x8 = dlPtr` with `hasFields = false`. -/
@[expose] def fmtDebugListSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := 32 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x8 = dlPtr ∧
      rb.x0 = fmtPtr ∧
      dlPtr ≠ 0#64 ∧
      dlPtr.toNat % 8 = 0 ∧
      dlPtr.toNat + 16 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dlPtr 16 ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ _ =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s [0x5b#8] s' failed⌝ ∗
      DebugListOwn dlPtr fmtPtr failed false ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtDebugListSpec

/-- AAPCS64 `sret` contract for `core::fmt::Formatter::debug_set(&mut self) -> DebugSet`.
    Writes `"{"` (`[0x7b#8]`) via `vt.writeStrFn` and initializes the 16-byte `DebugSet` at
    `x8 = dsPtr` with `hasFields = false`. -/
@[expose] def fmtDebugSetSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dsPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := 32 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x8 = dsPtr ∧
      rb.x0 = fmtPtr ∧
      dsPtr ≠ 0#64 ∧
      dsPtr.toNat % 8 = 0 ∧
      dsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dsPtr 16 ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ _ =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗
      DebugSetOwn dsPtr fmtPtr failed false ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtDebugSetSpec

/-- AAPCS64 contract for `DebugSet::entry` and its ICF alias `DebugList::entry` on the compact
    (`!alternate`, `flags &&& 0x00800000#32 = 0#32`) path.
    Handles both already-failed (`failed = true`) and ok (`failed = false`) builders, emitting
    `", "` before the element when `hasFields = true`, invoking `<T as Debug>::fmt`, setting
    `hasFields = true`, and returning `x0 = dlPtr`. -/
@[expose] def debugListEntrySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields : Bool) (s : σ) : AbiSpec where
  stackNeed := 128 + Nat.max 16 (Nat.max vt.stackNeed dvt.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = dlPtr ∧
      rb.x1 = valPtr ∧
      rb.x2 = dvt.vtablePtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x00800000#32 = 0#32⌝ ∗
    DebugListOwn dlPtr fmtPtr failed hasFields ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    dvt.valRes ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    dvt.valRes ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜rb'.x0 = dlPtr ∧
        DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗
      DebugListOwn dlPtr fmtPtr failed_out true ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugListEntrySpec

/-- AAPCS64 contract for `core::fmt::builders::DebugList::finish(&mut self) -> fmt::Result`.
    If `failed = false`, writes `"]"` (`[0x5d#8]`) via `vt.writeStrFn`; otherwise leaves receiver
    state untouched and returns `1#32` (`Err`). -/
@[expose] def debugListFinishSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields : Bool) (s : σ) : AbiSpec where
  stackNeed := 32 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dlPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    DebugListOwn dlPtr fmtPtr failed hasFields ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜DebugFinishRel vt.onWrite [0x5d#8] failed s s' failed_out ∧
        rb'.x0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
      DebugListOwn dlPtr fmtPtr failed_out hasFields ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugListFinishSpec

/-- AAPCS64 contract for `core::fmt::builders::DebugSet::finish(&mut self) -> fmt::Result`.
    If `failed = false`, writes `"}"` (`[0x7d#8]`) via `vt.writeStrFn`; otherwise leaves receiver
    state untouched and returns `1#32` (`Err`). -/
@[expose] def debugSetFinishSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dsPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields : Bool) (s : σ) : AbiSpec where
  stackNeed := 32 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dsPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    DebugSetOwn dsPtr fmtPtr failed hasFields ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜DebugFinishRel vt.onWrite [0x7d#8] failed s s' failed_out ∧
        rb'.x0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
      DebugSetOwn dsPtr fmtPtr failed_out hasFields ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugSetFinishSpec

end

/-! ## Private V4 Helpers -/

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private theorem ptsTo_discarded_extract_bound {addr : BitVec 64} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr .discarded bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .discarded bs := by
  have hdup : ptsTo addr .discarded bs ⊢ ptsTo addr .discarded bs ∗ ptsTo addr .discarded bs :=
    Entails.of_eq (pers_dup _)
  exact Entails.trans hdup (sepConj_mono_left _ (ptsTo_addr_bound_of_va hne))

private theorem decodeLE_w64_leBytes64 (w : BitVec 64) :
    ProofLib.V4.Val.decodeLE .w64 (leBytes64 w) = .int .w64 w := by
  have h := ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 w) rfl
  have henc : ProofLib.V4.Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := rfl
  rwa [henc] at h

private theorem decodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [ProofLib.V4.Val.decodeLE]

private theorem encodeLE_w64_leBytes64 (w : BitVec 64) :
    ProofLib.V4.Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := rfl

private theorem encodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

private theorem formatterBytes_readSlice0 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 8 = leBytes64 dataPtr := by
  unfold readSlice formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem formatterBytes_readSlice8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 = leBytes64 vtablePtr := by
  unfold readSlice formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem formatterBytes_readSlice18 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 18 1 = [(flags >>> 16).truncate 8] := by
  unfold readSlice formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem formatterBytes_len (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (formatterBytes dataPtr vtablePtr flags width prec).length = 24 := by
  unfold formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem ptsToUninit16_split_w64_w16_pad6 (p : BitVec 64) :
    ptsToUninit p 16 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 6 := by
  have h1 : ptsToUninit p 16 = ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 :=
    ptsToUninit_add (m := 8) (n := 8) (by decide)
  have h2 : ptsToUninit (p + 8#64) 8 = ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 8#64 + 2#64) 6 :=
    ptsToUninit_add (m := 2) (n := 6) (by decide)
  have h10 : p + 8#64 + 2#64 = p + 10#64 := by bv_solve
  rw [h1, h2, h10]
  exact Entails.trans (by sep_perm) (Entails.refl _)

private theorem sepConj_exists_elim_l {α : Type} {P : α → SepProp} {Q R : SepProp}
    (h : ∀ x, (P x ∗ Q) ⊢ R) : ((∃ₛ x, P x) ∗ Q) ⊢ R :=
  sepImp_elim (sepExists_elim fun x => sepImp_intro (h x))

private theorem sepExists_intro2 {α β : Type} (Φ : α → β → SepProp) (a : α) (b : β) :
    Φ a b ⊢ ∃ₛ x, ∃ₛ y, Φ x y :=
  Entails.trans (sepExists_intro (Φ a) b) (sepExists_intro (fun x => ∃ₛ y, Φ x y) a)

private theorem ptsTo_pair2_iff (p : BitVec 64) (b0 b1 : BitVec 8) :
    ptsTo (p + 8#64) .full [b0, b1] =
      (ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1) := by
  have h9 : p + 8#64 + BitVec.ofNat 64 [b0].length = p + 9#64 := by bv_solve
  have happ := AtomSep.ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)
  simp only [List.singleton_append] at happ
  rw [h9] at happ
  exact happ

private theorem flags_alt_and_80_eq_zero (flags : BitVec 32)
    (h : flags &&& 0x00800000#32 = 0#32) :
    ((flags >>> 16).truncate 8).zeroExtend 64 &&& 0x80#64 = 0#64 := by
  bv_solve

private theorem encodeLE_w16_bvInsertBits8 (b0 b1 : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (b0.zeroExtend 16) (b1.zeroExtend 16))) =
      [b0, b1] := by
  rw [ProofLib.V4.L2.bvInsertBits_pair_append (k := 8) b0 b1]
  change [BitVec.truncate 8 (b1 ++ b0), BitVec.truncate 8 ((b1 ++ b0) >>> 8)] = [b0, b1]
  simp only [List.cons.injEq, and_true]
  exact ⟨by bv_solve, by bv_solve⟩

private theorem bv64_and1_ne0_of_trunc32 {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) != 0#64) = b := by
  have h1 : x &&& 1#64 = (x.truncate 32 &&& 1#32).zeroExtend 64 := by bv_solve
  rw [h1, h]; cases b <;> decide

section V4Builders

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

private def writeStrV4Spec {σ : Type}
    (recv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre args :=
    match args with
    | [Val.int .w64 dp, Val.int .w64 sp, Val.int .w64 sl] =>
        ⌜dp = dataPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr dq bs ∗
        recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 r0] =>
        ptsTo strPtr dq bs ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜onWrite s bs s' failed ∧
            r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          recv dataPtr s' failed
    | _ => ⌜False⌝

private def debugFmtV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valRes : SepProp) (onFmt : σ → σ → Bool → Prop)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    match args with
    | [Val.int .w64 vp, Val.int .w64 fp] =>
        ⌜vp = valPtr ∧ fp = fmtPtr⌝ ∗
        valRes ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 r0] =>
        valRes ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜onFmt s s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem writeStrV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (dataPtr : BitVec 64) (s : σ)
    {indStack : Nat} (hle : vt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc3_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit vt.writeStrFn
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
        (writeStrV4Spec vt.recv vt.onWrite dataPtr strPtr dq bs s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (vt.hwrite_str dataPtr strPtr dq bs s)

private theorem debugFmtV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    {vt : FmtWriteVtable onExit ctx σ}
    {valPtr fmtPtr dataPtr : BitVec 64} {fdq : Dfrac}
    {flags : BitVec 32} {width prec : BitVec 16}
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec) (s : σ)
    {indStack : Nat} (hle : dvt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc2_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit dvt.fmtFn
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
        (debugFmtV4Spec vt dvt.valRes dvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (dvt.hfmt s)

/-! ## 1 & 2. `Formatter::debug_list` & `Formatter::debug_set` (shared V4 proof) -/

private theorem debug_open_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (openAtom : ObjDataAtom) (openByte : BitVec 8)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (envCtx : Arm64EnvCtx)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr openAtom.id)
    (hCallWrite : envCtx.callsInd vt.writeStrFn (ccId_gpr 3 1)
      (writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr openAtom.id) .discarded [openByte] s))
    (hopen : ctx ⊢ RODataAtomLoaded openAtom pl)
    (hopen_ok : checkRODataRelocs openAtom = true)
    (hopen_bytes : openAtom.bytes = [openByte])
    (hopen_realize : realizeRODataBytes openAtom pl = openAtom.bytes) :
    ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((match args with
        | [Val.int .w64 fp, Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dlPtr ∧ fp = fmtPtr ∧
              dlPtr ≠ 0#64 ∧ dlPtr.toNat % 8 = 0 ∧ dlPtr.toNat + 16 ≤ 2 ^ 64 ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dlPtr 16 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝) ∗ allocaRes debugList_l2.allocas ab) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugList_l2 ab
        (fun rets =>
          |==> (allocaRes debugList_l2.allocas ab ∗
            match rets with
            | [] =>
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
                ∃ₛ failed : Bool, ∃ₛ s' : σ,
                  ⌜vt.onWrite s [openByte] s' failed⌝ ∗
                  DebugListOwn dlPtr fmtPtr failed false ∗
                  vt.recv dataPtr s' failed
            | _ => ⌜False⌝))
        (fun rets =>
          |==> (allocaRes debugList_l2.allocas ab ∗
            match rets with
            | [] =>
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
                ∃ₛ failed : Bool, ∃ₛ s' : σ,
                  ⌜vt.onWrite s [openByte] s' failed⌝ ∗
                  DebugListOwn dlPtr fmtPtr failed false ∗
                  vt.recv dataPtr s' failed
            | _ => ⌜False⌝))
        (fun out _ => onExit out) debugList_l2.entry args := by
  intro args ab
  dsimp only [debugList_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i fp dp
    refine Entails.trans (Q := ⌜dp = dlPtr ∧ fp = fmtPtr ∧
        dlPtr ≠ 0#64 ∧ dlPtr.toNat % 8 = 0 ∧ dlPtr.toNat + 16 ≤ 2 ^ 64 ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToUninit dlPtr 16 ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s false)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdp, hfp, hdl_ne, hdl_al, hdl_bnd, _, hfmt_bnd⟩ => ?_
    rw [hdp, hfp]
    have hctx_res : ctx ⊢
        ⌜(pl.atomAddr openAtom.id).toNat + [openByte].length ≤ 2 ^ 64⌝ ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (pl.atomAddr openAtom.id) .discarded [openByte]) := by
      have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      have hop : ctx ⊢ ⌜(pl.atomAddr openAtom.id).toNat + [openByte].length ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] := by
        have h1 : ctx ⊢ ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] := by
          rw [← hopen_bytes]
          exact Entails.trans hopen (roDataAtom_ptsTo hopen_ok hopen_realize)
        exact Entails.trans h1 (ptsTo_discarded_extract_bound (by simp))
      exact Entails.trans hdup (Entails.trans (sepConj_mono vt.hvtable_slot hop) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hctx_res) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hop_bnd => ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    let vtBs := leBytes64 vt.writeStrFn
    have hvt_nw : (⟨vt.vtablePtr + 0x18#64, 8⟩ : Extent).NoWrap := by
      have h := vt.hvtable_bound
      have hadd : (vt.vtablePtr + 0x18#64).toNat = vt.vtablePtr.toNat + 24 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]; rfl
      change (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64
      omega
    have hfmt_nw : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfmt_bnd
    let w0 : WorldState SepProp :=
      ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                 ⟨.immut .discarded, ⟨vt.vtablePtr + 0x18#64, 8⟩⟩ vtBs,
       ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] ∗
       ptsToUninit dlPtr 16 ∗ vt.recv dataPtr s false⟩
    have hWs0 : w0.mem.WellSized := by
      refine memStateOfEntries_wellSized _ fun i o b hi => ?_
      match i with
      | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
      | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
      | _ + 2 => simp at hi
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
          (ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] ∗
           ptsToUninit dlPtr 16 ∗ vt.recv dataPtr s false)) ∗ emp)
        sep_perm) ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hfmt_nw hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64, BitVec.add_zero])
      (by simp [MemW.bytes]) ?_
    have hL0 : w0.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
      formatterBytes_readSlice0 _ _ _ _ _
    rw [loadVal_w64_eq hL0]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hfmt_nw hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      (by simp [MemW.bytes]) ?_
    have hL1 : w0.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
      formatterBytes_readSlice8 _ _ _ _ _
    rw [loadVal_w64_eq hL1]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hvt_nw hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
      (by simp [MemW.bytes]) ?_
    have hL2 : w0.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeStrFn := rfl
    rw [loadVal_w64_eq hL2]
    refine wpOps_cons_callInd_world_erased (tgt := vt.writeStrFn)
      (F' := ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dlPtr 16)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      hCallWrite ?_ fun retVals => ?_
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr openAtom.id := hSym0
      rw [hsym0]
      dsimp only [writeStrV4Spec]
      have hpure : dataPtr = dataPtr ∧ pl.atomAddr openAtom.id = pl.atomAddr openAtom.id ∧
          1#64 = BitVec.ofNat 64 [openByte].length ∧
          (pl.atomAddr openAtom.id).toNat + [openByte].length ≤ 2 ^ 64 :=
        ⟨rfl, rfl, rfl, hop_bnd⟩
      change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
          (ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] ∗
           ptsToUninit dlPtr 16 ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
      refine Entails.trans (Q := (ptsTo (pl.atomAddr openAtom.id) .discarded [openByte] ∗
          vt.recv dataPtr s false) ∗
          (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dlPtr 16) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm))) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left hpure (Entails.refl _))
    · dsimp only [writeStrV4Spec]
      split
      · rename_i r0
        refine Entails.trans (Q := (∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s [openByte] s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed) ∗
            (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dlPtr 16)) ?_ ?_
        · refine Entails.trans (Q := ((∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [openByte] s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed) ∗
              (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dlPtr 16)) ∗
              ptsTo (pl.atomAddr openAtom.id) .discarded [openByte]) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
        · refine sepConj_exists_elim_l fun failed => ?_
          refine sepConj_exists_elim_l fun s' => ?_
          refine Entails.trans (Q := ⌜vt.onWrite s [openByte] s' failed ∧
              r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              (ptsToUninit dlPtr 16 ∗ ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨honW, hr0⟩ => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine Entails.trans (Q := ptsToUninit dlPtr 8 ∗
              (ptsToUninit (dlPtr + 8#64) 2 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
               ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed))
            (Entails.trans (sepConj_mono_left _ (ptsToUninit16_split_w64_w16_pad6 dlPtr)) (by sep_perm)) ?_
          refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dlPtr)
            (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64, BitVec.zero_or]
          · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
              envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
              BitVec.zero_or, encodeLE_w64_leBytes64]
            wp_erased_pure
            refine Entails.trans (Q := ptsToUninit (dlPtr + 8#64) 2 ∗
                (ptsTo dlPtr .full (leBytes64 fmtPtr) ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
                 ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by sep_perm) ?_
            refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dlPtr + 8#64)
              (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
            · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
            · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
                envGet, List.getD, List.getElem?_cons_zero, Option.getD]
              have hv0 : ProofLib.V4.Val.encodeLE .w16
                  (.int .w16 (ProofLib.V4.bvInsertBits 8 8 ((r0.truncate 8).zeroExtend 16) ((0#8).zeroExtend 16))) =
                  [if failed then 1#8 else 0#8, 0#8] := by
                rw [encodeLE_w16_bvInsertBits8, bv_trunc8_of_trunc32_bool hr0]
              rw [hv0, ptsTo_pair2_iff dlPtr]
              refine wpOps_nil_erased (A := arm64V4Arch) ?_
              refine wpTerm_ret_erased (A := arm64V4Arch) ?_
              dsimp only [envGetList, List.map]
              refine Entails.trans ?_ (bupd_intro _)
              rw [emp_sepConj]
              refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                  (⌜vt.onWrite s [openByte] s' failed⌝ ∗
                   DebugListOwn dlPtr fmtPtr failed false ∗ vt.recv dataPtr s' failed)) ?_ ?_
              · have hown := DebugListOwn_init dlPtr fmtPtr failed false hdl_ne hdl_al hdl_bnd
                refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                    ((ptsToU64 dlPtr .full fmtPtr ∗
                      ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
                      ptsToU8 (dlPtr + 9#64) .full (if false then 1#8 else 0#8) ∗
                      ptsToUninit (dlPtr + 10#64) 6) ∗ vt.recv dataPtr s' failed))
                  (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
                exact sepConj_mono_right _ (pure_sepConj_intro_left honW (sepConj_mono_left _ hown))
              · exact sepConj_mono_right _ (sepExists_intro2 (fun failed s' => ⌜vt.onWrite s [openByte] s' failed⌝ ∗ DebugListOwn dlPtr fmtPtr failed false ∗ vt.recv dataPtr s' failed) failed s')
      · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

/-- Atom-level verification of `core::fmt::Formatter::debug_list`. -/
public theorem fmt_debug_list_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom pl)
    (hlbrack : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_207Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom.id)
      ctx (fmtDebugListSpec vt dlPtr fmtPtr dataPtr fdq flags width prec s) := by
  let openAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_207Atom
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr openAtom.id
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
        sp = writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr openAtom.id) .discarded [0x5b#8] s }
  have hLower := debugList_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact writeStrV4Spec_fnSpecAt vt (pl.atomAddr openAtom.id) .discarded [0x5b#8] dataPtr s
        (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 1
      pre := fun args =>
        match args with
        | [Val.int .w64 fp, Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dlPtr ∧ fp = fmtPtr ∧
              dlPtr ≠ 0#64 ∧ dlPtr.toNat % 8 = 0 ∧ dlPtr.toNat + 16 ≤ 2 ^ 64 ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dlPtr 16 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [0x5b#8] s' failed⌝ ∗
              DebugListOwn dlPtr fmtPtr failed false ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := ccSret1)
    (stackNeed := 32 + vt.stackNeed) (fn := debugList_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  exact debug_open_wp vt openAtom 0x5b#8 dlPtr fmtPtr dataPtr fdq flags width prec s envCtx
    rfl ⟨rfl, rfl, rfl⟩ hlbrack (by decide) (by decide) rfl

/-- Atom-level verification of `core::fmt::Formatter::debug_set`. -/
public theorem fmt_debug_set_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dsPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom pl)
    (hlbrace : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom.id)
      ctx (fmtDebugSetSpec vt dsPtr fmtPtr dataPtr fdq flags width prec s) := by
  let openAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206Atom
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr openAtom.id
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
        sp = writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr openAtom.id) .discarded [0x7b#8] s }
  have hLower := debugSet_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact writeStrV4Spec_fnSpecAt vt (pl.atomAddr openAtom.id) .discarded [0x7b#8] dataPtr s
        (Nat.le_refl _) hSig)
  have hfn_eq : debugSet_l2 = debugList_l2 := rfl
  rw [hfn_eq] at hLower
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 1
      pre := fun args =>
        match args with
        | [Val.int .w64 fp, Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dsPtr ∧ fp = fmtPtr ∧
              dsPtr ≠ 0#64 ∧ dsPtr.toNat % 8 = 0 ∧ dsPtr.toNat + 16 ≤ 2 ^ 64 ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dsPtr 16 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗
              DebugSetOwn dsPtr fmtPtr failed false ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := ccSret1)
    (stackNeed := 32 + vt.stackNeed) (fn := debugList_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  exact debug_open_wp vt openAtom 0x7b#8 dsPtr fmtPtr dataPtr fdq flags width prec s envCtx
    rfl ⟨rfl, rfl, rfl⟩ hlbrace (by decide) (by decide) rfl

/-! ## 3. `core::fmt::builders::DebugSet::entry` & `DebugList::entry` (ICF Alias) -/

/-- Helper for block 8 of `debugSetEntry_l2`: stores `(failed_out, true)` into `[dlPtr+8..+10)`
    and returns `dlPtr`. -/
private theorem debug_set_entry_block8 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields : Bool) (s : σ) (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hdl_ne : dlPtr ≠ 0#64) (hdl_al : dlPtr.toNat % 8 = 0) (hdl_bnd : dlPtr.toNat + 16 ≤ 2 ^ 64)
    (failed_out : Bool) (s' : σ) (fword : BitVec 64)
    (hf8 : fword.truncate 8 = if failed_out then 1#8 else 0#8)
    (hrel : DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out) :
    let post : List Val → SepProp := fun rets =>
      |==> (emp ∗
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            dvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dlPtr ∧ DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗
              DebugListOwn dlPtr fmtPtr failed_out true ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝)
    (ptsToU64 dlPtr .full fmtPtr ∗
      ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToUninit (dlPtr + 10#64) 6 ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      dvt.valRes ∗
      vt.recv dataPtr s' failed_out) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugSetEntry_l2 ab
        post post (fun out _ => onExit out) 8
        [Val.int .w64 dlPtr, Val.int .w64 fword, Val.int .w64 1#64] := by
  intro post
  wp_erased_enter; wp_erased_pure
  refine Entails.trans (Q := ptsTo (dlPtr + 8#64) .full
      [if failed then 1#8 else 0#8, if hasFields then 1#8 else 0#8] ∗
      (ptsToU64 dlPtr .full fmtPtr ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       dvt.valRes ∗ vt.recv dataPtr s' failed_out))
    (by rw [ptsTo_pair2_iff dlPtr]; sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (a := dlPtr + 8#64) (oldBs := [if failed then 1#8 else 0#8, if hasFields then 1#8 else 0#8])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
    rfl ?_
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
    envGet, List.getD, List.getElem?_cons_zero, Option.getD]
  have hv0 : ProofLib.V4.Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 ((fword.truncate 8).zeroExtend 16) ((1#8).zeroExtend 16))) =
      [if failed_out then 1#8 else 0#8, 1#8] := by
    rw [encodeLE_w16_bvInsertBits8, hf8]
  rw [show BitVec.truncate 8 (1#64 : BitVec 64) = 1#8 from rfl, hv0, ptsTo_pair2_iff dlPtr]
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [BitVec.zero_or]
  dsimp only [post]
  refine Entails.trans ?_ (bupd_intro _)
  rw [emp_sepConj]
  have hown := DebugListOwn_init dlPtr fmtPtr failed_out true hdl_ne hdl_al hdl_bnd
  refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      dvt.valRes ∗
      (⌜dlPtr = dlPtr ∧ DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗
       DebugListOwn dlPtr fmtPtr failed_out true ∗ vt.recv dataPtr s' failed_out)) ?_ ?_
  · refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        dvt.valRes ∗
        ((ptsToU64 dlPtr .full fmtPtr ∗
          ptsToU8 (dlPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
          ptsToU8 (dlPtr + 9#64) .full (if true then 1#8 else 0#8) ∗
          ptsToUninit (dlPtr + 10#64) 6) ∗ vt.recv dataPtr s' failed_out)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, hrel⟩ (sepConj_mono_left _ hown)))
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepExists_intro2 (fun failed_out s' => ⌜dlPtr = dlPtr ∧ DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗ DebugListOwn dlPtr fmtPtr failed_out true ∗ vt.recv dataPtr s' failed_out) failed_out s'))

/-- Helper for block 4 of `debugSetEntry_l2`: calls `dvt.fmtFn(valPtr, fmtPtr)`, branches to
    block 7 → block 8. -/
private theorem debug_set_entry_block4 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields : Bool) (s s_in : σ) (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hCallFmt : envCtx.callsInd dvt.fmtFn (ccId_gpr 2 1)
      (debugFmtV4Spec vt dvt.valRes dvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s_in))
    (hdl_ne : dlPtr ≠ 0#64) (hdl_al : dlPtr.toNat % 8 = 0) (hdl_bnd : dlPtr.toNat + 16 ≤ 2 ^ 64)
    (hrel_step : ∀ s' failed_out, dvt.onFmt s_in s' failed_out →
      DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out) :
    let post : List Val → SepProp := fun rets =>
      |==> (emp ∗
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            dvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dlPtr ∧ DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗
              DebugListOwn dlPtr fmtPtr failed_out true ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝)
    (ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
      ptsToU64 dlPtr .full fmtPtr ∗
      ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToUninit (dlPtr + 10#64) 6 ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      dvt.valRes ∗
      vt.recv dataPtr s_in false) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugSetEntry_l2 ab
        post post (fun out _ => onExit out) 4
        [Val.int .w64 dvt.vtablePtr, Val.int .w64 dlPtr, Val.int .w64 valPtr,
         Val.int .w64 fmtPtr, Val.int .w64 1#64] := by
  intro post
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
    (a := dvt.vtablePtr + 0x18#64) (dq := .discarded) (bs := leBytes64 dvt.fmtFn)
    rfl (by simp [MemW.bytes, leBytes64]) ?_
  rw [decodeLE_w64_leBytes64]
  wp_erased_pure
  refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
    (F := ptsToU64 dlPtr .full fmtPtr ∗
      ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToUninit (dlPtr + 10#64) 6)
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      exact hCallFmt) ?_ fun retVals => ?_
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [BitVec.zero_or, BitVec.zero_or]
    dsimp only [debugFmtV4Spec]
    refine Entails.trans (Q := ((dvt.valRes ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vt.recv dataPtr s_in false) ∗
        (ptsToU64 dlPtr .full fmtPtr ∗
         ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6)) ∗
        ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
    rw [sepConj_emp]
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [debugFmtV4Spec]
    match hrv : retVals with
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
      subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
    | [.int .w64 r0] =>
    subst hrv; dsimp only
    refine Entails.trans (Q := (∃ₛ failed_out : Bool, ∃ₛ s' : σ,
        ⌜dvt.onFmt s_in s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed_out) ∗
        (ptsToU64 dlPtr .full fmtPtr ∗
         ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6 ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
         dvt.valRes)) (by sep_perm) ?_
    refine sepConj_exists_elim_l fun failed_out => ?_
    refine sepConj_exists_elim_l fun s' => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨honF, hr0⟩ => ?_
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    wp_erased_enter; wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hf8 : (BitVec.zeroExtend 64 (BitVec.setWidth 32 r0)).truncate 8 = if failed_out then 1#8 else 0#8 := by
      change ((r0.truncate 32).zeroExtend 64).truncate 8 = _
      rw [hr0]; cases failed_out <;> decide
    exact Entails.trans (by sep_perm)
      (debug_set_entry_block8 vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt
        failed hasFields s envCtx ab hdl_ne hdl_al hdl_bnd failed_out s' _ hf8 (hrel_step s' failed_out honF))

/-- Atom-level verification of `core::fmt::builders::DebugSet::entry` (and ICF alias
    `DebugList::entry`) on the compact `!alternate` path. -/
public theorem debug_set_entry_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom pl)
    (hcomma : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom.id)
      ctx (debugListEntrySpec vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt failed hasFields s) := by
  let commaAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35Atom
  let indStack := Nat.max 16 (Nat.max vt.stackNeed dvt.stackNeed)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr commaAtom.id
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp =>
        (fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
          sp = writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] s) ∨
        (fnPtr = dvt.fmtFn ∧ cc = ccId_gpr 2 1 ∧
          ∃ s_in, sp = debugFmtV4Spec vt dvt.valRes dvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s_in) }
  have hLower := debugSetEntry_lower_l2 (onExit := onExit) pl ctx envCtx indStack hcode rfl
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩ | ⟨_, hcc, _⟩
      · exact writeStrV4Spec_fnSpecAt vt (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] dataPtr s
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hSig
      · simp [ccId_gpr] at hcc)
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨_, hcc, _⟩ | ⟨rfl, _, s_in, rfl⟩
      · simp [ccId_gpr] at hcc
      · exact debugFmtV4Spec_fnSpecAt dvt s_in
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [Val.int .w64 dp, Val.int .w64 vp, Val.int .w64 dvtPtr] =>
            ctx ∗
            ⌜dp = dlPtr ∧ vp = valPtr ∧ dvtPtr = dvt.vtablePtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x00800000#32 = 0#32⌝ ∗
            DebugListOwn dlPtr fmtPtr failed hasFields ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            dvt.valRes ∗
            vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            dvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dlPtr ∧
                DebugListEntryRel vt.onWrite dvt.onFmt failed hasFields s s' failed_out⌝ ∗
              DebugListOwn dlPtr fmtPtr failed_out true ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := 128 + indStack) (fn := debugSetEntry_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugSetEntry_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i dp vp dvtPtr
    refine Entails.trans (Q := ⌜dp = dlPtr ∧ vp = valPtr ∧ dvtPtr = dvt.vtablePtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x00800000#32 = 0#32⌝ ∗
      (⌜dlPtr ≠ 0#64 ∧ dlPtr.toNat % 8 = 0 ∧ dlPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU64 dlPtr .full fmtPtr ∗
       ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
       ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToUninit (dlPtr + 10#64) 6 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       dvt.valRes ∗ vt.recv dataPtr s failed)))
      (by dsimp only [DebugListOwn]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdp, hvp, hdvt, _, hfmt_bnd, hflags⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hdl_ne, hdl_al, hdl_bnd⟩ => ?_
    rw [hdp, hvp, hdvt]
    have hctx_res : ctx ⊢
        ⌜(pl.atomAddr commaAtom.id).toNat + [0x2c#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
         ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8]) := by
      have hdup : ctx ⊢ ctx ∗ (ctx ∗ ctx) :=
        Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (Entails.of_eq (pers_dup ctx)))
      have hcm : ctx ⊢ ⌜(pl.atomAddr commaAtom.id).toNat + [0x2c#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] := by
        have h1 : ctx ⊢ ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] := by
          have hb : commaAtom.bytes = [0x2c#8, 0x20#8] := by decide
          rw [← hb]; exact Entails.trans hcomma (roDataAtom_ptsTo (by decide) rfl)
        exact Entails.trans h1 (ptsTo_discarded_extract_bound (by simp))
      exact Entails.trans hdup (Entails.trans (sepConj_mono vt.hvtable_slot (sepConj_mono dvt.hvtable_slot hcm)) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hctx_res) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcm_bnd => ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    have hfmt_nw : (⟨fmtPtr, fmtBs.length⟩ : Extent).NoWrap := by
      change fmtPtr.toNat + fmtBs.length ≤ 2 ^ 64
      rw [formatterBytes_len]; exact hfmt_bnd
    -- Block 0: load failed byte at [dlPtr + 8], branch on failed
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo (dlPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
         ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
         ptsToU64 dlPtr .full fmtPtr ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         dvt.valRes ∗ vt.recv dataPtr s failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := dlPtr + 8#64) (dq := .full) (bs := [if failed then 1#8 else 0#8]) rfl rfl ?_
    rw [decodeLE_w8_singleton]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed
    · -- failed = false -> block 1
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            Bool.false_eq_true, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      -- Block 1: load fmtPtr at [dlPtr], hasFields at [dlPtr+9], flags byte at [fmtPtr+18]
      wp_erased_enter
      refine Entails.trans (Q := ptsTo dlPtr .full (leBytes64 fmtPtr) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
           ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
           ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToUninit (dlPtr + 10#64) 6 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           dvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dlPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
      rw [decodeLE_w64_leBytes64]
      wp_erased_pure
      refine Entails.trans (Q := ptsTo (dlPtr + 9#64) .full [if hasFields then 1#8 else 0#8] ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
           ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
           ptsToU64 dlPtr .full fmtPtr ∗
           ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
           ptsToUninit (dlPtr + 10#64) 6 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           dvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dlPtr + 9#64) (dq := .full) (bs := [if hasFields then 1#8 else 0#8]) rfl rfl ?_
      rw [decodeLE_w8_singleton]
      wp_erased_pure
      let w1 : WorldState SepProp :=
        ⟨memStateSingleImmut fdq fmtPtr fmtBs,
         ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
         ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
         ptsToU64 dlPtr .full fmtPtr ∗
         ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6 ∗
         dvt.valRes ∗ vt.recv dataPtr s false⟩
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w1 ∗ emp)
        (by
          change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
             ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
             ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
             ptsToU64 dlPtr .full fmtPtr ∗
             ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6 ∗
             dvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp
          dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 18) rfl hfmt_nw
        (memStateSingleImmut_wellSized _ _ _)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        (by change 18 + 1 ≤ fmtBs.length; rw [formatterBytes_len]; omega) ?_
      have hL18 : w1.mem.readSlice ⟨0, 18, MemW.w8.bytes⟩ = [(flags >>> 16).truncate 8] :=
        formatterBytes_readSlice18 _ _ _ _ _
      rw [loadVal_w8_eq hL18]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          rw [flags_alt_and_80_eq_zero flags hflags]; rfl) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      -- Block 2: branch on hasFields
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      cases hasFields
      · -- hasFields = false -> block 4 directly!
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
              Bool.false_eq_true, ↓reduceIte]
            decide) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans (Q := (ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
            ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
            ptsToU8 (dlPtr + 9#64) .full 0#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
            ptsTo fmtPtr fdq fmtBs ∗
            dvt.valRes ∗ vt.recv dataPtr s false) ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
             ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8]))
          (by
            change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
               ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
               ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
               ptsToU64 dlPtr .full fmtPtr ∗
               ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dlPtr + 9#64) .full 0#8 ∗
               ptsToUninit (dlPtr + 10#64) 6 ∗
               dvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
            sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
        exact debug_set_entry_block4 vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt
          false false s s envCtx ab (Or.inr ⟨rfl, rfl, s, rfl⟩) hdl_ne hdl_al hdl_bnd
          (fun _ _ h => h)
      · -- hasFields = true -> block 3: write ", "
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
            decide) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        let vtBs := leBytes64 vt.writeStrFn
        have hvt_nw : (⟨vt.vtablePtr + 0x18#64, 8⟩ : Extent).NoWrap := by
          have h := vt.hvtable_bound
          have hadd : (vt.vtablePtr + 0x18#64).toNat = vt.vtablePtr.toNat + 24 := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]; rfl
          change (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64
          omega
        have hfmt_nw24 : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfmt_bnd
        let w3 : WorldState SepProp :=
          ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                     ⟨.immut .discarded, ⟨vt.vtablePtr + 0x18#64, 8⟩⟩ vtBs,
           ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
           ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
           ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
           dvt.valRes ∗ vt.recv dataPtr s false⟩
        have hWs3 : w3.mem.WellSized := by
          refine memStateOfEntries_wellSized _ fun i o b hi => ?_
          match i with
          | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
          | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
          | _ + 2 => simp at hi
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w3 ∗ emp)
          (by
            change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
               ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
               ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
               ptsToU64 dlPtr .full fmtPtr ∗
               ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dlPtr + 9#64) .full 1#8 ∗
               ptsToUninit (dlPtr + 10#64) 6 ∗
               dvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp ⊢
              (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
               (ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
                ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
                ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
                ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
                dvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp)
            sep_perm) ?_
        wp_erased_enter
        refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hfmt_nw24 hWs3
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64, BitVec.add_zero])
          (by simp [MemW.bytes]) ?_
        have hL0 : w3.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
          formatterBytes_readSlice0 _ _ _ _ _
        rw [loadVal_w64_eq hL0]
        wp_erased_pure
        refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hfmt_nw24 hWs3
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
          (by simp [MemW.bytes]) ?_
        have hL1 : w3.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
          formatterBytes_readSlice8 _ _ _ _ _
        rw [loadVal_w64_eq hL1]
        wp_erased_pure
        refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hvt_nw hWs3
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
          (by simp [MemW.bytes]) ?_
        have hL2 : w3.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeStrFn := rfl
        rw [loadVal_w64_eq hL2]
        refine wpOps_cons_callInd_world_erased (tgt := vt.writeStrFn)
          (F' := ptsTo fmtPtr fdq fmtBs ∗
            ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
            ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
            ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
            dvt.valRes)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_ fun retVals => ?_
        · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr commaAtom.id := rfl
          rw [hsym0]
          dsimp only [writeStrV4Spec]
          change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
              (ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
               ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
               ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
               dvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
          refine Entails.trans (Q := ((ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8] ∗
              vt.recv dataPtr s false) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
               ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
               dvt.valRes)) ∗
              ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
          rw [sepConj_emp]
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcm_bnd⟩ (Entails.refl _))
        · dsimp only [writeStrV4Spec]
          split
          · rename_i r0
            refine Entails.trans (Q := (∃ₛ failed_cm : Bool, ∃ₛ s_mid : σ,
                ⌜vt.onWrite s [0x2c#8, 0x20#8] s_mid failed_cm ∧
                  r0.truncate 32 = (if failed_cm then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s_mid failed_cm) ∗
                (ptsTo fmtPtr fdq fmtBs ∗
                 ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
                 ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
                 ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
                 dvt.valRes)) ?_ ?_
            · refine Entails.trans (Q := ((∃ₛ failed_cm : Bool, ∃ₛ s_mid : σ,
                  ⌜vt.onWrite s [0x2c#8, 0x20#8] s_mid failed_cm ∧
                    r0.truncate 32 = (if failed_cm then 1#32 else 0#32)⌝ ∗
                  vt.recv dataPtr s_mid failed_cm) ∗
                  (ptsTo fmtPtr fdq fmtBs ∗
                   ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
                   ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
                   ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
                   dvt.valRes)) ∗
                  ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8]) (by sep_perm) ?_
              exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
            · refine sepConj_exists_elim_l fun failed_cm => ?_
              refine sepConj_exists_elim_l fun s_mid => ?_
              refine Entails.trans (by sep_perm) ?_
              refine pure_sepConj_elim_left fun ⟨honCm, hr0⟩ => ?_
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              wp_erased_pure
              refine wpOps_nil_erased (A := arm64V4Arch) ?_
              cases failed_cm
              · -- Comma succeeded -> block 4
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by
                    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                    exact bv64_and1_ne0_of_trunc32 hr0) ?_
                dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                simp only [BitVec.zero_or]
                exact Entails.trans (by sep_perm)
                  (debug_set_entry_block4 vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt
                    false true s s_mid envCtx ab (Or.inr ⟨rfl, rfl, s_mid, rfl⟩) hdl_ne hdl_al hdl_bnd
                    (fun s' fo honF => Or.inr ⟨s_mid, honCm, honF⟩))
              · -- Comma failed -> block 6 -> block 8
                refine wpTerm_condBr_true_erased (A := arm64V4Arch)
                  (by
                    simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                    exact bv64_and1_ne0_of_trunc32 hr0) ?_
                dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                wp_erased_enter; wp_erased_pure
                refine wpOps_nil_erased (A := arm64V4Arch) ?_
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                refine Entails.trans (Q := (ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
                    ptsToU8 (dlPtr + 9#64) .full 1#8 ∗ ptsToUninit (dlPtr + 10#64) 6 ∗
                    ptsTo fmtPtr fdq fmtBs ∗
                    dvt.valRes ∗ vt.recv dataPtr s_mid true) ∗
                    ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn)) (by sep_perm) ?_
                refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
                exact debug_set_entry_block8 vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt
                  false true s envCtx ab hdl_ne hdl_al hdl_bnd true s_mid 1#64 rfl (Or.inl ⟨rfl, honCm⟩)
          · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))
    · -- failed = true -> block 8 directly!
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      refine Entails.trans (Q := (ptsToU64 dlPtr .full fmtPtr ∗
          ptsToU8 (dlPtr + 8#64) .full 1#8 ∗
          ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToUninit (dlPtr + 10#64) 6 ∗
          ptsTo fmtPtr fdq fmtBs ∗
          dvt.valRes ∗ vt.recv dataPtr s true) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (dvt.vtablePtr + 0x18#64) .discarded (leBytes64 dvt.fmtFn) ∗
           ptsTo (pl.atomAddr commaAtom.id) .discarded [0x2c#8, 0x20#8]))
        (by dsimp only [ptsToU8]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
      exact debug_set_entry_block8 vt dlPtr valPtr fmtPtr dataPtr fdq flags width prec dvt
        true hasFields s envCtx ab hdl_ne hdl_al hdl_bnd true s 1#64 rfl ⟨rfl, rfl⟩
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

/-! ## 4 & 5. `DebugList::finish` & `DebugSet::finish` (shared V4 proof) -/

private theorem debug_finish_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (closeAtom : ObjDataAtom) (closeByte : BitVec 8)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields : Bool) (s : σ) (envCtx : Arm64EnvCtx)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr closeAtom.id)
    (hCallWrite : envCtx.callsInd vt.writeStrFn (ccId_gpr 3 1)
      (writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr closeAtom.id) .discarded [closeByte] s))
    (hclose : ctx ⊢ RODataAtomLoaded closeAtom pl)
    (hclose_ok : checkRODataRelocs closeAtom = true)
    (hclose_bytes : closeAtom.bytes = [closeByte])
    (hclose_realize : realizeRODataBytes closeAtom pl = closeAtom.bytes) :
    ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((match args with
        | [Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dlPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            DebugListOwn dlPtr fmtPtr failed hasFields ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s failed
        | _ => ⌜False⌝) ∗ allocaRes debugListFinish_l2.allocas ab) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugListFinish_l2 ab
        (fun rets =>
          |==> (allocaRes debugListFinish_l2.allocas ab ∗
            match rets with
            | [Val.int .w64 ret] =>
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
                ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                  ⌜DebugFinishRel vt.onWrite [closeByte] failed s s' failed_out ∧
                    ret.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
                  DebugListOwn dlPtr fmtPtr failed_out hasFields ∗
                  vt.recv dataPtr s' failed_out
            | _ => ⌜False⌝))
        (fun rets =>
          |==> (allocaRes debugListFinish_l2.allocas ab ∗
            match rets with
            | [Val.int .w64 ret] =>
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
                ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                  ⌜DebugFinishRel vt.onWrite [closeByte] failed s s' failed_out ∧
                    ret.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
                  DebugListOwn dlPtr fmtPtr failed_out hasFields ∗
                  vt.recv dataPtr s' failed_out
            | _ => ⌜False⌝))
        (fun out _ => onExit out) debugListFinish_l2.entry args := by
  intro args ab
  dsimp only [debugListFinish_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i dp
    refine Entails.trans (Q := ⌜dp = dlPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (⌜dlPtr ≠ 0#64 ∧ dlPtr.toNat % 8 = 0 ∧ dlPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU64 dlPtr .full fmtPtr ∗
       ptsToU8 (dlPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
       ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToUninit (dlPtr + 10#64) 6 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       vt.recv dataPtr s failed))) (by dsimp only [DebugListOwn]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdp, _, hfmt_bnd⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hdl_ne, hdl_al, hdl_bnd⟩ => ?_
    rw [hdp]
    have hctx_res : ctx ⊢
        ⌜(pl.atomAddr closeAtom.id).toNat + [closeByte].length ≤ 2 ^ 64⌝ ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte]) := by
      have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      have hcl : ctx ⊢ ⌜(pl.atomAddr closeAtom.id).toNat + [closeByte].length ≤ 2 ^ 64⌝ ∗
          ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] := by
        have h1 : ctx ⊢ ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] := by
          rw [← hclose_bytes]; exact Entails.trans hclose (roDataAtom_ptsTo hclose_ok hclose_realize)
        exact Entails.trans h1 (ptsTo_discarded_extract_bound (by simp))
      exact Entails.trans hdup (Entails.trans (sepConj_mono vt.hvtable_slot hcl) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hctx_res) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcl_bnd => ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo (dlPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
         ptsToU64 dlPtr .full fmtPtr ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         vt.recv dataPtr s failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := dlPtr + 8#64) (dq := .full) (bs := [if failed then 1#8 else 0#8]) rfl rfl ?_
    rw [decodeLE_w8_singleton]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed
    · -- failed = false -> block 2: write closeByte
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            Bool.false_eq_true, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      wp_erased_enter
      refine Entails.trans (Q := ptsTo dlPtr .full (leBytes64 fmtPtr) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
           ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToUninit (dlPtr + 10#64) 6 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dlPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
      rw [decodeLE_w64_leBytes64]
      wp_erased_pure
      let vtBs := leBytes64 vt.writeStrFn
      have hvt_nw : (⟨vt.vtablePtr + 0x18#64, 8⟩ : Extent).NoWrap := by
        have h := vt.hvtable_bound
        have hadd : (vt.vtablePtr + 0x18#64).toNat = vt.vtablePtr.toNat + 24 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]; rfl
        change (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64
        omega
      have hfmt_nw : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfmt_bnd
      let w2 : WorldState SepProp :=
        ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                   ⟨.immut .discarded, ⟨vt.vtablePtr + 0x18#64, 8⟩⟩ vtBs,
         ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
         ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToUninit (dlPtr + 10#64) 6 ∗ vt.recv dataPtr s false⟩
      have hWs2 : w2.mem.WellSized := by
        refine memStateOfEntries_wellSized _ fun i o b hi => ?_
        match i with
        | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
        | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
        | _ + 2 => simp at hi
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w2 ∗ emp)
        (by
          change _ ⊢ (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
             ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6 ∗ vt.recv dataPtr s false)) ∗ emp)
          dsimp only [ptsToU64]; sep_perm) ?_
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hfmt_nw hWs2
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64, BitVec.add_zero])
        (by simp [MemW.bytes]) ?_
      have hL0 : w2.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
        formatterBytes_readSlice0 _ _ _ _ _
      rw [loadVal_w64_eq hL0]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hfmt_nw hWs2
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        (by simp [MemW.bytes]) ?_
      have hL1 : w2.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
        formatterBytes_readSlice8 _ _ _ _ _
      rw [loadVal_w64_eq hL1]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hvt_nw hWs2
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
        (by simp [MemW.bytes]) ?_
      have hL2 : w2.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeStrFn := rfl
      rw [loadVal_w64_eq hL2]
      refine wpOps_cons_callInd_world_erased (tgt := vt.writeStrFn)
        (F' := ptsTo fmtPtr fdq fmtBs ∗
          ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
          ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToUninit (dlPtr + 10#64) 6)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        hCallWrite ?_ fun retVals => ?_
      · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hsym0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr closeAtom.id := hSym0
        rw [hsym0]
        dsimp only [writeStrV4Spec]
        change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
             ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6 ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
        refine Entails.trans (Q := ((ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte] ∗
            vt.recv dataPtr s false) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6)) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
        rw [sepConj_emp]
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcl_bnd⟩ (Entails.refl _))
      · dsimp only [writeStrV4Spec]
        match hrv : retVals with
        | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
          subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
        | [.int .w64 r0] =>
        subst hrv; dsimp only
        refine Entails.trans (Q := (∃ₛ failed_out : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s [closeByte] s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed_out) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6)) ?_ ?_
        · refine Entails.trans (Q := ((∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [closeByte] s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed_out) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsToU64 dlPtr .full fmtPtr ∗ ptsToU8 (dlPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToUninit (dlPtr + 10#64) 6)) ∗
              ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte]) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
        · refine sepConj_exists_elim_l fun failed_out => ?_
          refine sepConj_exists_elim_l fun s' => ?_
          refine Entails.trans (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨honW, hr0⟩ => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine Entails.trans (Q := ptsTo (dlPtr + 8#64) .full [0#8] ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsToU64 dlPtr .full fmtPtr ∗
               ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToUninit (dlPtr + 10#64) 6 ∗ vt.recv dataPtr s' failed_out))
            (by dsimp only [ptsToU8]; sep_perm) ?_
          refine wpOps_store_full_erased (A := arm64V4Arch) (a := dlPtr + 8#64) (oldBs := [0#8])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
            rfl ?_
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
            envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
          rw [bv_trunc8_of_trunc32_bool hr0]
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          refine Entails.trans ?_ (bupd_intro _)
          rw [emp_sepConj]
          have hown := DebugListOwn_init dlPtr fmtPtr failed_out hasFields hdl_ne hdl_al hdl_bnd
          refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
              (⌜DebugFinishRel vt.onWrite [closeByte] false s s' failed_out ∧
                r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
               DebugListOwn dlPtr fmtPtr failed_out hasFields ∗ vt.recv dataPtr s' failed_out)) ?_ ?_
          · refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                ((ptsToU64 dlPtr .full fmtPtr ∗
                  ptsToU8 (dlPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
                  ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
                  ptsToUninit (dlPtr + 10#64) 6) ∗ vt.recv dataPtr s' failed_out))
              (by dsimp only [ptsToU8]; sep_perm) ?_
            exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨honW, hr0⟩ (sepConj_mono_left _ hown))
          · exact sepConj_mono_right _ (sepExists_intro2 (fun failed_out s' => ⌜DebugFinishRel vt.onWrite [closeByte] false s s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗ DebugListOwn dlPtr fmtPtr failed_out hasFields ∗ vt.recv dataPtr s' failed_out) failed_out s')
    · -- failed = true -> block 1: store 1, return 1
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (dlPtr + 8#64) .full [1#8] ∗
          (ptsToU64 dlPtr .full fmtPtr ∗
           ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToUninit (dlPtr + 10#64) 6 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vt.recv dataPtr s true)) ?_ ?_
      · refine Entails.trans (Q := (ptsTo (dlPtr + 8#64) .full [1#8] ∗
            (ptsToU64 dlPtr .full fmtPtr ∗
             ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToUninit (dlPtr + 10#64) 6 ∗
             ptsTo fmtPtr fdq fmtBs ∗
             vt.recv dataPtr s true)) ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
             ptsTo (pl.atomAddr closeAtom.id) .discarded [closeByte])) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
      · refine wpOps_store_full_erased (A := arm64V4Arch) (a := dlPtr + 8#64) (oldBs := [1#8])
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
          rfl ?_
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
          envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans ?_ (bupd_intro _)
        rw [emp_sepConj]
        have hown := DebugListOwn_init dlPtr fmtPtr true hasFields hdl_ne hdl_al hdl_bnd
        refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
            (⌜DebugFinishRel vt.onWrite [closeByte] true s s true ∧
              (1#64 : BitVec 64).truncate 32 = 1#32⌝ ∗
             DebugListOwn dlPtr fmtPtr true hasFields ∗ vt.recv dataPtr s true)) ?_ ?_
        · refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
              ((ptsToU64 dlPtr .full fmtPtr ∗
                ptsToU8 (dlPtr + 8#64) .full 1#8 ∗
                ptsToU8 (dlPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
                ptsToUninit (dlPtr + 10#64) 6) ∗ vt.recv dataPtr s true))
            (by dsimp only [ptsToU8]; sep_perm) ?_
          exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, rfl⟩ (sepConj_mono_left _ hown))
        · exact sepConj_mono_right _ (sepExists_intro2 (fun failed_out s' => ⌜DebugFinishRel vt.onWrite [closeByte] true s s' failed_out ∧ (1#64 : BitVec 64).truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗ DebugListOwn dlPtr fmtPtr failed_out hasFields ∗ vt.recv dataPtr s' failed_out) true s)
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

/-- Atom-level verification of `core::fmt::builders::DebugList::finish`. -/
public theorem debug_list_finish_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dlPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom pl)
    (hrbrack : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_63Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom.id)
      ctx (debugListFinishSpec vt dlPtr fmtPtr dataPtr fdq flags width prec failed hasFields s) := by
  let closeAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_63Atom
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr closeAtom.id
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
        sp = writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr closeAtom.id) .discarded [0x5d#8] s }
  have hLower := debugListFinish_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact writeStrV4Spec_fnSpecAt vt (pl.atomAddr closeAtom.id) .discarded [0x5d#8] dataPtr s
        (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dlPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            DebugListOwn dlPtr fmtPtr failed hasFields ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜DebugFinishRel vt.onWrite [0x5d#8] failed s s' failed_out ∧
                ret.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
              DebugListOwn dlPtr fmtPtr failed_out hasFields ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc1_1)
    (stackNeed := 32 + vt.stackNeed) (fn := debugListFinish_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  exact debug_finish_wp vt closeAtom 0x5d#8 dlPtr fmtPtr dataPtr fdq flags width prec
    failed hasFields s envCtx rfl ⟨rfl, rfl, rfl⟩ hrbrack (by decide) (by decide) rfl

/-- Atom-level verification of `core::fmt::builders::DebugSet::finish`. -/
public theorem debug_set_finish_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dsPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom pl)
    (hrbrace : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom.id)
      ctx (debugSetFinishSpec vt dsPtr fmtPtr dataPtr fdq flags width prec failed hasFields s) := by
  let closeAtom := lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54Atom
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr closeAtom.id
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
        sp = writeStrV4Spec vt.recv vt.onWrite dataPtr (pl.atomAddr closeAtom.id) .discarded [0x7d#8] s }
  have hLower := debugSetFinish_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr sp hSig hInd => by
      rcases hInd with ⟨rfl, _, rfl⟩
      exact writeStrV4Spec_fnSpecAt vt (pl.atomAddr closeAtom.id) .discarded [0x7d#8] dataPtr s
        (Nat.le_refl _) hSig)
  have hfn_eq : debugSetFinish_l2 = debugListFinish_l2 := rfl
  rw [hfn_eq] at hLower
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dsPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            DebugSetOwn dsPtr fmtPtr failed hasFields ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜DebugFinishRel vt.onWrite [0x7d#8] failed s s' failed_out ∧
                ret.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
              DebugSetOwn dsPtr fmtPtr failed_out hasFields ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc1_1)
    (stackNeed := 32 + vt.stackNeed) (fn := debugListFinish_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  exact debug_finish_wp vt closeAtom 0x7d#8 dsPtr fmtPtr dataPtr fdq flags width prec
    failed hasFields s envCtx rfl ⟨rfl, rfl, rfl⟩ hrbrace (by decide) (by decide) rfl

end V4Builders

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_list"
  from fmt_debug_list_atom_ok as fmt_debug_list_sym_ok

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_set"
  from fmt_debug_set_atom_ok as fmt_debug_set_sym_ok

#derive_fn_specs sym "_RNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entry"
  from debug_set_entry_atom_ok as debug_set_entry_sym_ok

#derive_fn_specs sym "_RNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList5entry"
  from debug_set_entry_atom_ok as debug_list_entry_sym_ok

#derive_fn_specs sym "_RNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finish"
  from debug_list_finish_atom_ok as debug_list_finish_sym_ok

#derive_fn_specs sym "_RNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finish"
  from debug_set_finish_atom_ok as debug_set_finish_sym_ok

end VerifiedLibraries.RustStd
