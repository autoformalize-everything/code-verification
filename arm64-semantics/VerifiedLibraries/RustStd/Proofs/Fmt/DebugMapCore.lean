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
public import VerifiedLibraries.RustStd.Proofs.Fmt.DebugListSet
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.L2.Base
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.DebugMapCoreV4

/-!
# `core::fmt::builders::DebugMap` Core (`VerifiedLibraries.RustStd.Proofs.Fmt.DebugMapCore`)

Defines the reusable `DebugMapOwn` ownership invariant and state-transition relations over an
abstract `FmtWriteVtable`, and verifies the compact (`!alternate`, `flags &&& 0x00800000#32 = 0#32`)
paths of:
- `Formatter::debug_map` (`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_map"]`)
- `DebugMap::finish` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finish"]`)
- `DebugMap::value` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5value"]`)

`DebugMap::key` and `DebugMap::entry` are verified in `VerifiedLibraries.RustStd.Proofs.Fmt.DebugMap`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## `DebugMap` Ownership Invariant & State-Transition Relations -/

public section

/-- Spatial ownership of a 16-byte `core::fmt::builders::DebugMap` at `ptr`:
    `[+0x00] = fmtPtr`, `[+0x08] = failed` (`0` = `Ok`, `1` = `Err`),
    `[+0x09] = hasFields`, `[+0x0a] = hasKey`, `[+0x0b] = isFirst`,
    `[+0x0c..+0x10) = 4-byte padding`. -/
@[expose] def DebugMapOwn (ptr fmtPtr : BitVec 64)
    (failed hasFields hasKey isFirst : Bool) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full fmtPtr ∗
  ptsToU8 (ptr + 8#64) .full (if failed then 1#8 else 0#8) ∗
  ptsToU8 (ptr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
  ptsToU8 (ptr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
  ptsToU8 (ptr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
  ptsToUninit (ptr + 12#64) 4

/-- Non-vacuity witness for `DebugMapOwn` from initial 16-byte builder fields. -/
theorem DebugMapOwn_init (ptr fmtPtr : BitVec 64) (failed hasFields hasKey isFirst : Bool)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 8 = 0) (hbnd : ptr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full fmtPtr ∗
      ptsToU8 (ptr + 8#64) .full (if failed then 1#8 else 0#8) ∗
      ptsToU8 (ptr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToU8 (ptr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
      ptsToU8 (ptr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
      ptsToUninit (ptr + 12#64) 4) ⊢
      DebugMapOwn ptr fmtPtr failed hasFields hasKey isFirst :=
  pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ Entails.rfl

/-- Helper transition: format a map key via `onKeyFmt`, then emit `": "` (`[0x3a#8, 0x20#8]`). -/
@[expose] def DebugMapKeyColonRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (onKeyFmt : σ → σ → Bool → Prop)
    (s s_out : σ) (failed_out : Bool) : Prop :=
  (failed_out = true ∧ onKeyFmt s s_out true) ∨
  ∃ s_mid : σ, onKeyFmt s s_mid false ∧ onWrite s_mid [0x3a#8, 0x20#8] s_out failed_out

/-- Compact (`!alternate`) state-transition relation for `DebugMap::key`:
    - if already `failed = true`, no writes occur and `(s_out, failed_out) = (s, true)`;
    - if `failed = false`: emits `", "` when `hasFields = true`, formats the key via `onKeyFmt`,
      and emits `": "`, short-circuiting on the first failure. -/
@[expose] def DebugMapKeyRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (onKeyFmt : σ → σ → Bool → Prop)
    (failed hasFields : Bool) (s s_out : σ) (failed_out : Bool) : Prop :=
  if failed then
    s_out = s ∧ failed_out = true
  else if hasFields then
    (failed_out = true ∧ onWrite s [0x2c#8, 0x20#8] s_out true) ∨
    ∃ s_mid : σ, onWrite s [0x2c#8, 0x20#8] s_mid false ∧
      DebugMapKeyColonRel onWrite onKeyFmt s_mid s_out failed_out
  else
    DebugMapKeyColonRel onWrite onKeyFmt s s_out failed_out

/-- Compact (`!alternate`) state-transition relation for `DebugMap::value`:
    - if already `failed = true`, no writes occur and `(s_out, failed_out) = (s, true)`;
    - if `failed = false`, formats the value via `onValFmt`. -/
@[expose] def DebugMapValueRel {σ : Type}
    (onValFmt : σ → σ → Bool → Prop)
    (failed : Bool) (s s_out : σ) (failed_out : Bool) : Prop :=
  if failed then s_out = s ∧ failed_out = true
  else onValFmt s s_out failed_out

/-- Compact (`!alternate`) state-transition relation for `DebugMap::entry`:
    executes `DebugMapKeyRel` followed, on success, by `onValFmt`. -/
@[expose] def DebugMapEntryRel {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (onKeyFmt onValFmt : σ → σ → Bool → Prop)
    (failed hasFields : Bool) (s s_out : σ) (failed_out : Bool) : Prop :=
  (failed_out = true ∧ DebugMapKeyRel onWrite onKeyFmt failed hasFields s s_out true) ∨
  ∃ s_k : σ, DebugMapKeyRel onWrite onKeyFmt failed hasFields s s_k false ∧
    onValFmt s_k s_out failed_out

theorem debugMapOwn_open (ptr fmtPtr : BitVec 64)
    (failed hasFields hasKey isFirst : Bool) :
    DebugMapOwn ptr fmtPtr failed hasFields hasKey isFirst ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full (leBytes64 fmtPtr) ∗
      ptsTo (ptr + 8#64) .full [if failed then 1#8 else 0#8] ∗
      ptsTo (ptr + 9#64) .full [if hasFields then 1#8 else 0#8] ∗
      ptsTo (ptr + 10#64) .full [if hasKey then 1#8 else 0#8] ∗
      ptsTo (ptr + 11#64) .full [if isFirst then 1#8 else 0#8] ∗
      ptsToUninit (ptr + 12#64) 4 := by
  unfold DebugMapOwn ptsToU64 ptsToU8
  exact Entails.rfl

theorem debugMapOwn_close (ptr fmtPtr : BitVec 64)
    (failed hasFields hasKey isFirst : Bool) :
    (⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsTo ptr .full (leBytes64 fmtPtr) ∗
      ptsTo (ptr + 8#64) .full [if failed then 1#8 else 0#8] ∗
      ptsTo (ptr + 9#64) .full [if hasFields then 1#8 else 0#8] ∗
      ptsTo (ptr + 10#64) .full [if hasKey then 1#8 else 0#8] ∗
      ptsTo (ptr + 11#64) .full [if isFirst then 1#8 else 0#8] ∗
      ptsToUninit (ptr + 12#64) 4) ⊢
      DebugMapOwn ptr fmtPtr failed hasFields hasKey isFirst := by
  unfold DebugMapOwn ptsToU64 ptsToU8
  exact Entails.rfl

/-- AAPCS64 `sret` contract for `core::fmt::Formatter::debug_map(&mut self) -> DebugMap`.
    Writes `"{"` (`[0x7b#8]`) via `vt.writeStrFn` and initializes the 16-byte `DebugMap` at
    `x8 = dmPtr` with `hasFields = false`, `hasKey = false`, `isFirst = true`. -/
@[expose] def fmtDebugMapSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := 48 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x8 = dmPtr ∧
      rb.x0 = fmtPtr ∧
      dmPtr ≠ 0#64 ∧
      dmPtr.toNat % 8 = 0 ∧
      dmPtr.toNat + 16 ≤ 2 ^ 64 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit dmPtr 16 ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ _ =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗
      DebugMapOwn dmPtr fmtPtr failed false false true ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtDebugMapSpec

/-- AAPCS64 contract for `core::fmt::builders::DebugMap::finish(&mut self) -> fmt::Result`.
    Requires `failed = false → hasKey = false` (no pending partial entry). If `failed = false`,
    writes `"}"` (`[0x7d#8]`) via `vt.writeStrFn`; otherwise returns `1#32` (`Err`). -/
@[expose] def debugMapFinishSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields hasKey isFirst : Bool) (s : σ) : AbiSpec where
  stackNeed := 32 + vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dmPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      (failed = false → hasKey = false)⌝ ∗
    DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜DebugFinishRel vt.onWrite [0x7d#8] failed s s' failed_out ∧
        rb'.x0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
      DebugMapOwn dmPtr fmtPtr failed_out hasFields hasKey isFirst ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugMapFinishSpec

/-- AAPCS64 contract for `core::fmt::builders::DebugMap::value` on the compact (`!alternate`) path.
    Requires `failed = false → hasKey = true`. On success clears `hasKey := false`; always sets
    `hasFields := true` and returns `x0 = dmPtr`. -/
@[expose] def debugMapValueSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ) : AbiSpec where
  stackNeed := 80 + Nat.max 16 vvt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dmPtr ∧
      rb.x1 = valPtr ∧
      rb.x2 = vvt.vtablePtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x00800000#32 = 0#32 ∧
      (failed = false → hasKey = true)⌝ ∗
    DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vvt.valRes ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vvt.valRes ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜rb'.x0 = dmPtr ∧
        DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗
      DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugMapValueSpec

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

private theorem ptsToUninit16_split_map (p : BitVec 64) :
    ptsToUninit p 16 ⊢
      ptsToUninit p 8 ∗
      ptsToUninit (p + 8#64) 1 ∗
      ptsToUninit (p + 9#64) 2 ∗
      ptsToUninit (p + 11#64) 1 ∗
      ptsToUninit (p + 12#64) 4 := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 1) (n := 7) (by decide)
  have h3 := ptsToUninit_add (addr := p + 9#64) (m := 2) (n := 5) (by decide)
  have h4 := ptsToUninit_add (addr := p + 11#64) (m := 1) (n := 4) (by decide)
  have ha1 : p + BitVec.ofNat 64 8 = p + 8#64 := by bv_solve
  have ha2 : p + 8#64 + BitVec.ofNat 64 1 = p + 9#64 := by bv_solve
  have ha3 : p + 9#64 + BitVec.ofNat 64 2 = p + 11#64 := by bv_solve
  have ha4 : p + 11#64 + BitVec.ofNat 64 1 = p + 12#64 := by bv_solve
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3; rw [ha4] at h4
  rw [show (16 : Nat) = 8 + 8 by decide, h1, show (8 : Nat) = 1 + 7 by decide, h2,
      show (7 : Nat) = 2 + 5 by decide, h3, show (5 : Nat) = 1 + 4 by decide, h4]
  sep_perm

private theorem ptsTo_h16_zero_split (p : BitVec 64) :
    ptsTo (p + 9#64) .full [0#8, 0#8] ⊢
      ptsToU8 (p + 9#64) .full 0#8 ∗ ptsToU8 (p + 10#64) .full 0#8 := by
  have hsp := @ptsTo_append (p + 9#64) .full [0#8] [0#8] (by decide)
  have h10 : p + 9#64 + BitVec.ofNat 64 [0#8].length = p + 10#64 := by bv_solve
  rw [h10] at hsp
  exact Entails.of_eq hsp

private theorem ptsTo_pair2_iff (p : BitVec 64) (b0 b1 : BitVec 8) :
    ptsTo (p + 8#64) .full [b0, b1] =
      (ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1) := by
  have h9 : p + 8#64 + BitVec.ofNat 64 [b0].length = p + 9#64 := by bv_solve
  have happ := AtomSep.ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)
  simp only [List.singleton_append] at happ
  rw [h9] at happ
  exact happ

private theorem formatterBytes_len (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    (formatterBytes dataPtr vtablePtr flags width prec).length = 24 := by
  simp [formatterBytes, leBytes64, leBytes32, leBytes16]

private theorem formatterBytes_readSlice0 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 8 =
      leBytes64 dataPtr := by
  unfold AtomSep.Pure.readSlice formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem formatterBytes_readSlice8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 =
      leBytes64 vtablePtr := by
  unfold AtomSep.Pure.readSlice formatterBytes leBytes64 leBytes32 leBytes16; rfl

private theorem formatterBytes_readSlice18 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 18 1 =
      [(flags >>> 16).truncate 8] := by
  simpa [AtomSep.Pure.readSlice] using
    formatterBytes_slice18 dataPtr vtablePtr flags width prec

private theorem ptsTo_discarded_extract_bound {addr : BitVec 64} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr .discarded bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .discarded bs := by
  have hdup : ptsTo addr .discarded bs ⊢ ptsTo addr .discarded bs ∗ ptsTo addr .discarded bs :=
    Entails.of_eq (pers_dup (ptsTo addr .discarded bs))
  exact Entails.trans hdup (sepConj_mono_left _ (ptsTo_addr_bound_of_va hne))

private theorem sepConj_exists_elim_l {α : Type} {Φ : α → SepProp} {Q R : SepProp}
    (h : ∀ x, (Φ x ∗ Q) ⊢ R) :
    ((∃ₛ x, Φ x) ∗ Q) ⊢ R :=
  sepImp_elim (sepExists_elim fun x => sepImp_intro (h x))

private theorem sepExists_intro2 {α β : Type} (Φ : α → β → SepProp) (a : α) (b : β) :
    Φ a b ⊢ ∃ₛ x, ∃ₛ y, Φ x y :=
  Entails.trans (sepExists_intro (Φ a) b) (sepExists_intro (fun x => ∃ₛ y, Φ x y) a)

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

section V4MapCore

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

private def mapWriteStrV4Spec {σ : Type}
    (recv : BitVec 64 → σ → Bool → SepProp)
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre args :=
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2] =>
        ⌜a0 = dataPtr ∧ a1 = strPtr ∧ a2 = BitVec.ofNat 64 bs.length ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo strPtr dq bs ∗
        recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 r0] =>
        ptsTo strPtr dq bs ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜onWrite s bs s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem mapWriteStrV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    {indStack : Nat} (hle : vt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc3_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit vt.writeStrFn
      (V4CallSpec.toCallSpec sig (mapWriteStrV4Spec vt.recv vt.onWrite dataPtr strPtr dq bs s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (vt.hwrite_str dataPtr strPtr dq bs s)

private def mapDebugFmtV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valRes : SepProp) (onFmt : σ → σ → Bool → Prop)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1] =>
        ⌜a0 = valPtr ∧ a1 = fmtPtr⌝ ∗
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

private theorem mapDebugFmtV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (s : σ) {indStack : Nat} (hle : vvt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc2_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit vvt.fmtFn
      (V4CallSpec.toCallSpec sig
        (mapDebugFmtV4Spec vt vvt.valRes vvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (vvt.hfmt s)

/-! ## 1. `core::fmt::Formatter::debug_map` -/

/-- Atom-level verification of `core::fmt::Formatter::debug_map`. -/
public theorem fmt_debug_map_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom pl)
    (hlbrace : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206Atom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom.id)
      ctx (fmtDebugMapSpec vt dmPtr fmtPtr dataPtr fdq flags width prec s) := by
  let openAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206AtomId
  let writeSpec := mapWriteStrV4Spec vt.recv vt.onWrite dataPtr openAddr .discarded [0x7b#8] s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => openAddr
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ spec = writeSpec }
  have hLower := debugMap_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr spec hSig ⟨hfn, _, hsp⟩ => by
      subst hfn; subst hsp
      exact mapWriteStrV4Spec_fnSpecAt vt dataPtr openAddr .discarded [0x7b#8] s (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 1
      pre := fun args =>
        match args with
        | [Val.int .w64 fp, Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dmPtr ∧ fp = fmtPtr ∧
              dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64 ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToUninit dmPtr 16 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗
              DebugMapOwn dmPtr fmtPtr failed false false true ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := ccSret1)
    (stackNeed := 48 + vt.stackNeed) (fn := debugMap_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugMap_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i fp dp
    refine Entails.trans (Q := ⌜dp = dmPtr ∧ fp = fmtPtr ∧
        dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64 ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToUninit dmPtr 16 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       vt.recv dataPtr s false)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdp, hfp, hdm_ne, hdm_al, hdm_bnd, _, hfmt_bnd⟩ => ?_
    rw [hdp, hfp]
    have hctx_res : ctx ⊢
        ⌜openAddr.toNat + [0x7b#8].length ≤ 2 ^ 64⌝ ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo openAddr .discarded [0x7b#8]) := by
      have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      have hop : ctx ⊢ ⌜openAddr.toNat + [0x7b#8].length ≤ 2 ^ 64⌝ ∗
          ptsTo openAddr .discarded [0x7b#8] :=
        Entails.trans (Entails.trans hlbrace (roDataAtom_ptsTo (by decide) rfl))
          (ptsTo_discarded_extract_bound (by decide))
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
       ptsTo openAddr .discarded [0x7b#8] ∗
       ptsToUninit dmPtr 16 ∗ vt.recv dataPtr s false⟩
    have hWs0 : w0.mem.WellSized := by
      refine memStateOfEntries_wellSized _ fun i o b hi => ?_
      match i with
      | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
      | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
      | _ + 2 => simp at hi
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
          (ptsTo openAddr .discarded [0x7b#8] ∗
           ptsToUninit dmPtr 16 ∗ vt.recv dataPtr s false)) ∗ emp)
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
      (F' := ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dmPtr 16)
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
      ⟨rfl, rfl, rfl⟩ ?_ fun retVals => ?_
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hsym0 : arm64V4Arch.symAddr envCtx 0 = openAddr := rfl
      rw [hsym0]
      dsimp only [writeSpec, mapWriteStrV4Spec]
      change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
          (ptsTo openAddr .discarded [0x7b#8] ∗
           ptsToUninit dmPtr 16 ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
      refine Entails.trans (Q := ((ptsTo openAddr .discarded [0x7b#8] ∗ vt.recv dataPtr s false) ∗
          (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dmPtr 16)) ∗
          ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
      rw [sepConj_emp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hop_bnd⟩ (Entails.refl _))
    · dsimp only [writeSpec, mapWriteStrV4Spec]
      match hrv : retVals with
      | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
        subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
      | [.int .w64 r0] =>
      subst hrv; dsimp only
      refine Entails.trans (Q := (∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s [0x7b#8] s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed) ∗
          (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dmPtr 16)) ?_ ?_
      · refine Entails.trans (Q := ((∃ₛ failed : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s [0x7b#8] s' failed ∧ r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed) ∗
            (ptsTo fmtPtr fdq fmtBs ∗ ptsToUninit dmPtr 16)) ∗
            ptsTo openAddr .discarded [0x7b#8]) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
      · refine sepConj_exists_elim_l fun failed => ?_
        refine sepConj_exists_elim_l fun s' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨honW, hr0⟩ => ?_
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        refine Entails.trans (Q := ptsToUninit dmPtr 16 ∗
            (ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsToUninit16_split_map dmPtr)) ?_
        refine Entails.trans (Q := ptsToUninit dmPtr 8 ∗
            (ptsToUninit (dmPtr + 8#64) 1 ∗ ptsToUninit (dmPtr + 9#64) 2 ∗
             ptsToUninit (dmPtr + 11#64) 1 ∗ ptsToUninit (dmPtr + 12#64) 4 ∗
             ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by sep_perm) ?_
        -- Store 1: [dmPtr] := fmtPtr
        refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dmPtr)
          (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
        · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64, BitVec.zero_or]
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
            envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
            BitVec.zero_or, encodeLE_w64_leBytes64]
          wp_erased_pure
          -- Store 2: [dmPtr + 8] := failed
          refine Entails.trans (Q := ptsToUninit (dmPtr + 8#64) 1 ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToUninit (dmPtr + 9#64) 2 ∗
               ptsToUninit (dmPtr + 11#64) 1 ∗ ptsToUninit (dmPtr + 12#64) 4 ∗
               ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by dsimp only [ptsToU64]; sep_perm) ?_
          refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dmPtr + 8#64)
            (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
          · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
          · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
              envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
            rw [bv_trunc8_of_trunc32_bool hr0]
            wp_erased_pure
            -- Store 3: [dmPtr + 9] := 0#16 (hasFields = false, hasKey = false)
            refine Entails.trans (Q := ptsToUninit (dmPtr + 9#64) 2 ∗
                (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
                 ptsToUninit (dmPtr + 11#64) 1 ∗ ptsToUninit (dmPtr + 12#64) 4 ∗
                 ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
            refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dmPtr + 9#64)
              (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
            · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
            · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
                envGet, List.getD, List.getElem?_cons_zero, Option.getD]
              have henc0 : Val.encodeLE .w16 (Val.int .w16 0#16) = [0#8, 0#8] := rfl
              rw [henc0]
              wp_erased_pure
              -- Store 4: [dmPtr + 11] := 1#8 (isFirst = true)
              refine Entails.trans (Q := ptsToUninit (dmPtr + 11#64) 1 ∗
                  (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
                   ptsTo (dmPtr + 9#64) .full [0#8, 0#8] ∗ ptsToUninit (dmPtr + 12#64) 4 ∗
                   ptsTo fmtPtr fdq fmtBs ∗ vt.recv dataPtr s' failed)) (by sep_perm) ?_
              refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := dmPtr + 11#64)
                (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
              · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
              · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
                  envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
                refine wpOps_nil_erased (A := arm64V4Arch) ?_
                refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                dsimp only [envGetList, List.map]
                refine Entails.trans ?_ (bupd_intro _)
                rw [emp_sepConj]
                have hown := DebugMapOwn_init dmPtr fmtPtr failed false false true hdm_ne hdm_al hdm_bnd
                refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                    (⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗
                     DebugMapOwn dmPtr fmtPtr failed false false true ∗ vt.recv dataPtr s' failed)) ?_ ?_
                · refine Entails.trans (Q := ptsTo (dmPtr + 9#64) .full [0#8, 0#8] ∗
                      (ptsTo fmtPtr fdq fmtBs ∗
                       ptsToU64 dmPtr .full fmtPtr ∗
                       ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
                       ptsToU8 (dmPtr + 11#64) .full 1#8 ∗
                       ptsToUninit (dmPtr + 12#64) 4 ∗ vt.recv dataPtr s' failed))
                    (by dsimp only [ptsToU8]; sep_perm) ?_
                  refine Entails.trans (sepConj_mono_left _ (ptsTo_h16_zero_split dmPtr)) ?_
                  refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                      ((ptsToU64 dmPtr .full fmtPtr ∗
                        ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
                        ptsToU8 (dmPtr + 9#64) .full 0#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
                        ptsToU8 (dmPtr + 11#64) .full 1#8 ∗ ptsToUninit (dmPtr + 12#64) 4) ∗
                       vt.recv dataPtr s' failed)) (by sep_perm) ?_
                  exact sepConj_mono_right _ (pure_sepConj_intro_left honW (sepConj_mono_left _ hown))
                · exact sepConj_mono_right _ (sepExists_intro2 (fun failed s' => ⌜vt.onWrite s [0x7b#8] s' failed⌝ ∗ DebugMapOwn dmPtr fmtPtr failed false false true ∗ vt.recv dataPtr s' failed) failed s')
  · exact pure_elim (fun hf => False.elim hf)

#derive_fn_specs sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_map"
  from fmt_debug_map_atom_ok as fmt_debug_map_sym_ok

/-! ## 2. `core::fmt::builders::DebugMap::finish` -/

/-- Atom-level verification of `core::fmt::builders::DebugMap::finish`. -/
public theorem debug_map_finish_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom pl)
    (hrbrace : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54Atom pl)
    (hven_panic : pl.veneerAt rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom.id 0x78 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom.id)
      ctx (debugMapFinishSpec vt dmPtr fmtPtr dataPtr fdq flags width prec failed hasFields hasKey isFirst s) := by
  let _ := hven_panic
  let closeAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54AtomId
  let writeSpec := mapWriteStrV4Spec vt.recv vt.onWrite dataPtr closeAddr .discarded [0x7d#8] s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => closeAddr
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ spec = writeSpec }
  have hLower := debugMapFinish_lower_l2 (onExit := onExit) pl ctx envCtx vt.stackNeed hcode rfl
    (fun sig fnPtr spec hSig ⟨hfn, _, hsp⟩ => by
      subst hfn; subst hsp
      exact mapWriteStrV4Spec_fnSpecAt vt dataPtr closeAddr .discarded [0x7d#8] s (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [Val.int .w64 dp] =>
            ctx ∗
            ⌜dp = dmPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              (failed = false → hasKey = false)⌝ ∗
            DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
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
              DebugMapOwn dmPtr fmtPtr failed_out hasFields hasKey isFirst ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc1_1)
    (stackNeed := 32 + vt.stackNeed) (fn := debugMapFinish_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugMapFinish_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i dp
    refine Entails.trans (Q := ⌜dp = dmPtr ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        (failed = false → hasKey = false)⌝ ∗
      (⌜dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       vt.recv dataPtr s failed))) (by dsimp only [DebugMapOwn]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hdp, _, hfmt_bnd, hnoKey⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hdm_ne, hdm_al, hdm_bnd⟩ => ?_
    rw [hdp]
    have hctx_res : ctx ⊢
        ⌜closeAddr.toNat + [0x7d#8].length ≤ 2 ^ 64⌝ ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo closeAddr .discarded [0x7d#8]) := by
      have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
      have hcl : ctx ⊢ ⌜closeAddr.toNat + [0x7d#8].length ≤ 2 ^ 64⌝ ∗
          ptsTo closeAddr .discarded [0x7d#8] :=
        Entails.trans (Entails.trans hrbrace (roDataAtom_ptsTo (by decide) rfl))
          (ptsTo_discarded_extract_bound (by decide))
      exact Entails.trans hdup (Entails.trans (sepConj_mono vt.hvtable_slot hcl) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hctx_res) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcl_bnd => ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo closeAddr .discarded [0x7d#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         vt.recv dataPtr s failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := dmPtr + 8#64) (dq := .full) (bs := [if failed then 1#8 else 0#8]) rfl rfl ?_
    rw [decodeLE_w8_singleton]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed
    · -- failed = false -> block 2: check hasKey = false -> block 3
      have hkf : hasKey = false := hnoKey rfl
      subst hkf
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            Bool.false_eq_true, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [0#8] ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo closeAddr .discarded [0x7d#8] ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vt.recv dataPtr s false)) (by dsimp only [ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr + 10#64) (dq := .full) (bs := [0#8]) rfl rfl ?_
      rw [decodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 3: write "}"
      wp_erased_enter
      refine Entails.trans (Q := ptsTo dmPtr .full (leBytes64 fmtPtr) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo closeAddr .discarded [0x7d#8] ∗
           ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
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
         ptsTo closeAddr .discarded [0x7d#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗ vt.recv dataPtr s false⟩
      have hWs2 : w2.mem.WellSized := by
        refine memStateOfEntries_wellSized _ fun i o b hi => ?_
        match i with
        | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
        | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
        | _ + 2 => simp at hi
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w2 ∗ emp)
        (by
          change _ ⊢ (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo closeAddr .discarded [0x7d#8] ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ vt.recv dataPtr s false)) ∗ emp)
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
          ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        ⟨rfl, rfl, rfl⟩ ?_ fun retVals => ?_
      · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hsym0 : arm64V4Arch.symAddr envCtx 0 = closeAddr := rfl
        rw [hsym0]
        dsimp only [writeSpec, mapWriteStrV4Spec]
        change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo closeAddr .discarded [0x7d#8] ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
        refine Entails.trans (Q := ((ptsTo closeAddr .discarded [0x7d#8] ∗ vt.recv dataPtr s false) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4)) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
        rw [sepConj_emp]
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcl_bnd⟩ (Entails.refl _))
      · dsimp only [writeSpec, mapWriteStrV4Spec]
        match hrv : retVals with
        | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
          subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
        | [.int .w64 r0] =>
        subst hrv; dsimp only
        refine Entails.trans (Q := (∃ₛ failed_out : Bool, ∃ₛ s' : σ,
            ⌜vt.onWrite s [0x7d#8] s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed_out) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4)) ?_ ?_
        · refine Entails.trans (Q := ((∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s [0x7d#8] s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed_out) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4)) ∗
              ptsTo closeAddr .discarded [0x7d#8]) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
        · refine sepConj_exists_elim_l fun failed_out => ?_
          refine sepConj_exists_elim_l fun s' => ?_
          refine Entails.trans (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨honW, hr0⟩ => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [0#8] ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsToU64 dmPtr .full fmtPtr ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ vt.recv dataPtr s' failed_out))
            (by dsimp only [ptsToU8]; sep_perm) ?_
          refine wpOps_store_full_erased (A := arm64V4Arch) (a := dmPtr + 8#64) (oldBs := [0#8])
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
          have hown := DebugMapOwn_init dmPtr fmtPtr failed_out hasFields false isFirst hdm_ne hdm_al hdm_bnd
          refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
              (⌜DebugFinishRel vt.onWrite [0x7d#8] false s s' failed_out ∧
                r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
               DebugMapOwn dmPtr fmtPtr failed_out hasFields false isFirst ∗ vt.recv dataPtr s' failed_out)) ?_ ?_
          · refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
                ((ptsToU64 dmPtr .full fmtPtr ∗
                  ptsToU8 (dmPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
                  ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
                  ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
                  ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                  ptsToUninit (dmPtr + 12#64) 4) ∗ vt.recv dataPtr s' failed_out))
              (by dsimp only [ptsToU8]; sep_perm) ?_
            exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨honW, hr0⟩ (sepConj_mono_left _ hown))
          · exact sepConj_mono_right _ (sepExists_intro2 (fun failed_out s' => ⌜DebugFinishRel vt.onWrite [0x7d#8] false s s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗ DebugMapOwn dmPtr fmtPtr failed_out hasFields false isFirst ∗ vt.recv dataPtr s' failed_out) failed_out s')
    · -- failed = true -> block 1: store 1, return 1
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [1#8] ∗
          (ptsToU64 dmPtr .full fmtPtr ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vt.recv dataPtr s true)) ?_ ?_
      · refine Entails.trans (Q := (ptsTo (dmPtr + 8#64) .full [1#8] ∗
            (ptsToU64 dmPtr .full fmtPtr ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗
             ptsTo fmtPtr fdq fmtBs ∗
             vt.recv dataPtr s true)) ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
             ptsTo closeAddr .discarded [0x7d#8])) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
      · refine wpOps_store_full_erased (A := arm64V4Arch) (a := dmPtr + 8#64) (oldBs := [1#8])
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
        have hown := DebugMapOwn_init dmPtr fmtPtr true hasFields hasKey isFirst hdm_ne hdm_al hdm_bnd
        refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
            (⌜DebugFinishRel vt.onWrite [0x7d#8] true s s true ∧
              (1#64 : BitVec 64).truncate 32 = (if true then 1#32 else 0#32)⌝ ∗
             DebugMapOwn dmPtr fmtPtr true hasFields hasKey isFirst ∗ vt.recv dataPtr s true)) ?_ ?_
        · refine Entails.trans (Q := ptsTo fmtPtr fdq fmtBs ∗
              ((ptsToU64 dmPtr .full fmtPtr ∗
                ptsToU8 (dmPtr + 8#64) .full 1#8 ∗
                ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
                ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
                ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                ptsToUninit (dmPtr + 12#64) 4) ∗ vt.recv dataPtr s true))
            (by dsimp only [ptsToU8]; sep_perm) ?_
          exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨⟨rfl, rfl⟩, rfl⟩ (sepConj_mono_left _ hown))
        · exact sepConj_mono_right _ (sepExists_intro2 (fun failed_out s' => ⌜DebugFinishRel vt.onWrite [0x7d#8] true s s' failed_out ∧ (1#64 : BitVec 64).truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗ DebugMapOwn dmPtr fmtPtr failed_out hasFields hasKey isFirst ∗ vt.recv dataPtr s' failed_out) true s)
  · exact pure_elim (fun hf => False.elim hf)

#derive_fn_specs sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finish"
  from debug_map_finish_atom_ok as debug_map_finish_sym_ok

/-! ## 3. `core::fmt::builders::DebugMap::value` -/

private theorem debug_map_value_block8 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hdm_ne : dmPtr ≠ 0#64) (hdm_al : dmPtr.toNat % 8 = 0) (hdm_bnd : dmPtr.toNat + 16 ≤ 2 ^ 64)
    (failed_out : Bool) (s' : σ) (failVal : BitVec 64)
    (hf8 : failVal.truncate 8 = if failed_out then 1#8 else 0#8)
    (hrel : DebugMapValueRel vvt.onFmt failed s s' failed_out) :
    (ptsToU64 dmPtr .full fmtPtr ∗
     ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else failed_out) then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
     ptsToUninit (dmPtr + 12#64) 4 ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
     vvt.valRes ∗ vt.recv dataPtr s' failed_out) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugMapValue_l2 ab
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun out _ => onExit out) 8
      [Val.int .w64 failVal, Val.int .w64 dmPtr, Val.int .w64 1#64] := by
  wp_erased_enter; wp_erased_pure
  refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failed then 1#8 else 0#8, if hasFields then 1#8 else 0#8] ∗
      (ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else failed_out) then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       vvt.valRes ∗ vt.recv dataPtr s' failed_out))
    (by rw [ptsTo_pair2_iff]; sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (a := dmPtr + 8#64) (oldBs := [if failed then 1#8 else 0#8, if hasFields then 1#8 else 0#8])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
    rfl ?_
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
    envGet, List.getD, List.getElem?_cons_zero, Option.getD]
  have hv0 : ProofLib.V4.Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 ((failVal.truncate 8).zeroExtend 16) ((1#8).zeroExtend 16))) =
      [if failed_out then 1#8 else 0#8, 1#8] := by
    rw [encodeLE_w16_bvInsertBits8, hf8]
  rw [show BitVec.truncate 8 (1#64 : BitVec 64) = 1#8 from rfl, hv0, ptsTo_pair2_iff]
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [BitVec.zero_or]
  refine Entails.trans ?_ (bupd_intro _)
  rw [emp_sepConj]
  have hown := DebugMapOwn_init dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst
    hdm_ne hdm_al hdm_bnd
  refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vvt.valRes ∗
      (⌜dmPtr = dmPtr ∧ DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗
       DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗
       vt.recv dataPtr s' failed_out)) ?_ ?_
  · refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        vvt.valRes ∗
        ((ptsToU64 dmPtr .full fmtPtr ∗
          ptsToU8 (dmPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 9#64) .full 1#8 ∗
          ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else failed_out) then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4) ∗
         vt.recv dataPtr s' failed_out)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, hrel⟩ (sepConj_mono_left _ hown)))
  · exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro2 (fun failed_out s' => ⌜dmPtr = dmPtr ∧ DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗ DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗ vt.recv dataPtr s' failed_out) failed_out s'))

/-- Atom-level verification of `core::fmt::builders::DebugMap::value` on the compact `!alternate`
    path. -/
public theorem debug_map_value_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom pl)
    (hven_panic : pl.veneerAt rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom.id 0xe4 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom.id)
      ctx (debugMapValueSpec vt dmPtr valPtr fmtPtr dataPtr fdq flags width prec vvt failed hasFields hasKey isFirst s) := by
  let _ := hven_panic
  let fmtSpec := mapDebugFmtV4Spec vt vvt.valRes vvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        fnPtr = vvt.fmtFn ∧ cc = ccId_gpr 2 1 ∧ spec = fmtSpec }
  have hLower := debugMapValue_lower_l2 (onExit := onExit) pl ctx envCtx vvt.stackNeed hcode
    (fun sig fnPtr spec hSig ⟨hfn, _, hsp⟩ => by
      subst hfn; subst hsp
      exact mapDebugFmtV4Spec_fnSpecAt vt valPtr fmtPtr dataPtr fdq flags width prec vvt s (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2] =>
            ctx ∗
            ⌜a0 = dmPtr ∧ a1 = valPtr ∧ a2 = vvt.vtablePtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = true)⌝ ∗
            DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vvt.valRes ∗ vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dmPtr ∧ DebugMapValueRel vvt.onFmt failed s s' failed_out⌝ ∗
              DebugMapOwn dmPtr fmtPtr failed_out true (if failed then hasKey else failed_out) isFirst ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := 80 + vvt.stackNeed) (fn := debugMapValue_l2) (v4Spec := v4Spec)
    (Nat.add_le_add_left (Nat.le_max_right 16 vvt.stackNeed) 80)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugMapValue_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i a0 a1 a2
    refine Entails.trans (Q := ⌜a0 = dmPtr ∧ a1 = valPtr ∧ a2 = vvt.vtablePtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = true)⌝ ∗
      (⌜dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       vvt.valRes ∗ vt.recv dataPtr s failed))) (by dsimp only [DebugMapOwn]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, _, hfmt_bnd, hnoAlt, hneedKey⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hdm_ne, hdm_al, hdm_bnd⟩ => ?_
    rw [ha0, ha1, ha2]
    refine Entails.trans (sepConj_mono_left _ vvt.hvtable_slot) ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
        (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
         ptsToU64 dmPtr .full fmtPtr ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         vvt.valRes ∗ vt.recv dataPtr s failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := dmPtr + 8#64) (dq := .full) (bs := [if failed then 1#8 else 0#8]) rfl rfl ?_
    rw [decodeLE_w8_singleton]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed
    · -- failed = false -> block 1
      have hkt : hasKey = true := hneedKey rfl
      subst hkt
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
            Bool.false_eq_true, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      -- Block 1: load hasKey (= 1#8) -> block 2
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [1#8] ∗
          (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr + 10#64) (dq := .full) (bs := [1#8]) rfl rfl ?_
      rw [decodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 2: load fmtPtr, load flags byte, check !alternate -> block 3
      wp_erased_enter
      refine Entails.trans (Q := ptsTo dmPtr .full (leBytes64 fmtPtr) ∗
          (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
           ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           vvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
      rw [decodeLE_w64_leBytes64]
      wp_erased_pure
      have hfmt_nw : (⟨fmtPtr, fmtBs.length⟩ : Extent).NoWrap := by
        change fmtPtr.toNat + fmtBs.length ≤ 2 ^ 64
        rw [formatterBytes_len]; exact hfmt_bnd
      let w1 : WorldState SepProp :=
        ⟨memStateSingleImmut fdq fmtPtr fmtBs,
         ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗ vvt.valRes ∗ vt.recv dataPtr s false⟩
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w1 ∗ emp)
        (by
          change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
            (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ vvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp
          dsimp only [ptsToU64]; sep_perm) ?_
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
          rw [flags_alt_and_80_eq_zero flags hnoAlt]; rfl) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      -- Block 3: call vvt.fmtFn(valPtr, fmtPtr)
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
          (ptsTo fmtPtr fdq fmtBs ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗ vvt.valRes ∗ vt.recv dataPtr s false))
        (by
          change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
            (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ vvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
          sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := vvt.vtablePtr + 0x18#64) (dq := .discarded) (bs := leBytes64 vvt.fmtFn)
        rfl (by simp [MemW.bytes, leBytes64]) ?_
      rw [decodeLE_w64_leBytes64]
      wp_erased_pure
      refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (F := ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4)
        (by
          dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
          exact ⟨rfl, rfl, rfl⟩) ?_ fun retVals => ?_
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [BitVec.zero_or, BitVec.zero_or]
        dsimp only [fmtSpec, mapDebugFmtV4Spec]
        refine Entails.trans (Q := ((vvt.valRes ∗
            ptsTo fmtPtr fdq fmtBs ∗
            vt.recv dataPtr s false) ∗
            (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4)) ∗
            ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
        rw [sepConj_emp]
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
      · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [fmtSpec, mapDebugFmtV4Spec]
        match hrv : retVals with
        | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
          subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
        | [.int .w64 r0] =>
        subst hrv; dsimp only
        refine Entails.trans (Q := (∃ₛ failed_out : Bool, ∃ₛ s' : σ,
            ⌜vvt.onFmt s s' failed_out ∧ r0.truncate 32 = (if failed_out then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s' failed_out) ∗
            (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗
             ptsTo fmtPtr fdq fmtBs ∗
             vvt.valRes)) (by sep_perm) ?_
        refine sepConj_exists_elim_l fun failed_out => ?_
        refine sepConj_exists_elim_l fun s' => ?_
        refine Entails.trans (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨honF, hr0⟩ => ?_
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        wp_erased_pure
        refine wpOps_nil_erased (A := arm64V4Arch) ?_
        cases failed_out
        · -- failed_out = false -> block 4 -> block 7 (store hasKey := 0) -> block 8
          refine wpTerm_condBr_false_erased (A := arm64V4Arch)
            (by
              simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
              exact bv64_and1_ne0_of_trunc32 hr0) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          wp_erased_enter
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          wp_erased_enter; wp_erased_pure
          refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [1#8] ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗
               ptsTo fmtPtr fdq fmtBs ∗
               vvt.valRes ∗ vt.recv dataPtr s' false)) (by dsimp only [ptsToU8]; sep_perm) ?_
          refine wpOps_store_full_erased (A := arm64V4Arch) (a := dmPtr + 10#64) (oldBs := [1#8])
            (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
            rfl ?_
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
            envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          exact Entails.trans (by dsimp only [ptsToU8]; sep_perm)
            (debug_map_value_block8 vt dmPtr valPtr fmtPtr dataPtr fdq flags width prec vvt
              false hasFields true isFirst s envCtx ab hdm_ne hdm_al hdm_bnd false s' 0#64 rfl honF)
        · -- failed_out = true -> block 6 -> block 8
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
          exact Entails.trans (by sep_perm)
            (debug_map_value_block8 vt dmPtr valPtr fmtPtr dataPtr fdq flags width prec vvt
              false hasFields true isFirst s envCtx ab hdm_ne hdm_al hdm_bnd true s' 1#64 rfl honF)
    · -- failed = true -> block 8 directly!
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
          decide) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      rw [BitVec.zero_or]
      refine Entails.trans (Q := (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 1#8 ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4 ∗
          ptsTo fmtPtr fdq fmtBs ∗
          vvt.valRes ∗ vt.recv dataPtr s true) ∗
          ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn))
        (by dsimp only [ptsToU8]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
      exact debug_map_value_block8 vt dmPtr valPtr fmtPtr dataPtr fdq flags width prec vvt
        true hasFields hasKey isFirst s envCtx ab hdm_ne hdm_al hdm_bnd true s 1#64 rfl ⟨rfl, rfl⟩
  · exact pure_elim (fun hf => False.elim hf)

#derive_fn_specs sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5value"
  from debug_map_value_atom_ok as debug_map_value_sym_ok

end V4MapCore

end VerifiedLibraries.RustStd
