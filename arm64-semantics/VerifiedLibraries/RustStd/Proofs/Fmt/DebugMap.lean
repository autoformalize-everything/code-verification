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
public import VerifiedLibraries.RustStd.Proofs.Fmt.DebugMapCore
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.L2.Base
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.DebugMapV4

/-!
# `core::fmt::builders::DebugMap` (`VerifiedLibraries.RustStd.Proofs.Fmt.DebugMap`)

Verifies the compact (`!alternate`, `flags &&& 0x00800000#32 = 0#32`) paths of `DebugMap::key`
and `DebugMap::entry`, and re-exports `DebugMapCore` (`Formatter::debug_map`, `DebugMap::value`,
`DebugMap::finish`, and `DebugMapOwn` / transition relations):
- `Formatter::debug_map` (`@[fn_spec "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_map"]`)
- `DebugMap::key` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3key"]`)
- `DebugMap::value` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5value"]`)
- `DebugMap::entry` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entry"]`)
- `DebugMap::finish` (`@[fn_spec "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finish"]`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Public Contract Definitions -/

public section

/-- AAPCS64 contract for `core::fmt::builders::DebugMap::key` on the compact (`!alternate`) path.
    Requires `failed = false → hasKey = false`. Writes `", "` when `hasFields = true`, formats the
    key via `kvt.fmtFn`, writes `": "`, sets `hasKey := !failed_out` when `failed = false`, leaves
    `hasFields` and `isFirst` unchanged, and returns `x0 = dmPtr`. -/
@[expose] def debugMapKeySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max 16 (Nat.max vt.stackNeed kvt.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = dmPtr ∧
      rb.x1 = keyPtr ∧
      rb.x2 = kvt.vtablePtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x00800000#32 = 0#32 ∧
      (failed = false → hasKey = false)⌝ ∗
    DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    kvt.valRes ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    kvt.valRes ∗
    ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
      ⌜rb'.x0 = dmPtr ∧
        DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
      DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugMapKeySpec

/-- AAPCS64 contract for `core::fmt::builders::DebugMap::entry` on the compact (`!alternate`) path.
    Calls `DebugMap::key(self, key)` followed on success by `<V as Debug>::fmt`, unconditionally
    setting `hasFields := true`, clearing `hasKey := false` on success, and returning `x0 = dmPtr`. -/
@[expose] def debugMapEntrySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ) : AbiSpec where
  stackNeed := 96 + Nat.max (112 + Nat.max 16 (Nat.max vt.stackNeed kvt.stackNeed)) vvt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dmPtr ∧
      rb.x1 = keyPtr ∧
      rb.x2 = kvt.vtablePtr ∧
      rb.x3 = valPtr ∧
      rb.x4 = vvt.vtablePtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x00800000#32 = 0#32 ∧
      (failed = false → hasKey = false)⌝ ∗
    DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    kvt.valRes ∗
    vvt.valRes ∗
    vt.recv dataPtr s failed
  post := fun _ rb' =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    kvt.valRes ∗
    vvt.valRes ∗
    ∃ₛ failed_out : Bool, ∃ₛ hasKey_out : Bool, ∃ₛ s' : σ,
      ⌜rb'.x0 = dmPtr ∧
        DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧
        (failed_out = false → hasKey_out = false)⌝ ∗
      DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗
      vt.recv dataPtr s' failed_out

#derive_abi_frames debugMapEntrySpec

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

private theorem encodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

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
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64]

private theorem formatterBytes_readSlice8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    AtomSep.Pure.readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 =
      leBytes64 vtablePtr := by
  simp [formatterBytes, AtomSep.Pure.readSlice, leBytes64]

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

private theorem sepExists_intro3 {α β γ : Type} (Φ : α → β → γ → SepProp) (a : α) (b : β) (c : γ) :
    Φ a b c ⊢ ∃ₛ x, ∃ₛ y, ∃ₛ z, Φ x y z :=
  Entails.trans (sepExists_intro (Φ a b) c)
    (Entails.trans (sepExists_intro (fun y => ∃ₛ z, Φ a y z) b)
      (sepExists_intro (fun x => ∃ₛ y, ∃ₛ z, Φ x y z) a))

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

section V4MapKeyEntry

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

private def writeStrV4Spec {σ : Type}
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

private theorem writeStrV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr strPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : σ)
    {indStack : Nat} (hle : vt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc3_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit vt.writeStrFn
      (V4CallSpec.toCallSpec sig (writeStrV4Spec vt.recv vt.onWrite dataPtr strPtr dq bs s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (vt.hwrite_str dataPtr strPtr dq bs s)

private def debugFmtV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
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

private theorem debugFmtV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (dvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (s : σ) {indStack : Nat} (hle : dvt.stackNeed ≤ indStack)
    {sig : CallSig} (hSig : callConvToCallSig? cc2_1 indStack .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit dvt.fmtFn
      (V4CallSpec.toCallSpec sig
        (debugFmtV4Spec vt dvt.valRes dvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec s)) :=
  fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := indStack) hSig hle
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (dvt.hfmt s)

/-! ## 1. `core::fmt::builders::DebugMap::key` -/

private theorem debug_map_key_block2 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hdm_ne : dmPtr ≠ 0#64) (hdm_al : dmPtr.toNat % 8 = 0) (hdm_bnd : dmPtr.toNat + 16 ≤ 2 ^ 64)
    (failed_out : Bool) (s' : σ) (failVal : BitVec 64)
    (hf8 : failVal.truncate 8 = if failed_out then 1#8 else 0#8)
    (hrel : DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out) :
    (ptsToU64 dmPtr .full fmtPtr ∗
     ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else !failed_out) then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
     ptsToUninit (dmPtr + 12#64) 4 ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
     kvt.valRes ∗ vt.recv dataPtr s' failed_out) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugMapKey_l2 ab
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun out _ => onExit out) 2 [Val.int .w64 dmPtr, Val.int .w64 failVal] := by
  wp_erased_enter; wp_erased_pure
  refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
      (ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else !failed_out) then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       kvt.valRes ∗ vt.recv dataPtr s' failed_out))
    (by dsimp only [ptsToU8]; sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (a := dmPtr + 8#64) (oldBs := [if failed then 1#8 else 0#8])
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
    rfl ?_
  simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
    envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
  rw [hf8]
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  rw [BitVec.zero_or]
  refine Entails.trans ?_ (bupd_intro _)
  rw [emp_sepConj]
  have hown := DebugMapOwn_init dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst
    hdm_ne hdm_al hdm_bnd
  refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      kvt.valRes ∗
      (⌜dmPtr = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
       DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
       vt.recv dataPtr s' failed_out)) ?_ ?_
  · refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        kvt.valRes ∗
        ((ptsToU64 dmPtr .full fmtPtr ∗
          ptsToU8 (dmPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else !failed_out) then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4) ∗
         vt.recv dataPtr s' failed_out)) (by dsimp only [ptsToU8]; sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, hrel⟩ (sepConj_mono_left _ hown)))
  · exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro2 (fun failed_out s' => ⌜dmPtr = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗ DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗ vt.recv dataPtr s' failed_out) failed_out s'))

private theorem debug_map_key_block1 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hdm_ne : dmPtr ≠ 0#64) (hdm_al : dmPtr.toNat % 8 = 0) (hdm_bnd : dmPtr.toNat + 16 ≤ 2 ^ 64)
    (s' : σ)
    (hrel : DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' true) :
    (ptsToU64 dmPtr .full fmtPtr ∗
     ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else false) then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
     ptsToUninit (dmPtr + 12#64) 4 ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
     kvt.valRes ∗ vt.recv dataPtr s' true) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugMapKey_l2 ab
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun out _ => onExit out) 1 [Val.int .w64 dmPtr] := by
  wp_erased_enter; wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  exact debug_map_key_block2 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
    failed hasFields hasKey isFirst s envCtx ab hdm_ne hdm_al hdm_bnd true s' 1#64 rfl hrel

private theorem debug_map_key_block7 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr colonAddr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (hasFields isFirst : Bool) (s s0 : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hSym1 : envCtx.symAddr 1 = colonAddr)
    (hCallKey : envCtx.callsInd kvt.fmtFn (ccId_gpr 2 1)
      (debugFmtV4Spec vt kvt.valRes kvt.onFmt keyPtr fmtPtr dataPtr fdq flags width prec s0))
    (hCallColon : ∀ s1 : σ, envCtx.callsInd vt.writeStrFn (ccId_gpr 3 1)
      (writeStrV4Spec vt.recv vt.onWrite dataPtr colonAddr .discarded [0x3a#8, 0x20#8] s1))
    (hcol_bnd : colonAddr.toNat + [0x3a#8, 0x20#8].length ≤ 2 ^ 64)
    (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hdm_ne : dmPtr ≠ 0#64) (hdm_al : dmPtr.toNat % 8 = 0) (hdm_bnd : dmPtr.toNat + 16 ≤ 2 ^ 64)
    (hrel_step : ∀ s' failed_out,
      DebugMapKeyColonRel vt.onWrite kvt.onFmt s0 s' failed_out →
      DebugMapKeyRel vt.onWrite kvt.onFmt false hasFields s s' failed_out) :
    (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
     ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
     ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
     ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
     ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
     ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
     ptsToUninit (dmPtr + 12#64) 4 ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
     kvt.valRes ∗ vt.recv dataPtr s0 false) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugMapKey_l2 ab
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt false hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (!failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt false hasFields s s' failed_out⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out hasFields (!failed_out) isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun out _ => onExit out) 7
      [Val.int .w64 keyPtr, Val.int .w64 kvt.vtablePtr, Val.int .w64 dmPtr, Val.int .w64 fmtPtr] := by
  let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
  let kSpec := debugFmtV4Spec vt kvt.valRes kvt.onFmt keyPtr fmtPtr dataPtr fdq flags width prec s0
  wp_erased_enter; wp_erased_pure
  refine Entails.trans (Q := ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
      (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
       ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
       ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
       ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq fmtBs ∗
       kvt.valRes ∗ vt.recv dataPtr s0 false)) (by sep_perm) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
    (a := kvt.vtablePtr + 0x18#64) (dq := .discarded) (bs := leBytes64 kvt.fmtFn)
    rfl (by simp [MemW.bytes, leBytes64]) ?_
  rw [decodeLE_w64_leBytes64]
  wp_erased_pure
  refine wpOps_callInd_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
    (F := ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
      ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
      ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
      ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
      ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
      ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
      ptsToUninit (dmPtr + 12#64) 4)
    (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
      exact hCallKey) ?_ fun retVals => ?_
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    rw [BitVec.zero_or, BitVec.zero_or]
    dsimp only [kSpec, debugFmtV4Spec]
    refine Entails.trans (Q := ((kvt.valRes ∗
        ptsTo fmtPtr fdq fmtBs ∗
        vt.recv dataPtr s0 false) ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4)) ∗
        ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
    rw [sepConj_emp]
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
    dsimp only [kSpec, debugFmtV4Spec]
    match hrv : retVals with
    | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
      subst hrv; exact pure_sepConj_elim_left (fun hf => False.elim hf)
    | [.int .w64 rK] =>
    subst hrv; dsimp only
    refine Entails.trans (Q := (∃ₛ failedK : Bool, ∃ₛ s1 : σ,
        ⌜kvt.onFmt s0 s1 failedK ∧ rK.truncate 32 = (if failedK then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s1 failedK) ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         kvt.valRes)) (by sep_perm) ?_
    refine sepConj_exists_elim_l fun failedK => ?_
    refine sepConj_exists_elim_l fun s1 => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨honK, hrK⟩ => ?_
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failedK
    · -- Key succeeded -> Block 8: write ": "
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bv64_and1_ne0_of_trunc32 hrK) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      let vtBs := leBytes64 vt.writeStrFn
      have hvt_nw : (⟨vt.vtablePtr + 0x18#64, 8⟩ : Extent).NoWrap := by
        have h := vt.hvtable_bound
        have hadd : (vt.vtablePtr + 0x18#64).toNat = vt.vtablePtr.toNat + 24 := by
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]; rfl
        change (vt.vtablePtr + 0x18#64).toNat + 8 ≤ 2 ^ 64
        omega
      have hfmt_nw : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfmt_bnd
      let w8 : WorldState SepProp :=
        ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                   ⟨.immut .discarded, ⟨vt.vtablePtr + 0x18#64, 8⟩⟩ vtBs,
         ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s1 false⟩
      have hWs8 : w8.mem.WellSized := by
        refine memStateOfEntries_wellSized _ fun i o b hi => ?_
        match i with
        | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
        | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
        | _ + 2 => simp at hi
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w8 ∗ emp)
        (by
          change _ ⊢ (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s1 false)) ∗ emp)
          sep_perm) ?_
      wp_erased_enter
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hfmt_nw hWs8
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
        (by simp [MemW.bytes]) ?_
      have hL0 : w8.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
        formatterBytes_readSlice0 _ _ _ _ _
      rw [loadVal_w64_eq hL0]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hfmt_nw hWs8
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        (by simp [MemW.bytes]) ?_
      have hL1 : w8.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
        formatterBytes_readSlice8 _ _ _ _ _
      rw [loadVal_w64_eq hL1]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hvt_nw hWs8
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
        (by simp [MemW.bytes]) ?_
      have hL2 : w8.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeStrFn := rfl
      rw [loadVal_w64_eq hL2]
      wp_erased_pure
      refine wpOps_cons_callInd_world_erased (tgt := vt.writeStrFn)
        (F' := ptsTo fmtPtr fdq fmtBs ∗
          ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
        (hCallColon s1) ?_ fun retValsC => ?_
      · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hsym1 : arm64V4Arch.symAddr envCtx 1 = colonAddr := hSym1
        rw [hsym1]
        dsimp only [writeStrV4Spec]
        change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
            (ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s1 false)) ∗ emp) ⊢ _
        refine Entails.trans (Q := ((ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗ vt.recv dataPtr s1 false) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
        rw [sepConj_emp]
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcol_bnd⟩ (Entails.refl _))
      · dsimp only [writeStrV4Spec]
        match hrvC : retValsC with
        | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
          subst hrvC; exact pure_sepConj_elim_left (fun hf => False.elim hf)
        | [.int .w64 rC] =>
        subst hrvC; dsimp only
        refine Entails.trans (Q := (∃ₛ failedC : Bool, ∃ₛ s2 : σ,
            ⌜vt.onWrite s1 [0x3a#8, 0x20#8] s2 failedC ∧ rC.truncate 32 = (if failedC then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s2 failedC) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ?_ ?_
        · refine Entails.trans (Q := ((∃ₛ failedC : Bool, ∃ₛ s2 : σ,
              ⌜vt.onWrite s1 [0x3a#8, 0x20#8] s2 failedC ∧ rC.truncate 32 = (if failedC then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s2 failedC) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ∗
              ptsTo colonAddr .discarded [0x3a#8, 0x20#8]) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
        · refine sepConj_exists_elim_l fun failedC => ?_
          refine sepConj_exists_elim_l fun s2 => ?_
          refine Entails.trans (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨honC, hrC⟩ => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          cases failedC
          · -- ": " succeeded -> block 9 -> block 11 (store hasKey := 1) -> block 2
            refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                exact bv64_and1_ne0_of_trunc32 hrC) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            wp_erased_enter
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            wp_erased_enter; wp_erased_pure
            refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [0#8] ∗
                (ptsTo fmtPtr fdq fmtBs ∗
                 ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
                 ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
                 ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                 ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s2 false))
              (by dsimp only [ptsToU8]; sep_perm) ?_
            refine wpOps_store_full_erased (A := arm64V4Arch) (a := dmPtr + 10#64) (oldBs := [0#8])
              (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
              rfl ?_
            simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
              envGet, List.getD, List.getElem?_cons_zero, Option.getD, encodeLE_w8_singleton]
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            exact Entails.trans (by dsimp only [ptsToU8]; sep_perm)
              (debug_map_key_block2 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
                false hasFields false isFirst s envCtx ab hdm_ne hdm_al hdm_bnd false s2 0#64 rfl
                (hrel_step s2 false (Or.inr ⟨s1, honK, honC⟩)))
          · -- ": " failed -> block 1 -> block 2
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                exact bv64_and1_ne0_of_trunc32 hrC) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            exact Entails.trans (by sep_perm)
              (debug_map_key_block1 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
                false hasFields false isFirst s envCtx ab hdm_ne hdm_al hdm_bnd s2
                (hrel_step s2 true (Or.inr ⟨s1, honK, honC⟩)))
    · -- Key failed -> block 1 -> block 2
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by
          simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
          exact bv64_and1_ne0_of_trunc32 hrK) ?_
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (Q := (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4 ∗
          ptsTo fmtPtr fdq fmtBs ∗
          kvt.valRes ∗ vt.recv dataPtr s1 true) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8])) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
      exact debug_map_key_block1 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
        false hasFields false isFirst s envCtx ab hdm_ne hdm_al hdm_bnd s1
        (hrel_step s1 true (Or.inl ⟨rfl, honK⟩))

/-- Atom-level verification of `core::fmt::builders::DebugMap::key` on the compact `!alternate`
    path. -/
public theorem debug_map_key_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom pl)
    (hcomma : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35Atom pl)
    (hcolon : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_36Atom pl)
    (hven_panic : pl.veneerAt rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.id 0x17c = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.id)
      ctx (debugMapKeySpec vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt failed hasFields hasKey isFirst s) := by
  let _ := hven_panic
  let commaAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35AtomId
  let colonAddr := pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_36AtomId
  let indStack := Nat.max vt.stackNeed kvt.stackNeed
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun idx => if idx == 0 then commaAddr else colonAddr
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec =>
        (fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧
          (spec = writeStrV4Spec vt.recv vt.onWrite dataPtr commaAddr .discarded [0x2c#8, 0x20#8] s ∨
           ∃ s1 : σ, spec = writeStrV4Spec vt.recv vt.onWrite dataPtr colonAddr .discarded [0x3a#8, 0x20#8] s1)) ∨
        (fnPtr = kvt.fmtFn ∧ cc = ccId_gpr 2 1 ∧
          ∃ s0 : σ, spec = debugFmtV4Spec vt kvt.valRes kvt.onFmt keyPtr fmtPtr dataPtr fdq flags width prec s0) }
  have hLower := debugMapKey_lower_l2 (onExit := onExit) pl ctx envCtx indStack hcode rfl rfl
    (fun sig fnPtr spec hSig hInd => by
      rcases hInd with ⟨rfl, _, hsp⟩ | ⟨_, hcc, _⟩
      · rcases hsp with rfl | ⟨s1, rfl⟩
        · exact writeStrV4Spec_fnSpecAt vt dataPtr commaAddr .discarded [0x2c#8, 0x20#8] s (Nat.le_max_left _ _) hSig
        · exact writeStrV4Spec_fnSpecAt vt dataPtr colonAddr .discarded [0x3a#8, 0x20#8] s1 (Nat.le_max_left _ _) hSig
      · cases hcc)
    (fun sig fnPtr spec hSig hInd => by
      rcases hInd with ⟨_, hcc, _⟩ | ⟨rfl, _, s0, rfl⟩
      · cases hcc
      · exact debugFmtV4Spec_fnSpecAt vt keyPtr fmtPtr dataPtr fdq flags width prec kvt s0 (Nat.le_max_right _ _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2] =>
            ctx ∗
            ⌜a0 = dmPtr ∧ a1 = keyPtr ∧ a2 = kvt.vtablePtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = false)⌝ ∗
            DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            kvt.valRes ∗ vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            kvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
              DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc3_1)
    (stackNeed := 112 + indStack) (fn := debugMapKey_l2) (v4Spec := v4Spec)
    (Nat.add_le_add_left (Nat.le_max_right 16 indStack) 112)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugMapKey_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i a0 a1 a2
    refine Entails.trans (Q := ⌜a0 = dmPtr ∧ a1 = keyPtr ∧ a2 = kvt.vtablePtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = false)⌝ ∗
      (⌜dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 8#64) .full (if failed then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       kvt.valRes ∗ vt.recv dataPtr s failed))) (by dsimp only [DebugMapOwn]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, _, hfmt_bnd, hnoAlt, hnoKey⟩ => ?_
    refine pure_sepConj_elim_left fun ⟨hdm_ne, hdm_al, hdm_bnd⟩ => ?_
    rw [ha0, ha1, ha2]
    have hctx_res : ctx ⊢
        ⌜commaAddr.toNat + [0x2c#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
        ⌜colonAddr.toNat + [0x3a#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
        ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
        ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
        ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
        ptsTo colonAddr .discarded [0x3a#8, 0x20#8] := by
      have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
        have h1 : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
        exact Entails.trans h1 (Entails.trans (sepConj_mono h1 h1) (by sep_perm))
      have hcm : ctx ⊢ ⌜commaAddr.toNat + [0x2c#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
          ptsTo commaAddr .discarded [0x2c#8, 0x20#8] :=
        Entails.trans (Entails.trans hcomma (roDataAtom_ptsTo (by decide) rfl))
          (ptsTo_discarded_extract_bound (by decide))
      have hcl : ctx ⊢ ⌜colonAddr.toNat + [0x3a#8, 0x20#8].length ≤ 2 ^ 64⌝ ∗
          ptsTo colonAddr .discarded [0x3a#8, 0x20#8] :=
        Entails.trans (Entails.trans hcolon (roDataAtom_ptsTo (by decide) rfl))
          (ptsTo_discarded_extract_bound (by decide))
      exact Entails.trans hdup
        (Entails.trans (sepConj_mono vt.hvtable_slot (sepConj_mono kvt.hvtable_slot (sepConj_mono hcm hcl)))
          (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hctx_res) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcm_bnd => ?_
    refine pure_sepConj_elim_left fun hcl_bnd => ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    -- Block 0: load failed at [dmPtr + 8]
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failed then 1#8 else 0#8] ∗
        (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
         ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
         ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full (if hasKey then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗
         ptsTo fmtPtr fdq fmtBs ∗
         kvt.valRes ∗ vt.recv dataPtr s failed)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := dmPtr + 8#64) (dq := .full) (bs := [if failed then 1#8 else 0#8]) rfl rfl ?_
    rw [decodeLE_w8_singleton]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases failed
    · -- failed = false -> block 3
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
      -- Block 3: load hasKey (= 0#8) -> block 4
      wp_erased_enter; wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [0#8] ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
           ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU8]; sep_perm) ?_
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
      -- Block 4: load fmtPtr, hasFields, flags[2] -> block 5
      wp_erased_enter
      refine Entails.trans (Q := ptsTo dmPtr .full (leBytes64 fmtPtr) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
           ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
           ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
      rw [decodeLE_w64_leBytes64]
      wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 9#64) .full [if hasFields then 1#8 else 0#8] ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
           ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ vt.recv dataPtr s false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr + 9#64) (dq := .full) (bs := [if hasFields then 1#8 else 0#8]) rfl rfl ?_
      rw [decodeLE_w8_singleton]
      wp_erased_pure
      have hfmt_nw : (⟨fmtPtr, fmtBs.length⟩ : Extent).NoWrap := by
        change fmtPtr.toNat + fmtBs.length ≤ 2 ^ 64
        rw [formatterBytes_len]; exact hfmt_bnd
      let w4 : WorldState SepProp :=
        ⟨memStateSingleImmut fdq fmtPtr fmtBs,
         ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
         ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
         ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
         ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
         ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
         ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
         ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
         ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false⟩
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w4 ∗ emp)
        (by
          change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
            (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
             ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
             ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
             ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp
          dsimp only [ptsToU8]; sep_perm) ?_
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 18) rfl hfmt_nw
        (memStateSingleImmut_wellSized _ _ _)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
        (by change 18 + 1 ≤ fmtBs.length; rw [formatterBytes_len]; omega) ?_
      have hL18 : w4.mem.readSlice ⟨0, 18, MemW.w8.bytes⟩ = [(flags >>> 16).truncate 8] :=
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
      -- Block 5: branch on hasFields
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      cases hasFields
      · -- hasFields = false -> block 7 directly
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
              Bool.false_eq_true, ↓reduceIte]
            decide) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans (Q := (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
            ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
            ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
            ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
            ptsToU8 (dmPtr + 9#64) .full 0#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
            ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
            ptsToUninit (dmPtr + 12#64) 4 ∗
            ptsTo fmtPtr fdq fmtBs ∗
            kvt.valRes ∗ vt.recv dataPtr s false) ∗
            ptsTo commaAddr .discarded [0x2c#8, 0x20#8])
          (by
            change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
               ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
               ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
               ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
            sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
        exact debug_map_key_block7 vt dmPtr keyPtr fmtPtr dataPtr colonAddr fdq flags width prec kvt
          false isFirst s s envCtx ab rfl
          (Or.inr ⟨rfl, rfl, s, rfl⟩) (fun s1 => Or.inl ⟨rfl, rfl, Or.inr ⟨s1, rfl⟩⟩)
          hcl_bnd hfmt_bnd hdm_ne hdm_al hdm_bnd (fun _ _ h => h)
      · -- hasFields = true -> block 6: write ", " -> block 7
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
        let w6 : WorldState SepProp :=
          ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                     ⟨.immut .discarded, ⟨vt.vtablePtr + 0x18#64, 8⟩⟩ vtBs,
           ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
           ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false⟩
        have hWs6 : w6.mem.WellSized := by
          refine memStateOfEntries_wellSized _ fun i o b hi => ?_
          match i with
          | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_len _ _ _ _ _
          | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs, leBytes64]
          | _ + 2 => simp at hi
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w6 ∗ emp)
          (by
            change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
               ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
               ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
               ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp ⊢
              (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
               (ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
                ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
                ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
                ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
                ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
                ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp)
            sep_perm) ?_
        wp_erased_enter
        refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hfmt_nw24 hWs6
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
          (by simp [MemW.bytes]) ?_
        have hL0 : w6.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
          formatterBytes_readSlice0 _ _ _ _ _
        rw [loadVal_w64_eq hL0]
        wp_erased_pure
        refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hfmt_nw24 hWs6
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
          (by simp [MemW.bytes]) ?_
        have hL1 : w6.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
          formatterBytes_readSlice8 _ _ _ _ _
        rw [loadVal_w64_eq hL1]
        wp_erased_pure
        refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hvt_nw hWs6
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, BitVec.add_zero])
          (by simp [MemW.bytes]) ?_
        have hL2 : w6.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeStrFn := rfl
        rw [loadVal_w64_eq hL2]
        wp_erased_pure
        refine wpOps_cons_callInd_world_erased (tgt := vt.writeStrFn)
          (F' := ptsTo fmtPtr fdq fmtBs ∗
            ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
            ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
            ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
            ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
            ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
            ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
            ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64])
          (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) ?_ fun retValsCm => ?_
        · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hsym0 : arm64V4Arch.symAddr envCtx 0 = commaAddr := rfl
          rw [hsym0]
          dsimp only [writeStrV4Spec]
          change (((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗ emp)) ∗
              (ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
               ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
               ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vt.recv dataPtr s false)) ∗ emp) ⊢ _
          refine Entails.trans (Q := (ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗ vt.recv dataPtr s false) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
               ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
               ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) (by sep_perm) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcm_bnd⟩ (Entails.refl _))
        · dsimp only [writeStrV4Spec]
          match hrvCm : retValsCm with
          | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
            subst hrvCm; exact pure_sepConj_elim_left (fun hf => False.elim hf)
          | [.int .w64 rCm] =>
          subst hrvCm; dsimp only
          refine Entails.trans (Q := (∃ₛ failedCm : Bool, ∃ₛ s_mid : σ,
              ⌜vt.onWrite s [0x2c#8, 0x20#8] s_mid failedCm ∧ rCm.truncate 32 = (if failedCm then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s_mid failedCm) ∗
              (ptsTo fmtPtr fdq fmtBs ∗
               ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
               ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
               ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
               ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ?_ ?_
          · refine Entails.trans (Q := ((∃ₛ failedCm : Bool, ∃ₛ s_mid : σ,
                ⌜vt.onWrite s [0x2c#8, 0x20#8] s_mid failedCm ∧ rCm.truncate 32 = (if failedCm then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s_mid failedCm) ∗
                (ptsTo fmtPtr fdq fmtBs ∗
                 ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
                 ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
                 ptsTo colonAddr .discarded [0x3a#8, 0x20#8] ∗
                 ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
                 ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
                 ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                 ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ∗
                ptsTo commaAddr .discarded [0x2c#8, 0x20#8]) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
          · refine sepConj_exists_elim_l fun failedCm => ?_
            refine sepConj_exists_elim_l fun s_mid => ?_
            refine Entails.trans (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨honCm, hrCm⟩ => ?_
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
            wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            cases failedCm
            · -- Comma succeeded -> Block 7
              refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                (by
                  simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                  exact bv64_and1_ne0_of_trunc32 hrCm) ?_
              dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              simp only [BitVec.zero_or]
              exact Entails.trans (by sep_perm)
                (debug_map_key_block7 vt dmPtr keyPtr fmtPtr dataPtr colonAddr fdq flags width prec kvt
                  true isFirst s s_mid envCtx ab rfl
                  (Or.inr ⟨rfl, rfl, s_mid, rfl⟩) (fun s1 => Or.inl ⟨rfl, rfl, Or.inr ⟨s1, rfl⟩⟩)
                  hcl_bnd hfmt_bnd hdm_ne hdm_al hdm_bnd
                  (fun s' fo hkc => Or.inr ⟨s_mid, honCm, hkc⟩))
            · -- Comma failed -> Block 1 -> Block 2
              refine wpTerm_condBr_true_erased (A := arm64V4Arch)
                (by
                  simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                  exact bv64_and1_ne0_of_trunc32 hrCm) ?_
              dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              refine Entails.trans (Q := (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
                  ptsToU8 (dmPtr + 9#64) .full 1#8 ∗ ptsToU8 (dmPtr + 10#64) .full 0#8 ∗
                  ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
                  ptsToUninit (dmPtr + 12#64) 4 ∗
                  ptsTo fmtPtr fdq fmtBs ∗
                  kvt.valRes ∗ vt.recv dataPtr s_mid true) ∗
                  (ptsTo (vt.vtablePtr + 0x18#64) .discarded vtBs ∗
                   ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
                   ptsTo colonAddr .discarded [0x3a#8, 0x20#8])) (by sep_perm) ?_
              refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
              exact debug_map_key_block1 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
                false true false isFirst s envCtx ab hdm_ne hdm_al hdm_bnd s_mid
                (Or.inl ⟨rfl, honCm⟩)
    · -- failed = true -> block 1 -> block 2
      refine wpTerm_condBr_false_erased (A := arm64V4Arch)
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
          kvt.valRes ∗ vt.recv dataPtr s true) ∗
          (ptsTo (vt.vtablePtr + 0x18#64) .discarded (leBytes64 vt.writeStrFn) ∗
           ptsTo (kvt.vtablePtr + 0x18#64) .discarded (leBytes64 kvt.fmtFn) ∗
           ptsTo commaAddr .discarded [0x2c#8, 0x20#8] ∗
           ptsTo colonAddr .discarded [0x3a#8, 0x20#8]))
        (by dsimp only [ptsToU8]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
      exact debug_map_key_block1 vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt
        true hasFields hasKey isFirst s envCtx ab hdm_ne hdm_al hdm_bnd s ⟨rfl, rfl⟩
  · exact pure_elim (fun hf => False.elim hf)

#derive_fn_specs sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3key"
  from debug_map_key_atom_ok as debug_map_key_sym_ok

/-! ## 2. `core::fmt::builders::DebugMap::entry` -/

private def debugMapKeyV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre args :=
    match args with
    | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2] =>
        ⌜a0 = dmPtr ∧ a1 = keyPtr ∧ a2 = kvt.vtablePtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = false)⌝ ∗
        DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        kvt.valRes ∗ vt.recv dataPtr s failed
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 ret] =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        kvt.valRes ∗
        ∃ₛ failed_out : Bool, ∃ₛ s' : σ,
          ⌜ret = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s s' failed_out⌝ ∗
          DebugMapOwn dmPtr fmtPtr failed_out hasFields (if failed then hasKey else !failed_out) isFirst ∗
          vt.recv dataPtr s' failed_out
    | _ => ⌜False⌝

private theorem debug_map_entry_block8 {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields isFirst : Bool) (s : σ)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hdm_ne : dmPtr ≠ 0#64) (hdm_al : dmPtr.toNat % 8 = 0) (hdm_bnd : dmPtr.toNat + 16 ≤ 2 ^ 64)
    (failedPrev failed_out hasKey_out : Bool) (s' : σ) (failVal : BitVec 64)
    (hf8 : failVal.truncate 8 = if failed_out then 1#8 else 0#8)
    (hrel : DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out)
    (hkey_out : failed_out = false → hasKey_out = false) :
    (ptsToU64 dmPtr .full fmtPtr ∗
     ptsToU8 (dmPtr + 8#64) .full (if failedPrev then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 10#64) .full (if hasKey_out then 1#8 else 0#8) ∗
     ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
     ptsToUninit (dmPtr + 12#64) 4 ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
     kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr s' failed_out) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } debugMapEntry_l2 ab
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗ vvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ hasKey_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧
                  DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧
                  (failed_out = false → hasKey_out = false)⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun rets =>
        |==> (emp ∗
          match rets with
          | [Val.int .w64 ret] =>
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              kvt.valRes ∗ vvt.valRes ∗
              ∃ₛ failed_out : Bool, ∃ₛ hasKey_out : Bool, ∃ₛ s' : σ,
                ⌜ret = dmPtr ∧
                  DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧
                  (failed_out = false → hasKey_out = false)⌝ ∗
                DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗
                vt.recv dataPtr s' failed_out
          | _ => ⌜False⌝))
      (fun out _ => onExit out) 8
      [Val.int .w64 failVal, Val.int .w64 dmPtr, Val.int .w64 1#64] := by
  wp_erased_enter; wp_erased_pure
  refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failedPrev then 1#8 else 0#8, if hasFields then 1#8 else 0#8] ∗
      (ptsToU64 dmPtr .full fmtPtr ∗
       ptsToU8 (dmPtr + 10#64) .full (if hasKey_out then 1#8 else 0#8) ∗
       ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
       ptsToUninit (dmPtr + 12#64) 4 ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr s' failed_out))
    (by rw [ptsTo_pair2_iff]; sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch)
    (a := dmPtr + 8#64) (oldBs := [if failedPrev then 1#8 else 0#8, if hasFields then 1#8 else 0#8])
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
  have hown := DebugMapOwn_init dmPtr fmtPtr failed_out true hasKey_out isFirst hdm_ne hdm_al hdm_bnd
  refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      kvt.valRes ∗ vvt.valRes ∗
      (⌜dmPtr = dmPtr ∧
        DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧
        (failed_out = false → hasKey_out = false)⌝ ∗
       DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗
       vt.recv dataPtr s' failed_out)) ?_ ?_
  · refine Entails.trans (Q := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
        kvt.valRes ∗ vvt.valRes ∗
        ((ptsToU64 dmPtr .full fmtPtr ∗
          ptsToU8 (dmPtr + 8#64) .full (if failed_out then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 9#64) .full 1#8 ∗
          ptsToU8 (dmPtr + 10#64) .full (if hasKey_out then 1#8 else 0#8) ∗
          ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
          ptsToUninit (dmPtr + 12#64) 4) ∗
         vt.recv dataPtr s' failed_out)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, hrel, hkey_out⟩ (sepConj_mono_left _ hown))))
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro3 (fun failed_out hasKey_out s' => ⌜dmPtr = dmPtr ∧ DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧ (failed_out = false → hasKey_out = false)⌝ ∗ DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗ vt.recv dataPtr s' failed_out) failed_out hasKey_out s')))

/-- Atom-level verification of `core::fmt::builders::DebugMap::entry` on the compact `!alternate`
    path (calling `debug_map_key_sym_ok`). -/
public theorem debug_map_entry_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (dmPtr keyPtr valPtr fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16)
    (kvt : DebugFmtVtable vt keyPtr fmtPtr dataPtr fdq flags width prec)
    (vvt : DebugFmtVtable vt valPtr fmtPtr dataPtr fdq flags width prec)
    (failed hasFields hasKey isFirst : Bool) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom pl)
    (hven_key : pl.veneerAt rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom.id 0x20 = none)
    (hsym_key : pl.symAddr "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3key" =
      pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.id)
    (hcode_key : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom pl)
    (hcomma : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35Atom pl)
    (hcolon : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_36Atom pl)
    (hven_key_panic : pl.veneerAt rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.id 0x17c = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom.id)
      ctx (debugMapEntrySpec vt dmPtr keyPtr valPtr fmtPtr dataPtr fdq flags width prec kvt vvt failed hasFields hasKey isFirst s) := by
  let keyStack := 112 + Nat.max 16 (Nat.max vt.stackNeed kvt.stackNeed)
  let calleeMaxStack := Nat.max keyStack vvt.stackNeed
  let keySpec := debugMapKeyV4Spec vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec kvt failed hasFields hasKey isFirst s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = keySpec
      callsInd := fun fnPtr cc spec =>
        fnPtr = vvt.fmtFn ∧ cc = ccId_gpr 2 1 ∧
        ∃ sK : σ, spec = debugFmtV4Spec vt vvt.valRes vvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec sK }
  have hKeyOk := debug_map_key_sym_ok ctx hsym_key vt dmPtr keyPtr fmtPtr dataPtr fdq flags width prec
    kvt failed hasFields hasKey isFirst s hcode_key hcomma hcolon hven_key_panic
  have hLower := debugMapEntry_lower_l2 (onExit := onExit) pl ctx envCtx calleeMaxStack keyStack vvt.stackNeed
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) hcode hven_key
    (fun sig spec hSig ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := keyStack) hSig (Nat.le_refl _)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hKeyOk)
    (fun sig fnPtr spec hSig ⟨hfn, _, sK, hsp⟩ => by
      subst hfn; subst hsp
      exact debugFmtV4Spec_fnSpecAt vt valPtr fmtPtr dataPtr fdq flags width prec vvt sK (Nat.le_refl _) hSig)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 5 1
      pre := fun args =>
        match args with
        | [Val.int .w64 a0, Val.int .w64 a1, Val.int .w64 a2, Val.int .w64 a3, Val.int .w64 a4] =>
            ctx ∗
            ⌜a0 = dmPtr ∧ a1 = keyPtr ∧ a2 = kvt.vtablePtr ∧ a3 = valPtr ∧ a4 = vvt.vtablePtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = false)⌝ ∗
            DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr s failed
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            kvt.valRes ∗ vvt.valRes ∗
            ∃ₛ failed_out : Bool, ∃ₛ hasKey_out : Bool, ∃ₛ s' : σ,
              ⌜ret = dmPtr ∧
                DebugMapEntryRel vt.onWrite kvt.onFmt vvt.onFmt failed hasFields s s' failed_out ∧
                (failed_out = false → hasKey_out = false)⌝ ∗
              DebugMapOwn dmPtr fmtPtr failed_out true hasKey_out isFirst ∗
              vt.recv dataPtr s' failed_out
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc5_1)
    (stackNeed := 96 + calleeMaxStack) (fn := debugMapEntry_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, debugMapEntry_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i a0 a1 a2 a3 a4
    refine Entails.trans (Q := ⌜a0 = dmPtr ∧ a1 = keyPtr ∧ a2 = kvt.vtablePtr ∧ a3 = valPtr ∧ a4 = vvt.vtablePtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x00800000#32 = 0#32 ∧ (failed = false → hasKey = false)⌝ ∗
      (ctx ∗ DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
       kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr s failed)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, ha1, ha2, ha3, ha4, hfmtAl, hfmtBd, hnoAlt, hnoKey⟩ => ?_
    rw [ha0, ha1, ha2, ha3, ha4]
    refine Entails.trans (sepConj_mono_left _ vvt.hvtable_slot) ?_
    let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
    -- Block 0: call DebugMap::key(dmPtr, keyPtr, kvt.vtablePtr)
    wp_erased_enter; wp_erased_pure
    refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      (F := ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗ vvt.valRes)
      ⟨rfl, rfl, rfl⟩ ?_ fun retValsK => ?_
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      dsimp only [keySpec, debugMapKeyV4Spec]
      refine Entails.trans (Q := (DebugMapOwn dmPtr fmtPtr failed hasFields hasKey isFirst ∗
          ptsTo fmtPtr fdq fmtBs ∗
          kvt.valRes ∗ vt.recv dataPtr s failed) ∗
          (ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗ vvt.valRes)) (by sep_perm) ?_
      exact sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfmtAl, hfmtBd, hnoAlt, hnoKey⟩ (Entails.refl _))
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
      dsimp only [keySpec, debugMapKeyV4Spec]
      match hrvK : retValsK with
      | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
        subst hrvK; exact pure_sepConj_elim_left (fun hf => False.elim hf)
      | [.int .w64 retK] =>
      subst hrvK; dsimp only
      refine Entails.trans (Q := (∃ₛ failedK : Bool, ∃ₛ sK : σ,
          ⌜retK = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s sK failedK⌝ ∗
          DebugMapOwn dmPtr fmtPtr failedK hasFields (if failed then hasKey else !failedK) isFirst ∗
          vt.recv dataPtr sK failedK) ∗
          (ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗ vvt.valRes))
        (by sep_perm) ?_
      refine sepConj_exists_elim_l fun failedK => ?_
      refine sepConj_exists_elim_l fun sK => ?_
      refine Entails.trans (Q := ⌜retK = dmPtr ∧ DebugMapKeyRel vt.onWrite kvt.onFmt failed hasFields s sK failedK⌝ ∗
          (⌜dmPtr ≠ 0#64 ∧ dmPtr.toNat % 8 = 0 ∧ dmPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          (ptsToU64 dmPtr .full fmtPtr ∗
           ptsToU8 (dmPtr + 8#64) .full (if failedK then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else !failedK) then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
           vvt.valRes ∗ vt.recv dataPtr sK failedK))) (by dsimp only [DebugMapOwn]; sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hretK, honK⟩ => ?_
      refine pure_sepConj_elim_left fun ⟨hdm_ne, hdm_al, hdm_bnd⟩ => ?_
      rw [hretK]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_erased_pure
      refine Entails.trans (Q := ptsTo (dmPtr + 8#64) .full [if failedK then 1#8 else 0#8] ∗
          (ptsToU64 dmPtr .full fmtPtr ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else !failedK) then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           ptsTo fmtPtr fdq fmtBs ∗
           kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
           vvt.valRes ∗ vt.recv dataPtr sK failedK)) (by dsimp only [ptsToU8]; sep_perm) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (a := dmPtr + 8#64) (dq := .full) (bs := [if failedK then 1#8 else 0#8]) rfl rfl ?_
      rw [decodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      cases failedK
      · -- failedK = false -> failed must be false! -> Block 1
        have hfailEntry : failed = false := by
          cases failed
          · rfl
          · simp [DebugMapKeyRel] at honK
        subst hfailEntry
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool,
              Bool.false_eq_true, ↓reduceIte]
            decide) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        simp only [BitVec.zero_or]
        -- Block 1: load hasKey (= 1#8) -> block 2
        wp_erased_enter; wp_erased_pure
        refine Entails.trans (Q := ptsTo (dmPtr + 10#64) .full [1#8] ∗
            (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗
             ptsTo fmtPtr fdq fmtBs ∗
             kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
             vvt.valRes ∗ vt.recv dataPtr sK false)) (by dsimp only [ptsToU8]; sep_perm) ?_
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
        -- Block 2: load fmtPtr, load flags[2] -> block 3
        wp_erased_enter
        refine Entails.trans (Q := ptsTo dmPtr .full (leBytes64 fmtPtr) ∗
            (ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗
             ptsTo fmtPtr fdq fmtBs ∗
             kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
             vvt.valRes ∗ vt.recv dataPtr sK false)) (by dsimp only [ptsToU64, ptsToU8]; sep_perm) ?_
        refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
          (a := dmPtr) (dq := .full) (bs := leBytes64 fmtPtr) rfl (by simp [MemW.bytes, leBytes64]) ?_
        rw [decodeLE_w64_leBytes64]
        wp_erased_pure
        have hfmt_nw : (⟨fmtPtr, fmtBs.length⟩ : Extent).NoWrap := by
          change fmtPtr.toNat + fmtBs.length ≤ 2 ^ 64
          rw [formatterBytes_len]; exact hfmtBd
        let w2 : WorldState SepProp :=
          ⟨memStateSingleImmut fdq fmtPtr fmtBs,
           ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
           ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
           ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
           ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
           ptsToUninit (dmPtr + 12#64) 4 ∗
           kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
           vvt.valRes ∗ vt.recv dataPtr sK false⟩
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w2 ∗ emp)
          (by
            change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗
               kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
               vvt.valRes ∗ vt.recv dataPtr sK false)) ∗ emp
            dsimp only [ptsToU64]; sep_perm) ?_
        refine wpOps_cons_load_world_off_erased (oid := 0) (off := 18) rfl hfmt_nw
          (memStateSingleImmut_wellSized _ _ _)
          (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64])
          (by change 18 + 1 ≤ fmtBs.length; rw [formatterBytes_len]; omega) ?_
        have hL18 : w2.mem.readSlice ⟨0, 18, MemW.w8.bytes⟩ = [(flags >>> 16).truncate 8] :=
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
        let vSpec := debugFmtV4Spec vt vvt.valRes vvt.onFmt valPtr fmtPtr dataPtr fdq flags width prec sK
        wp_erased_enter; wp_erased_pure
        refine Entails.trans (Q := ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
            (ptsTo fmtPtr fdq fmtBs ∗
             ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
             ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
             ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
             ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
             ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr sK false))
          (by
            change ((ptsTo fmtPtr fdq fmtBs ∗ emp) ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗
               kvt.valRes ∗ ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn) ∗
               vvt.valRes ∗ vt.recv dataPtr sK false)) ∗ emp ⊢ _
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
            ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)
          (by
            dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.as64]
            exact ⟨rfl, rfl, sK, rfl⟩) ?_ fun retValsV => ?_
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          rw [BitVec.zero_or]
          dsimp only [vSpec, debugFmtV4Spec]
          refine Entails.trans (Q := ((vvt.valRes ∗
              ptsTo fmtPtr fdq fmtBs ∗
              vt.recv dataPtr sK false) ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗ kvt.valRes)) ∗
              ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn)) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_right _ (affine_elim _)) ?_
          rw [sepConj_emp]
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [vSpec, debugFmtV4Spec]
          match hrvV : retValsV with
          | [] | .int .w8 _ :: _ | .int .w16 _ :: _ | .int .w32 _ :: _ | .bool _ :: _ | .v128 _ :: _ | .int .w64 _ :: _ :: _ =>
            subst hrvV; exact pure_sepConj_elim_left (fun hf => False.elim hf)
          | [.int .w64 rV] =>
          subst hrvV; dsimp only
          refine Entails.trans (Q := (∃ₛ failedV : Bool, ∃ₛ sV : σ,
              ⌜vvt.onFmt sK sV failedV ∧ rV.truncate 32 = (if failedV then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr sV failedV) ∗
              (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 0#8 ∗
               ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
               ptsToU8 (dmPtr + 10#64) .full 1#8 ∗
               ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
               ptsToUninit (dmPtr + 12#64) 4 ∗
               ptsTo fmtPtr fdq fmtBs ∗
               kvt.valRes ∗ vvt.valRes)) (by sep_perm) ?_
          refine sepConj_exists_elim_l fun failedV => ?_
          refine sepConj_exists_elim_l fun sV => ?_
          refine Entails.trans (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨honV, hrV⟩ => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          wp_erased_pure
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          cases failedV
          · -- failedV = false -> block 4 -> block 7 (hasKey := 0) -> block 8
            refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                exact bv64_and1_ne0_of_trunc32 hrV) ?_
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
                 kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr sV false))
              (by dsimp only [ptsToU8]; sep_perm) ?_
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
              (debug_map_entry_block8 vt dmPtr keyPtr valPtr fmtPtr dataPtr fdq flags width prec kvt vvt
                false hasFields isFirst s envCtx ab hdm_ne hdm_al hdm_bnd false false false sV 0#64 rfl
                (Or.inr ⟨sK, honK, honV⟩) (fun _ => rfl))
          · -- failedV = true -> block 6 -> block 8
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by
                simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
                exact bv64_and1_ne0_of_trunc32 hrV) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            wp_erased_enter; wp_erased_pure
            refine wpOps_nil_erased (A := arm64V4Arch) ?_
            refine wpTerm_br_erased (A := arm64V4Arch) ?_
            dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            exact Entails.trans (by sep_perm)
              (debug_map_entry_block8 vt dmPtr keyPtr valPtr fmtPtr dataPtr fdq flags width prec kvt vvt
                false hasFields isFirst s envCtx ab hdm_ne hdm_al hdm_bnd false true true sV 1#64 rfl
                (Or.inr ⟨sK, honK, honV⟩) (fun h => by cases h))
      · -- failedK = true -> block 8 directly
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool, ↓reduceIte]
            decide) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [BitVec.zero_or]
        refine Entails.trans (Q := (ptsToU64 dmPtr .full fmtPtr ∗ ptsToU8 (dmPtr + 8#64) .full 1#8 ∗
            ptsToU8 (dmPtr + 9#64) .full (if hasFields then 1#8 else 0#8) ∗
            ptsToU8 (dmPtr + 10#64) .full (if (if failed then hasKey else false) then 1#8 else 0#8) ∗
            ptsToU8 (dmPtr + 11#64) .full (if isFirst then 1#8 else 0#8) ∗
            ptsToUninit (dmPtr + 12#64) 4 ∗
            ptsTo fmtPtr fdq fmtBs ∗
            kvt.valRes ∗ vvt.valRes ∗ vt.recv dataPtr sK true) ∗
            ptsTo (vvt.vtablePtr + 0x18#64) .discarded (leBytes64 vvt.fmtFn))
          (by dsimp only [ptsToU8]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (affine_elim _)) (Entails.trans (by sep_perm) ?_)
        exact debug_map_entry_block8 vt dmPtr keyPtr valPtr fmtPtr dataPtr fdq flags width prec kvt vvt
          failed hasFields isFirst s envCtx ab hdm_ne hdm_al hdm_bnd true true (if failed then hasKey else false)
          sK 1#64 rfl (Or.inl ⟨rfl, honK⟩) (fun h => by cases h)
  · exact pure_elim (fun hf => False.elim hf)

#derive_fn_specs sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entry"
  from debug_map_entry_atom_ok as debug_map_entry_sym_ok

end V4MapKeyEntry

end VerifiedLibraries.RustStd
