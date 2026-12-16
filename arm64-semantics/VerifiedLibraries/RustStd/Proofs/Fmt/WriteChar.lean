/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.WriteCharV4

/-!
# `core::fmt` Character Formatting Helpers (`VerifiedLibraries.RustStd.Proofs.Fmt.WriteChar`)

ProofLib V4 machine-code proofs for character formatting through `core::fmt::Formatter`:

1. `FmtWriteCharVtable` / `fmtWriteCharCallSpec` — abstract `+0x20` (`write_char`) vtable slot
   contract for a `core::fmt::Write` trait object.
2. `coreFmtWriteChar_atom_ok` / `coreFmtWriteChar_sym_ok` —
   `<core::fmt::Formatter as core::fmt::Write>::write_char`, dispatching via `vtable[4]` (`+0x20`).
3. `coreFmtCharDisplay_atom_ok` / `coreFmtCharDisplay_sym_ok` —
   `<char as core::fmt::Display>::fmt` on the unpadded fast path (`flags &&& 0x18000000#32 = 0#32`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure AtomSep.ABI.V2

public section

/-- V2 `CallSpec` for a `core::fmt::Write::write_char(&mut self, c: char) -> fmt::Result`
    vtable method (takes `x0 = dataPtr`, `w1 = c`, returns `w0 = 0` for `Ok` or `1` for `Err`). -/
@[expose] def fmtWriteCharCallSpec {σ : Type} (stackNeed : Nat)
    (recv : BitVec 64 → σ → Bool → SepProp)
    (onWriteChar : σ → BitVec 32 → σ → Bool → Prop)
    (dataPtr : BitVec 64) (c : BitVec 32) (s : σ) : CallSpec :=
  .fn2 (stackNeed := stackNeed)
    (pre := fun dp c64 =>
      ⌜dp = dataPtr ∧ c64.setWidth 32 = c⌝ ∗
      recv dataPtr s false)
    (post := fun _ _ ret =>
      ∃ₛ (failed : Bool) (s' : σ),
        ⌜onWriteChar s c s' failed ∧
          ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
        recv dataPtr s' failed)

/-- Abstract callback bundle for the `+0x20` (`write_char`) vtable slot of a
    `core::fmt::Write` trait object (`vtablePtr`), matching `FmtWriteVtable` conventions. -/
structure FmtWriteCharVtable (onExit : ProcessOutcome → Prop) (ctx : SepProp) (σ : Type) where
  vtablePtr         : BitVec 64
  writeCharFn       : BitVec 64
  stackNeed         : Nat
  recv              : BitVec 64 → σ → Bool → SepProp
  onWriteChar       : σ → BitVec 32 → σ → Bool → Prop
  hvtable_bound     : vtablePtr.toNat + 0x28 ≤ 2 ^ 64
  hvtable_align     : vtablePtr.toNat % 8 = 0
  hvtable_char_slot : ctx ⊢ ptsTo (vtablePtr + 0x20#64) .discarded (leBytes64 writeCharFn)
  hwrite_char       : ∀ (dataPtr : BitVec 64) (c : BitVec 32) (s : σ),
    ctx ⊢ FnSpecAt onExit writeCharFn (fmtWriteCharCallSpec stackNeed recv onWriteChar dataPtr c s)

theorem FmtWriteCharVtable.char_slot_align {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) :
    (vt.vtablePtr + 0x20#64).toNat % 8 = 0 := by
  have hb := vt.hvtable_bound
  have ha := vt.hvtable_align
  bv_solve

/-- V2 `CallSpec` for `<core::fmt::Formatter as core::fmt::Write>::write_char(fmt, c)`. -/
@[expose] def coreFmtWriteCharSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ) : CallSpec :=
  .fn2 (stackNeed := vt.stackNeed)
    (pre := fun fp c64 =>
      ⌜fp = fmtPtr ∧ c64.setWidth 32 = c ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr s false)
    (post := fun _ _ ret =>
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ∃ₛ (failed : Bool) (s' : σ),
        ⌜vt.onWriteChar s c s' failed ∧
          ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

/-- V2 `CallSpec` for `<char as core::fmt::Display>::fmt(&c, fmt)` on the unpadded fast path
    (`flags &&& 0x18000000#32 = 0#32`). -/
@[expose] def coreFmtCharDisplaySpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (charPtr : BitVec 64) (cdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ) : CallSpec :=
  .fn2 (stackNeed := 32 + vt.stackNeed)
    (pre := fun cp fp =>
      ⌜cp = charPtr ∧ fp = fmtPtr ∧
        flags &&& 0x18000000#32 = 0#32 ∧
        charPtr.toNat + 4 ≤ 2 ^ 64 ∧ charPtr.toNat % 4 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
      ptsTo charPtr cdq (leBytes32 c) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      vt.recv dataPtr s false)
    (post := fun _ _ ret =>
      ptsTo charPtr cdq (leBytes32 c) ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
      ∃ₛ (failed : Bool) (s' : σ),
        ⌜vt.onWriteChar s c s' failed ∧
          ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

end

/-! ## Private Helpers -/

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

private theorem flags_unpadded_byte19 {flags : BitVec 32}
    (h : flags &&& 0x18000000#32 = 0#32) :
    (BitVec.extractLsb' 24 8 flags).zeroExtend 32 &&& 0x18#32 = 0#32 := by
  bv_solve

private theorem readSlice_fmt_0_8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 0 8 = leBytes64 dataPtr := by
  rfl

private theorem readSlice_fmt_8_8 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 8 8 = leBytes64 vtablePtr := by
  rfl

private theorem readSlice_fmt_19_1 (dataPtr vtablePtr : BitVec 64)
    (flags : BitVec 32) (width prec : BitVec 16) :
    readSlice (formatterBytes dataPtr vtablePtr flags width prec) 19 1 =
      [BitVec.extractLsb' 24 8 flags] := by
  rfl

private theorem vtable_slot20_noWrap {vtablePtr : BitVec 64}
    (hb : vtablePtr.toNat + 0x28 ≤ 2 ^ 64) :
    ProofLib.V4.Shallow.Extent.NoWrap ⟨vtablePtr + 0x20#64, 8⟩ := by
  change (vtablePtr + 0x20#64).toNat + 8 ≤ 2 ^ 64
  have h32 : (0x20#64 : BitVec 64).toNat = 32 := by decide
  rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (by omega)]
  omega

private def writeCharCbV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (dataPtr : BitVec 64) (c : BitVec 32) (s : σ) :
    ProofLib.V4.V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre args :=
    match args with
    | [.int .w64 dp, .int .w64 c64] =>
        ⌜dp = dataPtr ∧ c64.setWidth 32 = c⌝ ∗ vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [.int .w64 ret] =>
        ∃ₛ (failed : Bool) (s' : σ),
          ⌜vt.onWriteChar s c s' failed ∧
            ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem writeCharCb_fnSpecAt {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (dataPtr : BitVec 64) (c : BitVec 32) (s : σ)
    {sig : CallSig}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc2_1
      vt.stackNeed .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit vt.writeCharFn
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (writeCharCbV4Spec vt dataPtr c s)) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  have habi := abiCallOk_of_fnSpecAt (vt.hwrite_char dataPtr c s)
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := vt.stackNeed) hSig
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) habi
  · change (⌜rb.x0 = dataPtr ∧ rb.x1.setWidth 32 = c⌝ ∗ vt.recv dataPtr s false) ⊢ _
    exact Entails.refl _
  · change (∃ₛ failed s',
      ⌜vt.onWriteChar s c s' failed ∧ rb'.x0.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ⊢ _
    exact Entails.refl _

/-! ## Atom & Symbol Contracts -/

public section

/-- Atom-level V4 verification of `<core::fmt::Formatter as core::fmt::Write>::write_char`. -/
theorem coreFmtWriteChar_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.id)
      (coreFmtWriteCharSpec vt fmtPtr dataPtr fdq flags width prec c s) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  let cbSpec := writeCharCbV4Spec vt dataPtr c s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp => fnPtr = vt.writeCharFn ∧ cc = ccId_gpr 2 1 ∧ sp = cbSpec }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 fp, .int .w64 c64] =>
            ctx ∗
            ⌜fp = fmtPtr ∧ c64.setWidth 32 = c ∧
              fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ret] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ (failed : Bool) (s' : σ),
              ⌜vt.onWriteChar s c s' failed ∧
                ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.id)
      ctx envCtx cc2_1 vt.stackNeed .sysv coreFmtWriteChar_l2 := by
    simpa [Nat.zero_add] using coreFmtWriteChar_lower_l2 (onExit := onExit) pl ctx envCtx
      vt.stackNeed hcode (fun sig fnPtr sp hSig hInd => by
        rcases hInd with ⟨rfl, _, rfl⟩
        exact writeCharCb_fnSpecAt vt dataPtr c s hSig)
  have hAbi : AbiCallOk onExit
      (pl.atomAddr rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.id)
      ctx (coreFmtWriteCharSpec vt fmtPtr dataPtr fdq flags width prec c s).toAbiSpec := by
    refine abiCallOk_intro_ctx ?_
    refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := vt.stackNeed) (fn := coreFmtWriteChar_l2) (v4Spec := v4Spec)
      rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
    intro args ab
    dsimp only [v4Spec, wpFnTerm]
    split
    · rename_i fp c64
      refine Entails.trans (Q := ⌜fp = fmtPtr ∧ c64.setWidth 32 = c ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
          (ctx ∗ ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hfp, hc, hfb, hfa⟩ => ?_
      rw [hfp]
      let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
      let vtBs := leBytes64 vt.writeCharFn
      let w0 : WorldState SepProp :=
        ⟨memState2 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                   ⟨.immut .discarded, ⟨vt.vtablePtr + 0x20#64, 8⟩⟩ vtBs,
         vt.recv dataPtr s false⟩
      have hWs : w0.mem.WellSized := by
        refine memStateOfEntries_wellSized _ fun i o b hi => ?_
        match i with
        | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_length _ _ _ _ _
        | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs]
        | _ + 2 => simp at hi
      have hNwFmt : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfb
      have hNwVt : (⟨vt.vtablePtr + 0x20#64, 8⟩ : Extent).NoWrap := vtable_slot20_noWrap vt.hvtable_bound
      refine Entails.trans (sepConj_mono_left _ vt.hvtable_char_slot) ?_
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
        (by
          change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs ∗ emp)) ∗
            vt.recv dataPtr s false) ∗ emp
          sep_perm) ?_
      wp_erased_enter
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hNwFmt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL0 : w0.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
        readSlice_fmt_0_8 dataPtr vt.vtablePtr flags width prec
      rw [loadVal_w64_eq hL0]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hNwFmt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL1 : w0.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
        readSlice_fmt_8_8 dataPtr vt.vtablePtr flags width prec
      rw [loadVal_w64_eq hL1]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hNwVt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL2 : w0.mem.readSlice ⟨1, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeCharFn := rfl
      rw [loadVal_w64_eq hL2]
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (tgt := vt.writeCharFn) (spec := cbSpec)
        (F := ptsTo fmtPtr fdq fmtBs) (by simp [envGet]) ⟨rfl, rfl, rfl⟩ ?_ ?_
      · change ((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs ∗ emp)) ∗
            vt.recv dataPtr s false) ∗ emp ⊢ _
        dsimp only [cbSpec, writeCharCbV4Spec, envGetList, envGet]
        simp only [arm64V4Arch_logic_sepConj]
        refine Entails.trans (Q := vt.recv dataPtr s false ∗ ptsTo fmtPtr fdq fmtBs)
          (Entails.trans (by sep_perm : _ ⊢ (vt.recv dataPtr s false ∗ ptsTo fmtPtr fdq fmtBs) ∗
            ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs) (sepConj_elim_left _ _)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hc⟩ (Entails.refl _))
      · intro retVals
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [cbSpec, writeCharCbV4Spec]
        split
        · sep_perm
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    · exact pure_elim False.elim
  exact fnSpecAt_iff_abiCallOk.mpr hAbi

/-- Symbol-level V4 `@[fn_spec]` contract for
    `<core::fmt::Formatter as core::fmt::Write>::write_char`. -/
@[fn_spec "_RNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_char"]
theorem coreFmtWriteChar_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ)
    (hsym : pl.symAddr "_RNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_char" =
      pl.atomAddr rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_char")
      (coreFmtWriteCharSpec vt fmtPtr dataPtr fdq flags width prec c s) := by
  rw [hsym]
  exact coreFmtWriteChar_atom_ok vt fmtPtr dataPtr fdq flags width prec c s hcode

/-- Atom-level V4 verification of `<char as core::fmt::Display>::fmt` on the unpadded fast path. -/
theorem coreFmtCharDisplay_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (charPtr : BitVec 64) (cdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl)
    (_hven : ctx ⊢ AtomVeneersLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.id)
      (coreFmtCharDisplaySpec vt charPtr cdq fmtPtr dataPtr fdq flags width prec c s) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  let cbSpec := writeCharCbV4Spec vt dataPtr c s
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc sp => fnPtr = vt.writeCharFn ∧ cc = ccId_gpr 2 1 ∧ sp = cbSpec }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 cp, .int .w64 fp] =>
            ctx ∗
            ⌜cp = charPtr ∧ fp = fmtPtr ∧
              flags &&& 0x18000000#32 = 0#32 ∧
              charPtr.toNat + 4 ≤ 2 ^ 64 ∧ charPtr.toNat % 4 = 0 ∧
              fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
            ptsTo charPtr cdq (leBytes32 c) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ret] =>
            ptsTo charPtr cdq (leBytes32 c) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ (failed : Bool) (s' : σ),
              ⌜vt.onWriteChar s c s' failed ∧
                ret.setWidth 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.id)
      ctx envCtx cc2_1 vt.stackNeed .sysv coreFmtCharDisplay_l2 := by
    simpa [Nat.zero_add] using coreFmtCharDisplay_lower_l2 (onExit := onExit) pl ctx envCtx
      vt.stackNeed hcode (fun sig fnPtr sp hSig hInd => by
        rcases hInd with ⟨rfl, _, rfl⟩
        exact writeCharCb_fnSpecAt vt dataPtr c s hSig)
  have hAbi : AbiCallOk onExit
      (pl.atomAddr rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.id)
      ctx (coreFmtCharDisplaySpec vt charPtr cdq fmtPtr dataPtr fdq flags width prec c s).toAbiSpec := by
    refine abiCallOk_intro_ctx ?_
    refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := vt.stackNeed) (fn := coreFmtCharDisplay_l2) (v4Spec := v4Spec)
      rfl (by dsimp only [coreFmtCharDisplaySpec, CallSpec.toAbiSpec, CallSpec.fn2, CallSig.c]; omega)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
    intro args ab
    dsimp only [v4Spec, wpFnTerm]
    split
    · rename_i cp fp
      refine Entails.trans (Q := ⌜cp = charPtr ∧ fp = fmtPtr ∧
          flags &&& 0x18000000#32 = 0#32 ∧
          charPtr.toNat + 4 ≤ 2 ^ 64 ∧ charPtr.toNat % 4 = 0 ∧
          fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ fmtPtr.toNat % 8 = 0⌝ ∗
          (ctx ∗ ptsTo charPtr cdq (leBytes32 c) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hcp, hfp, hfl, hcb, hca, hfb, hfa⟩ => ?_
      rw [hcp, hfp]
      let fmtBs := formatterBytes dataPtr vt.vtablePtr flags width prec
      let charBs := leBytes32 c
      let vtBs := leBytes64 vt.writeCharFn
      let w0 : WorldState SepProp :=
        ⟨memState3 ⟨.immut fdq, ⟨fmtPtr, 24⟩⟩ fmtBs
                   ⟨.immut cdq, ⟨charPtr, 4⟩⟩ charBs
                   ⟨.immut .discarded, ⟨vt.vtablePtr + 0x20#64, 8⟩⟩ vtBs,
         vt.recv dataPtr s false⟩
      have hWs : w0.mem.WellSized := by
        refine memStateOfEntries_wellSized _ fun i o b hi => ?_
        match i with
        | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; exact formatterBytes_length _ _ _ _ _
        | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [charBs]
        | 2 => simp at hi; rcases hi with ⟨rfl, rfl⟩; simp [vtBs]
        | _ + 3 => simp at hi
      have hNwFmt : (⟨fmtPtr, 24⟩ : Extent).NoWrap := hfb
      have hNwChar : (⟨charPtr, 4⟩ : Extent).NoWrap := hcb
      have hNwVt : (⟨vt.vtablePtr + 0x20#64, 8⟩ : Extent).NoWrap := vtable_slot20_noWrap vt.hvtable_bound
      refine Entails.trans (sepConj_mono_left _ vt.hvtable_char_slot) ?_
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
        (by
          change _ ⊢ ((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo charPtr cdq charBs ∗
            (ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs ∗ emp))) ∗
            vt.recv dataPtr s false) ∗ emp
          sep_perm) ?_
      -- Block 0: load flags[31:24] byte at fmtPtr + 19, load c at charPtr, check byte19 &&& 0x18 == 0
      wp_erased_enter; wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 19) rfl hNwFmt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hLfl : w0.mem.readSlice ⟨0, 19, MemW.w8.bytes⟩ = [BitVec.extractLsb' 24 8 flags] :=
        readSlice_fmt_19_1 dataPtr vt.vtablePtr flags width prec
      rw [loadVal_w8_eq hLfl]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 1) (off := 0) rfl hNwChar hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hLc : w0.mem.readSlice ⟨1, 0, MemW.w32.bytes⟩ = leBytes32 c := rfl
      rw [loadVal_w32_eq hLc]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp [envGet, Val.asBool, flags_unpadded_byte19 hfl]) ?_
      simp only [envGetList, BitVec.zero_or]
      -- Block 2: load dataPtr, vtablePtr, writeCharFn, tailCallInd
      wp_erased_enter
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hNwFmt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL0 : w0.mem.readSlice ⟨0, 0, MemW.w64.bytes⟩ = leBytes64 dataPtr :=
        readSlice_fmt_0_8 dataPtr vt.vtablePtr flags width prec
      rw [loadVal_w64_eq hL0]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 0) (off := 8) rfl hNwFmt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL1 : w0.mem.readSlice ⟨0, 8, MemW.w64.bytes⟩ = leBytes64 vt.vtablePtr :=
        readSlice_fmt_8_8 dataPtr vt.vtablePtr flags width prec
      rw [loadVal_w64_eq hL1]
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (oid := 2) (off := 0) rfl hNwVt hWs
        (by simp [envGet]) (by simp [MemW.bytes]) ?_
      have hL2 : w0.mem.readSlice ⟨2, 0, MemW.w64.bytes⟩ = leBytes64 vt.writeCharFn := rfl
      rw [loadVal_w64_eq hL2]
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (tgt := vt.writeCharFn) (spec := cbSpec)
        (F := ptsTo charPtr cdq charBs ∗ ptsTo fmtPtr fdq fmtBs) (by simp [envGet]) ⟨rfl, rfl, rfl⟩ ?_ ?_
      · change ((ptsTo fmtPtr fdq fmtBs ∗ (ptsTo charPtr cdq charBs ∗
            (ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs ∗ emp))) ∗
            vt.recv dataPtr s false) ∗ emp ⊢ _
        dsimp only [cbSpec, writeCharCbV4Spec, envGetList, envGet]
        simp only [arm64V4Arch_logic_sepConj]
        refine Entails.trans (Q := vt.recv dataPtr s false ∗ (ptsTo charPtr cdq charBs ∗ ptsTo fmtPtr fdq fmtBs))
          (Entails.trans (by sep_perm : _ ⊢ (vt.recv dataPtr s false ∗ (ptsTo charPtr cdq charBs ∗ ptsTo fmtPtr fdq fmtBs)) ∗
            ptsTo (vt.vtablePtr + 0x20#64) .discarded vtBs) (sepConj_elim_left _ _)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by bv_solve⟩ (Entails.refl _))
      · intro retVals
        simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
        dsimp only [cbSpec, writeCharCbV4Spec]
        split
        · sep_perm
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    · exact pure_elim False.elim
  exact fnSpecAt_iff_abiCallOk.mpr hAbi

/-- Symbol-level V4 `@[fn_spec]` contract for `<char as core::fmt::Display>::fmt` on the
    unpadded fast path. -/
@[fn_spec "_RNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmt"]
theorem coreFmtCharDisplay_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteCharVtable onExit ctx σ) (charPtr : BitVec 64) (cdq : Dfrac)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (c : BitVec 32) (s : σ)
    (hsym : pl.symAddr "_RNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmt" =
      pl.atomAddr rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmt")
      (coreFmtCharDisplaySpec vt charPtr cdq fmtPtr dataPtr fdq flags width prec c s) := by
  rw [hsym]
  exact coreFmtCharDisplay_atom_ok vt charPtr cdq fmtPtr dataPtr fdq flags width prec c s hcode hven

end

end VerifiedLibraries.RustStd
