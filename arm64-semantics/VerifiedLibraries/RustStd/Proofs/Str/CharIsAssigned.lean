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
public import VerifiedLibraries.RustStd.Proofs.Pure.CharEscapePure
public import VerifiedLibraries.RustStd.Proofs.Unicode.SkipSearch
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.CharEscapeV4
import VerifiedLibraries.RustStd.Proofs.Unicode.CnLookupSlow

/-!
# `core::unicode::white_space::lookup` & `<char>::is_assigned` ProofLib V4 Shallow Proofs

Placement-generic ProofLib V4 Shallow verifications and reusable templates for:
1. `core::unicode::unicode_data::white_space::lookup`
   (`coreUnicodeWhiteSpaceLookupSpec`, `coreUnicodeWhiteSpaceLookup_atom_ok`,
   `@[fn_spec]` `coreUnicodeWhiteSpaceLookup_sym_ok`), using `WHITESPACE_MAP` via GOT.
2. `core::char::methods::<impl char>::is_assigned`
   (`charIsAssignedSpec`, `charIsAssigned_atom_ok_of_callee`, `charIsAssigned_atom_ok`,
   `@[fn_spec]` `charIsAssigned_sym_ok`), delegating `0x378 ≤ c < 0x3fffe` to
   `core::unicode::unicode_data::cn_planes_0_3::lookup_slow`.
3. Canonical 35-instruction (`140 B`) byte-matched template `CharIsAssignedAtomOk` +
   `char_is_assigned_template_atom_ok` accepting any crate-emitted copy of `<char>::is_assigned`
   transported via `CodeAtomLoaded.transport`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.StrV4

/-! ## 1. Specifications -/

/-- `CallSpec` for `core::unicode::unicode_data::white_space::lookup`. -/
@[expose] def coreUnicodeWhiteSpaceLookupSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if rustWhiteSpaceNonAscii c.toNat then 1#64 else 0#64⌝)

/-- `CallSpec` for `core::char::methods::<impl char>::is_assigned`. -/
@[expose] def charIsAssignedSpec (c : BitVec 32) : CallSpec :=
  .fn1 (stackNeed := 16)
    (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
    (post := fun _ ret => ⌜ret = if charIsAssignedModel c.toNat then 1#64 else 0#64⌝)

/-! ## 2. Private `fn1` ↔ `V4CallSpec` Conversion Helpers -/

private theorem fnSpecAt_fn1_to_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} {c : BitVec 32} {target : Bool}
    (h : ctx ⊢ FnSpecAt onExit entry
      (.fn1 (stackNeed := stackNeed)
        (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
        (post := fun _ ret => ⌜ret = if target then 1#64 else 0#64⌝))) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 stackNeed .sysv)
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if target then 1#64 else 0#64⌝
            | _ => ⌜False⌝ }) := by
  have hAbi := abiCallOk_of_fnSpecAt h
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hAbi
  · intro rb; exact Entails.refl _
  · intro _ _ _; exact Entails.refl _

private theorem fnSpecAt_v4_to_fn1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {stackNeed : Nat} {c : BitVec 32} {target : Bool}
    (h : ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 stackNeed .sysv)
        { cc := ccId_gpr 1 1
          pre := fun args => match args with
            | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
            | _ => ⌜False⌝
          post := fun _ rets => match rets with
            | [.int .w64 ret] => ⌜ret = if target then 1#64 else 0#64⌝
            | _ => ⌜False⌝ })) :
    ctx ⊢ FnSpecAt onExit entry
      (.fn1 (stackNeed := stackNeed)
        (pre := fun x0 => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝)
        (post := fun _ ret => ⌜ret = if target then 1#64 else 0#64⌝)) := by
  have hAbi := abiCallOk_of_fnSpecAt h
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) ?_ ?_ hAbi
  · intro rb; exact Entails.refl _
  · intro _ _ _; exact Entails.refl _

/-! ## 3. `core::unicode::unicode_data::white_space::lookup` Proof -/

private abbrev whiteSpaceMapSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP"

private def whiteSpaceEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 0 => pl.gotSlot (.sym whiteSpaceMapSym false)
    | _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem whiteSpace_fnSpecAt_of_v4
    {onExit : ProcessOutcome → Prop} {entry gotAddr mapAddr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {c : BitVec 32}
    (hGotPts : ctx ⊢ ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr))
    (hMapPts : ctx ⊢ ptsTo mapAddr .discarded rustWhitespaceMapBytes)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc1_1 0 .sysv whiteSpaceLookup_l2)
    (hWp : ∀ (a0 : BitVec 64) (ab : AllocaId → BitVec 64),
      a0.truncate 32 = c → c.toNat ≤ 0x10FFFF →
      (ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
       ptsTo mapAddr .discarded rustWhitespaceMapBytes) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } whiteSpaceLookup_l2 ab
          (fun rets => |==> (emp ∗ match rets with
            | [.int .w64 ret] => ⌜ret = if rustWhiteSpaceNonAscii c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝))
          (fun rets => |==> (emp ∗ match rets with
            | [.int .w64 ret] => ⌜ret = if rustWhiteSpaceNonAscii c.toNat then 1#64 else 0#64⌝
            | _ => ⌜False⌝))
          (fun out _ => onExit out) 0 [.int .w64 a0]) :
    ctx ⊢ FnSpecAt onExit entry (coreUnicodeWhiteSpaceLookupSpec c) := by
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args => match args with
        | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ ∗
            ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
            ptsTo mapAddr .discarded rustWhitespaceMapBytes
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [.int .w64 ret] => ⌜ret = if rustWhiteSpaceNonAscii c.toNat then 1#64 else 0#64⌝
        | _ => ⌜False⌝ }
  have hFn := fnSpecAt_of_abiLowerSoundTermNoTpidr (callConvToCallSig?_cc1_1 0 .sysv) hLower (spec := v4Spec) (by
    intro args ab
    rcases args with _ | ⟨v, _ | _⟩
    · simp only [v4Spec]
      exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
        (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
    · cases v with
      | int w a0 =>
        cases w with
        | w64 =>
          simp only [v4Spec, allocaRes, whiteSpaceLookup_l2, allocaResAux, sepConj_emp, wpFnTerm]
          exact pure_sepConj_elim_left fun h => hWp a0 ab h.1 h.2
        | _ =>
          simp only [v4Spec]
          exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
            (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
      | _ =>
        simp only [v4Spec]
        exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
          (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
    · simp only [v4Spec]
      exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
        (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim))
  have hAbi := abiCallOk_of_fnSpecAt hFn
  refine fnSpecAt_of_abiCallOk ?_
  intro rb cap hsp hcap
  have hstep := hAbi rb cap hsp hcap
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hstep)
  · intro pc'
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (Entails.refl _)))
  · have hCtxTables : ctx ⊢ (ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
        ptsTo mapAddr .discarded rustWhitespaceMapBytes) :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hGotPts hMapPts)
    change (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜rb.x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝ ∗
          ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
          ptsTo mapAddr .discarded rustWhitespaceMapBytes))
    refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (Entails.refl _)) ?_
    refine Entails.trans (sepConj_mono (sepConj_mono (Entails.refl _) hCtxTables) (Entails.refl _)) ?_
    exact Entails.of_eq (by sep_perm)

private theorem bv32_slt_31_iff {c : BitVec 32} (hc : c.toNat ≤ 0x10FFFF) :
    (31#32).slt (c >>> 8) = true ↔ 0x1f < (c >>> 8).toNat := by
  have hhi_lt : (c >>> 8).toNat ≤ 0x10ff := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * (c >>> 8).toNat < 2 ^ 32 := by omega
  simp only [h2, ↓reduceIte, BitVec.toNat_ofNat]
  omega

private theorem bv32_trunc_zext (x : BitVec 32) :
    (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

/-- Atom-level ProofLib V4 Shallow proof of `core::unicode::unicode_data::white_space::lookup`. -/
theorem coreUnicodeWhiteSpaceLookup_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false))
    (hmapSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtomId)
    (hmap : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom.id)
      (coreUnicodeWhiteSpaceLookupSpec c) := by
  let gotAddr := pl.gotSlot (.sym whiteSpaceMapSym false)
  let mapAddr := pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtomId
  have hGotPts : ctx ⊢ ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) := by
    refine Entails.trans hgot ?_
    unfold GotSlotFrozen
    simp only [LinkPlacement.targetBase, hmapSym]
    exact Entails.refl _
  have hMapPts : ctx ⊢ ptsTo mapAddr .discarded rustWhitespaceMapBytes := by
    have h1 : ctx ⊢ ptsTo mapAddr .discarded
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom.bytes :=
      Entails.trans hmap (roDataAtomLoaded_noRelocs (hnorel := rfl) (hlen := by decide +kernel))
    rwa [whitespaceMap_bytes_eq] at h1
  have hLower := whiteSpaceLookup_lower_l2 (onExit := onExit) pl ctx (whiteSpaceEnvCtx pl) hcode hgot rfl
  refine whiteSpace_fnSpecAt_of_v4 hGotPts hMapPts hLower ?_
  intro a0 ab hx0 hc
  refine Entails.trans (sepConj_mono (shallow_ptsTo_noWrap gotAddr .discarded (Arm64.leBytes64 mapAddr))
    (shallow_ptsTo_noWrap mapAddr .discarded rustWhitespaceMapBytes)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(⟨gotAddr, (Arm64.leBytes64 mapAddr).length⟩ : Extent).NoWrap⌝ ∗
    ⌜(⟨mapAddr, rustWhitespaceMapBytes.length⟩ : Extent).NoWrap⌝ ∗
    (ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗ ptsTo mapAddr .discarded rustWhitespaceMapBytes)) ?_
  refine pure_sepConj_elim_left fun hNwGot => pure_sepConj_elim_left fun hNwMap => ?_
  wp_erased_steps
  rw [hx0]
  by_cases hgt : (31#32).slt (c >>> 8) = true
  · simp only [hgt, ↓reduceIte]
    have hhi_gt : 0x1f < (c >>> 8).toNat := (bv32_slt_31_iff hc).mp hgt
    wp_erased_steps
    rw [bv32_trunc_zext]
    by_cases h20 : (c >>> 8 == 0x20#32) = true
    · simp only [h20, ↓reduceIte]
      have hhi_eq20 : (c >>> 8).toNat = 0x20 := by
        have := congrArg BitVec.toNat (beq_iff_eq.mp h20)
        simpa [BitVec.toNat_ofNat] using this
      let st := memState2 ⟨.immut .discarded, ⟨gotAddr, (Arm64.leBytes64 mapAddr).length⟩⟩ (Arm64.leBytes64 mapAddr)
        ⟨.immut .discarded, ⟨mapAddr, rustWhitespaceMapBytes.length⟩⟩ rustWhitespaceMapBytes
      have hStEq : (ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
          ptsTo mapAddr .discarded rustWhitespaceMapBytes) =
          Shallow.interp (L := arm64V4Arch.logic) st ∗ emp := by
        change _ = (ptsTo gotAddr .discarded (Arm64.leBytes64 mapAddr) ∗
          (ptsTo mapAddr .discarded rustWhitespaceMapBytes ∗ emp)) ∗ emp
        rw [sepConj_emp, sepConj_emp]
      have hWs : st.WellSized := memStateOfEntries_wellSized _ fun i o bs h => by
        match i with
        | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        | 1 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        | _ + 2 => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
      rw [hStEq]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
        rfl hNwGot hWs (by
          change (gotAddr &&& 0xfffffffffffff000#64) + (gotAddr &&& 0xfff#64) = gotAddr + 0#64
          rw [BitVec.add_zero]
          simpa [Obj.pageOf, Obj.lo12Of] using AtomSep.Pure.pageOf_add_lo12Of gotAddr)
        (by simp [Arm64.leBytes64, MemW.bytes]) ?_
      have hLdGot : st.loadVal .w64 ⟨0, 0, MemW.w64.bytes⟩ = .int .w64 mapAddr := by
        refine loadVal_w64_eq ?_
        simp [st, MemState.readSlice, memState2, memStateOfEntries, MemW.bytes, Arm64.leBytes64]
      rw [hLdGot]
      wp_erased_pure
      have hlo_eq : (a0 &&& 0xff#64) = BitVec.ofNat 64 (c.toNat % 256) := by
        apply BitVec.eq_of_toNat_eq
        have htr : a0.toNat % 2 ^ 32 = c.toNat := by
          have := congrArg BitVec.toNat hx0; simpa [BitVec.toNat_setWidth] using this
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have h255 : 0xff % 2 ^ 64 = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod]
        omega
      have hlo_lt : c.toNat % 256 < 256 := Nat.mod_lt _ (by omega)
      refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 1) (off := c.toNat % 256)
        rfl hNwMap hWs (by change mapAddr + (a0 &&& 0xff#64) = mapAddr + BitVec.ofNat 64 (c.toNat % 256); rw [hlo_eq])
        (by rw [rustWhitespaceMapBytes_length]; simp only [MemW.bytes]; omega) ?_
      have hLdMap : st.loadVal .w8 ⟨1, c.toNat % 256, MemW.w8.bytes⟩ =
          .int .w8 (rustWhitespaceMapBytes.getD (c.toNat % 256) 0#8) := by
        simp only [st, MemState.loadVal, MemState.readSlice, memState2, memStateOfEntries,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Val.decodeLE]
        simp [MemW.bytes, List.getD_eq_getElem?_getD]
      rw [hLdMap]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      refine Entails.trans (affine_elim _) ?_
      refine Entails.trans ?_ (bupd_intro _)
      rw [emp_sepConj]
      refine pure_intro ?_
      have hc_eq : c.toNat = 0x2000 + c.toNat % 256 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hhi_eq20; omega
      have hbit := rustWhitespaceMapBytes_bit1_eq (c.toNat % 256) hlo_lt
      rw [← hc_eq] at hbit
      change (((rustWhitespaceMapBytes.getD (c.toNat % 256) 0#8).zeroExtend 32 >>> 1) &&& 1#32).zeroExtend 64 = _
      rw [hbit]
      cases rustWhiteSpaceNonAscii c.toNat <;> rfl
    · simp only [h20, Bool.false_eq_true, ↓reduceIte]
      have hhi_ne20 : (c >>> 8).toNat ≠ 0x20 := by
        intro heq; apply h20
        apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_ofNat] using heq
      wp_erased_steps
      rw [bv32_trunc_zext]
      by_cases h30 : (c >>> 8 != 0x30#32) = true
      · simp only [h30, ↓reduceIte]
        have hhi_ne30 : (c >>> 8).toNat ≠ 0x30 := by
          have hne := bne_iff_ne.mp h30
          intro heq; apply hne; apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_ofNat] using heq
        wp_erased_steps
        refine Entails.trans (affine_elim _) (Entails.trans ?_ (bupd_intro _))
        rw [emp_sepConj]
        refine pure_intro ?_
        rw [whiteSpaceLookup_otherPage_false c hhi_gt hhi_ne20 hhi_ne30]
        rfl
      · simp only [h30, Bool.false_eq_true, ↓reduceIte]
        have hhi_eq30 : (c >>> 8).toNat = 0x30 := by
          have heq := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h30)
          have := congrArg BitVec.toNat heq
          simpa [BitVec.toNat_ofNat] using this
        wp_erased_steps
        refine Entails.trans (affine_elim _) (Entails.trans ?_ (bupd_intro _))
        rw [emp_sepConj]
        refine pure_intro ?_
        have hpg := whiteSpaceLookup_page30_eq c hhi_eq30
        rw [hx0]
        have hne_eq : (if (c != 0x3000#32) = true then 0#32 else 1#32) =
            (if (c == 0x3000#32) = true then 1#32 else 0#32) := by
          by_cases h : c = 0x3000#32 <;> simp [h]
        change (if (c != 0x3000#32) = true then 0#32 else 1#32).zeroExtend 64 = _
        rw [hne_eq, hpg]
        cases rustWhiteSpaceNonAscii c.toNat <;> rfl
  · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
    have hhi_le : (c >>> 8).toNat ≤ 0x1f := by
      have := mt (bv32_slt_31_iff hc).mpr hgt; omega
    wp_erased_steps
    refine Entails.trans (affine_elim _) (Entails.trans ?_ (bupd_intro _))
    rw [emp_sepConj]
    refine pure_intro ?_
    have hlow := whiteSpaceLookup_lowPages_eq c hhi_le
    rw [hx0, bv32_trunc_zext]
    have hccmp : (if (!if (c &&& 0xff#32 != 0x85#32) = true then c &&& 0xff#32 == 0xa0#32 else true) = true
        then 0#32 else 1#32) =
        (if (c &&& 0xff#32 == 0x85#32 || c &&& 0xff#32 == 0xa0#32) = true then 1#32 else 0#32) := by
      by_cases h1 : c &&& 0xff#32 = 0x85#32 <;> by_cases h2 : c &&& 0xff#32 = 0xa0#32 <;>
        simp [h1, h2]
    have h1680 : (if (c != 0x1680#32) = true then 0#32 else 1#32) =
        (if (c == 0x1680#32) = true then 1#32 else 0#32) := by
      by_cases h : c = 0x1680#32 <;> simp [h]
    rw [hccmp, h1680]
    dsimp only [] at hlow
    rw [hlow]
    cases rustWhiteSpaceNonAscii c.toNat <;> rfl

/-- Symbol-level `@[fn_spec]` contract for `core::unicode::unicode_data::white_space::lookup`. -/
@[fn_spec "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookup"]
theorem coreUnicodeWhiteSpaceLookup_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hsym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookup" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false))
    (hmapSym : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtomId)
    (hmap : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAPAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookup")
      (coreUnicodeWhiteSpaceLookupSpec c) := by
  rw [hsym]
  exact coreUnicodeWhiteSpaceLookup_atom_ok c hcode hgot hmapSym hmap

/-! ## 4. `core::char::methods::<impl char>::is_assigned` Proof & Template -/

private abbrev cnLookupSlowSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow"

private def charIsAssignedEnvCtx (c : BitVec 32) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    sym = 0 ∧ cc = ccId_gpr 1 1 ∧
    spec = { cc := ccId_gpr 1 1
             pre := fun args => match args with
               | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
               | _ => ⌜False⌝
             post := fun _ rets => match rets with
               | [.int .w64 ret] => ⌜ret = if cnLookupModel c.toNat then 1#64 else 0#64⌝
               | _ => ⌜False⌝ }
  callsInd := fun _ _ _ => False

/-- Callee-parametric ProofLib V4 Shallow proof of `core::char::methods::<impl char>::is_assigned`. -/
theorem charIsAssigned_atom_ok_of_callee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hw_cn : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false)
    (hcn : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow")
      (coreUnicodeCnLookupSlowSpec c)) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id)
      (charIsAssignedSpec c) := by
  have hLower := charIsAssigned_lower_l2 (onExit := onExit) pl ctx (charIsAssignedEnvCtx c) 0
    hcode hven (by
      intro sig spec hSig hCall
      rcases hCall with ⟨_, _, rfl⟩
      have hsigEq : sig = CallSig.c 1 1 0 .sysv := by
        simpa [callConvToCallSig?_cc1_1] using hSig.symm
      subst hsigEq
      refine ⟨hw_cn, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using fnSpecAt_fn1_to_v4 hcn)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args => match args with
        | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [.int .w64 ret] => ⌜ret = if charIsAssignedModel c.toNat then 1#64 else 0#64⌝
        | _ => ⌜False⌝ }
  have hFn := fnSpecAt_of_abiLowerSoundTermNoTpidr (callConvToCallSig?_cc1_1 16 .sysv) hLower
    (spec := v4Spec) (by
      intro args ab
      rcases args with _ | ⟨v, _ | _⟩
      · simp only [v4Spec]
        exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
          (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
      · cases v with
        | int w a0 =>
          cases w with
          | w64 =>
            have hAlloc : charIsAssigned_l2.allocas = [] := rfl
            have hEntry : charIsAssigned_l2.entry = 0 := rfl
            simp only [v4Spec, allocaRes, hAlloc, allocaResAux, sepConj_emp, wpFnTerm, hEntry]
            refine pure_elim fun ⟨hx0, hc⟩ => ?_
            wp_erased_steps
            rw [hx0]
            by_cases hlt1 : (0x378#32).ule c = true
            · simp only [hlt1, ↓reduceIte]
              have hge1 : 0x378 ≤ c.toNat := by
                simpa [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] using hlt1
              wp_erased_steps
              rw [hx0]
              by_cases hlt2 : (0x3fffe#32).ule c = true
              · simp only [hlt2, ↓reduceIte]
                have hge2 : 0x3fffe ≤ c.toNat := by
                  simpa [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] using hlt2
                wp_erased_steps
                rw [bv32_trunc_zext]
                have hmovk : bvInsertBits 16 16 1#32 0xe#32 = 0xe0001#32 := by decide
                rw [hmovk]
                by_cases he0001 : (c == 0xe0001#32) = true
                · simp only [he0001, ↓reduceIte]
                  have hc_eq : c.toNat = 0xe0001 := by
                    simpa [BitVec.toNat_ofNat] using congrArg BitVec.toNat (beq_iff_eq.mp he0001)
                  wp_erased_steps
                  refine Entails.trans ?_ (bupd_intro _)
                  rw [emp_sepConj]
                  refine pure_intro ?_
                  simp [charIsAssignedModel, hc_eq]
                · simp only [he0001, Bool.false_eq_true, ↓reduceIte]
                  have hc_ne1 : c.toNat ≠ 0xe0001 := by
                    intro h; apply he0001
                    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_ofNat] using h
                  wp_erased_steps
                  rw [bv32_trunc_zext]
                  by_cases he0020 : BitVec.ult (((c - 0xe0000#32) - 0x100#32) + 0xe0#32) 0x60#32 = true
                  · simp only [he0020, ↓reduceIte]
                    have hr := (charIsAssigned_sub_e0020_iff c).mp he0020
                    wp_erased_steps
                    refine Entails.trans ?_ (bupd_intro _)
                    rw [emp_sepConj]
                    refine pure_intro ?_
                    simp [charIsAssignedModel, show ¬(c.toNat < 0x378) by omega,
                      show ¬(c.toNat < 0x3fffe) by omega, hc_ne1, hr.1, hr.2]
                  · simp only [he0020, Bool.false_eq_true, ↓reduceIte]
                    have hnr1 : ¬(0xe0020 ≤ c.toNat ∧ c.toNat < 0xe0080) :=
                      mt (charIsAssigned_sub_e0020_iff c).mpr he0020
                    wp_erased_steps
                    rw [bv32_trunc_zext]
                    by_cases he0100 : BitVec.ult ((c - 0xe0000#32) - 0x100#32) 0xf0#32 = true
                    · simp only [he0100, ↓reduceIte]
                      have hr := (charIsAssigned_sub_e0100_iff c).mp he0100
                      wp_erased_steps
                      refine Entails.trans ?_ (bupd_intro _)
                      rw [emp_sepConj]
                      refine pure_intro ?_
                      simp [charIsAssignedModel, show ¬(c.toNat < 0x378) by omega,
                        show ¬(c.toNat < 0x3fffe) by omega, hc_ne1, hr.1, hr.2,
                        show (decide (0xe0020 ≤ c.toNat) && decide (c.toNat < 0xe0080)) = false by
                          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
                    · simp only [he0100, Bool.false_eq_true, ↓reduceIte]
                      have hnr2 : ¬(0xe0100 ≤ c.toNat ∧ c.toNat < 0xe01f0) :=
                        mt (charIsAssigned_sub_e0100_iff c).mpr he0100
                      wp_erased_steps
                      rw [bv32_trunc_zext]
                      by_cases hf0000 : BitVec.ult (c - 0xf0000#32) 0xfffe#32 = true
                      · simp only [hf0000, ↓reduceIte]
                        have hr := (charIsAssigned_sub_f0000_iff c).mp hf0000
                        wp_erased_steps
                        refine Entails.trans ?_ (bupd_intro _)
                        rw [emp_sepConj]
                        refine pure_intro ?_
                        simp [charIsAssignedModel, show ¬(c.toNat < 0x378) by omega,
                          show ¬(c.toNat < 0x3fffe) by omega, hc_ne1, hr.1, hr.2,
                          show (decide (0xe0020 ≤ c.toNat) && decide (c.toNat < 0xe0080)) = false by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
                          show (decide (0xe0100 ≤ c.toNat) && decide (c.toNat < 0xe01f0)) = false by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega]
                      · simp only [hf0000, Bool.false_eq_true, ↓reduceIte]
                        have hnr3 : ¬(0xf0000 ≤ c.toNat ∧ c.toNat < 0xffffe) :=
                          mt (charIsAssigned_sub_f0000_iff c).mpr hf0000
                        wp_erased_steps
                        wp_erased_steps
                        refine Entails.trans ?_ (bupd_intro _)
                        rw [emp_sepConj]
                        refine pure_intro ?_
                        rw [bv32_trunc_zext]
                        have htr_fffe : (65534#64 : BitVec 64).truncate 32 = 0xfffe#32 := rfl
                        rw [htr_fffe]
                        have hiff := charIsAssigned_sub_100000_iff c
                        have hule_eq : (if (0xfffe#32).ule (c - 0x100000#32) = true then 0#32 else 1#32) =
                            (if (decide (0x100000 ≤ c.toNat) && decide (c.toNat < 0x10fffe)) = true then 1#32 else 0#32) := by
                          have h1 : (0xfffe#32).ule (c - 0x100000#32) = !BitVec.ult (c - 0x100000#32) 0xfffe#32 := by
                            apply Bool.eq_iff_iff.mpr
                            simp only [BitVec.ule, BitVec.ult, Bool.not_eq_true',
                              decide_eq_true_eq, decide_eq_false_iff_not]; omega
                          have h2 : BitVec.ult (c - 0x100000#32) 0xfffe#32 =
                              (decide (0x100000 ≤ c.toNat) && decide (c.toNat < 0x10fffe)) := by
                            apply Bool.eq_iff_iff.mpr
                            simpa [Bool.and_eq_true, decide_eq_true_eq] using hiff
                          rw [h1, h2]
                          cases (decide (0x100000 ≤ c.toNat) && decide (c.toNat < 0x10fffe)) <;> rfl
                        change (if (0xfffe#32).ule (c - 0x100000#32) = true then 0#32 else 1#32).zeroExtend 64 = _
                        rw [hule_eq]
                        simp only [charIsAssignedModel, show ¬(c.toNat < 0x378) by omega,
                          show ¬(c.toNat < 0x3fffe) by omega, show (c.toNat == 0xe0001) = false by simp [hc_ne1],
                          show (decide (0xe0020 ≤ c.toNat) && decide (c.toNat < 0xe0080)) = false by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
                          show (decide (0xe0100 ≤ c.toNat) && decide (c.toNat < 0xe01f0)) = false by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
                          show (decide (0xf0000 ≤ c.toNat) && decide (c.toNat < 0xffffe)) = false by
                            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega,
                          ↓reduceIte, Bool.false_eq_true]
                        cases (decide (0x100000 ≤ c.toNat) && decide (c.toNat < 0x10fffe)) <;> rfl
              · simp only [hlt2, Bool.false_eq_true, ↓reduceIte]
                have hlt2' : c.toNat < 0x3fffe := by
                  have := mt (by
                    intro h; simpa [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] using h :
                    0x3fffe ≤ c.toNat → (0x3fffe#32).ule c = true) hlt2
                  omega
                wp_erased_enter
                wp_erased_pure
                rw [bv32_trunc_zext]
                let cnSpec : V4CallSpec SepProp :=
                  { cc := ccId_gpr 1 1
                    pre := fun args => match args with
                      | [.int .w64 x0] => ⌜x0.truncate 32 = c ∧ c.toNat ≤ 0x10FFFF⌝
                      | _ => ⌜False⌝
                    post := fun _ rets => match rets with
                      | [.int .w64 ret] => ⌜ret = if cnLookupModel c.toNat then 1#64 else 0#64⌝
                      | _ => ⌜False⌝ }
                refine Entails.trans (P := emp)
                  (by rw [sepConj_emp]; exact pure_intro ⟨bv32_trunc_zext c, hc⟩)
                  (ProofLib.Arm64.V4.wpOps_cons_call_erased (envCtx := charIsAssignedEnvCtx c)
                    (spec := cnSpec) (P := emp) ⟨rfl, rfl, rfl⟩ ?_)
                intro rets
                rcases rets with _ | ⟨rv, _ | _⟩
                · simp only [cnSpec, emp_sepConj]; exact pure_elim fun (h : False) => h.elim
                · cases rv with
                  | int rw_ r0 =>
                    cases rw_ with
                    | w64 =>
                      simp only [cnSpec, emp_sepConj, List.reverse_cons, List.reverse_nil,
                        List.nil_append, List.cons_append]
                      refine pure_elim fun hr0 => ?_
                      wp_erased_pure
                      refine wpOps_nil_erased (A := arm64V4Arch) ?_
                      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                      refine Entails.trans ?_ (bupd_intro _)
                      change emp ⊢ ⌜BitVec.zeroExtend 64 (BitVec.truncate 32 r0 ^^^ 1#32) =
                        if charIsAssignedModel c.toNat = true then 1#64 else 0#64⌝
                      refine pure_intro ?_
                      rw [hr0]
                      simp only [charIsAssignedModel, show ¬(c.toNat < 0x378) by omega, hlt2', ↓reduceIte]
                      cases cnLookupModel c.toNat <;> decide
                    | _ => simp only [cnSpec, emp_sepConj]; exact pure_elim fun (h : False) => h.elim
                  | _ => simp only [cnSpec, emp_sepConj]; exact pure_elim fun (h : False) => h.elim
                · simp only [cnSpec, emp_sepConj]; exact pure_elim fun (h : False) => h.elim
            · simp only [hlt1, Bool.false_eq_true, ↓reduceIte]
              have hlt1' : c.toNat < 0x378 := by
                have := mt (by
                  intro h; simpa [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] using h :
                  0x378 ≤ c.toNat → (0x378#32).ule c = true) hlt1
                omega
              wp_erased_steps
              refine Entails.trans ?_ (bupd_intro _)
              rw [emp_sepConj]
              refine pure_intro ?_
              simp [charIsAssignedModel, hlt1']
          | _ =>
            simp only [v4Spec]
            exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
              (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
        | _ =>
          simp only [v4Spec]
          exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
            (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim)
      · simp only [v4Spec]
        exact Entails.trans (sepConj_mono (Entails.refl _) (affine_elim _))
          (by rw [sepConj_emp]; exact pure_elim fun (h : False) => h.elim))
  exact fnSpecAt_v4_to_fn1 hFn

/-- Concrete sysroot ProofLib V4 Shallow proof of `core::char::methods::<impl char>::is_assigned`. -/
theorem charIsAssigned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hw_cn : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false)
    (hsym_cn : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom.id)
    (hcode_cn : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom pl)
    (hruns_cn : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom pl)
    (hoffs_cn : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id)
      (charIsAssignedSpec c) :=
  charIsAssigned_atom_ok_of_callee c hcode hven hw_cn
    (coreUnicodeCnLookupSlow_sym_ok c hsym_cn hcode_cn hruns_cn hoffs_cn)

/-- Symbol-level `@[fn_spec]` contract for `core::char::methods::<impl char>::is_assigned`. -/
@[fn_spec "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assigned"]
theorem charIsAssigned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (c : BitVec 32)
    (hsym : pl.symAddr "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assigned" =
      pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hw_cn : pl.isUndefWeakTarget
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false)
    (hsym_cn : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" =
      pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom.id)
    (hcode_cn : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slowAtom pl)
    (hruns_cn : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_317SHORT_OFFSET_RUNSAtom pl)
    (hoffs_cn : ctx ⊢ RODataAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_37OFFSETSAtom pl) :
    ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assigned")
      (charIsAssignedSpec c) := by
  rw [hsym]
  exact charIsAssigned_atom_ok c hcode hven hw_cn hsym_cn hcode_cn hruns_cn hoffs_cn

/-! ## 5. Reusable Canonical 35-Instruction `<char>::is_assigned` Template -/

/-- Exact 35 AArch64 instruction words (`140 B`) of `core::char::methods::<impl char>::is_assigned`. -/
@[expose] def charIsAssignedTemplateWords : List (BitVec 32) :=
  [ 0x710de01f#32, 0x54000062#32, 0x52800020#32, 0xd65f03c0#32,
    0x321f43e9#32, 0x2a0003e8#32, 0x6b09001f#32, 0x54000102#32,
    0xa9bf7bfd#32, 0x910003fd#32, 0x2a0803e0#32, 0x94000000#32,
    0x52000000#32, 0xa8c17bfd#32, 0xd65f03c0#32, 0x52800029#32,
    0x52800020#32, 0x72a001c9#32, 0x6b09011f#32, 0x540001e0#32,
    0x51438109#32, 0x51040129#32, 0x1103812a#32, 0x7101815f#32,
    0x54000143#32, 0x7103c13f#32, 0x54000103#32, 0x5143c10a#32,
    0x529fffc9#32, 0x6b09015f#32, 0x54000083#32, 0x51440108#32,
    0x6b09011f#32, 0x1a9f27e0#32, 0xd65f03c0#32 ]

/-- Exact 140-byte machine-code body of `core::char::methods::<impl char>::is_assigned`. -/
@[expose] def charIsAssignedTemplateBytes : List (BitVec 8) :=
  charIsAssignedTemplateWords.flatMap Arm64.leBytes32

/-- Structural matcher certifying that any `CodeAtom` is byte-identical to the canonical
    35-instruction (`140 B`) `core::char::methods::<impl char>::is_assigned` body with a single
    `.call26` relocation at `+0x2c` targeting `cnTarget`. All fields default to `by decide`. -/
structure CharIsAssignedAtomOk (cnTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq : atom.align = 4 := by decide
  bytes_eq : atom.bytes = charIsAssignedTemplateBytes := by decide
  relocs_eq : atom.relocs =
    [ { offset := 0x2c, kind := .call26, target := cnTarget, addend := 0 } ] := by decide

private theorem charIsAssignedAtom_matches_template :
    rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.align = 4 ∧
    rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.bytes = charIsAssignedTemplateBytes ∧
    rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.relocs =
      [ { offset := 0x2c, kind := .call26, target := .sym cnLookupSlowSym false, addend := 0 } ] := by
  decide +kernel

private def charIsAssignedTplPlacement (pl : LinkPlacement) (atomId : AtomId)
    (cnTarget : TargetRef) : LinkPlacement where
  atomAddr id :=
    if id == rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id
    then pl.atomAddr atomId else pl.atomAddr id
  symAddr s :=
    if s == cnLookupSlowSym then pl.resolveTarget cnTarget 0 else pl.symAddr s
  undefWeak s :=
    if s == cnLookupSlowSym then pl.isUndefWeakTarget cnTarget else pl.undefWeak s
  gotSlot := pl.gotSlot
  veneerAt id off :=
    if id == rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id
    then pl.veneerAt atomId off else pl.veneerAt id off

/-- Placement-polymorphic template proof for ANY crate's byte-identical 35-instruction (`140 B`)
    `<char>::is_assigned` atom matching `CharIsAssignedAtomOk`, given any callee at `cnTarget`
    satisfying `coreUnicodeCnLookupSlowSpec c`. -/
theorem char_is_assigned_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (cnTarget : TargetRef)
    (hok : CharIsAssignedAtomOk cnTarget atom)
    (c : BitVec 32)
    (hven : pl.veneerAt atom.id 0x2c = none)
    (hw_cn : pl.isUndefWeakTarget cnTarget = false := by rfl)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcn : ctx ⊢ FnSpecAt onExit (pl.resolveTarget cnTarget 0) (coreUnicodeCnLookupSlowSpec c)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (charIsAssignedSpec c) := by
  let pl' := charIsAssignedTplPlacement pl atom.id cnTarget
  have hcanon := charIsAssignedAtom_matches_template
  have hcode' : ctx ⊢ CodeAtomLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl' := by
    refine Entails.trans hcode ?_
    refine CodeAtomLoaded.transport
      (real := atom) (canon := rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom)
      (pl₁ := pl) (pl₂ := pl')
      (by rw [hok.align_eq, hcanon.1]; decide)
      (hok.bytes_eq.trans hcanon.2.1.symm)
      (by simp [pl', charIsAssignedTplPlacement]) ?_ ?_
    · rw [hok.relocs_eq, hcanon.2.2]
      refine ListForall₂.cons ?_ ListForall₂.nil
      refine ⟨rfl, rfl, ?_, fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
      · simp [pl', charIsAssignedTplPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · exact hw_cn
      · simp [pl', charIsAssignedTplPlacement]
    · rw [hok.relocs_eq, hcanon.2.2]
      simp [relocPairTargetsAgree, isRelaxPairHead]
  have hven' : ctx ⊢ AtomVeneersLoaded rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl' := by
    refine Entails.trans (affine_elim ctx) ?_
    refine atomVeneersLoaded_of_relocs ?_
    intro r hr _
    rw [hcanon.2.2, List.mem_singleton] at hr
    subst hr
    simpa [pl', charIsAssignedTplPlacement] using hven
  have haddr : pl'.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id =
      pl.atomAddr atom.id := by
    simp [pl', charIsAssignedTplPlacement]
  have hcn_addr : pl'.symAddr cnLookupSlowSym = pl.resolveTarget cnTarget 0 := by
    simp [pl', charIsAssignedTplPlacement]
  have hw_cn' : pl'.isUndefWeakTarget (.sym cnLookupSlowSym false) = false := by
    simp [LinkPlacement.isUndefWeakTarget]
  rw [← haddr]
  exact charIsAssigned_atom_ok_of_callee c hcode' hven' hw_cn' (hcn_addr ▸ hcn)

end VerifiedLibraries.RustStd

end
