/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Io.CustomErrorV4

/-!
# ProofLib V4 Lowering Bridges for `core::io::error` Custom Errors (`CustomErrorV4`)

Isolated `NoTpidr` lowering bridges (Cert 1 `checkArm64Atom` + Cert 2 `checkRaise .erased`) over
`VerifiedLibraries.RustStd.Generated.Io.CustomErrorV4` for all 11 sysroot atoms:
1. `core::io::error::repr::Repr::new_custom` (`8` B, `cc1_1`),
2. `core::io::error::os_functions::get_os_functions` (`16` B, `cc0_1`, GOT `OS_FUNCTIONS`),
3. `core::io::error::Custom::drop` (`16` B, `cc1_0`, indirect tail `br`),
4. `core::io::error::CustomOwner::drop` (`12` B, `cc1_0`, indirect tail `br`),
5. `alloc::io::error::custom_owner_from_box::drop_box_raw<Custom>` (`72` B, `cc1_0`, `32` B frame),
6. `alloc::io::error::custom_owner_from_box::drop_box_raw<dyn Error+Send+Sync>` (`120` B, `cc2_0`, `48` B frame, indirect `blr`),
7. `alloc::io::error::custom_owner_from_box` (`140` B, `cc3_1`, `80` B frame, `local:0:40`),
8. `core::ptr::drop_in_place<StringError>` (`24` B, `cc1_0`),
9. `std::io::error::Error::new::<&str>` (`216` B, `cc3_1`, `48` B frame),
10. `libstd` `core::ptr::drop_in_place<io::Error>` (`80` B, `cc1_0`, `32` B frame, `local:0:16`),
11. `libstd` `core::ptr::drop_in_place<Result<(), io::Error>>` (`76` B, `cc1_0`, `32` B frame, `local:0:16`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.IoV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

/-! ## Atom Abbreviations & Symbol Names -/

abbrev reprNewCustomAtom :=
  rNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_customAtom

abbrev getOsFunctionsAtom :=
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functionsAtom

abbrev customDropAtom :=
  rNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4dropAtom

abbrev customOwnerDropAtom :=
  rNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4dropAtom

abbrev dropBoxRawCustomAtom :=
  rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom

abbrev dropBoxRawDynErrorAtom :=
  rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom

abbrev customOwnerFromBoxAtom :=
  rNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_boxAtom

abbrev dropGlueStringErrorAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom

abbrev errorNewStrAtom :=
  rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom

abbrev dropGlueIoErrorAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom

abbrev dropGlueResultIoErrorAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom

abbrev stringErrorVtableAtom :=
  lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom

abbrev osFunctionsGlobalSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"

abbrev reprNewCustomSym : String :=
  "_RNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_custom"

abbrev getOsFunctionsSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions"

abbrev customDropSym : String :=
  "_RNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4drop"

abbrev customOwnerDropSym : String :=
  "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"

abbrev customOwnerFromBoxSym : String :=
  "_RNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box"

abbrev errorNewStrSym : String :=
  "_RINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3std"

abbrev rustAllocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"

abbrev rustDeallocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"

abbrev rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"

/-- Local `LinkPlacement` masking veneers at dead `(off, sym)` and `(off, atomId)` call sites
    whose targets are distinct from `atom.id` and never invoked on the proved path. -/
def maskDeadTargetsPl (atom : CodeAtom) (pl : LinkPlacement)
    (deadSyms : List (Nat × String)) (deadAtoms : List (Nat × AtomId)) : LinkPlacement :=
  { pl with
    veneerAt := fun aid off =>
      if aid = atom.id ∧
          (deadSyms.any (fun p => p.1 == off) || deadAtoms.any (fun p => p.1 == off)) then
        none
      else
        pl.veneerAt aid off
    symAddr := fun s =>
      match deadSyms.find? (fun p => p.2 == s) with
      | some (off, _) => (pl.veneerAt atom.id off).getD (pl.symAddr s)
      | none => pl.symAddr s
    atomAddr := fun aid =>
      match deadAtoms.find? (fun p => p.2 == aid) with
      | some (off, _) => (pl.veneerAt atom.id off).getD (pl.atomAddr aid)
      | none => pl.atomAddr aid }

private theorem live_any_of_isLive {hints : Arm64AtomHints} {off : Nat}
    (h : isLiveAtomOffset hints off) :
    (hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off ∧ off < b.off + b.insnsLen * 4)) = true := by
  rcases h with ⟨b, hb, hd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, hlo, hhi]⟩

private theorem refines_of_cert2 {fnLo fnHi : V4Fn}
    (hcert2 : L2.checkRaise .erased fnLo (L2.L2Hints.canonical .erased) fnHi = true) :
    FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic) fnHi fnLo :=
  checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
    fnLo fnHi L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
    (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) hcert2

/-! ## 1. `Repr::new_custom` (`8` B, `cc1_1`) -/

theorem reprNewCustom_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded reprNewCustomAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr reprNewCustomAtom.id) ctx envCtx
      cc1_1 0 .sysv reprNewCustom_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded reprNewCustomAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs (by intro r hr; cases hr))
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit reprNewCustomAtom pl ctx
    rustStdCallConvTable cc1_1 reprNewCustom_hints reprNewCustom_l1 envCtx
    0 (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen reprNewCustom_cert1
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := reprNewCustom_l2) (fnLo := reprNewCustom_l1) rfl
    (affine_elim ctx) (refines_of_cert2 reprNewCustom_cert2) hL1.forget
  simpa [reprNewCustom_hints] using hL2

/-! ## 2. `os_functions::get_os_functions` (`16` B, `cc0_1`, GOT `OS_FUNCTIONS`) -/

theorem getOsFunctions_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded getOsFunctionsAtom pl)
    (hGot : envCtx.symAddr 0 = pl.gotSlot (.sym osFunctionsGlobalSym false) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym osFunctionsGlobalSym false))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr getOsFunctionsAtom.id) ctx envCtx
      cc0_1 0 .sysv getOsFunctions_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded getOsFunctionsAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr hk
    have : ∀ r ∈ getOsFunctionsAtom.relocs, r.kind ≠ .call26 ∧ r.kind ≠ .jump26 := by decide
    rcases hk with h | h
    · exact absurd h (this r hr).1
    · exact absurd h (this r hr).2
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit getOsFunctionsAtom pl ctx
    rustStdCallConvTable cc0_1 getOsFunctions_hints getOsFunctions_l1 envCtx
    0 (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen getOsFunctions_cert1
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (hGotPairs := fun desc hd => by
      simp only [getOsFunctions_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simpa [osFunctionsGlobalSym] using hGot)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := getOsFunctions_l2) (fnLo := getOsFunctions_l1) rfl
    (affine_elim ctx) (refines_of_cert2 getOsFunctions_cert2) hL1.forget
  simpa [getOsFunctions_hints] using hL2

/-! ## 3. `Custom::drop` (`16` B, `cc1_0`, indirect tail `br`) -/

theorem customDrop_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (dropErrorStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded customDropAtom pl)
    (hInd : ∀ (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd fnPtr (ccId_gpr 2 0) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 2 0 dropErrorStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr customDropAtom.id) ctx envCtx
      cc1_0 dropErrorStack .sysv customDrop_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded customDropAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs (by intro r hr; cases hr))
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit customDropAtom pl ctx
    rustStdCallConvTable cc1_0 customDrop_hints customDrop_l1 envCtx
    dropErrorStack (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen customDrop_cert1
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (indCalleeStack := fun _ => dropErrorStack)
    (hIndStackLe := fun _ _ => Nat.le_refl _)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hmem hcc hsig hcall => by
      simp only [customDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc2_0 := Option.some.inj hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 2 0 dropErrorStack .sysv := by
        simpa [callConvToCallSig?_cc2_0] using hsig.symm
      subst hsigEq
      exact hInd fnPtr spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := customDrop_l2) (fnLo := customDrop_l1) rfl
    (affine_elim ctx) (refines_of_cert2 customDrop_cert2) hL1.forget
  simpa [customDrop_hints] using hL2

/-! ## 4. `CustomOwner::drop` (`12` B, `cc1_0`, indirect tail `br`) -/

theorem customOwnerDrop_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (dropCustomStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded customOwnerDropAtom pl)
    (hInd : ∀ (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd fnPtr (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 1 0 dropCustomStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr customOwnerDropAtom.id) ctx envCtx
      cc1_0 dropCustomStack .sysv customOwnerDrop_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded customOwnerDropAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs (by intro r hr; cases hr))
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit customOwnerDropAtom pl ctx
    rustStdCallConvTable cc1_0 customOwnerDrop_hints customOwnerDrop_l1 envCtx
    dropCustomStack (fun _ => 0) rfl (fun _ hl => hl) (by decide) hCode hVen customOwnerDrop_cert1
    (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (indCalleeStack := fun _ => dropCustomStack)
    (hIndStackLe := fun _ _ => Nat.le_refl _)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hmem hcc hsig hcall => by
      simp only [customOwnerDrop_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc1_0 := Option.some.inj hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 1 0 dropCustomStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      exact hInd fnPtr spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := customOwnerDrop_l2) (fnLo := customOwnerDrop_l1) rfl
    (affine_elim ctx) (refines_of_cert2 customOwnerDrop_cert2) hL1.forget
  simpa [customOwnerDrop_hints] using hL2

/-! ## 5. `drop_box_raw<Custom>` (`72` B, `cc1_0`, `32` B frame) -/

private theorem dropBoxRawCustom_live_call_off :
    ∀ r ∈ dropBoxRawCustomAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (dropBoxRawCustom_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x10 ∨ r.offset = 0x28 := by
  decide

theorem dropBoxRawCustom_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (customDropStack deallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropBoxRawCustomAtom pl)
    (hVenDrop : pl.veneerAt dropBoxRawCustomAtom.id 0x10 = none)
    (hVenDealloc : pl.veneerAt dropBoxRawCustomAtom.id 0x28 = none)
    (hCustomDrop : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      pl.isUndefWeakTarget (.sym customDropSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr customDropSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 customDropStack .sysv) spec)))
    (hDealloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 3 0) spec →
      pl.isUndefWeakTarget (.sym rustDeallocSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
        (V4CallSpec.toCallSpec (CallSig.c 3 0 deallocStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dropBoxRawCustomAtom.id) ctx envCtx
      cc1_0 (32 + Nat.max customDropStack deallocStack) .sysv dropBoxRawCustom_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded dropBoxRawCustomAtom dropBoxRawCustom_hints pl :=
    Entails.trans (affine_elim ctx) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases dropBoxRawCustom_live_call_off r hr hk (live_any_of_isLive hlive) with h | h <;> rw [h]
      · exact hVenDrop
      · exact hVenDealloc
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then customDropStack else deallocStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    dropBoxRawCustomAtom pl ctx rustStdCallConvTable cc1_0
    dropBoxRawCustom_hints dropBoxRawCustom_l1 envCtx
    (Nat.max customDropStack deallocStack) cStack rfl (fun _ hl => hl) (by decide)
    hCode hVen dropBoxRawCustom_cert1
    (fun d hd => by
      simp only [dropBoxRawCustom_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simpa [cStack] using Nat.le_max_left customDropStack deallocStack
      · simpa [cStack] using Nat.le_max_right customDropStack deallocStack)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [dropBoxRawCustom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc1_0 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 1 0 customDropStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc1_0] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, customDropSym] using
          hCustomDrop spec hcall
      · have hccEq : calleeCc = cc3_0 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 3 0 deallocStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc3_0] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustDeallocSym] using
          hDealloc spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dropBoxRawCustom_l2) (fnLo := dropBoxRawCustom_l1) rfl
    (affine_elim ctx) (refines_of_cert2 dropBoxRawCustom_cert2) hL1.forget
  simpa [dropBoxRawCustom_hints] using hL2

/-! ## 6. `drop_box_raw<dyn Error+Send+Sync>` (`120` B, `cc2_0`, `48` B frame, indirect `blr`) -/

private theorem dropBoxRawDynError_live_call_off :
    ∀ r ∈ dropBoxRawDynErrorAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (dropBoxRawDynError_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x44 := by
  decide

theorem dropBoxRawDynError_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (dropGlueStack deallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropBoxRawDynErrorAtom pl)
    (hVenDealloc : pl.veneerAt dropBoxRawDynErrorAtom.id 0x44 = none)
    (hDropGlue : ∀ (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd fnPtr (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 1 0 dropGlueStack .sysv) spec))
    (hDealloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 0) spec →
      pl.isUndefWeakTarget (.sym rustDeallocSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
        (V4CallSpec.toCallSpec (CallSig.c 3 0 deallocStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dropBoxRawDynErrorAtom.id) ctx envCtx
      cc2_0 (48 + Nat.max dropGlueStack deallocStack) .sysv dropBoxRawDynError_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded dropBoxRawDynErrorAtom dropBoxRawDynError_hints pl :=
    Entails.trans (affine_elim ctx) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rw [dropBoxRawDynError_live_call_off r hr hk (live_any_of_isLive hlive)]
      exact hVenDealloc
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    dropBoxRawDynErrorAtom pl ctx rustStdCallConvTable cc2_0
    dropBoxRawDynError_hints dropBoxRawDynError_l1 envCtx
    (Nat.max dropGlueStack deallocStack) (fun _ => deallocStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen dropBoxRawDynError_cert1
    (fun _ _ => Nat.le_max_right dropGlueStack deallocStack)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [dropBoxRawDynError_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc3_0 := Option.some.inj hcc.symm; subst hccEq
      have hsigEq : sig = CallSig.c 3 0 deallocStack .sysv := by
        simpa [callConvToCallSig?_cc3_0] using hsig.symm
      subst hsigEq
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustDeallocSym] using
        hDealloc spec hcall)
    (indCalleeStack := fun _ => dropGlueStack)
    (hIndStackLe := fun _ _ => Nat.le_max_left dropGlueStack deallocStack)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hmem hcc hsig hcall => by
      simp only [dropBoxRawDynError_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc1_0 := Option.some.inj hcc.symm; subst hccEq
      have hsigEq : sig = CallSig.c 1 0 dropGlueStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      exact hDropGlue fnPtr spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dropBoxRawDynError_l2) (fnLo := dropBoxRawDynError_l1) rfl
    (affine_elim ctx) (refines_of_cert2 dropBoxRawDynError_cert2) hL1.forget
  simpa [dropBoxRawDynError_hints] using hL2

/-! ## 7. `alloc::io::error::custom_owner_from_box` (`140` B, `cc3_1`, `80` B frame) -/

private theorem customOwnerFromBox_live_call_off :
    ∀ r ∈ customOwnerFromBoxAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (customOwnerFromBox_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x2c ∨ r.offset = 0x38 := by
  decide

theorem customOwnerFromBox_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (noAllocStack allocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded customOwnerFromBoxAtom pl)
    (hVenNoAlloc : pl.veneerAt customOwnerFromBoxAtom.id 0x2c = none)
    (hVenAlloc : pl.veneerAt customOwnerFromBoxAtom.id 0x38 = none)
    (hRef0 : envCtx.symAddr 0 = pl.atomAddr dropBoxRawDynErrorAtom.id)
    (hRef1 : envCtx.symAddr 1 = pl.atomAddr dropBoxRawCustomAtom.id)
    (hNoAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym)
        (V4CallSpec.toCallSpec (CallSig.c 0 0 noAllocStack .sysv) spec)))
    (hAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym rustAllocSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr customOwnerFromBoxAtom.id) ctx envCtx
      cc3_1 (80 + Nat.max noAllocStack allocStack) .sysv customOwnerFromBox_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded customOwnerFromBoxAtom customOwnerFromBox_hints pl :=
    Entails.trans (affine_elim ctx) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases customOwnerFromBox_live_call_off r hr hk (live_any_of_isLive hlive) with h | h <;> rw [h]
      · exact hVenNoAlloc
      · exact hVenAlloc
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 2 then noAllocStack else allocStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    customOwnerFromBoxAtom pl ctx rustStdCallConvTable cc3_1
    customOwnerFromBox_hints customOwnerFromBox_l1 envCtx
    (Nat.max noAllocStack allocStack) cStack rfl (fun _ hl => hl) (by decide)
    hCode hVen customOwnerFromBox_cert1
    (fun d hd => by
      simp only [customOwnerFromBox_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simpa [cStack] using Nat.le_max_left noAllocStack allocStack
      · simpa [cStack] using Nat.le_max_right noAllocStack allocStack)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [customOwnerFromBox_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc0_0 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 0 0 noAllocStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc0_0] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustNoAllocShimSym] using
          hNoAlloc spec hcall
      · have hccEq : calleeCc = cc2_1 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 2 1 allocStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustAllocSym] using
          hAlloc spec hcall)
    (hDataRefs := fun desc hd => by
      simp only [customOwnerFromBox_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show ({ unit := "alloc_io_error", idx := 0 } : AtomId) = dropBoxRawDynErrorAtom.id from rfl] using hRef0
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show ({ unit := "alloc_io_error", idx := 1 } : AtomId) = dropBoxRawCustomAtom.id from rfl] using hRef1)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := customOwnerFromBox_l2) (fnLo := customOwnerFromBox_l1) rfl
    (affine_elim ctx) (refines_of_cert2 customOwnerFromBox_cert2) hL1.forget
  simpa [customOwnerFromBox_hints] using hL2

/-! ## 8. `drop_glue<StringError>` (`24` B, `cc1_0`) -/

theorem dropGlueStringError_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (deallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropGlueStringErrorAtom pl)
    (hVenDealloc : pl.veneerAt dropGlueStringErrorAtom.id 0x10 = none)
    (hDealloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 0) spec →
      pl.isUndefWeakTarget (.sym rustDeallocSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustDeallocSym)
        (V4CallSpec.toCallSpec (CallSig.c 3 0 deallocStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dropGlueStringErrorAtom.id) ctx envCtx
      cc1_0 deallocStack .sysv dropGlueStringError_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded dropGlueStringErrorAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have hrel : r.offset = 0x10 := by
      have : ∀ r ∈ dropGlueStringErrorAtom.relocs, r.offset = 0x10 := by decide
      exact this r hr
    rw [hrel]; exact hVenDealloc
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit dropGlueStringErrorAtom pl ctx
    rustStdCallConvTable cc1_0 dropGlueStringError_hints dropGlueStringError_l1 envCtx
    deallocStack (fun _ => deallocStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen dropGlueStringError_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [dropGlueStringError_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc3_0 := Option.some.inj hcc.symm; subst hccEq
      have hsigEq : sig = CallSig.c 3 0 deallocStack .sysv := by
        simpa [callConvToCallSig?_cc3_0] using hsig.symm
      subst hsigEq
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustDeallocSym] using
        hDealloc spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dropGlueStringError_l2) (fnLo := dropGlueStringError_l1) rfl
    (affine_elim ctx) (refines_of_cert2 dropGlueStringError_cert2) hL1.forget
  simpa [dropGlueStringError_hints] using hL2

/-! ## 9. `std::io::error::Error::new::<&str>` (`216` B, `cc3_1`, `48` B frame) -/

private theorem errorNewStr_live_call_off :
    ∀ r ∈ errorNewStrAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (errorNewStr_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x20 ∨ r.offset = 0x2c ∨ r.offset = 0x40 ∨ r.offset = 0x44 ∨
      r.offset = 0x50 ∨ r.offset = 0x70 ∨ r.offset = 0x80 ∨ r.offset = 0x88 ∨ r.offset = 0x94 := by
  decide

theorem errorNewStr_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (noAllocStack allocStack memcpyStack ownerStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded errorNewStrAtom pl)
    (hVen20 : pl.veneerAt errorNewStrAtom.id 0x20 = none)
    (hVen2c : pl.veneerAt errorNewStrAtom.id 0x2c = none)
    (hVen40 : pl.veneerAt errorNewStrAtom.id 0x40 = none)
    (hVen44 : pl.veneerAt errorNewStrAtom.id 0x44 = none)
    (hVen50 : pl.veneerAt errorNewStrAtom.id 0x50 = none)
    (hVen70 : pl.veneerAt errorNewStrAtom.id 0x70 = none)
    (hVen80 : pl.veneerAt errorNewStrAtom.id 0x80 = none)
    (hVen88 : pl.veneerAt errorNewStrAtom.id 0x88 = none)
    (hVen94 : pl.veneerAt errorNewStrAtom.id 0x94 = none)
    (hVtable : envCtx.symAddr 0 = pl.atomAddr stringErrorVtableAtom.id)
    (hNoAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustNoAllocShimSym)
        (V4CallSpec.toCallSpec (CallSig.c 0 0 noAllocStack .sysv) spec)))
    (hAlloc : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym rustAllocSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr rustAllocSym)
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStack .sysv) spec)))
    (hMemcpy : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memcpy" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 memcpyStack .sysv) spec)))
    (hOwner : ∀ spec : V4CallSpec SepProp, envCtx.calls 4 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym customOwnerFromBoxSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr customOwnerFromBoxSym)
        (V4CallSpec.toCallSpec (CallSig.c 3 1 ownerStack .sysv) spec)))
    (hReprNew : ∀ spec : V4CallSpec SepProp, envCtx.calls 5 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget (.sym reprNewCustomSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr reprNewCustomSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr errorNewStrAtom.id) ctx envCtx
      cc3_1 (48 + Nat.max (Nat.max noAllocStack allocStack) (Nat.max memcpyStack ownerStack))
      .sysv errorNewStr_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded errorNewStrAtom errorNewStr_hints pl :=
    Entails.trans (affine_elim ctx) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases errorNewStr_live_call_off r hr hk (live_any_of_isLive hlive) with
        h | h | h | h | h | h | h | h | h <;> rw [h]
      · exact hVen20
      · exact hVen2c
      · exact hVen40
      · exact hVen44
      · exact hVen50
      · exact hVen70
      · exact hVen80
      · exact hVen88
      · exact hVen94
  let maxS := Nat.max (Nat.max noAllocStack allocStack) (Nat.max memcpyStack ownerStack)
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 1 then noAllocStack
    else if d.sym == 2 then allocStack
    else if d.sym == 3 then memcpyStack
    else if d.sym == 4 then ownerStack
    else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    errorNewStrAtom pl ctx rustStdCallConvTable cc3_1
    errorNewStr_hints errorNewStr_l1 envCtx
    maxS cStack rfl (fun _ hl => hl) (by decide)
    hCode hVen errorNewStr_cert1
    (fun d hd => by
      simp only [errorNewStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      · exact Nat.zero_le _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [errorNewStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · have hccEq : calleeCc = cc0_0 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 0 0 noAllocStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc0_0] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustNoAllocShimSym] using
          hNoAlloc spec hcall
      · have hccEq : calleeCc = cc2_1 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 2 1 allocStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rustAllocSym] using
          hAlloc spec hcall
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 3 1 memcpyStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hcall
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 3 1 ownerStack .sysv := by
          simpa [cStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, customOwnerFromBoxSym] using
          hOwner spec hcall
      · have hccEq : calleeCc = cc1_1 := Option.some.inj hcc.symm; subst hccEq
        have hsigEq : sig = CallSig.c 1 1 0 .sysv := by
          simpa [cStack, callConvToCallSig?_cc1_1] using hsig.symm
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, reprNewCustomSym] using
          hReprNew spec hcall)
    (hDataRefs := fun desc hd => by
      simp only [errorNewStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show ({ unit := "std_io_error", idx := 8 } : AtomId) = stringErrorVtableAtom.id from rfl] using hVtable)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := errorNewStr_l2) (fnLo := errorNewStr_l1) rfl
    (affine_elim ctx) (refines_of_cert2 errorNewStr_cert2) hL1.forget
  simpa [errorNewStr_hints, maxS] using hL2

/-! ## 10. `libstd` `drop_glue<io::Error>` (`80` B, `cc1_0`, `32` B frame) -/

theorem dropGlueIoError_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (ownerDropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropGlueIoErrorAtom pl)
    (hVenDrop : pl.veneerAt dropGlueIoErrorAtom.id 0x40 = none)
    (hOwnerDrop : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr customOwnerDropSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 ownerDropStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dropGlueIoErrorAtom.id) ctx envCtx
      cc1_0 (32 + ownerDropStack) .sysv dropGlueIoError_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded dropGlueIoErrorAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have hrel : r.offset = 0x40 := by
      have : ∀ r ∈ dropGlueIoErrorAtom.relocs, r.offset = 0x40 := by decide
      exact this r hr
    rw [hrel]; exact hVenDrop
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit dropGlueIoErrorAtom pl ctx
    rustStdCallConvTable cc1_0 dropGlueIoError_hints dropGlueIoError_l1 envCtx
    ownerDropStack (fun _ => ownerDropStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen dropGlueIoError_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [dropGlueIoError_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc1_0 := Option.some.inj hcc.symm; subst hccEq
      have hsigEq : sig = CallSig.c 1 0 ownerDropStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, customOwnerDropSym] using
        hOwnerDrop spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dropGlueIoError_l2) (fnLo := dropGlueIoError_l1) rfl
    (affine_elim ctx) (refines_of_cert2 dropGlueIoError_cert2) hL1.forget
  simpa [dropGlueIoError_hints] using hL2

/-! ## 11. `libstd` `drop_glue<Result<(), io::Error>>` (`76` B, `cc1_0`, `32` B frame) -/

theorem dropGlueResultIoError_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (ownerDropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded dropGlueResultIoErrorAtom pl)
    (hVenDrop : pl.veneerAt dropGlueResultIoErrorAtom.id 0x3c = none)
    (hOwnerDrop : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      pl.isUndefWeakTarget (.sym customOwnerDropSym false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr customOwnerDropSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 ownerDropStack .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dropGlueResultIoErrorAtom.id) ctx envCtx
      cc1_0 (32 + ownerDropStack) .sysv dropGlueResultIoError_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded dropGlueResultIoErrorAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    have hrel : r.offset = 0x3c := by
      have : ∀ r ∈ dropGlueResultIoErrorAtom.relocs, r.offset = 0x3c := by decide
      exact this r hr
    rw [hrel]; exact hVenDrop
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit dropGlueResultIoErrorAtom pl ctx
    rustStdCallConvTable cc1_0 dropGlueResultIoError_hints dropGlueResultIoError_l1 envCtx
    ownerDropStack (fun _ => ownerDropStack) rfl (fun _ hl => hl) (by decide)
    hCode hVen dropGlueResultIoError_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [dropGlueResultIoError_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc1_0 := Option.some.inj hcc.symm; subst hccEq
      have hsigEq : sig = CallSig.c 1 0 ownerDropStack .sysv := by
        simpa [callConvToCallSig?_cc1_0] using hsig.symm
      subst hsigEq
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, customOwnerDropSym] using
        hOwnerDrop spec hcall)
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dropGlueResultIoError_l2) (fnLo := dropGlueResultIoError_l1) rfl
    (affine_elim ctx) (refines_of_cert2 dropGlueResultIoError_cert2) hL1.forget
  simpa [dropGlueResultIoError_hints] using hL2

end VerifiedLibraries.RustStd.IoV4

end
