/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.StartupExitV4
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomViews
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesFlags
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Effects.Hoare

/-!
# ProofLib V4 Lowering for Startup & Stdio-Exit Atoms (`StartupExitV4`)

Kernel-verified (`decide +kernel`) L0 → L1 (`checkMuslAtom`) and L1 → L2 (`checkRaise`)
lowering certificates and segment `_reaches_v4` lemmas for startup/stdio-exit atoms
requiring `MuslAtomBridge` features beyond `arm64-decompile`:
- `stdio_exitAtom` (`__stdio_exit`, dead-loop `stdio_exit_noLoop_l2` with distinct
  non-tail/tail `close_file` stack bounds and masked `+0x1c` veneer)
- `libc_start_initAtom` (`__libc_start_init`, segment `_reaches_v4` lemmas over interleaved
  GOT + `BL` + polymorphic `BLR` loop)
- `libc_exit_finiAtom` (`__libc_exit_fini`, segment `_reaches_v4` lemmas over interleaved
  GOT + polymorphic `BLR` loop + `B` tail call)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Saved-Register Maps -/

private def startupSavedInReg : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def startupSavedX19 : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled (-16) .w64), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

@[expose] public def startupSavedX19X20 : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled (-16) .w64), (.x 20, .spilled (-8) .w64), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

/-! ## 4. `__stdio_exit` (`stdio_exitAtom`): Full 4-Block + Dead-Loop Variant -/

/-! ### Dead-Loop Veneer Masking for `stdio_exitAtom` (`+0x1c`) -/

private def stdioExitMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == stdio_exitAtom.id && off == 0x1c then none else pl.veneerAt id off
    symAddr := fun s =>
      if s == "__dead_close_file_1c" then
        (pl.veneerAt stdio_exitAtom.id 0x1c).getD (pl.atomAddr close_fileAtomId)
      else pl.symAddr s }

private theorem stdio_exitAtom_relocs_props :
    ∀ r ∈ stdio_exitAtom.relocs,
      (r.kind = .call26 ∧ r.offset = 0x0c ∧ r.target = .sym "__ofl_lock" false ∧ r.addend = 0) ∨
      (r.kind = .call26 ∧ r.offset = 0x1c ∧ r.target = .atom close_fileAtomId 0 ∧ r.addend = 0) ∨
      (r.kind = .call26 ∧ (r.offset = 0x30 ∨ r.offset = 0x3c) ∧ r.target = .atom close_fileAtomId 0 ∧ r.addend = 0) ∨
      (r.kind = .jump26 ∧ r.offset = 0x50 ∧ r.target = .atom close_fileAtomId 0 ∧ r.addend = 0) ∨
      ((r.kind = .adrpHi21 ∨ r.kind = .ldst64Lo12) ∧
        (r.target = .sym "__stdin_used" true ∨ r.target = .sym "__stdout_used" true ∨
         r.target = .sym "__stderr_used" true) ∧ r.offset ≠ 0x1c) := by
  decide

private theorem stdio_exitAtom_noPair (off : Nat) :
    relaxableAdrpAddAt stdio_exitAtom off = none ∧
    relaxableGotPairAt stdio_exitAtom off = none ∧
    relaxableTlsIePairAt stdio_exitAtom off = none ∧
    relaxableAdrpAddAt stdio_exitNoLoopAtom off = none ∧
    relaxableGotPairAt stdio_exitNoLoopAtom off = none ∧
    relaxableTlsIePairAt stdio_exitNoLoopAtom off = none := by
  have h1 : ∀ r ∈ stdio_exitAtom.relocs,
      relaxableAdrpAddAt stdio_exitAtom r.offset = none ∧
      relaxableGotPairAt stdio_exitAtom r.offset = none ∧
      relaxableTlsIePairAt stdio_exitAtom r.offset = none := by decide
  have h2 : ∀ r ∈ stdio_exitNoLoopAtom.relocs,
      relaxableAdrpAddAt stdio_exitNoLoopAtom r.offset = none ∧
      relaxableGotPairAt stdio_exitNoLoopAtom r.offset = none ∧
      relaxableTlsIePairAt stdio_exitNoLoopAtom r.offset = none := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hr : relocSiteAt stdio_exitAtom.relocs off with
    | none => unfold relaxableAdrpAddAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h1 r hm).1
  · cases hr : relocSiteAt stdio_exitAtom.relocs off with
    | none => unfold relaxableGotPairAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h1 r hm).2.1
  · cases hr : relocSiteAt stdio_exitAtom.relocs off with
    | none => unfold relaxableTlsIePairAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h1 r hm).2.2
  · cases hr : relocSiteAt stdio_exitNoLoopAtom.relocs off with
    | none => unfold relaxableAdrpAddAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h2 r hm).1
  · cases hr : relocSiteAt stdio_exitNoLoopAtom.relocs off with
    | none => unfold relaxableGotPairAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h2 r hm).2.1
  · cases hr : relocSiteAt stdio_exitNoLoopAtom.relocs off with
    | none => unfold relaxableTlsIePairAt; simp [hr]
    | some r => have ⟨hm, ho⟩ := relocSiteAt_some hr; subst ho; exact (h2 r hm).2.2

private theorem stdio_exit_relocSite_map (off : Nat) :
    relocSiteAt stdio_exitNoLoopAtom.relocs off =
      (relocSiteAt stdio_exitAtom.relocs off).map fun r =>
        if r.offset == 0x1c then { r with target := .sym "__dead_close_file_1c" false } else r := by
  unfold stdio_exitNoLoopAtom relocSiteAt
  induction stdio_exitAtom.relocs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hOff : (if r.offset == 0x1c then { r with target := .sym "__dead_close_file_1c" false } else r).offset = r.offset := by
      split <;> rfl
    rw [hOff]
    cases (r.offset == off)
    · exact ih
    · rfl

private theorem stdio_exit_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt stdio_exitAtom.relocs off = some r) :
    singleRelocRealizesWord stdio_exitAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord stdio_exitNoLoopAtom.id (stdioExitMaskPl pl) pc off w0 wElf0
        (if r.offset == 0x1c then { r with target := .sym "__dead_close_file_1c" false } else r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  subst hoff
  change singleRelocRealizesWord stdio_exitAtom.id pl pc r.offset w0 wElf0 r =
    singleRelocRealizesWord stdio_exitAtom.id (stdioExitMaskPl pl) pc r.offset w0 wElf0
      (if r.offset == 0x1c then { r with target := .sym "__dead_close_file_1c" false } else r)
  rcases stdio_exitAtom_relocs_props r hmem with
    ⟨hk, h0c, ht, ha⟩ | ⟨hk, h1c, ht, ha⟩ | ⟨hk, h30, ht, ha⟩ | ⟨hk, h50, ht, ha⟩ | ⟨hk, ht, hne⟩
  · simp [singleRelocRealizesWord, hk, h0c, ht, ha, stdioExitMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hk, h1c, ht, ha, stdioExitMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · rcases h30 with h30 | h30 <;>
      simp [singleRelocRealizesWord, hk, h30, ht, ha, stdioExitMaskPl,
        LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hk, h50, ht, ha, stdioExitMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · have hbe : (r.offset == 0x1c) = false := beq_false_of_ne hne
    rcases hk with hk | hk <;> rcases ht with ht | ht | ht <;>
      simp [singleRelocRealizesWord, hk, ht, hbe, stdioExitMaskPl,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase]

private theorem stdio_exit_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords stdio_exitAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords stdio_exitNoLoopAtom (stdioExitMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords, stdio_exit_relocSite_map]
    cases h : relocSiteAt stdio_exitAtom.relocs off with
    | none => rfl
    | some r => exact stdio_exit_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3, h4, h5, h6⟩ := stdio_exitAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3, h4, h5, h6, stdio_exit_relocSite_map]
    congr 1
    · cases h : relocSiteAt stdio_exitAtom.relocs off with
      | none => rfl
      | some r => exact stdio_exit_singleReloc_mask pl _ off _ _ h
    · exact stdio_exit_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem stdioExit_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded stdio_exitAtom pl ⊢
      CodeAtomLoaded stdio_exitNoLoopAtom (stdioExitMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  have hWords := stdio_exit_realizesWords_mask pl (pl.atomAddr stdio_exitAtom.id)
    (stdio_exitAtom.bytes.length / 4) 0 stdio_exitAtom.bytes slice
  have hRel :
      (stdio_exitNoLoopAtom.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ stdio_exitNoLoopAtom.bytes.length)) =
      (stdio_exitAtom.relocs.all fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ stdio_exitAtom.bytes.length)) := by
    decide
  change _ && codeAtomRealizesWords stdio_exitNoLoopAtom (stdioExitMaskPl pl)
      (pl.atomAddr stdio_exitAtom.id) (stdio_exitAtom.bytes.length / 4) 0 stdio_exitAtom.bytes slice = true
  rw [← hWords, hRel]
  exact hreal

private theorem stdioExit_veneers_mask (pl : LinkPlacement)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none) :
    emp ⊢ AtomVeneersLoaded stdio_exitNoLoopAtom (stdioExitMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hAll : ∀ r ∈ stdio_exitNoLoopAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 0x0c ∨ r.offset = 0x1c ∨ r.offset = 0x30 ∨ r.offset = 0x3c ∨ r.offset = 0x50 := by
    decide
  rcases hAll r hr hkind with h | h | h | h | h <;>
    simp [stdio_exitNoLoopAtom, stdioExitMaskPl, h, hven_ofl, hven_c1, hven_c2, hven_c3]

public section

/-- Placement-generic V4 lowering theorem for `stdio_exitAtom` when `ofl_head == 0`
    (`stdio_exit_noLoop_l2`), masking the unreachable `+0x1c` loop-body veneer. -/
theorem stdio_exit_noLoop_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded stdio_exitAtom pl)
    (hven_ofl : pl.veneerAt stdio_exitAtom.id 0x0c = none)
    (hven_c1 : pl.veneerAt stdio_exitAtom.id 0x30 = none)
    (hven_c2 : pl.veneerAt stdio_exitAtom.id 0x3c = none)
    (hven_c3 : pl.veneerAt stdio_exitAtom.id 0x50 = none)
    (hSymStdin : envCtx.symAddr 10 = pl.symAddr "__stdin_used")
    (hSymStdout : envCtx.symAddr 11 = pl.symAddr "__stdout_used")
    (hSymStderr : envCtx.symAddr 12 = pl.symAddr "__stderr_used")
    (hOflLock : ∀ spec, envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__ofl_lock")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 16 .sysv) spec))
    (hCloseCall : ∀ spec, envCtx.calls 1 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr close_fileAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 0 .sysv) spec))
    (hCloseTail : ∀ spec, envCtx.calls 2 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr close_fileAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 32 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stdio_exitAtom.id) ctx envCtx cc0_0 48 .sysv
      stdio_exit_noLoop_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded stdio_exitNoLoopAtom (stdioExitMaskPl pl) :=
    Entails.trans hCode (stdioExit_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded stdio_exitNoLoopAtom (stdioExitMaskPl pl) :=
    Entails.trans (affine_elim ctx) (stdioExit_veneers_mask pl hven_ofl hven_c1 hven_c2 hven_c3)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr stdio_exitAtom.id) ctx envCtx cc0_0
      48 .sysv stdio_exit_noLoop_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit stdio_exitNoLoopAtom (stdioExitMaskPl pl) ctx
      muslCcTable cc0_0 stdio_exit_noLoop_hints stdio_exit_noLoop_l1 envCtx rfl (fun _ h => h)
      hCode' hVen' stdio_exit_noLoop_cert1
      (by
        intro d calleeCc sig spec hd hcc hsig hcall
        simp only [stdio_exit_noLoop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc0_1] at hsig; injection hsig with hsigEq; subst hsigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl] using
              hOflLock spec hcall⟩
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_0] at hsig; injection hsig with hsigEq; subst hsigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl,
              close_fileAtomId] using hCloseCall spec hcall⟩
        · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
          rw [callConvToCallSig?_cc1_0] at hsig; injection hsig with hsigEq; subst hsigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl,
              close_fileAtomId] using hCloseTail spec hcall⟩)
      (by
        intro d hd
        simp only [stdio_exit_noLoop_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · simp [hSymStdin, LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl]
        · simp [hSymStdout, LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl]
        · simp [hSymStderr, LinkPlacement.resolveTarget, LinkPlacement.targetBase, stdioExitMaskPl])
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdio_exit_noLoop_l2 stdio_exit_noLoop_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdio_exit_noLoop_l1 stdio_exit_noLoop_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      stdio_exit_noLoop_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := stdio_exit_noLoop_l1) rfl (Entails.refl _)
    hRef hLower1

end -- public section

public section

/-! ## 6. V4 Segment Lowering for Polymorphic-Hook Startup/Teardown Atoms -/

/-- Callee-saved registers (`sp = rb0.sp - 32#64`, `x21..x28`, `d8..d15`) preserved across the
    mid-function `.init_array` / `.fini_array` loop bodies while `x19, x20, x29, x30` are spilled
    on the 32-byte frame (`StartupSpillSlots`). -/
@[expose] def StartupSavedMid (rb0 rb : MachineRegs) : Prop :=
  rb.sp = rb0.sp - 32#64 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
  rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- Spilled 32-byte frame `(x29, x30, x19, x20)` stored at `rb0.sp - 32 .. rb0.sp` during
    `libc_start_initAtom` / `libc_exit_finiAtom`. -/
@[expose] def StartupSpillSlots (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) ∗
  ptsTo (rb0.sp - 24#64) .full (Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x19) ∗
  ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x20)

instance instSepNoTpidrStartupSpillSlots (rb0 : MachineRegs) :
    SepNoTpidr (StartupSpillSlots rb0) := by
  unfold StartupSpillSlots; infer_instance

theorem StartupSavedMid.trans_cs {rb0 rb1 rb2 : MachineRegs}
    (h1 : StartupSavedMid rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    StartupSavedMid rb0 rb2 := by
  rcases h1 with ⟨hsp, h21, h22, h23, h24, h25, h26, h27, h28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  exact ⟨by rw [h2.sp_eq, hsp],
    by rw [h2.x21_eq, h21], by rw [h2.x22_eq, h22], by rw [h2.x23_eq, h23], by rw [h2.x24_eq, h24],
    by rw [h2.x25_eq, h25], by rw [h2.x26_eq, h26], by rw [h2.x27_eq, h27], by rw [h2.x28_eq, h28],
    by rw [h2.d8_eq, hd8], by rw [h2.d9_eq, hd9], by rw [h2.d10_eq, hd10], by rw [h2.d11_eq, hd11],
    by rw [h2.d12_eq, hd12], by rw [h2.d13_eq, hd13], by rw [h2.d14_eq, hd14], by rw [h2.d15_eq, hd15]⟩

theorem StartupSavedMid.sp_mod16 {rb0 rb : MachineRegs}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hmid : StartupSavedMid rb0 rb) :
    rb.sp.toNat % 16 = 0 := by
  rw [hmid.1, BitVec.toNat_sub]
  change (2 ^ 64 - 32 + rb0.sp.toNat) % 2 ^ 64 % 16 = 0
  omega

/-- Mid-function calling convention for `.init_array` / `.fini_array` loop segments (`x21..x28, v8..v15`). -/
@[expose] def midCc : CallConv Arm64Loc :=
  { cc0_0 with
    preservedLocs := [.x 21, .x 22, .x 23, .x 24, .x 25, .x 26, .x 27, .x 28,
                      .v 8, .v 9, .v 10, .v 11, .v 12, .v 13, .v 14, .v 15] }

/-- Saved-register map for mid-function `.init_array` / `.fini_array` loop segments. -/
@[expose] def startupMidSaved : List (Arm64Loc × SavedLocState) :=
  [(.x 21, .inReg), (.x 22, .inReg), (.x 23, .inReg), (.x 24, .inReg),
   (.x 25, .inReg), (.x 26, .inReg), (.x 27, .inReg), (.x 28, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

end -- public section

/-! ### Private Fast V4 Segment-Chaining Primitives -/

private def startupSavedX29 : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private theorem codeAtomLoaded_decoded {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : _root_.Arm64.Instr}
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn := by decide)
    (hsvc : insn = .system false 0#16 →
      word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord := by decide) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

private theorem l1Ctx_dup_local (ctx : SepProp) :
    l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ l1Ctx arm64L0Machine .erased ctx) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ □ ctx) := Entails.of_eq (pers_dup (□ ctx))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ □ ctx) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ (□ ctx ∗ emp))
  sep_perm

private theorem l1Ctx_dup_extract_local {ctx P : SepProp} (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased ctx ⊢ (l1Ctx arm64L0Machine .erased ctx ∗ P) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ P) :=
    Entails.trans (Entails.of_eq (pers_dup (□ ctx)))
      (sepConj_mono (Entails.refl _) (Entails.trans (pers_elim ctx) h))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ P) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ P)
  sep_perm

private theorem l1Ctx_of_pers (ctx : SepProp) [SepPersistent ctx] :
    ctx ⊢ l1Ctx arm64L0Machine .erased ctx := by
  unfold l1Ctx
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) ?_
  exact sepConj_mono (SepPersistent.persistent (P := ctx)) (Entails.refl emp)

private theorem mk_initial_state (rb : MachineRegs) (tp : BitVec 64) :
    ∃ s0 : _root_.Arm64.State,
      MachineRegs.ofState s0 = rb ∧ s0.tpidrEl0 = tp ∧ s0.sp = rb.sp := by
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  exact ⟨s0, arm64ApplyRegs_ofState rb _, arm64ApplyRegs_tpidr rb _, by
    have h := arm64ApplyRegs_ofState rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
    exact congrArg MachineRegs.sp h⟩

private theorem sp_and_0xf_zero {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) :
    (sp &&& 0xf#64) == 0#64 := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change sp.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact hsp

private theorem sp_sub32_mod16_local {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) :
    (sp - 32#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 32 + sp.toNat) % 2 ^ 64 % 16 = 0
  omega

private theorem pure_cons_emp {φ : Prop} {P : SepProp} (hφ : φ) (hP : emp ⊢ P) :
    emp ⊢ ⌜φ⌝ ∗ P :=
  Entails.trans (Entails.of_eq (sepConj_emp emp).symm) (sepConj_mono (pure_intro hφ) hP)

private theorem presInterp_allInReg_intro (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (hSaved : ∀ l : Arm64Loc, fs.savedPreserved l = Arm64Loc.readLoc s l) :
    emp ⊢ PreservedMap.interp arm64L0Machine fs startupSavedInReg s := by
  simp only [startupSavedInReg, PreservedMap.interp, PreservedMap.entryRes, hSaved]
  repeat' (refine pure_cons_emp rfl ?_)
  exact Entails.refl emp

private theorem presInterp_mid_intro (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (hSaved : ∀ l : Arm64Loc, fs.savedPreserved l = Arm64Loc.readLoc s l) :
    emp ⊢ PreservedMap.interp arm64L0Machine fs startupMidSaved s := by
  simp only [startupMidSaved, PreservedMap.interp, PreservedMap.entryRes, hSaved]
  repeat' (refine pure_cons_emp rfl ?_)
  exact Entails.refl emp

private theorem presInterp_mid_extract {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    {rb0 rb : MachineRegs} (hMid : StartupSavedMid rb0 rb) (hSp : s.sp = rb0.sp - 32#64)
    (hSaved : ∀ l : Arm64Loc, fs.savedPreserved l = Arm64Loc.readMachineRegs rb l) :
    PreservedMap.interp arm64L0Machine fs startupMidSaved s ⊢
      ⌜StartupSavedMid rb0 (MachineRegs.ofState s)⌝ := by
  rcases hMid with ⟨_, p21, p22, p23, p24, p25, p26, p27, p28, pd8, pd9, pd10, pd11, pd12, pd13, pd14, pd15⟩
  simp only [startupMidSaved, PreservedMap.interp, PreservedMap.entryRes, hSaved]
  refine pure_sepConj_elim_left fun h21 => pure_sepConj_elim_left fun h22 =>
    pure_sepConj_elim_left fun h23 => pure_sepConj_elim_left fun h24 =>
    pure_sepConj_elim_left fun h25 => pure_sepConj_elim_left fun h26 =>
    pure_sepConj_elim_left fun h27 => pure_sepConj_elim_left fun h28 =>
    pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
    pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
    pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
    pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
  have e21 : (MachineRegs.ofState s).x21 = rb.x21 := by injection h21
  have e22 : (MachineRegs.ofState s).x22 = rb.x22 := by injection h22
  have e23 : (MachineRegs.ofState s).x23 = rb.x23 := by injection h23
  have e24 : (MachineRegs.ofState s).x24 = rb.x24 := by injection h24
  have e25 : (MachineRegs.ofState s).x25 = rb.x25 := by injection h25
  have e26 : (MachineRegs.ofState s).x26 = rb.x26 := by injection h26
  have e27 : (MachineRegs.ofState s).x27 = rb.x27 := by injection h27
  have e28 : (MachineRegs.ofState s).x28 = rb.x28 := by injection h28
  have ev8 : (MachineRegs.ofState s).simd.v8 = rb.simd.v8 := by injection hv8
  have ev9 : (MachineRegs.ofState s).simd.v9 = rb.simd.v9 := by injection hv9
  have ev10 : (MachineRegs.ofState s).simd.v10 = rb.simd.v10 := by injection hv10
  have ev11 : (MachineRegs.ofState s).simd.v11 = rb.simd.v11 := by injection hv11
  have ev12 : (MachineRegs.ofState s).simd.v12 = rb.simd.v12 := by injection hv12
  have ev13 : (MachineRegs.ofState s).simd.v13 = rb.simd.v13 := by injection hv13
  have ev14 : (MachineRegs.ofState s).simd.v14 = rb.simd.v14 := by injection hv14
  have ev15 : (MachineRegs.ofState s).simd.v15 = rb.simd.v15 := by injection hv15
  exact Entails.trans (affine_elim emp) (pure_intro
    ⟨hSp, e21.trans p21, e22.trans p22, e23.trans p23, e24.trans p24,
     e25.trans p25, e26.trans p26, e27.trans p27, e28.trans p28,
     (congrArg (BitVec.truncate 64) ev8).trans pd8,
     (congrArg (BitVec.truncate 64) ev9).trans pd9,
     (congrArg (BitVec.truncate 64) ev10).trans pd10,
     (congrArg (BitVec.truncate 64) ev11).trans pd11,
     (congrArg (BitVec.truncate 64) ev12).trans pd12,
     (congrArg (BitVec.truncate 64) ev13).trans pd13,
     (congrArg (BitVec.truncate 64) ev14).trans pd14,
     (congrArg (BitVec.truncate 64) ev15).trans pd15⟩)

private theorem presInterp_x19x20_extract {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    {rb0 : MachineRegs}
    (hEntry : fs.entrySp = rb0.sp) (hRetAddr : fs.retAddr = rb0.x30)
    (hSp : s.sp = rb0.sp - 32#64)
    (hSaved : ∀ l : Arm64Loc, fs.savedPreserved l = Arm64Loc.readMachineRegs rb0 l) :
    (PreservedMap.interp arm64L0Machine fs startupSavedX19X20 s ∗
     retAddrRes arm64L0Machine cc0_0 fs (.spilled (-24) .w64) s) ⊢
    ⌜StartupSavedMid rb0 (MachineRegs.ofState s)⌝ ∗ StartupSpillSlots rb0 := by
  have ha32 : rb0.sp + intToBv64 (-32) = rb0.sp - 32#64 := by unfold intToBv64; bv_omega
  have ha24 : rb0.sp + intToBv64 (-24) = rb0.sp - 24#64 := by unfold intToBv64; bv_omega
  have ha16 : rb0.sp + intToBv64 (-16) = rb0.sp - 16#64 := by unfold intToBv64; bv_omega
  have ha8 : rb0.sp + intToBv64 (-8) = rb0.sp - 8#64 := by unfold intToBv64; bv_omega
  simp only [startupSavedX19X20, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc0_0, aapcs64CallConv, arm64L0Machine, Val.encodeLE, Val.as64,
    hEntry, hRetAddr, hSaved, Arm64Loc.readMachineRegs, ha32, ha24, ha16, ha8]
  have hInner :
      (⌜Arm64Loc.readLoc s (.x 21) = Val.int .w64 rb0.x21⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 22) = Val.int .w64 rb0.x22⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 23) = Val.int .w64 rb0.x23⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 24) = Val.int .w64 rb0.x24⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 25) = Val.int .w64 rb0.x25⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 26) = Val.int .w64 rb0.x26⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 27) = Val.int .w64 rb0.x27⌝ ∗
       ⌜Arm64Loc.readLoc s (.x 28) = Val.int .w64 rb0.x28⌝ ∗
       ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) ∗
       ⌜Arm64Loc.readLoc s (.v 8) = Val.v128 rb0.simd.v8⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 9) = Val.v128 rb0.simd.v9⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 10) = Val.v128 rb0.simd.v10⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 11) = Val.v128 rb0.simd.v11⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 12) = Val.v128 rb0.simd.v12⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 13) = Val.v128 rb0.simd.v13⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 14) = Val.v128 rb0.simd.v14⌝ ∗
       ⌜Arm64Loc.readLoc s (.v 15) = Val.v128 rb0.simd.v15⌝ ∗ emp) ⊢
      ⌜StartupSavedMid rb0 (MachineRegs.ofState s)⌝ ∗
      ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) := by
    refine pure_sepConj_elim_left fun h21 => pure_sepConj_elim_left fun h22 =>
      pure_sepConj_elim_left fun h23 => pure_sepConj_elim_left fun h24 =>
      pure_sepConj_elim_left fun h25 => pure_sepConj_elim_left fun h26 =>
      pure_sepConj_elim_left fun h27 => pure_sepConj_elim_left fun h28 => ?_
    have hV :
        (⌜Arm64Loc.readLoc s (.v 8) = Val.v128 rb0.simd.v8⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 9) = Val.v128 rb0.simd.v9⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 10) = Val.v128 rb0.simd.v10⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 11) = Val.v128 rb0.simd.v11⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 12) = Val.v128 rb0.simd.v12⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 13) = Val.v128 rb0.simd.v13⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 14) = Val.v128 rb0.simd.v14⌝ ∗
         ⌜Arm64Loc.readLoc s (.v 15) = Val.v128 rb0.simd.v15⌝ ∗ emp) ⊢
        ⌜(MachineRegs.ofState s).simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
         (MachineRegs.ofState s).simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
         (MachineRegs.ofState s).simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
         (MachineRegs.ofState s).simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
         (MachineRegs.ofState s).simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
         (MachineRegs.ofState s).simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
         (MachineRegs.ofState s).simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
         (MachineRegs.ofState s).simd.v15.truncate 64 = rb0.simd.v15.truncate 64⌝ := by
      refine pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
        pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
        pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
        pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
      have ev8 : (MachineRegs.ofState s).simd.v8 = rb0.simd.v8 := by injection hv8
      have ev9 : (MachineRegs.ofState s).simd.v9 = rb0.simd.v9 := by injection hv9
      have ev10 : (MachineRegs.ofState s).simd.v10 = rb0.simd.v10 := by injection hv10
      have ev11 : (MachineRegs.ofState s).simd.v11 = rb0.simd.v11 := by injection hv11
      have ev12 : (MachineRegs.ofState s).simd.v12 = rb0.simd.v12 := by injection hv12
      have ev13 : (MachineRegs.ofState s).simd.v13 = rb0.simd.v13 := by injection hv13
      have ev14 : (MachineRegs.ofState s).simd.v14 = rb0.simd.v14 := by injection hv14
      have ev15 : (MachineRegs.ofState s).simd.v15 = rb0.simd.v15 := by injection hv15
      exact Entails.trans (affine_elim emp) (pure_intro
        ⟨congrArg (BitVec.truncate 64) ev8, congrArg (BitVec.truncate 64) ev9,
         congrArg (BitVec.truncate 64) ev10, congrArg (BitVec.truncate 64) ev11,
         congrArg (BitVec.truncate 64) ev12, congrArg (BitVec.truncate 64) ev13,
         congrArg (BitVec.truncate 64) ev14, congrArg (BitVec.truncate 64) ev15⟩)
    refine Entails.trans (sepConj_mono_right _ hV) ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun hQ => ?_)
    exact pure_sepConj_intro_left
      ⟨hSp, by injection h21, by injection h22, by injection h23, by injection h24,
        by injection h25, by injection h26, by injection h27, by injection h28, hQ⟩
      (Entails.refl _)
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hInner))) ?_
  change ((ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x19) ∗
      ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x20) ∗
      ⌜StartupSavedMid rb0 (MachineRegs.ofState s)⌝ ∗
      ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29)) ∗
    ptsTo (rb0.sp - 24#64) .full (Arm64.leBytes64 rb0.x30)) ⊢ _
  unfold StartupSpillSlots
  sep_perm

private def epilogSavedVal (rb0 rb : MachineRegs) : Arm64Loc → Val
  | .x r =>
      if r.val == 19 then .int .w64 rb0.x19
      else if r.val == 20 then .int .w64 rb0.x20
      else if r.val == 29 then .int .w64 rb0.x29
      else Arm64Loc.readMachineRegs rb (.x r)
  | l => Arm64Loc.readMachineRegs rb l

private theorem epilogSavedVal_ty (rb0 rb : MachineRegs) (l : Arm64Loc) :
    (epilogSavedVal rb0 rb l).ty = l.ty := by
  cases l with
  | x r =>
      dsimp only [epilogSavedVal]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rfl
  | v _ => rfl
  | sp => rfl
  | flagN => rfl
  | flagZ => rfl
  | flagC => rfl
  | flagV => rfl

private theorem presInterp_x19x20_intro {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    {rb0 rb : MachineRegs}
    (hEntry : fs.entrySp = rb0.sp) (hRetAddr : fs.retAddr = rb0.x30)
    (hRb : MachineRegs.ofState s = rb)
    (hSaved : fs.savedPreserved = epilogSavedVal rb0 rb) :
    StartupSpillSlots rb0 ⊢
      PreservedMap.interp arm64L0Machine fs startupSavedX19X20 s ∗
      retAddrRes arm64L0Machine cc0_0 fs (.spilled (-24) .w64) s := by
  have ha32 : rb0.sp + intToBv64 (-32) = rb0.sp - 32#64 := by unfold intToBv64; bv_omega
  have ha24 : rb0.sp + intToBv64 (-24) = rb0.sp - 24#64 := by unfold intToBv64; bv_omega
  have ha16 : rb0.sp + intToBv64 (-16) = rb0.sp - 16#64 := by unfold intToBv64; bv_omega
  have ha8 : rb0.sp + intToBv64 (-8) = rb0.sp - 8#64 := by unfold intToBv64; bv_omega
  have hRead : ∀ l : Arm64Loc, Arm64Loc.readLoc s l = Arm64Loc.readMachineRegs rb l := by
    intro l; rw [← hRb]; exact (Arm64Loc.readMachineRegs_ofState s l).symm
  have hQ : emp ⊢
      ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ emp := by
    repeat' (refine pure_cons_emp trivial ?_)
    exact Entails.refl emp
  have hX : ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) ⊢
      ⌜Arm64Loc.readMachineRegs rb (.x 21) = Arm64Loc.readMachineRegs rb (.x 21)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 22) = Arm64Loc.readMachineRegs rb (.x 22)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 23) = Arm64Loc.readMachineRegs rb (.x 23)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 24) = Arm64Loc.readMachineRegs rb (.x 24)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 25) = Arm64Loc.readMachineRegs rb (.x 25)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 26) = Arm64Loc.readMachineRegs rb (.x 26)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 27) = Arm64Loc.readMachineRegs rb (.x 27)⌝ ∗
      ⌜Arm64Loc.readMachineRegs rb (.x 28) = Arm64Loc.readMachineRegs rb (.x 28)⌝ ∗
      ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) ∗
      (⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ emp) := by
    refine pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl
      (pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl
      (pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl
      (pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl ?_)))))))
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ hQ)
  have hMain :
      StartupSpillSlots rb0 ⊢
      ((ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x19) ∗
        ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x20) ∗
        (⌜Arm64Loc.readMachineRegs rb (.x 21) = Arm64Loc.readMachineRegs rb (.x 21)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 22) = Arm64Loc.readMachineRegs rb (.x 22)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 23) = Arm64Loc.readMachineRegs rb (.x 23)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 24) = Arm64Loc.readMachineRegs rb (.x 24)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 25) = Arm64Loc.readMachineRegs rb (.x 25)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 26) = Arm64Loc.readMachineRegs rb (.x 26)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 27) = Arm64Loc.readMachineRegs rb (.x 27)⌝ ∗
         ⌜Arm64Loc.readMachineRegs rb (.x 28) = Arm64Loc.readMachineRegs rb (.x 28)⌝ ∗
         ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29) ∗
         (⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ ⌜True⌝ ∗ emp))) ∗
       ptsTo (rb0.sp - 24#64) .full (Arm64.leBytes64 rb0.x30)) := by
    refine Entails.trans (by unfold StartupSpillSlots; sep_perm : StartupSpillSlots rb0 ⊢
      (ptsTo (rb0.sp - 16#64) .full (Arm64.leBytes64 rb0.x19) ∗
       ptsTo (rb0.sp - 8#64) .full (Arm64.leBytes64 rb0.x20) ∗
       ptsTo (rb0.sp - 32#64) .full (Arm64.leBytes64 rb0.x29)) ∗
      ptsTo (rb0.sp - 24#64) .full (Arm64.leBytes64 rb0.x30)) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hX))
  simp only [startupSavedX19X20, PreservedMap.interp, PreservedMap.entryRes, retAddrRes,
    cc0_0, aapcs64CallConv, mkArm64CallConv, arm64L0Machine, Val.encodeLE, Val.as64,
    hEntry, hRetAddr, hSaved, epilogSavedVal, hRead, ha32, ha24, ha16, ha8]
  exact hMain

private theorem presInterp_allInReg_extract {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    {rb0 rb : MachineRegs} (hMid : StartupSavedMid rb0 rb) (hSp : s.sp = rb0.sp)
    (hSaved : fs.savedPreserved = epilogSavedVal rb0 rb) :
    PreservedMap.interp arm64L0Machine fs startupSavedInReg s ⊢
      ⌜CalleeSavedPreserved rb0 (MachineRegs.ofState s)⌝ := by
  rcases hMid with ⟨_, p21, p22, p23, p24, p25, p26, p27, p28, pd8, pd9, pd10, pd11, pd12, pd13, pd14, pd15⟩
  simp only [startupSavedInReg, PreservedMap.interp, PreservedMap.entryRes, hSaved, epilogSavedVal]
  refine pure_sepConj_elim_left fun h19 => pure_sepConj_elim_left fun h20 =>
    pure_sepConj_elim_left fun h21 => pure_sepConj_elim_left fun h22 =>
    pure_sepConj_elim_left fun h23 => pure_sepConj_elim_left fun h24 =>
    pure_sepConj_elim_left fun h25 => pure_sepConj_elim_left fun h26 =>
    pure_sepConj_elim_left fun h27 => pure_sepConj_elim_left fun h28 =>
    pure_sepConj_elim_left fun h29 =>
    pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
    pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
    pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
    pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
  have e19 : (MachineRegs.ofState s).x19 = rb0.x19 := by injection h19
  have e20 : (MachineRegs.ofState s).x20 = rb0.x20 := by injection h20
  have e21 : (MachineRegs.ofState s).x21 = rb.x21 := by injection h21
  have e22 : (MachineRegs.ofState s).x22 = rb.x22 := by injection h22
  have e23 : (MachineRegs.ofState s).x23 = rb.x23 := by injection h23
  have e24 : (MachineRegs.ofState s).x24 = rb.x24 := by injection h24
  have e25 : (MachineRegs.ofState s).x25 = rb.x25 := by injection h25
  have e26 : (MachineRegs.ofState s).x26 = rb.x26 := by injection h26
  have e27 : (MachineRegs.ofState s).x27 = rb.x27 := by injection h27
  have e28 : (MachineRegs.ofState s).x28 = rb.x28 := by injection h28
  have e29 : (MachineRegs.ofState s).x29 = rb0.x29 := by injection h29
  have ev8 : (MachineRegs.ofState s).simd.v8 = rb.simd.v8 := by injection hv8
  have ev9 : (MachineRegs.ofState s).simd.v9 = rb.simd.v9 := by injection hv9
  have ev10 : (MachineRegs.ofState s).simd.v10 = rb.simd.v10 := by injection hv10
  have ev11 : (MachineRegs.ofState s).simd.v11 = rb.simd.v11 := by injection hv11
  have ev12 : (MachineRegs.ofState s).simd.v12 = rb.simd.v12 := by injection hv12
  have ev13 : (MachineRegs.ofState s).simd.v13 = rb.simd.v13 := by injection hv13
  have ev14 : (MachineRegs.ofState s).simd.v14 = rb.simd.v14 := by injection hv14
  have ev15 : (MachineRegs.ofState s).simd.v15 = rb.simd.v15 := by injection hv15
  exact Entails.trans (affine_elim emp) (pure_intro
    ⟨e19, e20, e21.trans p21, e22.trans p22, e23.trans p23, e24.trans p24,
     e25.trans p25, e26.trans p26, e27.trans p27, e28.trans p28, e29, hSp,
     (congrArg (BitVec.truncate 64) ev8).trans pd8,
     (congrArg (BitVec.truncate 64) ev9).trans pd9,
     (congrArg (BitVec.truncate 64) ev10).trans pd10,
     (congrArg (BitVec.truncate 64) ev11).trans pd11,
     (congrArg (BitVec.truncate 64) ev12).trans pd12,
     (congrArg (BitVec.truncate 64) ev13).trans pd13,
     (congrArg (BitVec.truncate 64) ev14).trans pd14,
     (congrArg (BitVec.truncate 64) ev15).trans pd15⟩)

private theorem entryRel_mid_intro {tp : BitVec 64} {rb : MachineRegs}
    {s0 : _root_.Arm64.State} (hRb0 : MachineRegs.ofState s0 = rb) (hTp0 : s0.tpidrEl0 = tp)
    (hSp0 : s0.sp = rb.sp) :
    let fs0 : FrameState Arm64Loc :=
      { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
        savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
    (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased ({ tlsBase := tp } : Arm64CallCfg) midCc
        (fs0.withSpOffset 0) [(.x 20, 0), (.x 19, 1)] startupMidSaved .inReg
        [.int .w64 rb.x20, .int .w64 rb.x19] [] s0 := by
  intro fs0
  unfold L1StepRel
  have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
    change (regsOwn rb ∗ tpidrOwn .discarded tp) =
      (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
    rw [hRb0, hTp0]
  have hPres := presInterp_mid_intro (fs0.withSpOffset 0) s0 (fun _ => rfl)
  have hRet : emp ⊢ retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s0 := by
    unfold retAddrRes
    simp only [midCc, cc0_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0, FrameState.withSpOffset]
    exact pure_intro (by rw [← hRb0]; rfl)
  have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      [(.x 20, 0), (.x 19, 1)] [.int .w64 rb.x20, .int .w64 rb.x19] s0 := by
    intro l v hLook
    simp only [LocMap.lookup] at hLook
    split at hLook
    · rename_i h; subst h; cases hLook
      have : Arm64Loc.readLoc s0 (.x 20) = .int .w64 (MachineRegs.ofState s0).x20 := rfl
      rw [this, hRb0]; rfl
    · split at hLook
      · rename_i h; subst h; cases hLook
        have : Arm64Loc.readLoc s0 (.x 19) = .int .w64 (MachineRegs.ofState s0).x19 := rfl
        rw [this, hRb0]; rfl
      · cases hLook
  refine pure_sepConj_intro_left ⟨hMatch, by change s0.sp = rb.sp + intToBv64 0; rw [hSp0]; simp [intToBv64], hTp0⟩ ?_
  rw [hStOwn]
  refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
    arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hPres hRet))

private theorem v4_step_wpAtEff
    {ctx : SepProp} {cc : CallConv Arm64Loc} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fs : FrameState Arm64Loc} {onExit : ProcessOutcome → Prop}
    {pc nextPc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {ops : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → SepProp} {cont : BitVec 64 → SepProp} {F : SepProp}
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn)
    (hSim : Arm64InsnSimOk .erased ctx cc pc nextPc insn st st' ops)
    (hCont : ∀ s' env' tr',
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) nextPc cont) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops env k ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hStep := hSim envCtx cfg fs (fun out _ => onExit out) env tr s k
  have hPrep : l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) ∗
      l1Ctx arm64L0Machine .erased ctx := by
    refine Entails.trans (l1Ctx_dup_local ctx) (sepConj_mono_left _ ?_)
    refine Entails.trans (l1Ctx_dup_extract_local hMode) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep) ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) ops env k) ∗
      (l1Ctx arm64L0Machine .erased ctx ∗ F))
    (by sep_perm) ?_
  refine L0Machine.wpAtEffAt_bind arm64L0Machine
    (L0Machine.wpAtEffAt_frame arm64L0Machine (l1Ctx arm64L0Machine .erased ctx ∗ F) hStep) ?_
  change ((∃ₛ s', ∃ₛ env', ∃ₛ tr',
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
        st'.locMap st'.savedMap st'.retState env' tr' s' ∗ k env') ∗
    (l1Ctx arm64L0Machine .erased ctx ∗ F)) ⊢ _
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s' => sepExists_elim fun env' => sepExists_elim fun tr' => ?_
  exact Entails.trans (by sep_perm) (hCont s' env' tr')

private theorem v4_step_prologue_stp
    {ctx : SepProp} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {eaOff : Int} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {cont : BitVec 64 → SepProp} {F : SepProp}
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64PrologueStpSpill cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hCont : ∀ s' tr',
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hStep := checkArm64PrologueStpSpill_sound .erased ctx cfg cc (fun out _ => onExit out)
    pc insn st st' eaOff fs env tr s hChk hSpAl
  have hPrep : l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) ∗
      l1Ctx arm64L0Machine .erased ctx := by
    refine Entails.trans (l1Ctx_dup_local ctx) (sepConj_mono_left _ ?_)
    refine Entails.trans (l1Ctx_dup_extract_local hMode) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep) ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s ∗
        wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
        wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗
      (l1Ctx arm64L0Machine .erased ctx ∗ F))
    (by sep_perm) ?_
  refine L0Machine.wpAtEffAt_bind arm64L0Machine
    (L0Machine.wpAtEffAt_frame arm64L0Machine (l1Ctx arm64L0Machine .erased ctx ∗ F) hStep) ?_
  change ((∃ₛ s', ∃ₛ tr',
      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState env tr' s') ∗
    (l1Ctx arm64L0Machine .erased ctx ∗ F)) ⊢ _
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s' => sepExists_elim fun tr' => ?_
  exact Entails.trans (by sep_perm) (hCont s' tr')

private theorem v4_step_epilogue_ldp
    {ctx : SepProp} {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {insn : _root_.Arm64.Instr}
    {st st' : Arm64StepState} {eaOff : Int} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {cont : BitVec 64 → SepProp} {F : SepProp}
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64EpilogueLdpReload cc insn st = some (eaOff, st'))
    (hSpAl : (s.sp &&& 0xf#64) == 0#64)
    (hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)
    (hCont : ∀ s' tr' (bs1 bs2 : List (BitVec 8)),
      bs1.length = 8 → bs2.length = 8 →
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
        st.locMap st.savedMap st.retState env tr s ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hStep := checkArm64EpilogueLdpReload_sound .erased ctx cfg cc (fun out _ => onExit out)
    pc insn st st' eaOff fs env tr s hChk hSpAl hSavedTy
  have hPrep : l1Ctx arm64L0Machine .erased ctx ⊢
      (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) ∗
      l1Ctx arm64L0Machine .erased ctx := by
    refine Entails.trans (l1Ctx_dup_local ctx) (sepConj_mono_left _ ?_)
    refine Entails.trans (l1Ctx_dup_extract_local hMode) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep) ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctx ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st.spOffset }
          st.locMap st.savedMap st.retState env tr s) ∗
      (l1Ctx arm64L0Machine .erased ctx ∗ F))
    (by sep_perm) ?_
  refine L0Machine.wpAtEffAt_bind arm64L0Machine
    (L0Machine.wpAtEffAt_frame arm64L0Machine (l1Ctx arm64L0Machine .erased ctx ∗ F) hStep) ?_
  change ((∃ₛ s', ∃ₛ tr', ∃ₛ bs1, ∃ₛ bs2,
      ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
      L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState env tr' s' ∗
      ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
      ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗
    (l1Ctx arm64L0Machine .erased ctx ∗ F)) ⊢ _
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s' => sepExists_elim fun tr' =>
    sepExists_elim fun bs1 => sepExists_elim fun bs2 => ?_
  refine Entails.trans
    (Q := ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ∗ F))
    (by sep_perm) ?_
  exact pure_sepConj_elim_left fun ⟨h1, h2⟩ => hCont s' tr' bs1 bs2 h1 h2

private theorem stepRel_extract_sp {cfg : Arm64CallCfg} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {lm : LocMap Arm64Loc} {sm : PreservedMap Arm64Loc}
    {rs : SavedLocState} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} :
    L1StepRel arm64L0Machine .erased cfg cc fs lm sm rs env tr s ⊢
      ⌜s.sp = fs.entrySp + intToBv64 fs.spOffset⌝ ∗
      L1StepRel arm64L0Machine .erased cfg cc fs lm sm rs env tr s := by
  unfold L1StepRel
  refine pure_sepConj_elim_left fun hP => ?_
  exact pure_sepConj_intro_left hP.2.1 (pure_sepConj_intro_left hP (Entails.refl _))

private theorem uninit32_to_four_slots (sp : BitVec 64) :
    ptsToUninit (sp - 32#64) 32 ⊢
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-32)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-24)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-16)) 8 ∗
      wpWritable arm64V4Arch.logic (sp + intToBv64 (-8)) 8 := by
  have h1 : ptsToUninit (sp - 32#64) 32 =
      (ptsToUninit (sp - 32#64) 8 ∗ ptsToUninit (sp - 32#64 + 8#64) 24) :=
    ptsToUninit_split (sp - 32#64) 8 24 (by omega)
  have h2 : ptsToUninit (sp - 32#64 + 8#64) 24 =
      (ptsToUninit (sp - 32#64 + 8#64) 8 ∗ ptsToUninit (sp - 32#64 + 8#64 + 8#64) 16) :=
    ptsToUninit_split (sp - 32#64 + 8#64) 8 16 (by omega)
  have h3 : ptsToUninit (sp - 32#64 + 8#64 + 8#64) 16 =
      (ptsToUninit (sp - 32#64 + 8#64 + 8#64) 8 ∗
       ptsToUninit (sp - 32#64 + 8#64 + 8#64 + 8#64) 8) :=
    ptsToUninit_split (sp - 32#64 + 8#64 + 8#64) 8 8 (by omega)
  rw [h1, h2, h3]
  have ha0 : sp - 32#64 = sp + intToBv64 (-32) := by unfold intToBv64; bv_omega
  have ha1 : sp - 32#64 + 8#64 = sp + intToBv64 (-24) := by unfold intToBv64; bv_omega
  have ha2 : sp - 32#64 + 8#64 + 8#64 = sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
  have ha3 : sp - 32#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-8) := by unfold intToBv64; bv_omega
  rw [ha3, ha2, ha1, ha0]
  exact sepConj_mono (sepOr_intro_left _ _)
    (sepConj_mono (sepOr_intro_left _ _)
      (sepConj_mono (sepOr_intro_left _ _) (sepOr_intro_left _ _)))

private theorem four_full_slots_to_stackBelow {sp : BitVec 64} {cap : Nat}
    {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    (h0 : bs0.length = 8) (h1 : bs1.length = 8) (h2 : bs2.length = 8) (h3 : bs3.length = 8)
    (hsp32 : 32 ≤ sp.toNat) (hcap : 32 ≤ cap) :
    (StackBelow (sp - 32#64) (cap - 32) ∗
      ptsTo (sp + intToBv64 (-32)) .full bs0 ∗
      ptsTo (sp + intToBv64 (-24)) .full bs1 ∗
      ptsTo (sp + intToBv64 (-16)) .full bs2 ∗
      ptsTo (sp + intToBv64 (-8)) .full bs3) ⊢
    |==> StackBelow sp cap := by
  have hL01 : (bs0 ++ bs1).length = 16 := by rw [List.length_append, h0, h1]
  have hL012 : ((bs0 ++ bs1) ++ bs2).length = 24 := by rw [List.length_append, hL01, h2]
  have hLen32 : (((bs0 ++ bs1) ++ bs2) ++ bs3).length = 32 := by rw [List.length_append, hL012, h3]
  have ha0 : sp + intToBv64 (-32) = sp - 32#64 := by unfold intToBv64; bv_omega
  have ha1 : sp + intToBv64 (-24) = (sp - 32#64) + BitVec.ofNat 64 bs0.length := by
    rw [h0]; change sp + intToBv64 (-24) = (sp - 32#64) + 8#64; unfold intToBv64; bv_omega
  have ha2 : sp + intToBv64 (-16) = (sp - 32#64) + BitVec.ofNat 64 (bs0 ++ bs1).length := by
    rw [hL01]; change sp + intToBv64 (-16) = (sp - 32#64) + 16#64; unfold intToBv64; bv_omega
  have ha3 : sp + intToBv64 (-8) = (sp - 32#64) + BitVec.ofNat 64 ((bs0 ++ bs1) ++ bs2).length := by
    rw [hL012]; change sp + intToBv64 (-8) = (sp - 32#64) + 24#64; unfold intToBv64; bv_omega
  have hEq1 : ptsTo (sp - 32#64) .full (bs0 ++ bs1) =
      (ptsTo (sp - 32#64) .full bs0 ∗ ptsTo ((sp - 32#64) + BitVec.ofNat 64 bs0.length) .full bs1) :=
    ptsTo_append (by omega)
  have hEq2 : ptsTo (sp - 32#64) .full ((bs0 ++ bs1) ++ bs2) =
      (ptsTo (sp - 32#64) .full (bs0 ++ bs1) ∗
       ptsTo ((sp - 32#64) + BitVec.ofNat 64 (bs0 ++ bs1).length) .full bs2) :=
    ptsTo_append (by omega)
  have hEq3 : ptsTo (sp - 32#64) .full (((bs0 ++ bs1) ++ bs2) ++ bs3) =
      (ptsTo (sp - 32#64) .full ((bs0 ++ bs1) ++ bs2) ∗
       ptsTo ((sp - 32#64) + BitVec.ofNat 64 ((bs0 ++ bs1) ++ bs2).length) .full bs3) :=
    ptsTo_append (by omega)
  have hFree := stackBelow_free (sp := sp) (rem := cap - 32) (frame := 32)
    (bs := ((bs0 ++ bs1) ++ bs2) ++ bs3) hLen32 hsp32
  rw [Nat.sub_add_cancel hcap] at hFree
  rw [ha0, ha1, ha2, ha3]
  refine Entails.trans ?_ hFree
  refine sepConj_mono_right _ ?_
  rw [hEq3, hEq2, hEq1]
  sep_perm

private theorem wpAtEff_refl {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} :
    Q pc ⊢ WpAtEff onExit pc Q :=
  Entails.trans (wpAtEff_of_reachesEff ReachesEff.refl)
    (wpAtEff_mono fun _ => pure_sepConj_elim_left fun h => by rw [h]; exact Entails.refl _)

private theorem arm64SavedMapEq_mid_refl : arm64SavedMapEq startupMidSaved startupMidSaved = true := by
  decide +kernel

private theorem arm64SavedMapEq_x19x20_refl : arm64SavedMapEq startupSavedX19X20 startupSavedX19X20 = true := by
  decide +kernel

public section

/-! ### 6.1 Shared 5-Instruction Prologue (`+0x00..+0x10` → `+0x14`) -/

/-- V4 lowering of the shared 5-instruction prologue (`stp x29, x30, [sp, #-0x20]!; mov x29, sp;
    stp x19, x20, [sp, #0x10]; adrp x19, got(t1); adrp x20, got(t2)`) shared by both
    `libc_start_initAtom` and `libc_exit_finiAtom`, eliminating `tpidrOwn` via
    `reaches_elim_tpidr_discarded`. -/
theorem startup_prolog5_reaches_v4 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (t1 t2 : TargetRef)
    (rb : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 32 ≤ cap)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hLen : 0x14 ≤ atom.bytes.length := by decide)
    (hNone0 : relocSiteAt atom.relocs 0 = none := by decide)
    (hNone4 : relocSiteAt atom.relocs 4 = none := by decide)
    (hNone8 : relocSiteAt atom.relocs 8 = none := by decide)
    (hDec0 : _root_.Arm64.decode (word32OfBytesLE atom.bytes 0) =
      some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))) := by decide)
    (hDec4 : _root_.Arm64.decode (word32OfBytesLE atom.bytes 4) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false) := by decide)
    (hDec8 : _root_.Arm64.decode (word32OfBytesLE atom.bytes 8) =
      some (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)) := by decide)
    (hAdrp1 : checkMuslAtomSingleAdrpGot atom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                    { sym := 12, gotPageSym := 13, target := t2 }],
        blocks := [] }
      0x0c
      { locMap := [(.x 29, 0)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
              retState := .spilled (-24) .w64, spills := [] },
            [.pure (.symAddr 13 0) []]) := by decide)
    (hAdrp2 : checkMuslAtomSingleAdrpGot atom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                    { sym := 12, gotPageSym := 13, target := t2 }],
        blocks := [] }
      0x10
      { locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 1), (.x 29, 2)], spOffset := -32,
              savedMap := startupSavedX19X20, retState := .spilled (-24) .w64, spills := [] },
            []) := by decide) :
    Reaches onExit (pl.atomAddr atom.id)
      ((CodeAtomLoaded atom pl ∗ GotSlotFrozen pl t1 ∗ GotSlotFrozen pl t2) ∗
        regsOwn rb ∗ StackBelow rb.sp cap)
      (fun pc' =>
        ⌜pc' = pl.atomAddr atom.id + 0x14#64 ∧ 32 ≤ rb.sp.toNat⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜StartupSavedMid rb rb1 ∧
           rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot t1) ∧
           rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot t2)⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗ StartupSpillSlots rb) := by
  let base := pl.atomAddr atom.id
  let ctx0 : SepProp := CodeAtomLoaded atom pl ∗ GotSlotFrozen pl t1 ∗ GotSlotFrozen pl t2
  haveI : SepPersistent ctx0 := by dsimp only [ctx0]; infer_instance
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x14#64 ∧ 32 ≤ rb.sp.toNat⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜StartupSavedMid rb rb1 ∧
       rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot t1) ∧
       rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot t2)⌝ ∗
      regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗ StartupSpillSlots rb
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  refine Entails.trans
    (Q := StackBelow rb.sp cap ∗ (effErased ∗ ctx0 ∗ regsOwn rb ∗ tpidrOwn .discarded tp))
    (by dsimp only [ctx0]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hcap)) ?_
  refine Entails.trans
    (Q := ⌜32 ≤ rb.sp.toNat⌝ ∗
      (StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 32#64) 32 ∗
        effErased ∗ ctx0 ∗ regsOwn rb ∗ tpidrOwn .discarded tp))
    (by sep_perm) (pure_sepConj_elim_left fun hSp32 => ?_)
  let ctxEff : SepProp := effErased ∗ ctx0
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeAtom : ctx0 ⊢ CodeAtomLoaded atom pl := sepConj_elim_left _ _
  have hGot1 : ctx0 ⊢ GotSlotFrozen pl t1 :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hGot2 : ctx0 ⊢ GotSlotFrozen pl t2 :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  let insn0 : _root_.Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
  let insn1 : _root_.Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false
  let insn2 : _root_.Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
  have hCode0 : ctxEff ⊢ arm64DecodedAt base insn0 := by
    refine Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom ?_)
    simpa [base] using (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := 0) (insn := insn0)
      rfl (by omega) hNone0 hAlignAtom hDec0 (by intro h; dsimp only [insn0] at h; cases h))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + 4#64) insn1 :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := 4) (insn := insn1)
        rfl (by omega) hNone4 hAlignAtom hDec4 (by intro h; dsimp only [insn1] at h; cases h)))
  have hCode2 : ctxEff ⊢ arm64DecodedAt (base + 8#64) insn2 :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := 8) (insn := insn2)
        rfl (by omega) hNone8 hAlignAtom hDec8 (by intro h; dsimp only [insn2] at h; cases h)))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l,
      ab := fun _ => rb.sp + intToBv64 (-32) }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        match sym with
        | 10 => pl.targetBase t1
        | 11 => Arm64.Obj.pageOf (pl.gotSlot t1)
        | 12 => pl.targetBase t2
        | 13 => Arm64.Obj.pageOf (pl.gotSlot t2)
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let st0 : Arm64StepState :=
    { locMap := [], spOffset := 0, savedMap := startupSavedInReg, retState := .inReg, spills := [] }
  let st1 : Arm64StepState :=
    { locMap := [], spOffset := -32, savedMap := startupSavedX29,
      retState := .spilled (-24) .w64, spills := [] }
  let st2 : Arm64StepState :=
    { locMap := [(.x 29, 0)], spOffset := -32, savedMap := startupSavedX29,
      retState := .spilled (-24) .w64, spills := [] }
  let st3 : Arm64StepState :=
    { locMap := [(.x 29, 0)], spOffset := -32, savedMap := startupSavedX19X20,
      retState := .spilled (-24) .w64, spills := [] }
  let st5 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 1), (.x 29, 2)], spOffset := -32,
      savedMap := startupSavedX19X20, retState := .spilled (-24) .w64, spills := [] }
  have hChk0 : checkArm64PrologueStpSpill cc0_0 insn0 st0 = some (-32, st1) := rfl
  have hChk1 : checkArm64MemExtInsn cc0_0 (some (-32)) insn1 st1 [.pure (.allocaAddr 0 0) []] = some st2 := rfl
  have hChk2 : checkArm64PrologueStpSpill cc0_0 insn2 st2 = some (-16, st3) := rfl
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st0.spOffset }
        st0.locMap st0.savedMap st0.retState [] [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) =
        (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hPres := presInterp_allInReg_intro { fs0 with spOffset := st0.spOffset } s0 (fun _ => rfl)
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st0.spOffset } st0.retState s0 := by
      unfold retAddrRes
      simp only [st0, cc0_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
      exact pure_intro (by rw [← hRb0]; rfl)
    refine pure_sepConj_intro_left ⟨(fun _ _ h => by cases h),
      (by change s0.sp = rb.sp + intToBv64 0; rw [hSp0]; simp [intToBv64]), hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hPres hRet))
  refine Entails.trans
    (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ ptsToUninit (rb.sp - 32#64) 32 ∗
      StackBelow (rb.sp - 32#64) (cap - 32))
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans
    (sepConj_mono (l1Ctx_of_pers ctxEff)
      (sepConj_mono hEntryRel (sepConj_mono (uninit32_to_four_slots rb.sp) (Entails.refl _)))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    l1Ctx arm64L0Machine .erased ctxEff ∗
    L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st0.spOffset }
      st0.locMap st0.savedMap st0.retState [] [] s0 ∗
    wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-32)) 8 ∗
    wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-32) + 8)) 8 ∗
    (wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
     wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16) + 8)) 8 ∗
     StackBelow (rb.sp - 32#64) (cap - 32))) ?_
  refine v4_step_prologue_stp hModeEff hCode0 hChk0 (by rw [hSp0]; exact sp_and_0xf_zero hsp)
    fun s1 tr1 => ?_
  let k1 : List Val → SepProp := fun env1 => ⌜env1 = [.int .w64 (rb.sp + intToBv64 (-32))]⌝
  have hWp1 : emp ⊢ wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
      [.pure (.allocaAddr 0 0) []] [] k1 := by
    wp_erased_steps
    exact pure_intro rfl
  have hStep1 := checkArm64MemExtInsn_sound .erased ctxEff cc0_0 (some (-32)) (base + 4#64)
    insn1 st1 st2 [.pure (.allocaAddr 0 0) []] hChk1 envCtx cfg0 fs0 (fun out _ => onExit out)
    [] tr1 s1 k1 (fun baseOff hEq => by injection hEq with hEq; subst hEq; exact ⟨rfl, hsp⟩)
  have hPrep1 : l1Ctx arm64L0Machine .erased ctxEff ⊢
      (l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1) ∗
      l1Ctx arm64L0Machine .erased ctxEff := by
    refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono_left _ ?_)
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep1) ?_
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1 ∗
        L1StepRel arm64L0Machine .erased cfg0 cc0_0 (fs0.withSpOffset st1.spOffset)
          st1.locMap st1.savedMap st1.retState [] tr1 s1 ∗ emp) ∗
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16) + 8)) 8 ∗
        StackBelow (rb.sp - 32#64) (cap - 32)))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ hWp1))))) ?_
  refine L0Machine.wpAtEffAt_bind arm64L0Machine
    (L0Machine.wpAtEffAt_frame arm64L0Machine
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16) + 8)) 8 ∗
        StackBelow (rb.sp - 32#64) (cap - 32)) hStep1) ?_
  change ((∃ₛ s2, ∃ₛ env1, ∃ₛ tr2,
      L1StepRel arm64L0Machine .erased cfg0 cc0_0 (fs0.withSpOffset st2.spOffset)
        st2.locMap st2.savedMap st2.retState env1 tr2 s2 ∗ k1 env1) ∗ _) ⊢ _
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s2 => sepExists_elim fun env1 => sepExists_elim fun tr2 => ?_
  have h48 : (base + 4#64) + 4#64 = base + 8#64 := by bv_omega
  rw [h48]
  dsimp only [k1]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜env1 = [.int .w64 (rb.sp + intToBv64 (-32))]⌝ ∗ _)
    (pure_sepConj_elim_left fun hEnv1 => ?_)
  subst hEnv1
  refine Entails.trans (sepConj_mono_left _ stepRel_extract_sp) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜s2.sp = rb.sp + intToBv64 (-32)⌝ ∗ _)
    (pure_sepConj_elim_left fun hS2Sp => ?_)
  have hSpAl2 : (s2.sp &&& 0xf#64) == 0#64 := by
    have hEq : s2.sp = rb.sp - 32#64 := by rw [hS2Sp]; unfold intToBv64; bv_omega
    rw [hEq]; exact sp_and_0xf_zero (sp_sub32_mod16_local hsp)
  refine Entails.trans (by sep_perm : _ ⊢
    l1Ctx arm64L0Machine .erased ctxEff ∗
    L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st2.spOffset }
      st2.locMap st2.savedMap st2.retState [.int .w64 (rb.sp + intToBv64 (-32))] tr2 s2 ∗
    wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
    wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16) + 8)) 8 ∗
    StackBelow (rb.sp - 32#64) (cap - 32)) ?_
  refine v4_step_prologue_stp hModeEff hCode2 hChk2 hSpAl2 fun s3 tr3 => ?_
  have h8c : (base + 8#64) + 4#64 = base + 0x0c#64 := by bv_omega
  rw [h8c]
  let gotHints : MuslAtomHints :=
    { frameSize := 32, maxCalleeStack := 0, chunks := [],
      gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                  { sym := 12, gotPageSym := 13, target := t2 }],
      blocks := [] }
  have hGotRefs : ∀ desc ∈ gotHints.gotRefs,
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx0 ⊢ GotSlotFrozen pl desc.target) := by
    intro d hd
    simp only [gotHints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨rfl, rfl, hGot1⟩
    · exact ⟨rfl, rfl, hGot2⟩
  let k4 : List Val → SepProp := fun env4 =>
    ⌜envGet env4 0 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t2)) ∧
     envGet env4 1 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t1))⌝ ∗
    StackBelow (rb.sp - 32#64) (cap - 32)
  have hWp34 : StackBelow (rb.sp - 32#64) (cap - 32) ⊢
      wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
        [.pure (.symAddr 11 0) [], .pure (.symAddr 13 0) []]
        [.int .w64 (rb.sp + intToBv64 (-32))] k4 := by
    wp_erased_steps
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hWp34)) ?_
  refine checkMuslAtomSingleAdrpGot_step (atom := atom) (pl := pl) (ctx := ctx0) (cc := cc0_0)
    (hints := gotHints) (off := 0x0c) hAlignAtom hCodeAtom hGotRefs hAdrp1 fun s4 env4 => ?_
  have hc10 : (base + BitVec.ofNat 64 0x0c) + 4#64 = base + BitVec.ofNat 64 0x10 := by bv_omega
  rw [hc10]
  refine checkMuslAtomSingleAdrpGot_step (atom := atom) (pl := pl) (ctx := ctx0) (cc := cc0_0)
    (hints := gotHints) (off := 0x10) hAlignAtom hCodeAtom hGotRefs hAdrp2 fun s5 env5 => ?_
  have h1014 : (base + BitVec.ofNat 64 0x10) + 4#64 = base + 0x14#64 := by bv_omega
  rw [h1014]
  refine Entails.trans ?_ wpAtEff_refl
  dsimp only [wpOps, k4, L1StepRel, finalPost]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st5.locMap env5 s5 ∧
        s5.sp = rb.sp + intToBv64 (-32) ∧ s5.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s5) ∗ tpidrOwn .discarded s5.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset st5.spOffset) st5.savedMap s5 ∗
      retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset st5.spOffset) st5.retState s5) ∗
    (⌜envGet env5 0 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t2)) ∧
      envGet env5 1 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t1))⌝ ∗
     StackBelow (rb.sp - 32#64) (cap - 32))) ⊢ _
  refine Entails.trans
    (Q := ⌜envGet env5 0 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t2)) ∧
           envGet env5 1 = .int .w64 (Arm64.Obj.pageOf (pl.gotSlot t1))⌝ ∗
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st5.locMap env5 s5 ∧
        s5.sp = rb.sp + intToBv64 (-32) ∧ s5.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s5) ∗ tpidrOwn .discarded s5.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset st5.spOffset) st5.savedMap s5 ∗
      retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset st5.spOffset) st5.retState s5 ∗
      StackBelow (rb.sp - 32#64) (cap - 32))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hE0, hE1⟩ => pure_sepConj_elim_left fun ⟨hMatch5, hSp5, hTp5⟩ => ?_
  have hX20 : (MachineRegs.ofState s5).x20 = Arm64.Obj.pageOf (pl.gotSlot t2) := by
    have hm := hMatch5 (.x 20) 0 rfl; rw [hE0] at hm
    change Val.int .w64 (MachineRegs.ofState s5).x20 = _ at hm; injection hm with _ hv
  have hX19 : (MachineRegs.ofState s5).x19 = Arm64.Obj.pageOf (pl.gotSlot t1) := by
    have hm := hMatch5 (.x 19) 1 rfl; rw [hE1] at hm
    change Val.int .w64 (MachineRegs.ofState s5).x19 = _ at hm; injection hm with _ hv
  have hSp5' : s5.sp = rb.sp - 32#64 := by rw [hSp5]; unfold intToBv64; bv_omega
  have hPresSpill := presInterp_x19x20_extract (fs := fs0.withSpOffset st5.spOffset) (s := s5)
    (rb0 := rb) rfl rfl hSp5'
    (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
  rw [hTp5]
  refine Entails.trans
    (Q := (PreservedMap.interp arm64L0Machine (fs0.withSpOffset st5.spOffset) st5.savedMap s5 ∗
           retAddrRes arm64L0Machine cc0_0 (fs0.withSpOffset st5.spOffset) st5.retState s5) ∗
      (regsOwn (MachineRegs.ofState s5) ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗
       tpidrOwn .discarded tp))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hPresSpill) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜StartupSavedMid rb (MachineRegs.ofState s5)⌝ ∗ _)
    (pure_sepConj_elim_left fun hMid => ?_)
  refine Entails.trans
    (Q := (regsOwn (MachineRegs.ofState s5) ∗ StackBelow (rb.sp - 32#64) (cap - 32) ∗
           StartupSpillSlots rb) ∗ tpidrOwn .discarded tp)
    (by sep_perm) ?_
  refine sepConj_mono_left _ ?_
  refine pure_sepConj_intro_left ⟨rfl, hSp32⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s5))
  exact pure_sepConj_intro_left ⟨hMid, hX19, hX20⟩ (Entails.refl _)

/-! ### 6.2 Shared GOT-Load Pair (`ldr x19, got_lo12(t1); ldr x20, got_lo12(t2)`) -/

/-- V4 lowering of the consecutive GOT loads (`ldr x19, [x19, got_lo12(t1)]; ldr x20, [x20, got_lo12(t2)]`)
    at `off`, `off + 4` in `libc_start_initAtom` (`0x18`) and `libc_exit_finiAtom` (`0x14`),
    eliminating `tpidrOwn` via `reaches_elim_tpidr_discarded`. -/
theorem startup_got_pair_ldr_reaches_v4 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (t1 t2 : TargetRef) (off : Nat)
    (rb0 rb : MachineRegs)
    (hMid : StartupSavedMid rb0 rb)
    (hX19 : rb.x19 = Arm64.Obj.pageOf (pl.gotSlot t1))
    (hX20 : rb.x20 = Arm64.Obj.pageOf (pl.gotSlot t2))
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hLdr1 : checkMuslAtomSingleGotLdr atom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                    { sym := 12, gotPageSym := 13, target := t2 }],
        blocks := [] }
      off
      { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.cmp .eq .w64) [2, 0], .assert 0, .pure (.symAddr 10 0) [],
       .pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []]) := by decide)
    (hLdr2 : checkMuslAtomSingleGotLdr atom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                    { sym := 12, gotPageSym := 13, target := t2 }],
        blocks := [] }
      (off + 4)
      { locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            []) := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      ((CodeAtomLoaded atom pl ∗ GotSlotFrozen pl t1 ∗ GotSlotFrozen pl t2) ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜StartupSavedMid rb0 rb' ∧
           rb'.x19 = pl.targetBase t1 ∧ rb'.x20 = pl.targetBase t2⌝ ∗
          regsOwn rb') := by
  let base := pl.atomAddr atom.id
  let ctx0 : SepProp := CodeAtomLoaded atom pl ∗ GotSlotFrozen pl t1 ∗ GotSlotFrozen pl t2
  haveI : SepPersistent ctx0 := by dsimp only [ctx0]; infer_instance
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + BitVec.ofNat 64 (off + 8)⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜StartupSavedMid rb0 rb' ∧ rb'.x19 = pl.targetBase t1 ∧ rb'.x20 = pl.targetBase t2⌝ ∗
      regsOwn rb'
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ ctx0
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hCodeAtom : ctx0 ⊢ CodeAtomLoaded atom pl := sepConj_elim_left _ _
  have hGot1 : ctx0 ⊢ GotSlotFrozen pl t1 :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hGot2 : ctx0 ⊢ GotSlotFrozen pl t2 :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        match sym with
        | 10 => pl.targetBase t1
        | 11 => Arm64.Obj.pageOf (pl.gotSlot t1)
        | 12 => pl.targetBase t2
        | 13 => Arm64.Obj.pageOf (pl.gotSlot t2)
        | _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let gotHints : MuslAtomHints :=
    { frameSize := 0, maxCalleeStack := 0, chunks := [],
      gotRefs := [{ sym := 10, gotPageSym := 11, target := t1 },
                  { sym := 12, gotPageSym := 13, target := t2 }],
      blocks := [] }
  have hGotRefs : ∀ desc ∈ gotHints.gotRefs,
      envCtx.symAddr desc.sym = pl.targetBase desc.target ∧
      envCtx.symAddr desc.gotPageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (ctx0 ⊢ GotSlotFrozen pl desc.target) := by
    intro d hd
    simp only [gotHints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨rfl, rfl, hGot1⟩
    · exact ⟨rfl, rfl, hGot2⟩
  let env0 : List Val := [.int .w64 rb.x20, .int .w64 rb.x19]
  let st2 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 3)], spOffset := 0, savedMap := startupMidSaved,
      retState := .inReg, spills := [] }
  have hEntryRel := entryRel_mid_intro hRb0 hTp0 hSp0
  let k2 : List Val → SepProp := fun env2 =>
    ⌜envGet env2 0 = .int .w64 (pl.targetBase t2) ∧
     envGet env2 3 = .int .w64 (pl.targetBase t1)⌝
  have hWp : emp ⊢ wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
      [.pure (.symAddr 11 0) [], .pure (.cmp .eq .w64) [2, 0], .assert 0, .pure (.symAddr 10 0) [],
       .pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []]
      env0 k2 := by
    dsimp only [env0]
    wp_erased_pure
    change emp ⊢ wpOp arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) (.assert 0) _ _
    simp only [wpOp, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, arm64V4Arch, envCtx, hX19, beq_self_eq_true]
    refine pure_sepConj_intro_left trivial ?_
    wp_erased_pure
    change emp ⊢ wpOp arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) (.assert 0) _ _
    simp only [wpOp, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Val.asBool, hX20, beq_self_eq_true]
    refine pure_sepConj_intro_left trivial ?_
    wp_erased_steps
    exact pure_intro ⟨rfl, rfl⟩
  refine Entails.trans (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp)
    (by dsimp only [ctxEff, ctx0]; sep_perm) ?_
  refine Entails.trans (sepConj_mono (l1Ctx_of_pers ctxEff) (sepConj_mono hEntryRel hWp)) ?_
  refine checkMuslAtomSingleGotLdr_step (atom := atom) (pl := pl) (ctx := ctx0) (cc := midCc)
    (hints := gotHints) (off := off) hAlignAtom hCodeAtom hGotRefs hLdr1 fun s1 env1 => ?_
  have hOff4 : (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1; change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  rw [hOff4]
  refine checkMuslAtomSingleGotLdr_step (atom := atom) (pl := pl) (ctx := ctx0) (cc := midCc)
    (hints := gotHints) (off := off + 4) hAlignAtom hCodeAtom hGotRefs hLdr2 fun s2 env2 => ?_
  have hOff8 : (base + BitVec.ofNat 64 (off + 4)) + 4#64 = base + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]; congr 1; change BitVec.ofNat 64 (off + 4) + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  rw [hOff8]
  refine Entails.trans ?_ wpAtEff_refl
  dsimp only [wpOps, k2, L1StepRel, finalPost]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st2.locMap env2 s2 ∧
        s2.sp = rb.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset st2.spOffset) st2.savedMap s2 ∗
      retAddrRes arm64L0Machine midCc (fs0.withSpOffset st2.spOffset) st2.retState s2) ∗
    ⌜envGet env2 0 = .int .w64 (pl.targetBase t2) ∧
     envGet env2 3 = .int .w64 (pl.targetBase t1)⌝) ⊢ _
  refine Entails.trans
    (Q := ⌜envGet env2 0 = .int .w64 (pl.targetBase t2) ∧
           envGet env2 3 = .int .w64 (pl.targetBase t1)⌝ ∗
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st2.locMap env2 s2 ∧
        s2.sp = rb.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset st2.spOffset) st2.savedMap s2 ∗
      retAddrRes arm64L0Machine midCc (fs0.withSpOffset st2.spOffset) st2.retState s2)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hE0, hE3⟩ => pure_sepConj_elim_left fun ⟨hMatch2, hSp2, hTp2⟩ => ?_
  have hX20' : (MachineRegs.ofState s2).x20 = pl.targetBase t2 := by
    have hm := hMatch2 (.x 20) 0 rfl; rw [hE0] at hm
    change Val.int .w64 (MachineRegs.ofState s2).x20 = _ at hm; injection hm with _ hv
  have hX19' : (MachineRegs.ofState s2).x19 = pl.targetBase t1 := by
    have hm := hMatch2 (.x 19) 3 rfl; rw [hE3] at hm
    change Val.int .w64 (MachineRegs.ofState s2).x19 = _ at hm; injection hm with _ hv
  have hSp2' : s2.sp = rb0.sp - 32#64 := by
    rw [hSp2, hMid.1]; simp [intToBv64]
  have hPresEx := presInterp_mid_extract (fs := fs0.withSpOffset st2.spOffset) (s := s2) hMid hSp2'
    (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
  rw [hTp2]
  refine Entails.trans
    (Q := PreservedMap.interp arm64L0Machine (fs0.withSpOffset st2.spOffset) st2.savedMap s2 ∗
      (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded tp ∗
        (emp ∗ retAddrRes arm64L0Machine midCc (fs0.withSpOffset st2.spOffset) st2.retState s2)))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hPresEx) ?_
  refine pure_sepConj_elim_left fun hMid' => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded tp) ?_
  refine sepConj_mono_left _ ?_
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s2))
  exact pure_sepConj_intro_left ⟨hMid', hX19', hX20'⟩ (Entails.refl _)

/-! ### 6.3 Shared Unconditional Back-Branch (`b -0x10`) & `ret` -/

/-- V4 lowering of the loop back-branch `b -0x10` at `off` in `libc_start_initAtom` (`0x30 → 0x20`)
    and `libc_exit_finiAtom` (`0x2c → 0x1c`), eliminating `tpidrOwn` via `reaches_elim_tpidr_discarded`. -/
theorem startup_back_branch_reaches_v4 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (off : Nat) (rb0 rb : MachineRegs)
    (hMid : StartupSavedMid rb0 rb)
    (hOffGe : 16 ≤ off := by decide)
    (hOffAl : off % 4 = 0 := by decide)
    (hOffBnd : off + 4 ≤ atom.bytes.length := by decide)
    (hNone : relocSiteAt atom.relocs off = none := by decide)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some (.b (-16#64)) := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (off - 16)⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜StartupSavedMid rb0 rb' ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20⌝ ∗
          regsOwn rb') := by
  let base := pl.atomAddr atom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + BitVec.ofNat 64 (off - 16)⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜StartupSavedMid rb0 rb' ∧ rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20⌝ ∗
      regsOwn rb'
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded atom pl
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeB : ctxEff ⊢ arm64DecodedAt (base + BitVec.ofNat 64 off) (.b (-16#64)) :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := off) (insn := .b (-16#64))
        hOffAl hOffBnd hNone hAlignAtom hDec (by intro h; cases h))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let tgtPc := (base + BitVec.ofNat 64 off) + (-16#64)
  have hTgtEq : tgtPc = base + BitVec.ofNat 64 (off - 16) := by
    dsimp only [tgtPc]
    rw [BitVec.add_assoc]
    apply congrArg (base + ·)
    have h16 : (off - 16) + 16 = off := Nat.sub_add_cancel hOffGe
    have hOf : BitVec.ofNat 64 off = BitVec.ofNat 64 (off - 16) + 16#64 := by
      rw [← h16]; change BitVec.ofNat 64 ((off - 16) + 16) = BitVec.ofNat 64 (off - 16) + BitVec.ofNat 64 16
      rw [BitVec.ofNat_add]
    rw [hOf]; bv_omega
  let mcfg : MachCFG _root_.Arm64.Instr :=
    { blocks := [{ addr := tgtPc, insns := [], staticPcs := [] }], entry := 0 }
  let st0 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
      retState := .inReg, spills := [] }
  let entryLocs : BlockId → LocMap Arm64Loc := fun _ => [(.x 20, 0), (.x 19, 1)]
  have hChk : checkArm64Term midCc mcfg entryLocs (fun _ => 0) (fun _ => startupMidSaved)
      (fun _ => .inReg) (base + BitVec.ofNat 64 off) (.b (-16#64)) st0 [] (.br 0 [1, 0]) = true := by
    dsimp only [checkArm64Term, checkBranchTarget, mcfg, tgtPc, st0, entryLocs,
      List.getElem?_cons_zero]
    rw [beq_self_eq_true, arm64SavedMapEq_mid_refl]
    decide +kernel
  have hTerm := checkArm64Term_sound .erased ctxEff midCc mcfg entryLocs (fun _ => 0)
    (fun _ => startupMidSaved) (fun _ => .inReg) 0 (base + BitVec.ofNat 64 off)
    (.b (-16#64)) st0 [] (.br 0 [1, 0]) hChk
  let env0 : List Val := [.int .w64 rb.x20, .int .w64 rb.x19]
  have hEntryRel := entryRel_mid_intro hRb0 hTp0 hSp0
  let jump : BlockId → List Val → SepProp := fun _ args =>
    ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝
  have hStep := hTerm envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
    (fun out _ => onExit out) jump (fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp) env0 [] s0
    (fun blkId args tgtMb tr' s' hMem hBlk => by
      cases blkId with
      | zero =>
        change some ({ addr := tgtPc, insns := [], staticPcs := [] } : MachBlock _root_.Arm64.Instr) = some tgtMb at hBlk
        injection hBlk with hBlk; subst hBlk
        refine Entails.trans ?_ wpAtEff_refl
        dsimp only [jump, L1StepRel, finalPost, entryLocs]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [(.x 20, 0), (.x 19, 1)]
              args.reverse s' ∧ s'.sp = rb.sp + intToBv64 0 ∧ s'.tpidrEl0 = tp⌝ ∗
            (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗
            emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s' ∗
            retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s') ∗
          ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝) ⊢ _
        refine Entails.trans
          (Q := ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝ ∗
            ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [(.x 20, 0), (.x 19, 1)]
                args.reverse s' ∧ s'.sp = rb.sp + intToBv64 0 ∧ s'.tpidrEl0 = tp⌝ ∗
            (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded s'.tpidrEl0) ∗
            emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s' ∗
            retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s')
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hArgs => pure_sepConj_elim_left fun ⟨hMatch', hSp', hTp'⟩ => ?_
        subst hArgs
        have hX20' : (MachineRegs.ofState s').x20 = rb.x20 := by
          have hm := hMatch' (.x 20) 0 rfl
          change Val.int .w64 (MachineRegs.ofState s').x20 = Val.int .w64 rb.x20 at hm
          injection hm with _ hv
        have hX19' : (MachineRegs.ofState s').x19 = rb.x19 := by
          have hm := hMatch' (.x 19) 1 rfl
          change Val.int .w64 (MachineRegs.ofState s').x19 = Val.int .w64 rb.x19 at hm
          injection hm with _ hv
        have hSpEq' : s'.sp = rb0.sp - 32#64 := by
          rw [hSp', hMid.1]; simp [intToBv64]
        have hPresEx := presInterp_mid_extract (fs := fs0.withSpOffset 0) (s := s') hMid hSpEq'
          (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
        rw [hTp']
        refine Entails.trans
          (Q := PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s' ∗
            (regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded tp ∗
              (emp ∗ retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s')))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hPresEx) ?_
        refine pure_sepConj_elim_left fun hMid' => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
        refine Entails.trans (by sep_perm : _ ⊢ regsOwn (MachineRegs.ofState s') ∗ tpidrOwn .discarded tp) ?_
        refine sepConj_mono_left _ ?_
        refine pure_sepConj_intro_left hTgtEq ?_
        refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s'))
        exact pure_sepConj_intro_left ⟨hMid', hX19', hX20'⟩ (Entails.refl _)
      | succ n => simp [termTargets] at hMem)
    (fun pc' => by
      dsimp only [L1ExitRel, L1RetRel, L1TailRel]
      refine sepOr_elim ?_ ?_ <;>
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => ?_
        change (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ _
        exact Entails.trans (by sep_perm : (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ (⌜False⌝ ∗ _))
          (pure_sepConj_elim_left False.elim))
  have hL1Ctx : ctxEff ⊢
      l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
      arm64DecodedAt (base + BitVec.ofNat 64 off) (.b (-16#64)) := by
    refine Entails.trans (l1Ctx_of_pers ctxEff) ?_
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeB)) (by sep_perm)
  have hWp : emp ⊢
      wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) [] env0
        (fun env' => wpTerm arm64V4Arch .erased envCtx 0 jump
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) (.br 0 [1, 0]) env') := by
    dsimp only [wpOps, wpTerm, jump, env0, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map]
    exact pure_intro rfl
  refine Entails.trans (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp)
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono hL1Ctx (sepConj_mono hEntryRel hWp)) ?_
  exact Entails.trans (by sep_perm) hStep

/-- Single-instruction `ret` lowering at `+0x3c` of `libc_start_initAtom`. -/
theorem libc_start_init_ret_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) :
    Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x3c#64)
      (CodeAtomLoaded libc_start_initAtom pl ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ regsOwn rb) := by
  have hw := codeAtomLoaded_word_noReloc (atom := libc_start_initAtom) (pl := pl) (off := 0x3c)
  refine Reaches.mono_pre (sepConj_mono_left (regsOwn rb) hw) ?_
  refine Reaches.mono_pre
    (P' := ⌜(pl.atomAddr libc_start_initAtom.id + 0x3c#64).toNat % 4 = 0⌝ ∗
      (codeAt (pl.atomAddr libc_start_initAtom.id + 0x3c#64)
        (leBytes32 (word32OfBytesLE libc_start_initAtom.bytes 0x3c)) ∗ regsOwn rb))
    (by sep_perm) (Reaches.pure_left fun hAl => ?_)
  exact Reaches.step_evalPureInstr (inst := .ret (.gpr 30#5)) hAl (by decide) (by rfl)

/-! ### 6.4 Call-Site Wrappers (`AbiCallOk.step_branchWord_bl` / `step_blr` / `tail_call_b`) -/

/-- Step a relocated `.call26` `BL` inside `CodeAtomLoaded atom pl` via `AbiCallOk.step_branchWord_bl`. -/
theorem v4_call26_step {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .call26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false)
    (hven : pl.veneerAt atom.id off = none)
    (hw : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.targetBase r.target) ctx spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗
          spec.post { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } rb' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre { rb with x30 := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 } ∗ R)
      post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hWord := Entails.trans hcode
    (codeAtomLoaded_word_singleReloc (atom := atom) (pl := pl) (off := off) (r := r) hrel hnot_pair halign_atom)
  refine Reaches.mono_pre
    (P' := (∃ₛ wElf : BitVec 32,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 wElf)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ R))
    (by
      have hDup : ctx ⊢ ctx ∗ _ :=
        Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hWord)
      refine Entails.trans (sepConj_mono_left _ hDup) ?_; sep_perm) ?_
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  refine Reaches.mono_pre
    (P' := ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
            pc.toNat % 4 = 0⌝ ∗
      ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre { rb with x30 := pc + 4#64 } ∗ R))
    (by sep_perm) (Reaches.pure_left fun ⟨hProp, hAl⟩ => ?_)
  have hsr := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hProp
  simp only [singleRelocRealizesWord, hkind, hndef, hven, Option.getD_none,
    LinkPlacement.resolveTarget_zero, hadd, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hRange, rfl⟩
  have hCtxCode : (codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target))) ∗ ctx) ⊢
      codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target))) :=
    sepConj_elim_left _ _
  have hOk' := hok.mono_ctx (sepConj_elim_right (codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target)))) ctx)
  refine AbiCallOk.step_branchWord_bl hCtxCode hAl hw hRange hsp hcap hOk' fun rb' hCs => ?_
  have hPcAdd : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  have hC := hcont rb' hCs
  rw [← hPcAdd, hCs.sp_eq] at hC
  exact Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ _)) hC

/-- Step a relocated `.jump26` tail-call `B` inside `CodeAtomLoaded atom pl` via `AbiCallOk.tail_call_b`. -/
theorem v4_tail_jump26_step {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .jump26 := by decide)
    (hadd : r.addend = 0 := by decide)
    (hnot_pair : isStandaloneRelocOffset atom off = true := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hndef : pl.isUndefWeakTarget r.target = false)
    (hven : pl.veneerAt atom.id off = none)
    (hw : (word32OfBytesLE atom.bytes off) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.targetBase r.target) ctx spec) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hWord := Entails.trans hcode
    (codeAtomLoaded_word_singleReloc (atom := atom) (pl := pl) (off := off) (r := r) hrel hnot_pair halign_atom)
  refine Reaches.mono_pre
    (P' := (∃ₛ wElf : BitVec 32,
        ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
          pc.toNat % 4 = 0⌝ ∗ codeAt pc (leBytes32 wElf)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb))
    (by
      have hDup : ctx ⊢ ctx ∗ _ :=
        Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hWord)
      refine Entails.trans (sepConj_mono_left _ hDup) ?_; sep_perm) ?_
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  refine Reaches.mono_pre
    (P' := ⌜SingleRelocProp atom.id pl pc off (word32OfBytesLE atom.bytes off) wElf r ∧
            pc.toNat % 4 = 0⌝ ∗
      ((codeAt pc (leBytes32 wElf) ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb))
    (by sep_perm) (Reaches.pure_left fun ⟨hProp, hAl⟩ => ?_)
  have hsr := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hProp
  simp only [singleRelocRealizesWord, hkind, hndef, hven, Option.getD_none,
    LinkPlacement.resolveTarget_zero, hadd, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hsr
  rcases hsr with ⟨hRange, rfl⟩
  have hDec : _root_.Arm64.decode (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target)) =
      some (.b (pl.targetBase r.target - pc)) :=
    decode_branchWord_b hw hRange
  have hCtxCode : (codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target))) ∗ ctx) ⊢
      codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target))) :=
    sepConj_elim_left _ _
  have hOk' := hok.mono_ctx (sepConj_elim_right (codeAt pc (leBytes32 (Arm64.Obj.branchWord (word32OfBytesLE atom.bytes off) pc (pl.targetBase r.target)))) ctx)
  exact AbiCallOk.tail_call_b hCtxCode hAl hDec hsp hcap hOk'

/-- Step an indirect `BLR rn` call inside `CodeAtomLoaded atom pl` via `AbiCallOk.step_blr`,
    threading arbitrary polymorphic `P_cur → P_next` without requiring `SepNoTpidr`. -/
theorem v4_blr_step {onExit : ProcessOutcome → Prop}
    {ctx P_cur P_next R_sub R_frame : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : ∀ rb0, P_cur ⊢ spec.pre rb0 ∗ R_sub)
    (hpost : ∀ rb0 rb', CalleeSavedPreserved rb0 rb' → (spec.post rb0 rb' ∗ R_sub) ⊢ P_next)
    (hok : AbiCallOk onExit entry ctx spec)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ P_next ∗ R_frame)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame)
      post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  have hw := Entails.trans hcode (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)
  have hpure : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢ ⌜pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcodeWord : ctx ⊢ codeAt pc (leBytes32 (word32OfBytesLE atom.bytes off)) :=
    Entails.trans hw (sepConj_elim_right _ _)
  refine Reaches.assert_pure hpure fun halign_pc => ?_
  have hmono :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre { rb with x30 := pc + 4#64 } ∗ (R_sub ∗ R_frame)) := by
    rw [hx30.1 rb (pc + 4#64)]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact Entails.trans (sepConj_mono_left R_frame (hpre rb)) (by sep_perm)
  refine Reaches.mono_pre hmono ?_
  refine AbiCallOk.step_blr hcodeWord halign_pc hdec htarget hsp hcap hok fun rb' hcs => ?_
  rw [hx30.2 rb rb' (pc + 4#64), ← hcs.sp_eq]
  have hpc_add : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  rw [hpc_add]
  refine Reaches.mono_pre ?_ (hcont rb' hcs)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Entails.trans (by sep_perm : spec.post rb rb' ∗ (R_sub ∗ R_frame) ⊢ (spec.post rb rb' ∗ R_sub) ∗ R_frame)
    (sepConj_mono_left R_frame (hpost rb rb' hcs))

/-! ### 6.5 Loop-Step & Epilogue V4 Segments (`libc_start_initAtom` & `libc_exit_finiAtom`) -/

/-- V4 lowering of the 3-instruction loop step (`+0x20: cmp x19, x20; +0x24: b.hs 0x34 [not taken];
    +0x28: ldr x0, [x19], #8`) in `libc_start_initAtom`, advancing to `+0x2c` (`blr x0`) with
    `tpidrOwn` eliminated via `reaches_elim_tpidr_discarded`. -/
theorem libc_start_init_loop_step_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb0 rb : MachineRegs) (fnPtr : BitVec 64)
    (hMid : StartupSavedMid rb0 rb)
    (hLt : ¬ (rb.x20 ≤ rb.x19)) :
    Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x20#64)
      ((CodeAtomLoaded libc_start_initAtom pl ∗ ptsToU64 rb.x19 .discarded fnPtr) ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_start_initAtom.id + 0x2c#64⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜StartupSavedMid rb0 rb' ∧ rb'.x0 = fnPtr ∧
           rb'.x19 = rb.x19 + 8#64 ∧ rb'.x20 = rb.x20⌝ ∗
          regsOwn rb') := by
  let base := pl.atomAddr libc_start_initAtom.id
  let ctx0 : SepProp := CodeAtomLoaded libc_start_initAtom pl ∗ ptsToU64 rb.x19 .discarded fnPtr
  haveI : SepPersistent ctx0 := by dsimp only [ctx0]; infer_instance
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x2c#64⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜StartupSavedMid rb0 rb' ∧ rb'.x0 = fnPtr ∧
       rb'.x19 = rb.x19 + 8#64 ∧ rb'.x20 = rb.x20⌝ ∗
      regsOwn rb'
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ ctx0
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeAtom : ctx0 ⊢ CodeAtomLoaded libc_start_initAtom pl := sepConj_elim_left _ _
  have hSlot : ctx0 ⊢ ptsToU64 rb.x19 .discarded fnPtr := sepConj_elim_right _ _
  let insnCmp : _root_.Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0
  let insnBhs : _root_.Arm64.Instr := .bCond .CS 16#64
  let insnLdr : _root_.Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.PostIndex (.gpr 19#5) 8#64)
  have hCode0 : ctxEff ⊢ arm64DecodedAt (base + 0x20#64) insnCmp :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_start_initAtom) (pl := pl) (off := 0x20) (insn := insnCmp)))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + 0x24#64) insnBhs :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_start_initAtom) (pl := pl) (off := 0x24) (insn := insnBhs)))
  have hCode2 : ctxEff ⊢ arm64DecodedAt (base + 0x28#64) insnLdr :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_start_initAtom) (pl := pl) (off := 0x28) (insn := insnLdr)))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let st0 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
      retState := .inReg, spills := [] }
  let opsCmp : List Op :=
    [.pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
     .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
     .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5]]
  let st1 : Arm64StepState :=
    { locMap := [(.flagV, 0), (.flagC, 1), (.flagZ, 2), (.flagN, 3), (.x 20, 6), (.x 19, 7)],
      spOffset := 0, savedMap := startupMidSaved, retState := .inReg, spills := [] }
  let opsLdr : List Op :=
    [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 3]
  let stLdr : Arm64StepState :=
    { locMap := [(.x 0, 0), (.x 19, 1), (.x 20, 3)], spOffset := 0,
      savedMap := startupMidSaved, retState := .inReg, spills := [] }
  have hChk0 : checkArm64FlagsInsn .erased midCc insnCmp st0 opsCmp = some st1 := rfl
  have hChk2 : checkArm64MemInsn .erased midCc (base + 0x28#64) insnLdr st0 opsLdr = some stLdr := rfl
  have hSim0 := checkArm64FlagsInsn_sound .erased ctxEff midCc (base + 0x20#64) insnCmp st0 st1 opsCmp hChk0
  have hSim2 := checkArm64MemInsn_sound .erased ctxEff midCc (base + 0x28#64) insnLdr st0 stLdr opsLdr hChk2
  let mcfg : MachCFG _root_.Arm64.Instr :=
    { blocks := [{ addr := (base + 0x24#64) + 4#64, insns := [], staticPcs := [] },
                 { addr := (base + 0x24#64) + 16#64, insns := [], staticPcs := [] }],
      entry := 0 }
  let entryLocs : BlockId → LocMap Arm64Loc := fun b => if b == 0 then [(.x 20, 0), (.x 19, 1)] else []
  have hChk1 : checkArm64Term midCc mcfg entryLocs (fun _ => 0) (fun _ => startupMidSaved)
      (fun _ => .inReg) (base + 0x24#64) insnBhs st1 [] (.condBr 1 1 [] 0 [7, 6]) = true := by
    dsimp only [checkArm64Term, checkBranchTarget, mcfg, insnBhs, st1, entryLocs,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [beq_self_eq_true, beq_self_eq_true, arm64SavedMapEq_mid_refl]
    decide +kernel
  have hSim1 := checkArm64Term_sound .erased ctxEff midCc mcfg entryLocs (fun _ => 0)
    (fun _ => startupMidSaved) (fun _ => .inReg) 0 (base + 0x24#64) insnBhs st1 []
    (.condBr 1 1 [] 0 [7, 6]) hChk1
  let env0 : List Val := [.int .w64 rb.x20, .int .w64 rb.x19]
  let jump : BlockId → List Val → SepProp := fun b args =>
    if b == 0 then ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝ else ⌜False⌝
  let k0 : List Val → SepProp := fun env1 =>
    wpTerm arm64V4Arch .erased envCtx 0 jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (.condBr 1 1 [] 0 [7, 6]) env1
  have hWp0 : emp ⊢ wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
      opsCmp env0 k0 := by
    dsimp only [opsCmp, env0]
    wp_erased_steps
    have hF : rb.x20.ule rb.x19 = false := by
      cases h : rb.x20.ule rb.x19
      · rfl
      · exact False.elim (hLt (BitVec.ule_iff_le.mp h))
    rw [hF]
    exact pure_intro rfl
  have hEntryRel := entryRel_mid_intro hRb0 hTp0 hSp0
  refine Entails.trans (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp)
    (by dsimp only [ctxEff, ctx0]; sep_perm) ?_
  refine Entails.trans (sepConj_mono (l1Ctx_of_pers ctxEff)
    (sepConj_mono hEntryRel (sepConj_mono hWp0 (Entails.refl emp)))) ?_
  refine v4_step_wpAtEff hModeEff hCode0 hSim0 fun s1 env1 tr1 => ?_
  have h2024 : (base + 0x20#64) + 4#64 = base + 0x24#64 := by bv_omega
  rw [h2024]
  have hStep1 := hSim1 envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
    (fun out _ => onExit out) jump (fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp) env1 tr1 s1
    (fun blkId args tgtMb tr2 s2 hMem hBlk => by
      cases blkId with
      | zero =>
        change some ({ addr := (base + 0x24#64) + 4#64, insns := [], staticPcs := [] } :
          MachBlock _root_.Arm64.Instr) = some tgtMb at hBlk
        injection hBlk with hBlk; subst hBlk
        have h2428 : (base + 0x24#64) + 4#64 = base + 0x28#64 := by bv_omega
        change _ ⊢ WpAtEff (fun out _ => onExit out) ((base + 0x24#64) + 4#64) _
        rw [h2428]
        dsimp only [jump, entryLocs]
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
              [(.x 20, 0), (.x 19, 1)] startupMidSaved .inReg args.reverse tr2 s2 ∗
            ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝) ⊢ _
        refine Entails.trans (Q := ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝ ∗
            (l1Ctx arm64L0Machine .erased ctxEff ∗
             L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
               [(.x 20, 0), (.x 19, 1)] startupMidSaved .inReg args.reverse tr2 s2))
          (by sep_perm) (pure_sepConj_elim_left fun hArgs => ?_)
        subst hArgs
        let k2 : List Val → SepProp := fun env3 =>
          ⌜envGet env3 0 = .int .w64 fnPtr ∧
           envGet env3 1 = .int .w64 (rb.x19 + 8#64) ∧
           envGet env3 3 = .int .w64 rb.x20⌝ ∗ ptsToU64 rb.x19 .discarded fnPtr
        have hWp2 : (ptsToU64 rb.x19 .discarded fnPtr ∗ emp) ⊢
            wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
              opsLdr [.int .w64 rb.x20, .int .w64 rb.x19] k2 := by
          dsimp only [opsLdr]
          wp_erased_steps
          exact Entails.trans (sepConj_elim_left _ emp) (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))
        have hExtSlot : l1Ctx arm64L0Machine .erased ctxEff ⊢
            l1Ctx arm64L0Machine .erased ctxEff ∗ ptsToU64 rb.x19 .discarded fnPtr :=
          l1Ctx_dup_extract_local (Entails.trans (sepConj_elim_right _ _) hSlot)
        refine Entails.trans (sepConj_mono_left _ hExtSlot) ?_
        refine Entails.trans
          (Q := l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
              st0.locMap st0.savedMap st0.retState [.int .w64 rb.x20, .int .w64 rb.x19] tr2 s2 ∗
            (ptsToU64 rb.x19 .discarded fnPtr ∗ emp) ∗ emp)
          (by dsimp only [st0, List.reverse, List.reverseAux]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWp2))) ?_
        refine v4_step_wpAtEff hModeEff hCode2 hSim2 fun s3 env3 tr3 => ?_
        have h282c : (base + 0x28#64) + 4#64 = base + 0x2c#64 := by bv_omega
        rw [h282c]
        refine Entails.trans ?_ wpAtEff_refl
        dsimp only [k2, L1StepRel, finalPost]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stLdr.locMap env3 s3 ∧
              s3.sp = rb.sp + intToBv64 0 ∧ s3.tpidrEl0 = tp⌝ ∗
            (regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded s3.tpidrEl0) ∗
            emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s3 ∗
            retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s3) ∗
          (⌜envGet env3 0 = .int .w64 fnPtr ∧ envGet env3 1 = .int .w64 (rb.x19 + 8#64) ∧
            envGet env3 3 = .int .w64 rb.x20⌝ ∗ ptsToU64 rb.x19 .discarded fnPtr) ∗ emp) ⊢ _
        refine Entails.trans
          (Q := ⌜envGet env3 0 = .int .w64 fnPtr ∧ envGet env3 1 = .int .w64 (rb.x19 + 8#64) ∧
                 envGet env3 3 = .int .w64 rb.x20⌝ ∗
            ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stLdr.locMap env3 s3 ∧
              s3.sp = rb.sp + intToBv64 0 ∧ s3.tpidrEl0 = tp⌝ ∗
            PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s3 ∗
            regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded s3.tpidrEl0 ∗
            (emp ∗ retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s3 ∗
              ptsToU64 rb.x19 .discarded fnPtr ∗ emp))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hE0, hE1, hE3⟩ =>
          pure_sepConj_elim_left fun ⟨hMatch3, hSp3, hTp3⟩ => ?_
        have hX0' : (MachineRegs.ofState s3).x0 = fnPtr := by
          have hm := hMatch3 (.x 0) 0 rfl; rw [hE0] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x0 = _ at hm; injection hm with _ hv
        have hX19' : (MachineRegs.ofState s3).x19 = rb.x19 + 8#64 := by
          have hm := hMatch3 (.x 19) 1 rfl; rw [hE1] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x19 = _ at hm; injection hm with _ hv
        have hX20' : (MachineRegs.ofState s3).x20 = rb.x20 := by
          have hm := hMatch3 (.x 20) 3 rfl; rw [hE3] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x20 = _ at hm; injection hm with _ hv
        have hSp3' : s3.sp = rb0.sp - 32#64 := by rw [hSp3, hMid.1]; simp [intToBv64]
        have hPresEx := presInterp_mid_extract (fs := fs0.withSpOffset 0) (s := s3) hMid hSp3'
          (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
        rw [hTp3]
        refine Entails.trans (sepConj_mono_left _ hPresEx) (pure_sepConj_elim_left fun hMid' => ?_)
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
        refine Entails.trans (Q := regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded tp)
          (by sep_perm) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left rfl ?_)
        refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s3))
        exact pure_sepConj_intro_left ⟨hMid', hX0', hX19', hX20'⟩ (Entails.refl _)
      | succ n =>
        cases n with
        | zero =>
          change (_ ∗ _ ∗ ⌜False⌝) ⊢ _
          refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | succ m => simp [termTargets] at hMem)
    (fun pc' => by
      dsimp only [L1ExitRel, L1RetRel, L1TailRel]
      refine sepOr_elim ?_ ?_ <;>
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => ?_
        change (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ _
        exact Entails.trans (by sep_perm : (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ (⌜False⌝ ∗ _))
          (pure_sepConj_elim_left False.elim))
  have hPrep1 : l1Ctx arm64L0Machine .erased ctxEff ⊢
      l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
      arm64DecodedAt (base + 0x24#64) insnBhs := by
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep1) ?_
  refine Entails.trans (by dsimp only [k0, cfg0, fs0, wpOps]; sep_perm) hStep1

/-- V4 lowering of the 3-instruction backward loop step (`+0x1c: cmp x19, x20;
    +0x20: b.ls 0x30 [not taken]; +0x24: ldr x0, [x19, #-8]!`) in `libc_exit_finiAtom`,
    advancing to `+0x28` (`blr x0`) with `tpidrOwn` eliminated via `reaches_elim_tpidr_discarded`. -/
theorem libc_exit_fini_loop_step_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb0 rb : MachineRegs) (fnPtr : BitVec 64)
    (hMid : StartupSavedMid rb0 rb)
    (hGt : ¬ (rb.x19 ≤ rb.x20)) :
    Reaches onExit (pl.atomAddr libc_exit_finiAtom.id + 0x1c#64)
      ((CodeAtomLoaded libc_exit_finiAtom pl ∗ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr) ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr libc_exit_finiAtom.id + 0x28#64⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜StartupSavedMid rb0 rb' ∧ rb'.x0 = fnPtr ∧
           rb'.x19 = rb.x19 - 8#64 ∧ rb'.x20 = rb.x20⌝ ∗
          regsOwn rb') := by
  let base := pl.atomAddr libc_exit_finiAtom.id
  let ctx0 : SepProp := CodeAtomLoaded libc_exit_finiAtom pl ∗ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr
  haveI : SepPersistent ctx0 := by dsimp only [ctx0]; infer_instance
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x28#64⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜StartupSavedMid rb0 rb' ∧ rb'.x0 = fnPtr ∧
       rb'.x19 = rb.x19 - 8#64 ∧ rb'.x20 = rb.x20⌝ ∗
      regsOwn rb'
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ ctx0
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeAtom : ctx0 ⊢ CodeAtomLoaded libc_exit_finiAtom pl := sepConj_elim_left _ _
  have hSlot : ctx0 ⊢ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr := sepConj_elim_right _ _
  let insnCmp : _root_.Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0
  let insnBls : _root_.Arm64.Instr := .bCond .LS 16#64
  let insnLdr : _root_.Arm64.Instr := .ldr .W64 .X64 false (.gpr 0#5) (.PreIndex (.gpr 19#5) (-8#64))
  have hCode0 : ctxEff ⊢ arm64DecodedAt (base + 0x1c#64) insnCmp :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_exit_finiAtom) (pl := pl) (off := 0x1c) (insn := insnCmp)))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + 0x20#64) insnBls :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_exit_finiAtom) (pl := pl) (off := 0x20) (insn := insnBls)))
  have hCode2 : ctxEff ⊢ arm64DecodedAt (base + 0x24#64) insnLdr :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans hCodeAtom
      (codeAtomLoaded_decoded (atom := libc_exit_finiAtom) (pl := pl) (off := 0x24) (insn := insnLdr)))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let st0 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
      retState := .inReg, spills := [] }
  let opsCmp : List Op :=
    [.pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
     .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
     .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5]]
  let st1 : Arm64StepState :=
    { locMap := [(.flagV, 0), (.flagC, 1), (.flagZ, 2), (.flagN, 3), (.x 20, 6), (.x 19, 7)],
      spOffset := 0, savedMap := startupMidSaved, retState := .inReg, spills := [] }
  let opsBls : List Op :=
    [.pure .boolNot [2], .pure .boolAnd [2, 0], .pure .boolNot [0]]
  let opsLdr : List Op :=
    [.pure (.const .w64 0xfffffffffffffff8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0]
  let stLdr : Arm64StepState :=
    { locMap := [(.x 0, 0), (.x 19, 1), (.x 20, 3)], spOffset := 0,
      savedMap := startupMidSaved, retState := .inReg, spills := [] }
  have hChk0 : checkArm64FlagsInsn .erased midCc insnCmp st0 opsCmp = some st1 := rfl
  have hChk2 : checkArm64MemInsn .erased midCc (base + 0x24#64) insnLdr st0 opsLdr = some stLdr := rfl
  have hSim0 := checkArm64FlagsInsn_sound .erased ctxEff midCc (base + 0x1c#64) insnCmp st0 st1 opsCmp hChk0
  have hSim2 := checkArm64MemInsn_sound .erased ctxEff midCc (base + 0x24#64) insnLdr st0 stLdr opsLdr hChk2
  let mcfg : MachCFG _root_.Arm64.Instr :=
    { blocks := [{ addr := (base + 0x20#64) + 4#64, insns := [], staticPcs := [] },
                 { addr := (base + 0x20#64) + 16#64, insns := [], staticPcs := [] }],
      entry := 0 }
  let entryLocs : BlockId → LocMap Arm64Loc := fun b => if b == 0 then [(.x 20, 0), (.x 19, 1)] else []
  have hChk1 : checkArm64Term midCc mcfg entryLocs (fun _ => 0) (fun _ => startupMidSaved)
      (fun _ => .inReg) (base + 0x20#64) insnBls st1 opsBls (.condBr 0 1 [] 0 [10, 9]) = true := by
    dsimp only [checkArm64Term, checkBranchTarget, mcfg, insnBls, st1, opsBls, entryLocs,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [beq_self_eq_true, beq_self_eq_true, arm64SavedMapEq_mid_refl]
    decide +kernel
  have hSim1 := checkArm64Term_sound .erased ctxEff midCc mcfg entryLocs (fun _ => 0)
    (fun _ => startupMidSaved) (fun _ => .inReg) 0 (base + 0x20#64) insnBls st1 opsBls
    (.condBr 0 1 [] 0 [10, 9]) hChk1
  let env0 : List Val := [.int .w64 rb.x20, .int .w64 rb.x19]
  let jump : BlockId → List Val → SepProp := fun b args =>
    if b == 0 then ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝ else ⌜False⌝
  let k0 : List Val → SepProp := fun env1 =>
    wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) opsBls env1
      (fun env2 => wpTerm arm64V4Arch .erased envCtx 0 jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        (.condBr 0 1 [] 0 [10, 9]) env2)
  have hWp0 : emp ⊢ wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
      opsCmp env0 k0 := by
    dsimp only [opsCmp, env0]
    wp_erased_steps
    have h1 : rb.x20.ule rb.x19 = true := by
      rw [BitVec.ule_iff_le]
      have hnot : ¬ (rb.x19.toNat ≤ rb.x20.toNat) := fun h => hGt (BitVec.le_def.mpr h)
      exact BitVec.le_def.mpr (by omega)
    have h2 : (rb.x19 - rb.x20 == 0#64) = false := by
      apply beq_false_of_ne
      intro heq
      have : rb.x19 = rb.x20 := by bv_omega
      exact hGt (by rw [this]; exact BitVec.le_refl _)
    rw [h1, h2]
    dsimp only [k0, opsBls]
    wp_erased_steps
    exact pure_intro rfl
  have hEntryRel := entryRel_mid_intro hRb0 hTp0 hSp0
  refine Entails.trans (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp)
    (by dsimp only [ctxEff, ctx0]; sep_perm) ?_
  refine Entails.trans (sepConj_mono (l1Ctx_of_pers ctxEff)
    (sepConj_mono hEntryRel (sepConj_mono hWp0 (Entails.refl emp)))) ?_
  refine v4_step_wpAtEff hModeEff hCode0 hSim0 fun s1 env1 tr1 => ?_
  have h1c20 : (base + 0x1c#64) + 4#64 = base + 0x20#64 := by bv_omega
  rw [h1c20]
  have hStep1 := hSim1 envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
    (fun out _ => onExit out) jump (fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp) env1 tr1 s1
    (fun blkId args tgtMb tr2 s2 hMem hBlk => by
      cases blkId with
      | zero =>
        change some ({ addr := (base + 0x20#64) + 4#64, insns := [], staticPcs := [] } :
          MachBlock _root_.Arm64.Instr) = some tgtMb at hBlk
        injection hBlk with hBlk; subst hBlk
        have h2024 : (base + 0x20#64) + 4#64 = base + 0x24#64 := by bv_omega
        change _ ⊢ WpAtEff (fun out _ => onExit out) ((base + 0x20#64) + 4#64) _
        rw [h2024]
        dsimp only [jump, entryLocs]
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
              [(.x 20, 0), (.x 19, 1)] startupMidSaved .inReg args.reverse tr2 s2 ∗
            ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝) ⊢ _
        refine Entails.trans (Q := ⌜args = [.int .w64 rb.x19, .int .w64 rb.x20]⌝ ∗
            (l1Ctx arm64L0Machine .erased ctxEff ∗
             L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
               [(.x 20, 0), (.x 19, 1)] startupMidSaved .inReg args.reverse tr2 s2))
          (by sep_perm) (pure_sepConj_elim_left fun hArgs => ?_)
        subst hArgs
        have hSub8 : rb.x19 + 0xfffffffffffffff8#64 = rb.x19 - 8#64 := by bv_omega
        let k2 : List Val → SepProp := fun env3 =>
          ⌜envGet env3 0 = .int .w64 fnPtr ∧
           envGet env3 1 = .int .w64 (rb.x19 - 8#64) ∧
           envGet env3 3 = .int .w64 rb.x20⌝ ∗ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr
        have hWp2 : (ptsToU64 (rb.x19 - 8#64) .discarded fnPtr ∗ emp) ⊢
            wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
              opsLdr [.int .w64 rb.x20, .int .w64 rb.x19] k2 := by
          dsimp only [opsLdr]
          wp_erased_pure
          refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := rb.x19 - 8#64) (dq := .discarded)
            (bs := Arm64.leBytes64 fnPtr) (F := emp)
            (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
                  Val.as64, evalBinOp]
                exact hSub8)
            (AtomSep.Pure.leBytes64_length fnPtr) ?_
          rw [val_decodeLE_w64]
          dsimp only [wpOps, k2, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, evalBinOp]
          rw [hSub8]
          exact Entails.trans (sepConj_elim_left _ emp) (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))
        have hExtSlot : l1Ctx arm64L0Machine .erased ctxEff ⊢
            l1Ctx arm64L0Machine .erased ctxEff ∗ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr :=
          l1Ctx_dup_extract_local (Entails.trans (sepConj_elim_right _ _) hSlot)
        refine Entails.trans (sepConj_mono_left _ hExtSlot) ?_
        refine Entails.trans
          (Q := l1Ctx arm64L0Machine .erased ctxEff ∗
            L1StepRel arm64L0Machine .erased cfg0 midCc (fs0.withSpOffset 0)
              st0.locMap st0.savedMap st0.retState [.int .w64 rb.x20, .int .w64 rb.x19] tr2 s2 ∗
            (ptsToU64 (rb.x19 - 8#64) .discarded fnPtr ∗ emp) ∗ emp)
          (by dsimp only [st0, List.reverse, List.reverseAux]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWp2))) ?_
        refine v4_step_wpAtEff hModeEff hCode2 hSim2 fun s3 env3 tr3 => ?_
        have h2428 : (base + 0x24#64) + 4#64 = base + 0x28#64 := by bv_omega
        rw [h2428]
        refine Entails.trans ?_ wpAtEff_refl
        dsimp only [k2, L1StepRel, finalPost]
        refine Entails.trans (sepConj_elim_right _ _) ?_
        change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stLdr.locMap env3 s3 ∧
              s3.sp = rb.sp + intToBv64 0 ∧ s3.tpidrEl0 = tp⌝ ∗
            (regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded s3.tpidrEl0) ∗
            emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s3 ∗
            retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s3) ∗
          (⌜envGet env3 0 = .int .w64 fnPtr ∧ envGet env3 1 = .int .w64 (rb.x19 - 8#64) ∧
            envGet env3 3 = .int .w64 rb.x20⌝ ∗ ptsToU64 (rb.x19 - 8#64) .discarded fnPtr) ∗ emp) ⊢ _
        refine Entails.trans
          (Q := ⌜envGet env3 0 = .int .w64 fnPtr ∧ envGet env3 1 = .int .w64 (rb.x19 - 8#64) ∧
                 envGet env3 3 = .int .w64 rb.x20⌝ ∗
            ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc stLdr.locMap env3 s3 ∧
              s3.sp = rb.sp + intToBv64 0 ∧ s3.tpidrEl0 = tp⌝ ∗
            PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s3 ∗
            regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded s3.tpidrEl0 ∗
            (emp ∗ retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s3 ∗
              ptsToU64 (rb.x19 - 8#64) .discarded fnPtr ∗ emp))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hE0, hE1, hE3⟩ =>
          pure_sepConj_elim_left fun ⟨hMatch3, hSp3, hTp3⟩ => ?_
        have hX0' : (MachineRegs.ofState s3).x0 = fnPtr := by
          have hm := hMatch3 (.x 0) 0 rfl; rw [hE0] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x0 = _ at hm; injection hm with _ hv
        have hX19' : (MachineRegs.ofState s3).x19 = rb.x19 - 8#64 := by
          have hm := hMatch3 (.x 19) 1 rfl; rw [hE1] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x19 = _ at hm; injection hm with _ hv
        have hX20' : (MachineRegs.ofState s3).x20 = rb.x20 := by
          have hm := hMatch3 (.x 20) 3 rfl; rw [hE3] at hm
          change Val.int .w64 (MachineRegs.ofState s3).x20 = _ at hm; injection hm with _ hv
        have hSp3' : s3.sp = rb0.sp - 32#64 := by rw [hSp3, hMid.1]; simp [intToBv64]
        have hPresEx := presInterp_mid_extract (fs := fs0.withSpOffset 0) (s := s3) hMid hSp3'
          (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
        rw [hTp3]
        refine Entails.trans (sepConj_mono_left _ hPresEx) (pure_sepConj_elim_left fun hMid' => ?_)
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
        refine Entails.trans (Q := regsOwn (MachineRegs.ofState s3) ∗ tpidrOwn .discarded tp)
          (by sep_perm) ?_
        refine sepConj_mono_left _ (pure_sepConj_intro_left rfl ?_)
        refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s3))
        exact pure_sepConj_intro_left ⟨hMid', hX0', hX19', hX20'⟩ (Entails.refl _)
      | succ n =>
        cases n with
        | zero =>
          change (_ ∗ _ ∗ ⌜False⌝) ⊢ _
          refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | succ m => simp [termTargets] at hMem)
    (fun pc' => by
      dsimp only [L1ExitRel, L1RetRel, L1TailRel]
      refine sepOr_elim ?_ ?_ <;>
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => ?_
        change (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ _
        exact Entails.trans (by sep_perm : (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ (⌜False⌝ ∗ _))
          (pure_sepConj_elim_left False.elim))
  have hPrep1 : l1Ctx arm64L0Machine .erased ctxEff ⊢
      l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗
      arm64DecodedAt (base + 0x20#64) insnBls := by
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep1) ?_
  refine Entails.trans (by dsimp only [k0, cfg0, fs0, wpOps]; sep_perm) hStep1

/-- V4 lowering of the loop-exit compare + taken branch (`cmp x19, x20; b.{hs,ls} +0x10`)
    when `rb.x19 = rb.x20`, shared by `libc_start_initAtom` (`cmpOff = 0x20`, `isLs = false`)
    and `libc_exit_finiAtom` (`cmpOff = 0x1c`, `isLs = true`). -/
theorem startup_cmp_exit_reaches_v4 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (cmpOff : Nat) (isLs : Bool)
    (rb0 rb : MachineRegs)
    (hMid : StartupSavedMid rb0 rb)
    (hEq : rb.x19 = rb.x20)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hOffAl : cmpOff % 4 = 0 := by decide)
    (hOffBnd : cmpOff + 8 ≤ atom.bytes.length := by decide)
    (hNone0 : relocSiteAt atom.relocs cmpOff = none := by decide)
    (hNone4 : relocSiteAt atom.relocs (cmpOff + 4) = none := by decide)
    (hDec0 : _root_.Arm64.decode (word32OfBytesLE atom.bytes cmpOff) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0) := by decide)
    (hDec4 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (cmpOff + 4)) =
      some (.bCond (if isLs then .LS else .CS) 16#64) := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 cmpOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (cmpOff + 20)⌝ ∗
        ∃ₛ rb' : MachineRegs, ⌜StartupSavedMid rb0 rb'⌝ ∗ regsOwn rb') := by
  let base := pl.atomAddr atom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + BitVec.ofNat 64 (cmpOff + 20)⌝ ∗
    ∃ₛ rb' : MachineRegs, ⌜StartupSavedMid rb0 rb'⌝ ∗ regsOwn rb'
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded atom pl
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  let insnCmp : _root_.Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0
  let insnBr : _root_.Arm64.Instr := .bCond (if isLs then .LS else .CS) 16#64
  have hCode0 : ctxEff ⊢ arm64DecodedAt (base + BitVec.ofNat 64 cmpOff) insnCmp :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := cmpOff) (insn := insnCmp)
        hOffAl (by omega) hNone0 hAlignAtom hDec0 (by intro h; dsimp only [insnCmp] at h; cases h))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + BitVec.ofNat 64 (cmpOff + 4)) insnBr :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := cmpOff + 4) (insn := insnBr)
        (by omega) (by omega) hNone4 hAlignAtom hDec4 (by intro h; dsimp only [insnBr] at h; cases h))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let st0 : Arm64StepState :=
    { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
      retState := .inReg, spills := [] }
  let opsCmp : List Op :=
    [.pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
     .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
     .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5]]
  let st1 : Arm64StepState :=
    { locMap := [(.flagV, 0), (.flagC, 1), (.flagZ, 2), (.flagN, 3), (.x 20, 6), (.x 19, 7)],
      spOffset := 0, savedMap := startupMidSaved, retState := .inReg, spills := [] }
  have hChk0 : checkArm64FlagsInsn .erased midCc insnCmp st0 opsCmp = some st1 := rfl
  have hSim0 := checkArm64FlagsInsn_sound .erased ctxEff midCc (base + BitVec.ofNat 64 cmpOff)
    insnCmp st0 st1 opsCmp hChk0
  let pc1 := base + BitVec.ofNat 64 (cmpOff + 4)
  have hPc01 : (base + BitVec.ofNat 64 cmpOff) + 4#64 = pc1 := by
    dsimp only [pc1]; rw [BitVec.add_assoc]; apply congrArg (base + ·)
    change BitVec.ofNat 64 cmpOff + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  have hTgtEq : pc1 + 16#64 = base + BitVec.ofNat 64 (cmpOff + 20) := by
    dsimp only [pc1]; rw [BitVec.add_assoc]; apply congrArg (base + ·)
    change BitVec.ofNat 64 (cmpOff + 4) + BitVec.ofNat 64 16 = _; rw [← BitVec.ofNat_add]
  let mcfg : MachCFG _root_.Arm64.Instr :=
    { blocks := [{ addr := pc1 + 4#64, insns := [], staticPcs := [] },
                 { addr := pc1 + 16#64, insns := [], staticPcs := [] }],
      entry := 0 }
  let entryLocs : BlockId → LocMap Arm64Loc := fun _ => []
  let opsBr : List Op :=
    if isLs then [.pure .boolNot [2], .pure .boolAnd [2, 0], .pure .boolNot [0]] else []
  let termBr : Term := if isLs then .condBr 0 1 [] 0 [] else .condBr 1 1 [] 0 []
  have hChk1 : checkArm64Term midCc mcfg entryLocs (fun _ => 0) (fun _ => startupMidSaved)
      (fun _ => .inReg) pc1 insnBr st1 opsBr termBr = true := by
    cases isLs <;>
    · simp only [insnBr, opsBr, termBr, Bool.false_eq_true, ↓reduceIte]
      dsimp only [checkArm64Term, checkBranchTarget, mcfg, st1, entryLocs,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [beq_self_eq_true, beq_self_eq_true, arm64SavedMapEq_mid_refl]
      decide +kernel
  have hSim1 := checkArm64Term_sound .erased ctxEff midCc mcfg entryLocs (fun _ => 0)
    (fun _ => startupMidSaved) (fun _ => .inReg) 0 pc1 insnBr st1 opsBr termBr hChk1
  let env0 : List Val := [.int .w64 rb.x20, .int .w64 rb.x19]
  let jump : BlockId → List Val → SepProp := fun b _ => if b == 1 then emp else ⌜False⌝
  let k0 : List Val → SepProp := fun env1 =>
    wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out) opsBr env1
      (fun env2 => wpTerm arm64V4Arch .erased envCtx 0 jump (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        termBr env2)
  have hWp0 : emp ⊢ wpOps arm64V4Arch .erased envCtx cfg0 fs0.ab (fun out _ => onExit out)
      opsCmp env0 k0 := by
    dsimp only [opsCmp, env0]
    cases isLs
    · dsimp only [k0, opsBr, termBr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      have hT : rb.x20.ule rb.x19 = true := by
        rw [hEq]; exact BitVec.ule_iff_le.mpr (BitVec.le_refl _)
      rw [hT]
      exact Entails.refl emp
    · dsimp only [k0, opsBr, termBr]
      simp only [↓reduceIte]
      wp_erased_steps
      rw [hEq]
      simp [jump]
      exact Entails.refl emp
  have hEntryRel := entryRel_mid_intro hRb0 hTp0 hSp0
  refine Entails.trans (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp)
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono (l1Ctx_of_pers ctxEff)
    (sepConj_mono hEntryRel (sepConj_mono hWp0 (Entails.refl emp)))) ?_
  refine v4_step_wpAtEff hModeEff hCode0 hSim0 fun s1 env1 tr1 => ?_
  rw [hPc01]
  have hStep1 := hSim1 envCtx cfg0 fs0 (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
    (fun out _ => onExit out) jump (fun pc' => finalPost pc' ∗ tpidrOwn .discarded tp) env1 tr1 s1
    (fun blkId args tgtMb tr2 s2 hMem hBlk => by
      cases blkId with
      | zero =>
        change (_ ∗ _ ∗ ⌜False⌝) ⊢ _
        refine Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
      | succ n =>
        cases n with
        | zero =>
          change some ({ addr := pc1 + 16#64, insns := [], staticPcs := [] } :
            MachBlock _root_.Arm64.Instr) = some tgtMb at hBlk
          injection hBlk with hBlk; subst hBlk
          refine Entails.trans ?_ wpAtEff_refl
          dsimp only [jump, L1StepRel, finalPost, entryLocs]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [] args.reverse s2 ∧
                s2.sp = rb.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
              (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0) ∗
              emp ∗ PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s2 ∗
              retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s2) ∗ emp) ⊢ _
          refine Entails.trans
            (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [] args.reverse s2 ∧
                  s2.sp = rb.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
              PreservedMap.interp arm64L0Machine (fs0.withSpOffset 0) startupMidSaved s2 ∗
              regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0 ∗
              (emp ∗ retAddrRes arm64L0Machine midCc (fs0.withSpOffset 0) .inReg s2 ∗ emp))
            (by sep_perm) ?_
          refine pure_sepConj_elim_left fun ⟨_, hSp2, hTp2⟩ => ?_
          have hSp2' : s2.sp = rb0.sp - 32#64 := by rw [hSp2, hMid.1]; simp [intToBv64]
          have hPresEx := presInterp_mid_extract (fs := fs0.withSpOffset 0) (s := s2) hMid hSp2'
            (fun l => by dsimp only [fs0, FrameState.withSpOffset]; rw [← hRb0]; exact (Arm64Loc.readMachineRegs_ofState s0 l).symm)
          rw [hTp2]
          refine Entails.trans (sepConj_mono_left _ hPresEx) (pure_sepConj_elim_left fun hMid' => ?_)
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
          refine Entails.trans (Q := regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded tp)
            (by sep_perm) ?_
          refine sepConj_mono_left _ (pure_sepConj_intro_left hTgtEq ?_)
          refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s2))
          exact pure_sepConj_intro_left hMid' (Entails.refl _)
        | succ m =>
          cases isLs <;> simp [termBr, termTargets] at hMem)
    (fun pc' => by
      dsimp only [L1ExitRel, L1RetRel, L1TailRel]
      refine sepOr_elim ?_ ?_ <;>
      · refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun _ => ?_
        change (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ _
        exact Entails.trans (by sep_perm : (_ ∗ _ ∗ _ ∗ ⌜False⌝) ⊢ (⌜False⌝ ∗ _))
          (pure_sepConj_elim_left False.elim))
  have hPrep1 : l1Ctx arm64L0Machine .erased ctxEff ⊢
      l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc1 insnBr := by
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff) ?_
    exact Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm)
  refine Entails.trans (sepConj_mono_left _ hPrep1) ?_
  refine Entails.trans (by dsimp only [k0, cfg0, fs0, wpOps]; sep_perm) hStep1

/-- V4 lowering of the shared 2-instruction epilogue (`ldp x19, x20, [sp, #0x10];
    ldp x29, x30, [sp], #0x20`) and 32-byte frame reclamation, restoring `CalleeSavedPreserved rb0 rb'`,
    `rb'.x30 = rb0.x30`, and `StackBelow rb0.sp cap`. -/
theorem startup_ldp_epilog_reaches_v4 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (ldpOff : Nat)
    (rb0 rb : MachineRegs) (cap : Nat)
    (hMid : StartupSavedMid rb0 rb)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp32 : 32 ≤ rb0.sp.toNat) (hcap : 32 ≤ cap)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hOffAl : ldpOff % 4 = 0 := by decide)
    (hOffBnd : ldpOff + 8 ≤ atom.bytes.length := by decide)
    (hNone0 : relocSiteAt atom.relocs ldpOff = none := by decide)
    (hNone4 : relocSiteAt atom.relocs (ldpOff + 4) = none := by decide)
    (hDec0 : _root_.Arm64.decode (word32OfBytesLE atom.bytes ldpOff) =
      some (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)) := by decide)
    (hDec4 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (ldpOff + 4)) =
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)) := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 ldpOff)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        StartupSpillSlots rb0)
      (fun pc' =>
        ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 (ldpOff + 8)⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x30 = rb0.x30⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap) := by
  let base := pl.atomAddr atom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + BitVec.ofNat 64 (ldpOff + 8)⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x30 = rb0.x30⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp cap
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded atom pl
  haveI : SepPersistent ctxEff := by dsimp only [ctxEff]; infer_instance
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  let insn0 : _root_.Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
  let insn1 : _root_.Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
  have hCode0 : ctxEff ⊢ arm64DecodedAt (base + BitVec.ofNat 64 ldpOff) insn0 :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := ldpOff) (insn := insn0)
        hOffAl (by omega) hNone0 hAlignAtom hDec0 (by intro h; dsimp only [insn0] at h; cases h))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + BitVec.ofNat 64 (ldpOff + 4)) insn1 :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := atom) (pl := pl) (off := ldpOff + 4) (insn := insn1)
        (by omega) (by omega) hNone4 hAlignAtom hDec4 (by intro h; dsimp only [insn1] at h; cases h))
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb0.sp, spOffset := -32, retAddr := rb0.x30,
      savedPreserved := epilogSavedVal rb0 rb, ab := fun _ => 0#64 }
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let st0 : Arm64StepState :=
    { locMap := [], spOffset := -32, savedMap := startupSavedX19X20,
      retState := .spilled (-24) .w64, spills := [] }
  let st1 : Arm64StepState :=
    { locMap := [], spOffset := -32, savedMap := startupSavedX29,
      retState := .spilled (-24) .w64, spills := [] }
  let st2 : Arm64StepState :=
    { locMap := [], spOffset := 0, savedMap := startupSavedInReg,
      retState := .inReg, spills := [] }
  have hChk0 : checkArm64EpilogueLdpReload cc0_0 insn0 st0 = some (-16, st1) := rfl
  have hChk1 : checkArm64EpilogueLdpReload cc0_0 insn1 st1 = some (-32, st2) := rfl
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp ∗ StartupSpillSlots rb0) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st0.spOffset }
        st0.locMap st0.savedMap st0.retState [] [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) =
        (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hSpEq : s0.sp = rb0.sp + intToBv64 (-32) := by
      rw [hSp0, hMid.1]; unfold intToBv64; bv_omega
    have hSpills := presInterp_x19x20_intro (fs := { fs0 with spOffset := st0.spOffset }) (s := s0)
      (rb0 := rb0) (rb := rb) rfl rfl hRb0 rfl
    refine pure_sepConj_intro_left ⟨(fun _ _ h => by cases h), hSpEq, hTp0⟩ ?_
    refine Entails.trans
      (Q := (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ StartupSpillSlots rb0)
      (by sep_perm) ?_
    rw [hStOwn]
    refine Entails.trans (sepConj_mono_right _ hSpills) ?_
    change (arm64L0Machine.stateOwn s0 ∗
        (PreservedMap.interp arm64L0Machine { fs0 with spOffset := st0.spOffset } st0.savedMap s0 ∗
         retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st0.spOffset } st0.retState s0)) ⊢
      (arm64L0Machine.stateOwn s0 ∗ emp ∗
        PreservedMap.interp arm64L0Machine { fs0 with spOffset := st0.spOffset } st0.savedMap s0 ∗
        retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st0.spOffset } st0.retState s0)
    sep_perm
  have hSpAl0 : (s0.sp &&& 0xf#64) == 0#64 := by
    rw [hSp0, hMid.1]; exact sp_and_0xf_zero (sp_sub32_mod16_local hsp0)
  refine Entails.trans
    (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp ∗ StartupSpillSlots rb0) ∗
      StackBelow (rb0.sp - 32#64) (cap - 32))
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono (l1Ctx_of_pers ctxEff)
    (sepConj_mono hEntryRel (Entails.refl _))) ?_
  refine v4_step_epilogue_ldp hModeEff hCode0 hChk0 hSpAl0 (epilogSavedVal_ty rb0 rb)
    fun s1 tr1 bs2 bs3 hLen2 hLen3 => ?_
  have hPc01 : (base + BitVec.ofNat 64 ldpOff) + 4#64 = base + BitVec.ofNat 64 (ldpOff + 4) := by
    rw [BitVec.add_assoc]; apply congrArg (base + ·)
    change BitVec.ofNat 64 ldpOff + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  rw [hPc01]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ stepRel_extract_sp)) ?_
  refine Entails.trans (Q := ⌜s1.sp = rb0.sp + intToBv64 (-32)⌝ ∗
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st1.spOffset }
          st1.locMap st1.savedMap st1.retState [] tr1 s1 ∗
        (ptsTo (rb0.sp + intToBv64 (-16)) .full bs2 ∗
         ptsTo (rb0.sp + intToBv64 ((-16) + 8)) .full bs3 ∗
         StackBelow (rb0.sp - 32#64) (cap - 32))))
    (by sep_perm) (pure_sepConj_elim_left fun hS1Sp => ?_)
  have hSpAl1 : (s1.sp &&& 0xf#64) == 0#64 := by
    have hEq : s1.sp = rb0.sp - 32#64 := by rw [hS1Sp]; unfold intToBv64; bv_omega
    rw [hEq]; exact sp_and_0xf_zero (sp_sub32_mod16_local hsp0)
  refine v4_step_epilogue_ldp hModeEff hCode1 hChk1 hSpAl1 (epilogSavedVal_ty rb0 rb)
    fun s2 tr2 bs0 bs1 hLen0 hLen1 => ?_
  have hPc12 : (base + BitVec.ofNat 64 (ldpOff + 4)) + 4#64 = base + BitVec.ofNat 64 (ldpOff + 8) := by
    rw [BitVec.add_assoc]; apply congrArg (base + ·)
    change BitVec.ofNat 64 (ldpOff + 4) + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  rw [hPc12]
  dsimp only [L1StepRel]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  have hM24 : (-32 : Int) + 8 = -24 := rfl
  have hM8 : (-16 : Int) + 8 = -8 := rfl
  rw [hM24, hM8]
  change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [] [] s2 ∧
        s2.sp = rb0.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine { fs0 with spOffset := 0 } startupSavedInReg s2 ∗
      retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := 0 } .inReg s2) ∗
    ptsTo (rb0.sp + intToBv64 (-32)) .full bs0 ∗
    ptsTo (rb0.sp + intToBv64 (-24)) .full bs1 ∗
    ptsTo (rb0.sp + intToBv64 (-16)) .full bs2 ∗
    ptsTo (rb0.sp + intToBv64 (-8)) .full bs3 ∗
    StackBelow (rb0.sp - 32#64) (cap - 32)) ⊢ _
  refine Entails.trans
    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc [] [] s2 ∧
          s2.sp = rb0.sp + intToBv64 0 ∧ s2.tpidrEl0 = tp⌝ ∗
      PreservedMap.interp arm64L0Machine { fs0 with spOffset := 0 } startupSavedInReg s2 ∗
      retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := 0 } .inReg s2 ∗
      (StackBelow (rb0.sp - 32#64) (cap - 32) ∗
        ptsTo (rb0.sp + intToBv64 (-32)) .full bs0 ∗
        ptsTo (rb0.sp + intToBv64 (-24)) .full bs1 ∗
        ptsTo (rb0.sp + intToBv64 (-16)) .full bs2 ∗
        ptsTo (rb0.sp + intToBv64 (-8)) .full bs3) ∗
      regsOwn (MachineRegs.ofState s2) ∗ tpidrOwn .discarded s2.tpidrEl0 ∗ emp)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨_, hSp2, hTp2⟩ => ?_
  have hSp2' : s2.sp = rb0.sp := by rw [hSp2]; simp [intToBv64]
  have hPresEx := presInterp_allInReg_extract (fs := { fs0 with spOffset := 0 }) (s := s2)
    hMid hSp2' rfl
  have hRetEx : retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := 0 } .inReg s2 ⊢
      ⌜(MachineRegs.ofState s2).x30 = rb0.x30⌝ := by
    unfold retAddrRes
    simp only [cc0_0, aapcs64CallConv, mkArm64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
    refine pure_elim fun h => ?_
    change Val.int .w64 (MachineRegs.ofState s2).x30 = Val.int .w64 rb0.x30 at h
    exact pure_intro (by injection h)
  have hFree := four_full_slots_to_stackBelow hLen0 hLen1 hLen2 hLen3 hsp32 hcap
  rw [hTp2]
  refine Entails.trans (sepConj_mono hPresEx (sepConj_mono hRetEx (sepConj_mono hFree (Entails.refl _)))) ?_
  refine pure_sepConj_elim_left fun hCs => pure_sepConj_elim_left fun hX30 => ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd arm64L0Machine)
  refine Entails.trans ?_ wpAtEff_refl
  dsimp only [finalPost]
  refine Entails.trans
    (Q := (regsOwn (MachineRegs.ofState s2) ∗ StackBelow rb0.sp cap) ∗ tpidrOwn .discarded tp)
    (by sep_perm) ?_
  refine sepConj_mono_left _ (pure_sepConj_intro_left rfl ?_)
  refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s2))
  exact pure_sepConj_intro_left ⟨hCs, hX30⟩ (Entails.refl _)

end -- public section

end VerifiedLibraries.MuslRust.V4
