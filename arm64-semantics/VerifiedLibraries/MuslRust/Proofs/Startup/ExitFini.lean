/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit
import VerifiedLibraries.MuslRust.Proofs.V4.StartupExitV4

/-!
# MuslRust `__libc_exit_fini` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.ExitFini`)

Verifies GCC-compiled `libc_exit_finiAtom` (`libc_exit_fini` / `__libc_exit_fini`) for a
1-entry `.fini_array` (`finiArrStart .. finiArrStart + 8#64`) via ProofLib V4 segment lowering
(`StartupExitV4`):
1. Loads frozen GOT slots for `__fini_array_end` (`finiArrStart + 8#64`) and
   `__fini_array_start` (`finiArrStart`).
2. Unrolls the 1 backward destructor call (`ldr x0, [x19, #-8]!; blr x0`) at `fnFini0`,
   transitioning polymorphic `QFini0 → QFini1` framed outside `tpidrOwn`.
3. Restores `x19, x20, x29, x30, sp` and tail-calls `_fini` (`crtFiniCtx`, `initFiniNoopSpec`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

/-- Persistent code, GOT, and read-only `.fini_array` table context for `libc_exit_finiAtom`. -/
@[expose] def libcExitFiniRustCtx (pl : LinkPlacement) (finiArrStart fnFini0 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  ptsToU64 finiArrStart .discarded fnFini0

instance instSepPersistentLibcExitFiniRustCtx (pl : LinkPlacement)
    (finiArrStart fnFini0 : BitVec 64) :
    SepPersistent (libcExitFiniRustCtx pl finiArrStart fnFini0) := by
  unfold libcExitFiniRustCtx
  infer_instance

/-- AAPCS64 contract for `__libc_exit_fini`: allocates a 32-byte frame, runs the single
    `.fini_array` destructor (`sFini` bytes of stack), restores the frame, and tail-calls `_fini`
    (`16 ≤ 32 + sFini`), transitioning `QFini0` to `QFini1`. -/
@[expose] def libcExitFiniRustSpec (sFini : Nat) (QFini0 QFini1 : SepProp) : AbiSpec where
  stackNeed := 32 + sFini
  pre := fun _ => QFini0
  post := fun _ _ => QFini1

#derive_abi_frames libcExitFiniRustSpec

private theorem fini_end_not_le_start {base : BitVec 64}
    (hbound : base.toNat + 8 < 2 ^ 64) :
    ¬ (base + 8#64 ≤ base) := by
  intro hle
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have h1 : (base + 8#64).toNat = base.toNat + 8 := by
    rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt hbound]
  have hle_nat : (base + 8#64).toNat ≤ base.toNat := BitVec.le_def.mp hle
  omega

private theorem libc_exit_fini_adrp1_ok :
    checkMuslAtomSingleAdrpGot libc_exit_finiAtom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__fini_array_end" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__fini_array_start" true }],
        blocks := [] }
      0x0c
      { locMap := [(.x 29, 0)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
              retState := .spilled (-24) .w64, spills := [] },
            [.pure (.symAddr 13 0) []]) := rfl

private theorem libc_exit_fini_adrp2_ok :
    checkMuslAtomSingleAdrpGot libc_exit_finiAtom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__fini_array_end" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__fini_array_start" true }],
        blocks := [] }
      0x10
      { locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 1), (.x 29, 2)], spOffset := -32,
              savedMap := startupSavedX19X20, retState := .spilled (-24) .w64, spills := [] },
            []) := rfl

private theorem libc_exit_fini_ldr1_ok :
    checkMuslAtomSingleGotLdr libc_exit_finiAtom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__fini_array_end" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__fini_array_start" true }],
        blocks := [] }
      0x14
      { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.cmp .eq .w64) [2, 0], .assert 0, .pure (.symAddr 10 0) [],
       .pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []]) := rfl

private theorem libc_exit_fini_ldr2_ok :
    checkMuslAtomSingleGotLdr libc_exit_finiAtom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__fini_array_end" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__fini_array_start" true }],
        blocks := [] }
      0x18
      { locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            []) := rfl

private theorem libc_exit_fini_setup_v4 {onExit : ProcessOutcome → Prop}
    {ctx QFini0 : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {finiArrStart : BitVec 64} {sFini : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode_self : ctx ⊢ CodeAtomLoaded libc_exit_finiAtom pl)
    (hgot_end : ctx ⊢ GotSlotFrozen pl (.sym "__fini_array_end" true))
    (hgot_start : ctx ⊢ GotSlotFrozen pl (.sym "__fini_array_start" true))
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcont : 32 ≤ rb.sp.toNat → ∀ rb2 : MachineRegs,
      StartupSavedMid rb rb2 → rb2.x19 = finiArrStart + 8#64 → rb2.x20 = finiArrStart →
      Reaches onExit (pl.atomAddr libc_exit_finiAtom.id + 0x1c#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
          QFini0 ∗ StartupSpillSlots rb)
        post) :
    Reaches onExit (pl.atomAddr libc_exit_finiAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + sFini) ∗ QFini0)
      post := by
  have hctx_got : ctx ⊢ ctx ∗ (CodeAtomLoaded libc_exit_finiAtom pl ∗
      GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
      GotSlotFrozen pl (.sym "__fini_array_start" true)) := by
    have h1 : ctx ⊢ CodeAtomLoaded libc_exit_finiAtom pl ∗
        (GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
         GotSlotFrozen pl (.sym "__fini_array_start" true)) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono hcode_self
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hgot_end hgot_start)))
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx h1)
  have hProlog := startup_prolog5_reaches_v4 (onExit := onExit) libc_exit_finiAtom pl
    (.sym "__fini_array_end" true) (.sym "__fini_array_start" true)
    rb (32 + sFini) hsp (by omega)
    (hAdrp1 := libc_exit_fini_adrp1_ok) (hAdrp2 := libc_exit_fini_adrp2_ok)
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded libc_exit_finiAtom pl ∗
        GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
        GotSlotFrozen pl (.sym "__fini_array_start" true)) ∗
        regsOwn rb ∗ StackBelow rb.sp (32 + sFini)) ∗ (ctx ∗ QFini0))
    (by refine Entails.trans (sepConj_mono_left _ hctx_got) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hProlog) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_exit_finiAtom.id + 0x14#64 ∧ 32 ≤ rb.sp.toNat⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜StartupSavedMid rb rb1 ∧
         rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_end" true)) ∧
         rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_start" true))⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
        StartupSpillSlots rb) ∗ (ctx ∗ QFini0)))
    (by sep_perm) (Reaches.pure_left fun ⟨hPc1, hSp32⟩ => ?_)
  subst hPc1
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb1 ∧
        rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_end" true)) ∧
        rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_start" true))⌝ ∗
      (((CodeAtomLoaded libc_exit_finiAtom pl ∗
          GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
          GotSlotFrozen pl (.sym "__fini_array_start" true)) ∗ regsOwn rb1) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini0 ∗ StartupSpillSlots rb)))
    (by
      refine Entails.trans
        (Q := ⌜StartupSavedMid rb rb1 ∧
            rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_end" true)) ∧
            rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__fini_array_start" true))⌝ ∗
          (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
            QFini0 ∗ StartupSpillSlots rb))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hctx_got) ?_)
      sep_perm)
    (Reaches.pure_left fun ⟨hMid1, hX19_1, hX20_1⟩ => ?_)
  have hGotLdr := startup_got_pair_ldr_reaches_v4 (onExit := onExit) libc_exit_finiAtom pl
    (.sym "__fini_array_end" true) (.sym "__fini_array_start" true) 0x14
    rb rb1 hMid1 hX19_1 hX20_1
    (hLdr1 := libc_exit_fini_ldr1_ok) (hLdr2 := libc_exit_fini_ldr2_ok)
  refine Reaches.bind (Reaches.frame _ hGotLdr) fun pc2 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc2 = pl.atomAddr libc_exit_finiAtom.id + 0x1c#64⌝ ∗
      ((∃ₛ rb2 : MachineRegs,
        ⌜StartupSavedMid rb rb2 ∧
         rb2.x19 = pl.targetBase (.sym "__fini_array_end" true) ∧
         rb2.x20 = pl.targetBase (.sym "__fini_array_start" true)⌝ ∗
        regsOwn rb2) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini0 ∗ StartupSpillSlots rb)))
    (by sep_perm) (Reaches.pure_left fun hPc2 => ?_)
  subst hPc2
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb2 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb2 ∧
        rb2.x19 = pl.targetBase (.sym "__fini_array_end" true) ∧
        rb2.x20 = pl.targetBase (.sym "__fini_array_start" true)⌝ ∗
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
        QFini0 ∗ StartupSpillSlots rb))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid2, hX19_2, hX20_2⟩ => ?_)
  exact hcont hSp32 rb2 hMid2
    (by simpa [LinkPlacement.targetBase, hfini_end] using hX19_2)
    (by simpa [LinkPlacement.targetBase, hfini_start] using hX20_2)

private theorem libc_exit_fini_teardown_v4 {onExit : ProcessOutcome → Prop}
    {ctx QFini1 : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sFini : Nat} {rb rb5 : MachineRegs}
    (hcode_self : ctx ⊢ CodeAtomLoaded libc_exit_finiAtom pl)
    (hcrt_fini : ctx ⊢ crtFiniCtx pl)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hsp : rb.sp.toNat % 16 = 0) (hSp32 : 32 ≤ rb.sp.toNat)
    (hMid5 : StartupSavedMid rb rb5) (hDone : rb5.x19 = rb5.x20) :
    Reaches onExit (pl.atomAddr libc_exit_finiAtom.id + 0x1c#64)
      (ctx ∗ regsOwn rb5 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
        QFini1 ∗ StartupSpillSlots rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (32 + sFini) ∗ QFini1) := by
  have hCmpExit := startup_cmp_exit_reaches_v4 (onExit := onExit) libc_exit_finiAtom pl 0x1c true
    rb rb5 hMid5 hDone
  have hCtxCode : ctx ⊢ ctx ∗ CodeAtomLoaded libc_exit_finiAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode_self)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_exit_finiAtom pl ∗ regsOwn rb5) ∗
      (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ StartupSpillSlots rb ∗ QFini1))
    (by refine Entails.trans (sepConj_mono_left _ hCtxCode) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hCmpExit) fun pc6 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc6 = pl.atomAddr libc_exit_finiAtom.id + 0x30#64⌝ ∗
      ((∃ₛ rb6 : MachineRegs, ⌜StartupSavedMid rb rb6⌝ ∗ regsOwn rb6) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ StartupSpillSlots rb ∗ QFini1)))
    (by sep_perm) (Reaches.pure_left fun hPc6 => ?_)
  subst hPc6
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb6 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb6⌝ ∗
      ((CodeAtomLoaded libc_exit_finiAtom pl ∗ regsOwn rb6 ∗
        StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ StartupSpillSlots rb) ∗
       (ctx ∗ QFini1)))
    (by
      refine Entails.trans
        (Q := ⌜StartupSavedMid rb rb6⌝ ∗
          (ctx ∗ regsOwn rb6 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
            StartupSpillSlots rb ∗ QFini1))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hCtxCode) ?_)
      sep_perm)
    (Reaches.pure_left fun hMid6 => ?_)
  have hEpilog := startup_ldp_epilog_reaches_v4 (onExit := onExit) libc_exit_finiAtom pl 0x30
    rb rb6 (32 + sFini) hMid6 hsp hSp32 (by omega)
  refine Reaches.bind (Reaches.frame _ hEpilog) fun pc7 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc7 = pl.atomAddr libc_exit_finiAtom.id + 0x38#64⌝ ∗
      ((∃ₛ rb7 : MachineRegs, ⌜CalleeSavedPreserved rb rb7 ∧ rb7.x30 = rb.x30⌝ ∗
        regsOwn rb7 ∗ StackBelow rb.sp (32 + sFini)) ∗ (ctx ∗ QFini1)))
    (by sep_perm) (Reaches.pure_left fun hPc7 => ?_)
  subst hPc7
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb7 => ?_
  refine Reaches.mono_pre
    (P' := ⌜CalleeSavedPreserved rb rb7 ∧ rb7.x30 = rb.x30⌝ ∗
      ((ctx ∗ regsOwn rb7 ∗ StackBelow rb.sp (32 + sFini) ∗ initFiniNoopSpec.pre rb7) ∗ QFini1))
    (by dsimp only [initFiniNoopSpec]; sep_perm)
    (Reaches.pure_left fun ⟨hCs7, hX30_7⟩ => ?_)
  have hFiniOk : AbiCallOk onExit (pl.targetBase (.sym "_fini" true)) ctx initFiniNoopSpec := by
    simpa [LinkPlacement.targetBase] using (fini_sym_ok (onExit := onExit) hfini hfall_fini).mono_ctx hcrt_fini
  have hTail := v4_tail_jump26_step (atom := libc_exit_finiAtom) (pl := pl) (off := 0x38)
    (r := { offset := 0x38, kind := .jump26, target := .sym "_fini" true, addend := 0 })
    (rb := rb7) (cap := 32 + sFini) (spec := initFiniNoopSpec)
    hcode_self (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa [LinkPlacement.isUndefWeakTarget] using hndef_fini) hven_fini (by decide)
    (by rw [hCs7.sp_eq]; exact hsp) (by dsimp only [initFiniNoopSpec]; omega) hFiniOk
  rw [hCs7.sp_eq] at hTail
  refine Reaches.mono_post (fun pc8 => ?_) (Reaches.frame QFini1 hTail)
  rw [hX30_7]
  dsimp only [initFiniNoopSpec]
  refine Entails.trans
    (Q := ⌜pc8 = rb.x30⌝ ∗ ((∃ₛ rb8 : MachineRegs,
      ⌜CalleeSavedPreserved rb7 rb8⌝ ∗ regsOwn rb8 ∗ StackBelow rb.sp (32 + sFini) ∗ emp) ∗ QFini1))
    (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun rb8 => ?_
  refine Entails.trans
    (Q := ⌜CalleeSavedPreserved rb7 rb8⌝ ∗ (regsOwn rb8 ∗ StackBelow rb.sp (32 + sFini) ∗ QFini1))
    (by sep_perm) (pure_sepConj_elim_left fun hCs8 => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb8)
  exact pure_sepConj_intro_left (hCs7.trans hCs8) (Entails.refl _)

/-- `libc_exit_finiAtom` runs the 1-entry `.fini_array` (`fnFini0`) and tail-calls `_fini`,
    transitioning `QFini0 → QFini1`. -/
theorem libc_exit_fini_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.atomAddr libc_exit_finiAtom.id)
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcExitFiniRustSpec]
  have hcode_self : ctx ⊢ CodeAtomLoaded libc_exit_finiAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hcrt_fini : ctx ⊢ crtFiniCtx pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hgot_end : ctx ⊢ GotSlotFrozen pl (.sym "__fini_array_end" true) :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hgot_start : ctx ⊢ GotSlotFrozen pl (.sym "__fini_array_start" true) :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
  have hslot0 : ctx ⊢ ptsToU64 finiArrStart .discarded fnFini0 :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))))
  refine libc_exit_fini_setup_v4 hcode_self hgot_end hgot_start hfini_start hfini_end hsp
    fun hSp32 rb2 hMid2 hX19_2 hX20_2 => ?_
  have hGt : ¬ (rb2.x19 ≤ rb2.x20) := by
    rw [hX19_2, hX20_2]; exact fini_end_not_le_start hfini_bound
  have hStep := libc_exit_fini_loop_step_reaches_v4 (onExit := onExit) pl rb rb2 fnFini0 hMid2 hGt
  have hSub8 : rb2.x19 - 8#64 = finiArrStart := by rw [hX19_2]; bv_omega
  have hCtxStep : ctx ⊢ ctx ∗ (CodeAtomLoaded libc_exit_finiAtom pl ∗
      ptsToU64 (rb2.x19 - 8#64) .discarded fnFini0) := by
    rw [hSub8]
    exact Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono hcode_self hslot0)))
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded libc_exit_finiAtom pl ∗
        ptsToU64 (rb2.x19 - 8#64) .discarded fnFini0) ∗ regsOwn rb2) ∗
      (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini0 ∗ StartupSpillSlots rb))
    (by refine Entails.trans (sepConj_mono_left _ hCtxStep) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hStep) fun pc3 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc3 = pl.atomAddr libc_exit_finiAtom.id + 0x28#64⌝ ∗
      ((∃ₛ rb3 : MachineRegs,
        ⌜StartupSavedMid rb rb3 ∧ rb3.x0 = fnFini0 ∧
         rb3.x19 = rb2.x19 - 8#64 ∧ rb3.x20 = rb2.x20⌝ ∗
        regsOwn rb3) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini0 ∗ StartupSpillSlots rb)))
    (by sep_perm) (Reaches.pure_left fun hPc3 => ?_)
  subst hPc3
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb3 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb3 ∧ rb3.x0 = fnFini0 ∧
        rb3.x19 = rb2.x19 - 8#64 ∧ rb3.x20 = rb2.x20⌝ ∗
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
        QFini0 ∗ StartupSpillSlots rb))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid3, hX0_3, hX19_3, hX20_3⟩ => ?_)
  rw [← hMid3.1]
  refine v4_blr_step (atom := libc_exit_finiAtom) (off := 0x28) (rn := .gpr 0#5)
    hx30_0 hcode_self (by omega) hpre0 hpost0 hfn0 (by decide) (by decide) (by decide)
    (by decide) (by decide) hX0_3 (hMid3.sp_mod16 hsp) fun rb4 hCs4 => ?_
  have hMid4 := hMid3.trans_cs hCs4
  rw [hMid4.1]
  have hBack := startup_back_branch_reaches_v4 (onExit := onExit) libc_exit_finiAtom pl 0x2c rb rb4 hMid4
  have hCtxCode : ctx ⊢ ctx ∗ CodeAtomLoaded libc_exit_finiAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode_self)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_exit_finiAtom pl ∗ regsOwn rb4) ∗
      (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini1 ∗ StartupSpillSlots rb))
    (by refine Entails.trans (sepConj_mono_left _ hCtxCode) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hBack) fun pc4 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc4 = pl.atomAddr libc_exit_finiAtom.id + 0x1c#64⌝ ∗
      ((∃ₛ rb5 : MachineRegs,
        ⌜StartupSavedMid rb rb5 ∧ rb5.x19 = rb4.x19 ∧ rb5.x20 = rb4.x20⌝ ∗
        regsOwn rb5) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗ QFini1 ∗ StartupSpillSlots rb)))
    (by sep_perm) (Reaches.pure_left fun hPc4 => ?_)
  subst hPc4
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb5 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb5 ∧ rb5.x19 = rb4.x19 ∧ rb5.x20 = rb4.x20⌝ ∗
      (ctx ∗ regsOwn rb5 ∗ StackBelow (rb.sp - 32#64) (32 + sFini - 32) ∗
        QFini1 ∗ StartupSpillSlots rb))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid5, hX19_5, hX20_5⟩ => ?_)
  have hDone : rb5.x19 = rb5.x20 := by
    rw [hX19_5, hX20_5, hCs4.x19_eq, hCs4.x20_eq, hX19_3, hX20_3, hSub8, hX20_2]
  exact libc_exit_fini_teardown_v4 hcode_self hcrt_fini hfini hfall_fini hndef_fini hven_fini
    hsp hSp32 hMid5 hDone

@[fn_spec "__libc_exit_fini"]
theorem libc_exit_fini_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hsym : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.symAddr "__libc_exit_fini")
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  rw [hsym]
  exact libc_exit_fini_atom_ok hctx hfini hfall_fini hndef_fini hven_fini
    hfini_start hfini_end hfini_bound hs0 hx30_0 hfn0 hpre0 hpost0

@[fn_spec "libc_exit_fini"]
theorem libc_exit_fini_alias_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {finiArrStart fnFini0 : BitVec 64}
    {sFini : Nat}
    {specFini0 : AbiSpec}
    {QFini0 QFini1 RFini0 : SepProp}
    (hsym : pl.symAddr "libc_exit_fini" = pl.atomAddr libc_exit_finiAtom.id)
    (hctx : ctx ⊢ libcExitFiniRustCtx pl finiArrStart fnFini0)
    (hfini : pl.symAddr "_fini" = pl.atomAddr finiAtom.id)
    (hfall_fini : pl.atomAddr crtn_fini_s4Atom.id = pl.atomAddr finiAtom.id + 8#64)
    (hndef_fini : pl.undefWeak "_fini" = false)
    (hven_fini : pl.veneerAt libc_exit_finiAtom.id 0x38 = none)
    (hfini_start : pl.symAddr "__fini_array_start" = finiArrStart)
    (hfini_end : pl.symAddr "__fini_array_end" = finiArrStart + 8#64)
    (hfini_bound : finiArrStart.toNat + 8 < 2 ^ 64)
    (hs0 : specFini0.stackNeed ≤ sFini)
    (hx30_0 : specFini0.FrameX30)
    (hfn0 : AbiCallOk onExit fnFini0 ctx specFini0)
    (hpre0 : ∀ rb, QFini0 ⊢ specFini0.pre rb ∗ RFini0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (specFini0.post rb rb' ∗ RFini0) ⊢ QFini1) :
    AbiCallOk onExit (pl.symAddr "libc_exit_fini")
      ctx (libcExitFiniRustSpec sFini QFini0 QFini1) := by
  rw [hsym]
  exact libc_exit_fini_atom_ok hctx hfini hfall_fini hndef_fini hven_fini
    hfini_start hfini_end hfini_bound hs0 hx30_0 hfn0 hpre0 hpost0

end VerifiedLibraries.MuslRust

end
