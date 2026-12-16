/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.ExitV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Effects.Hoare
import ProofLib.IPM
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for `exit` (`exit_exitAtom`)

Kernel-verified (`decide +kernel`) L0 → L1 (`checkArm64Atom`) and L1 → L2 (`checkRaise`)
lowering certificates for `exit_exitAtom` (`exit`, 9 insns, 32-byte frame + 4 `.call26` calls
ending in noreturn `bl _Exit`), exporting `exit_exit_l2`, `exit_exit_lower_l2` (symbolic `sFini`
stack bound), plus the V4 split-stage lowering lemmas `exit_exit_prologue_reaches_v4`
(`+0x00..+0x0c`) and `exit_exit_mov_w0_w19_reaches_v4` (`+0x1c`) so `exit_reaches` supports
unrestricted `QFini0 : SepProp` without `SepNoTpidrOwn QFini0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Helpers -/

private def exitSavedInReg : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def exitSavedSpilled : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled (-16) .w64), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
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

private theorem l1Ctx_dup_extract_local {ctx P : SepProp}
    (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased ctx ⊢ (l1Ctx arm64L0Machine .erased ctx ∗ P) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ P) :=
    Entails.trans (Entails.of_eq (pers_dup (□ ctx)))
      (sepConj_mono (Entails.refl _) (Entails.trans (pers_elim ctx) h))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ P) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ P)
  sep_perm

private theorem mk_initial_state (rb : MachineRegs) (tp : BitVec 64) :
    ∃ s0 : _root_.Arm64.State,
      MachineRegs.ofState s0 = rb ∧ s0.tpidrEl0 = tp ∧ s0.sp = rb.sp := by
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  exact ⟨s0, arm64ApplyRegs_ofState rb _, arm64ApplyRegs_tpidr rb _, by
    have h := arm64ApplyRegs_ofState rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
    exact congrArg MachineRegs.sp h⟩

/-! ## 3. `exit` (`exit_exitAtom`): Cert 1 + Cert 2 Lowering & Split-Stage V4 Helpers -/

private def exitExitCalleeStack (sFini : Nat) (d : Arm64AtomCalleeDesc) : Nat :=
  if d.sym == 1 then 32 + sFini else d.stackNeed

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `exit_exitAtom` (`exit`)
    with symbolic `.fini_array` destructor stack bound `sFini`. -/
theorem exit_exit_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (sFini : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded exit_exitAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded exit_exitAtom pl)
    (hNdefFuncs : pl.undefWeak "__funcs_on_exit" = false)
    (hFuncs : ∀ spec, envCtx.calls 0 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__funcs_on_exit")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hNdefFini : pl.undefWeak "__libc_exit_fini" = false)
    (hFini : ∀ spec, envCtx.calls 1 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_exit_fini")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 (32 + sFini) .sysv) spec))
    (hNdefStdio : pl.undefWeak "__stdio_exit" = false)
    (hStdio : ∀ spec, envCtx.calls 2 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__stdio_exit")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 48 .sysv) spec))
    (hUnderExit : ∀ spec, envCtx.calls 3 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_Exit")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr exit_exitAtom.id) ctx envCtx cc1_0
      (32 + Nat.max (32 + sFini) 48) .sysv exit_exit_l2 := by
  have hLower1With := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit exit_exitAtom pl ctx
    muslCcTable cc1_0 exit_exit_hints exit_exit_l1 envCtx
    (Nat.max (32 + sFini) 48) (exitExitCalleeStack sFini)
    rfl (fun _ h => h) hCode hVen exit_exit_cert1
    (by
      intro d hd
      simp only [exit_exit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · change 0 ≤ Nat.max (32 + sFini) 48; exact Nat.zero_le _
      · change 32 + sFini ≤ Nat.max (32 + sFini) 48; exact Nat.le_max_left _ _
      · change 48 ≤ Nat.max (32 + sFini) 48; exact Nat.le_max_right _ _
      · change 0 ≤ Nat.max (32 + sFini) 48; exact Nat.zero_le _)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [exit_exit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        change callConvToCallSig? cc0_0 0 .sysv = some sig at hsig
        rw [callConvToCallSig?_cc0_0] at hsig; injection hsig with hsigEq; subst hsigEq
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefFuncs,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFuncs spec hcall⟩
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        change callConvToCallSig? cc0_0 (32 + sFini) .sysv = some sig at hsig
        rw [callConvToCallSig?_cc0_0] at hsig; injection hsig with hsigEq; subst hsigEq
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefFini,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hFini spec hcall⟩
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        change callConvToCallSig? cc0_0 48 .sysv = some sig at hsig
        rw [callConvToCallSig?_cc0_0] at hsig; injection hsig with hsigEq; subst hsigEq
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hNdefStdio,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hStdio spec hcall⟩
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        change callConvToCallSig? cc1_0 0 .sysv = some sig at hsig
        rw [callConvToCallSig?_cc1_0] at hsig; injection hsig with hsigEq; subst hsigEq
        exact ⟨rfl,
          by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hUnderExit spec hcall⟩)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr exit_exitAtom.id) ctx envCtx
      cc1_0 (32 + Nat.max (32 + sFini) 48) .sysv exit_exit_l1 := hLower1With.forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      exit_exit_l2 exit_exit_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      exit_exit_l1 exit_exit_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      exit_exit_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := exit_exit_l1) rfl (Entails.refl _) hRef hLower1

/-- V4 lowering of the 4-instruction prologue of `exit_exitAtom` (`+0x00..+0x0c`:
    `stp x29, x30, [sp, #-0x20]!; mov x29, sp; str x19, [sp, #0x10]; mov w19, w0`), stopping at
    `+0x10` without touching caller-supplied `.fini_array` resources (`QFini0`), so `tpidrOwn` is
    discharged cleanly via `reaches_elim_tpidr_discarded`. -/
theorem exit_exit_prologue_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 32 ≤ cap) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap)
      (fun pc' =>
        ⌜pc' = pl.atomAddr exit_exitAtom.id + 0x10#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp - 32#64 ∧ rb1.x19 = BitVec.zeroExtend 64 (rb.x0.truncate 32)⌝ ∗
          regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (cap - 32)) := by
  let base := pl.atomAddr exit_exitAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x10#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp - 32#64 ∧ rb1.x19 = BitVec.zeroExtend 64 (rb.x0.truncate 32)⌝ ∗
      regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (cap - 32)
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  -- Carve 32 bytes from `StackBelow rb.sp cap` into 3×8-byte spill slots + 8-byte pad
  refine Entails.trans
    (Q := StackBelow rb.sp cap ∗ (effErased ∗ CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb ∗ tpidrOwn .discarded tp))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hcap)) ?_
  refine Entails.trans
    (Q := ⌜32 ≤ rb.sp.toNat⌝ ∗
      (StackBelow (rb.sp - 32#64) (cap - 32) ∗ ptsToUninit (rb.sp - 32#64) 32 ∗
        effErased ∗ CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb ∗ tpidrOwn .discarded tp))
    (by sep_perm) (pure_sepConj_elim_left fun _hSp32 => ?_)
  have hUninitSplit :
      ptsToUninit (rb.sp - 32#64) 32 ⊢
      wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-32)) 8 ∗
      wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-24)) 8 ∗
      wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 := by
    have h1 : ptsToUninit (rb.sp - 32#64) 32 =
        (ptsToUninit (rb.sp - 32#64) 8 ∗ ptsToUninit (rb.sp - 32#64 + 8#64) 24) :=
      ptsToUninit_split (rb.sp - 32#64) 8 24 (by omega)
    have h2 : ptsToUninit (rb.sp - 32#64 + 8#64) 24 =
        (ptsToUninit (rb.sp - 32#64 + 8#64) 8 ∗ ptsToUninit (rb.sp - 32#64 + 8#64 + 8#64) 16) :=
      ptsToUninit_split (rb.sp - 32#64 + 8#64) 8 16 (by omega)
    have h3 : ptsToUninit (rb.sp - 32#64 + 8#64 + 8#64) 16 =
        (ptsToUninit (rb.sp - 32#64 + 8#64 + 8#64) 8 ∗
          ptsToUninit (rb.sp - 32#64 + 8#64 + 8#64 + 8#64) 8) :=
      ptsToUninit_split (rb.sp - 32#64 + 8#64 + 8#64) 8 8 (by omega)
    rw [h1, h2, h3]
    have ha0 : rb.sp - 32#64 = rb.sp + intToBv64 (-32) := by unfold intToBv64; bv_omega
    have ha1 : rb.sp - 32#64 + 8#64 = rb.sp + intToBv64 (-24) := by unfold intToBv64; bv_omega
    have ha2 : rb.sp - 32#64 + 8#64 + 8#64 = rb.sp + intToBv64 (-16) := by unfold intToBv64; bv_omega
    rw [ha2, ha1, ha0]
    refine sepConj_mono (sepOr_intro_left _ _) (sepConj_mono (sepOr_intro_left _ _) ?_)
    exact Entails.trans (sepConj_elim_left _ _) (sepOr_intro_left _ _)
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded exit_exitAtom pl
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  let insn0 : _root_.Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-32#64))
  let insn1 : _root_.Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false
  let insn2 : _root_.Arm64.Instr := .str .X64 (.gpr 19#5) (.Offset .sp 16#64)
  let insn3 : _root_.Arm64.Instr := .logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0
  have hCode0 : ctxEff ⊢ arm64DecodedAt base insn0 := by
    refine Entails.trans (sepConj_elim_right _ _) ?_
    simpa [base] using (codeAtomLoaded_decoded (atom := exit_exitAtom) (pl := pl) (off := 0) (insn := insn0))
  have hCode1 : ctxEff ⊢ arm64DecodedAt (base + 4#64) insn1 :=
    Entails.trans (sepConj_elim_right _ _) (codeAtomLoaded_decoded (atom := exit_exitAtom) (pl := pl) (off := 4) (insn := insn1))
  have hCode2 : ctxEff ⊢ arm64DecodedAt (base + 8#64) insn2 :=
    Entails.trans (sepConj_elim_right _ _) (codeAtomLoaded_decoded (atom := exit_exitAtom) (pl := pl) (off := 8) (insn := insn2))
  have hCode3 : ctxEff ⊢ arm64DecodedAt (base + 12#64) insn3 :=
    Entails.trans (sepConj_elim_right _ _) (codeAtomLoaded_decoded (atom := exit_exitAtom) (pl := pl) (off := 12) (insn := insn3))
  let st0 : Arm64StepState :=
    { locMap := [(.x 0, 0)], spOffset := 0, savedMap := exitSavedInReg, retState := .inReg, spills := [] }
  let saved1 : List (Arm64Loc × SavedLocState) :=
    [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
     (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
     (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-32) .w64),
     (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
     (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]
  let st1 : Arm64StepState :=
    { locMap := [(.x 0, 0)], spOffset := -32, savedMap := saved1, retState := .spilled (-24) .w64, spills := [] }
  let ops1 : List Op := [.pure (.allocaAddr 0 0) []]
  let st2 : Arm64StepState :=
    { locMap := [(.x 29, 0), (.x 0, 1)], spOffset := -32, savedMap := saved1, retState := .spilled (-24) .w64, spills := [] }
  let st3 : Arm64StepState :=
    { locMap := [(.x 29, 0), (.x 0, 1)], spOffset := -32, savedMap := exitSavedSpilled, retState := .spilled (-24) .w64, spills := [] }
  let ops3 : List Op :=
    [.pure (.const .w32 0#32) [],
     .pure (.trunc .w64 .w32) [2],
     .pure (.bin .or .w32) [1, 0],
     .pure (.zext .w32 .w64) [0]]
  let st4 : Arm64StepState :=
    { locMap := [(.x 19, 0), (.x 29, 4), (.x 0, 5)], spOffset := -32, savedMap := exitSavedSpilled, retState := .spilled (-24) .w64, spills := [] }
  have hChk0 : checkArm64PrologueStpSpill cc1_0 insn0 st0 = some (-32, st1) := by rfl
  have hChk1 : checkArm64MemExtInsn cc1_0 (some (-32)) insn1 st1 ops1 = some st2 := by rfl
  have hChk2 : checkArm64PrologueStrSpill cc1_0 insn2 st2 = some (-16, st3) := by rfl
  have hChk3 : checkArm64AluInsn .erased cc1_0 insn3 st3 ops3 = some st4 := by rfl
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l,
      ab := fun _ => rb.sp + intToBv64 (-32) }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let env0 : List Val := [.int .w64 rb.x0]
  have hSpAl0 : (s0.sp &&& 0xf#64) == 0#64 := by
    rw [hSp0, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change rb.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact hsp
  have hStep0 := checkArm64PrologueStpSpill_sound .erased ctxEff cfg0 cc1_0
    (fun out _ => onExit out) base insn0 st0 st1 (-32) fs0 env0 [] s0 hChk0 hSpAl0
  -- Establish initial `L1StepRel` and `l1Ctx`
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st0.spOffset }
        st0.locMap st0.savedMap st0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hPres : emp ⊢ PreservedMap.interp arm64L0Machine { fs0 with spOffset := st0.spOffset } st0.savedMap s0 := by
      simp only [st0, exitSavedInReg, PreservedMap.interp, PreservedMap.entryRes, fs0]
      change emp ⊢ _
      repeat' (refine Entails.trans (by sep_perm : emp ⊢ emp ∗ emp) (sepConj_mono (pure_intro rfl) ?_))
      exact Entails.refl emp
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc1_0 { fs0 with spOffset := st0.spOffset } st0.retState s0 := by
      unfold retAddrRes
      simp only [st0, cc1_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st0.locMap env0 s0 := by
      intro l v hLook
      simp only [st0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 0) = .int .w64 (MachineRegs.ofState s0).x0 := rfl
        rw [hx, hRb0]; rfl
      · cases hLook
    have hSpEq : s0.sp = rb.sp + intToBv64 0 := by rw [hSp0]; simp [intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hPres hRet))
  have hL1Ctx : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
    unfold l1Ctx
    refine Entails.trans (by sep_perm : ctxEff ⊢ ctxEff ∗ emp) ?_
    exact sepConj_mono (SepPersistent.persistent (P := ctxEff)) (Entails.refl emp)
  let FrameRest :=
    l1Ctx arm64L0Machine .erased ctxEff ∗
    wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
    StackBelow (rb.sp - 32#64) (cap - 32)
  have hStep0Framed :
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st0.spOffset }
          st0.locMap st0.savedMap st0.retState env0 [] s0 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-32)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-24)) 8 ∗
        wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
        StackBelow (rb.sp - 32#64) (cap - 32)) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) base (base + 4#64)
        ((∃ₛ s1 : _root_.Arm64.State, ∃ₛ tr1 : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st1.spOffset }
              st1.locMap st1.savedMap st1.retState env0 tr1 s1) ∗ FrameRest) := by
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine FrameRest hStep0)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt base insn0 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode0)) (by sep_perm))
    refine Entails.trans (sepConj_mono_left _ hPrep) ?_
    dsimp only [FrameRest, fs0]
    have hAdd24 : (-32 : Int) + 8 = -24 := rfl
    rw [hAdd24]
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _ ∗ _) ∗ _)
    sep_perm
  refine Entails.trans ?_ (L0Machine.wpAtEffAt_bind arm64L0Machine hStep0Framed ?_)
  · refine Entails.trans
      (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ ptsToUninit (rb.sp - 32#64) 32 ∗
        StackBelow (rb.sp - 32#64) (cap - 32))
      (by dsimp only [ctxEff]; sep_perm) ?_
    refine Entails.trans (sepConj_mono hL1Ctx (sepConj_mono hEntryRel (sepConj_mono hUninitSplit (Entails.refl _)))) ?_
    sep_perm
  -- After `+0x00`: at `base + 4#64`, step `+0x04` (`mov x29, sp`), `+0x08` (`str x19, [sp, #0x10]`), `+0x0c` (`mov w19, w0`)
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s1 => sepExists_elim fun tr1 => ?_
  -- Step `+0x04` (`mov x29, sp`) via `checkArm64MemExtInsn_sound`
  let k1 : List Val → SepProp := fun env1 => ⌜env1 = .int .w64 (rb.sp + intToBv64 (-32)) :: env0⌝
  have hWp1 : emp ⊢ wpOps arm64V4Arch .erased envCtx0 cfg0 fs0.ab (fun out _ => onExit out) ops1 env0 k1 := by
    dsimp only [ops1, k1]
    wp_erased_pure
    dsimp only [wpOps, fs0]
    exact pure_intro rfl
  have hStep1 := checkArm64MemExtInsn_sound .erased ctxEff cc1_0 (some (-32)) (base + 4#64)
    insn1 st1 st2 ops1 hChk1 envCtx0 cfg0 fs0 (fun out _ => onExit out) env0 tr1 s1 k1
    (fun baseOff hEq => by injection hEq with hEq; subst hEq; exact ⟨rfl, hsp⟩)
  have h48 : (base + 4#64) + 4#64 = base + 8#64 := by bv_omega
  have hStep1Framed :
      (L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st1.spOffset }
          st1.locMap st1.savedMap st1.retState env0 tr1 s1 ∗ FrameRest) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 4#64) (base + 8#64)
        ((∃ₛ s2 : _root_.Arm64.State, ∃ₛ env1 : List Val, ∃ₛ tr2 : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
              st2.locMap st2.savedMap st2.retState env1 tr2 s2 ∗ k1 env1) ∗ FrameRest) := by
    rw [← h48]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine FrameRest hStep1)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode1)) (by sep_perm))
    dsimp only [FrameRest]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPrep)) ?_
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 4#64) insn1 ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st1.spOffset }
            st1.locMap st1.savedMap st1.retState env0 tr1 s1 ∗ emp) ∗
        (l1Ctx arm64L0Machine .erased ctxEff ∗
          wpWritable arm64V4Arch.logic (rb.sp + intToBv64 (-16)) 8 ∗
          StackBelow (rb.sp - 32#64) (cap - 32)))
      (by sep_perm) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ _)
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp1))))
  refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep1Framed ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s2 => sepExists_elim fun env1 => sepExists_elim fun tr2 => ?_
  dsimp only [k1]
  refine Entails.trans
    (Q := ⌜env1 = .int .w64 (rb.sp + intToBv64 (-32)) :: env0⌝ ∗
      (L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
        st2.locMap st2.savedMap st2.retState env1 tr2 s2 ∗ FrameRest))
    (by sep_perm) (pure_sepConj_elim_left fun hEnv1 => ?_)
  subst hEnv1
  -- Extract `s2.sp = rb.sp - 32#64` (16-byte aligned) from `L1StepRel` for `+0x08` (`str x19, [sp, #0x10]`)
  have hS2Sp :
      L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
        st2.locMap st2.savedMap st2.retState (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr2 s2 ⊢
      ⌜(s2.sp &&& 0xf#64) == 0#64⌝ ∗
      L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
        st2.locMap st2.savedMap st2.retState (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr2 s2 := by
    unfold L1StepRel
    refine pure_sepConj_elim_left fun hPure => ?_
    have hSp2 : s2.sp = rb.sp + intToBv64 (-32) := hPure.2.1
    have hAl2 : (s2.sp &&& 0xf#64) == 0#64 := by
      rw [hSp2, beq_iff_eq]
      have hSub : rb.sp + intToBv64 (-32) = rb.sp - 32#64 := by unfold intToBv64; bv_omega
      rw [hSub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change (rb.sp - 32#64).toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      have hle : 32#64 ≤ rb.sp := BitVec.le_def.mpr _hSp32
      rw [BitVec.toNat_sub_of_le hle]
      change (rb.sp.toNat - 32) % 16 = 0
      omega
    exact pure_sepConj_intro_left hAl2 (pure_sepConj_intro_left hPure (Entails.refl _))
  refine Entails.trans (sepConj_mono_left _ hS2Sp) ?_
  refine Entails.trans
    (Q := ⌜(s2.sp &&& 0xf#64) == 0#64⌝ ∗
      (L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
        st2.locMap st2.savedMap st2.retState (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr2 s2 ∗
        FrameRest))
    (by sep_perm) (pure_sepConj_elim_left fun hSpAl2 => ?_)
  -- Step `+0x08` (`str x19, [sp, #0x10]`) via `checkArm64PrologueStrSpill_sound`
  let FrameRest2 := l1Ctx arm64L0Machine .erased ctxEff ∗ StackBelow (rb.sp - 32#64) (cap - 32)
  have hStep2 := checkArm64PrologueStrSpill_sound .erased ctxEff cfg0 cc1_0
    (fun out _ => onExit out) (base + 8#64) insn2 st2 st3 (-16) fs0
    (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr2 s2 hChk2 hSpAl2
  have h812 : (base + 8#64) + 4#64 = base + 12#64 := by bv_omega
  have hStep2Framed :
      (L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st2.spOffset }
          st2.locMap st2.savedMap st2.retState (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr2 s2 ∗
        FrameRest) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 8#64) (base + 12#64)
        ((∃ₛ s3 : _root_.Arm64.State, ∃ₛ tr3 : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st3.spOffset }
              st3.locMap st3.savedMap st3.retState (.int .w64 (rb.sp + intToBv64 (-32)) :: env0) tr3 s3) ∗
          FrameRest2) := by
    rw [← h812]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine FrameRest2 hStep2)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 8#64) insn2 ∗
        l1Ctx arm64L0Machine .erased ctxEff := by
      refine Entails.trans (l1Ctx_dup_local ctxEff) (sepConj_mono (Entails.refl _) ?_)
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode2)) (by sep_perm))
    dsimp only [FrameRest, FrameRest2, fs0]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPrep)) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ emp ∗ _ ∗ _) ∗ _)
    sep_perm
  refine L0Machine.wpAtEffAt_bind arm64L0Machine hStep2Framed ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s3 => sepExists_elim fun tr3 => ?_
  -- Step `+0x0c` (`mov w19, w0`) via `checkArm64AluInsn_sound`
  let env2 : List Val := .int .w64 (rb.sp + intToBv64 (-32)) :: env0
  let k3 : List Val → SepProp := fun env3 =>
    ⌜envGet env3 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x0.truncate 32))⌝
  have hWp3 : emp ⊢ wpOps arm64V4Arch .erased envCtx0 cfg0 fs0.ab (fun out _ => onExit out) ops3 env2 k3 := by
    dsimp only [ops3, env2, env0, k3]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      BitVec.zero_or]
    exact pure_intro trivial
  have hStep3 := checkArm64AluInsn_sound .erased ctxEff cc1_0 (base + 12#64) insn3 st3 st4 ops3 hChk3
    envCtx0 cfg0 fs0 (fun out _ => onExit out) env2 tr3 s3 k3
  have h1216 : (base + 12#64) + 4#64 = base + 0x10#64 := by bv_omega
  have hStep3Framed :
      (L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st3.spOffset }
          st3.locMap st3.savedMap st3.retState env2 tr3 s3 ∗ FrameRest2) ⊢
      arm64L0Machine.wpAtEffAt (fun out _ => onExit out) (base + 12#64) (base + 0x10#64)
        ((∃ₛ s4 : _root_.Arm64.State, ∃ₛ env3 : List Val, ∃ₛ tr4 : List (AsmCore.Effect RegWidth),
            L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st4.spOffset }
              st4.locMap st4.savedMap st4.retState env3 tr4 s4 ∗ k3 env3) ∗
          StackBelow (rb.sp - 32#64) (cap - 32)) := by
    rw [← h1216]
    refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame arm64L0Machine (StackBelow (rb.sp - 32#64) (cap - 32)) hStep3)
    have hPrep : l1Ctx arm64L0Machine .erased ctxEff ⊢
        l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 12#64) insn3 := by
      refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
        (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode3)) (by sep_perm))
    dsimp only [FrameRest2]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPrep)) ?_
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 12#64) insn3 ∗
          L1StepRel arm64L0Machine .erased cfg0 cc1_0 { fs0 with spOffset := st3.spOffset }
            st3.locMap st3.savedMap st3.retState env2 tr3 s3 ∗ emp) ∗
        StackBelow (rb.sp - 32#64) (cap - 32))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp3))))
  refine Entails.trans hStep3Framed ?_
  refine wpAtEff_mono fun pc' => ?_
  refine pure_sepConj_elim_left fun hPc => ?_
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun s4 => sepExists_elim fun env3 => sepExists_elim fun tr4 => ?_
  dsimp only [k3, L1StepRel, finalPost]
  change (((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st4.locMap env3 s4 ∧
        s4.sp = rb.sp + intToBv64 (-32) ∧ s4.tpidrEl0 = tp⌝ ∗
        (regsOwn (MachineRegs.ofState s4) ∗ tpidrOwn .discarded s4.tpidrEl0) ∗
        emp ∗ PreservedMap.interp arm64L0Machine { fs0 with spOffset := st4.spOffset } st4.savedMap s4 ∗
        retAddrRes arm64L0Machine cc1_0 { fs0 with spOffset := st4.spOffset } st4.retState s4) ∗
      ⌜envGet env3 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x0.truncate 32))⌝) ∗
      StackBelow (rb.sp - 32#64) (cap - 32)) ⊢ _
  refine Entails.trans
    (Q := ⌜envGet env3 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x0.truncate 32))⌝ ∗
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st4.locMap env3 s4 ∧
        s4.sp = rb.sp + intToBv64 (-32) ∧ s4.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s4) ∗ tpidrOwn .discarded s4.tpidrEl0) ∗
      emp ∗ PreservedMap.interp arm64L0Machine { fs0 with spOffset := st4.spOffset } st4.savedMap s4 ∗
      retAddrRes arm64L0Machine cc1_0 { fs0 with spOffset := st4.spOffset } st4.retState s4 ∗
      StackBelow (rb.sp - 32#64) (cap - 32))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hEnv3 => pure_sepConj_elim_left fun ⟨hMatch4, hSp4, hTp4⟩ => ?_
  have hX19 : (MachineRegs.ofState s4).x19 = BitVec.zeroExtend 64 (rb.x0.truncate 32) := by
    have hm := hMatch4 (.x 19) 0 rfl
    rw [hEnv3] at hm
    change Val.int .w64 (MachineRegs.ofState s4).x19 = Val.int .w64 (BitVec.zeroExtend 64 (rb.x0.truncate 32)) at hm
    injection hm with _ hv
  have hSp4' : (MachineRegs.ofState s4).sp = rb.sp - 32#64 := by
    change s4.sp = rb.sp - 32#64
    rw [hSp4]; unfold intToBv64; bv_omega
  rw [hTp4]
  refine Entails.trans
    (Q := (regsOwn (MachineRegs.ofState s4) ∗ StackBelow (rb.sp - 32#64) (cap - 32)) ∗
      tpidrOwn .discarded tp ∗
      (emp ∗ PreservedMap.interp arm64L0Machine { fs0 with spOffset := st4.spOffset } st4.savedMap s4 ∗
        retAddrRes arm64L0Machine cc1_0 { fs0 with spOffset := st4.spOffset } st4.retState s4))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (regsOwn (MachineRegs.ofState s4) ∗ StackBelow (rb.sp - 32#64) (cap - 32)) ∗ tpidrOwn .discarded tp) ?_
  refine sepConj_mono_left _ ?_
  refine pure_sepConj_intro_left hPc ?_
  refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s4))
  exact pure_sepConj_intro_left ⟨hSp4', hX19⟩ (Entails.refl _)

/-- V4 lowering of the single instruction `+0x1c` (`mov w0, w19`) of `exit_exitAtom`, discharging
    `tpidrOwn` cleanly via `reaches_elim_tpidr_discarded`. -/
theorem exit_exit_mov_w0_w19_reaches_v4 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (rb : MachineRegs) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id + 0x1c#64)
      (CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb)
      (fun pc' =>
        ⌜pc' = pl.atomAddr exit_exitAtom.id + 0x20#64⌝ ∗
        ∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = rb.sp ∧ rb1.x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32)⌝ ∗
          regsOwn rb1) := by
  let base := pl.atomAddr exit_exitAtom.id
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = base + 0x20#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜rb1.sp = rb.sp ∧ rb1.x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32)⌝ ∗
      regsOwn rb1
  haveI : ∀ pc', SepNoTpidr (finalPost pc') := fun _ => by dsimp only [finalPost]; infer_instance
  refine reaches_elim_tpidr_discarded (post := finalPost) fun tp => ?_
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  let ctxEff : SepProp := effErased ∗ CodeAtomLoaded exit_exitAtom pl
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  let insn : _root_.Arm64.Instr := .logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0
  have hCode : ctxEff ⊢ arm64DecodedAt (base + 0x1c#64) insn :=
    Entails.trans (sepConj_elim_right _ _)
      (codeAtomLoaded_decoded (atom := exit_exitAtom) (pl := pl) (off := 0x1c) (insn := insn))
  let st0 : Arm64StepState :=
    { locMap := [(.x 19, 0)], spOffset := 0, savedMap := [], retState := .inReg, spills := [] }
  let ops : List Op :=
    [.pure (.const .w32 0#32) [],
     .pure (.trunc .w64 .w32) [1],
     .pure (.bin .or .w32) [1, 0],
     .pure (.zext .w32 .w64) [0]]
  let st1 : Arm64StepState :=
    { locMap := [(.x 0, 0), (.x 19, 4)], spOffset := 0, savedMap := [], retState := .inReg, spills := [] }
  have hChk : checkArm64AluInsn .erased cc0_0 insn st0 ops = some st1 := by rfl
  obtain ⟨s0, hRb0, hTp0, hSp0⟩ := mk_initial_state rb tp
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, retAddr := rb.x30,
      savedPreserved := fun l => Arm64Loc.readLoc s0 l, ab := fun _ => 0#64 }
  let envCtx0 := Arm64EnvCtx.empty (fun _ => 0#64)
  let cfg0 : Arm64CallCfg := { tlsBase := tp }
  let env0 : List Val := [.int .w64 rb.x19]
  let k : List Val → SepProp := fun env1 =>
    ⌜envGet env1 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32))⌝
  have hWp : emp ⊢ wpOps arm64V4Arch .erased envCtx0 cfg0 fs0.ab (fun out _ => onExit out) ops env0 k := by
    dsimp only [ops, env0, k]
    wp_erased_pure
    simp only [wpOps, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      BitVec.zero_or]
    exact pure_intro trivial
  have hStep := checkArm64AluInsn_sound .erased ctxEff cc0_0 (base + 0x1c#64) insn st0 st1 ops hChk
    envCtx0 cfg0 fs0 (fun out _ => onExit out) env0 [] s0 k
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased cfg0 cc0_0 { fs0 with spOffset := st0.spOffset }
        st0.locMap st0.savedMap st0.retState env0 [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) = (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st0.spOffset } st0.retState s0 := by
      unfold retAddrRes
      simp only [st0, cc0_0, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st0.locMap env0 s0 := by
      intro l v hLook
      simp only [st0, LocMap.lookup] at hLook
      split at hLook
      · rename_i heq; subst heq; cases hLook
        have hx : Arm64Loc.readLoc s0 (.x 19) = .int .w64 (MachineRegs.ofState s0).x19 := rfl
        rw [hx, hRb0]; rfl
      · cases hLook
    have hSpEq : s0.sp = rb.sp + intToBv64 0 := by rw [hSp0]; simp [intToBv64]
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTp0⟩ ?_
    rw [hStOwn]
    refine Entails.trans (by sep_perm : arm64L0Machine.stateOwn s0 ⊢
      arm64L0Machine.stateOwn s0 ∗ emp ∗ emp ∗ emp) ?_
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hRet))
  have hL1Ctx : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff ∗ arm64ModeCtx .erased ∗ arm64DecodedAt (base + 0x1c#64) insn := by
    have h1 : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
      unfold l1Ctx
      refine Entails.trans (by sep_perm : ctxEff ⊢ ctxEff ∗ emp) ?_
      exact sepConj_mono (SepPersistent.persistent (P := ctxEff)) (Entails.refl emp)
    refine Entails.trans h1 ?_
    refine Entails.trans (l1Ctx_dup_extract_local hModeEff)
      (Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCode)) (by sep_perm))
  refine Entails.trans
    (Q := ctxEff ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp)
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono hL1Ctx (sepConj_mono hEntryRel hWp)) ?_
  refine Entails.trans (by sep_perm) (Entails.trans hStep ?_)
  refine wpAtEff_mono fun pc' => ?_
  refine pure_sepConj_elim_left fun hPc => ?_
  refine sepExists_elim fun s1 => sepExists_elim fun env1 => sepExists_elim fun tr1 => ?_
  dsimp only [k, L1StepRel, PreservedMap.interp, finalPost]
  change ((⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st1.locMap env1 s1 ∧
        s1.sp = rb.sp + intToBv64 0 ∧ s1.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s1) ∗ tpidrOwn .discarded s1.tpidrEl0) ∗
      emp ∗ emp ∗ retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st1.spOffset } st1.retState s1) ∗
      ⌜envGet env1 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32))⌝) ⊢ _
  refine Entails.trans
    (Q := ⌜envGet env1 0 = .int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32))⌝ ∗
      ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st1.locMap env1 s1 ∧
        s1.sp = rb.sp + intToBv64 0 ∧ s1.tpidrEl0 = tp⌝ ∗
      (regsOwn (MachineRegs.ofState s1) ∗ tpidrOwn .discarded s1.tpidrEl0) ∗
      emp ∗ emp ∗ retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st1.spOffset } st1.retState s1)
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hEnv1 => pure_sepConj_elim_left fun ⟨hMatch1, hSp1, hTp1⟩ => ?_
  have hX0 : (MachineRegs.ofState s1).x0 = BitVec.zeroExtend 64 (rb.x19.truncate 32) := by
    have hm := hMatch1 (.x 0) 0 rfl
    rw [hEnv1] at hm
    change Val.int .w64 (MachineRegs.ofState s1).x0 = Val.int .w64 (BitVec.zeroExtend 64 (rb.x19.truncate 32)) at hm
    injection hm with _ hv
  have hSp1' : (MachineRegs.ofState s1).sp = rb.sp := by
    change s1.sp = rb.sp; rw [hSp1]; simp [intToBv64]
  have hPc' : pc' = base + 0x20#64 := by rw [hPc]; bv_omega
  rw [hTp1]
  refine Entails.trans
    (Q := regsOwn (MachineRegs.ofState s1) ∗ tpidrOwn .discarded tp ∗
      (emp ∗ emp ∗ retAddrRes arm64L0Machine cc0_0 { fs0 with spOffset := st1.spOffset } st1.retState s1))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (affine_elim _))) ?_
  refine Entails.trans (by sep_perm : _ ⊢ regsOwn (MachineRegs.ofState s1) ∗ tpidrOwn .discarded tp) ?_
  refine sepConj_mono_left _ ?_
  refine pure_sepConj_intro_left hPc' ?_
  refine Entails.trans ?_ (sepExists_intro _ (MachineRegs.ofState s1))
  exact pure_sepConj_intro_left ⟨hSp1', hX0⟩ (Entails.refl _)

end -- public section

end VerifiedLibraries.MuslRust.V4
