/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.PrintfEngine.Types
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Internal Atom Context, Rodata Lemmas, Prologue, and Epilogue (`PrintfEngine.Atoms`)

- **Layer / Role**: Internal proof-support module (`Role::Proof`, zero TCB cost).
- **Purpose**: Connects `PrintfEngine.Types` to `MuslRustAtoms` (`printf_coreAtom`,
  `statesAtom`, `vfprintf_printf_coreAtom`, `xdigitsAtom`, `printf_core_str1_8_off{0,10}Atom`),
  and proves the `.rodata` slice lemmas, prologue (`+0000..+0044`), and epilogue
  (`+0ad8..+0af4`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust.PrintfEngine

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Exposed Atom Addresses, Code Context, & Placement -/

@[expose] def printfCoreAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr printf_coreAtom.id
@[expose] def padPart0Addr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr pad_part_0Atom.id
@[expose] def popArgAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr pop_argAtom.id
@[expose] def fmtFpAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr fmt_fpAtom.id
@[expose] def statesTableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr statesAtom.id
@[expose] def jumpTableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr vfprintf_printf_coreAtom.id
@[expose] def xdigitsTableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr xdigitsAtom.id
@[expose] def prefixStrAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr printf_core_str1_8_off0Atom.id
@[expose] def nullStrAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr printf_core_str1_8_off10Atom.id

/-- Code + `.rodata` persistent context for `printf_core`. -/
@[expose] def printfCoreAtomsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded printf_coreAtom pl ∗
  RODataAtomLoaded statesAtom pl ∗
  RODataAtomLoaded vfprintf_printf_coreAtom pl ∗
  RODataAtomLoaded xdigitsAtom pl ∗
  RODataAtomLoaded printf_core_str1_8_off0Atom pl ∗
  RODataAtomLoaded printf_core_str1_8_off10Atom pl

instance instSepPersistentPrintfCoreAtomsCtx (pl : LinkPlacement) :
    SepPersistent (printfCoreAtomsCtx pl) := by
  unfold printfCoreAtomsCtx; infer_instance

/-- Placement condition: no branch veneers on any `.call26` relocation in `printf_core`. -/
@[expose] def PrintfCoreAtomsPlacement (pl : LinkPlacement) : Prop :=
  ∀ r ∈ printf_coreAtom.relocs, r.kind = .call26 → pl.veneerAt printf_coreAtom.id r.offset = none

theorem veneer_none_at {pl : LinkPlacement} (hPl : PrintfCoreAtomsPlacement pl)
    (off : Nat) (hmem : ∃ r ∈ printf_coreAtom.relocs, r.kind = .call26 ∧ r.offset = off) :
    pl.veneerAt printf_coreAtom.id off = none := by
  rcases hmem with ⟨r, hr, hk, hoff⟩
  subst hoff
  exact hPl r hr hk

/-! ## 2. Rodata Table Verification Lemmas -/

private def statesExpectedBytes : List (BitVec 8) :=
  (List.range 464).map (fun i => muslStateTrans (i / 58) (BitVec.ofNat 8 (0x41 + i % 58)))

set_option maxRecDepth 2000 in
private theorem statesAtom_bytes_eq : statesAtom.bytes = statesExpectedBytes := by
  decide +kernel

set_option maxRecDepth 2000 in
private theorem statesAtom_bytes_len : statesAtom.bytes.length = statesAtom.size := by
  decide +kernel

private theorem take_one_drop_eq {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs[i]'hi] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih k (by simpa using hi)]

theorem statesTable_byte_at (pl : LinkPlacement) (ps : Nat) (col : Nat)
    (hps : ps < 8) (hcol : col < 58) :
    printfCoreAtomsCtx pl ⊢
      ptsTo (statesTableAddr pl + BitVec.ofNat 64 (58 * ps + col)) .discarded
        [muslStateTrans ps (BitVec.ofNat 8 (0x41 + col))] := by
  have hidx : 58 * ps + col < 464 := by omega
  have hsub : (58 * ps + col) + 1 ≤ statesAtom.size := by
    have : statesAtom.size = 464 := by decide
    omega
  have hslice := roData_ptsTo_slice (atom := statesAtom) (pl := pl)
    (off := 58 * ps + col) (len := 1) (by decide) statesAtom_bytes_len hsub
  have hlenExp : statesExpectedBytes.length = 464 := by
    simp [statesExpectedBytes]
  have heq : (statesAtom.bytes.drop (58 * ps + col)).take 1 =
      [muslStateTrans ps (BitVec.ofNat 8 (0x41 + col))] := by
    rw [statesAtom_bytes_eq, take_one_drop_eq statesExpectedBytes (58 * ps + col) (by omega)]
    have hget : statesExpectedBytes[58 * ps + col]'(by omega) =
        muslStateTrans ps (BitVec.ofNat 8 (0x41 + col)) := by
      simp only [statesExpectedBytes, List.getElem_map, List.getElem_range]
      have hdiv : (58 * ps + col) / 58 = ps := by omega
      have hmod : (58 * ps + col) % 58 = col := by omega
      rw [hdiv, hmod]
    rw [hget]
  rw [heq] at hslice
  unfold printfCoreAtomsCtx statesTableAddr
  exact Entails.trans (by sep_cancel) hslice

/-- 16-bit signed word-offset entry in `vfprintf_printf_core` jump table for `idx < 56`. -/
def jumpTableWord (idx : Nat) : BitVec 16 :=
  AsmCore.word16OfBytesLE ((vfprintf_printf_coreAtom.bytes.drop (2 * idx)).take 2) 0

theorem jumpTable_ptsTo_at (pl : LinkPlacement) (idx : Nat) (hidx : idx < 56) :
    printfCoreAtomsCtx pl ⊢
      ptsTo (jumpTableAddr pl + BitVec.ofNat 64 (2 * idx)) .discarded
        (AsmCore.leBytes16 (jumpTableWord idx)) := by
  have hall : ∀ (i : Fin 56),
      (vfprintf_printf_coreAtom.bytes.drop (2 * i.val)).take 2 =
        AsmCore.leBytes16 (jumpTableWord i.val) := by
    decide
  have heq := hall ⟨idx, hidx⟩
  have hsub : 2 * idx + 2 ≤ vfprintf_printf_coreAtom.size := by
    have : vfprintf_printf_coreAtom.size = 112 := by decide
    omega
  have hslice := roData_ptsTo_slice (atom := vfprintf_printf_coreAtom) (pl := pl)
    (off := 2 * idx) (len := 2) (by decide) (by decide) hsub
  rw [heq] at hslice
  unfold printfCoreAtomsCtx jumpTableAddr
  exact Entails.trans (by sep_cancel) hslice

theorem jumpTable_target_eq (idx : Nat) (hidx : idx < 56) :
    0x48c#64 + ((jumpTableWord idx).signExtend 64 <<< 2) =
      printfCoreJumpOffset (BitVec.ofNat 8 (0x41 + idx)) := by
  have hall : ∀ (i : Fin 56),
      0x48c#64 + ((jumpTableWord i.val).signExtend 64 <<< 2) =
        printfCoreJumpOffset (BitVec.ofNat 8 (0x41 + i.val)) := by
    decide
  exact hall ⟨idx, hidx⟩

theorem xdigits_byte_at (pl : LinkPlacement) (n : Nat) (hn : n < 16) :
    printfCoreAtomsCtx pl ⊢
      ptsTo (xdigitsTableAddr pl + BitVec.ofNat 64 n) .discarded [hexDigitUpper n] := by
  have hall : ∀ (i : Fin 16),
      (xdigitsAtom.bytes.drop i.val).take 1 = [hexDigitUpper i.val] := by
    decide
  have heq := hall ⟨n, hn⟩
  have hsub : n + 1 ≤ xdigitsAtom.size := by
    have : xdigitsAtom.size = 16 := by decide
    omega
  have hslice := roData_ptsTo_slice (atom := xdigitsAtom) (pl := pl)
    (off := n) (len := 1) (by decide) (by decide) hsub
  rw [heq] at hslice
  unfold printfCoreAtomsCtx xdigitsTableAddr
  exact Entails.trans (by sep_cancel) hslice

theorem prefixStr_slice_at (pl : LinkPlacement) (off len : Nat) (hsub : off + len ≤ 9) :
    printfCoreAtomsCtx pl ⊢
      ptsTo (prefixStrAddr pl + BitVec.ofNat 64 off) .discarded
        ((printfPrefixTable.drop off).take len) := by
  have hsz : printf_core_str1_8_off0Atom.size = 10 := by decide
  have hslice := roData_ptsTo_slice (atom := printf_core_str1_8_off0Atom) (pl := pl)
    (off := off) (len := len) (by decide) (by decide) (by omega)
  have heq : (printf_core_str1_8_off0Atom.bytes.drop off).take len =
      (printfPrefixTable.drop off).take len := by
    have hall : ∀ (o : Fin 10) (l : Fin 10), o.val + l.val ≤ 9 →
        (printf_core_str1_8_off0Atom.bytes.drop o.val).take l.val =
          (printfPrefixTable.drop o.val).take l.val := by
      decide
    exact hall ⟨off, by omega⟩ ⟨len, by omega⟩ hsub
  rw [heq] at hslice
  unfold printfCoreAtomsCtx prefixStrAddr
  exact Entails.trans (by sep_cancel) hslice

theorem nullStr_ptsTo (pl : LinkPlacement) :
    printfCoreAtomsCtx pl ⊢ ptsTo (nullStrAddr pl) .discarded nullStrBytes := by
  have hbytes : (printf_core_str1_8_off10Atom.bytes.drop 0).take 7 = nullStrBytes := by
    decide
  have hslice := roData_ptsTo_slice (atom := printf_core_str1_8_off10Atom) (pl := pl)
    (off := 0) (len := 7) (by decide) (by decide) (by decide)
  rw [BitVec.add_zero, hbytes] at hslice
  unfold printfCoreAtomsCtx nullStrAddr
  exact Entails.trans (by sep_cancel) hslice

/-! ## 3. Prologue (`+0000..+0044`) & Epilogue (`+0ad8..+0af4`) -/

/-- Epilogue of `printf_core` (`+0ad8..+0af4`): restores `x19..x30`, moves `w21` to `w0`,
    reclaims `[sp .. sp + 0xe0)` into `StackBelow rb0.sp (rem + 224)`, and returns to `rb0.x30`. -/
theorem printfCore_epilogue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb0 rb : MachineRegs} {rem : Nat} {retVal : BitVec 32}
    (hsp : rb.sp = rb0.sp - 0xe0#64)
    (hspAlign : rb.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hw21 : rb.x21.truncate 32 = retVal)
    (hsimd : SimdCalleeSavedEq rb0 rb) :
    Reaches onExit (printfCoreAddr pl + 0xad8#64)
      (ctx ∗ regsOwn rb ∗ printfCoreSavedRegs rb.sp rb0 ∗
       ptsToUninit (rb.sp + 0x60#64) 0x80 ∗ StackBelow rb.sp rem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0.truncate 32 = retVal⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R) := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  unfold printfCoreAddr printfCoreSavedRegs
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_steps
  sym_bind_regs rb'
  refine reaches_pre (by unfold printfCoreSavedRegs; sep_perm)
    (reaches_bupd_sub (P := printfCoreSavedRegs rb.sp rb0) (Q := ptsToUninit rb.sp 0x60)
      (R := _) (printfCoreSavedRegs_reclaim rb.sp rb0) ?_)
  refine reaches_pre ?_ (Reaches.refl_post onExit rb0.x30 _)
  have hmerge : (ptsToUninit rb.sp 0x60 ∗ ptsToUninit (rb.sp + 0x60#64) 0x80) =
      ptsToUninit rb.sp 0xe0 :=
    ptsToUninit_merge_eq (m := 0x60) (n := 0x80) (tot := 0xe0) (by bv_omega) rfl (by omega)
  have hstk : (StackBelow rb.sp rem ∗ ptsToUninit rb.sp 0xe0) = StackBelow rb0.sp (rem + 0xe0) := by
    rw [hsp]
    exact stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 0xe0) hspBound
  apply pure_sepConj_intro_left rfl
  refine Entails.trans ?_ (sepExists_intro _ rb')
  apply pure_sepConj_intro_left
  · constructor
    · exact {
        x19_eq := by simp [rb']
        x20_eq := by simp [rb']
        x21_eq := by simp [rb']
        x22_eq := by simp [rb']
        x23_eq := by simp [rb']
        x24_eq := by simp [rb']
        x25_eq := by simp [rb']
        x26_eq := by simp [rb']
        x27_eq := by simp [rb']
        x28_eq := by simp [rb']
        x29_eq := by simp [rb']
        sp_eq := by simp [rb', hsp]; bv_omega
        d8_eq := hsimd.1
        d9_eq := hsimd.2.1
        d10_eq := hsimd.2.2.1
        d11_eq := hsimd.2.2.2.1
        d12_eq := hsimd.2.2.2.2.1
        d13_eq := hsimd.2.2.2.2.2.1
        d14_eq := hsimd.2.2.2.2.2.2.1
        d15_eq := hsimd.2.2.2.2.2.2.2
      }
    · simp [rb', hw21]
  · rw [← hstk, ← hmerge]
    sep_cancel

/-- Prologue of `printf_core` (`+0000..+0044`): allocates the 224-byte frame, saves `x19..x30`,
    stores `ap`, `mb`, `nl_type`, `nl_arg`, `nl_arg_used = 0`, sets `x20 = statesTableAddr pl`,
    `x21 = 0`, `x10 = 0`, `x24 = f`, `x28 = fmt`, and branches to `+00a0`. -/
theorem printfCore_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ printfCoreAtomsCtx pl)
    {rb0 : MachineRegs} {rem : Nat}
    (hspAlign : rb0.sp.toNat % 16 = 0)
    (hspBound : 0xe0 ≤ rb0.sp.toNat)
    (hcont : ∀ rb : MachineRegs,
      rb.sp = rb0.sp - 0xe0#64 →
      rb.x29 = rb.sp →
      rb.x20 = statesTableAddr pl →
      rb.x21 = 0#64 →
      rb.x10 = 0#64 →
      rb.x24 = rb0.x0 →
      rb.x28 = rb0.x1 →
      SimdCalleeSavedEq rb0 rb →
      Reaches onExit (printfCoreAddr pl + 0xa0#64)
        (ctx ∗ regsOwn rb ∗ printfCoreSavedRegs rb.sp rb0 ∗
         printfCoreFrame rb.sp rb0.x2 rb0.x4 rb0.x3 0#32 ∗
         StackBelow rb.sp rem ∗ R)
        post) :
    Reaches onExit (printfCoreAddr pl)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (rem + 0xe0) ∗ R)
      post := by
  have hcode : ctx ⊢ CodeAtomLoaded printf_coreAtom pl :=
    Entails.trans hctx (by unfold printfCoreAtomsCtx; sep_cancel)
  have hsp'Align : (rb0.sp - 0xe0#64).toNat % 16 = 0 := by bv_omega
  have hpop : StackBelow rb0.sp (rem + 0xe0) =
      (StackBelow (rb0.sp - 0xe0#64) rem ∗ ptsToUninit (rb0.sp - 0xe0#64) 0xe0) :=
    (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 0xe0) hspBound).symm
  rw [hpop]
  have hsplit : ptsToUninit (rb0.sp - 0xe0#64) 0xe0 =
      (ptsToUninit (rb0.sp - 0xe0#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x10#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x20#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x30#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x40#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x50#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x60#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x70#64) 8 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x78#64) 16 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x88#64) 8 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x90#64) 4 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0x94#64) 0x1c ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0xb0#64) 0x10 ∗
       ptsToUninit ((rb0.sp - 0xe0#64) + 0xc0#64) 0x20) := by
    rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
        ← sepConj_assoc, ← sepConj_assoc]
    rw [ptsToUninit_merge_eq (m := 16) (n := 16) (tot := 32) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 32) (n := 16) (tot := 48) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 48) (n := 16) (tot := 64) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 64) (n := 16) (tot := 80) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 80) (n := 16) (tot := 96) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 96) (n := 16) (tot := 112) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 112) (n := 8) (tot := 120) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 120) (n := 16) (tot := 136) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 136) (n := 8) (tot := 144) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 144) (n := 4) (tot := 148) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 148) (n := 28) (tot := 176) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 176) (n := 16) (tot := 192) (by bv_omega) rfl (by omega)]
    rw [ptsToUninit_merge_eq (m := 192) (n := 32) (tot := 224) (by bv_omega) rfl (by omega)]
  rw [hsplit]
  unfold printfCoreAddr
  refine reaches_pre (Entails.trans (sepConj_mono (pers_extract hcode) (Entails.refl _)) (by sep_perm)) ?_
  sym_step
  sym_steps to 0xa0
  sym_bind_regs rb1
  have hx20 : rb1.x20 = statesTableAddr pl := by
    simp only [rb1, statesTableAddr]
    exact add_pageOf_lo12Of (pl.atomAddr statesAtomId)
  refine reaches_pre ?_ (hcont rb1 rfl rfl hx20
    (by simp [rb1]) (by simp [rb1]) rfl rfl (simdCalleeSavedEq_refl rb0))
  unfold printfCoreSavedRegs printfCoreFrame printfCoreScratch
  sep_cancel

end VerifiedLibraries.MuslRust.PrintfEngine
