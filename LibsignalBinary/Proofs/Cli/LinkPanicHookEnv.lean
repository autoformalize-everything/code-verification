/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookIo
import ProofLib.ABI.FrameAuto

/-!
# Environment & Backtrace Style Helpers (`Cli.LinkPanicHookEnv`)

Verifies the environment and backtrace-style leaves called by `std::panicking::default_hook` in
[LibsignalBinary](../../../README.md):
1. `CStr::from_bytes_with_nul` on `"RUST_BACKTRACE\0"` (`15` B),
2. Musl `__strchrnul` and `getenv` under an empty `envp` (`*__environ -> 0#64`),
3. `std::sys::env::unix::getenv` and `std::panic::get_backtrace_style` (`SHOULD_CAPTURE: 0 -> 3`,
   returning `2#64` = `BacktraceStyle::Short`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookEnv

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk CodeAtomLoaded Dfrac Entails GotSlotFrozen MachineRegs Reaches
  SepPersistent SepProp StackBelow bupd_frame_r
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_add regsOwn roDataAtomLoaded_noRelocs sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.RustStd (
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64_cas4_acqAtom aarch64_cas4_acq_sym_ok
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookPlacement PanicHookChunk0
  PanicHookChunk2 PanicHookChunk4 PanicHookChunk6
)
open LibsignalBinary.Generated.PanicHook (
  aarch64_cas1_relaxAtom aarch64_ldadd4_relAtom
  getenvAtom lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom
  rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom
  rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom
  rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom
  rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
  strchrnulAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraPlacement reaches_mat_uninit
  aarch64Cas1Spec_frameX16 aarch64Cas1Spec_frameX30 aarch64_cas1_relax_sym_ok
  aarch64Ldadd4Spec_frameX16 aarch64Ldadd4Spec_frameX30 aarch64_ldadd4_rel_sym_ok
)

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Cas1Spec_frameX16 aarch64Cas1Spec_frameX30
  aarch64Ldadd4Spec_frameX16 aarch64Ldadd4Spec_frameX30

/-! ## 1. `"RUST_BACKTRACE\0"` `CStr::from_bytes_with_nul`, `__strchrnul`, & `getenv` -/

/-- Substitute a concrete `x0` value directly into `MachineRegs`. -/
theorem eq_with_x0 (r : MachineRegs) (v : BitVec 64) (h : r.x0 = v) :
    r = { r with
      x0 := v } := by
  cases r; dsimp only at h; subst h; rfl

/-- Drop an unneeded `.discarded` `ptsTo` slice so subsequent `sym_call`s see exact `ctx`. -/
theorem reaches_drop_discarded {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .discarded bs ∗ R)
    (hk : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

/-- Merge two adjacent `.full` `ptsTo` slices in-place inside a `Reaches` precondition. -/
theorem reaches_merge_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo addr .full bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) .full bs2) ∗ R)
    (hk : Reaches onExit pc (ptsTo addr .full (bs1 ++ bs2) ∗ R) post) :
    Reaches onExit pc P post := by
  rw [ptsTo_append hbnd] at hk
  exact Reaches.mono_pre hperm hk

/-- Extract a leading pure postcondition `⌜P⌝` after `sym_call` (`ctx ∗ regsOwn ∗ StackBelow ∗ ⌜P⌝ ∗ rest`). -/
theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

/-- The 15-byte NUL-terminated `"RUST_BACKTRACE\0"` byte list built on stack by `get_backtrace_style`. -/
@[expose] def rustBacktraceCStr15 : List (BitVec 8) :=
  [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8, 0x41#8, 0x43#8,
   0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8]

/-- Contract for `CStr::from_bytes_with_nul(bufPtr, 15)` writing `Ok(&CStr)` `[0, bufPtr, 15]` to `x8`. -/
@[expose] def cstrFromBytes15Spec (bufPtr outPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 15#64 ∧ rb.x8 = outPtr ∧
      bufPtr.toNat + 15 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq rustBacktraceCStr15 ∗
    ptsToUninit outPtr 24
  post := fun _ _ =>
    ptsTo bufPtr dq rustBacktraceCStr15 ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsTo (outPtr + 8#64) .full (leBytes64 bufPtr ++ leBytes64 15#64)

#derive_abi_frames cstrFromBytes15Spec

theorem cstr_from_bytes_with_nul_15_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr outPtr : BitVec 64) (dq : Dfrac)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul")
      ctx (cstrFromBytes15Spec bufPtr outPtr dq) := by
  have hcode : ctx ⊢ CodeAtomLoaded
      rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  rw [hplPh.sym_ph_7]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [cstrFromBytes15Spec, rustBacktraceCStr15, ptsToU64]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = bufPtr ∧ rb.x1 = 15#64 ∧ rb.x8 = outPtr ∧
      bufPtr.toNat + 15 ≤ 2 ^ 64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsTo bufPtr dq [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8, 0x41#8, 0x43#8,
          0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8] ∗
        ptsToUninit outPtr 24)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1, hx8, hbuf, hout_align, hout_bound⟩
  subst hx0 hx8
  have hrb1 : rb = { rb with
      x1 := 15#64 } := by
    cases rb; dsimp only at hx1; subst hx1; rfl
  have hsplit : ptsToUninit rb.x8 24 =
      (ptsToUninit rb.x8 8 ∗ ptsToUninit (rb.x8 + 8#64) 16) :=
    ptsToUninit_add (m := 8) (n := 16) (by omega)
  have hout8_align : (rb.x8 + 8#64).toNat % 8 = 0 := by
    have hadd : (rb.x8 + 8#64).toNat = rb.x8.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  rw [hsplit, hrb1]
  sym_steps
  sym_ret

private theorem truncate56_word64 (p b2 b1 b0 : BitVec 8) (lo : BitVec 32) :
    ((((p ++ b2) ++ b1) ++ b0) ++ lo).truncate 56 = ((b2 ++ b1) ++ b0) ++ lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp [h32]
  · by_cases h8 : i - 32 < 8
    · simp [h32, h8]
    · by_cases h16 : i - 32 - 8 < 8
      · simp [h32, h8, h16]
      · have h24 : i - 32 - 16 < 8 := by omega
        have h8' : i - 32 - 8 - 8 = i - 32 - 16 := by omega
        simp [h32, h8, h16, h24, h8']

/-- Contract for `__strchrnul(bufPtr, '=')` on 8-byte-aligned `rustBacktraceCStr15 ++ [padByte]`. -/
@[expose] def strchrnulRustBtSpec (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = 61#64 ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])
  post := fun _ rb' =>
    ⌜rb'.x0 = bufPtr + 14#64⌝ ∗
    ptsTo bufPtr dq (rustBacktraceCStr15 ++ [padByte])

#derive_abi_frames strchrnulRustBtSpec

theorem strchrnul_rust_backtrace_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (dq : Dfrac) (padByte : BitVec 8)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulRustBtSpec bufPtr dq padByte) := by
  have hcode : ctx ⊢ CodeAtomLoaded strchrnulAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  rw [hplPh.sym_ph_1]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [strchrnulRustBtSpec, rustBacktraceCStr15, List.cons_append, List.nil_append]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = bufPtr ∧ rb.x1 = 61#64 ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
        ptsTo bufPtr dq [0x52#8, 0x55#8, 0x53#8, 0x54#8, 0x5f#8, 0x42#8, 0x41#8, 0x43#8,
          0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8, padByte])) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, hx1, halign8, hbound⟩
  subst hx0
  have hrb1 : rb = { rb with
      x1 := 61#64 } := by
    cases rb; dsimp only at hx1; subst hx1; rfl
  have hlow3 : rb.x0 &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hmod : rb.x0.toNat &&& 7 = rb.x0.toNat % 8 :=
      Nat.and_two_pow_sub_one_eq_mod rb.x0.toNat 3
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, hmod]
    omega
  rw [hrb1]
  sym_stack_alloc 32
  sym_block
  sym_branch htst8
  · -- Taken (`b.eq` -> `+0x050`): aligned SWAR loop on word 1 then word 2
    sym_block
    sym_branch hswar1
    · exfalso
      dsimp only [AtomSep.Pure.readSlice, List.drop, List.take] at hswar1
      revert hswar1; decide
    · sym_block
      sym_branch hswar2
      · -- Taken (`b.ne` -> `+0x094`): byte scan from `bufPtr + 8` to `bufPtr + 14` (`0x00`)
        sym_block
        sym_stack_free
        sym_ret
      · exfalso
        rw [bne_eq_false_iff_eq] at hswar2
        have htr0 : (0#64 : BitVec 64).truncate 56 = 0#56 := rfl
        have htr_eq := congrArg (BitVec.truncate 56) hswar2
        have hw56 :
            (word64OfBytesLE [0x4b#8, 0x54#8, 0x52#8, 0x41#8, 0x43#8, 0x45#8, 0x00#8, padByte] 0).truncate 56 =
            0x0045434152544b#56 := by
          have hlo : (((0x41#8 ++ 0x52#8) ++ 0x54#8) ++ 0x4b#8) = 0x4152544b#32 := by decide
          have hrhs : (((0x00#8 ++ 0x45#8) ++ 0x43#8) ++ 0x4152544b#32) = 0x0045434152544b#56 := by decide
          simp only [word64OfBytesLE, word32OfBytesLE, List.getD, Nat.reduceAdd,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [hlo, truncate56_word64, hrhs]
        have htrunc_and (a b : BitVec 64) : (a &&& b).truncate 56 = a.truncate 56 &&& b.truncate 56 := by
          ext i hi; simp
        have htrunc_or (a b : BitVec 64) : (a ||| b).truncate 56 = a.truncate 56 ||| b.truncate 56 := by
          ext i hi; simp
        have htrunc_xor (a b : BitVec 64) : (a ^^^ b).truncate 56 = a.truncate 56 ^^^ b.truncate 56 := by
          ext i hi; simp
        have htrunc_not (a b : BitVec 64) : (a &&& ~~~b).truncate 56 = a.truncate 56 &&& ~~~(b.truncate 56) := by
          ext i hi; simp
        have htrunc_add (a b : BitVec 64) : (a + b).truncate 56 = a.truncate 56 + b.truncate 56 := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
        rw [htrunc_and, htrunc_or, htrunc_not, htrunc_not, htrunc_add, htrunc_add,
          htrunc_xor, hw56, htr0] at htr_eq
        revert htr_eq; decide
  · exfalso
    rw [hlow3] at htst8; simp at htst8

/-- Empty-environment invariant for Musl `getenv`: `*__environ = envpPtr` and `*envpPtr = 0#64`. -/
@[expose] def EmptyEnviron (pl : LinkPlacement) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : SepProp :=
  ⌜envpPtr.toNat % 8 = 0 ∧ envpPtr.toNat + 8 ≤ 2 ^ 64 ∧
    (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (pl.symAddr "__environ") dqPtr envpPtr ∗
  ptsToU64 envpPtr dqNull 0#64

/-- Contract for Musl `getenv("RUST_BACKTRACE")` returning `0#64` (`NULL`) under `EmptyEnviron`. -/
@[expose] def getenvEmptySpec (pl : LinkPlacement) (bufPtr : BitVec 64) (dqBuf : Dfrac)
    (padByte : BitVec 8) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames getenvEmptySpec

theorem getenv_empty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr : BitVec 64) (dqBuf : Dfrac)
    (padByte : BitVec 8) (dqPtr dqNull : Dfrac) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "getenv") ctx
      (getenvEmptySpec pl bufPtr dqBuf padByte dqPtr dqNull envpPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded getenvAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hgot_env : ctx ⊢ GotSlotFrozen pl (.sym "__environ" false) :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hstrchr := strchrnul_rust_backtrace_sym_ok (onExit := onExit) bufPtr dqBuf padByte hplPh hctx
  have hven := hplPh.no_veneers getenvAtom.id 0x18
  rw [hplPh.sym_ph_0]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [getenvEmptySpec, EmptyEnviron, ptsToU64]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0 = bufPtr ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ⌜envpPtr.toNat % 8 = 0 ∧ envpPtr.toNat + 8 ≤ 2 ^ 64 ∧
        (pl.symAddr "__environ").toNat % 8 = 0 ∧ (pl.symAddr "__environ").toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80 ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        ptsTo (pl.symAddr "__environ") dqPtr (leBytes64 envpPtr) ∗
        ptsTo envpPtr dqNull (leBytes64 0#64))) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx0, halign8, hbound⟩
  apply Reaches.pure_left; rintro ⟨henv_align, henv_bound, hsym_align, hsym_bound⟩
  subst hx0
  sym_stack_alloc 48
  sym_steps 6
  sym_call hstrchr
  refine reaches_pure_4th fun hret_s => ?_
  rw [eq_with_x0 _ (rb.x0 + 14#64) hret_s]
  dsimp only [rustBacktraceCStr15, List.cons_append, List.nil_append]
  sym_block
  sym_branch _hbeq14
  · -- `b.eq` taken (`+0x03c`): returns `0#64` directly
    sym_block
    sym_stack_free
    sym_ret
  · -- `b.eq` fallthrough (`+0x024`): checks byte 14 == `0#8` and loads `*__environ = envpPtr`
    sym_block
    sym_branch _henvp_nz
    · -- Taken (`cbnz x19, #28` -> `+0x054`): loads `*envpPtr = 0#64`, `cbz x1, #-36` -> `+0x03c`
      sym_block
      sym_stack_free
      sym_ret
    · -- Fallthrough (`envpPtr == 0#64` -> `+0x03c`)
      sym_block
      sym_stack_free
      sym_ret

/-! ## 2. `std::sys::env::unix::getenv` & `std::panic::get_backtrace_style` -/

/-- Contract for `std::sys::env::unix::getenv` writing `Err/None` sentinel `-1#64` to `outPtr`. -/
@[expose] def unixGetenvEmptySpec (pl : LinkPlacement) (bufPtr outPtr : BitVec 64)
    (dqBuf dqLse dqPtr dqNull : Dfrac) (padByte lseFlag : BitVec 8)
    (outBs : List (BitVec 8)) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x8 = outPtr ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    ptsTo outPtr .full outBs ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ _ =>
    ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
    ptsTo outPtr .full (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames unixGetenvEmptySpec

theorem unix_getenv_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bufPtr outPtr : BitVec 64)
    (dqBuf dqLse dqPtr dqNull : Dfrac) (padByte lseFlag : BitVec 8)
    (outBs : List (BitVec 8)) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id)
      ctx (unixGetenvEmptySpec pl bufPtr outPtr dqBuf dqLse dqPtr dqNull padByte lseFlag outBs envpPtr) := by
  let bpId := rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hldadd4_code : ctx ⊢ CodeAtomLoaded aarch64_ldadd4_relAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hcas4 := AbiCallOk.mono_ctx hcas4_code
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  have hldadd4 := AbiCallOk.mono_ctx hldadd4_code
    (aarch64_ldadd4_rel_sym_ok (onExit := onExit) dqLse lseFlag 1#32 hplPh.sym_ph_4)
  have hgetenv := getenv_empty_sym_ok (onExit := onExit) bufPtr dqBuf padByte dqPtr dqNull envpPtr hplPh hctx
  have hven1 := hplPh.no_veneers rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x3c
  have hven2 := hplPh.no_veneers rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x54
  have hven3 := hplPh.no_veneers rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0xd8
  have hbp112_align :
      (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64).toNat % 4 = 0 := by
    have ha := hplEx.broken_pipe_align8; have hb := hplEx.broken_pipe_bound
    have hadd :
        (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64).toNat =
        (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id).toNat + 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [unixGetenvEmptySpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x1 = bufPtr ∧ rb.x8 = outPtr ∧
      bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 16 ≤ 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ outBs.length = 24⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 128 ∗
        ptsTo bufPtr dqBuf (rustBacktraceCStr15 ++ [padByte]) ∗
        ptsTo outPtr .full outBs ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
        ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
        EmptyEnviron pl dqPtr dqNull envpPtr)) (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx1, hx8, hbuf_align, hbuf_bound, hout_align, hout_bound, hout_len⟩
  subst hx1 hx8
  have hout_split : ptsTo rb.x8 .full outBs =
      (ptsTo rb.x8 .full (outBs.take 8) ∗ ptsTo (rb.x8 + 8#64) .full (outBs.drop 8)) := by
    conv => lhs; rw [← List.take_append_drop 8 outBs]
    rw [ptsTo_append (by rw [List.length_take, List.length_drop]; omega)]
    rw [List.length_take_of_le (by omega)]
  have htake8_len : (outBs.take 8).length = 8 := List.length_take_of_le (by omega)
  rw [hout_split]
  sym_stack_alloc 48
  sym_steps 15
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  sym_call hcas4
  refine reaches_pure_4th fun ⟨hret_cas, _⟩ => ?_
  rw [eq_with_x0 _ 0#64 hret_cas]
  sym_steps 5
  sym_call hgetenv
  refine reaches_pure_4th fun hret_env => ?_
  rw [eq_with_x0 _ 0#64 hret_env]
  sym_steps 7
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  sym_call hldadd4
  refine reaches_pure_4th fun ⟨hret_ld, _⟩ => ?_
  rw [eq_with_x0 _ 1#64 hret_ld]
  sym_steps 8
  sym_stack_free
  have hld_zero : (1#32 + BitVec.truncate 32 0xffffffffffffffff#64) = 0#32 := by decide
  rw [hld_zero]
  refine reaches_merge_ptsTo rb.x8 (leBytes64 0xffffffffffffffff#64) (outBs.drop 8)
    (by simp only [List.length_drop]; change 8 + (outBs.length - 8) ≤ 2 ^ 64; omega)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_ret

/-- Contract for `std::panic::get_backtrace_style()` transitioning `SHOULD_CAPTURE: 0#8 -> 3#8`
and returning `x0 = 2#64` (`BacktraceStyle::Off` / disabled note path). -/
@[expose] def getBacktraceStyleSpec (pl : LinkPlacement) (dqLse dqPtr dqNull : Dfrac)
    (lseFlag : BitVec 8) (envpPtr : BitVec 64) : AbiSpec where
  stackNeed := 592
  pre := fun _ =>
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 2#32⌝ ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 3#8 ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id + 120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr

#derive_abi_frames getBacktraceStyleSpec

/-- Reclaim any initialized `.full` stack slice back into `ptsToUninit addr bs.length`. -/
theorem reaches_uninit_full {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ptsToUninit addr bs.length ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full addr bs))
      (bupd_frame_r _ R)))
    hk

theorem get_backtrace_style_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dqLse dqPtr dqNull : Dfrac)
    (lseFlag : BitVec 8) (envpPtr : BitVec 64)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_style")
      ctx (getBacktraceStyleSpec pl dqLse dqPtr dqNull lseFlag envpPtr) := by
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hro_267 : ctx ⊢ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.id)
      .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.bytes :=
    Entails.trans hctx (Entails.trans
      (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
      (roDataAtomLoaded_noRelocs (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom) (pl := pl)))
  have hcas1_code : ctx ⊢ CodeAtomLoaded aarch64_cas1_relaxAtom pl :=
    Entails.trans hctx (by unfold PanicHookLoadedCtx PanicHookChunk2; sep_cancel)
  have hsub_ctx :
      (ctx ∗ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.id)
        .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.bytes) ⊢ ctx :=
    AtomSep.sepConj_elim_left _ _
  have hcode' :
      (ctx ∗ ptsTo (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.id)
        .discarded lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom.bytes) ⊢
        CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl :=
    Entails.trans hsub_ctx hcode
  have hcas1 := AbiCallOk.mono_ctx hsub_ctx (AbiCallOk.mono_ctx hcas1_code
    (aarch64_cas1_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#8 hplPh.sym_ph_6))
  have hven_cstr := hplPh.no_veneers rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id 0x50
  have hven_env := hplPh.no_veneers rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id 0x74
  have hven_cas := hplPh.no_veneers rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id 0x100
  rw [hplPh.sym_ph_11]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [getBacktraceStyleSpec]
  apply Reaches.with_ctx_ptsTo_discarded hro_267
  sym_stack_alloc 464
  sym_steps 4
  have hs_nat : (rb.sp - 464#64).toNat = rb.sp.toNat - 464 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 464 ≤ rb.sp.toNat; exact hsp_bound)
  have hs_align16 : (rb.sp - 464#64).toNat % 16 = 0 := by omega
  have hs_bound : (rb.sp - 464#64).toNat + 464 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have hs24_align : ((rb.sp - 464#64) + 24#64).toNat % 8 = 0 := by
    have hadd : ((rb.sp - 464#64) + 24#64).toNat = (rb.sp - 464#64).toNat + 24 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have hs408_align : ((rb.sp - 464#64) + 408#64).toNat % 8 = 0 := by
    have hadd : ((rb.sp - 464#64) + 408#64).toNat = (rb.sp - 464#64).toNat + 408 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  have hsplit_432 : ptsToUninit (rb.sp - 464#64) 432 =
      (ptsToUninit (rb.sp - 464#64) 24 ∗ ptsToUninit ((rb.sp - 464#64) + 24#64) 16 ∗
        ptsToUninit ((rb.sp - 464#64) + 40#64) 368 ∗ ptsToUninit ((rb.sp - 464#64) + 408#64) 24) := by
    rw [ptsToUninit_add (m := 24) (n := 408) (by omega),
      ptsToUninit_add (addr := (rb.sp - 464#64) + 24#64) (m := 16) (n := 392) (by omega),
      ptsToUninit_add (addr := (rb.sp - 464#64) + 24#64 + 16#64) (m := 368) (n := 24) (by omega)]
    have h40 : (rb.sp - 464#64) + 24#64 + 16#64 = (rb.sp - 464#64) + 40#64 := by rw [BitVec.add_assoc]; rfl
    have h408 : (rb.sp - 464#64) + 40#64 + 368#64 = (rb.sp - 464#64) + 408#64 := by rw [BitVec.add_assoc]; rfl
    rw [h40, h408]
  refine reaches_mat_uninit (rb.sp - 464#64) 24 (by rw [hsplit_432]; sep_cancel; exact Entails.rfl) fun outBs houtBs => ?_
  refine reaches_mat_uninit ((rb.sp - 464#64) + 24#64) 16 (by sep_cancel; exact Entails.rfl) fun bufBs hbufBs => ?_
  rcases bufBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨padByte, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hbufBs; done)
  sym_block
  dsimp only [AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
    leBytes64, List.take, List.drop, List.cons_append, List.nil_append]
  have hcstr := AbiCallOk.mono_ctx hsub_ctx (cstr_from_bytes_with_nul_15_sym_ok (onExit := onExit)
    ((rb.sp - 464#64) + 24#64) ((rb.sp - 464#64) + 408#64) .full hplPh hctx)
  have h408_eq : (rb.sp - 464#64) + 432#64 - 24#64 = (rb.sp - 464#64) + 408#64 := by
    apply BitVec.eq_of_toNat_eq
    have h432 : ((rb.sp - 464#64) + 432#64).toNat = (rb.sp - 464#64).toNat + 432 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h408 : ((rb.sp - 464#64) + 408#64).toNat = (rb.sp - 464#64).toNat + 408 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h432]; change 24 ≤ (rb.sp - 464#64).toNat + 432; omega),
      h432, h408]
    change (rb.sp - 464#64).toNat + 432 - 24 = (rb.sp - 464#64).toNat + 408; omega
  have hbuf16_eq : ptsTo ((rb.sp - 464#64) + 24#64) .full (rustBacktraceCStr15 ++ [padByte]) =
      (ptsTo ((rb.sp - 464#64) + 24#64) .full rustBacktraceCStr15 ∗
        ptsTo ((rb.sp - 464#64) + 39#64) .full [padByte]) := by
    rw [ptsTo_append (by change 15 + 1 ≤ 2 ^ 64; omega)]
    have h39 : (rb.sp - 464#64) + 24#64 + BitVec.ofNat 64 rustBacktraceCStr15.length =
        (rb.sp - 464#64) + 39#64 := by
      change (rb.sp - 464#64) + 24#64 + 15#64 = (rb.sp - 464#64) + 39#64
      rw [BitVec.add_assoc]; rfl
    rw [h39]
  rw [h408_eq]
  -- Split `16`B `[s+24..s+40)` into `15 + 1` for `cstr_from_bytes_with_nul_15_sym_ok`
  have h16_eq :
      ∀ (l : List (BitVec 8)), l = rustBacktraceCStr15 ++ [padByte] →
        ptsTo ((rb.sp - 464#64) + 24#64) .full l =
          (ptsTo ((rb.sp - 464#64) + 24#64) .full rustBacktraceCStr15 ∗
            ptsTo ((rb.sp - 464#64) + 39#64) .full [padByte]) := by
    intro l hl; rw [hl, hbuf16_eq]
  conv =>
    arg 3
    rw [h16_eq _ (by
      simp only [lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom, rustBacktraceCStr15,
        word64OfBytesLE, word32OfBytesLE, List.getD, Nat.reduceAdd,
        List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append, List.cons.injEq, and_true]
      decide)]
  sym_call hcstr
  sym_block
  refine reaches_merge_ptsTo ((rb.sp - 464#64) + 24#64) rustBacktraceCStr15 [padByte]
    (by change 15 + 1 ≤ 2 ^ 64; omega)
    (by
      have h39 : (rb.sp - 464#64) + 24#64 + BitVec.ofNat 64 rustBacktraceCStr15.length =
          (rb.sp - 464#64) + 39#64 := by
        change (rb.sp - 464#64) + 24#64 + 15#64 = (rb.sp - 464#64) + 39#64
        rw [BitVec.add_assoc]; rfl
      rw [h39]; sep_cancel; exact Entails.rfl) ?_
  have huenv := AbiCallOk.mono_ctx hsub_ctx (unix_getenv_empty_atom_ok (onExit := onExit)
    ((rb.sp - 464#64) + 24#64) (rb.sp - 464#64) .full dqLse dqPtr dqNull
    padByte lseFlag outBs envpPtr hplPh hplEx hctx)
  sym_call huenv
  sym_block
  sym_call hcas1
  rw [← AtomSep.sepConj_assoc (P := ctx)]
  refine reaches_pure_4th fun ⟨hret_cas1, _⟩ => ?_
  rw [eq_with_x0 _ 0#64 hret_cas1]
  have hfold_pair : ∀ (a b : BitVec 64),
      [BitVec.extractLsb' 0 8 a, BitVec.extractLsb' 8 8 a,
        BitVec.extractLsb' 16 8 a, BitVec.extractLsb' 24 8 a,
        BitVec.extractLsb' 32 8 a, BitVec.extractLsb' 40 8 a,
        BitVec.extractLsb' 48 8 a, BitVec.extractLsb' 56 8 a,
        BitVec.extractLsb' 0 8 b, BitVec.extractLsb' 8 8 b,
        BitVec.extractLsb' 16 8 b, BitVec.extractLsb' 24 8 b,
        BitVec.extractLsb' 32 8 b, BitVec.extractLsb' 40 8 b,
        BitVec.extractLsb' 48 8 b, BitVec.extractLsb' 56 8 b] = leBytes64 a ++ leBytes64 b :=
    fun _ _ => rfl
  rw [hfold_pair rb.x29 rb.x30, hfold_pair rb.x28 rb.x19]
  sym_steps 6
  have hout_len24 : (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8).length = 24 := by
    simp only [List.length_append, List.length_drop]; change 8 + (outBs.length - 8) = 24; omega
  refine reaches_uninit_full (rb.sp - 464#64) (leBytes64 0xffffffffffffffff#64 ++ outBs.drop 8)
    (by sep_cancel; exact Entails.rfl) ?_
  rw [hout_len24]
  dsimp only [ptsToU64]
  sym_stack_free
  sym_ret

end LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
