/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.LinkPanicHook
public import LibsignalBinary.Proofs.Cli.LinkPanicHookEnv
public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.ABI.FrameAuto

/-!
# Banner-Unrestricted Static-String `panic_fmt` → `SIGABRT` (`Tier1b.PanicFmtAny`)

Generalizes `LibsignalBinary.Proofs.Cli.LinkPanicHook.panic_with_hook_sym_ok` and
`panic_fmt_to_closure0` to arbitrary static panic messages (`StaticStrPayload`, zero heap
allocation) without requiring `panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners`.
Used by `Bug17` (`synthetic-pre-abort-stdout-exfil`), whose injected `panic!("pre-abort stdout exfiltration")`
prints a custom banner before terminating with `SIGABRT` (`signal = some 6`).
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1b.PanicFmtAny

open Arm64 Arm64.Process
open AtomSep (
  AbiSpec AbiCallOk BssDataAtomInit CalleeSavedPreserved CodeAtomLoaded Dfrac Entails
  GotSlotFrozen MachineRegs RWDataAtomInit RODataAtomLoaded Reaches SepPersistent SepProp
  StackBelow emp fsEntries ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append
  ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj_assoc
  sepConj_elim_left sepExists_elim sepExists_intro sepExists_sepConj_left sigActionsOwn
  sigMaskOwn sigPendingOwn stderrStream stdoutStream tpidrOwn
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (
  RustStdPanicAbortCtx aarch64Cas4AcqSpec aarch64Cas4AcqSpec_frameX16
  aarch64Cas4AcqSpec_frameX30 aarch64_cas4_acqAtom aarch64_cas4_acq_sym_ok
  lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom
  rustPanicSpec rust_panic_ok_of_ctx sigabrtAbortPre
)
open LibsignalBinary.Proofs.Runtime.Defs (
  endShortBacktraceSym panicFmtSym panicWithHookSym rustBeginUnwindSym
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookChunk0 PanicHookChunk4 PanicHookChunk6 PanicHookLoadedCtx PanicHookPlacement
  PanicHookWritableInit PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Generated.PanicHook (
  rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom
  rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom
  rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom
  rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom
  rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
  rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom
)
open LibsignalBinary.Generated.Runtime (
  lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom
  lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom
  rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom
  rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom
  rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom
  rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom
  rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraCtx PanicHookExtraPlacement isZeroSlowPathSym tlsLocalPanicCountSym
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (
  exec_abi_tail_jump intro_pure_in_tail_pre step_atom_call_blr
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt3 (locDataRes panicLocationAt_unpack)
open LibsignalBinary.Proofs.Cli.LinkPanicHookHook (
  payloadAsStrSpec payload_as_str_static_sym_ok reaches_eq_sub
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookPayload (
  align8_add reaches_pull_exists_raw reaches_pull_pure_after_regs rodata_slot_both
  staticStrPayloadGetSpec static_str_payload_get_atom_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (
  isZeroSlowPathSpec outlined59UnlockSpec outlined59UnlockSpec_frameX16
  outlined59UnlockSpec_frameX30 outlined_59_rwlock_unlock_ok panicCountIncreaseSpec
  panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30 panic_count_increase_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHook1 (
  blr_regs_x01 bv_add_add_c bv_add_sub_c hookLockGlobals reaches_drop_3rd reaches_drop_4th
  reaches_drop_ctx_ro reaches_ent_sub reaches_with_pers reaches_with_ro_bytes
  reaches_with_ro_slot ro_bounds_from_ctx sp_sub_al8 sp_sub_al16 sp_sub_off_al8
  sp_sub_off_bnd split_pair_u64
)
open LibsignalBinary.Proofs.Cli.LinkPanicHook (
  defaultHookSpec defaultHookSpec_frameX16 defaultHookSpec_frameX30 default_hook_sym_ok
  payGetSpec payGetSpec_frameX30 firstPanic_init_ptsTo split_zero_bytes
)

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  defaultHookSpec_frameX16 defaultHookSpec_frameX30
  outlined59UnlockSpec_frameX16 outlined59UnlockSpec_frameX30
  panicCountIncreaseSpec_frameX16 panicCountIncreaseSpec_frameX30

private def splitSegs (f : BitVec 64 → Nat → SepProp) (s : BitVec 64) : List Nat → SepProp
  | [] => emp
  | [n] => f s n
  | n :: rest => f s n ∗ splitSegs f (s + BitVec.ofNat 64 n) rest

private theorem splitSegs_eq (f : BitVec 64 → Nat → SepProp)
    (hadd : ∀ s m n, m + n ≤ 2 ^ 64 → f s (m + n) = f s m ∗ f (s + BitVec.ofNat 64 m) n)
    (s : BitVec 64) : ∀ (ns : List Nat) (N : Nat), ns.sum = N → N ≤ 2 ^ 64 → ns ≠ [] →
      f s N = splitSegs f s ns
  | [], _, _, _, hne => absurd rfl hne
  | [n], _, hsum, _, _ => by simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum; subst hsum; rfl
  | n :: m :: rest, _, hsum, hle, _ => by
    simp only [List.sum_cons] at hsum
    rw [← hsum, hadd s n (m + rest.sum) (by omega),
        splitSegs_eq f hadd (s + BitVec.ofNat 64 n) (m :: rest) (m + rest.sum)
          (by simp [List.sum_cons]) (by omega) (by simp)]
    rfl

private theorem split_pwh_144 (s : BitVec 64) :
    ptsToUninit s 144 =
      (ptsToUninit s 8 ∗ ptsToUninit (s + 8#64) 8 ∗ ptsToUninit (s + 16#64) 16 ∗
       ptsToUninit (s + 32#64) 16 ∗ ptsToUninit (s + 48#64) 16 ∗ ptsToUninit (s + 64#64) 8 ∗
       ptsToUninit (s + 72#64) 1 ∗ ptsToUninit (s + 73#64) 1 ∗ ptsToUninit (s + 74#64) 6 ∗
       ptsToUninit (s + 80#64) 16 ∗ ptsToUninit (s + 96#64) 8 ∗ ptsToUninit (s + 104#64) 8 ∗
       ptsToUninit (s + 112#64) 16 ∗ ptsToUninit (s + 128#64) 16) := by
  have h := splitSegs_eq ptsToUninit (fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h)
    s [8, 8, 16, 16, 16, 8, 1, 1, 6, 16, 8, 8, 16, 16] 144 (by decide) (by decide) (by simp)
  simpa only [splitSegs, BitVec.add_assoc, BitVec.reduceAdd] using h

private theorem reorg_1_2_to_2_1 (s a b c : BitVec 64) :
    (ptsTo s .full (leBytes64 a) ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) =
      (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) := by
  rw [ptsTo_append (addr := s + 8#64) (dq := .full) (bs1 := leBytes64 b) (bs2 := leBytes64 c) (by simp),
      show BitVec.ofNat 64 (leBytes64 b).length = 8#64 from rfl, bv_add_add_c s 8#64 8#64 16#64,
      ← sepConj_assoc, ← show BitVec.ofNat 64 (leBytes64 a).length = 8#64 from rfl,
      ← ptsTo_append (addr := s) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)]

private theorem reorg_2_1_to_1_2 (s a b c : BitVec 64) :
    (ptsTo s .full (leBytes64 a ++ leBytes64 b) ∗ ptsTo (s + 16#64) .full (leBytes64 c)) =
      (ptsToU64 s .full a ∗ ptsTo (s + 8#64) .full (leBytes64 b ++ leBytes64 c)) :=
  (reorg_1_2_to_2_1 s a b c).symm

private theorem and32_ff_eq_two {x : BitVec 64} (h : x.truncate 8 = 2#8) :
    ((x.truncate 32).zeroExtend 64 &&& 1095216660735#64).truncate 32 = 2#32 := by
  have hm : ∀ k : Fin 32, (1095216660735#64).getLsbD k.val = decide (k.val < 8) := by decide
  have hr8 : ∀ k : Fin 8, (2#8).getLsbD k.val = (2#32).getLsbD k.val := by decide
  have hr32 : ∀ k : Fin 32, ¬ k.val < 8 → (2#32).getLsbD k.val = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, show i < 64 by omega, decide_true, Bool.true_and, hm ⟨i, hi⟩]
  by_cases hlt : i < 8
  · have hx8 := congrArg (fun v : BitVec 8 => v.getLsbD i) h
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and] at hx8
    rw [decide_eq_true hlt, Bool.and_true, hx8, hr8 ⟨i, hlt⟩]
  · rw [decide_eq_false hlt, Bool.and_false, hr32 ⟨i, hi⟩ hlt]

private theorem ptsTo_zero_eq_segs (s : BitVec 64) (ns : List Nat) (N : Nat)
    (hsum : ns.sum = N) (hle : N ≤ 2 ^ 64) (hne : ns ≠ []) :
    ptsTo s .full (List.replicate N 0#8) = splitSegs (fun a n => ptsTo a .full (List.replicate n 0#8)) s ns :=
  splitSegs_eq (fun a n => ptsTo a .full (List.replicate n 0#8)) (fun a m n h => split_zero_bytes a m n h) s ns N hsum hle hne

private theorem unpack_abort_globals (pl : LinkPlacement) (tp : BitVec 64)
    (hplPh : PanicHookPlacement pl) :
    (ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl) ⊢
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT")
      .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗
    ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗
    ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id)
      .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64)
      .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id)
      .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      120#64) .full 0#8 := by
  dsimp only [PanicHookWritableInit, BssDataAtomInit]
  have htp24 := ptsTo_zero_eq_segs (tp + 0x40#64) [8, 1, 7, 8] 24 (by decide) (by decide) (by simp)
  have hhk24 := ptsTo_zero_eq_segs (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id)
    [4, 4, 8, 8] 24 (by decide) (by decide) (by simp)
  have hlk8 := ptsTo_zero_eq_segs
    (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id)
    [4, 1, 3] 8 (by decide) (by decide) (by simp)
  have hbp124 := ptsTo_zero_eq_segs
    (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id)
    [16, 8, 88, 4, 4, 1, 3] 124 (by decide) (by decide) (by simp)
  dsimp only [splitSegs] at htp24 hhk24 hlk8 hbp124
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at htp24 hhk24 hlk8 hbp124
  rw [hplPh.sym_global_panic_count,
    show rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.size = 8 from rfl,
    show rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.size = 1 from rfl,
    show rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.size = 24 from rfl,
    show rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.size = 1 from rfl,
    show rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.size = 8 from rfl,
    show rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.size = 124 from rfl,
    htp24, hhk24, hlk8, hbp124]
  have hfp := firstPanic_init_ptsTo pl
  dsimp only [ptsToU64, ptsToU32, ptsToU8] at hfp ⊢
  rw [show List.replicate 8 (0#8 : BitVec 8) = leBytes64 0#64 from rfl,
      show List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 from rfl,
      show List.replicate 1 (0#8 : BitVec 8) = [0#8] from rfl]
  sep_cancel
  exact Entails.trans (by sep_cancel; exact Entails.rfl)
    (Entails.trans (sepConj_elim_left _ _) hfp)

@[expose] def panicWithHookCommon (pl : LinkPlacement)
    (getStack : Nat) (tp payPtr payVtable locPtr filePtr envpPtr : BitVec 64)
    (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes outBytes : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (entries : FsPath → Option FsEntry) (payPre : SepProp) (exitProp : Prop) : AbiSpec where
  stackNeed := 144 + Nat.max getStack 1536
  pre := fun rb =>
    ⌜rb.x0 = payPtr ∧ rb.x1 = payVtable ∧ rb.x2 = locPtr ∧
      rb.x3.truncate 32 = 1#32 ∧ rb.x4.truncate 32 = 0#32 ∧
      payPtr.toNat % 8 = 0 ∧ payPtr.toNat + fieldOff + 16 ≤ 2 ^ 64 ∧
      (tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 9 ≤ 2 ^ 64 ∧
      (tp + 0x50#64).toNat % 8 = 0 ∧ (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 ∧
      locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
      filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      exitProp⌝ ∗
    payPre ∗ locDataRes locPtr filePtr fileBytes line col ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT")
      .full 0#64 ∗
    ptsToU64 (tp + 0x40#64) .full 0#64 ∗ ptsToU8 (tp + 0x48#64) .full 0#8 ∗
    ptsToU64 (tp + 0x50#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id) .full 0#32 ∗
    ptsToU64 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id + 8#64) .full 0#64 ∗
    ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
    ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id)
      .full 0#8 ∗
    ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64)
      .full poisonByte ∗
    ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id)
      .full 1#8 ∗
    ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      16#64) .full 0#64 ∗
    ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      112#64) .full 0#32 ∗
    ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
      120#64) .full 0#8 ∗
    EmptyEnviron pl dqPtr dqNull envpPtr ∗ ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
    sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries
  post := fun _ _ => ⌜False⌝

/-- Exact-banner `panic_with_hook` contract: terminates with `SIGABRT` (`signal = some 6`)
writing `banner` to stderr. -/
abbrev panicWithHookBannerSpec (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (getStack : Nat) (tp payPtr payVtable locPtr filePtr envpPtr : BitVec 64)
    (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes outBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (entries : FsPath → Option FsEntry) (payPre : SepProp) : AbiSpec :=
  panicWithHookCommon pl getStack tp payPtr payVtable locPtr filePtr envpPtr fieldOff
    dqLse dqPtr dqNull dqTid dqFs lseFlag poisonByte fileBytes outBytes line col acts mask
    entries payPre
    (∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
               stderr := banner, fs := fs })

#derive_abi_frames panicWithHookCommon

private def pwhDhTail (pl : LinkPlacement) (locPtr filePtr envpPtr : BitVec 64)
    (dqPtr dqNull : Dfrac) (poisonByte : BitVec 8) (fileBytes : List (BitVec 8))
    (line col : BitVec 32) : SepProp :=
  locDataRes locPtr filePtr fileBytes line col ∗
  ptsToU8 (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id) .full 0#8 ∗
  ptsToU8 (pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id) .full 0#8 ∗
  ptsToU32 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id) .full 0#32 ∗
  ptsToU8 (pl.atomAddr rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id + 4#64)
    .full poisonByte ∗
  ptsToU8 (pl.atomAddr rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id)
    .full 1#8 ∗
  ptsToU64 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
    16#64) .full 0#64 ∗
  ptsToU32 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
    112#64) .full 0#32 ∗
  ptsToU8 (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom.id +
    120#64) .full 0#8 ∗
  EmptyEnviron pl dqPtr dqNull envpPtr ∗ stderrStream []

private def pwhAbortTail (tp : BitVec 64) (dqTid dqFs : Dfrac) (outBytes : List (BitVec 8))
    (acts : BitVec 32 → SigAction) (mask : BitVec 64) (entries : FsPath → Option FsEntry) :
    SepProp :=
  ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
  sigPendingOwn 0#64 ∗ stdoutStream outBytes ∗ fsEntries dqFs entries

private theorem reaches_fold_sub {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R T B Rest : SepProp} {post : BitVec 64 → SepProp}
    (hsub : T ⊢ B ∗ Rest) (hcont : Reaches onExit pc (C ∗ R ∗ B ∗ Rest) post) :
    Reaches onExit pc (C ∗ R ∗ T) post :=
  reaches_ent_sub hsub Entails.rfl hcont

set_option maxRecDepth 8000 in
theorem panic_with_hook_banner_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (getStack : Nat) (tp payPtr payVtable getFn anyVtable locPtr filePtr envpPtr : BitVec 64)
    (fieldOff : Nat) (dqLse dqPtr dqNull dqTid dqFs mdq : Dfrac) (lseFlag poisonByte : BitVec 8)
    (fileBytes msgBytes outBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (entries : FsPath → Option FsEntry) (payPre : SepProp)
    (hban : panicBannerBytes fileBytes line col msgBytes = banner)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64))
    (hvtable_40 : ctx ⊢ ⌜(payVtable + 40#64).toNat % 8 = 0⌝ ∗
      ptsTo (payVtable + 40#64) .discarded (leBytes64 getFn))
    (hget : AbiCallOk onExit getFn ctx (payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre))
    (hpay_as_str : ∀ msgPtr, AbiCallOk onExit
      (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str") ctx
      (payloadAsStrSpec payPtr anyVtable msgPtr (BitVec.ofNat 64 msgBytes.length) .full fieldOff)) :
    AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx
      (panicWithHookBannerSpec onExit pl getStack tp payPtr payVtable locPtr filePtr envpPtr
        fieldOff dqLse dqPtr dqNull dqTid dqFs lseFlag poisonByte fileBytes outBytes banner line col
        acts mask entries payPre) := by
  change AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hook") _ _
  rw [hplPh.sym_ph_8]
  let pwhAtom := rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom
  have hcode : ctx ⊢ CodeAtomLoaded pwhAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk0; sep_cancel)
  have hgot_hook : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk6; sep_cancel)
  have hcas4_code : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hctxPh (by unfold PanicHookLoadedCtx PanicHookChunk4; sep_cancel)
  have hven_inc := hplPh.no_veneers pwhAtom.id 52
  have hven_cas := hplPh.no_veneers pwhAtom.id 108
  have hven_dh := hplPh.no_veneers pwhAtom.id 168
  have hven_u59 := hplPh.no_veneers pwhAtom.id 228
  have hven_rp := hplPh.no_veneers pwhAtom.id 272
  have hhook_al8 := hplPh.hook_align
  dsimp only [pwhAtom] at hcode hven_inc hven_cas hven_dh hven_u59 hven_rp
  have hhook_al4 : (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id).toNat % 4 = 0 := by omega
  have hhook8_al := align8_add _ 8 hhook_al8 rfl (by have := hplPh.hook_bound; omega)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [panicWithHookBannerSpec, panicWithHookCommon]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hw3, hw4, hpay_al, hpay_bnd, htp40_al, htp40_bnd9,
      htp50_al, htp50_bnd, hloc_al, hloc_bnd, hfile_bnd, hact, hmask, hexit⟩ => ?_
  have htp48_bnd : (tp + 0x48#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 8#64 0x48#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 8 < 2 ^ 64)]; omega
  refine reaches_fold_sub
    (B := pwhDhTail pl locPtr filePtr envpPtr dqPtr dqNull poisonByte fileBytes line col ∗
      pwhAbortTail tp dqTid dqFs outBytes acts mask entries)
    (by unfold pwhDhTail pwhAbortTail; sep_cancel; exact Entails.rfl) ?_
  sym_stack_alloc 144; rw [Nat.add_sub_cancel_left]
  have hs_al16 := sp_sub_al16 144 hsp hsp_bound rfl
  have hs8_al := sp_sub_off_al8 144 8 hsp hsp_bound rfl rfl (by decide)
  have hs16_al := sp_sub_off_al8 144 16 hsp hsp_bound rfl rfl (by decide)
  have hs24_al := sp_sub_off_al8 144 24 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 144 48 hsp hsp_bound rfl rfl (by decide)
  have hs64_al := sp_sub_off_al8 144 64 hsp hsp_bound rfl rfl (by decide)
  have hs80_al := sp_sub_off_al8 144 80 hsp hsp_bound rfl rfl (by decide)
  have hs96_al := sp_sub_off_al8 144 96 hsp hsp_bound rfl rfl (by decide)
  have hs112_al := sp_sub_off_al8 144 112 hsp hsp_bound rfl rfl (by decide)
  have hs128_al := sp_sub_off_al8 144 128 hsp hsp_bound rfl rfl (by decide)
  have hs48_bnd26 := sp_sub_off_bnd 144 48 26 hsp_bound (by decide)
  have hs72_bnd1 := sp_sub_off_bnd 144 72 1 hsp_bound (by decide)
  have hs73_bnd1 := sp_sub_off_bnd 144 73 1 hsp_bound (by decide)
  (conv => arg 3; rw [split_pwh_144 (rb.sp - 144#64)])
  sym_steps 13; rw [hx0, hx1, hx2, hw3, hw4]; refine reaches_with_pers htp ?_
  let ctx_tp := ctx ∗ tpidrOwn .discarded tp
  have hcode_tp : ctx_tp ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom pl :=
    Entails.trans (sepConj_elim_left ctx _) hcode
  have hinc := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _)
    (panic_count_increase_sym_ok (onExit := onExit) tp dqLse lseFlag hplPh hplRt hplEx hctxPh hctxRt)
  sym_call hinc; refine reaches_drop_ctx_ro ?_; refine reaches_pure_4th fun hw0_inc => ?_
  sym_steps 2; rw [and32_ff_eq_two hw0_inc]; sym_branch hbne_inc <;> try (exfalso; simp at hbne_inc; done)
  dsimp only [ptsToU32, ptsToU64, ptsToU8]; sym_steps 3
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
    pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  sym_steps 2; sym_branch hbhs_hk <;> try (exfalso; simp at hbhs_hk; done)
  sym_steps 4
  rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
    pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15]
  have hcas4 := AbiCallOk.mono_ctx hcas4_code
    (aarch64_cas4_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#32 hplEx.sym_cas4_acq)
  dsimp only [aarch64Cas4AcqSpec, ptsToU8, ptsToU32] at hcas4; sym_call hcas4
  (conv => arg 3; rw [show (if (0#32 == BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = true
    then BitVec.truncate 32 0#64 + BitVec.truncate 32 1#64 else 0#32) = 1#32 from rfl])
  refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
  sym_step; sym_branch hbne_cas <;> try (exfalso; simp [hx0_cas] at hbne_cas; done)
  sym_step; sym_branch hcbnz_hk <;> try (exfalso; simp at hcbnz_hk; done)
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (reorg_1_2_to_2_1 ((rb.sp - 144#64) + 8#64) payPtr payVtable locPtr) ?_
  rw [bv_add_add_c (rb.sp - 144#64) 8#64 16#64 24#64]
  refine reaches_with_ro_slot hvtable_40 fun _ => ?_; sym_steps 3; refine reaches_drop_3rd ?_
  refine step_atom_call_blr (R := ?R_blr1) (off := 140) (rn := .gpr 8#5)
    (cap := Nat.max getStack 1536)
    (spec := payGetSpec getStack payPtr anyVtable fieldOff mdq msgBytes payPre)
    (hfx30 := payGetSpec_frameX30 _ _ _ _ _ _ _)
    (hpre_perm := ?hpre_blr1) (hcode := hcode) (htarget := rfl)
    (hsp := hs_al16) (hcap := Nat.le_max_left _ _) (hok := hget) (hcont := ?hk_blr1)
  case hpre_blr1 =>
    dsimp only [payGetSpec]; exact intro_pure_in_tail_pre rfl (by sep_cancel; exact Entails.rfl)
  case hk_blr1 =>
    intro rb_get hcs_get; dsimp only [payGetSpec]; (conv => arg 3; rw [sepConj_assoc ⌜_⌝])
    refine reaches_pure_4th fun ⟨hx0_get, hx1_get⟩ => ?_
    refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun msgPtr => ?_
    refine reaches_pull_exists_raw SepProp (by sep_cancel; exact Entails.rfl) fun _payPost => ?_
    refine reaches_pull_pure_after_regs fun hmsg_bnd => ?_
    rw [blr_regs_x01 hcs_get hx0_get hx1_get]; dsimp only; sym_steps 6
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 32#64 48#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 16#64 64#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 8#64 72#64]
    try rw [bv_add_sub_c (rb.sp - 144#64) 80#64 7#64 73#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xffffffffffffffe0#64 48#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff0#64 64#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff8#64 72#64]
    try rw [bv_add_add_c (rb.sp - 144#64) 80#64 0xfffffffffffffff9#64 73#64]
    refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
      (reorg_2_1_to_1_2 ((rb.sp - 144#64) + 48#64) payPtr anyVtable locPtr) ?_
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64]
    dsimp only [pwhDhTail, ptsToU64, ptsToU32, ptsToU8]
    have hdh := default_hook_sym_ok (onExit := onExit) tp ((rb.sp - 144#64) + 48#64) payPtr
      anyVtable locPtr filePtr msgPtr envpPtr fieldOff .full dqLse dqPtr dqNull .full .full .full
      .full .full mdq lseFlag poisonByte fileBytes msgBytes [] line col h381_ne0 hplPh hplEx
      hctxPh hctxEx htp his_zero (hpay_as_str msgPtr)
    dsimp only [defaultHookSpec, hookLockGlobals, ptsToU64, ptsToU32, ptsToU8] at hdh
    rw [bv_add_add_c (rb.sp - 144#64) 48#64 8#64 56#64,
        bv_add_add_c (rb.sp - 144#64) 48#64 25#64 73#64, List.nil_append] at hdh
    sym_call hdh; sym_step
    have hu59 := outlined_59_rwlock_unlock_ok (onExit := onExit) dqLse lseFlag hplPh hctxPh
    dsimp only [outlined59UnlockSpec, ptsToU8, ptsToU32] at hu59
    rw [show pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" =
      pl.atomAddr rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id from hplPh.sym_ph_15] at hu59
    sym_call hu59; sym_steps 4
    dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
    rw [show pl.symAddr tlsLocalPanicCountSym = 0x40#64 from hplEx.sym_tls_local_panic_count]
    refine reaches_with_pers htp ?_
    have htp48 : (tp + 0x40#64) + 8#64 = tp + 0x48#64 := bv_add_add_c tp 0x40#64 8#64 0x48#64
    sym_steps 3; refine reaches_drop_4th ?_
    sym_branch htbz_u <;> try (exfalso; simp at htbz_u; done)
    sym_steps 2
    have hctx_abort : ctx ⊢ RustStdPanicAbortCtx pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hrp := AbiCallOk.mono_ctx (ctx' := ctx_tp) (sepConj_elim_left ctx _)
      (rust_panic_ok_of_ctx (onExit := onExit) hplRt.panicAbort hctx_abort tp dqTid dqFs acts mask
        outBytes (panicBannerBytes fileBytes line col msgBytes) entries)
    dsimp only [rustPanicSpec, sigabrtAbortPre, ptsToU32] at hrp; refine reaches_with_pers htp ?_
    let AbortRes := pwhAbortTail tp dqTid dqFs outBytes acts mask entries ∗
      stderrStream (panicBannerBytes fileBytes line col msgBytes)
    refine reaches_ent_sub (A := AbortRes)
      (B := ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
        (∀ fs : FsState, fs.entries = entries →
          onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                   stderr := panicBannerBytes fileBytes line col msgBytes, fs := fs })⌝ ∗ AbortRes)
      (by dsimp only [AbortRes]; sep_cancel; exact Entails.rfl)
      (pure_sepConj_intro_left ⟨hact, hmask, fun fs hfs => hban.symm ▸ hexit fs hfs⟩ Entails.rfl) ?_
    dsimp only [AbortRes, pwhAbortTail, ptsToU32]; sym_call hrp; refine reaches_drop_ctx_ro ?_
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-- Exact-banner `SIGABRT` abort precondition for `panic_fmt` (`StaticStrPayload`). -/
@[expose] def PanicHookAbortPreBanner (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (banner : List (BitVec 8)) : SepProp :=
  ∃ₛ (dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
     (outBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
    ⌜(tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                 stderr := banner, fs := fs })⌝ ∗
    ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries

/-- Banner-unrestricted abort precondition for `SIGABRT` via `panic_fmt` (`StaticStrPayload`). -/
@[expose] def PanicHookAbortPreAny (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) : SepProp :=
  ∃ₛ (dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
     (outBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
    ⌜(tp + 0x40#64).toNat % 8 = 0 ∧ (tp + 0x40#64).toNat + 24 ≤ 2 ^ 64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ errBytes fs, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes,
                 stderr := errBytes, fs := fs })⌝ ∗
    ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) ∗
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
    stdoutStream outBytes ∗ stderrStream [] ∗ fsEntries dqFs entries

private def panicHandlerClosure0Spec (hookStack : Nat)
    (closurePtr argsPtr infoPtr a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 64 + hookStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsToU64 closurePtr .full argsPtr ∗
    ptsTo (closurePtr + 8#64) .full (leBytes64 locPtr ++ leBytes64 infoPtr) ∗
    ptsTo argsPtr .full (leBytes64 a0 ++ leBytes64 a1) ∗
    ptsTo (infoPtr + 16#64) .full [1#8, 0#8] ∗ P
  post := fun _ _ => ⌜False⌝

private #derive_abi_frames panicHandlerClosure0Spec

private def esbSpec (hs : Nat) (cp ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec :=
  { stackNeed := 16 + (64 + hs)
    pre := (panicHandlerClosure0Spec hs cp ap ip a0 a1 lp P).pre
    post := fun _ _ => ⌜False⌝ }

private #derive_abi_frames esbSpec

private def rbuSpec (hs : Nat) (ap ip a0 a1 lp : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 48 + (16 + (64 + hs))
  pre := fun rb =>
    ⌜rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧
      ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64⌝ ∗
    ptsTo ip .full (leBytes64 ap ++ leBytes64 lp) ∗
    ptsTo (ip + 16#64) .full [1#8, 0#8] ∗
    ptsTo ap .full (leBytes64 a0 ++ leBytes64 a1) ∗ P
  post := fun _ _ => ⌜False⌝

private #derive_abi_frames rbuSpec

/-- Direct `AbiSpec` for `core::panicking::panic_fmt(a0 @ x0, a1 @ x1, locPtr @ x2)` terminating
via `SIGABRT` (`stackNeed := 192 + hs`). -/
@[expose] def panicFmtArgsSpec (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp) : AbiSpec where
  stackNeed := 192 + hs
  pre := fun rb => ⌜rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr⌝ ∗ P
  post := fun _ _ => ⌜False⌝

#derive_abi_frames panicFmtArgsSpec

private theorem panic_fmt_to_closure0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hs : Nat) (a0 a1 locPtr : BitVec 64) (P : SepProp)
    (hplRt : RuntimePlacement pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hcl0 : ∀ cp ap ip, AbiCallOk onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec hs cp ap ip a0 a1 locPtr P)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (panicFmtArgsSpec hs a0 a1 locPtr P) := by
  have hesb : ∀ cp ap ip, AbiCallOk onExit (pl.symAddr endShortBacktraceSym) ctx
      (esbSpec hs cp ap ip a0 a1 locPtr P) := by
    intro cp ap ip; rw [hplRt.sym_end_short_backtrace]
    have hcode : ctx ⊢ CodeAtomLoaded
        rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_end_short_backtrace; have hc := hcl0 cp ap ip
    apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [esbSpec, panicHandlerClosure0Spec]
    apply Reaches.assert_pure
      (φ := rb.x0 = cp ∧ cp.toNat % 8 = 0 ∧ cp.toNat + 24 ≤ 2 ^ 64 ∧
        ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧ ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64)
      (by sep_frame)
    rintro ⟨_, _, _, _, _, _, _⟩; sym_stack_alloc 16; sym_steps; sym_call hc
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  have hrbu : ∀ ap ip, AbiCallOk onExit (pl.symAddr rustBeginUnwindSym) ctx
      (rbuSpec hs ap ip a0 a1 locPtr P) := by
    intro ap ip; rw [hplRt.sym_rust_begin_unwind]
    have hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl :=
      Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
    have hven := hplRt.ven_rust_begin_unwind
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rbuSpec]
    apply Reaches.assert_pure
      (φ := rb.x0 = ip ∧ ap.toNat % 8 = 0 ∧ ap.toNat + 16 ≤ 2 ^ 64 ∧
        ip.toNat % 8 = 0 ∧ ip.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨rfl, ha_al, ha_bnd, hi_al, hi_bnd⟩; sym_stack_alloc 48
    have hs8_al := sp_sub_off_al8 48 8 hsp hsp_bound rfl rfl (by decide)
    have hs8_bnd := sp_sub_off_bnd 48 8 24 hsp_bound (by decide)
    have hs24_al := sp_sub_off_al8 48 24 hsp hsp_bound rfl rfl (by decide)
    have hs32_al := sp_sub_off_al8 48 32 hsp hsp_bound rfl rfl (by decide)
    sym_steps
    refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
      (reorg_2_1_to_1_2 ((rb.sp - 48#64) + 8#64) ap locPtr rb.x0) ?_
    rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64]
    have he := hesb ((rb.sp - 48#64) + 8#64) ap rb.x0
    dsimp only [esbSpec, panicHandlerClosure0Spec, ptsToU64] at he
    rw [bv_add_add_c (rb.sp - 48#64) 8#64 8#64 16#64] at he
    sym_call he; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  rw [hplRt.sym_panic_fmt]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplRt.ven_panic_fmt
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [panicFmtArgsSpec]
  apply Reaches.assert_pure (φ := rb.x0 = a0 ∧ rb.x1 = a1 ∧ rb.x2 = locPtr) (by sep_frame)
  rintro ⟨rfl, rfl, rfl⟩; sym_stack_alloc 64
  have hs8_al := sp_sub_off_al8 64 8 hsp hsp_bound rfl rfl (by decide)
  have hs8_bnd := sp_sub_off_bnd 64 8 16 hsp_bound (by decide)
  have hs24_al := sp_sub_off_al8 64 24 hsp hsp_bound rfl rfl (by decide)
  have hs24_bnd := sp_sub_off_bnd 64 24 18 hsp_bound (by decide)
  have hs40_al : ((rb.sp - 64#64) + 40#64).toNat % 2 = 0 := by
    have := sp_sub_off_al8 64 40 hsp hsp_bound rfl rfl (by decide); omega
  have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  sym_steps
  have hu := hrbu ((rb.sp - 64#64) + 8#64) ((rb.sp - 64#64) + 24#64)
  dsimp only [rbuSpec] at hu; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64] at hu
  (conv => arg 3; rw [bv_add_add_c (rb.sp - 64#64) 24#64 16#64 40#64,
    show leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
      [1#8, 0#8] from rfl])
  sym_call hu; apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

private theorem lsr1_inline_tag {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 (2 * n + 1) >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
    show 2 ^ 1 = 2 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

private theorem inline_tag_bit0 {n : Nat} (_hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (2 * n + 1)).getLsbD 0 = true := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero, show (0 : Nat) < 64 by decide]

private def staticPayPre (payPtr strPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ptsTo payPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
  ptsTo strPtr .discarded bs

private theorem static_pay_get_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (payPtr strPtr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : strPtr.toNat + bs.length ≤ 2 ^ 64) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      ctx (payGetSpec 0 payPtr (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id)
        0 .discarded bs (staticPayPre payPtr strPtr bs)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [payGetSpec]
  refine exec_abi_tail_jump (rb0 := rb) (cap := 0) (R := staticPayPre payPtr strPtr bs)
    (by dsimp only [staticStrPayloadGetSpec]; sep_perm) ?_ hsp (Nat.le_refl 0)
    (static_str_payload_get_atom_ok payPtr hctxEx) rfl rfl {}
  intro rb' _; dsimp only [staticStrPayloadGetSpec, staticPayPre]; rw [BitVec.add_zero]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ strPtr)
  refine Entails.trans ?_ (sepExists_intro _ emp)
  exact pure_sepConj_intro_left hbnd (by sep_perm)

set_option maxRecDepth 6000 in
private theorem panic_const_closure0_banner_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (hban : panicBannerBytes fileBytes line col msgAtom.bytes = banner)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    ∀ closurePtr argsPtr infoPtr, AbiCallOk onExit
      (pl.atomAddr rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id) ctx
      (panicHandlerClosure0Spec 1680 closurePtr argsPtr infoPtr
        (pl.atomAddr msgAtom.id) (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr
        (PanicLocationAt locPtr fileBytes line col ∗ PanicHookAbortPreBanner onExit pl tp banner)) := by
  intro closurePtr argsPtr infoPtr
  have hcode : ctx ⊢ CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven2 := hplRt.ven_panic_handler_hook2
  have hvt40 := Entails.trans (Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel))
    (rodata_slot_both (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom) (pl := pl)
      (off := 40) (tgt := .atom
        rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id 0))
  simp only [LinkPlacement.targetBase, ptsToU64, BitVec.add_zero] at hvt40
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [panicHandlerClosure0Spec, PanicHookAbortPreBanner]
  refine ro_bounds_from_ctx msgAtom pl hro_msg fun _ hmsg_b48 => ?_
  have hmsg_bnd : (pl.atomAddr msgAtom.id).toNat + msgAtom.bytes.length ≤ 2 ^ 64 :=
    Nat.le_trans (hmsg_sz ▸ hmsg_b48) (by decide)
  apply Reaches.assert_pure
    (φ := rb.x0 = closurePtr ∧ closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 24 ≤ 2 ^ 64 ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      infoPtr.toNat % 8 = 0 ∧ infoPtr.toNat + 18 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨rfl, hcl_al, hcl_bnd, ha_al, ha_bnd, hi_al, hi_bnd⟩
  have hcl8_al := align8_add rb.x0 8 hcl_al rfl (by omega)
  have ha8_al := align8_add argsPtr 8 ha_al rfl (by omega)
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl)
    (panicLocationAt_unpack locPtr fileBytes line col) ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun filePtr => ?_
  refine reaches_pull_pure_after_regs fun ⟨_, hloc_al, hloc_bnd, _, hfile_bnd, _⟩ => ?_
  refine reaches_pull_exists_raw Dfrac (by sep_cancel; exact Entails.rfl) fun dqFs => ?_
  refine reaches_pull_exists_raw (BitVec 32 → SigAction) (by sep_cancel; exact Entails.rfl) fun acts => ?_
  refine reaches_pull_exists_raw (BitVec 64) (by sep_cancel; exact Entails.rfl) fun mask => ?_
  refine reaches_pull_exists_raw (List (BitVec 8)) (by sep_cancel; exact Entails.rfl) fun outBytes => ?_
  refine reaches_pull_exists_raw (FsPath → Option FsEntry) (by sep_cancel; exact Entails.rfl) fun entries => ?_
  refine reaches_pull_pure_after_regs fun ⟨htp40_al, htp40_bnd24, hact, hmask, hexit⟩ => ?_
  have htp50_al : (tp + 0x50#64).toNat % 8 = 0 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64]
    exact align8_add (tp + 0x40#64) 16 htp40_al rfl (by omega)
  have htp50_bnd : (tp + 0x50#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← bv_add_add_c tp 0x40#64 16#64 0x50#64, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (tp + 0x40#64).toNat + 16 < 2 ^ 64)]
    omega
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) (unpack_abort_globals pl tp hplPh) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (split_pair_u64 argsPtr (pl.atomAddr msgAtom.id) _) ?_
  refine reaches_eq_sub (by sep_cancel; exact Entails.rfl)
    (ptsTo_append (addr := infoPtr + 16#64) (dq := .full) (bs1 := [1#8]) (bs2 := [0#8]) (by simp)) ?_
  (conv => arg 3; rw [show BitVec.ofNat 64 [1#8].length = 1#64 from rfl,
    bv_add_add_c infoPtr 16#64 1#64 17#64])
  sym_stack_alloc 64; have hs_al8 := sp_sub_al8 64 hsp hsp_bound rfl
  have hs_bnd16 : (rb.sp - 64#64).toNat + 16 ≤ 2 ^ 64 := by
    simpa [BitVec.add_zero] using sp_sub_off_bnd 64 0 16 hsp_bound (by decide)
  have hs32_al := sp_sub_off_al8 64 32 hsp hsp_bound rfl rfl (by decide)
  have hs48_al := sp_sub_off_al8 64 48 hsp hsp_bound rfl rfl (by decide)
  dsimp only [ptsToU64]; sym_steps 6; sym_branch htbnz
  · sym_steps 9; rw [lsr1_inline_tag hmsg_lt]
    refine reaches_with_ro_bytes hro_msg (hrel := hmsg_rel) (hlen := hmsg_sz) ?_
    refine reaches_ent_sub
      (A := ptsTo (rb.sp - 64#64) .full
          (leBytes64 (pl.atomAddr msgAtom.id) ++ leBytes64 (BitVec.ofNat 64 msgAtom.bytes.length)) ∗
        ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes)
      (B := staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes)
      (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
    refine reaches_with_pers hlse ?_; refine reaches_with_pers henv ?_; refine reaches_with_pers htid ?_
    have hhook := panic_with_hook_banner_ok 0 tp (rb.sp - 64#64)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_124Atom.id)
      (pl.atomAddr rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id)
      (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_567Atom.id) locPtr filePtr envpPtr 0
      .discarded .discarded .discarded .discarded dqFs .discarded lseFlag 0#8
      fileBytes msgAtom.bytes outBytes banner line col acts mask entries
      (staticPayPre (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes)
      hban h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx htp his_zero hvt40
      (static_pay_get_ok (rb.sp - 64#64) (pl.atomAddr msgAtom.id) msgAtom.bytes hmsg_bnd hctxEx)
      (fun mp => payload_as_str_static_sym_ok (rb.sp - 64#64) mp _ .full hplPh hctxPh hctxEx)
    let ctx_hk := ctx ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag ∗
      ptsTo (pl.atomAddr msgAtom.id) .discarded msgAtom.bytes ∗
      PanicLocationAt locPtr fileBytes line col
    have hcode_hk : ctx_hk ⊢
        CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl :=
      Entails.trans (sepConj_elim_left ctx _) hcode
    dsimp only [panicWithHookBannerSpec, panicWithHookCommon, ptsToU64] at hhook
    sym_call (AbiCallOk.mono_ctx (ctx' := ctx_hk) (sepConj_elim_left ctx _) hhook)
    apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim
  · rw [inline_tag_bit0 hmsg_lt] at htbnz; simp at htbnz

/-- Exact-banner `core::panicking::panic_fmt` contract for any inline static string. -/
theorem panic_fmt_static_banner_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes banner : List (BitVec 8)) (line col : BitVec 32)
    (hban : panicBannerBytes fileBytes line col msgAtom.bytes = banner)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx
      (panicFmtArgsSpec 1680 (pl.atomAddr msgAtom.id)
        (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr
        (PanicLocationAt locPtr fileBytes line col ∗ PanicHookAbortPreBanner onExit pl tp banner)) :=
  panic_fmt_to_closure0 1680 (pl.atomAddr msgAtom.id)
    (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr
    (PanicLocationAt locPtr fileBytes line col ∗ PanicHookAbortPreBanner onExit pl tp banner)
    hplRt hctxRt
    (panic_const_closure0_banner_ok msgAtom tp envpPtr locPtr lseFlag fileBytes banner line col
      hban hro_msg hmsg_rel hmsg_lt hmsg_sz h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx
      htp htid hlse henv his_zero)

/-- Top-level banner-unrestricted `core::panicking::panic_fmt` contract for any inline static
string (`a0 = pl.atomAddr msgAtom.id`, `a1 = 2 * msgAtom.bytes.length + 1`, `locPtr` holding
`PanicLocationAt locPtr fileBytes line col`, `stackNeed := 1872`, zero heap allocation). -/
theorem panic_fmt_static_any_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (msgAtom : ObjDataAtom) (tp envpPtr locPtr : BitVec 64) (lseFlag : BitVec 8)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32)
    (hro_msg : ctx ⊢ RODataAtomLoaded msgAtom pl) (hmsg_rel : msgAtom.relocs = [])
    (hmsg_lt : msgAtom.bytes.length < 2 ^ 63) (hmsg_sz : msgAtom.bytes.length = msgAtom.size)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxRt : ctx ⊢ RuntimeLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicFmtSym) ctx
      (panicFmtArgsSpec 1680 (pl.atomAddr msgAtom.id)
        (BitVec.ofNat 64 (2 * msgAtom.bytes.length + 1)) locPtr
        (PanicLocationAt locPtr fileBytes line col ∗ PanicHookAbortPreAny onExit pl tp)) := by
  have hent : PanicHookAbortPreAny onExit pl tp ⊢
      PanicHookAbortPreBanner onExit pl tp (panicBannerBytes fileBytes line col msgAtom.bytes) := by
    unfold PanicHookAbortPreAny PanicHookAbortPreBanner
    refine sepExists_elim fun dqFs => sepExists_elim fun acts => sepExists_elim fun mask =>
      sepExists_elim fun outBytes => sepExists_elim fun entries =>
        pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ dqFs)
    refine Entails.trans ?_ (sepExists_intro _ acts)
    refine Entails.trans ?_ (sepExists_intro _ mask)
    refine Entails.trans ?_ (sepExists_intro _ outBytes)
    refine Entails.trans ?_ (sepExists_intro _ entries)
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, fun fs hfs => h5 _ fs hfs⟩ Entails.rfl
  refine AbiCallOk.conseq (by exact Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (panic_fmt_static_banner_ok msgAtom tp envpPtr locPtr lseFlag fileBytes
      (panicBannerBytes fileBytes line col msgAtom.bytes) line col rfl
      hro_msg hmsg_rel hmsg_lt hmsg_sz h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx
      htp htid hlse henv his_zero)
  · dsimp only [panicFmtArgsSpec]
    exact AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono Entails.rfl hent)
  · exact Entails.rfl

end BugInjection.Proofs.Computational.Tier1b.PanicFmtAny
