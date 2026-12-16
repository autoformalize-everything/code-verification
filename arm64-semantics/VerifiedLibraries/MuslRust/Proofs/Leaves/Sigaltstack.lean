/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

/-!
# `sigaltstack` (`MuslRust` GCC Leaf Proof)

Verifies `sigaltstackAtom` (`108` B, `16`-byte local stack frame + `32`-byte `__syscall_ret`
frame = `stackNeed := 48`) via ProofLib V4 (`IoSyscallsV4`) against layout-generic `AbiSpec`
contracts covering:
1. `sigaltstackQueryNullSpec`: `sigaltstack(NULL, NULL)` query (`ss = 0`, `oss = 0`).
2. `sigaltstackQueryUossSpec`: `sigaltstack(NULL, oss)` query (`ss = 0`, `oss ≠ 0`).
3. `sigaltstackSetNullSpec`: `sigaltstack(ss, NULL)` install (`SS_ONSTACK = 0`, `ss_size ≥ 0x1800`)
   or disable (`SS_DISABLE = 2`).
4. `sigaltstackSetUossSpec`: `sigaltstack(ss, oss)` install or disable writing previous `stack_t`.
5. `sigaltstackDisablePadSpec`: `sigaltstack(&{0, SS_DISABLE, pad4, stackSz}, NULL)` with
   uninitialized 4-byte struct padding.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4

/-! ## 1. Public Contracts -/

public section

/-- User-space and kernel validity for `musl`'s `sigaltstack(uss, uoss)` (`uss ≠ 0`) on AArch64:
    - `ussBs` is 24 bytes and `sp - 16#64` (`sp` inside `sigaltstack`'s 16-byte frame) is not on
      the active alternate signal stack;
    - either `(ssFlags &&& ~~~SS_AUTODISARM) = SS_DISABLE` (`2#32`, disable mode), or
      `(ssFlags &&& ~~~SS_AUTODISARM) = 0#32 ∧ 0x1800 ≤ ssSize.toNat` (`6144`, musl's AArch64
      `MINSIGSTKSZ` check `cmp x4, #0x17ff; b.ls ENOMEM`, install mode). -/
@[expose] def ValidMuslSigAltStackSet (sas : SigAltStack) (sp : BitVec 64) (ussBs : List (BitVec 8)) : Prop :=
  ussBs.length = 24 ∧
  sas.onSigStack (sp - 16#64) = false ∧
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize  := word64OfBytesLE ussBs 16
  let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
  ssMode = SS_DISABLE ∨ (ssMode = 0#32 ∧ 0x1800 ≤ ssSize.toNat)

theorem ValidMuslSigAltStackSet.toKernel {sas : SigAltStack} {sp : BitVec 64}
    {ussBs : List (BitVec 8)} (h : ValidMuslSigAltStackSet sas sp ussBs) :
    ValidSigAltStackSet sas (sp - 16#64) ussBs := by
  obtain ⟨hlen, hon, hmode⟩ := h
  refine ⟨hlen, hon, ?_⟩
  rcases hmode with hdis | ⟨hzero, hsz⟩
  · exact Or.inl hdis
  · refine Or.inr ⟨Or.inr hzero, Or.inl ?_⟩
    change 5120 ≤ (word64OfBytesLE ussBs 16).toNat
    omega

/-- `sigaltstack(NULL, NULL)` (`ss = 0`, `oss = 0`). -/
@[expose] def sigaltstackQueryNullSpec (sas : SigAltStack) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 = 0#64⌝ ∗ sigAltStackOwn sas
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn sas

#derive_abi_frames sigaltstackQueryNullSpec

/-- `sigaltstack(NULL, oss)` (`ss = 0`, `oss ≠ 0`). -/
@[expose] def sigaltstackQueryUossSpec (sas : SigAltStack) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64⌝ ∗
      sigAltStackOwn sas ∗ ptsToUninit rb.x1 24
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x1 .full (sas.toBytes (rb.sp - 16#64))

#derive_abi_frames sigaltstackQueryUossSpec

/-- `sigaltstack(ss, NULL)` (`ss ≠ 0`, `oss = 0`). -/
@[expose] def sigaltstackSetNullSpec (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo rb.x0 dq ussBs

#derive_abi_frames sigaltstackSetNullSpec

/-- `sigaltstack(ss, oss)` (`ss ≠ 0`, `oss ≠ 0`). -/
@[expose] def sigaltstackSetUossSpec (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64 ∧
      ValidMuslSigAltStackSet sas rb.sp ussBs⌝ ∗
      sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
      sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗
      ptsTo rb.x0 dq ussBs ∗ ptsTo rb.x1 .full (sas.toBytes (rb.sp - 16#64))

#derive_abi_frames sigaltstackSetUossSpec

/-- Contract for `sigaltstack(&{0, SS_DISABLE, pad4, stackSz}, NULL)` where the 4-byte C struct
    padding at `+12..+16` remains `ptsToUninit` on the caller's stack frame (as emitted by
    `drop_handler` at `x29 - 0x48`). -/
@[expose] def sigaltstackDisablePadSpec (sas : SigAltStack) (stackSz : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      sas.onSigStack (rb.sp - 16#64) = false⌝ ∗
    sigAltStackOwn sas ∗
    ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
    ptsToUninit (rb.x0 + 12#64) 4 ∗
    ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
    ptsToUninit (rb.x0 + 12#64) 4 ∗
    ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)

#derive_abi_frames sigaltstackDisablePadSpec

end -- public section

/-! ## 2. Pure Bit-Test Lemmas & Shared V4 WP Helpers -/

private theorem zext64_and_2_ne_0_of_disable {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = SS_DISABLE) :
    ((f.zeroExtend 64 &&& 2#64) != 0#64) = true := by
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD 1) h
  rw [BitVec.getLsbD_and] at hb
  have hm : (~~~SS_AUTODISARM).getLsbD 1 = true := by decide
  have hd : SS_DISABLE.getLsbD 1 = true := by decide
  rw [hm, Bool.and_true, hd] at hb
  rw [bne_iff_ne]
  intro hEq
  have h1 := congrArg (fun x : BitVec 64 => x.getLsbD 1) hEq
  rw [BitVec.getLsbD_and] at h1
  change ((f.setWidth 64).getLsbD 1 && (2#64 : BitVec 64).getLsbD 1) = (0#64 : BitVec 64).getLsbD 1 at h1
  rw [BitVec.getLsbD_setWidth] at h1
  have h21 : (2#64 : BitVec 64).getLsbD 1 = true := by decide
  have h01 : (0#64 : BitVec 64).getLsbD 1 = false := by decide
  rw [hb, h21, h01] at h1
  cases h1

private theorem zext64_and_1_ne_0_of_disable {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = SS_DISABLE) :
    ((f.zeroExtend 64 &&& 1#64) != 0#64) = false := by
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
  rw [BitVec.getLsbD_and] at hb
  have hm : (~~~SS_AUTODISARM).getLsbD 0 = true := by decide
  have hd : SS_DISABLE.getLsbD 0 = false := by decide
  rw [hm, Bool.and_true, hd] at hb
  have hEq : (f.zeroExtend 64 &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero =>
      change ((f.setWidth 64).getLsbD 0 && (1#64 : BitVec 64).getLsbD 0) = false
      rw [BitVec.getLsbD_setWidth, hb]; rfl
    | succ k => simp [BitVec.getLsbD_one]
  rw [hEq]; rfl

private theorem zext64_and_2_ne_0_of_zero {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = 0#32) :
    ((f.zeroExtend 64 &&& 2#64) != 0#64) = false := by
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD 1) h
  rw [BitVec.getLsbD_and] at hb
  have hm : (~~~SS_AUTODISARM).getLsbD 1 = true := by decide
  have hd : (0#32 : BitVec 32).getLsbD 1 = false := by decide
  rw [hm, Bool.and_true, hd] at hb
  have hEq : (f.zeroExtend 64 &&& 2#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h1 : i = 1
    · subst h1
      change ((f.setWidth 64).getLsbD 1 && (2#64 : BitVec 64).getLsbD 1) = false
      rw [BitVec.getLsbD_setWidth, hb]; rfl
    · have h2 : (2#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and, Nat.testBit]
        rcases i with _ | _ | k
        · decide
        · exact False.elim (h1 rfl)
        · rw [Nat.shiftRight_eq_div_pow]
          have hlt : 2 < 2 ^ (k + 2) :=
            Nat.lt_of_lt_of_le (show 2 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.div_eq_of_lt hlt]
          rfl
      simp [h2]
  rw [hEq]; rfl

private theorem zext64_and_1_ne_0_of_zero {f : BitVec 32}
    (h : f &&& ~~~SS_AUTODISARM = 0#32) :
    ((f.zeroExtend 64 &&& 1#64) != 0#64) = false := by
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD 0) h
  rw [BitVec.getLsbD_and] at hb
  have hm : (~~~SS_AUTODISARM).getLsbD 0 = true := by decide
  have hd : (0#32 : BitVec 32).getLsbD 0 = false := by decide
  rw [hm, Bool.and_true, hd] at hb
  have hEq : (f.zeroExtend 64 &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases i with
    | zero =>
      change ((f.setWidth 64).getLsbD 0 && (1#64 : BitVec 64).getLsbD 0) = false
      rw [BitVec.getLsbD_setWidth, hb]; rfl
    | succ k => simp [BitVec.getLsbD_one]
  rw [hEq]; rfl

private theorem ule_0x17ff_false_of_ge_0x1800 {sz : BitVec 64} (hsz : 0x1800 ≤ sz.toNat) :
    evalCmpPred .ule .w64 sz 0x17ff#64 = false := by
  simp only [evalCmpPred]
  change decide (sz ≤ 0x17ff#64) = false
  rw [decide_eq_false_iff_not, BitVec.le_def]
  have h17ff : (0x17ff#64 : BitVec 64).toNat = 6143 := by decide
  omega

private def sigaltstackRetOkV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    match args with
    | [.int .w64 x0] => ⌜x0 < syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 x0], .int .w64 r => ⌜r = x0⌝
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private def sigaltstackSvcV4Spec (P Q : BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 uss, .int .w64 uoss] =>
      ⌜nr = SYS_SIGALTSTACK⌝ ∗ P uss uoss
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 _, .int .w64 uss, .int .w64 uoss], .int .w64 r =>
        ⌜r = 0#64⌝ ∗ Q uss uoss
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private theorem wp_sigaltstack_block4 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {P Q : BitVec 64 → BitVec 64 → SepProp}
    {post tailPost : List Val → SepProp}
    {uss uoss : BitVec 64}
    (hSvcCall : envCtx.calls 1 1 (sigaltstackSvcV4Spec P Q))
    (hRetCall : envCtx.calls 0 3 sigaltstackRetOkV4Spec)
    (hPostEnt : Q uss uoss ⊢ post [.int .w64 0#64]) :
    P uss uoss ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg sigaltstack_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) 4 [.int .w64 uss, .int .w64 uoss] := by
  wp_erased_enter
  wp_erased_steps
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := sigaltstackSvcV4Spec P Q) (F := emp)
    (postBody := fun r => ⌜r = 0#64⌝ ∗ Q uss uoss)
    hSvcCall
    (by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, sigaltstackSvcV4Spec]
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_left emp (pure_sepConj_intro_left rfl (Entails.refl _))))
    (fun r => by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, sigaltstackSvcV4Spec]
      exact Entails.refl _)
    (fun rets hne => by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, sigaltstackSvcV4Spec]
      rcases rets with _ | ⟨v, _ | _⟩
      · exact Entails.refl _
      · cases v with
        | int w rv => cases w <;> first | exact False.elim (hne rv rfl) | exact Entails.refl _
        | bool _ => exact Entails.refl _
        | v128 _ => exact Entails.refl _
      · exact Entails.refl _)
    (fun r => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
  subst hr
  have h0lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := sigaltstackRetOkV4Spec) (F := Q uss uoss)
    (postBody := fun r2 => ⌜r2 = 0#64⌝)
    hRetCall
    (by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_zero, Option.getD_some, sigaltstackRetOkV4Spec]
      exact pure_sepConj_intro_left h0lt (Entails.refl _))
    (fun r2 => by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_zero, Option.getD_some, sigaltstackRetOkV4Spec]
      exact Entails.refl _)
    (fun rets hne => by
      simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
        List.getElem?_cons_zero, Option.getD_some, sigaltstackRetOkV4Spec]
      rcases rets with _ | ⟨v, _ | _⟩
      · exact Entails.refl _
      · cases v with
        | int w rv => cases w <;> first | exact False.elim (hne rv rfl) | exact Entails.refl _
        | bool _ => exact Entails.refl _
        | v128 _ => exact Entails.refl _
      · exact Entails.refl _)
    (fun r2 => ?_)
  refine pure_sepConj_elim_left fun hr2 => ?_
  subst hr2
  wp_erased_steps
  exact Entails.trans hPostEnt (bupd_intro _)

private theorem memStateSingleImmut_loadVal_u32 (dq : Dfrac) (base : BitVec 64)
    (bs : List (BitVec 8)) (off : Nat) (hBnd : off + 4 ≤ bs.length) :
    (memStateSingleImmut dq base bs).loadVal .w32 ⟨0, off, 4⟩ =
      .int .w32 (word32OfBytesLE bs off) := by
  have hRead : (memStateSingleImmut dq base bs).readSlice ⟨0, off, 4⟩ =
      Arm64.leBytes32 (word32OfBytesLE bs off) := by
    change (bs.drop off).take 4 = Arm64.leBytes32 (word32OfBytesLE bs off)
    exact (AtomSep.Pure.leBytes32_word32OfBytesLE_eq_readSlice hBnd).symm
  simp only [MemState.loadVal, hRead, Val.decodeLE, AtomSep.Pure.word32OfBytesLE_leBytes32]

private theorem memStateSingleImmut_loadVal_u64 (dq : Dfrac) (base : BitVec 64)
    (bs : List (BitVec 8)) (off : Nat) (hBnd : off + 8 ≤ bs.length) :
    (memStateSingleImmut dq base bs).loadVal .w64 ⟨0, off, 8⟩ =
      .int .w64 (word64OfBytesLE bs off) := by
  have hRead : (memStateSingleImmut dq base bs).readSlice ⟨0, off, 8⟩ =
      Arm64.leBytes64 (word64OfBytesLE bs off) := by
    change (bs.drop off).take 8 = Arm64.leBytes64 (word64OfBytesLE bs off)
    exact (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice hBnd).symm
  simp only [MemState.loadVal, hRead, Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]

/-- Step Blocks 1 → (2 →) 3 → 4 of `sigaltstack_l2` for `uss ≠ 0` under `ValidMuslSigAltStackSet`. -/
private theorem wp_sigaltstack_validate_uss {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {sas : SigAltStack} {sp : BitVec 64} {dq : Dfrac} {ussBs : List (BitVec 8)}
    {uss uoss : BitVec 64} {R : SepProp}
    (hValid : ValidMuslSigAltStackSet sas sp ussBs)
    (hBlk4 : (ptsTo uss dq ussBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg sigaltstack_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) 4 [.int .w64 uss, .int .w64 uoss]) :
    (ptsTo uss dq ussBs ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg sigaltstack_l2 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) 1 [.int .w64 uss, .int .w64 uoss] := by
  obtain ⟨hlen24, _hon, hmode⟩ := hValid
  let ssFlags := word32OfBytesLE ussBs 8
  let ssSize := word64OfBytesLE ussBs 16
  refine Entails.trans (sepConj_mono_left R (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap uss dq ussBs)) ?_
  refine Entails.trans (Q := ⌜uss.toNat + ussBs.length ≤ 2 ^ 64⌝ ∗ (ptsTo uss dq ussBs ∗ R))
    (by sep_perm) (pure_sepConj_elim_left fun hNw => ?_)
  let st : MemState := memStateSingleImmut dq uss ussBs
  have hStInterp : Shallow.interp (L := arm64V4Arch.logic) st = ptsTo uss dq ussBs :=
    memStateSingleImmut_interp_eq dq uss ussBs
  rw [← hStInterp]
  -- Shared Block 3 step (`(ssFlags.zeroExtend 64 &&& 1#64) != 0#64` = false → Block 4)
  have hStepBlk3 : ((ssFlags.zeroExtend 64 &&& 1#64) != 0#64) = false →
      (Shallow.interp (L := arm64V4Arch.logic) st ∗ R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg sigaltstack_l2 ab
          (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
          (fun out _ => onExit out) 3 [.int .w64 uss, .int .w64 uoss, .int .w64 (ssFlags.zeroExtend 64)] := by
    intro hbit0
    wp_erased_enter
    wp_erased_steps
    rw [hStInterp]; exact hBlk4
  -- Block 1: load `ssFlags` at `uss + 8`, test bit 1
  wp_erased_enter
  wp_erased_steps
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0)
    (o := ⟨.immut dq, ⟨uss, ussBs.length⟩⟩) (off := 8)
    rfl (by simpa [Extent.NoWrap] using hNw) (memStateSingleImmut_wellSized dq uss ussBs)
    (by simp [envGet, Val.as64]) (by change 8 + 4 ≤ ussBs.length; omega) ?_
  rw [memStateSingleImmut_loadVal_u32 dq uss ussBs 8 (by omega)]
  wp_erased_steps
  rcases hmode with hdis | ⟨hzero, hsz⟩
  · wp_erased_split hcond
    · exact hStepBlk3 (zext64_and_1_ne_0_of_disable hdis)
    · exact False.elim (by rw [zext64_and_2_ne_0_of_disable hdis] at hcond; cases hcond)
  · wp_erased_split hcond
    · exact False.elim (by rw [zext64_and_2_ne_0_of_zero hzero] at hcond; cases hcond)
    · -- Block 2: load `ssSize` at `uss + 16`, verify `¬ (ssSize ≤ 0x17ff)`, jump to Block 3
      wp_erased_enter
      wp_erased_steps
      refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0)
        (o := ⟨.immut dq, ⟨uss, ussBs.length⟩⟩) (off := 16)
        rfl (by simpa [Extent.NoWrap] using hNw) (memStateSingleImmut_wellSized dq uss ussBs)
        (by simp [envGet, Val.as64]) (by change 16 + 8 ≤ ussBs.length; omega) ?_
      rw [memStateSingleImmut_loadVal_u64 dq uss ussBs 16 (by omega)]
      wp_erased_steps
      wp_erased_split hule
      · have hFalse := ule_0x17ff_false_of_ge_0x1800 hsz
        simp only [evalCmpPred] at hFalse
        exact False.elim (by rw [hFalse] at hule; cases hule)
      · exact hStepBlk3 (zext64_and_1_ne_0_of_zero hzero)

/-- Shared SP-aware V4 `AbiCallOk` wrapper for `sigaltstackAtom` using `sigaltstack_lower_l2_sp`. -/
private theorem sigaltstack_v4_sp_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {abiSpec : AbiSpec}
    (P Q : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ sp uss uoss, SepNoTpidr (P sp uss uoss)]
    [∀ sp uss uoss, SepNoTpidr (Q sp uss uoss)]
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none)
    (hStack : 48 ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ P (rb.sp - 16#64) rb.x0 rb.x1)
    (hPost : ∀ rb rb' : MachineRegs,
      (⌜rb'.x0 = 0#64⌝ ∗ Q (rb.sp - 16#64) rb.x0 rb.x1) ⊢ abiSpec.post rb rb')
    (hSvcStep : ∀ (spSvc : BitVec 64) (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 → rb.sp = spSvc → rb.x8 = SYS_SIGALTSTACK →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ P spSvc rb.x0 rb.x1)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ Q spSvc rb.x0 rb.x1))
    (hWp : ∀ (spSvc : BitVec 64) (tp : BitVec 64) (uss uoss : BitVec 64),
      let envC : Arm64EnvCtx :=
        { symAddr := fun _ => 0#64
          calls := fun sym cc spec =>
            (sym = 0 ∧ cc = 3 ∧ spec = sigaltstackRetOkV4Spec) ∨
            (sym = 1 ∧ cc = 1 ∧ spec = sigaltstackSvcV4Spec (P spSvc) (Q spSvc))
          callsInd := fun _ _ _ => False }
      P spSvc uss uoss ⊢
        wpFnTerm arm64V4Arch .erased envC { tlsBase := tp } sigaltstack_l2 (fun _ => spSvc)
          (fun rets => |==> (match rets with | [.int .w64 r] => ⌜r = 0#64⌝ ∗ Q spSvc uss uoss | _ => ⌜False⌝))
          (fun rets => |==> (match rets with | [.int .w64 r] => ⌜r = 0#64⌝ ∗ Q spSvc uss uoss | _ => ⌜False⌝))
          (fun out _ => onExit out) [.int .w64 uss, .int .w64 uoss]) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) abiSpec := by
  let ctx := CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let envCtx : BitVec 64 → Arm64EnvCtx := fun spSvc =>
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 3 ∧ spec = sigaltstackRetOkV4Spec) ∨
        (sym = 1 ∧ cc = 1 ∧ spec = sigaltstackSvcV4Spec (P spSvc) (Q spSvc))
      callsInd := fun _ _ _ => False }
  have hCallRet : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 0 3 spec →
      AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
        (V4CallSpec.toAbiSpec cc1_1 32 spec) .sysv := by
    intro spSvc spec hCall
    rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
    · exact AbiCallOk.conseq (Nat.le_refl 32)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hsym_ret))
    · cases h01
  have hSvc : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 → rb.sp = spSvc →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r]) := by
    intro spSvc spec hCall pc0 rb tp0 hAl hSp
    rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
    · cases h10
    · dsimp only [sigaltstackSvcV4Spec]
      refine Reaches.mono_pre
        (P' := ⌜rb.x8 = SYS_SIGALTSTACK⌝ ∗
          ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ P spSvc rb.x0 rb.x1) ∗
            (ctx ∗ tpidrOwn .discarded tp0)))
        (by sep_perm) (Reaches.pure_left fun hnr => ?_)
      refine Reaches.mono_post (fun pc' => ?_)
        (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0) (hSvcStep spSvc pc0 rb hAl hSp hnr))
      refine Entails.trans (Q := ctx ∗ (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
          (regsOwn { rb with x0 := 0#64 } ∗ Q spSvc rb.x0 rb.x1))) (by sep_perm)
        (Entails.trans (sepConj_elim_right _ _)
          (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
  have hLower := sigaltstack_lower_l2_sp (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hven_ret hCallRet hSvc
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have hCap48 : 48 ≤ cap := Nat.le_trans hStack hcap
  let spSvc := rb.sp - 16#64
  let postL : List Val → SepProp := fun rets =>
    match rets with
    | [.int .w64 r] => ⌜r = 0#64⌝ ∗ Q spSvc rb.x0 rb.x1
    | _ => ⌜False⌝
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' =>
      Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb'))))
        (sepExists_intro
          (fun r => ⌜CalleeSavedPreservedFor .sysv rb r⌝ ∗ regsOwn r ∗ StackBelow rb.sp cap ∗ abiSpec.post rb r)
          rb'))) ?_
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach := hLower tp rb cap postL postL hsp hCap48
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact hWp spSvc tp rb.x0 rb.x1
  · refine sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-! ## 3. `sigaltstackAtom` Proofs -/

public section

/-- `sigaltstackAtom` satisfies `sigaltstackQueryNullSpec sas`. -/
theorem sigaltstack_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryNullSpec sas) := by
  let ctx := CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let P : BitVec 64 → BitVec 64 → SepProp := fun uss uoss =>
    ⌜uss = 0#64 ∧ uoss = 0#64⌝ ∗ sigAltStackOwn sas
  let Q : BitVec 64 → BitVec 64 → SepProp := fun _ _ => sigAltStackOwn sas
  let v4Spec : V4CallSpec SepProp :=
    { cc := 5
      pre := fun args =>
        match args with
        | [.int .w64 uss, .int .w64 uoss] => P uss uoss
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] => ⌜r = 0#64⌝ ∗ sigAltStackOwn sas
        | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec, P]; split <;> infer_instance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun _ rets => by
    dsimp only [v4Spec]; split <;> infer_instance
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 3 ∧ spec = sigaltstackRetOkV4Spec) ∨
        (sym = 1 ∧ cc = 1 ∧ spec = sigaltstackSvcV4Spec P Q)
      callsInd := fun _ _ _ => False }
  have hCallRet : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec) := by
    intro spec hCall
    rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
    · exact fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
        (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hsym_ret))
    · cases h01
  have hSvc : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r]) := by
    intro spec hCall pc0 rb tp0 hAl
    rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
    · cases h10
    · dsimp only [sigaltstackSvcV4Spec, P, Q]
      refine Reaches.mono_pre
        (P' := ⌜rb.x8 = SYS_SIGALTSTACK ∧ rb.x0 = 0#64 ∧ rb.x1 = 0#64⌝ ∗
          ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ sigAltStackOwn sas)) ∗
            (ctx ∗ tpidrOwn .discarded tp0)))
        (by
          refine Entails.trans (Q := ⌜rb.x8 = SYS_SIGALTSTACK⌝ ∗ ⌜rb.x0 = 0#64 ∧ rb.x1 = 0#64⌝ ∗
            ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ sigAltStackOwn sas)) ∗
              (ctx ∗ tpidrOwn .discarded tp0))) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun ⟨h2, h3⟩ => ?_
          exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ (Entails.refl _))
        (Reaches.pure_left fun ⟨hnr, hx0, hx1⟩ => ?_)
      refine Reaches.mono_post (fun pc' => ?_)
        (Reaches.frame (ctx ∗ tpidrOwn .discarded tp0)
          (step_sys_sigaltstack_query_null (onExit := onExit) (sas := sas) hAl hnr hx0 hx1))
      refine Entails.trans (Q := ctx ∗ (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
          (regsOwn { rb with x0 := 0#64 } ∗ sigAltStackOwn sas))) (by sep_perm)
        (Entails.trans (sepConj_elim_right _ _)
          (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
  have hLower := sigaltstack_lower_l2 (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hven_ret hCallRet hSvc
  refine abiCallOk_of_v4_tpidr (cc := cc2_1) (v4Spec := v4Spec) (Nat.le_refl 48)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro tp args ab
  dsimp only [v4Spec, P, allocaRes, allocaResAux]
  split
  · rename_i uss uoss
    refine Entails.trans (Q := ⌜uss = 0#64 ∧ uoss = 0#64⌝ ∗ sigAltStackOwn sas)
      (by sep_perm) (pure_sepConj_elim_left fun ⟨huss, huoss⟩ => ?_)
    subst huss; subst huoss
    wp_erased_enter
    wp_erased_steps
    wp_erased_split hcond
    · refine Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
        (wp_sigaltstack_block4 (P := P) (Q := Q) (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) ?_)
      dsimp only [Q]
      exact Entails.trans (Q := emp ∗ sigAltStackOwn sas) (by sep_perm)
        (sepConj_mono_right emp (pure_sepConj_intro_left rfl (Entails.refl _)))
    · exact False.elim (by simp at hcond)
  · exact pure_sepConj_elim_left False.elim

@[fn_spec "sigaltstack"]
theorem sigaltstack_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryNullSpec sas) := by
  rw [hsym]
  exact sigaltstack_query_null_atom_ok onExit pl sas hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackQueryUossSpec sas`. -/
theorem sigaltstack_query_uoss_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryUossSpec sas) := by
  let P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun _ uss uoss =>
    ⌜uss = 0#64 ∧ uoss ≠ 0#64 ∧ uoss.toNat + 24 ≤ 2 ^ 64⌝ ∗
    sigAltStackOwn sas ∗ ptsToUninit uoss 24
  let Q : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun spSvc _ uoss =>
    sigAltStackOwn sas ∗ ptsTo uoss .full (sas.toBytes spSvc)
  refine sigaltstack_v4_sp_atom_ok P Q hsym_ret hven_ret (Nat.le_refl 48)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_ ?_
  · intro spSvc pc0 rb hAl hSp hnr
    dsimp only [P, Q]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = 0#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗
          (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsToUninit rb.x1 24)))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1_ne, hx1_nw⟩ => ?_)
    have hStep := step_sys_sigaltstack_query_uoss (onExit := onExit) (sas := sas)
      hAl hnr hx0 hx1_ne hx1_nw
    exact Reaches.mono_post
      (fun _ => by rw [show sas.toBytes rb.sp = sas.toBytes spSvc from congrArg sas.toBytes hSp]; sep_perm)
      hStep
  · intro spSvc tp uss uoss
    dsimp only [P]
    refine pure_sepConj_elim_left fun ⟨huss, huoss_ne, huoss_nw⟩ => ?_
    subst huss
    wp_erased_enter
    wp_erased_steps
    wp_erased_split hcond
    · refine Entails.trans (pure_sepConj_intro_left ⟨rfl, huoss_ne, huoss_nw⟩ (Entails.refl _))
        (wp_sigaltstack_block4 (P := P spSvc) (Q := Q spSvc) (Or.inr ⟨rfl, rfl, rfl⟩)
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_)
      exact pure_sepConj_intro_left rfl (Entails.refl _)
    · exact False.elim (by simp at hcond)

@[fn_spec "sigaltstack"]
theorem sigaltstack_query_uoss_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackQueryUossSpec sas) := by
  rw [hsym]
  exact sigaltstack_query_uoss_atom_ok onExit pl sas hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackSetNullSpec sas dq ussBs`. -/
theorem sigaltstack_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetNullSpec sas dq ussBs) := by
  let P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun spSvc uss uoss =>
    ⌜uss ≠ 0#64 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧ uoss = 0#64 ∧
      ValidMuslSigAltStackSet sas (spSvc + 16#64) ussBs⌝ ∗
    sigAltStackOwn sas ∗ ptsTo uss dq ussBs
  let Q : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun _ uss _ =>
    sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo uss dq ussBs
  refine sigaltstack_v4_sp_atom_ok P Q hsym_ret hven_ret (Nat.le_refl 48)
    (fun rb => by
      dsimp only [sigaltstackSetNullSpec, P]
      rw [show (rb.sp - 16#64) + 16#64 = rb.sp by bv_omega]
      exact Entails.refl _)
    (fun _ _ => Entails.refl _) ?_ ?_
  · intro spSvc pc0 rb hAl hSp hnr
    dsimp only [P, Q]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
          ValidMuslSigAltStackSet sas (spSvc + 16#64) ussBs⌝ ∗
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗
          (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs)))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0_ne, hx0_nw, hx1, hvalid⟩ => ?_)
    have hKern : ValidSigAltStackSet sas rb.sp ussBs := by
      have h := hvalid.toKernel
      rw [show (spSvc + 16#64) - 16#64 = spSvc by bv_omega, ← hSp] at h
      exact h
    exact Reaches.mono_post (fun _ => by sep_perm)
      (step_sys_sigaltstack_set_null (onExit := onExit) (sas := sas) (dq := dq) (ussBs := ussBs)
        hAl hnr hx0_ne hx0_nw hKern hx1)
  · intro spSvc tp uss uoss
    dsimp only [P]
    refine pure_sepConj_elim_left fun ⟨huss_ne, huss_nw, huoss, hvalid⟩ => ?_
    wp_erased_enter
    wp_erased_steps
    wp_erased_split hcond
    · exact False.elim (huss_ne (by simpa using hcond))
    · refine Entails.trans (Q := ptsTo uss dq ussBs ∗ sigAltStackOwn sas) (by sep_perm)
        (wp_sigaltstack_validate_uss hvalid ?_)
      refine Entails.trans (Q := P spSvc uss uoss)
        (Entails.trans (by sep_perm) (pure_sepConj_intro_left ⟨huss_ne, huss_nw, huoss, hvalid⟩ (Entails.refl _)))
        (wp_sigaltstack_block4 (P := P spSvc) (Q := Q spSvc) (Or.inr ⟨rfl, rfl, rfl⟩)
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_)
      exact pure_sepConj_intro_left rfl (Entails.refl _)

@[fn_spec "sigaltstack"]
theorem sigaltstack_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetNullSpec sas dq ussBs) := by
  rw [hsym]
  exact sigaltstack_set_null_atom_ok onExit pl sas dq ussBs hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackSetUossSpec sas dq ussBs`. -/
theorem sigaltstack_set_uoss_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetUossSpec sas dq ussBs) := by
  let P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun spSvc uss uoss =>
    ⌜uss ≠ 0#64 ∧ uss.toNat + 24 ≤ 2 ^ 64 ∧
      uoss ≠ 0#64 ∧ uoss.toNat + 24 ≤ 2 ^ 64 ∧
      ValidMuslSigAltStackSet sas (spSvc + 16#64) ussBs⌝ ∗
    sigAltStackOwn sas ∗ ptsTo uss dq ussBs ∗ ptsToUninit uoss 24
  let Q : BitVec 64 → BitVec 64 → BitVec 64 → SepProp := fun spSvc uss uoss =>
    sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo uss dq ussBs ∗
    ptsTo uoss .full (sas.toBytes spSvc)
  refine sigaltstack_v4_sp_atom_ok P Q hsym_ret hven_ret (Nat.le_refl 48)
    (fun rb => by
      dsimp only [sigaltstackSetUossSpec, P]
      rw [show (rb.sp - 16#64) + 16#64 = rb.sp by bv_omega]
      exact Entails.refl _)
    (fun _ _ => Entails.refl _) ?_ ?_
  · intro spSvc pc0 rb hAl hSp hnr
    dsimp only [P, Q]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 24 ≤ 2 ^ 64 ∧
          ValidMuslSigAltStackSet sas (spSvc + 16#64) ussBs⌝ ∗
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗
          (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24)))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0_ne, hx0_nw, hx1_ne, hx1_nw, hvalid⟩ => ?_)
    have hKern : ValidSigAltStackSet sas rb.sp ussBs := by
      have h := hvalid.toKernel
      rw [show (spSvc + 16#64) - 16#64 = spSvc by bv_omega, ← hSp] at h
      exact h
    have hStep := step_sys_sigaltstack_set_uoss (onExit := onExit) (sas := sas) (dq := dq) (ussBs := ussBs)
      hAl hnr hx0_ne hx0_nw hKern hx1_ne hx1_nw
    exact Reaches.mono_post
      (fun _ => by rw [show sas.toBytes rb.sp = sas.toBytes spSvc from congrArg sas.toBytes hSp]; sep_perm)
      hStep
  · intro spSvc tp uss uoss
    dsimp only [P]
    refine pure_sepConj_elim_left fun ⟨huss_ne, huss_nw, huoss_ne, huoss_nw, hvalid⟩ => ?_
    wp_erased_enter
    wp_erased_steps
    wp_erased_split hcond
    · exact False.elim (huss_ne (by simpa using hcond))
    · refine Entails.trans (Q := ptsTo uss dq ussBs ∗ (sigAltStackOwn sas ∗ ptsToUninit uoss 24))
        (by sep_perm) (wp_sigaltstack_validate_uss hvalid ?_)
      refine Entails.trans (Q := P spSvc uss uoss)
        (Entails.trans (by sep_perm)
          (pure_sepConj_intro_left ⟨huss_ne, huss_nw, huoss_ne, huoss_nw, hvalid⟩ (Entails.refl _)))
        (wp_sigaltstack_block4 (P := P spSvc) (Q := Q spSvc) (Or.inr ⟨rfl, rfl, rfl⟩)
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_)
      exact pure_sepConj_intro_left rfl (Entails.refl _)

@[fn_spec "sigaltstack"]
theorem sigaltstack_set_uoss_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (dq : Dfrac) (ussBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackSetUossSpec sas dq ussBs) := by
  rw [hsym]
  exact sigaltstack_set_uoss_atom_ok onExit pl sas dq ussBs hsym_ret hven_ret

/-- `sigaltstackAtom` satisfies `sigaltstackDisablePadSpec sas stackSz`. -/
theorem sigaltstack_disable_pad_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sas : SigAltStack) (stackSz : BitVec 64)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr sigaltstackAtom.id)
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackDisablePadSpec sas stackSz) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [sigaltstackDisablePadSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      sas.onSigStack (rb.sp - 16#64) = false⌝ ∗
      (ptsToUninit (rb.x0 + 12#64) 4 ∗
        ((CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp 48 ∗
          sigAltStackOwn sas ∗
          ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
          ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0_ne, hx0_nw, hx1, hon⟩
  refine Reaches.materialize_uninit (rb.x0 + 12#64) 4 fun pad4 hpad4 => ?_
  rcases pad4 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> try (simp at hpad4; done)
  let ussBs : List (BitVec 8) :=
    (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ++ [p0, p1, p2, p3] ++ leBytes64 stackSz
  have hmerge_uss :
      ptsTo rb.x0 .full ussBs =
        (ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
         ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗
         ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)) := by
    dsimp only [ussBs]
    have h12 : (leBytes64 0#64 ++ leBytes32 SS_DISABLE).length = 12 := rfl
    have h16 : ((leBytes64 0#64 ++ leBytes32 SS_DISABLE) ++ [p0, p1, p2, p3]).length = 16 := rfl
    have h8 : (leBytes64 stackSz).length = 8 := rfl
    rw [ptsTo_append (by rw [h16, h8]; change 16 + 8 ≤ 2 ^ 64; decide), h16,
        ptsTo_append (by rw [h12]; change 12 + 4 ≤ 2 ^ 64; decide), h12]
    ac_rfl
  have hw8 : word32OfBytesLE ussBs 8 = SS_DISABLE := by
    have h0 : ussBs.getD 8 0#8 = 2#8 := rfl
    have h1 : ussBs.getD 9 0#8 = 0#8 := rfl
    have h2 : ussBs.getD 10 0#8 = 0#8 := rfl
    have h3 : ussBs.getD 11 0#8 = 0#8 := rfl
    change (ussBs.getD 11 0#8) ++ (ussBs.getD 10 0#8) ++
      (ussBs.getD 9 0#8) ++ (ussBs.getD 8 0#8) = SS_DISABLE
    rw [h3, h2, h1, h0]
    decide
  have heval : evalSigAltStackUpdate ussBs =
      { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } := by
    have hcond : ((SS_DISABLE &&& ~~~SS_AUTODISARM) == SS_DISABLE) = true := by decide
    unfold evalSigAltStackUpdate
    dsimp only
    rw [hw8, hcond]
    rfl
  have hvalid : ValidMuslSigAltStackSet sas rb.sp ussBs :=
    ⟨rfl, hon, Or.inl (by rw [hw8]; decide)⟩
  have hcall :=
    sigaltstack_set_null_atom_ok onExit pl sas .full ussBs hsym_ret hven_ret
      rb 48 hsp (Nat.le_refl 48)
  dsimp only [sigaltstackSetNullSpec] at hcall
  rw [hmerge_uss, heval] at hcall
  refine Reaches.bupd_post (Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall))
  · intro pc'
    rw [sepExists_sepConj_right]
    apply sepExists_elim
    intro rb'
    have hpad_u : ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ⊢
        |==> ptsToUninit (rb.x0 + 12#64) 4 :=
      ptsTo_uninit_of_full (rb.x0 + 12#64) [p0, p1, p2, p3]
    let restF : SepProp :=
      ⌜pc' = rb.x30⌝ ∗ ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
      ⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz)
    have hstep1 :
        (⌜pc' = rb.x30⌝ ∗ (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 48 ∗
          (⌜rb'.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
            (ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
             ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗
             ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))))) ⊢
        (ptsTo (rb.x0 + 12#64) .full [p0, p1, p2, p3] ∗ restF) := by
      dsimp only [restF]
      sep_perm
    refine Entails.trans hstep1
      (Entails.trans (Entails.trans (sepConj_mono hpad_u Entails.rfl) (bupd_frame_r _ restF))
        (bupd_mono ?_))
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl
        (sepExists_intro
          (fun r => ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗ StackBelow rb.sp 48 ∗
            (⌜r.x0 = 0#64⌝ ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
             ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
             ptsToUninit (rb.x0 + 12#64) 4 ∗
             ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz))) rb'))
    dsimp only [restF]
    sep_perm
  · have hpure : rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
        ValidMuslSigAltStackSet sas rb.sp ussBs :=
      ⟨hx0_ne, hx0_nw, hx1, hvalid⟩
    sep_cancel

@[fn_spec "sigaltstack"]
theorem sigaltstack_disable_pad_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sas : SigAltStack) (stackSz : BitVec 64)
    (hsym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "sigaltstack")
      (CodeAtomLoaded sigaltstackAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (sigaltstackDisablePadSpec sas stackSz) := by
  rw [hsym]
  exact sigaltstack_disable_pad_atom_ok onExit pl sas stackSz hsym_ret hven_ret

end -- public section

end VerifiedLibraries.MuslRust
