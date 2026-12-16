/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.MuslRust.Proofs.Contracts
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Random.GetrandomV4
import VerifiedLibraries.RustStd.Proofs.Random.HashmapKeysV4

/-!
# Linux `getrandom` & `hashmap_random_keys` (`VerifiedLibraries.RustStd.Proofs.Random.Getrandom`)

Verifies the static-musl Linux `SYS_getrandom` fast path of:
1. `MuslRust.syscallAtom` (`syscall(SYS_getrandom, buf, len, flags)`) against
   `ProofLib`'s `step_sys_getrandom_in_ctx` and `MuslRust.syscall_ret_sym_fast_ok`.
2. `std::sys::random::linux::getrandom`
   (`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom`) when
   `GETRANDOM_AVAILABLE != 0` and weak libc `getrandom` is absent (`pl.undefWeak "getrandom" = true`),
   supporting both blocking (`w2 = 0`) and insecure/nonblocking (`w2 ≠ 0`) callers.
3. `std::sys::random::linux::hashmap_random_keys`
   (`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom`,
   `@[fn_spec "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keys"]`),
   filling a 16-byte stack buffer via `linux::getrandom` and returning `(k0, k1)` in `(x0, x1)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Pure Helpers -/

abbrev getrandomAtom : CodeAtom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom

abbrev hashmapKeysAtom : CodeAtom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom

abbrev getrandomAvailAtom : ObjDataAtom :=
  rNvNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE_0Atom

private theorem len_lt_syscallErrThreshold {n : Nat} (hle : n ≤ MAX_RW_COUNT) :
    BitVec.ofNat 64 n < VerifiedLibraries.MuslRust.syscallErrThreshold := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat]
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hthr : VerifiedLibraries.MuslRust.syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hthr, hp64, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem len_add_one_ne_zero {n : Nat} (hpos : 0 < n) (hle : n ≤ MAX_RW_COUNT) :
    BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
  intro h0
  have := congrArg BitVec.toNat h0
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, hp64,
    Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show n + 1 < 18446744073709551616 by omega)] at this
  omega

private theorem grnd_flags_valid_zero :
    (0#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (0#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

private theorem grnd_flags_valid_nonblock :
    (1#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (1#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

private theorem grnd_flags_valid_insecure :
    (4#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (4#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

/-! ## 1. `MuslRust.syscallAtom` for `SYS_getrandom` -/

/-- AAPCS64 contract for musl `syscall(SYS_getrandom, bufPtr, len, flags)` on a non-empty buffer
    (`0 < oldBytes.length ≤ MAX_RW_COUNT`). Non-deterministically fills `bufPtr` with
    `oldBytes.length` bytes and returns `x0 = oldBytes.length`. -/
@[expose] def muslSyscallGetrandomSpec (bufPtr : BitVec 64) (oldBytes : List (BitVec 8))
    (flags : BitVec 32) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 oldBytes.length ∧
      rb.x3.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo bufPtr .full oldBytes
  post := fun _ rb' =>
    ∃ₛ bytes : List (BitVec 8),
      ⌜bytes.length = oldBytes.length ∧ rb'.x0 = BitVec.ofNat 64 oldBytes.length⌝ ∗
      ptsTo bufPtr .full bytes

#derive_abi_frames muslSyscallGetrandomSpec

/-- Atom-level verification of `MuslRust.syscallAtom` for `SYS_getrandom`. -/
theorem musl_syscall_getrandom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none) :
    AbiCallOk onExit
      (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
      ctx
      (muslSyscallGetrandomSpec bufPtr oldBytes flags) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslSyscallGetrandomSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = SYS_GETRANDOM ∧ rb0.x1 = bufPtr ∧
      rb0.x2 = BitVec.ofNat 64 oldBytes.length ∧ rb0.x3.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hfm, hfe, hpos, hmax⟩
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_sys
  have hsvc_word : ctx ⊢
      ⌜(pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord) := by
    have h := Entails.trans hcode_sys
      (codeAtomLoaded_word_noReloc (atom := VerifiedLibraries.MuslRust.syscallAtom) (pl := pl)
        (off := 0x4c) (by decide) (by decide) (by decide) (by decide))
    have hw : word32OfBytesLE VerifiedLibraries.MuslRust.syscallAtom.bytes 0x4c = svc0InstrWord := by
      decide
    rwa [hw] at h
  sep_apply hsvc_word
  apply Reaches.assert_pure
    (φ := (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64).toNat % 4 = 0)
    (by sep_frame)
  intro hpc_align
  sym_stack_alloc 96
  stack_frame split (rb0.sp - 96#64) [16, 16, 8, 8, 16, 16, 8, 8]
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx2]
  sym_steps to 0x4c
  sym_bind_regs rbSvc
  have hlen_toNat : (BitVec.ofNat 64 oldBytes.length).toNat = oldBytes.length := by
    rw [BitVec.toNat_ofNat]
    have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    rw [hp64, Nat.mod_eq_of_lt (by omega)]
  have hcode_svc_ctx :
      (ctx ∗ codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord)) ⊢
      codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord) := by sep_cancel
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_getrandom_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord))
      (pc := pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
      (rb := rbSvc) (oldBytes := oldBytes)
      hcode_svc_ctx hpc_align rfl
      (by dsimp [rbSvc]; rw [← BitVec.truncate_eq_setWidth, hx3]; exact hfm)
      (by dsimp [rbSvc]; rw [← BitVec.truncate_eq_setWidth, hx3]; exact hfe)
      (by dsimp [rbSvc]; rw [hlen_toNat]; exact hmax)
      (by dsimp [rbSvc]; rw [hlen_toNat])
      (by dsimp [rbSvc]; rw [hlen_toNat]; exact hpos)
      (fun bytes hbytes => ?_))
  have hpc50 : (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64) + 4#64 =
      pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x50#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc50]
  dsimp only [rbSvc] at hbytes ⊢
  rw [hlen_toNat] at hbytes
  have hlt_thr : BitVec.ofNat 64 oldBytes.length < VerifiedLibraries.MuslRust.syscallErrThreshold :=
    len_lt_syscallErrThreshold hmax
  have hret_ctx : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec :=
    AbiCallOk.mono_ctx hcode_ret (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hsym_ret)
  norm_regs
  sym_call hret_ctx
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 oldBytes.length) (by sep_frame)
  intro hx0_ret
  sym_steps to 0x58
  stack_frame join (rb0.sp - 96#64)
  sym_stack_free
  sym_pack_post [bytes]

/-- Symbol-level `AbiCallOk` for musl `syscall` specialized to `SYS_getrandom`. -/
theorem musl_syscall_getrandom_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx
      (muslSyscallGetrandomSpec bufPtr oldBytes flags) := by
  rw [hsym_sys]
  exact musl_syscall_getrandom_atom_ok onExit pl ctx bufPtr oldBytes flags
    hcode_sys hsym_ret hcode_ret hven_ret

/-! ## 2. `std::sys::random::linux::getrandom` (Fast Linux `SYS_getrandom` Path) -/

/-- AAPCS64 contract for `std::sys::random::linux::getrandom(buf, len, insecure)` on the static-musl
    fast path (`GETRANDOM_AVAILABLE != 0`, weak libc `getrandom` undefined). Non-deterministically
    fills `bufPtr` with `oldBytes.length` bytes for both blocking (`w2 = 0`) and
    nonblocking/insecure (`w2 ≠ 0`) callers. -/
@[expose] def linuxGetrandomSpec (pl : LinkPlacement) (bufPtr : BitVec 64)
    (oldBytes : List (BitVec 8)) (gdq : Dfrac) (b0 b4 : BitVec 8) : AbiSpec where
  stackNeed := 672
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧
      rb.x1 = BitVec.ofNat 64 oldBytes.length ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧
      b0 ≠ 0#8⌝ ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
    ptsTo bufPtr .full oldBytes
  post := fun _ _ =>
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
    ∃ₛ bytes : List (BitVec 8),
      ⌜bytes.length = oldBytes.length⌝ ∗
      ptsTo bufPtr .full bytes

#derive_abi_frames linuxGetrandomSpec

private theorem bv64_adrp_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    have h1 : (a &&& 0xfff#64) = (a.truncate 12).zeroExtend 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth]
      by_cases h12 : i < 12
      · have hmask : (0xfff#64 : BitVec 64).getLsbD i = true := by revert i; decide
        simp [h12, hmask, hi]
      · have hmask : (0xfff#64 : BitVec 64).getLsbD i = false := by revert i; decide
        simp [h12, hmask]
    rw [h1]
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    have : a.toNat % 2 ^ 12 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    have h1 : (a &&& 0xfffffffffffff000#64) = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases h12 : i < 12
      · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
          revert i; decide
        simp [h12, hmask]
      · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
          revert i; decide
        have hlt : 12 + (i - 12) = i := by omega
        rw [hmask, Bool.and_true, hlt]
        simp [h12, hi]
    rw [h1]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlt : (a.toNat / 4096) * 4096 < 2 ^ 64 := by omega
    simpa [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] using Nat.mod_eq_of_lt hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hdm : (a.toNat / 4096) * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdm, Nat.mod_eq_of_lt ha]

/-- Atom-level verification of `std::sys::random::linux::getrandom` on the fast `SYS_getrandom`
    path (`GETRANDOM_AVAILABLE != 0`, static musl with undefined weak `"getrandom"`). -/
theorem linux_getrandom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (gdq : Dfrac) (b0 b4 : BitVec 8)
    (hcode_gr : ctx ⊢ CodeAtomLoaded getrandomAtom pl)
    (hgot_gr : ctx ⊢ GotSlotFrozen pl (.sym "getrandom" true))
    (hsym_gr_null : pl.symAddr "getrandom" = 0#64)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_sys_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none)
    (hven_gr_110 : pl.veneerAt getrandomAtom.id 0x110 = none)
    (hven_gr_28c : pl.veneerAt getrandomAtom.id 0x28c = none) :
    AbiCallOk onExit
      (pl.atomAddr getrandomAtom.id)
      ctx
      (linuxGetrandomSpec pl bufPtr oldBytes gdq b0 b4) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.RandomV4 in
  let sysV4 : BitVec 32 → V4CallSpec SepProp := fun grFlags =>
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
            ⌜x0 = SYS_GETRANDOM ∧ x1 = bufPtr ∧
              x2 = BitVec.ofNat 64 oldBytes.length ∧ x3.truncate 32 = grFlags ∧
              grFlags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
              grFlags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
              0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT⌝ ∗
            ptsTo bufPtr .full oldBytes
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [r0] =>
          match r0 with
          | .int .w64 ret0 =>
            ∃ₛ bytes : List (BitVec 8),
              ⌜bytes.length = oldBytes.length ∧ ret0 = BitVec.ofNat 64 oldBytes.length⌝ ∗
              ptsTo bufPtr .full bytes
          | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 1 then pl.atomAddr getrandomAvailAtom.id
        else if s = 2 then pl.atomAddr getrandomAvailAtom.id + 4#64
        else if s = 3 then pl.gotSlot (.sym "getrandom" true)
        else 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 4 1 ∧ ∃ grFlags : BitVec 32, spec = sysV4 grFlags
      callsInd := fun _ _ _ => False }
  have hSysFn : ∀ grFlags : BitVec 32,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "syscall")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 128 .sysv) (sysV4 grFlags)) := fun grFlags =>
    fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := 128)
      (callConvToCallSig?_cc4_1 128 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (musl_syscall_getrandom_sym_ok onExit pl ctx bufPtr oldBytes grFlags
        hsym_sys hcode_sys hsym_ret hcode_ret hven_sys_ret)
  have hLower := getrandom_lower_l2 (envCtx := envCtx) 128 hcode_gr hgot_gr
    hven_gr_110 hven_gr_28c rfl rfl rfl
    (fun spec ⟨_, _, grFlags, hspec⟩ => hspec ▸ hSysFn grFlags)
  intro rb cap hsp hcap
  let lenBv : BitVec 64 := BitVec.ofNat 64 oldBytes.length
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] =>
      ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
      ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
      ∃ₛ bytes : List (BitVec 8),
        ⌜bytes.length = oldBytes.length⌝ ∗
        ptsTo bufPtr .full bytes
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.dupl_pers (C := ctx) ?_
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hgot_gr)) ?_
    refine Entails.trans
      (by sep_perm : ctx ∗ GotSlotFrozen pl (.sym "getrandom" true) ∗
        (regsOwn rb ∗ StackBelow rb.sp cap ∗ (linuxGetrandomSpec pl bufPtr oldBytes gdq b0 b4).pre rb) ⊢
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (GotSlotFrozen pl (.sym "getrandom" true) ∗ (linuxGetrandomSpec pl bufPtr oldBytes gdq b0 b4).pre rb)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [linuxGetrandomSpec, allocaRes, allocaResAux, wpFnTerm]
    change ((GotSlotFrozen pl (.sym "getrandom" true) ∗
        (⌜rb.x0 = bufPtr ∧ rb.x1 = lenBv ∧
          0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧ b0 ≠ 0#8⌝ ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
          ptsTo bufPtr .full oldBytes)) ∗
      (⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } getrandom_l2 ab
        _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = bufPtr ∧ rb.x1 = lenBv ∧
        0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧ b0 ≠ 0#8⌝ ∗
      ⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
      ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
      ptsTo bufPtr .full oldBytes ∗
      ptsToUninit (ab 0) 4 ∗
      GotSlotFrozen pl (.sym "getrandom" true)) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hpos, hmax, hb0_ne⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    have hgotPts : GotSlotFrozen pl (.sym "getrandom" true) =
        ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64) := by
      dsimp only [GotSlotFrozen, LinkPlacement.targetBase]
      rw [hsym_gr_null]; rfl
    rw [hgotPts]
    refine Entails.trans
      (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
        (sepConj_mono (shallow_ptsTo_noWrap _ _ _)
          (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (shallow_ptsTo_noWrap _ _ _))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜(pl.atomAddr getrandomAvailAtom.id).toNat + [b0].length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.atomAddr getrandomAvailAtom.id + 4#64).toNat + [b4].length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.gotSlot (.sym "getrandom" true)).toNat + (leBytes64 0#64).length ≤ 2 ^ 64⌝ ∗
          (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
           ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
           ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64) ∗
           ptsTo bufPtr .full oldBytes ∗
           ptsToUninit (ab 0) 4)) ?_
    refine pure_sepConj_elim_left fun hNw0 =>
      pure_sepConj_elim_left fun hNw1 =>
        pure_sepConj_elim_left fun hNw2 => ?_
    simp only [List.length_singleton, length_leBytes64] at hNw0 hNw1 hNw2
    let oB0 : Origin := ⟨.immut gdq, ⟨pl.atomAddr getrandomAvailAtom.id, 1⟩⟩
    let oB4 : Origin := ⟨.immut gdq, ⟨pl.atomAddr getrandomAvailAtom.id + 4#64, 1⟩⟩
    let oGot : Origin := ⟨.immut .discarded, ⟨pl.gotSlot (.sym "getrandom" true), 8⟩⟩
    let memRo : MemState := memState3 oB0 [b0] oB4 [b4] oGot (leBytes64 0#64)
    have hWsRo : memRo.WellSized := memStateOfEntries_wellSized _ fun i o bs hi => by
      match i with
      | 0 => simp [oB0] at hi; rcases hi with ⟨rfl, rfl⟩; rfl
      | 1 => simp [oB4] at hi; rcases hi with ⟨rfl, rfl⟩; rfl
      | 2 => simp [oGot] at hi; rcases hi with ⟨rfl, rfl⟩; exact length_leBytes64 0#64
      | _ + 3 => simp at hi
    have hMemRoInterp : Shallow.interp (L := arm64V4Arch.logic) memRo =
        (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
         ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
         ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64) ∗ emp) := rfl
    let w0 : WorldState SepProp := ⟨memRo, ptsTo bufPtr .full oldBytes ∗ ptsToUninit (ab 0) 4⟩
    have hW0 : (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
        ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
        ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64) ∗
        ptsTo bufPtr .full oldBytes ∗ ptsToUninit (ab 0) 4) ⊢
        (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) := by
      rw [shallow_interpWorld_sep, hMemRoInterp, sepConj_emp]
      dsimp only [w0]; exact by sep_perm
    refine Entails.trans hW0 ?_
    have hLoadB0 : memRo.loadVal .w8 ⟨0, 0, 1⟩ = .int .w8 b0 :=
      loadVal_w8_eq (by simp [MemState.readSlice, memRo, memState3, memStateOfEntries])
    have hLoadB4 : memRo.loadVal .w8 ⟨1, 0, 1⟩ = .int .w8 b4 :=
      loadVal_w8_eq (by simp [MemState.readSlice, memRo, memState3, memStateOfEntries])
    have hLoadGot : memRo.loadVal .w64 ⟨2, 0, 8⟩ = .int .w64 0#64 :=
      loadVal_w64_eq (by
        simp only [MemState.readSlice, memRo, memState3, memStateOfEntries,
          List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop_zero]
        exact List.take_of_length_le (by simp []))
    have hlen_ne0 : lenBv ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
      have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
      simp only [lenBv, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, hp64,
        Nat.mod_eq_of_lt (show oldBytes.length < 18446744073709551616 by omega)] at this
      omega
    have hlen_eq0 : (lenBv == 0#64) = false := beq_eq_false_iff_ne.mpr hlen_ne0
    have hlen_add1_eq0 : (lenBv + 1#64 == 0#64) = false :=
      beq_eq_false_iff_ne.mpr (len_add_one_ne_zero hpos hmax)
    have hb0_zext_eq0 : (BitVec.zeroExtend 32 b0 == 0#32) = false := by
      refine beq_eq_false_iff_ne.mpr fun h0 => hb0_ne ?_
      have h8 := congrArg (BitVec.truncate 8) h0
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using h8
    -- Shared exit helper for Block 19 (`ret []`)
    have hBlock19 : ∀ (v32 : BitVec 32) (bytes : List (BitVec 8)),
        bytes.length = oldBytes.length →
        (ptsTo (ab 0) .full (leBytes32 v32) ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
          ptsTo bufPtr .full bytes ∗
          ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64)) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } getrandom_l2 ab
            (fun rets => |==> ((⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗ emp) ∗ postV4 rets))
            (fun rets => |==> ((⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4 ∗ emp) ∗ postV4 rets))
            (fun out _ => onExit out) 19 [] := fun v32 bytes hblen => by
      wp_erased_enter
      wp_erased_term
      have hrecl : ptsTo (ab 0) .full (leBytes32 v32) ⊢ |==> ptsToUninit (ab 0) 4 := by
        simpa [leBytes32] using ptsTo_uninit_of_full (ab 0) (leBytes32 v32)
      refine Entails.trans (sepConj_mono_left _ hrecl) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      dsimp only [postV4]
      refine Entails.trans
        (by sep_perm : ptsToUninit (ab 0) 4 ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
          ptsTo bufPtr .full bytes ∗
          ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64) ⊢
          ptsToUninit (ab 0) 4 ∗
          (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
            ptsTo bufPtr .full bytes)) ?_
      refine sepConj_mono
        (pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm))
        (sepConj_mono_right _ (sepConj_mono_right _
          (Entails.trans (pure_sepConj_intro_left hblen Entails.rfl)
            (sepExists_intro (fun bs => ⌜bs.length = oldBytes.length⌝ ∗ ptsTo bufPtr .full bs) bytes))))
    -- Block 0: load b0 from GETRANDOM_AVAILABLE+0, check != 0 → Block 1
    wp_erased_enter
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := w0)
      (oid := 0) (o := oB0) (off := 0) rfl hNw0 hWsRo
      (by simp [oB0, envCtx, arm64V4Arch, envGet, bv64_adrp_add_lo12]) (Nat.le_refl 1) ?_
    change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _
        (memRo.loadVal .w8 ⟨0, 0, 1⟩ :: _) _
    rw [hLoadB0]
    wp_erased_pure
    wp_erased_term
    simp only [BitVec.zero_or, hx0, hx1]
    -- Block 1: check len != 0 → Block 2
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    -- Block 2: branch on w2 == 0 (blocking vs insecure/nonblocking)
    wp_erased_enter
    wp_erased_pure
    wp_erased_term
    by_cases hblock : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x2)) == 0#32) = true
    · -- Blocking path: Block 11 → 14 → 15 → 16 → 17 → 19
      simp only [hblock, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := w0)
        (oid := 2) (o := oGot) (off := 0) rfl hNw2 hWsRo
        (by simp [oGot, envCtx, arm64V4Arch, envGet]) (Nat.le_refl 8) ?_
      change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _
          (memRo.loadVal .w64 ⟨2, 0, 8⟩ :: _) _
      rw [hLoadGot]
      wp_erased_pure
      wp_erased_term
      simp only [beq_self_eq_true, ↓reduceIte]
      -- Block 14: store 0#32 at ab 0, call syscall(278, bufPtr, lenBv, 0), check ret + 1 != 0 → Block 15
      wp_erased_enter
      wp_erased_pure
      rw [shallow_interpWorld_sep, hMemRoInterp, sepConj_emp]
      dsimp only [w0]
      wp_erased_store
      have ⟨hfm0, hfe0⟩ := grnd_flags_valid_zero
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := sysV4 0#32)
        (F := ptsTo (ab 0) .full (leBytes32 0#32) ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
          ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))
        ⟨rfl, rfl, 0#32, rfl⟩ ?_ ?_
      · simp only [sysV4, SYS_GETRANDOM, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
          arm64V4Arch_logic_sepConj]
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo bufPtr .full oldBytes ∗
          (ptsTo (ab 0) .full (leBytes32 0#32) ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
            ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, trivial, rfl, rfl, hfm0, hfe0, hpos, hmax⟩ Entails.rfl)
      · intro sysRets
        rw [arm64V4Arch_logic_sepConj]
        rcases sysRets with _ | ⟨sr0, _ | _⟩
        · dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · cases sr0 with
          | int srw ret0 => cases srw with
            | w64 =>
              dsimp only [sysV4]
              refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
              refine sepExists_elim fun bytes => ?_
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜bytes.length = oldBytes.length ∧ ret0 = lenBv⌝ ∗
                (ptsTo (ab 0) .full (leBytes32 0#32) ∗
                  ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
                  ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
                  ptsTo bufPtr .full bytes ∗
                  ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))) ?_
              refine pure_sepConj_elim_left fun ⟨hblen, hret0⟩ => ?_
              subst hret0
              wp_erased_pure
              wp_erased_term
              -- Block 15: lenBv - lenBv = 0, lenBv == lenBv = true, lenBv.ult lenBv = false → Block 16
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              have hult_self : lenBv.ult lenBv = false := by simp [BitVec.ult]
              simp only [hult_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              -- Block 16: condBr 3 (true) → Block 17 → Block 19
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              -- Block 17: br 19 []
              wp_erased_enter
              wp_erased_term
              exact hBlock19 0#32 bytes hblen
            | _ => dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    · -- Insecure/nonblocking path: Block 3 → 4 → 6 → 7 → 8 → 9 → 19
      simp only [hblock, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := w0)
        (oid := 2) (o := oGot) (off := 0) rfl hNw2 hWsRo
        (by simp [oGot, envCtx, arm64V4Arch, envGet, bv64_adrp_add_lo12]) (Nat.le_refl 8) ?_
      change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _
          (memRo.loadVal .w64 ⟨2, 0, 8⟩ :: _) _
      rw [hLoadGot]
      wp_erased_term
      -- Block 4: 0 == 0 → Block 6
      wp_erased_enter
      wp_erased_pure
      wp_erased_term
      simp only [beq_self_eq_true, ↓reduceIte]
      -- Block 6: load b4 from GETRANDOM_AVAILABLE+4, compute grFlags, store, call syscall
      wp_erased_enter
      wp_erased_pure
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := w0)
        (oid := 1) (o := oB4) (off := 0) rfl hNw1 hWsRo
        (by simp [oB4, envCtx, arm64V4Arch, envGet, bv64_adrp_add_lo12]) (Nat.le_refl 1) ?_
      change (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _
          (memRo.loadVal .w8 ⟨1, 0, 1⟩ :: _) _
      rw [hLoadB4]
      wp_erased_pure
      let grFlags : BitVec 32 := if b4 = 0#8 then 1#32 else 4#32
      have hgrFlags_eq :
          (if (BitVec.zeroExtend 32 b4 != 0#32) = true then (4#32 : BitVec 32) else 1#32) =
          grFlags := by
        dsimp only [grFlags]
        by_cases hb4 : b4 = 0#8
        · subst hb4; decide
        · have hne32 : BitVec.zeroExtend 32 b4 ≠ 0#32 := by
            intro h0
            have h8 := congrArg (BitVec.truncate 8) h0
            exact hb4 (by simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using h8)
          simp [hb4, hne32]
      have ⟨hgr_fm, hgr_fe⟩ :
          grFlags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
          grFlags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
        dsimp only [grFlags]
        by_cases hb4 : b4 = 0#8
        · simp [hb4, grnd_flags_valid_nonblock]
        · simp [hb4, grnd_flags_valid_insecure]
      rw [shallow_interpWorld_sep, hMemRoInterp, sepConj_emp]
      dsimp only [w0]
      wp_erased_store
      refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        (spec := sysV4 grFlags)
        (F := ptsTo (ab 0) .full (leBytes32 grFlags) ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
          ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
          ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))
        ⟨rfl, rfl, grFlags, rfl⟩ ?_ ?_
      · simp only [sysV4, SYS_GETRANDOM, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, BitVec.zero_or,
          arm64V4Arch_logic_sepConj]
        have h4tr : BitVec.truncate 32 4#64 = 4#32 := rfl
        have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 grFlags) = grFlags := by
          dsimp only [grFlags]; by_cases hb4 : b4 = 0#8 <;> simp [hb4]
        simp only [h4tr, hgrFlags_eq]
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo bufPtr .full oldBytes ∗
          (ptsTo (ab 0) .full (leBytes32 grFlags) ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
            ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨trivial, trivial, rfl, htr, hgr_fm, hgr_fe, hpos, hmax⟩ Entails.rfl)
      · intro sysRets
        rw [arm64V4Arch_logic_sepConj]
        rcases sysRets with _ | ⟨sr0, _ | _⟩
        · dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · cases sr0 with
          | int srw ret0 => cases srw with
            | w64 =>
              dsimp only [sysV4]
              refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
              refine sepExists_elim fun bytes => ?_
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜bytes.length = oldBytes.length ∧ ret0 = lenBv⌝ ∗
                (ptsTo (ab 0) .full (leBytes32 grFlags) ∗
                  ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
                  ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
                  ptsTo bufPtr .full bytes ∗
                  ptsTo (pl.gotSlot (.sym "getrandom" true)) .discarded (leBytes64 0#64))) ?_
              refine pure_sepConj_elim_left fun ⟨hblen, hret0⟩ => ?_
              subst hret0
              wp_erased_pure
              wp_erased_term
              -- Block 7: lenBv - lenBv = 0, lenBv == lenBv = true, lenBv.ult lenBv = false → Block 8
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              have hult_self : lenBv.ult lenBv = false := by simp [BitVec.ult]
              simp only [hult_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
              -- Block 8: condBr 3 (true) → Block 9 → Block 19
              wp_erased_enter
              wp_erased_pure
              wp_erased_term
              -- Block 9: br 19 []
              wp_erased_enter
              wp_erased_term
              exact hBlock19 grFlags bytes hblen
            | _ => dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        · dsimp only [sysV4]; exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · intro pc'
    dsimp only [linuxGetrandomSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

#derive_fn_specs sym "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandom"
  from linux_getrandom_atom_ok as linux_getrandom_sym_ok

/-! ## 3. `std::sys::random::linux::hashmap_random_keys` -/

/-- AAPCS64 contract for `std::sys::random::linux::hashmap_random_keys() -> (u64, u64)`.
    Fills 16 stack bytes via `linux::getrandom` and returns two arbitrary 64-bit keys in
    `(x0, x1)` while preserving `GETRANDOM_AVAILABLE`. -/
@[expose] def hashmapRandomKeysSpec (pl : LinkPlacement) (gdq : Dfrac)
    (b0 b4 : BitVec 8) : AbiSpec where
  stackNeed := 704
  pre := fun _ =>
    ⌜b0 ≠ 0#8⌝ ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]
  post := fun _ _ =>
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]

#derive_abi_frames hashmapRandomKeysSpec

/-- Atom-level verification of `std::sys::random::linux::hashmap_random_keys`. -/
theorem hashmap_random_keys_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (gdq : Dfrac) (b0 b4 : BitVec 8)
    (hcode_hk : ctx ⊢ CodeAtomLoaded hashmapKeysAtom pl)
    (hcode_gr : ctx ⊢ CodeAtomLoaded getrandomAtom pl)
    (hgot_gr : ctx ⊢ GotSlotFrozen pl (.sym "getrandom" true))
    (hsym_gr_null : pl.symAddr "getrandom" = 0#64)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_hk_gr : pl.veneerAt hashmapKeysAtom.id 0x1c = none)
    (hven_sys_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none)
    (hven_gr_110 : pl.veneerAt getrandomAtom.id 0x110 = none)
    (hven_gr_28c : pl.veneerAt getrandomAtom.id 0x28c = none) :
    AbiCallOk onExit
      (pl.atomAddr hashmapKeysAtom.id)
      ctx
      (hashmapRandomKeysSpec pl gdq b0 b4) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.RandomV4 in
  let getrandomV4 : BitVec 64 → V4CallSpec SepProp := fun bufPtr =>
    { cc := ccId_gpr 3 0
      pre := fun args =>
        match args with
        | [.int .w64 p, .int .w64 lenBv, .int .w64 _] =>
            ⌜p = bufPtr ∧ lenBv = 16#64 ∧ b0 ≠ 0#8⌝ ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
            ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
            ptsTo bufPtr .full (leBytes64 0#64 ++ leBytes64 0#64)
        | _ => ⌜False⌝
      post := fun _ _ =>
        ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
        ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
        ∃ₛ bytes : List (BitVec 8),
          ⌜bytes.length = (leBytes64 0#64 ++ leBytes64 0#64).length⌝ ∗
          ptsTo bufPtr .full bytes }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 3 0 ∧ ∃ bufPtr : BitVec 64, spec = getrandomV4 bufPtr
      callsInd := fun _ _ _ => False }
  have hGrFn : ∀ bufPtr : BitVec 64,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr getrandomAtom.id)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 0 672 .sysv) (getrandomV4 bufPtr)) := by
    intro bufPtr
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_0) (stackNeed := 672)
      (callConvToCallSig?_cc3_0 672 .sysv) (Nat.le_refl _) ?_ ?_
      (linux_getrandom_atom_ok onExit pl ctx bufPtr (leBytes64 0#64 ++ leBytes64 0#64) gdq b0 b4
        hcode_gr hgot_gr hsym_gr_null hsym_sys hcode_sys hsym_ret hcode_ret
        hven_sys_ret hven_gr_110 hven_gr_28c)
    · intro rb
      dsimp only [getrandomV4, linuxGetrandomSpec, readCallConvArgs, cc3_0, List.map]
      refine pure_sepConj_elim_left fun ⟨hp, hlen, hb0⟩ => ?_
      refine pure_sepConj_intro_left ⟨?_, ?_, ?_, ?_, hb0⟩ Entails.rfl
      · exact hp
      · simpa [MachineRegs.readGpr, leBytes64] using hlen
      · decide
      · decide
    · intro _ _
      exact Entails.rfl
  have hLower := hashmapKeys_lower_l2 (envCtx := envCtx) 672 hcode_hk hven_hk_gr
    (fun _ ⟨_, _, bufPtr, hEq⟩ => hEq ▸ hGrFn bufPtr)
  let hkV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 2
      pre := fun _ =>
        ⌜b0 ≠ 0#8⌝ ∗
        ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
        ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]
      post := fun _ _ =>
        ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
        ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] }
  refine abiCallOk_of_v4_tpidr (cc := cc0_2) (v4Spec := hkV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun tp args ab => ?_)
  dsimp only [hkV4, wpFnTerm]
  have hAlloca : allocaRes hashmapKeys_l2.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) := rfl
  rw [hAlloca]
  change ((⌜b0 ≠ 0#8⌝ ∗
      ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
      ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]) ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp)) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } hashmapKeys_l2 ab _ _ _ 0 args
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜b0 ≠ 0#8⌝ ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗
        (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
         ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4])) ?_
  refine pure_sepConj_elim_left fun hb0_ne => ?_
  refine pure_sepConj_elim_left fun hab16 => ?_
  have hSplit16 : ptsToUninit (ab 0) 16 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
    ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by omega)
  rw [hSplit16]
  wp_erased_enter
  wp_erased_pure
  wp_erased_store
  wp_erased_pure
  wp_erased_store
  have hMerge :
      (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 0#64)) =
      ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) :=
    (ptsTo_append (by simp [leBytes64])).symm
  refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := tp } ab (fun out _ => onExit out)
    (spec := getrandomV4 (ab 0)) (F := emp) ⟨rfl, rfl, ab 0, rfl⟩ ?_ ?_
  · simp only [getrandomV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
    change _ ⊢ _
    refine Entails.trans ?_ (Entails.of_eq (sepConj_emp _).symm)
    refine pure_sepConj_intro_left ⟨trivial, trivial, hb0_ne⟩ ?_
    rw [← hMerge]
    sep_perm
  · intro retsGr
    rw [arm64V4Arch_logic_sepConj]
    dsimp only [getrandomV4]
    refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ bytes : List (BitVec 8),
              ⌜bytes.length = (leBytes64 0#64 ++ leBytes64 0#64).length⌝ ∗
              ptsTo (ab 0) .full bytes) ∗
            (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
             ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4])) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun bytes => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜bytes.length = (leBytes64 0#64 ++ leBytes64 0#64).length⌝ ∗
          (ptsTo (ab 0) .full bytes ∗
           ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
           ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4])) ?_
    refine pure_sepConj_elim_left fun hlen_raw => ?_
    have hlen : bytes.length = 16 := by simpa [leBytes64] using hlen_raw
    have h16_eq : bytes =
        leBytes64 (word64OfBytesLE bytes 0) ++ leBytes64 (word64OfBytesLE bytes 8) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        List.drop_zero,
        List.take_of_length_le (l := bytes.drop 8) (by simp [hlen]),
        List.take_append_drop]
    have hSplitBytes :
        ptsTo (ab 0) .full bytes =
          (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE bytes 0)) ∗
           ptsTo (ab 0 + 8#64) .full (leBytes64 (word64OfBytesLE bytes 8))) :=
      (congrArg (ptsTo (ab 0) .full) h16_eq).trans (ptsTo_append (by simp [leBytes64]))
    rw [hSplitBytes]
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    wp_erased_load
    wp_erased_term
    have hUninit16 :
        (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE bytes 0)) ∗
         ptsTo (ab 0 + 8#64) .full (leBytes64 (word64OfBytesLE bytes 8))) ⊢
        |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
      rw [← hSplitBytes, ← hSplit16]
      exact spatial_ptsTo_bupd_uninit_0 Entails.rfl hlen rfl
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (ab 0) .full (leBytes64 (word64OfBytesLE bytes 0)) ∗
             ptsTo (ab 0 + 8#64) .full (leBytes64 (word64OfBytesLE bytes 8))) ∗
            (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
             ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4])) ?_
    refine Entails.trans (sepConj_mono_left _ hUninit16) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗ emp) ∗
            (ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
             ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4])) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left hab16 Entails.rfl)

#derive_fn_specs sym "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keys"
  from hashmap_random_keys_atom_ok as hashmap_random_keys_sym_ok

end VerifiedLibraries.RustStd

end
