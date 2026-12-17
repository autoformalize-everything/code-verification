/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaltstack
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowMake
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowV4
import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowActiveV4

/-!
# Rust `std::sys::pal::unix::stack_overflow::imp` Proofs (`StackOverflow`)

Re-exports `StackOverflowMake` (`make_handler` for `main_thread = true`) and verifies
`drop_handler` (empty `THREAD_INFO` `BTreeMap`, `root = 0#64`) via ProofLib V4 for both:
1. `drop_handler_zero_ok_of_deps` / `drop_handler_zero_sym_ok`: `data = 0#64` (skips
   `sigaltstack`/`munmap`, acquires and releases the empty `THREAD_INFO` mutex).
2. `drop_handler_active_ok_of_deps` / `drop_handler_active_sym_ok`: `data = base + 4096#64`
   (queries `getauxval(51)`, disables the alternate signal stack via `sigaltstackDisablePadSpec`,
   unmaps `[base, base + pgLen)` via `munmap`, and acquires/releases the empty `THREAD_INFO` mutex).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.RtV4

abbrev globalPanicCountSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

abbrev dropHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom

/-- Shared `THREAD_INFO` mutex + `GLOBAL_PANIC_COUNT` resources preserved by `drop_handler` when
    the `THREAD_INFO` `BTreeMap` is empty (`root = 0#64`). -/
@[expose] def dropHandlerMutexSep (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
  ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
  ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64

/-- Contract for `drop_handler(0)` (`stackNeed := 240`, no `sigaltstack` or `munmap` calls). -/
@[expose] def dropHandlerZeroSpec (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  post := fun _ _ =>
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

#derive_abi_frames dropHandlerZeroSpec

/-- Contract for `drop_handler(base + 4096)` (`stackNeed := 304` = `240` local + `64` `munmap`). -/
@[expose] def dropHandlerActiveSpec (pl : LinkPlacement) (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 304
  pre := fun rb =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    let sas : SigAltStack := { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 }
    ⌜rb.x0 = base + 4096#64 ∧
      base + 4096#64 ≠ 0#64 ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + pgLen ≤ USER_VA_LIMIT ∧
      sas.onSigStack (rb.sp - 256#64) = false ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn sas ∗
    protNoneRange base 4096 ∗
    ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  post := fun _ _ =>
    let pgLen := altStackTotalPgLen auxPairs
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (pgLen - 4096) ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

#derive_abi_frames dropHandlerActiveSpec

private theorem unixGlobals_align_facts {u : BitVec 64} (halign : u.toNat % 8 = 0)
    (hbnd : u.toNat + 96 ≤ 2 ^ 64) :
    (u + 64#64).toNat % 4 = 0 ∧ (u + 72#64).toNat % 8 = 0 ∧
    (u + 40#64).toNat % 8 = 0 ∧ (u + 88#64).toNat % 8 = 0 ∧
    ((u + 72#64) &&& 7#64) = 0#64 := by
  have h64 : (u + 64#64).toNat = u.toNat + 64 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 64 < 2 ^ 64; omega)
  have h72 : (u + 72#64).toNat = u.toNat + 72 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 72 < 2 ^ 64; omega)
  have h40 : (u + 40#64).toNat = u.toNat + 40 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 40 < 2 ^ 64; omega)
  have h88 : (u + 88#64).toNat = u.toNat + 88 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 88 < 2 ^ 64; omega)
  have hmask : ((u + 72#64) &&& 7#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (u + 72#64).toNat &&& (2 ^ 3 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  exact ⟨by omega, by omega, by omega, by omega, hmask⟩

private theorem altStack_munmapRegion (base : BitVec 64) {pgLen : Nat} (h4096 : 4096 ≤ pgLen)
    (hlim : pgLen ≤ 2 ^ 36) :
    MunmapRegion
      (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096))
      base pgLen (pgLen - 4096) := by
  have heq_len : 4096 + (pgLen - 4096) = pgLen := by omega
  have heq_ref : 0 + (pgLen - 4096) = pgLen - 4096 := by omega
  have hsep := MunmapRegion.sep
    (.protNone base 4096 (by decide))
    (.uninit (base + 4096#64) (pgLen - 4096) (by omega))
    (by omega)
  rwa [heq_len, heq_ref] at hsep

private theorem abiCallOk_import_pers_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx C : SepProp} [SepPersistent ctx] [SepPersistent C] {spec : AbiSpec}
    (hC : ctx ⊢ C)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => C ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  have h1 := hok rb cap hsp hcap
  have hdup : ctx ⊢ ctx ∗ C :=
    Entails.trans (by rw [← pers_dup ctx]; exact Entails.rfl) (sepConj_mono_right _ hC)
  refine Reaches.mono_pre ?_ h1
  dsimp only
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  sep_perm

private theorem bytesLE8_eq_leBytes64 (v : BitVec 64) :
    Arm64.Obj.bytesLE 8 v = leBytes64 v := by
  rfl

private theorem split_uninit24_slot0 (a : BitVec 64) :
    ptsToUninit a 24 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 1 ∗
        ptsToUninit (a + 17#64) 7) := by
  have h1 := ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 8) (by decide)
  have h3 := ptsToUninit_add (addr := a + 16#64) (m := 1) (n := 7) (by decide)
  rw [h1, h2, show a + 8#64 + 8#64 = a + 16#64 by bv_omega, h3]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_uninit24_uss (a : BitVec 64) :
    ptsToUninit a 24 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 4 ∗ ptsToUninit (a + 12#64) 4 ∗
        ptsToUninit (a + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := a + 8#64) (m := 4) (n := 12) (by decide)
  have h3 := ptsToUninit_add (addr := a + 12#64) (m := 4) (n := 8) (by decide)
  rw [h1, h2, show a + 8#64 + 4#64 = a + 12#64 by bv_omega, h3]
  simp only [BitVec.add_assoc]
  rfl

private theorem reclaim_slot0_uninit24 (a : BitVec 64) (v0 v1 : BitVec 64) (b : BitVec 8) :
    (ptsTo a .full (leBytes64 v0) ∗ ptsTo (a + 8#64) .full (leBytes64 v1) ∗
      ptsTo (a + 16#64) .full [b] ∗ ptsToUninit (a + 17#64) 7) ⊢
    |==> ptsToUninit a 24 := by
  rw [split_uninit24_slot0 a]
  have h0 : ptsTo a .full (leBytes64 v0) ⊢ |==> ptsToUninit a 8 :=
    ptsTo_uninit_of_full a (leBytes64 v0)
  have h1 : ptsTo (a + 8#64) .full (leBytes64 v1) ⊢ |==> ptsToUninit (a + 8#64) 8 :=
    ptsTo_uninit_of_full (a + 8#64) (leBytes64 v1)
  have h2 : ptsTo (a + 16#64) .full [b] ⊢ |==> ptsToUninit (a + 16#64) 1 :=
    ptsTo_uninit_of_full (a + 16#64) [b]
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 (bupd_intro _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private theorem uninit24_of_disable_uss (sp1 stackSz : BitVec 64) :
    (ptsTo sp1 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsToUninit (sp1 + 12#64) 4 ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 stackSz)) ⊢
    |==> ptsToUninit sp1 24 := by
  have hu1 := ptsTo_uninit_of_full sp1 (leBytes64 0#64 ++ leBytes32 SS_DISABLE)
  have hu2 := ptsTo_uninit_of_full (sp1 + 16#64) (leBytes64 stackSz)
  have hl1 : (leBytes64 0#64 ++ leBytes32 SS_DISABLE).length = 12 := rfl
  have hl2 : (leBytes64 stackSz).length = 8 := rfl
  rw [hl1] at hu1
  rw [hl2] at hu2
  have h12_4 : (ptsTo sp1 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsToUninit (sp1 + 12#64) 4) ⊢ |==> ptsToUninit sp1 16 := by
    refine Entails.trans (sepConj_mono_left _ hu1) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [← ptsToUninit_add (addr := sp1) (m := 12) (n := 4) (by decide)]
    exact Entails.rfl
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono h12_4 hu2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := sp1) (m := 16) (n := 8) (by decide)]
  exact Entails.rfl

private theorem merge_disable_uss12 (a : BitVec 64) :
    (ptsTo a .full (leBytes64 0#64) ∗ ptsTo (a + 8#64) .full (leBytes32 2#32)) =
    ptsTo a .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) := by
  symm
  rw [ptsTo_append (by decide)]
  rfl

/-- Frame `ptsToUninit (base + 4096) (pgLen - 4096)` across `sigaltstackDisablePadSpec` to
    discharge `sas.onSigStack (rb.sp - 16#64) = false` automatically from spatial separation
    against `StackBelow rb.sp 48`. -/
private theorem sigaltstack_disable_pad_disjoint {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {base stackSz : BitVec 64} {pgLen : Nat}
    (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT)
    (hsz_lo : 0x3000 ≤ stackSz.toNat)
    (hsz_le : stackSz.toNat + 4096 ≤ pgLen)
    (hok : AbiCallOk onExit entry ctx
      (sigaltstackDisablePadSpec { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } stackSz)) :
    AbiCallOk onExit entry ctx {
      stackNeed := 48
      pre := fun rb =>
        ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64⌝ ∗
        sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
        ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
        ptsToUninit (rb.x0 + 12#64) 4 ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz) ∗
        ptsToUninit (base + 4096#64) (pgLen - 4096)
      post := fun rb rb' =>
        ⌜rb'.x0 = 0#64⌝ ∗
        sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
        ptsTo rb.x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
        ptsToUninit (rb.x0 + 12#64) 4 ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 stackSz) ∗
        ptsToUninit (base + 4096#64) (pgLen - 4096)
    } := by
  intro rb cap hsp hcap
  dsimp only at hcap ⊢
  have hbase4096 : (base + 4096#64).toNat = base.toNat + 4096 := by
    have hu : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change base.toNat + 4096 < 2 ^ 64; omega)
  apply Reaches.assert_pure (φ := rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64) (by sep_frame)
  rintro ⟨h1, h2, h3⟩
  apply Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  apply Reaches.assert_pure (φ :=
    cap = 0 ∨ pgLen - 4096 = 0 ∨
    (rb.sp - BitVec.ofNat 64 cap).toNat + cap ≤ (base + 4096#64).toNat ∨
    (base + 4096#64).toNat + (pgLen - 4096) ≤ (rb.sp - BitVec.ofNat 64 cap).toNat) (by
    dsimp only [StackBelow]
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗ ptsToUninit (base + 4096#64) (pgLen - 4096)) ∗ _) ?_
    exact Entails.trans (sepConj_elim_left _ _) ptsToUninit_disjoint_uninit)
  intro hcases
  have hon : ({ sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } : SigAltStack).onSigStack
      (rb.sp - 16#64) = false := by
    have hcap_lt : cap < 2 ^ 64 := Nat.lt_of_le_of_lt hsp_ge rb.sp.isLt
    have hsub_cap : (rb.sp - BitVec.ofNat 64 cap).toNat = rb.sp.toNat - cap := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
    have hsub_16 : (rb.sp - 16#64).toNat = rb.sp.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 16 ≤ rb.sp.toNat; omega)]
      rfl
    have hlt_or_gt : (rb.sp - 16#64).toNat ≤ (base + 4096#64).toNat ∨
        (base + 4096#64).toNat + stackSz.toNat < (rb.sp - 16#64).toNat := by
      rcases hcases with h0 | h0 | hle | hge
      · omega
      · omega
      · left; omega
      · right; omega
    unfold SigAltStack.onSigStack
    dsimp only [SigAltStack.autodisarm]
    simp only [Bool.and_eq_false_iff]
    rcases hlt_or_gt with hle | hgt
    · left; right
      rw [BitVec.ult]; simp only [decide_eq_false_iff_not]; omega
    · right
      rw [BitVec.ule, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      simp only [decide_eq_false_iff_not]; omega
  have hbase_call := Reaches.frame (ptsToUninit (base + 4096#64) (pgLen - 4096)) (hok rb cap hsp hcap)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hbase_call)
  · dsimp only [sigaltstackDisablePadSpec]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨h1, h2, h3, hon⟩ Entails.rfl)))))
    sep_cancel
  · intro pc'
    dsimp only [sigaltstackDisablePadSpec]
    rw [sepConj_assoc]
    refine sepConj_mono_right _ ?_
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun rb' => ?_
    sep_cancel

private theorem dropActive_ab_facts {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 240
      [.pad 8, .localAlloca 0 24, .pad 56, .localAlloca 1 24, .pad 48,
       .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved] ab) :
    ab 0 + 152#64 - 0x48#64 = ab 1 ∧
    ab 0 + 152#64 + 0xffffffffffffffb8#64 = ab 1 ∧
    ab 0 + 152#64 + 0xffffffffffffffc0#64 = ab 1 + 8#64 ∧
    ab 0 + 152#64 + 0xffffffffffffffc8#64 = ab 1 + 16#64 ∧
    ab 1 ≠ 0#64 := by
  rcases hAb with ⟨sp0, hsp0, rfl⟩
  have hab0 : frameChunksAb sp0 240
      [.pad 8, .localAlloca 0 24, .pad 56, .localAlloca 1 24, .pad 48,
       .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved] 0 =
      sp0 + (-232#64) := rfl
  have hab1 : frameChunksAb sp0 240
      [.pad 8, .localAlloca 0 24, .pad 56, .localAlloca 1 24, .pad 48,
       .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved] 1 =
      sp0 + (-152#64) := rfl
  rw [hab0, hab1]
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, ?_⟩
  intro h0
  have hmod : (sp0 + (-152#64)).toNat % 16 = 0 := by rw [h0]; rfl
  bv_omega

/-- Shared V4 WP proof of `drop_handler` blocks 2..11 (mutex acquire, `GLOBAL_PANIC_COUNT` check,
    empty `THREAD_INFO` root check, atomic release, mutex unlock, return). -/
private theorem dropHandler_fromBlock2_wp
    (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (fn : V4Fn) (postInner : SepProp) (tailPost : List Val → SepProp) (R : SepProp)
    (errnoV4 cas4V4 cas8V4 swp4V4 : V4CallSpec SepProp)
    (sErrno sCas4 sCas8 sSwp4 : SymId)
    (hSym0 : envCtx.symAddr 0 = unixGlobalsAddr pl)
    (hSym1 : envCtx.symAddr 1 = pl.gotSlot (.sym globalPanicCountSym false))
    (halign : (unixGlobalsAddr pl).toNat % 8 = 0)
    (hbnd : (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64)
    (hCallErrno : envCtx.calls sErrno (ccId_gpr 0 1) errnoV4)
    (hCallCas4 : envCtx.calls sCas4 (ccId_gpr 3 1) cas4V4)
    (hCallCas8 : envCtx.calls sCas8 (ccId_gpr 3 1) cas8V4)
    (hCallSwp4 : envCtx.calls sSwp4 (ccId_gpr 2 1) swp4V4)
    (hErrnoSpec : errnoV4 = {
      cc := ccId_gpr 0 1,
      pre := fun _ => tpidrOwn .discarded tp,
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] => ⌜r0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp
        | _ => ⌜False⌝ })
    (hCas4Spec : cas4V4 = {
      cc := ccId_gpr 3 1,
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
            ⌜addr.toNat % 4 = 0⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 addr .full 0#32
        | _ => ⌜False⌝,
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
            ⌜r0 = (0#32).zeroExtend 64⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 addr .full (if 0#32 == x0.truncate 32 then x1.truncate 32 else 0#32)
        | _, _ => ⌜False⌝ })
    (hCas8Spec : cas8V4 = {
      cc := ccId_gpr 3 1,
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
            ⌜addr.toNat % 8 = 0⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 addr .full 0#64
        | _ => ⌜False⌝,
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
            ⌜r0 = 0#64⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 addr .full (if 0#64 == x0 then x1 else 0#64)
        | _, _ => ⌜False⌝ })
    (hSwp4Spec : swp4V4 = {
      cc := ccId_gpr 2 1,
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 addr] =>
            ⌜addr.toNat % 4 = 0⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 addr .full 1#32
        | _ => ⌜False⌝,
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 addr], [.int .w64 r0] =>
            ⌜r0 = (1#32).zeroExtend 64⌝ ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 addr .full (x0.truncate 32)
        | _, _ => ⌜False⌝ })
    (hB2 : fn.blocks[2]? = some {
      params := [],
      ops := [.call sErrno 1 [],
              .pure (.symAddr 0 64) [],
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 2],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w64 0#64) [],
              .pure (.const .w32 1#32) [],
              .pure (.const .w64 1#64) [],
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 9],
              .call sCas4 16 [4, 2, 10],
              .pure (.trunc .w64 .w32) [0],
              .pure (.const .w32 0#32) [],
              .pure (.cmp .ne .w32) [1, 0]],
      term := .condBr 0 12 [] 3 [12, 14] })
    (hB3 : fn.blocks[3]? = some {
      params := [.int .w64, .int .w64],
      ops := [.pure (.symAddr 1 0) [],
              .load .w64 0,
              .load .w64 0,
              .pure (.const .w64 0x7fffffffffffffff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .ne .w64) [1, 0]],
      term := .condBr 0 13 [] 4 [8, 7, 5] })
    (hB4 : fn.blocks[4]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [.pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 4#64) [],
              .pure (.bin .add .w64) [6, 0],
              .load .w8 0,
              .pure (.zext .w8 .w64) [0],
              .pure (.const .w64 8#64) [],
              .pure (.bin .add .w64) [10, 0],
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 0#64) [],
              .pure (.const .w64 0#64) [],
              .pure (.bin .or .w64) [0, 16],
              .pure (.allocaAddr 0 16) [],
              .pure (.const .w8 0#8) [],
              .store .w8 1 0,
              .pure (.zext .w8 .w32) [10],
              .pure (.const .w32 0#32) [],
              .pure (.bin .sub .w32) [1, 0],
              .pure (.const .w32 0#32) [],
              .pure (.cmp .slt .w32) [3, 0],
              .pure (.cmp .eq .w32) [4, 3],
              .pure (.cmp .uge .w32) [5, 4],
              .pure (.ovf .subS .w32) [6, 5],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 1#32) [],
              .pure (.const .w32 1#32) [],
              .pure (.select (.int .w32)) [6, 3, 0],
              .pure (.zext .w32 .w64) [0],
              .pure (.allocaAddr 0 0) [],
              .store .w64 0 1,
              .pure (.const .w64 8#64) [],
              .pure (.bin .add .w64) [1, 0],
              .store .w64 0 35,
              .call sCas8 16 [21, 19, 24],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0]],
      term := .condBr 0 6 [37, 33] 5 [] })
    (hB6 : fn.blocks[6]? = some {
      params := [.int .w64, .int .w64],
      ops := [.pure (.symAddr 0 40) [],
              .pure (.const .w64 0xfffffffffffff000#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.symAddr 0 72) [],
              .pure (.symAddr 0 40) [],
              .pure (.const .w64 0xfff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.bin .add .w64) [4, 0],
              .load .w64 0,
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0]],
      term := .condBr 0 8 [12, 11, 7] 7 [] })
    (hB8 : fn.blocks[8]? = some {
      params := [.int .w64, .int .w64, .int .w64],
      ops := [.pure (.const .w64 7#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0],
              .assert 0,
              .pure (.const .w64 0#64) [],
              .storeAtm .w64 .release 5 0,
              .pure (.const .w64 1#64) [],
              .pure (.bin .and .w64) [7, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .ne .w64) [1, 0]],
      term := .condBr 0 10 [] 9 [11] })
    (hB9 : fn.blocks[9]? = some {
      params := [.int .w64],
      ops := [.load .w64 0,
              .pure (.const .w64 0x7fffffffffffffff#64) [],
              .pure (.bin .and .w64) [1, 0],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .ne .w64) [1, 0]],
      term := .condBr 0 15 [] 10 [] })
    (hB10 : fn.blocks[10]? = some {
      params := [],
      ops := [.pure (.symAddr 0 64) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w32 0#32) [],
              .pure (.const .w64 0#64) [],
              .call sSwp4 11 [0, 4],
              .pure (.trunc .w64 .w32) [0],
              .pure (.const .w32 2#32) [],
              .pure (.cmp .eq .w32) [1, 0]],
      term := .condBr 0 14 [] 11 [] })
    (hB11 : fn.blocks[11]? = some { params := [], ops := [], term := .ret [] })
    (hDone : (ptsToUninit (ab 0) 24 ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗ R) ⊢ |==> postInner) :
    (GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
      ptsToUninit (ab 0) 24 ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab (fun _ => |==> postInner) tailPost onExit 2 [] := by
  subst hErrnoSpec hCas4Spec hCas8Spec hSwp4Spec
  obtain ⟨h64_al, h72_al, _h40_al, _h88_al, h72_mask⟩ := unixGlobals_align_facts halign hbnd
  dsimp only [dropHandlerMutexSep, GotSlotFrozen, LinkPlacement.targetBase, ptsToU64, ptsToU32, ptsToU8]
  rw [bytesLE8_eq_leBytes64, split_uninit24_slot0 (ab 0)]
  -- Block 2: __errno_location + __aarch64_cas4_acq
  apply wpBlockTerm_step_erased (hBlk := hB2)
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ tpidrOwn .discarded tp ∗ _) ?_
  apply wpOps_call_eq _ [] rfl hCallErrno
  intro retErrno
  cases retErrno with
  | nil => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
  | cons r0 rs =>
    cases rs with
    | cons _ _ =>
      cases r0 with
      | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
      | int w _ => cases w <;> exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
    | nil =>
      cases r0 with
      | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
      | int w r0v =>
        cases w with
        | w8 | w16 | w32 => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
        | w64 =>
          dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜r0v = tp - 0xa4#64⌝ ∗ _) ?_
          apply pure_sepConj_elim_left; rintro rfl
          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 64#64)) (by
            change Val.int .w64 (envCtx.symAddr 0 + 64#64) = Val.int .w64 (unixGlobalsAddr pl + 64#64)
            rw [hSym0])
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w64 (tp - 0xa4#64)) (by
            change Val.int .w64 (0#64 ||| (tp - 0xa4#64)) = Val.int .w64 (tp - 0xa4#64)
            rw [BitVec.zero_or])
          apply wpOps_pure_eq (.int .w32 0#32) rfl
          apply wpOps_pure_eq (.int .w32 0#32) rfl
          apply wpOps_pure_eq (.int .w32 0#32) rfl
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w32 1#32) rfl
          apply wpOps_pure_eq (.int .w64 1#64) rfl
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 64#64)) (by
            change Val.int .w64 (0#64 ||| (unixGlobalsAddr pl + 64#64)) = Val.int .w64 (unixGlobalsAddr pl + 64#64)
            rw [BitVec.zero_or])
          refine Entails.trans (by
            sep_frame; exact Entails.rfl : _ ⊢
              (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
               ptsTo (unixGlobalsAddr pl + 64#64) .full (leBytes32 0#32)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (by
            dsimp only [ptsToU8, ptsToU32]
            exact pure_sepConj_intro_left h64_al Entails.rfl :
              (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
               ptsTo (unixGlobalsAddr pl + 64#64) .full (leBytes32 0#32)) ⊢
                ⌜(unixGlobalsAddr pl + 64#64).toNat % 4 = 0⌝ ∗
                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32)) ?_
          apply wpOps_call_eq _ [.int .w64 0#64, .int .w64 1#64, .int .w64 (unixGlobalsAddr pl + 64#64)] rfl hCallCas4
          intro retCas4
          cases retCas4 with
          | nil => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
          | cons rc0 rcs =>
            cases rcs with
            | cons _ _ =>
              cases rc0 with
              | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
              | int w _ => cases w <;> exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
            | nil =>
              cases rc0 with
              | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
              | int w rc0v =>
                cases w with
                | w8 | w16 | w32 => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                | w64 =>
                  dsimp only [ptsToU8, ptsToU32, List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.singleton_append]
                  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜rc0v = (0#32).zeroExtend 64⌝ ∗ _) ?_
                  apply pure_sepConj_elim_left; rintro rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.bool false) rfl
                  apply wpOps_nil_erased (A := arm64V4Arch)
                  apply wpTerm_condBr_false [.int .w64 (tp - 0xa4#64), .int .w64 (unixGlobalsAddr pl + 64#64)] rfl rfl
                  -- Block 3: GOT load GLOBAL_PANIC_COUNT + tst
                  apply wpBlockTerm_step_erased (hBlk := hB3)
                  apply wpOps_pure_eq (.int .w64 (pl.gotSlot (.sym globalPanicCountSym false))) (by
                    change Val.int .w64 (envCtx.symAddr 1 + 0#64) = _
                    rw [hSym1, BitVec.add_zero])
                  refine Entails.trans (by
                    sep_frame; exact Entails.rfl : _ ⊢
                      ptsTo (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
                        (leBytes64 (pl.symAddr globalPanicCountSym)) ∗ _) ?_
                  apply wpOps_load_eq (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
                    (leBytes64 (pl.symAddr globalPanicCountSym))
                    (.int .w64 (pl.symAddr globalPanicCountSym)) rfl rfl
                    (decodeLE_w64 (pl.symAddr globalPanicCountSym))
                  refine Entails.trans (by
                    sep_frame; exact Entails.rfl : _ ⊢
                      ptsTo (pl.symAddr globalPanicCountSym) dqPanic (leBytes64 0#64) ∗ _) ?_
                  apply wpOps_load_eq (pl.symAddr globalPanicCountSym) dqPanic (leBytes64 0#64)
                    (.int .w64 0#64) rfl rfl (decodeLE_w64 0#64)
                  apply wpOps_pure_eq (.int .w64 0x7fffffffffffffff#64) rfl
                  apply wpOps_pure_eq (.int .w64 0#64) (by
                    change Val.int .w64 (0#64 &&& 0x7fffffffffffffff#64) = Val.int .w64 0#64
                    rw [BitVec.zero_and])
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.bool false) rfl
                  apply wpOps_nil_erased (A := arm64V4Arch)
                  apply wpTerm_condBr_false
                    [.int .w64 (tp - 0xa4#64), .int .w64 (unixGlobalsAddr pl + 64#64),
                     .int .w64 (pl.symAddr globalPanicCountSym)] rfl rfl
                  -- Block 4: poison byte + local stack + __aarch64_cas8_acq
                  apply wpBlockTerm_step_erased (hBlk := hB4)
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 4#64) rfl
                  apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 68#64)) (by
                    change Val.int .w64 (unixGlobalsAddr pl + 64#64 + 4#64) =
                      Val.int .w64 (unixGlobalsAddr pl + 68#64)
                    congr 1; bv_omega)
                  refine Entails.trans (by
                    sep_frame; exact Entails.rfl : _ ⊢ ptsTo (unixGlobalsAddr pl + 68#64) dqPoison [0#8] ∗ _) ?_
                  apply wpOps_load_eq (unixGlobalsAddr pl + 68#64) dqPoison [0#8] (.int .w8 0#8) rfl rfl (decodeLE_w8 0#8)
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 8#64) rfl
                  apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 72#64)) (by
                    change Val.int .w64 (unixGlobalsAddr pl + 64#64 + 8#64) =
                      Val.int .w64 (unixGlobalsAddr pl + 72#64)
                    congr 1; bv_omega)
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 (tp - 0xa4#64)) (by
                    change Val.int .w64 (0#64 ||| (tp - 0xa4#64)) = Val.int .w64 (tp - 0xa4#64)
                    rw [BitVec.zero_or])
                  apply wpOps_pure_eq (.int .w64 (ab 0 + 16#64)) rfl
                  apply wpOps_pure_eq (.int .w8 0#8) rfl
                  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 16#64) MemW.w8.bytes ∗ _) ?_
                  apply wpOps_store_uninit_eq (ab 0 + 16#64) [0#8] rfl (encodeLE_w8 0#8)
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) (by
                    change Val.int .w32 (0#32 - 0#32) = Val.int .w32 0#32; congr 1)
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.bool false) rfl
                  apply wpOps_pure_eq (.bool true) rfl
                  apply wpOps_pure_eq (.bool true) rfl
                  apply wpOps_pure_eq (.bool false) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) rfl
                  apply wpOps_pure_eq (.int .w32 1#32) rfl
                  apply wpOps_pure_eq (.int .w32 1#32) rfl
                  apply wpOps_pure_eq (.int .w32 0#32) (by
                    rw [show envGetList _ [6, 3, 0] = [.bool true, .int .w32 0#32, .int .w32 1#32] from rfl]
                    simp [evalCorePureOp, Val.ty, Val.asBool])
                  apply wpOps_pure_eq (.int .w64 0#64) rfl
                  apply wpOps_pure_eq (.int .w64 (ab 0)) (by
                    change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
                  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0) MemW.w64.bytes ∗ _) ?_
                  apply wpOps_store_uninit_eq (ab 0) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
                  apply wpOps_pure_eq (.int .w64 8#64) rfl
                  apply wpOps_pure_eq (.int .w64 (ab 0 + 8#64)) rfl
                  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 8#64) MemW.w64.bytes ∗ _) ?_
                  apply wpOps_store_uninit_eq (ab 0 + 8#64) (leBytes64 (unixGlobalsAddr pl + 64#64)) rfl
                    (encodeLE_w64 (unixGlobalsAddr pl + 64#64))
                  refine Entails.trans (by
                    sep_frame; exact Entails.rfl : _ ⊢
                      (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                       ptsTo (unixGlobalsAddr pl + 72#64) .full (leBytes64 0#64)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ (by
                    dsimp only [ptsToU8, ptsToU64]
                    exact pure_sepConj_intro_left h72_al Entails.rfl :
                      (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                       ptsTo (unixGlobalsAddr pl + 72#64) .full (leBytes64 0#64)) ⊢
                        ⌜(unixGlobalsAddr pl + 72#64).toNat % 8 = 0⌝ ∗
                        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                        ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64)) ?_
                  apply wpOps_call_eq _ [.int .w64 0#64, .int .w64 (tp - 0xa4#64), .int .w64 (unixGlobalsAddr pl + 72#64)]
                    rfl hCallCas8
                  intro retCas8
                  cases retCas8 with
                  | nil => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                  | cons rc8 rcs8 =>
                    cases rcs8 with
                    | cons _ _ =>
                      cases rc8 with
                      | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                      | int w _ => cases w <;> exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                    | nil =>
                      cases rc8 with
                      | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                      | int w rc8v =>
                        cases w with
                        | w8 | w16 | w32 => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                        | w64 =>
                          dsimp only [ptsToU8, ptsToU64, List.reverse_cons, List.reverse_nil,
                            List.nil_append, List.singleton_append]
                          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜rc8v = 0#64⌝ ∗ _) ?_
                          apply pure_sepConj_elim_left; rintro rfl
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          apply wpOps_pure_eq (.bool true) rfl
                          apply wpOps_nil_erased (A := arm64V4Arch)
                          apply wpTerm_condBr_true [.int .w64 (pl.symAddr globalPanicCountSym), .int .w64 0#64] rfl rfl
                          -- Block 6: load THREAD_INFO root = 0
                          apply wpBlockTerm_step_erased (hBlk := hB6)
                          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 40#64)) (by
                            change Val.int .w64 (envCtx.symAddr 0 + 40#64) = Val.int .w64 (unixGlobalsAddr pl + 40#64)
                            rw [hSym0])
                          apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
                          apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 40#64) &&& 0xfffffffffffff000#64)) rfl
                          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 72#64)) (by
                            change Val.int .w64 (envCtx.symAddr 0 + 72#64) = Val.int .w64 (unixGlobalsAddr pl + 72#64)
                            rw [hSym0])
                          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 40#64)) (by
                            change Val.int .w64 (envCtx.symAddr 0 + 40#64) = Val.int .w64 (unixGlobalsAddr pl + 40#64)
                            rw [hSym0])
                          apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
                          apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 40#64) &&& 0xfff#64)) rfl
                          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 40#64)) (by
                            change Val.int .w64 (((unixGlobalsAddr pl + 40#64) &&& 0xfffffffffffff000#64) +
                              ((unixGlobalsAddr pl + 40#64) &&& 0xfff#64)) = Val.int .w64 (unixGlobalsAddr pl + 40#64)
                            rw [bv_page_lo12_add])
                          refine Entails.trans (by
                            sep_frame; exact Entails.rfl : _ ⊢
                              ptsTo (unixGlobalsAddr pl + 40#64) dqRoot (leBytes64 0#64) ∗ _) ?_
                          apply wpOps_load_eq (unixGlobalsAddr pl + 40#64) dqRoot (leBytes64 0#64)
                            (.int .w64 0#64) rfl rfl (decodeLE_w64 0#64)
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          apply wpOps_pure_eq (.bool true) rfl
                          apply wpOps_nil_erased (A := arm64V4Arch)
                          apply wpTerm_condBr_true
                            [.int .w64 (pl.symAddr globalPanicCountSym), .int .w64 0#64,
                             .int .w64 (unixGlobalsAddr pl + 72#64)] rfl rfl
                          -- Block 8: stlr xzr, [unixGlobals + 72]
                          apply wpBlockTerm_step_erased (hBlk := hB8)
                          apply wpOps_pure_eq (.int .w64 7#64) rfl
                          apply wpOps_pure_eq (.int .w64 0#64) (by
                            change Val.int .w64 ((unixGlobalsAddr pl + 72#64) &&& 7#64) = Val.int .w64 0#64
                            rw [h72_mask])
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          apply wpOps_pure_eq (.bool true) rfl
                          apply wpOps_assert_erased (A := arm64V4Arch) rfl
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          refine Entails.trans (by
                            sep_frame; exact Entails.rfl : _ ⊢
                              ptsTo (unixGlobalsAddr pl + 72#64) .full (leBytes64 (tp - 0xa4#64)) ∗ _) ?_
                          apply wpOps_storeAtm_full_eq (unixGlobalsAddr pl + 72#64)
                            (leBytes64 (tp - 0xa4#64)) (leBytes64 0#64) rfl rfl (encodeLE_w64 0#64)
                          apply wpOps_pure_eq (.int .w64 1#64) rfl
                          apply wpOps_pure_eq (.int .w64 0#64) (by
                            change Val.int .w64 (0#64 &&& 1#64) = Val.int .w64 0#64; rw [BitVec.zero_and])
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          apply wpOps_pure_eq (.bool false) rfl
                          apply wpOps_nil_erased (A := arm64V4Arch)
                          apply wpTerm_condBr_false [.int .w64 (pl.symAddr globalPanicCountSym)] rfl rfl
                          -- Block 9: re-check GLOBAL_PANIC_COUNT = 0
                          apply wpBlockTerm_step_erased (hBlk := hB9)
                          refine Entails.trans (by
                            sep_frame; exact Entails.rfl : _ ⊢
                              ptsTo (pl.symAddr globalPanicCountSym) dqPanic (leBytes64 0#64) ∗ _) ?_
                          apply wpOps_load_eq (pl.symAddr globalPanicCountSym) dqPanic (leBytes64 0#64)
                            (.int .w64 0#64) rfl rfl (decodeLE_w64 0#64)
                          apply wpOps_pure_eq (.int .w64 0x7fffffffffffffff#64) rfl
                          apply wpOps_pure_eq (.int .w64 0#64) (by
                            change Val.int .w64 (0#64 &&& 0x7fffffffffffffff#64) = Val.int .w64 0#64
                            rw [BitVec.zero_and])
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          apply wpOps_pure_eq (.bool false) rfl
                          apply wpOps_nil_erased (A := arm64V4Arch)
                          apply wpTerm_condBr_false [] rfl rfl
                          -- Block 10: __aarch64_swp4_rel
                          apply wpBlockTerm_step_erased (hBlk := hB10)
                          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 64#64)) (by
                            change Val.int .w64 (envCtx.symAddr 0 + 64#64) = Val.int .w64 (unixGlobalsAddr pl + 64#64)
                            rw [hSym0])
                          apply wpOps_pure_eq (.int .w32 0#32) rfl
                          apply wpOps_pure_eq (.int .w32 0#32) rfl
                          apply wpOps_pure_eq (.int .w32 0#32) rfl
                          apply wpOps_pure_eq (.int .w64 0#64) rfl
                          refine Entails.trans (by
                            sep_frame; exact Entails.rfl : _ ⊢
                              (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                               ptsTo (unixGlobalsAddr pl + 64#64) .full (leBytes32 1#32)) ∗ _) ?_
                          refine Entails.trans (sepConj_mono_left _ (by
                            dsimp only [ptsToU8, ptsToU32]
                            exact pure_sepConj_intro_left h64_al Entails.rfl :
                              (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                               ptsTo (unixGlobalsAddr pl + 64#64) .full (leBytes32 1#32)) ⊢
                                ⌜(unixGlobalsAddr pl + 64#64).toNat % 4 = 0⌝ ∗
                                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                                ptsToU32 (unixGlobalsAddr pl + 64#64) .full 1#32)) ?_
                          apply wpOps_call_eq _ [.int .w64 0#64, .int .w64 (unixGlobalsAddr pl + 64#64)] rfl hCallSwp4
                          intro retSwp
                          cases retSwp with
                          | nil => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                          | cons rs0 rss =>
                            cases rss with
                            | cons _ _ =>
                              cases rs0 with
                              | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                              | int w _ => cases w <;> exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                            | nil =>
                              cases rs0 with
                              | bool _ | v128 _ => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                              | int w rs0v =>
                                cases w with
                                | w8 | w16 | w32 => exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                                | w64 =>
                                  dsimp only [ptsToU8, ptsToU32, List.reverse_cons, List.reverse_nil,
                                    List.nil_append, List.singleton_append]
                                  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜rs0v = (1#32).zeroExtend 64⌝ ∗ _) ?_
                                  apply pure_sepConj_elim_left; rintro rfl
                                  apply wpOps_pure_eq (.int .w32 1#32) rfl
                                  apply wpOps_pure_eq (.int .w32 2#32) rfl
                                  apply wpOps_pure_eq (.bool false) rfl
                                  apply wpOps_nil_erased (A := arm64V4Arch)
                                  apply wpTerm_condBr_false [] rfl rfl
                                  -- Block 11: ret
                                  apply wpBlockTerm_step_erased (hBlk := hB11)
                                  apply wpOps_nil_erased (A := arm64V4Arch)
                                  apply wpTerm_ret_eq [] rfl
                                  refine Entails.trans (by
                                    sep_frame; exact Entails.rfl : _ ⊢
                                      (ptsTo (ab 0) .full (leBytes64 0#64) ∗
                                       ptsTo (ab 0 + 8#64) .full (leBytes64 (unixGlobalsAddr pl + 64#64)) ∗
                                       ptsTo (ab 0 + 16#64) .full [0#8] ∗
                                       ptsToUninit (ab 0 + 17#64) 7) ∗ _) ?_
                                  refine Entails.trans (sepConj_mono_left _
                                    (reclaim_slot0_uninit24 (ab 0) 0#64 (unixGlobalsAddr pl + 64#64) 0#8)) ?_
                                  rw [← bupd_trans postInner]
                                  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by
                                    refine Entails.trans ?_ hDone
                                    dsimp only [dropHandlerMutexSep, ptsToU64, ptsToU32, ptsToU8]
                                    sep_cancel))

/-- Parameterized `CodeAtom` proof of `drop_handler(0)` (no `sigaltstack` or `munmap`). -/
theorem drop_handler_zero_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id)
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx)
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag) := by
  let errnoV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 1,
    pre := fun _ => tpidrOwn .discarded tp,
    post := fun _ rets =>
      match rets with
      | [.int .w64 r0] => ⌜r0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp
      | _ => ⌜False⌝
  }
  let cas4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 0#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (0#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (if 0#32 == x0.truncate 32 then x1.truncate 32 else 0#32)
      | _, _ => ⌜False⌝
  }
  let cas8V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 8 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 addr .full 0#64
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = 0#64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 addr .full (if 0#64 == x0 then x1 else 0#64)
      | _, _ => ⌜False⌝
  }
  let swp4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 1#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (1#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (x0.truncate 32)
      | _, _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == 0 then unixGlobalsAddr pl
      else pl.gotSlot (.sym globalPanicCountSym false),
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 0 1 ∧ spec = errnoV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ spec = cas4V4) ∨
      (sym = 2 ∧ cc = ccId_gpr 3 1 ∧ spec = cas8V4) ∨
      (sym = 3 ∧ cc = ccId_gpr 2 1 ∧ spec = swp4V4),
    callsInd := fun _ _ _ => False
  }
  have hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__errno_location")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc0_1 0 .sysv) (Nat.le_refl _)
        (fun _ => by dsimp only [errnoV4, errnoLocationSpec]; exact Entails.rfl)
        (fun _ rb' => by
          rw [show readCallConvRets cc0_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [errnoV4, errnoLocationSpec]; sep_perm)
        (AbiCallOk.mono_ctx (by sep_cancel) herrno)
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 3 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hcas4)
    · nomatch h
    · nomatch h
  have hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 3 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [cas8V4, aarch64Cas8AcqSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [cas8V4, aarch64Cas8AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hcas8)
    · nomatch h
  have hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 2 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc2_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl,
              show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hswp4)
  have hLower := dropHandlerZero_lower_l2 (envCtx := envCtx)
    (by sep_cancel) (by sep_cancel) hven_68 hven_84 hven_c8 hven_2d4 rfl rfl
    hCall0 hCall1 hCall2 hCall3
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args =>
      GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
      ⌜args = [.int .w64 0#64] ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧
        (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag,
    post := fun _ _ =>
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  }
  refine abiCallOk_import_pers_ctx (C := GotSlotFrozen pl (.sym globalPanicCountSym false)) (by sep_cancel) ?_
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      dsimp only [dropHandlerZeroSpec, v4Spec]
      rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜rb.x0 = 0#64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; rintro ⟨hx0, hal, hbnd⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨by rw [hx0], hal, hbnd⟩ Entails.rfl))
      sep_cancel)
    (fun _ _ => by dsimp only [dropHandlerZeroSpec, v4Spec]; exact Entails.rfl)
    hLower ?_
  intro args ab _hAb
  dsimp only [v4Spec, allocaRes, allocaResAux, dropHandlerZero_l2]
  refine Entails.trans (by sep_cancel : _ ⊢
    ⌜args = [.int .w64 0#64] ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
    ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
    (GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
      ptsToUninit (ab 0) 24 ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗ emp)) ?_
  apply pure_sepConj_elim_left; rintro ⟨rfl, halign, hbnd⟩
  apply pure_sepConj_elim_left; intro hB0
  -- Block 0: cbz x0, 0x68 (taken!)
  apply wpBlockTerm_step_erased (blk := dropHandlerZero_l2.blocks[0]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 0#64) rfl
  apply wpOps_pure_eq (.bool true) rfl
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_condBr_true [] rfl rfl
  exact dropHandler_fromBlock2_wp pl tp dqLse dqPanic dqRoot dqPoison lseFlag envCtx ab _
    dropHandlerZero_l2 _ _ emp errnoV4 cas4V4 cas8V4 swp4V4 0 1 2 3 rfl rfl halign hbnd
    (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hB0 Entails.rfl))
      sep_cancel)

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler"]
theorem drop_handler_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler" =
      pl.atomAddr dropHandlerAtom.id)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler")
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
        calleeCtx)
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag) := by
  rw [hsym]
  exact drop_handler_zero_ok_of_deps onExit pl calleeCtx tp
    dqLse dqPanic dqRoot dqPoison lseFlag
    herrno hcas4 hcas8 hswp4 hven_68 hven_84 hven_c8 hven_2d4

/-- Parameterized `CodeAtom` proof of `drop_handler(base + 4096)`. -/
theorem drop_handler_active_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec
        (protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none)
    (hven_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none)
    (hven_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none)
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id)
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
        calleeCtx)
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs) := by
  let stackSz := altStackDataSize auxPairs
  let pgLen := altStackTotalPgLen auxPairs
  let sas : SigAltStack := { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 }
  let getauxvalV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1,
    pre := fun args =>
      match args with
      | [.int .w64 key] =>
          ⌜key ≠ 23#64 ∧ key ≠ 0#64 ∧ (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
            auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 key], [.int .w64 r0] =>
          ⌜r0 = lookupAuxvFirst auxPairs key⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _, _ => ⌜False⌝
  }
  let sasV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0, .int .w64 x1] =>
          ⌜x0 ≠ 0#64 ∧ x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧
            base.toNat + pgLen ≤ USER_VA_LIMIT ∧ 0x3000 ≤ stackSz.toNat ∧ stackSz.toNat + 4096 ≤ pgLen⌝ ∗
          sigAltStackOwn sas ∗
          ptsTo x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
          ptsToUninit (x0 + 12#64) 4 ∗
          ptsTo (x0 + 16#64) .full (leBytes64 stackSz) ∗
          ptsToUninit (base + 4096#64) (pgLen - 4096)
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, _], [.int .w64 _] =>
          sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          ptsTo x0 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
          ptsToUninit (x0 + 12#64) 4 ∗
          ptsTo (x0 + 16#64) .full (leBytes64 stackSz) ∗
          ptsToUninit (base + 4096#64) (pgLen - 4096)
      | _, _ => ⌜False⌝
  }
  let munmapV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 addr, .int .w64 len] =>
          ⌜addr = base ∧ len = stackSz + 4096#64 ∧
            base.toNat % PAGE_SIZE = 0 ∧ 0 < (stackSz + 4096#64).toNat ∧
            base.toNat + pgLen ≤ USER_VA_LIMIT ∧ 4096 ≤ pgLen ∧ pgLen ≤ 2 ^ 36⌝ ∗
          protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (pgLen - 4096)
      | _ => ⌜False⌝,
    post := fun _ rets =>
      match rets with
      | [.int .w64 _] => physMem (pgLen - 4096)
      | _ => ⌜False⌝
  }
  let errnoV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 1,
    pre := fun _ => tpidrOwn .discarded tp,
    post := fun _ rets =>
      match rets with
      | [.int .w64 r0] => ⌜r0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp
      | _ => ⌜False⌝
  }
  let cas4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 0#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (0#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (if 0#32 == x0.truncate 32 then x1.truncate 32 else 0#32)
      | _, _ => ⌜False⌝
  }
  let cas8V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 8 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 addr .full 0#64
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = 0#64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 addr .full (if 0#64 == x0 then x1 else 0#64)
      | _, _ => ⌜False⌝
  }
  let swp4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 1#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (1#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (x0.truncate 32)
      | _, _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == 0 then unixGlobalsAddr pl
      else pl.gotSlot (.sym globalPanicCountSym false),
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 1 1 ∧ spec = getauxvalV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 2 1 ∧ spec = sasV4) ∨
      (sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = munmapV4) ∨
      (sym = 3 ∧ cc = ccId_gpr 0 1 ∧ spec = errnoV4) ∨
      (sym = 4 ∧ cc = ccId_gpr 3 1 ∧ spec = cas4V4) ∨
      (sym = 5 ∧ cc = ccId_gpr 3 1 ∧ spec = cas8V4) ∨
      (sym = 6 ∧ cc = ccId_gpr 2 1 ∧ spec = swp4V4),
    callsInd := fun _ _ _ => False
  }
  have hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "getauxval")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 32 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_1 32 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [getauxvalV4, getauxvalSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] from rfl,
              show readCallConvRets cc1_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [getauxvalV4, getauxvalSpec]; exact Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hgetauxval)
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 2 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "sigaltstack")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 48 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · let sasAbi : AbiSpec := {
        stackNeed := 48,
        pre := fun rb => sasV4.pre (readCallConvArgs cc2_1 rb),
        post := fun rb rb' => sasV4.post (readCallConvArgs cc2_1 rb) (readCallConvRets cc2_1 rb')
      }
      refine fnSpecAt_of_abiCallOk_v4 (abiSpec := sasAbi) (callConvToCallSig?_cc2_1 48 .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      intro rb cap hsp hcap
      dsimp only [sasAbi]
      rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
      dsimp only [sasV4]
      apply Reaches.assert_pure (φ :=
        rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT ∧ 0x3000 ≤ stackSz.toNat ∧ stackSz.toNat + 4096 ≤ pgLen)
        (by sep_frame)
      rintro ⟨hx0_ne, hx0_24, hx1_0, hlim, hsz_lo, hsz_le⟩
      have hdisjOk := sigaltstack_disable_pad_disjoint hlim hsz_lo hsz_le
        (AbiCallOk.mono_ctx
          (ctx' := CodeAtomLoaded dropHandlerAtom pl ∗
            GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx)
          (by sep_cancel) hsas_disable)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hdisjOk rb cap hsp hcap))
      · refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left ⟨hx0_ne, hx0_24, hx1_0⟩ Entails.rfl))))
        sep_cancel
      · intro pc'
        refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
        dsimp only [sasAbi]
        rw [show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl]
        dsimp only [sasV4]
        sep_cancel
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "munmap")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 64 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc2_1 64 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
          dsimp only [munmapV4, munmapSpec]
          apply pure_sepConj_elim_left; rintro ⟨haddr, hlen, hpg, hpos, hlim, h4096, hhi⟩
          have hreg := altStack_munmapRegion base h4096 hhi
          have hpg_eq : Arm64.pageAlignUp rb.x1.toNat = pgLen := by rw [hlen]
          refine pure_sepConj_intro_left ⟨by rw [haddr]; exact hpg, by rw [hlen]; exact hpos,
            by rw [haddr, hpg_eq]; exact hlim, by rw [haddr, hpg_eq]; exact hreg⟩ Entails.rfl)
        (fun _ rb' => by
          rw [show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [munmapV4, munmapSpec]; sep_cancel)
        (AbiCallOk.mono_ctx (by sep_cancel) hmunmap)
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 0 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__errno_location")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc0_1 0 .sysv) (Nat.le_refl _)
        (fun _ => by dsimp only [errnoV4, errnoLocationSpec]; exact Entails.rfl)
        (fun _ rb' => by
          rw [show readCallConvRets cc0_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [errnoV4, errnoLocationSpec]; sep_perm)
        (AbiCallOk.mono_ctx (by sep_cancel) herrno)
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall4 : ∀ spec : V4CallSpec SepProp, envCtx.calls 4 (ccId_gpr 3 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hcas4)
    · nomatch h
    · nomatch h
  have hCall5 : ∀ spec : V4CallSpec SepProp, envCtx.calls 5 (ccId_gpr 3 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [cas8V4, aarch64Cas8AcqSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [cas8V4, aarch64Cas8AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hcas8)
    · nomatch h
  have hCall6 : ∀ spec : V4CallSpec SepProp, envCtx.calls 6 (ccId_gpr 2 1) spec →
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc2_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl,
              show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (by sep_cancel) hswp4)
  have hLower := dropHandlerActive_lower_l2 (envCtx := envCtx)
    (by sep_cancel) (by sep_cancel)
    hven_28 hven_58 hven_64 hven_68 hven_84 hven_c8 hven_2d4 rfl rfl
    hCall0 hCall1 hCall2 hCall3 hCall4 hCall5 hCall6
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args =>
      GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
      ⌜args = [.int .w64 (base + 4096#64)] ∧
        base + 4096#64 ≠ 0#64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧
        (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn sas ∗
      protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag,
    post := fun _ _ =>
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
      physMem (pgLen - 4096) ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  }
  refine abiCallOk_import_pers_ctx (C := GotSlotFrozen pl (.sym globalPanicCountSym false)) (by sep_cancel) ?_
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      dsimp only [dropHandlerActiveSpec, v4Spec]
      rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        ⌜rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
          sas.onSigStack (rb.sp - 256#64) = false ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
          (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ _) ?_
      apply pure_sepConj_elim_left
      rintro ⟨hx0, hne0, hmin, hpg, hlim, _hon, hal, hbnd, haux, hkeys, hptr⟩
      refine Entails.trans ?_ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨by rw [hx0], hne0, hmin, hpg, hlim, hal, hbnd, haux, hkeys, hptr⟩ Entails.rfl))
      sep_cancel)
    (fun _ _ => by dsimp only [dropHandlerActiveSpec, v4Spec]; exact Entails.rfl)
    hLower ?_
  intro args ab hAb
  obtain ⟨hAb1_sub, hAb1_b8, hAb1_c0, hAb1_c8, hAb1_ne0⟩ := dropActive_ab_facts hAb
  dsimp only [v4Spec, allocaRes, allocaResAux, dropHandlerActive_l2]
  refine Entails.trans (by sep_cancel : _ ⊢
    ⌜args = [.int .w64 (base + 4096#64)] ∧ base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧ (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 24 ≤ 2 ^ 64⌝ ∗
    (GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
      ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 1) 24 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ sigAltStackOwn sas ∗ protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag)) ?_
  apply pure_sepConj_elim_left
  rintro ⟨rfl, hne0, _hmin, hpg, hlim, halign, hbnd, haux_hi, haux_keys, haux_ptr⟩
  apply pure_sepConj_elim_left; intro hB0
  apply pure_sepConj_elim_left; intro hB1
  obtain ⟨hsz_lo, _hsz_hi, hsz_add, hsz_pos, hpg_lo, hpg_hi⟩ := altStackDataSize_bounds haux_hi
  have hsz_le_pg : stackSz.toNat + 4096 ≤ pgLen := by
    have hle := AtomSep.le_pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat
    dsimp only [stackSz, pgLen, altStackTotalPgLen]
    omega
  rw [split_uninit24_uss (ab 1)]
  -- Block 0: cbz x0, 0x68 (not taken!)
  apply wpBlockTerm_step_erased (blk := dropHandlerActive_l2.blocks[0]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 (ab 0 + 152#64)) rfl
  apply wpOps_pure_eq (.int .w64 0#64) rfl
  apply wpOps_pure_eq (.bool false) (by
    change Val.bool ((base + 4096#64) == 0#64) = Val.bool false; rw [beq_false_of_ne hne0])
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_condBr_false [.int .w64 (base + 4096#64), .int .w64 (ab 0 + 152#64)] rfl rfl
  -- Block 1: getauxval(51) -> sigaltstack -> munmap
  apply wpBlockTerm_step_erased (blk := dropHandlerActive_l2.blocks[1]!) (hBlk := rfl)
  rw [show ([Val.int .w64 (base + 4096#64), Val.int .w64 (ab 0 + 152#64)]).reverse =
    [Val.int .w64 (ab 0 + 152#64), Val.int .w64 (base + 4096#64)] from rfl]
  apply wpOps_pure_eq (.int .w64 0#64) rfl
  apply wpOps_pure_eq (.int .w64 (base + 4096#64)) (by
    change Val.int .w64 (0#64 ||| (base + 4096#64)) = Val.int .w64 (base + 4096#64)
    rw [BitVec.zero_or])
  apply wpOps_pure_eq (.int .w32 0x33#32) rfl
  apply wpOps_pure_eq (.int .w64 51#64) rfl
  refine Entails.trans (by
    sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by
    dsimp only [getauxvalV4]
    exact pure_sepConj_intro_left ⟨by decide, by decide, haux_keys, haux_ptr⟩ Entails.rfl :
      (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn) ⊢
        getauxvalV4.pre [.int .w64 51#64])) ?_
  apply wpOps_call_eq getauxvalV4 [.int .w64 51#64] rfl (Or.inl ⟨rfl, rfl, rfl⟩)
  intro retAux
  cases retAux with
  | nil => dsimp only [getauxvalV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
  | cons ra0 ras =>
    cases ras with
    | cons _ _ =>
      cases ra0 with
      | bool _ | v128 _ => dsimp only [getauxvalV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
      | int w _ => cases w <;> (dsimp only [getauxvalV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
    | nil =>
      cases ra0 with
      | bool _ | v128 _ => dsimp only [getauxvalV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
      | int w ra0v =>
        cases w with
        | w8 | w16 | w32 => dsimp only [getauxvalV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
        | w64 =>
          dsimp only [getauxvalV4, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜ra0v = lookupAuxvFirst auxPairs 51#64⌝ ∗ _) ?_
          apply pure_sepConj_elim_left; rintro rfl
          let auxV := lookupAuxvFirst auxPairs 51#64
          apply wpOps_pure_eq (.int .w32 0x3000#32) rfl
          apply wpOps_pure_eq (.int .w64 0x3000#64) rfl
          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) rfl
          apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
          apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 88#64) &&& 0xfffffffffffff000#64)) rfl
          apply wpOps_pure_eq (.int .w64 0x3000#64) rfl
          apply wpOps_pure_eq (.int .w64 (auxV - 0x3000#64)) rfl
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.bool (BitVec.slt (auxV - 0x3000#64) 0#64)) rfl
          apply wpOps_pure_eq (.bool (auxV == 0x3000#64)) rfl
          apply wpOps_pure_eq (.bool (BitVec.ule 0x3000#64 auxV)) rfl
          apply wpOps_pure_eq (.bool (evalOvfPred .subS .w64 auxV 0x3000#64)) rfl
          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) rfl
          apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
          apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 88#64) &&& 0xfff#64)) rfl
          apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) (by
            change Val.int .w64 (((unixGlobalsAddr pl + 88#64) &&& 0xfffffffffffff000#64) +
              ((unixGlobalsAddr pl + 88#64) &&& 0xfff#64)) = Val.int .w64 (unixGlobalsAddr pl + 88#64)
            rw [bv_page_lo12_add])
          dsimp only [ptsToU64]
          refine Entails.trans (by
            sep_frame; exact Entails.rfl : _ ⊢ ptsTo (unixGlobalsAddr pl + 88#64) dqPage (leBytes64 4096#64) ∗ _) ?_
          apply wpOps_load_eq (unixGlobalsAddr pl + 88#64) dqPage (leBytes64 4096#64)
            (.int .w64 4096#64) rfl rfl (decodeLE_w64 4096#64)
          apply wpOps_pure_eq (.int .w32 2#32) rfl
          apply wpOps_pure_eq (.int .w64 2#64) rfl
          apply wpOps_pure_eq (.bool (auxV != 0x3000#64)) rfl
          apply wpOps_pure_eq (.bool (BitVec.ult 0x3000#64 auxV)) rfl
          apply wpOps_pure_eq (.int .w64 stackSz) (by
            rw [show envGetList _ [0, 21, 19] =
              [.bool (BitVec.ult 0x3000#64 auxV), .int .w64 auxV, .int .w64 0x3000#64] from rfl]
            by_cases h : 0x3000#64 < lookupAuxvFirst auxPairs 51#64 <;>
              simp [evalCorePureOp, Val.ty, Val.asBool, stackSz, altStackDataSize, auxV, BitVec.ult_iff_lt, h])
          apply wpOps_pure_eq (.int .w64 0x48#64) rfl
          apply wpOps_pure_eq (.int .w64 (ab 1)) (by
            change Val.int .w64 (ab 0 + 152#64 - 0x48#64) = Val.int .w64 (ab 1); rw [hAb1_sub])
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          apply wpOps_pure_eq (.int .w64 0xffffffffffffffb8#64) rfl
          apply wpOps_pure_eq (.int .w64 (ab 1)) (by
            change Val.int .w64 (ab 0 + 152#64 + 0xffffffffffffffb8#64) = Val.int .w64 (ab 1); rw [hAb1_b8])
          apply wpOps_pure_eq (.int .w64 0#64) rfl
          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 1) MemW.w64.bytes ∗ _) ?_
          apply wpOps_store_uninit_eq (ab 1) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
          apply wpOps_pure_eq (.int .w64 0xffffffffffffffc0#64) rfl
          apply wpOps_pure_eq (.int .w64 (ab 1 + 8#64)) (by
            change Val.int .w64 (ab 0 + 152#64 + 0xffffffffffffffc0#64) = Val.int .w64 (ab 1 + 8#64); rw [hAb1_c0])
          apply wpOps_pure_eq (.int .w32 2#32) rfl
          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 1 + 8#64) MemW.w32.bytes ∗ _) ?_
          apply wpOps_store_uninit_eq (ab 1 + 8#64) (leBytes32 2#32) rfl (encodeLE_w32 2#32)
          apply wpOps_pure_eq (.int .w64 0xffffffffffffffc8#64) rfl
          apply wpOps_pure_eq (.int .w64 (ab 1 + 16#64)) (by
            change Val.int .w64 (ab 0 + 152#64 + 0xffffffffffffffc8#64) = Val.int .w64 (ab 1 + 16#64); rw [hAb1_c8])
          refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 1 + 16#64) MemW.w64.bytes ∗ _) ?_
          apply wpOps_store_uninit_eq (ab 1 + 16#64) (leBytes64 stackSz) rfl (encodeLE_w64 stackSz)
          refine Entails.trans (by
            sep_frame; exact Entails.rfl : _ ⊢
              (sigAltStackOwn sas ∗
               (ptsTo (ab 1) .full (leBytes64 0#64) ∗ ptsTo (ab 1 + 8#64) .full (leBytes32 2#32)) ∗
               ptsToUninit (ab 1 + 12#64) 4 ∗
               ptsTo (ab 1 + 16#64) .full (leBytes64 stackSz) ∗
               ptsToUninit (base + 4096#64) (pgLen - 4096)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (by
            rw [merge_disable_uss12 (ab 1)]
            dsimp only [sasV4]
            exact pure_sepConj_intro_left ⟨hAb1_ne0, hB1, rfl, hlim, hsz_lo, hsz_le_pg⟩ Entails.rfl :
              (sigAltStackOwn sas ∗
               (ptsTo (ab 1) .full (leBytes64 0#64) ∗ ptsTo (ab 1 + 8#64) .full (leBytes32 2#32)) ∗
               ptsToUninit (ab 1 + 12#64) 4 ∗
               ptsTo (ab 1 + 16#64) .full (leBytes64 stackSz) ∗
               ptsToUninit (base + 4096#64) (pgLen - 4096)) ⊢
                sasV4.pre [.int .w64 (ab 1), .int .w64 0#64])) ?_
          apply wpOps_call_eq sasV4 [.int .w64 (ab 1), .int .w64 0#64] rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          intro retSas
          cases retSas with
          | nil => dsimp only [sasV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
          | cons rs0 rss =>
            cases rss with
            | cons _ _ =>
              cases rs0 with
              | bool _ | v128 _ => dsimp only [sasV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
              | int w _ => cases w <;> (dsimp only [sasV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
            | nil =>
              cases rs0 with
              | bool _ | v128 _ => dsimp only [sasV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
              | int w rs0v =>
                cases w with
                | w8 | w16 | w32 => dsimp only [sasV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                | w64 =>
                  dsimp only [sasV4, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                  apply wpOps_pure_eq (.int .w64 base) (by
                    simp only [envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
                      List.cons_append, List.map, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.getD]
                    change Val.int .w64 (base + 4096#64 - 4096#64) = Val.int .w64 base
                    rw [BitVec.add_sub_cancel])
                  apply wpOps_pure_eq (.int .w64 (stackSz + 4096#64)) (by
                    simp only [envGetList, envGet, List.reverse_cons, List.reverse_nil, List.nil_append,
                      List.cons_append, List.map, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.getD]; rfl)
                  refine Entails.trans (by
                    sep_frame; exact Entails.rfl : _ ⊢
                      (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ (by
                    dsimp only [munmapV4]
                    exact pure_sepConj_intro_left ⟨rfl, rfl, hpg, hsz_pos, hlim, hpg_lo, hpg_hi⟩ Entails.rfl :
                      (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096)) ⊢
                        munmapV4.pre [.int .w64 base, .int .w64 (stackSz + 4096#64)])) ?_
                  apply wpOps_call_eq munmapV4 [.int .w64 base, .int .w64 (stackSz + 4096#64)] rfl
                    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                  intro retMun
                  cases retMun with
                  | nil => dsimp only [munmapV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                  | cons rm0 rms =>
                    cases rms with
                    | cons _ _ =>
                      cases rm0 with
                      | bool _ | v128 _ => dsimp only [munmapV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                      | int w _ => cases w <;> (dsimp only [munmapV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
                    | nil =>
                      cases rm0 with
                      | bool _ | v128 _ => dsimp only [munmapV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                      | int w rm0v =>
                        cases w with
                        | w8 | w16 | w32 => dsimp only [munmapV4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                        | w64 =>
                          dsimp only [munmapV4]
                          apply wpOps_nil_erased (A := arm64V4Arch)
                          apply wpTerm_br_eq [] rfl
                          refine Entails.trans (by
                            sep_frame; exact Entails.rfl : _ ⊢
                              (GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
                               ptsToUninit (ab 0) 24 ∗
                               dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗
                               (ptsTo (ab 1) .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
                                ptsToUninit (ab 1 + 12#64) 4 ∗
                                ptsTo (ab 1 + 16#64) .full (leBytes64 stackSz) ∗
                                ptsTo (unixGlobalsAddr pl + 88#64) dqPage (leBytes64 4096#64) ∗
                                ptsTo (libcAddr + 8#64) dqLibc (leBytes64 auxvPtr) ∗
                                ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
                                ErrnoOwn ∗
                                sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
                                physMem (pgLen - 4096))) ∗ _) ?_
                          refine Entails.trans (sepConj_elim_left _ _) ?_
                          exact dropHandler_fromBlock2_wp pl tp dqLse dqPanic dqRoot dqPoison lseFlag envCtx ab _
                            dropHandlerActive_l2 _ _ _ errnoV4 cas4V4 cas8V4 swp4V4 3 4 5 6 rfl rfl halign hbnd
                            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))
                            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                            (by
                              refine Entails.trans (by
                                sep_frame; exact Entails.rfl : _ ⊢
                                  (ptsTo (ab 1) .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
                                   ptsToUninit (ab 1 + 12#64) 4 ∗
                                   ptsTo (ab 1 + 16#64) .full (leBytes64 stackSz)) ∗ _) ?_
                              refine Entails.trans (sepConj_mono_left _ (uninit24_of_disable_uss (ab 1) stackSz)) ?_
                              refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by
                                rw [← split_uninit24_uss (ab 1)]
                                refine Entails.trans ?_ (sepConj_mono_left _
                                  (pure_sepConj_intro_left hB0
                                    (sepConj_mono_right _ (pure_sepConj_intro_left hB1 Entails.rfl))))
                                sep_cancel)))

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler"]
theorem drop_handler_active_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler" =
      pl.atomAddr dropHandlerAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec
        (protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none)
    (hven_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none)
    (hven_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none)
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler")
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx)
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs) := by
  rw [hsym]
  exact drop_handler_active_ok_of_deps onExit pl calleeCtx tp libcAddr auxvPtr base
    dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    hgetauxval hsas_disable hmunmap herrno hcas4 hcas8 hswp4
    hven_28 hven_58 hven_64 hven_68 hven_84 hven_c8 hven_2d4

end VerifiedLibraries.RustStd

end
