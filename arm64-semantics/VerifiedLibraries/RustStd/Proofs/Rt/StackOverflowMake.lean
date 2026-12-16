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
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowMakeV4

/-!
# Rust `std::sys::pal::unix::stack_overflow::imp::make_handler` Proofs (`StackOverflowMake`)

Verifies `make_handler` (`main_thread = true`) in `VerifiedLibraries.RustStd` via ProofLib V4
(`StackOverflowMakeV4`): allocates an alternate signal stack via `sigaltstack` query,
`getauxval(AT_MINSIGSTKSZ = 51)`, `mmap`, `mprotect` guard page, and `sigaltstack` install,
returning `base + 4096#64`.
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

/-- Base address of the merged `std::sys::pal::unix` `.bss` globals atom (`124` B, `8`-byte aligned). -/
abbrev unixGlobalsAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId

/-- Usable alternate-signal-stack size `max(getauxval(51), 0x3000)` computed by `make_handler`
    and `drop_handler`. -/
@[expose] def altStackDataSize (auxPairs : List (BitVec 64 × BitVec 64)) : BitVec 64 :=
  let v := lookupAuxvFirst auxPairs 51#64
  if 0x3000#64 < v then v else 0x3000#64

/-- Total `mmap`/`munmap` page-aligned byte length `pageAlignUp (altStackDataSize + 4096)`. -/
abbrev altStackTotalPgLen (auxPairs : List (BitVec 64 × BitVec 64)) : Nat :=
  Arm64.pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat

/-- Granularity-indexed upper bound on `AT_MINSIGSTKSZ` (`lookupAuxvFirst auxPairs 51#64`)
    ensuring `altStackTotalPgLen auxPairs ≤ vg.slotBytes`. -/
@[expose] def altStackAuxBound : VaGranularity → Nat
  | .gib64  => 2 ^ 35
  | .gib2   => 2 ^ 30
  | .gib1   => 2 ^ 29
  | .mib512 => 2 ^ 28
  | .mib256 => 2 ^ 27
  | .mib64  => 2 ^ 25

/-- Contract for `make_handler(main_thread = true)` (`stackNeed := 208` = `144` local + `64` `mmap`). -/
@[expose] def makeHandlerMainSpecAt (vg : VaGranularity) (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlotsAt vg 2
  post := fun _ rb' =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = base + 4096#64 ∧
        rb'.x0 ≠ 0#64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
      protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      anonRange base pgLen

@[expose] def makeHandlerMainSpec (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2
  post := fun _ rb' =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = base + 4096#64 ∧
        rb'.x0 ≠ 0#64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
      protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      anonRange base pgLen

theorem makeHandlerMainSpecAt_gib64 (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) :
    makeHandlerMainSpecAt .gib64 pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs =
      makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs := by
  unfold makeHandlerMainSpecAt makeHandlerMainSpec
  simp only [altStackAuxBound, vaSlotsAt_gib64]

#derive_abi_frames makeHandlerMainSpecAt

#derive_abi_frames makeHandlerMainSpec

theorem altStackDataSize_bounds_at {vg : VaGranularity} {auxPairs : List (BitVec 64 × BitVec 64)}
    (haux : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg) :
    0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
    (altStackDataSize auxPairs).toNat ≤ altStackAuxBound vg ∧
    (altStackDataSize auxPairs + 4096#64).toNat = (altStackDataSize auxPairs).toNat + 4096 ∧
    0 < (altStackDataSize auxPairs + 4096#64).toNat ∧
    4096 ≤ altStackTotalPgLen auxPairs ∧
    altStackTotalPgLen auxPairs ≤ vg.slotBytes := by
  have hbnd_le : altStackAuxBound vg ≤ 2 ^ 35 := by cases vg <;> decide
  have hbounds : 0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
      (altStackDataSize auxPairs).toNat ≤ altStackAuxBound vg := by
    unfold altStackDataSize
    dsimp only
    split
    · next hlt =>
      rw [BitVec.lt_def] at hlt
      have h3000 : (0x3000#64 : BitVec 64).toNat = 0x3000 := by decide
      omega
    · refine ⟨by decide, by cases vg <;> decide⟩
  obtain ⟨hlo, hhi⟩ := hbounds
  have hadd : (altStackDataSize auxPairs + 4096#64).toNat =
      (altStackDataSize auxPairs).toNat + 4096 := by
    rw [BitVec.toNat_add]
    have h4096 : (4096#64 : BitVec 64).toNat = 4096 := by decide
    rw [h4096, Nat.mod_eq_of_lt (by omega)]
  have hle_pg := AtomSep.le_pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat
  have hpg_hi : altStackTotalPgLen auxPairs ≤ vg.slotBytes := by
    unfold altStackTotalPgLen
    cases vg
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 36) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 36) = 2 ^ 36 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 31) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 31) = 2 ^ 31 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 30) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 30) = 2 ^ 30 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 29) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 29) = 2 ^ 29 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 28) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 28) = 2 ^ 28 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 26) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 26) = 2 ^ 26 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
  exact ⟨hlo, hhi, hadd, by omega, by unfold altStackTotalPgLen; omega, hpg_hi⟩

theorem altStackDataSize_bounds {auxPairs : List (BitVec 64 × BitVec 64)}
    (haux : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35) :
    0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
    (altStackDataSize auxPairs).toNat ≤ 2 ^ 35 ∧
    (altStackDataSize auxPairs + 4096#64).toNat = (altStackDataSize auxPairs).toNat + 4096 ∧
    0 < (altStackDataSize auxPairs + 4096#64).toNat ∧
    4096 ≤ altStackTotalPgLen auxPairs ∧
    altStackTotalPgLen auxPairs ≤ 2 ^ 36 :=
  altStackDataSize_bounds_at (vg := .gib64) haux

private theorem sp_sub144_bounds {sp : BitVec 64} (hcap : 208 ≤ sp.toNat) :
    sp - 144#64 ≠ 0#64 ∧ (sp - 144#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ sp.toNat; omega)]
    rfl
  refine ⟨?_, by omega⟩
  intro heq
  have h0 : (sp - 144#64).toNat = 0 := by rw [heq]; rfl
  omega

private theorem makeHandler_ab_facts {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin 208 144
      [.localAlloca 0 24, .pad 72, .saved, .saved, .saved, .pad 8, .saved, .saved] ab) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat + 24 ≤ 2 ^ 64 := by
  rcases hAb with ⟨sp0, _, hSpGe, hEq⟩
  have h0 : ab 0 = sp0 - 144#64 := by
    rw [hEq, BitVec.sub_eq_add_neg]; rfl
  rw [h0]
  exact sp_sub144_bounds (hSpGe (by decide))

private theorem x0_and_1_eq_1 {x0 : BitVec 64} (h : x0.truncate 32 = 1#32) :
    x0 &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (x0.truncate 32).toNat = 1 := by rw [h]; rfl
  rw [BitVec.toNat_setWidth] at h1
  have hmod : x0.toNat % 2 = 1 := by omega
  rw [BitVec.toNat_and]
  change (x0.toNat &&& 1) = 1
  rw [Nat.and_one_is_mod, hmod]

private theorem mmap_base_facts {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat)
    (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT)
    (hpg4096 : 4096 ≤ pgLen) :
    base ≠ -1#64 ∧
    base + 4096#64 ≠ 0#64 ∧
    (base + 1#64 == 0#64) = false := by
  have hmin_val : MMAP_MIN_ADDR = 65536 := rfl
  have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := by decide
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  have hm1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hne_m1 : base ≠ -1#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    omega
  have hadd4096 : (base + 4096#64).toNat = base.toNat + 4096 := by
    rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt (by omega)]
  have hne0 : base + 4096#64 ≠ 0#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    change (base + 4096#64).toNat = 0 at ht
    omega
  have hadd1 : (base + 1#64).toNat = base.toNat + 1 := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hne_add1 : base + 1#64 ≠ 0#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    change (base + 1#64).toNat = 0 at ht
    omega
  exact ⟨hne_m1, hne0, beq_false_of_ne hne_add1⟩

private theorem default_sigAltStack_toBytes (sp : BitVec 64) :
    ({} : SigAltStack).toBytes sp =
      leBytes64 0#64 ++ leBytes32 2#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 0#64 := rfl

private theorem split_uninit24_three (a : BitVec 64) :
    ptsToUninit a 24 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) := by
  rw [ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 8) (by decide), BitVec.add_assoc]; rfl

private theorem uninit24_of_three_zero_stores (a : BitVec 64) :
    (ptsTo a .full (leBytes64 0#64) ∗ ptsTo (a + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 16#64) .full (leBytes64 0#64)) ⊢ |==> ptsToUninit a 24 := by
  have h0 : ptsTo a .full (leBytes64 0#64) ⊢ |==> ptsToUninit a 8 :=
    ptsTo_uninit_of_full a (leBytes64 0#64)
  have h1 : ptsTo (a + 8#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (a + 8#64) 8 :=
    ptsTo_uninit_of_full (a + 8#64) (leBytes64 0#64)
  have h2 : ptsTo (a + 16#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (a + 16#64) 8 :=
    ptsTo_uninit_of_full (a + 16#64) (leBytes64 0#64)
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 h2)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [← split_uninit24_three a]
  exact Entails.rfl

private theorem merge_install_uss (sp1 addr sz : BitVec 64) :
    (ptsTo sp1 .full (leBytes64 addr) ∗
      ptsTo (sp1 + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (sp1 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 sz)) =
      ptsTo sp1 .full
        (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) := by
  symm
  have h8 : (leBytes64 addr).length = 8 := rfl
  have h4 : (leBytes32 0#32).length = 4 := rfl
  have hp4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 := rfl
  have hs8 : (leBytes64 sz).length = 8 := rfl
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp only [List.length_append, h8, h4, hp4, hs8]; decide), h8]
  rw [ptsTo_append (by simp only [List.length_append, h4, hp4, hs8]; decide), h4]
  rw [ptsTo_append (by simp only [hp4, hs8]; decide), hp4]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_default_uoss (sp1 : BitVec 64) :
    ptsTo sp1 .full
      (leBytes64 0#64 ++ leBytes32 2#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 0#64) =
    (ptsTo sp1 .full (leBytes64 0#64) ∗
      ptsTo (sp1 + 8#64) .full (leBytes32 2#32) ∗
      ptsTo (sp1 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 0#64)) := by
  have h8 : (leBytes64 0#64).length = 8 := rfl
  have h4 : (leBytes32 2#32).length = 4 := rfl
  have hp4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 := rfl
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp only [List.length_append, h8, h4, hp4]; decide), h8]
  rw [ptsTo_append (by simp only [List.length_append, h4, hp4]; decide), h4]
  rw [ptsTo_append (by simp only [hp4, h8]; decide), hp4]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_leBytes32_2 (a : BitVec 64) :
    ptsTo a .full (leBytes32 2#32) =
      (ptsTo a .full [2#8] ∗ ptsTo (a + 1#64) .full [0#8, 0#8, 0#8]) := by
  have h : leBytes32 2#32 = [2#8] ++ [0#8, 0#8, 0#8] := rfl
  rw [h, ptsTo_append (by decide)]; rfl

private theorem install_uss_words (addr sz : BitVec 64) :
    word64OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 0 = addr ∧
    word32OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 8 = 0#32 ∧
    word64OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 16 = sz := by
  have heq : leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz =
      leBytes64 addr ++ (leBytes32 0#32 ++ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)) := by
    simp only [List.append_assoc]
  have heq64 : leBytes32 0#32 ++ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) =
      leBytes64 0#64 ++ leBytes64 sz := rfl
  have hl8 : (leBytes64 addr).length = 8 := rfl
  have hl16 : (leBytes64 addr ++ leBytes64 0#64).length = 16 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, word64OfBytesLE_append_leBytes64_zero]
  · rw [heq, ← word32OfBytesLE_drop _ 8 0,
      List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      word32OfBytesLE_append_leBytes32_zero]
  · rw [heq, heq64]
    change (word32OfBytesLE (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)) 20) ++
        (word32OfBytesLE (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)) 16) = sz
    have hd16 : (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)).drop 16 = leBytes64 sz := by
      have h16 : leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz) =
          (leBytes64 addr ++ leBytes64 0#64) ++ leBytes64 sz := by simp only [List.append_assoc]
      rw [h16, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [← word32OfBytesLE_drop _ 16 4, ← word32OfBytesLE_drop _ 16 0, hd16]
    exact word64OfBytesLE_leBytes64 sz

private theorem default_onSigStack_false (x : BitVec 64) :
    ({} : SigAltStack).onSigStack x = false := by
  unfold SigAltStack.onSigStack SigAltStack.autodisarm
  dsimp only
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hne : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
    have hule : BitVec.ule (x - 0#64) 0#64 = false := by
      rw [BitVec.sub_zero]
      change decide (x.toNat ≤ 0) = false
      simp [hne]
    rw [hule, Bool.and_false]

private theorem evalSigAltStackUpdate_install (addr sz : BitVec 64) :
    evalSigAltStackUpdate
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) =
      { sp := addr, size := sz, ssFlags := 0#32 } := by
  obtain ⟨hw0, hw8, hw16⟩ := install_uss_words addr sz
  unfold evalSigAltStackUpdate
  rw [hw0, hw8, hw16]
  rfl

private theorem validMuslSigAltStackSet_install (spCall addr sz : BitVec 64)
    (hsz : 0x3000 ≤ sz.toNat) :
    ValidMuslSigAltStackSet {} spCall
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) := by
  obtain ⟨_, hw8, hw16⟩ := install_uss_words addr sz
  refine ⟨rfl, default_onSigStack_false _, Or.inr ⟨?_, ?_⟩⟩
  · rw [hw8]; decide
  · rw [hw16]; omega

private theorem reaches_pull_pure_mk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ R)) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ R)) (by sep_perm) (Reaches.pure_left h)

abbrev makeHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom

/-- Granularity-parameterized `CodeAtom` proof of `make_handler` (`main_thread = true`). -/
theorem make_handler_main_at_ok_of_deps (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg))
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id)
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpecAt vg pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  let stackSz := altStackDataSize auxPairs
  let pgLen := altStackTotalPgLen auxPairs
  let ctx := CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx
  let sasQueryV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0, .int .w64 x1] =>
          ⌜x0 = 0#64 ∧ x1 ≠ 0#64 ∧ x1.toNat + 24 ≤ 2 ^ 64⌝ ∗
          sigAltStackOwn {} ∗
          ptsTo x1 .full (leBytes64 0#64) ∗
          ptsTo (x1 + 8#64) .full (leBytes64 0#64) ∗
          ptsTo (x1 + 16#64) .full (leBytes64 0#64)
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args with
      | [.int .w64 _, .int .w64 x1] =>
          ⌜rets = [.int .w64 0#64]⌝ ∗
          sigAltStackOwn {} ∗
          ptsTo x1 .full (leBytes64 0#64 ++ leBytes32 2#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 0#64)
      | _ => ⌜False⌝
  }
  let sasSetV4 (addr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0, .int .w64 x1] =>
          ⌜x0 ≠ 0#64 ∧ x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧ 0x3000 ≤ stackSz.toNat⌝ ∗
          sigAltStackOwn {} ∗
          ptsTo x0 .full (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz)
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args with
      | [.int .w64 x0, .int .w64 _] =>
          ⌜rets = [.int .w64 0#64]⌝ ∗
          sigAltStackOwn { sp := addr, size := stackSz, ssFlags := 0#32 } ∗
          ptsTo x0 .full (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz)
      | _ => ⌜False⌝
  }
  let getauxvalV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0] =>
          ⌜x0 ≠ 23#64 ∧ x0 ≠ 0#64 ∧ (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
            auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args with
      | [.int .w64 x0] =>
          ⌜rets = [.int .w64 (lookupAuxvFirst auxPairs x0)]⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝
  }
  let mmapV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 6 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
          ⌜x0 = 0#64 ∧ 0 < x1.toNat ∧ Arm64.pageAlignUp x1.toNat ≤ vg.slotBytes ∧
            x2.truncate 32 = 3#32 ∧
            (x3.truncate 32 = 0x22#32 ∨ x3.truncate 32 = 0x20022#32) ∧
            x4.truncate 32 = 0xffffffff#32 ∧ x5 = 0#64⌝ ∗
          physMem (Arm64.pageAlignUp x1.toNat) ∗ vaSlotsAt vg 2
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args with
      | [.int .w64 _, .int .w64 x1, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] =>
          let pg := Arm64.pageAlignUp x1.toNat
          ∃ₛ base : BitVec 64,
            ⌜rets = [.int .w64 base] ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
              base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pg ≤ USER_VA_LIMIT⌝ ∗
            ptsToUninit base pg ∗ anonRange base pg
      | _ => ⌜False⌝
  }
  let mprotectV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
          let pg := Arm64.pageAlignUp x1.toNat
          ⌜x0.toNat % PAGE_SIZE = 0 ∧ 0 < x1.toNat ∧
            x0.toNat + pg ≤ USER_VA_LIMIT ∧ x2.truncate 32 = 0#32⌝ ∗
          ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
          ptsToUninit x0 pg
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args with
      | [.int .w64 x0, .int .w64 x1, .int .w64 _] =>
          let pg := Arm64.pageAlignUp x1.toNat
          ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
          protNoneRange x0 pg
      | _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => unixGlobalsAddr pl,
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 2 1 ∧ spec = sasQueryV4) ∨
      (∃ addr : BitVec 64, sym = 0 ∧ cc = ccId_gpr 2 1 ∧ spec = sasSetV4 addr) ∨
      (sym = 1 ∧ cc = ccId_gpr 1 1 ∧ spec = getauxvalV4) ∨
      (sym = 2 ∧ cc = ccId_gpr 6 1 ∧ spec = mmapV4) ∨
      (sym = 3 ∧ cc = ccId_gpr 3 1 ∧ spec = mprotectV4),
    callsInd := fun _ _ _ => False
  }
  have hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "sigaltstack")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 48 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨addr, _, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 48)
        (abiSpec := V4CallSpec.toAbiSpec cc2_1 48 sasQueryV4)
        (callConvToCallSig?_cc2_1 48 .sysv) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      rw [AbiCallOk.def_iff]
      intro rb cap hsp hcap
      dsimp only [V4CallSpec.toAbiSpec]
      rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
      dsimp only [sasQueryV4]
      refine reaches_pull_pure_mk fun hp => ?_
      refine Reaches.bupd_left
        (Entails.trans (Q := (ptsTo rb.x1 .full (leBytes64 0#64) ∗
            ptsTo (rb.x1 + 8#64) .full (leBytes64 0#64) ∗
            ptsTo (rb.x1 + 16#64) .full (leBytes64 0#64)) ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ sigAltStackOwn {})) (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (uninit24_of_three_zero_stores rb.x1)) (bupd_frame_r _ _))) ?_
      have h1 := (AbiCallOk.def_iff.mp (AbiCallOk.mono_ctx (ctx' := ctx) (by dsimp only [ctx]; sep_cancel) hsas_query)) rb cap hsp hcap
      dsimp only [sigaltstackQueryUossSpec] at h1
      refine Reaches.conseq ?_ (fun pc' => ?_) h1
      · refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        rw [show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl, default_sigAltStack_toBytes]
        refine pure_sepConj_elim_left fun hr0 => ?_
        exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl
    · refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 48)
        (abiSpec := V4CallSpec.toAbiSpec cc2_1 48 (sasSetV4 addr))
        (callConvToCallSig?_cc2_1 48 .sysv) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
      rw [AbiCallOk.def_iff]
      intro rb cap hsp hcap
      dsimp only [V4CallSpec.toAbiSpec]
      rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
      dsimp only [sasSetV4]
      refine reaches_pull_pure_mk fun ⟨hx0ne, hx0nw, hx1, hsz⟩ => ?_
      have h1 := (AbiCallOk.def_iff.mp (AbiCallOk.mono_ctx (ctx' := ctx) (by dsimp only [ctx]; sep_cancel) (hsas_set addr stackSz)))
        rb cap hsp hcap
      dsimp only [sigaltstackSetNullSpec] at h1
      refine Reaches.conseq ?_ (fun pc' => ?_) h1
      · have hp : rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
            ValidMuslSigAltStackSet {} rb.sp
              (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz) :=
          ⟨hx0ne, hx0nw, hx1, validMuslSigAltStackSet_install rb.sp addr stackSz hsz⟩
        refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
      · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
        rw [show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl, evalSigAltStackUpdate_install]
        refine pure_sepConj_elim_left fun hr0 => ?_
        exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 32 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_1 32 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [getauxvalV4, getauxvalSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] from rfl,
              show readCallConvRets cc1_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [getauxvalV4, getauxvalSpec]
          refine pure_sepConj_elim_left fun hr0 => ?_
          exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl)
        (AbiCallOk.mono_ctx (ctx' := ctx) (by dsimp only [ctx]; sep_cancel) hgetauxval)
    · nomatch h
    · nomatch h
  have hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 6 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "mmap")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 6 1 64 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc6_1 64 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc6_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] from rfl]
          dsimp only [mmapV4, mmapAnonRwSpecAt]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc6_1 rb =
            [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] from rfl,
              show readCallConvRets cc6_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [mmapV4, mmapAnonRwSpecAt]
          refine pure_sepConj_elim_left fun ⟨hmin, hpg, hlim⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, hmin, hpg, hlim⟩ Entails.rfl)
        (AbiCallOk.mono_ctx (ctx' := ctx) (by dsimp only [ctx]; sep_cancel) hmmap)
    · nomatch h
  have hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "mprotect")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 48 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 48 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [mprotectV4, mprotectUninitToProtNoneSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [mprotectV4, mprotectUninitToProtNoneSpec]
          refine pure_sepConj_elim_left fun hr0 => ?_
          exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl)
        (AbiCallOk.mono_ctx (ctx' := ctx) (by dsimp only [ctx]; sep_cancel) hmprotect)
  have hLower := makeHandlerMain_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    (by dsimp only [ctx]; sep_cancel) hven_c8 hven_dc hven_110 hven_128 hven_148 rfl
    hCall0 hCall1 hCall2 hCall3
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1,
    pre := fun args =>
      match args with
      | [.int .w64 x0] =>
          ⌜x0.truncate 32 = 1#32 ∧
            (unixGlobalsAddr pl).toNat % 8 = 0 ∧
            (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
            (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
            (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
            auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗
          sigAltStackOwn {} ∗
          physMem pgLen ∗
          vaSlotsAt vg 2
      | _ => ⌜False⌝,
    post := fun _ rets =>
      ∃ₛ base : BitVec 64,
        ⌜rets = [.int .w64 (base + 4096#64)] ∧
          base + 4096#64 ≠ 0#64 ∧
          MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧
          base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
        ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗
        sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
        protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
        anonRange base pgLen
  }
  have hBase := abiCallOk_of_abiLowerSoundTermNoTpidrWithMin (spec := v4Spec) hLower fun args ab hAb => by
    obtain ⟨hAb0Ne, hAb0Nw⟩ := makeHandler_ab_facts hAb
    dsimp only [v4Spec]
    cases args with
    | nil => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | cons a0 aRest =>
      cases aRest with
      | cons _ _ =>
        cases a0 with
        | bool _ | v128 _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
        | int w _ => cases w <;> exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
      | nil =>
        cases a0 with
        | bool _ | v128 _ => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
        | int w x0 =>
          cases w with
          | w8 | w16 | w32 => exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
          | w64 =>
            have hAlloca : allocaRes makeHandlerMain_l2.allocas ab =
                (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) := rfl
            rw [hAlloca]
            refine Entails.trans (by dsimp only; sep_cancel : _ ⊢
              ⌜x0.truncate 32 = 1#32 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
                (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
                (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
                (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
                auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
              (ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
               ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
               ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
               ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
               ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
               ErrnoOwn ∗ sigAltStackOwn {} ∗ physMem pgLen ∗ vaSlotsAt vg 2 ∗
               ptsToUninit (ab 0) 24)) ?_
            refine pure_sepConj_elim_left fun ⟨hx0_1, _, _, haux_hi, haux_keys, haux_ptr⟩ => ?_
            obtain ⟨hsz_lo, _hsz_hi, _hsz_add, hsz_pos, hpg_lo, hpg_hi⟩ := altStackDataSize_bounds_at haux_hi
            -- Block 0
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[0]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 4#64)) rfl
            apply wpOps_loadAtm_eq (unixGlobalsAddr pl + 4#64) dqNeed [1#8] (.int .w8 1#8) rfl rfl (decodeLE_w8 1#8)
            apply wpOps_pure_eq (.int .w32 1#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.bool false) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [.int .w64 x0] rfl rfl
            -- Block 1
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[1]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 1#64) rfl
            apply wpOps_pure_eq (.int .w64 1#64) (by
              change Val.int .w64 (x0 &&& 1#64) = Val.int .w64 1#64
              rw [x0_and_1_eq_1 hx0_1])
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.bool true) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_true [] rfl rfl
            -- Block 3
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[3]!) (hBlk := rfl)
            rw [split_uninit24_three (ab 0)]
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0) MemW.w64.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
            apply wpOps_pure_eq (.int .w64 8#64) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0 + 8#64)) rfl
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 8#64) MemW.w64.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0 + 8#64) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
            apply wpOps_pure_eq (.int .w64 (ab 0 + 16#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 16#64) MemW.w64.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0 + 16#64) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
            -- Call 0: sigaltstack(0, ab 0)
            refine Entails.trans (by
              sep_perm : _ ⊢
                (sigAltStackOwn {} ∗
                 ptsTo (ab 0) .full (leBytes64 0#64) ∗
                 ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
                 ptsTo (ab 0 + 16#64) .full (leBytes64 0#64)) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [sasQueryV4]
              exact pure_sepConj_intro_left ⟨rfl, hAb0Ne, hAb0Nw⟩ Entails.rfl :
                _ ⊢ sasQueryV4.pre [.int .w64 0#64, .int .w64 (ab 0)])) ?_
            apply wpOps_call_eq sasQueryV4 [.int .w64 0#64, .int .w64 (ab 0)] rfl (Or.inl ⟨rfl, rfl, rfl⟩)
            intro retSasQ
            dsimp only [sasQueryV4]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜retSasQ = [.int .w64 0#64]⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hRetSasQ => ?_
            subst hRetSasQ
            dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append]
            rw [split_default_uoss (ab 0), split_leBytes32_2 (ab 0 + 8#64)]
            apply wpOps_pure_eq (.int .w64 (ab 0 + 8#64)) rfl
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 8#64) .full [2#8] ∗ _) ?_
            apply wpOps_load_eq (ab 0 + 8#64) .full [2#8] (.int .w8 2#8) rfl rfl (decodeLE_w8 2#8)
            apply wpOps_pure_eq (.int .w64 2#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 2#64) rfl
            apply wpOps_pure_eq (.int .w64 2#64) (by
              change Val.int .w64 (2#64 &&& 2#64) = Val.int .w64 2#64
              exact congrArg (Val.int .w64) (by decide))
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.bool false) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [] rfl rfl
            -- Block 4
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[4]!) (hBlk := rfl)
            dsimp only [List.reverse_nil]
            apply wpOps_pure_eq (.int .w32 0x33#32) rfl
            apply wpOps_pure_eq (.int .w64 0x33#64) rfl
            -- Call 1: getauxval(51)
            refine Entails.trans (by
              sep_perm : _ ⊢
                (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
                 ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
                 ErrnoOwn) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [getauxvalV4]
              exact pure_sepConj_intro_left ⟨by decide, by decide, haux_keys, haux_ptr⟩ Entails.rfl :
                _ ⊢ getauxvalV4.pre [.int .w64 0x33#64])) ?_
            apply wpOps_call_eq getauxvalV4 [.int .w64 0x33#64] rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            intro retAux
            dsimp only [getauxvalV4]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜retAux = [.int .w64 (lookupAuxvFirst auxPairs 0x33#64)]⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hRetAux => ?_
            subst hRetAux
            let auxV := lookupAuxvFirst auxPairs 51#64
            apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) rfl
            apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
            apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 88#64) &&& 0xfffffffffffff000#64)) rfl
            apply wpOps_pure_eq (.int .w64 0x3000#64) rfl
            apply wpOps_pure_eq (.int .w64 (auxV - 0x3000#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.bool ((auxV - 0x3000#64).slt 0#64)) rfl
            apply wpOps_pure_eq (.bool (auxV == 0x3000#64)) rfl
            apply wpOps_pure_eq (.bool (BitVec.ule 0x3000#64 auxV)) rfl
            apply wpOps_pure_eq _ rfl
            apply wpOps_pure_eq (.int .w32 0x3000#32) rfl
            apply wpOps_pure_eq (.int .w64 0x3000#64) rfl
            apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) rfl
            apply wpOps_pure_eq (.int .w64 0x0fff#64) rfl
            apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 88#64) &&& 0x0fff#64)) rfl
            apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 88#64)) (by
              change Val.int .w64 (((unixGlobalsAddr pl + 88#64) &&& 0xfffffffffffff000#64) +
                ((unixGlobalsAddr pl + 88#64) &&& 0x0000000000000fff#64)) = Val.int .w64 (unixGlobalsAddr pl + 88#64)
              rw [bv_page_lo12_add])
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (unixGlobalsAddr pl + 88#64) dqPage (leBytes64 4096#64) ∗ _) ?_
            apply wpOps_load_eq (unixGlobalsAddr pl + 88#64) dqPage (leBytes64 4096#64) (.int .w64 4096#64)
              rfl (by decide) (decodeLE_w64 4096#64)
            apply wpOps_pure_eq (.bool (auxV != 0x3000#64)) rfl
            apply wpOps_pure_eq (.bool (BitVec.ult 0x3000#64 auxV)) rfl
            apply wpOps_pure_eq (.int .w64 stackSz) (by
              by_cases h : 0x3000#64 < auxV <;>
                simp [evalCorePureOp, Val.ty, Val.asBool, stackSz, altStackDataSize, auxV, BitVec.ult_iff_lt, h])
            apply wpOps_pure_eq (.int .w32 0x22#32) rfl
            apply wpOps_pure_eq (.int .w64 0x22#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w32 3#32) rfl
            apply wpOps_pure_eq (.int .w64 3#64) rfl
            apply wpOps_pure_eq (.int .w32 0x22#32) rfl
            apply wpOps_pure_eq (.int .w32 2#32) rfl
            apply wpOps_pure_eq (.int .w32 0x20022#32) (by
              simp only [evalCorePureOp, envGetList, envGet, List.map, List.getD,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
              exact congrArg (Val.int .w32) (by decide))
            apply wpOps_pure_eq (.int .w64 0x20022#64) rfl
            apply wpOps_pure_eq (.int .w64 (stackSz + 4096#64)) rfl
            apply wpOps_pure_eq (.int .w32 0xffffffff#32) rfl
            apply wpOps_pure_eq (.int .w64 0xffffffff#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            -- Call 2: mmap(0, stackSz + 4096, 3, 0x20022, 0xffffffff, 0)
            refine Entails.trans (by sep_perm : _ ⊢ (physMem pgLen ∗ vaSlotsAt vg 2) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [mmapV4]
              exact pure_sepConj_intro_left ⟨rfl, hsz_pos, hpg_hi, rfl, Or.inr rfl, rfl, rfl⟩ Entails.rfl :
                _ ⊢ mmapV4.pre [.int .w64 0#64, .int .w64 (stackSz + 4096#64), .int .w64 3#64,
                  .int .w64 0x20022#64, .int .w64 0xffffffff#64, .int .w64 0#64])) ?_
            apply wpOps_call_eq mmapV4
              [.int .w64 0#64, .int .w64 (stackSz + 4096#64), .int .w64 3#64,
               .int .w64 0x20022#64, .int .w64 0xffffffff#64, .int .w64 0#64]
              rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            intro retMmap
            dsimp only [mmapV4]
            rw [sepExists_sepConj_right]
            refine sepExists_elim fun base => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜retMmap = [.int .w64 base] ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
                base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun ⟨hRetMmap, hbase_min, hbase_pg, hbase_lim⟩ => ?_
            subst hRetMmap
            obtain ⟨_hbase_ne_m1, hbase_add_ne0, hbase_cmn_false⟩ := mmap_base_facts hbase_min hbase_lim hpg_lo
            apply wpOps_pure_eq (.int .w64 1#64) rfl
            apply wpOps_pure_eq (.int .w64 (base + 1#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.bool false) (by
              change Val.bool (base + 1#64 == 0#64) = Val.bool false
              rw [hbase_cmn_false])
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [.int .w64 base, .int .w64 4096#64, .int .w64 stackSz] rfl rfl
            -- Block 5
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[5]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 4096#64) (by
              change Val.int .w64 (0#64 ||| 4096#64) = Val.int .w64 4096#64
              exact congrArg (Val.int .w64) (by decide))
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 base) (by
              change Val.int .w64 (0#64 ||| base) = Val.int .w64 base; simp)
            have hsplit_pg : ptsToUninit base pgLen =
                (ptsToUninit base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096)) := by
              have heq_len : 4096 + (pgLen - 4096) = pgLen := by omega
              conv => lhs; rw [← heq_len]
              exact ptsToUninit_add (by have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl; omega)
            rw [hsplit_pg]
            -- Call 3: mprotect(base, 4096, 0)
            refine Entails.trans (by
              sep_perm : _ ⊢
                (ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗ ptsToUninit base 4096) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [mprotectV4]
              have hpg4096 : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
              rw [hpg4096]
              exact pure_sepConj_intro_left ⟨hbase_pg, by decide, by omega, rfl⟩ Entails.rfl :
                _ ⊢ mprotectV4.pre [.int .w64 base, .int .w64 4096#64, .int .w64 0#64])) ?_
            apply wpOps_call_eq mprotectV4 [.int .w64 base, .int .w64 4096#64, .int .w64 0#64]
              rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
            intro retMprot
            dsimp only [mprotectV4]
            have hpg4096 : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
            rw [hpg4096]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜retMprot = [.int .w64 0#64]⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hRetMprot => ?_
            subst hRetMprot
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.bool false) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [.int .w64 4096#64, .int .w64 base, .int .w64 stackSz] rfl rfl
            -- Block 6
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[6]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 (base + 4096#64)) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0 + 8#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            refine Entails.trans (by
              sep_perm : _ ⊢
                (ptsTo (ab 0 + 8#64) .full [2#8] ∗ ptsTo (ab 0 + 8#64 + 1#64) .full [0#8, 0#8, 0#8]) ∗ _) ?_
            rw [← split_leBytes32_2 (ab 0 + 8#64)]
            apply wpOps_store_full_eq (ab 0 + 8#64) (leBytes32 2#32) (leBytes32 0#32)
              rfl (by decide) (encodeLE_w32 0#32)
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full (leBytes64 0#64) ∗ _) ?_
            apply wpOps_store_full_eq (ab 0) (leBytes64 0#64) (leBytes64 (base + 4096#64))
              rfl (by decide) (encodeLE_w64 (base + 4096#64))
            apply wpOps_pure_eq (.int .w64 (ab 0 + 16#64)) rfl
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗ _) ?_
            apply wpOps_store_full_eq (ab 0 + 16#64) (leBytes64 0#64) (leBytes64 stackSz)
              rfl (by decide) (encodeLE_w64 stackSz)
            -- Call 4: sigaltstack(ab 0, 0)
            refine Entails.trans (by
              sep_perm : _ ⊢
                (sigAltStackOwn {} ∗
                 (ptsTo (ab 0) .full (leBytes64 (base + 4096#64)) ∗
                  ptsTo (ab 0 + 8#64) .full (leBytes32 0#32) ∗
                  ptsTo (ab 0 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
                  ptsTo (ab 0 + 16#64) .full (leBytes64 stackSz))) ∗ _) ?_
            rw [merge_install_uss (ab 0) (base + 4096#64) stackSz]
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [sasSetV4]
              exact pure_sepConj_intro_left ⟨hAb0Ne, hAb0Nw, rfl, hsz_lo⟩ Entails.rfl :
                _ ⊢ (sasSetV4 (base + 4096#64)).pre [.int .w64 (ab 0), .int .w64 0#64])) ?_
            apply wpOps_call_eq (sasSetV4 (base + 4096#64)) [.int .w64 (ab 0), .int .w64 0#64]
              rfl (Or.inr (Or.inl ⟨base + 4096#64, rfl, rfl, rfl⟩))
            intro retSasS
            dsimp only [sasSetV4]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜retSasS = [.int .w64 0#64]⌝ ∗ _) ?_
            refine pure_sepConj_elim_left fun hRetSasS => ?_
            subst hRetSasS
            rw [← merge_install_uss (ab 0) (base + 4096#64) stackSz]
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full (leBytes64 (base + 4096#64)) ∗ _) ?_
            apply wpOps_load_eq (ab 0) .full (leBytes64 (base + 4096#64)) (.int .w64 (base + 4096#64))
              rfl rfl (decodeLE_w64 (base + 4096#64))
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_br_eq [.int .w64 (base + 4096#64)] rfl
            -- Block 7
            apply wpBlockTerm_step_erased (blk := makeHandlerMain_l2.blocks[7]!) (hBlk := rfl)
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_ret_eq [.int .w64 (base + 4096#64)] rfl
            -- Convert stack alloca back to ptsToUninit (ab 0) 24 via |==>
            refine Entails.trans (by
              sep_perm : _ ⊢
                (ptsTo (ab 0) .full (leBytes64 (base + 4096#64)) ∗
                 ptsTo (ab 0 + 8#64) .full (leBytes32 0#32) ∗
                 ptsTo (ab 0 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
                 ptsTo (ab 0 + 16#64) .full (leBytes64 stackSz)) ∗ _) ?_
            rw [merge_install_uss (ab 0) (base + 4096#64) stackSz]
            have hUninit24 : ptsTo (ab 0) .full
                (leBytes64 (base + 4096#64) ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz) ⊢
                |==> ptsToUninit (ab 0) 24 := by
              have hlen : (leBytes64 (base + 4096#64) ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz).length = 24 := by
                simp [leBytes64, leBytes32]
              simpa only [hlen] using ptsTo_uninit_of_full (ab 0)
                (leBytes64 (base + 4096#64) ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 stackSz)
            refine Entails.trans (sepConj_mono_left _ hUninit24) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            refine sepConj_mono (pure_sepConj_intro_left hAb0Nw (by rw [← split_uninit24_three]; sep_perm)) ?_
            refine Entails.trans ?_ (sepExists_intro _ base)
            exact pure_sepConj_intro_left ⟨rfl, hbase_add_ne0, hbase_min, hbase_pg, hbase_lim⟩ (by sep_cancel)
  refine AbiCallOk.conseq (Nat.le_refl 208) (fun rb => ?_) (fun rb rb' => ?_) hBase
  · dsimp only [makeHandlerMainSpecAt, V4CallSpec.toAbiSpec, v4Spec]
    rw [show readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] from rfl]
    exact Entails.rfl
  · dsimp only [makeHandlerMainSpecAt, V4CallSpec.toAbiSpec, v4Spec]
    rw [show readCallConvRets cc1_1 rb' = [.int .w64 rb'.x0] from rfl]
    refine sepExists_mono fun base => ?_
    refine pure_sepConj_elim_left fun ⟨hr, hne, hmin, hpg, hlim⟩ => ?_
    have hr0 : rb'.x0 = base + 4096#64 := by injection hr with h1 _; injection h1
    exact pure_sepConj_intro_left ⟨hr0, hr0 ▸ hne, hmin, hpg, hlim⟩ Entails.rfl

/-- Parameterized `CodeAtom` proof of `make_handler` (`main_thread = true`) at `.gib64`. -/
theorem make_handler_main_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec)
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id)
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  have hmmap_eq : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
    unfold mmapAnonRwSpecAt mmapAnonRwSpec
    simp only [VaGranularity.slotBytes, vaSlotsAt_gib64]
  rw [← makeHandlerMainSpecAt_gib64]
  exact make_handler_main_at_ok_of_deps .gib64 onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval (hmmap_eq.symm ▸ hmmap) hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

theorem make_handler_main_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler" =
      pl.atomAddr makeHandlerAtom.id)
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg))
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler")
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpecAt vg pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  rw [hsym]
  exact make_handler_main_at_ok_of_deps vg onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval hmmap hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler"]
theorem make_handler_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler" =
      pl.atomAddr makeHandlerAtom.id)
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec)
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler")
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  rw [hsym]
  exact make_handler_main_ok_of_deps onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval hmmap hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

end VerifiedLibraries.RustStd

end
