/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Pure.Bytes

/-!
# `std::sys::env::unix::getenv::{closure#0}` (`VerifiedLibraries.RustStd.Proofs.Env.GetenvClosure`)

Placement-generic `AtomSep` specifications and proofs for `std::sys::env::unix::getenv::{closure#0}`
(`364 B`), together with shared `ENV_LOCK` (`EnvLockState`) and `Option<OsString>` sret layout
predicates (`OptionOsStringOut`, `OptionOsStringExistOut`):
1. `unix_getenv_closure_none_sym_ok`: `None` path (`getenv` returns `NULL`),
2. `unix_getenv_closure_some_sym_ok`: non-empty `Some(valBytes)` path,
3. `unix_getenv_closure_some_empty_sym_ok`: empty-value `Some([])` path (dangling `ptr = 1`, `cap = len = 0`),
4. `unix_getenv_closure_some_gen_sym_ok` / `unix_getenv_closure_sym_ok`: unified contracts across
   `none`, `some (vp, [])`, and `some (vp, b :: rest)`,
5. `unix_getenv_closure_some_exist_sym_ok`: existential-allocator `Some(b :: rest)` path compatible
   with `MallocngIface` / `rdlAllocSpec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Private Atom Aliases & Helpers -/

private abbrev envLockBaseAtomId : AtomId :=
  std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId

private theorem readSlice_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]

public section

/-- Address of the global `ENV_LOCK` (`RwLock` word at `+112`) in `std::sys::env`. -/
@[expose] def envLockAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId + 112#64

/-- Global `ENV_LOCK` (`RwLock` word at `+112`) and adjacent guard byte (`+120`) in `std::sys::env`. -/
@[expose] def EnvLockState (pl : LinkPlacement) (lockVal : BitVec 32) (guardByte : BitVec 8) : SepProp :=
  ptsToU32 (envLockAddr pl) .full lockVal ∗
  ptsToU8 (pl.atomAddr std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId + 120#64) .full guardByte

/-- Rust `Option<OsString>` (`24 B` sret layout):
    - `None`: `[outPtr] = -1#64`, `[outPtr + 8..24)` uninit (or arbitrary 16 B)
    - `Some((cap, ptr, len))`: `[outPtr] = cap`, `[outPtr + 8] = ptr`, `[outPtr + 16] = len`. -/
@[expose] def OptionOsStringOut (outPtr : BitVec 64)
    (res : Option (BitVec 64 × BitVec 64 × BitVec 64)) : SepProp :=
  Option.casesOn res
    (ptsToU64 outPtr .full (-1#64) ∗ ptsToUninit (outPtr + 8#64) 16)
    (fun t =>
      ptsToU64 outPtr .full t.1 ∗
      ptsToU64 (outPtr + 8#64) .full t.2.1 ∗
      ptsToU64 (outPtr + 16#64) .full t.2.2)

/-! ## 1. `std::sys::env::unix::getenv::{closure#0}` (`364 B`) -/

abbrev getenvClosureSym : String :=
  "_RNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9_"

@[expose] def getenvClosureCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom pl

instance getenvClosureCode_persistent (pl : LinkPlacement) : SepPersistent (getenvClosureCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom pl))

@[expose] def getenvClosurePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr getenvClosureSym = pl.atomAddr rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x3c = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x54 = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x60 = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x6c = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x78 = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0x8c = none ∧
  pl.veneerAt rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom.id 0xd8 = none

/-- Contract for `unix::getenv::{closure#0}(_, cstrPtr, sret=outPtr)` on an uncontended
    `ENV_LOCK` (`lockVal = 0`), covering `None` (when `getenv` returns `NULL`) and `Some`
    (both empty and non-empty values). -/
@[expose] def getenvClosureSpec (innerStack : Nat) (pl : LinkPlacement)
    (cstrPtr outPtr : BitVec 64) (guardByte : BitVec 8)
    (res : Option (BitVec 64 × BitVec 64 × BitVec 64))
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 48 + innerStack
  pre := fun rb =>
    ⌜rb.x1 = cstrPtr ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    EnvLockState pl 0#32 guardByte ∗
    preState
  post := fun _ _ =>
    OptionOsStringOut outPtr res ∗
    EnvLockState pl 0#32 guardByte ∗
    postState

#derive_abi_frames getenvClosureSpec

/-- `None` path (`getenv` returns `NULL`) of `unix::getenv::{closure#0}`. -/
@[fn_spec "_RNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9_"]
theorem unix_getenv_closure_none_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr : BitVec 64) (guardByte : BitVec 8)
    (preState postState : SepProp)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ postState })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSpec innerStack pl cstrPtr outPtr guardByte none preState postState) := by
  obtain ⟨hsym, hven3c, hven54, _, _, _, _, hvend8⟩ := hpl
  unfold getenvClosureCode at hcode; rw [hsym]
  unfold envLockAddr at hcas hldadd
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvClosureSpec, EnvLockState, envLockAddr, OptionOsStringOut]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = cstrPtr ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + innerStack) ∗
        ptsToUninit outPtr 24 ∗
        ptsToU32 (pl.atomAddr envLockBaseAtomId + 112#64) .full 0#32 ∗
        ptsToU8 (pl.atomAddr envLockBaseAtomId + 120#64) .full guardByte ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hx8⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hcas)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hcas0 => ?_)
  sym_steps 1
  sym_branch hne
  · exfalso; rw [hcas0] at hne; simp at hne
  · sym_steps 3
    rw [hx1]
    sym_call (hgetenv)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hnull => ?_)
    rw [hnull]
    sym_branch
    have hsplit_out : ptsToUninit outPtr 24 =
        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 :=
      ptsToUninit_split outPtr 8 16 (by omega)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
    rw [hx8]
    sym_steps 5
    sym_call (hldadd)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 1#32⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hprev => ?_)
    sym_steps 4
    sym_branch hwake
    · exfalso
      have h1 : BitVec.truncate 32 rb_ret.x0 = 1#32 := hprev
      rw [h1] at hwake; simp at hwake
    · sym_steps
      simp only [readSlice_pair_lo, readSlice_pair_hi]
      sym_stack_free
      sym_ret!

/-- `Some` path (`getenv` returns non-NULL `valPtr` with `len > 0` bytes) of `unix::getenv::{closure#0}`. -/
theorem unix_getenv_closure_some_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr valPtr allocPtr : BitVec 64)
    (valBytes : List (BitVec 8)) (guardByte : BitVec 8)
    (hlen_pos : 0 < valBytes.length) (hlen_lt : valBytes.length < 2 ^ 64)
    (halloc_nz : allocPtr ≠ 0#64)
    (preState midEnv midAlloc postState : SepProp)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜rb'.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ midEnv })
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ midEnv
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗ midEnv })
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 valBytes.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
        post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr valBytes.length ∗ midAlloc })
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0 = allocPtr ∧ rb.x1 = valPtr ∧ rb.x2 = BitVec.ofNat 64 valBytes.length⌝ ∗
          ptsToUninit allocPtr valBytes.length ∗ midAlloc
        post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postState })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSpec innerStack pl cstrPtr outPtr guardByte
        (some (BitVec.ofNat 64 valBytes.length, allocPtr, BitVec.ofNat 64 valBytes.length))
        preState postState) := by
  obtain ⟨hsym, hven3c, hven54, hven60, hven6c, hven78, hven8c, hvend8⟩ := hpl
  unfold getenvClosureCode at hcode; rw [hsym]
  unfold envLockAddr at hcas hldadd
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvClosureSpec, EnvLockState, envLockAddr, OptionOsStringOut]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = cstrPtr ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + innerStack) ∗
        ptsToUninit outPtr 24 ∗
        ptsToU32 (pl.atomAddr envLockBaseAtomId + 112#64) .full 0#32 ∗
        ptsToU8 (pl.atomAddr envLockBaseAtomId + 120#64) .full guardByte ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hx8⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hcas)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hcas0 => ?_)
  sym_steps 1
  sym_branch hne
  · exfalso; rw [hcas0] at hne; simp at hne
  · sym_steps 3
    rw [hx1]
    sym_call (hgetenv)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hvp, hvnz⟩ => ?_)
    rw [hvp]
    sym_branch hcbz
    · exfalso; exact hvnz (beq_iff_eq.mp hcbz)
    · sym_steps 1
      sym_call (hstrlen)
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hlen => ?_)
      rw [hlen]
      sym_steps 1
      sym_branch hlen0
      · exfalso
        have h0 : BitVec.ofNat 64 valBytes.length = 0#64 := beq_iff_eq.mp hlen0
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this; omega
      · sym_call (hshim)
        sym_steps 2
        sym_call (halloc)
        refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = allocPtr⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun hall => ?_)
        rw [hall]
        sym_branch hall0
        · exfalso; exact halloc_nz (beq_iff_eq.mp hall0)
        · sym_steps 4
          sym_call (hmemcpy)
          have hsplit_out : ptsToUninit outPtr 24 =
              ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8 :=
            ptsToUninit_split outPtr 16 8 (by omega)
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
          rw [hx8]
          sym_steps
          have hsplit_pair :
              ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 valBytes.length) ++ leBytes64 allocPtr) =
              ptsToU64 outPtr .full (BitVec.ofNat 64 valBytes.length) ∗
              ptsToU64 (outPtr + 8#64) .full allocPtr := by
            have h := ptsTo_append (addr := outPtr) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 valBytes.length)) (bs2 := leBytes64 allocPtr)
              (by simp)
            simpa [ptsToU64] using h
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 valBytes.length) ++ leBytes64 allocPtr) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_pair) Entails.rfl) (by sep_perm))) ?_
          sym_call (hldadd)
          refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 1#32⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun hprev => ?_)
          sym_steps 4
          sym_branch hwake
          · exfalso
            have h1 : BitVec.truncate 32 rb_ret.x0 = 1#32 := hprev
            rw [h1] at hwake; simp at hwake
          · sym_steps
            simp only [readSlice_pair_lo, readSlice_pair_hi]
            sym_stack_free
            sym_ret!

/-! ## 2. Empty-Value `Some([])`, General `Some`, & Unified Closure -/

/-- `Some([])` path (`getenv` returns non-NULL `valPtr` with `strlen = 0`, e.g., an empty env var)
    of `unix::getenv::{closure#0}`: skips `__rust_alloc` and `memcpy`, writes dangling `ptr = 1#64`,
    `cap = 0#64`, `len = 0#64`. -/
theorem unix_getenv_closure_some_empty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr valPtr : BitVec 64) (guardByte : BitVec 8)
    (preState midEnv : SepProp)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜rb'.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ midEnv })
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ midEnv
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ midEnv })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSpec innerStack pl cstrPtr outPtr guardByte
        (some (0#64, 1#64, 0#64)) preState midEnv) := by
  obtain ⟨hsym, hven3c, hven54, hven60, _, _, _, hvend8⟩ := hpl
  unfold getenvClosureCode at hcode; rw [hsym]
  unfold envLockAddr at hcas hldadd
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvClosureSpec, EnvLockState, envLockAddr, OptionOsStringOut]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = cstrPtr ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + innerStack) ∗
        ptsToUninit outPtr 24 ∗
        ptsToU32 (pl.atomAddr envLockBaseAtomId + 112#64) .full 0#32 ∗
        ptsToU8 (pl.atomAddr envLockBaseAtomId + 120#64) .full guardByte ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hx8⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hcas)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hcas0 => ?_)
  sym_steps 1
  sym_branch hne
  · exfalso; rw [hcas0] at hne; simp at hne
  · sym_steps 3
    rw [hx1]
    sym_call (hgetenv)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hvp, hvnz⟩ => ?_)
    rw [hvp]
    sym_branch hcbz
    · exfalso; exact hvnz (beq_iff_eq.mp hcbz)
    · sym_steps 1
      sym_call (hstrlen)
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hlen0 => ?_)
      rw [hlen0]
      sym_steps 1
      sym_branch
      have hsplit_out : ptsToUninit outPtr 24 =
          ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8 :=
        ptsToUninit_split outPtr 16 8 (by omega)
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      have hsplit_pair :
          ptsTo outPtr .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
          ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full 1#64 := by
        have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        rw [h1]
        have h := ptsTo_append (addr := outPtr) (dq := .full)
          (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by simp)
        simpa [ptsToU64] using h
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            ptsTo outPtr .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_pair) Entails.rfl) (by sep_perm))) ?_
      sym_call (hldadd)
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 1#32⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hprev => ?_)
      sym_steps 4
      sym_branch hwake
      · exfalso
        have h1 : BitVec.truncate 32 rb_ret.x0 = 1#32 := hprev
        rw [h1] at hwake; simp at hwake
      · sym_steps
        simp only [readSlice_pair_lo, readSlice_pair_hi]
        sym_stack_free
        sym_ret!

/-- General `Some` path (`valBytes = []` or `valBytes ≠ []`) of `unix::getenv::{closure#0}`. -/
theorem unix_getenv_closure_some_gen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr valPtr allocPtr : BitVec 64)
    (valBytes : List (BitVec 8)) (guardByte : BitVec 8)
    (hlen_lt : valBytes.length < 2 ^ 64)
    (halloc_nz : 0 < valBytes.length → allocPtr ≠ 0#64)
    (preState midEnv midAlloc postState : SepProp)
    (hEmpty : valBytes.length = 0 → midEnv ⊢ postState)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜rb'.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ midEnv })
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ midEnv
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗ midEnv })
    (hshim : 0 < valBytes.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
        { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : 0 < valBytes.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 valBytes.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr valBytes.length ∗ midAlloc })
    (hmemcpy : 0 < valBytes.length →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = valPtr ∧ rb.x2 = BitVec.ofNat 64 valBytes.length⌝ ∗
            ptsToUninit allocPtr valBytes.length ∗ midAlloc
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postState })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSpec innerStack pl cstrPtr outPtr guardByte
        (some (BitVec.ofNat 64 valBytes.length,
               if valBytes.length = 0 then 1#64 else allocPtr,
               BitVec.ofNat 64 valBytes.length))
        preState postState) := by
  by_cases hlen0 : valBytes.length = 0
  · rw [ite_eq_left hlen0, hlen0]
    have hstr0 : AbiCallOk onExit (pl.symAddr "strlen") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ midEnv } := by
      simpa [hlen0] using hstrlen
    have hempty := unix_getenv_closure_some_empty_sym_ok innerStack cstrPtr outPtr valPtr
      guardByte preState midEnv hpl hcode hcas hgetenv hstr0 hldadd
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    have hcall := AbiCallOk.def_iff.mp hempty rb0 (48 + innerStack) hsp (by dsimp only [getenvClosureSpec]; omega)
    refine Reaches.mono_post (fun pc' => ?_) hcall
    dsimp only [getenvClosureSpec]
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hEmpty hlen0)))))
  · have hpos : 0 < valBytes.length := Nat.pos_of_ne_zero hlen0
    rw [ite_eq_right hlen0]
    exact unix_getenv_closure_some_sym_ok innerStack cstrPtr outPtr valPtr allocPtr valBytes
      guardByte hpos hlen_lt (halloc_nz hpos) preState midEnv midAlloc postState hpl hcode
      hcas hgetenv hstrlen (hshim hpos) (halloc hpos) (hmemcpy hpos) hldadd

/-- Expected `Option<OsString>` `(cap, ptr, len)` fields produced by `unix::getenv::{closure#0}`
    for `valOpt : Option (BitVec 64 × List (BitVec 8))` (`none`, `some (vp, [])`, or `some (vp, b :: rest)`). -/
@[expose] def getenvClosureResult (valOpt : Option (BitVec 64 × List (BitVec 8)))
    (allocPtr : BitVec 64) : Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  Option.casesOn valOpt none fun p =>
    some (BitVec.ofNat 64 p.2.length, if p.2.length = 0 then 1#64 else allocPtr, BitVec.ofNat 64 p.2.length)

/-- Postcondition predicate on `getenv`'s return register `x0` for `valOpt`. -/
@[expose] def getenvRetProp (valOpt : Option (BitVec 64 × List (BitVec 8))) (x0 : BitVec 64) : Prop :=
  Option.casesOn valOpt (x0 = 0#64) fun p => x0 = p.1 ∧ p.1 ≠ 0#64

/-- Unified theorem for `unix::getenv::{closure#0}` covering `none`, `some (valPtr, [])`,
    and `some (valPtr, b :: rest)` under a single contract. -/
theorem unix_getenv_closure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr allocPtr : BitVec 64)
    (valOpt : Option (BitVec 64 × List (BitVec 8))) (guardByte : BitVec 8)
    (preState midEnv midAlloc postState : SepProp)
    (hlen_lt : ∀ vp bs, valOpt = some (vp, bs) → bs.length < 2 ^ 64)
    (halloc_nz : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length → allocPtr ≠ 0#64)
    (hEmpty : ∀ vp bs, valOpt = some (vp, bs) → bs.length = 0 → midEnv ⊢ postState)
    (hNone : valOpt = none → midEnv ⊢ postState)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜getenvRetProp valOpt rb'.x0⌝ ∗ midEnv })
    (hstrlen : ∀ vp bs, valOpt = some (vp, bs) →
      AbiCallOk onExit (pl.symAddr "strlen") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = vp⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ midEnv })
    (hshim : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
        { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 bs.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsToUninit allocPtr bs.length ∗ midAlloc })
    (hmemcpy : ∀ vp bs, valOpt = some (vp, bs) → 0 < bs.length →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = vp ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
            ptsToUninit allocPtr bs.length ∗ midAlloc
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postState })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSpec innerStack pl cstrPtr outPtr guardByte
        (getenvClosureResult valOpt allocPtr) preState postState) := by
  cases valOpt with
  | none =>
    dsimp only [getenvClosureResult]
    have hnone := unix_getenv_closure_none_sym_ok innerStack cstrPtr outPtr guardByte
      preState midEnv hpl hcode hcas hgetenv hldadd
    apply AbiCallOk.of_exact_stack; intro rb0 hsp
    have hcall := AbiCallOk.def_iff.mp hnone rb0 (48 + innerStack) hsp (by dsimp only [getenvClosureSpec]; omega)
    refine Reaches.mono_post (fun pc' => ?_) hcall
    dsimp only [getenvClosureSpec]
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (hNone rfl)))))
  | some p =>
    rcases p with ⟨vp, bs⟩
    dsimp only [getenvClosureResult]
    exact unix_getenv_closure_some_gen_sym_ok innerStack cstrPtr outPtr vp allocPtr bs guardByte
      (hlen_lt vp bs rfl) (halloc_nz vp bs rfl) preState midEnv midAlloc postState
      (hEmpty vp bs rfl) hpl hcode hcas hgetenv (hstrlen vp bs rfl)
      (hshim vp bs rfl) (halloc vp bs rfl) (hmemcpy vp bs rfl) hldadd

/-! ## 3. Existential-Allocator Closure Contract (for `MallocngIface` / `rdlAllocSpec`) -/

/-- Existential-allocator `Option<OsString>` postcondition at `outPtr` (`24 B`):
    - `none`: `[outPtr] = -1#64`, `[outPtr + 8..24)` uninit, `postNone`
    - `some (_, [])`: `[outPtr] = 0#64`, `[outPtr + 8] = 1#64`, `[outPtr + 16] = 0#64`, `postEmpty`
    - `some (_, b :: rest)`: existential `allocPtr ≠ 0#64` with `[outPtr] = len`, `[outPtr + 8] = allocPtr`,
      `[outPtr + 16] = len`, and `postSome allocPtr`. -/
@[expose] def OptionOsStringExistOut (outPtr : BitVec 64)
    (valOpt : Option (BitVec 64 × List (BitVec 8)))
    (postNone postEmpty : SepProp) (postSome : BitVec 64 → SepProp) : SepProp :=
  Option.casesOn valOpt
    (ptsToU64 outPtr .full (-1#64) ∗ ptsToUninit (outPtr + 8#64) 16 ∗ postNone)
    (fun p =>
      List.casesOn p.2
        (ptsToU64 outPtr .full 0#64 ∗
          ptsToU64 (outPtr + 8#64) .full 1#64 ∗
          ptsToU64 (outPtr + 16#64) .full 0#64 ∗ postEmpty)
        (fun b rest =>
          ∃ₛ allocPtr : BitVec 64,
            ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + (b :: rest).length ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full (BitVec.ofNat 64 (b :: rest).length) ∗
            ptsToU64 (outPtr + 8#64) .full allocPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (b :: rest).length) ∗
            postSome allocPtr))

/-- Contract for `unix::getenv::{closure#0}` on a non-empty value (`0 < valBytes.length`) with
    existential allocator return `allocPtr`. -/
@[expose] def getenvClosureSomeExistSpec (innerStack : Nat) (pl : LinkPlacement)
    (cstrPtr outPtr : BitVec 64) (valLen : Nat) (guardByte : BitVec 8)
    (preState : SepProp) (postSome : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 48 + innerStack
  pre := fun rb =>
    ⌜rb.x1 = cstrPtr ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    EnvLockState pl 0#32 guardByte ∗
    preState
  post := fun _ _ =>
    EnvLockState pl 0#32 guardByte ∗
    ∃ₛ allocPtr : BitVec 64,
      ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + valLen ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full (BitVec.ofNat 64 valLen) ∗
      ptsToU64 (outPtr + 8#64) .full allocPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 valLen) ∗
      postSome allocPtr

#derive_abi_frames getenvClosureSomeExistSpec

/-- Existential-allocator `Some(b :: rest)` path of `unix::getenv::{closure#0}`: accepts an
    allocator returning `∃ₛ allocPtr, ...` (matching `MallocngIface` / `rdlAllocSpec`). -/
theorem unix_getenv_closure_some_exist_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (cstrPtr outPtr valPtr : BitVec 64)
    (valBytes : List (BitVec 8)) (guardByte : BitVec 8)
    (hlen_pos : 0 < valBytes.length) (hlen_lt : valBytes.length < 2 ^ 64)
    (preState midEnv : SepProp) (midAlloc postSome : BitVec 64 → SepProp)
    (hpl : getenvClosurePlacementOk pl)
    (hcode : ctx ⊢ getenvClosureCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = 1#32 ∧
            rb.x2 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32 })
    (hgetenv : AbiCallOk onExit (pl.symAddr "getenv") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr⌝ ∗ preState
        post := fun _ rb' => ⌜rb'.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ midEnv })
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = valPtr⌝ ∗ midEnv
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗ midEnv })
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 valBytes.length ∧ rb.x1 = 1#64⌝ ∗ midEnv
        post := fun _ rb' =>
          ∃ₛ allocPtr : BitVec 64,
            ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit allocPtr valBytes.length ∗ midAlloc allocPtr })
    (hmemcpy : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + valBytes.length ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = valPtr ∧ rb.x2 = BitVec.ofNat 64 valBytes.length⌝ ∗
            ptsToUninit allocPtr valBytes.length ∗ midAlloc allocPtr
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ postSome allocPtr })
    (hldadd : AbiCallOk onExit (pl.symAddr "__aarch64_ldadd4_rel") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = -1#32 ∧ rb.x1 = envLockAddr pl⌝ ∗
          ptsToU32 (envLockAddr pl) .full 1#32
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = 1#32⌝ ∗
          ptsToU32 (envLockAddr pl) .full 0#32 }) :
    AbiCallOk onExit (pl.symAddr getenvClosureSym) ctx
      (getenvClosureSomeExistSpec innerStack pl cstrPtr outPtr valBytes.length guardByte preState postSome) := by
  obtain ⟨hsym, hven3c, hven54, hven60, hven6c, hven78, hven8c, hvend8⟩ := hpl
  unfold getenvClosureCode at hcode; rw [hsym]
  unfold envLockAddr at hcas hldadd
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getenvClosureSomeExistSpec, EnvLockState, envLockAddr]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = cstrPtr ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + innerStack) ∗
        ptsToUninit outPtr 24 ∗
        ptsToU32 (pl.atomAddr envLockBaseAtomId + 112#64) .full 0#32 ∗
        ptsToU8 (pl.atomAddr envLockBaseAtomId + 120#64) .full guardByte ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hx8⟩ => ?_)
  sym_stack_alloc 48
  sym_steps
  sym_call (hcas)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 0#32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hcas0 => ?_)
  sym_steps 1
  sym_branch hne
  · exfalso; rw [hcas0] at hne; simp at hne
  · sym_steps 3
    rw [hx1]
    sym_call (hgetenv)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = valPtr ∧ valPtr ≠ 0#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hvp, hvnz⟩ => ?_)
    rw [hvp]
    sym_branch hcbz
    · exfalso; exact hvnz (beq_iff_eq.mp hcbz)
    · sym_steps 1
      sym_call (hstrlen)
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 valBytes.length⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hlen => ?_)
      rw [hlen]
      sym_steps 1
      sym_branch hlen0
      · exfalso
        have h0 : BitVec.ofNat 64 valBytes.length = 0#64 := beq_iff_eq.mp hlen0
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this; omega
      · sym_call (hshim)
        sym_steps 2
        sym_call (halloc)
        refine Reaches.mono_pre
          (P' := (∃ₛ allocPtr : BitVec 64,
            ⌜rb_ret.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit allocPtr valBytes.length ∗ midAlloc allocPtr) ∗ _)
          (by sep_perm) ?_
        refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun allocPtr => ?_)
        refine Reaches.mono_pre
          (P' := ⌜rb_ret.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + valBytes.length ≤ 2 ^ 64⌝ ∗ _)
          (by sep_perm) (Reaches.pure_left fun ⟨hall, halloc_nz, halloc_bd⟩ => ?_)
        rw [hall]
        sym_branch hall0
        · exfalso; exact halloc_nz (beq_iff_eq.mp hall0)
        · sym_steps 4
          sym_call (hmemcpy allocPtr halloc_nz halloc_bd)
          have hsplit_out : ptsToUninit outPtr 24 =
              ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 8 :=
            ptsToUninit_split outPtr 16 8 (by omega)
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
          rw [hx8]
          sym_steps
          have hsplit_pair :
              ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 valBytes.length) ++ leBytes64 allocPtr) =
              ptsToU64 outPtr .full (BitVec.ofNat 64 valBytes.length) ∗
              ptsToU64 (outPtr + 8#64) .full allocPtr := by
            have h := ptsTo_append (addr := outPtr) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 valBytes.length)) (bs2 := leBytes64 allocPtr)
              (by simp [leBytes64])
            simpa [ptsToU64] using h
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 valBytes.length) ++ leBytes64 allocPtr) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsplit_pair) Entails.rfl) (by sep_perm))) ?_
          sym_call (hldadd)
          refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = 1#32⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun hprev => ?_)
          sym_steps 4
          sym_branch hwake
          · exfalso
            have h1 : BitVec.truncate 32 rb_ret.x0 = 1#32 := hprev
            rw [h1] at hwake; simp at hwake
          · sym_steps
            simp only [readSlice_pair_lo, readSlice_pair_hi]
            sym_stack_free
            sym_ret
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ allocPtr)
            dsimp only [ptsToU64]; sep_frame

end

end VerifiedLibraries.RustStd
