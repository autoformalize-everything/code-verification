/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pthread.PthreadBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Logic.SyscallsFs

/-!
# Musl I/O Syscall Wrappers (`VerifiedLibraries.MuslRust.Proofs.Syscalls.IoSyscalls`)

Placement-generic `AtomSep` specifications for the core musl I/O syscall wrapper atoms:
- `close` (`68 B`, parametric over `__aio_close`, `__syscall_cp(57, ...)`, `__syscall_ret`)
- `readv` (`48 B`, parametric over `__syscall_cp(65, ...)` and tail-jumped `__syscall_ret`)
- `__fstat` / `fstat` (`48 B`, parametric over `__fstatat` for `fd ≥ 0`)
- `__lseek` / `lseek` (`20 B`, concrete `SYS_lseek` on local files and `.pipe`/`.tty` stdio + tail-jumped `__syscall_ret`)
- `isatty` (`84 B`, concrete `SYS_ioctl(TIOCGWINSZ)` on local files + `__syscall_ret` + `___errno_location`)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem reaches_with_svc0 {onExit : ProcessOutcome → Prop} {atom : CodeAtom}
    {pl : LinkPlacement} {off : Nat} {pc : BitVec 64} {ctx P : SepProp} {Q : BitVec 64 → SepProp}
    [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hsvc : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide)
    (hcont : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P) Q) :
    Reaches onExit pc (ctx ∗ P) Q := by
  have hdup : ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) := by
    have h1 := Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl
      (Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)))
    rwa [hsvc] at h1
  refine Reaches.mono_pre
    (P' := ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      (ctx ∗ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P))
    (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm))
    (Reaches.pure_left hcont)

private theorem sxtw64_eq_signExtend (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.signExtend 64 (x.truncate 32) := by
  bv_solve

private theorem sxtw64_truncate32 (x : BitVec 64) :
    BitVec.truncate 32
      (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      x.truncate 32 := by
  bv_solve

public section

/-! ## 1. `close` (`68 B`) -/

/-- Parameterized `__syscall_cp(57, sxtw(fd), 0, 0, 0, 0, 0)` contract for `close(fd)`. -/
@[expose] def sccpCloseSpec (sccpStack : Nat) (fd32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := sccpStack
  pre := fun rb =>
    ⌜rb.x0 = 57#64 ∧ rb.x1 = BitVec.signExtend 64 fd32 ∧
      rb.x2 = 0#64 ∧ rb.x3 = 0#64 ∧ rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗
    preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

#derive_abi_frames sccpCloseSpec

/-- Musl `close` return-value adjustment: maps `-EINTR` (`-4`) to `0`, then applies `__syscall_ret`. -/
@[expose] def muslCloseRetVal (rawRet : BitVec 64) : BitVec 64 :=
  let w : BitVec 32 := if rawRet.truncate 32 == -4#32 then 0#32 else rawRet.truncate 32
  let x : BitVec 64 := BitVec.signExtend 64 w
  if x < syscallErrThreshold then x else -1#64

/-- Contract for `close(fd)` (`stackNeed := 16 + max sccpStack 32`). -/
@[expose] def muslCloseSpec (sccpStack : Nat) (fd32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := 16 + max sccpStack 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = fd32⌝ ∗
    ErrnoOwn ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = muslCloseRetVal rawRet⌝ ∗
    ErrnoOwn ∗
    postSys

#derive_abi_frames muslCloseSpec

theorem musl_close_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sccpStack : Nat) (fd32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded closeAtom pl)
    (haio : AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseSpec)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpCloseSpec sccpStack fd32 preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hndef_aio : pl.undefWeak "__aio_close" = false)
    (hven08 : pl.veneerAt closeAtom.id 0x08 = none)
    (hven28 : pl.veneerAt closeAtom.id 0x28 = none)
    (hven38 : pl.veneerAt closeAtom.id 0x38 = none) :
    AbiCallOk onExit (pl.atomAddr closeAtom.id) ctx
      (muslCloseSpec sccpStack fd32 preSys rawRet postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslCloseSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = fd32⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (16 + max sccpStack 32) ∗ ErrnoOwn ∗ preSys))
    (by sep_perm) (Reaches.pure_left fun hfd => ?_)
  sym_stack_alloc 16
  sym_steps
  sym_call (haio)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rb0.x0⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  dsimp only [sccpCloseSpec] at hcp
  rw [sxtw64_eq_signExtend, h_ret, hfd]
  sym_call (hcp)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rawRet⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
  rw [h_ret_1]
  sym_steps
  have hclose_arg :
      BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (BitVec.truncate 32 rawRet + BitVec.truncate 32 4#64 != 0#32) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 rawRet)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if
            (BitVec.truncate 32
                    (if (BitVec.truncate 32 rawRet + BitVec.truncate 32 4#64 != 0#32) = true then
                      BitVec.zeroExtend 64 (BitVec.truncate 32 rawRet)
                    else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))).getLsbD
                31 =
              true then
          18446744073709551615#64
        else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      BitVec.signExtend 64 (if rawRet.truncate 32 == -4#32 then 0#32 else rawRet.truncate 32) := by
    by_cases h : rawRet.truncate 32 = -4#32
    · rw [h]; decide
    · have hne : (BitVec.truncate 32 rawRet + BitVec.truncate 32 4#64 != 0#32) = true := by
        rw [bne_iff_ne]; intro hadd; apply h; bv_solve
      have hbeq : (rawRet.truncate 32 == -4#32) = false := beq_eq_false_iff_ne.mpr h
      rw [hne, hbeq]; simp only [↓reduceIte, Bool.false_eq_true]
      have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rawRet)) =
          BitVec.truncate 32 rawRet := by bv_solve
      have hsx := sxtw64_eq_signExtend (BitVec.zeroExtend 64 (BitVec.truncate 32 rawRet))
      rw [htr] at hsx ⊢
      have hbit : (BitVec.truncate 32 rawRet).getLsbD 31 =
          (BitVec.zeroExtend 64 (BitVec.truncate 32 rawRet)).getLsbD 31 := by
        simp
      rw [hbit]
      exact hsx
  rw [hclose_arg]
  sym_call (hret)
  sym_steps
  sym_stack_free
  sym_ret!

@[fn_spec "close"]
theorem musl_close_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sccpStack : Nat) (fd32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hsym : pl.symAddr "close" = pl.atomAddr closeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded closeAtom pl)
    (haio : AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseSpec)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpCloseSpec sccpStack fd32 preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hndef_aio : pl.undefWeak "__aio_close" = false)
    (hven08 : pl.veneerAt closeAtom.id 0x08 = none)
    (hven28 : pl.veneerAt closeAtom.id 0x28 = none)
    (hven38 : pl.veneerAt closeAtom.id 0x38 = none) :
    AbiCallOk onExit (pl.symAddr "close") ctx
      (muslCloseSpec sccpStack fd32 preSys rawRet postSys) := by
  rw [hsym]
  exact musl_close_atom_ok sccpStack fd32 preSys rawRet postSys
    hcode haio hcp hret hndef_aio hven08 hven28 hven38

/-! ## 2. `readv` (`48 B`) -/

/-- Parameterized `__syscall_cp(65, sxtw(fd), iov, sxtw(iovcnt), 0, 0, 0)` contract for `readv`. -/
@[expose] def sccpReadvSpec (sccpStack : Nat) (fd32 iovcnt32 : BitVec 32) (iov : BitVec 64)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := sccpStack
  pre := fun rb =>
    ⌜rb.x0 = 65#64 ∧ rb.x1 = BitVec.signExtend 64 fd32 ∧
      rb.x2 = iov ∧ rb.x3 = BitVec.signExtend 64 iovcnt32 ∧
      rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗
    preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

#derive_abi_frames sccpReadvSpec

/-- Contract for `readv(fd, iov, iovcnt)` (`stackNeed := max (16 + sccpStack) 32`). -/
@[expose] def muslReadvSpec (sccpStack : Nat) (fd32 iovcnt32 : BitVec 32) (iov : BitVec 64)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := max (16 + sccpStack) 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = iov ∧ rb.x2.truncate 32 = iovcnt32⌝ ∗
    ErrnoOwn ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = if rawRet < syscallErrThreshold then rawRet else -1#64⌝ ∗
    ErrnoOwn ∗
    postSys

#derive_abi_frames muslReadvSpec

theorem musl_readv_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sccpStack : Nat) (fd32 iovcnt32 : BitVec 32) (iov : BitVec 64)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded readvAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpReadvSpec sccpStack fd32 iovcnt32 iov preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hven24 : pl.veneerAt readvAtom.id 0x24 = none)
    (hven2c : pl.veneerAt readvAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr readvAtom.id) ctx
      (muslReadvSpec sccpStack fd32 iovcnt32 iov preSys rawRet postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslReadvSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = fd32 ∧ rb0.x1 = iov ∧ rb0.x2.truncate 32 = iovcnt32⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (max (16 + sccpStack) 32) ∗ ErrnoOwn ∗ preSys))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hiov, hcnt⟩ => ?_)
  sym_stack_alloc 16
  sym_steps
  dsimp only [sccpReadvSpec] at hcp
  rw [sxtw64_eq_signExtend, sxtw64_eq_signExtend, hfd, hcnt, hiov]
  sym_call (hcp)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rawRet⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  sym_stack_free
  sym_step
  let rb1 : MachineRegs :=
    { rb_ret with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  have htail := AbiCallOk.def_iff.mp hret rb1 (max (16 + sccpStack) 32) hsp (Nat.le_max_right _ _)
  dsimp only [syscallRetSpec] at htail
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.mono_post (fun pc' => ?_) (Reaches.frame postSys htail))
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb2 => ?_)
  rw [h_ret]
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜CalleeSavedPreserved rb1 rb2⌝ ∗ regsOwn rb2 ∗ StackBelow rb0.sp (max (16 + sccpStack) 32) ∗
      ⌜rb2.x0 = if rawRet < syscallErrThreshold then rawRet else -1#64⌝ ∗ ErrnoOwn ∗ postSys) ?_
  refine sepConj_mono (pure_elim fun hcs2 => pure_intro ?_) Entails.rfl
  refine CalleeSavedPreserved.trans ?_ hcs2
  exact (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq,
     hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩ : CalleeSavedPreserved rb0 rb1)

@[fn_spec "readv"]
theorem musl_readv_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sccpStack : Nat) (fd32 iovcnt32 : BitVec 32) (iov : BitVec 64)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (hsym : pl.symAddr "readv" = pl.atomAddr readvAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded readvAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpReadvSpec sccpStack fd32 iovcnt32 iov preSys rawRet postSys))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hven24 : pl.veneerAt readvAtom.id 0x24 = none)
    (hven2c : pl.veneerAt readvAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.symAddr "readv") ctx
      (muslReadvSpec sccpStack fd32 iovcnt32 iov preSys rawRet postSys) := by
  rw [hsym]
  exact musl_readv_atom_ok sccpStack fd32 iovcnt32 iov preSys rawRet postSys
    hcode hcp hret hven24 hven2c

/-! ## 3. `__fstat` / `fstat` (`48 B`) -/

/-- Contract for `__fstat(fd, statbuf)` for non-negative `fd`, delegating to `__fstatat`. -/
@[expose] def muslFstatNonNegSpec (fstatatStack : Nat) (fd32 : BitVec 32) (statbuf : BitVec 64)
    (preBody : SepProp) (postBody : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := fstatatStack
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = fd32 ∧ fd32.slt 0#32 = false ∧ rb.x1 = statbuf⌝ ∗
    preBody
  post := fun _ rb' => postBody rb'.x0

#derive_abi_frames muslFstatNonNegSpec

/-- Callee contract expected of `__fstatat(fd, "", statbuf, 0x1000)` by `fstat`. -/
@[expose] def fstatatEmptyPathSpec (fstatatStack : Nat) (fd32 : BitVec 32) (emptyStrAddr statbuf : BitVec 64)
    (preBody : SepProp) (postBody : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := fstatatStack
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = emptyStrAddr ∧ rb.x2 = statbuf ∧ rb.x3 = 0x1000#64⌝ ∗
    preBody
  post := fun _ rb' => postBody rb'.x0

#derive_abi_frames fstatatEmptyPathSpec

theorem musl_fstat_nonneg_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fstatatStack : Nat) (fd32 : BitVec 32) (statbuf : BitVec 64)
    (preBody : SepProp) (postBody : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded fstatAtom pl)
    (hfstatat : AbiCallOk onExit (pl.symAddr "__fstatat") ctx
      (fstatatEmptyPathSpec fstatatStack fd32 (pl.atomAddr fstat_str1_8AtomId) statbuf preBody postBody))
    (hven14 : pl.veneerAt fstatAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.atomAddr fstatAtom.id) ctx
      (muslFstatNonNegSpec fstatatStack fd32 statbuf preBody postBody) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslFstatNonNegSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = fd32 ∧ fd32.slt 0#32 = false ∧ rb0.x1 = statbuf⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp fstatatStack ∗ preBody))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hnn, hst⟩ => ?_)
  sym_branch hneg
  · exfalso
    have hmsb : (rb0.x0.truncate 32).msb = false := by
      rw [hfd]; simpa [BitVec.slt_zero_eq_msb] using hnn
    have hbit : rb0.x0.getLsbD 31 = false := by
      have : (rb0.x0.truncate 32).getLsbD 31 = false := by
        rwa [BitVec.msb_eq_getLsbD_last] at hmsb
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth] using this
    bv_solve
  · sym_steps
    sym_step
    let rb1 : MachineRegs :=
      { rb0 with x1 := pl.atomAddr fstat_str1_8AtomId, x2 := rb0.x1, x3 := 0x1000#64 }
    have htail := AbiCallOk.def_iff.mp hfstatat rb1 fstatatStack hsp (Nat.le_refl _)
    dsimp only [fstatatEmptyPathSpec] at htail
    refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) htail)
    · refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp fstatatStack ∗ (emp ∗ preBody)) ?_
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (pure_intro ⟨hfd, rfl, hst, rfl⟩) Entails.rfl)))
    · refine sepConj_mono Entails.rfl (sepExists_mono fun rb2 => ?_)
      exact sepConj_mono (pure_elim fun hcs => pure_intro (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))
        Entails.rfl

@[fn_spec "fstat"]
theorem musl_fstat_nonneg_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fstatatStack : Nat) (fd32 : BitVec 32) (statbuf : BitVec 64)
    (preBody : SepProp) (postBody : BitVec 64 → SepProp)
    (hsym : pl.symAddr "fstat" = pl.atomAddr fstatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded fstatAtom pl)
    (hfstatat : AbiCallOk onExit (pl.symAddr "__fstatat") ctx
      (fstatatEmptyPathSpec fstatatStack fd32 (pl.atomAddr fstat_str1_8AtomId) statbuf preBody postBody))
    (hven14 : pl.veneerAt fstatAtom.id 0x14 = none) :
    AbiCallOk onExit (pl.symAddr "fstat") ctx
      (muslFstatNonNegSpec fstatatStack fd32 statbuf preBody postBody) := by
  rw [hsym]
  exact musl_fstat_nonneg_atom_ok fstatatStack fd32 statbuf preBody postBody hcode hfstatat hven14

/-! ## 4. `__lseek` / `lseek` (`20 B`) -/

/-- Contract for `lseek(fd, offset, whence)` on an open local file (`stackNeed := 32`). -/
@[expose] def muslLseekFileSpec (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (base : Nat) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧
      0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      desc.kind = .localFile ∧
      lseekBaseOffset entries desc (rb.x2.truncate 32) = some base ∧
      0 ≤ (base : Int) + rb.x1.toInt ∧
      (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)⌝ ∗
    fdOwn fd .full desc ∗
    fsEntries dqFs entries
  post := fun rb rb' =>
    let newPos := ((base : Int) + rb.x1.toInt).toNat
    ⌜rb'.x0 = BitVec.ofNat 64 newPos⌝ ∗
    fdOwn fd .full { desc with offset := newPos } ∗
    fsEntries dqFs entries

#derive_abi_frames muslLseekFileSpec

theorem musl_lseek_file_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (base : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded lseekAtom pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hven10 : pl.veneerAt lseekAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.atomAddr lseekAtom.id) ctx
      (muslLseekFileSpec fd dqFs desc entries base) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslLseekFileSpec]
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).zeroExtend 64 = fd ∧
        0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        desc.kind = .localFile ∧
        lseekBaseOffset entries desc (rb0.x2.truncate 32) = some base ∧
        0 ≤ (base : Int) + rb0.x1.toInt ∧
        (base : Int) + rb0.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hfd, hpos, hlt, hkind, hbase, hnn, hmax⟩ => ?_)
  sym_steps
  refine Reaches.mono_pre (by sep_perm)
    (reaches_with_svc0 (atom := lseekAtom) (pl := pl) (off := 0xc) hcode (hcont := fun halign => ?_))
  let rb_svc : MachineRegs :=
    { rb0 with
      x0 := rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
      x2 := rb0.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb0.x2.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
      x8 := 62#64 }
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  rw [hsimd_eq]
  have hrb_eq :
      (MachineRegs.mk rb_svc.x0 rb0.x1 rb_svc.x2 rb0.x3 rb0.x4 rb0.x5 rb0.x6 rb0.x7 62#64 rb0.x9 rb0.x10 rb0.x11
        rb0.x12 rb0.x13 rb0.x14 rb0.x15 rb0.x16 rb0.x17 rb0.x18 rb0.x19 rb0.x20 rb0.x21 rb0.x22 rb0.x23
        rb0.x24 rb0.x25 rb0.x26 rb0.x27 rb0.x28 rb0.x29 rb0.x30 rb0.sp rb0.pstate rb0.fpsr rb0.simd) =
      rb_svc := rfl
  rw [hrb_eq]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_lseek_file_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr lseekAtom.id + 12#64) (leBytes32 svc0InstrWord))
      (rb := rb_svc)
      (dqFs := dqFs)
      (entries := entries)
      (R := ctx ∗ StackBelow rb0.sp 32)
      (hcode := sepConj_elim_right _ _)
      (halign := halign)
      (hnr := rfl)
      (hfd := by dsimp only [rb_svc]; rw [sxtw64_truncate32]; exact hfd)
      (hfd_pos := hpos)
      (hfd_lt := hlt)
      (hkind := hkind)
      (hbase := by dsimp only [rb_svc]; rw [sxtw64_truncate32]; exact hbase)
      (hnew_nonneg := hnn)
      (hnew_lt := hmax)
      ?_)
  intro newPos
  rw [show pl.atomAddr lseekAtom.id + 12#64 + 4#64 = pl.atomAddr lseekAtom.id + 16#64 by bv_solve]
  have hcode_c : (ctx ∗ codeAt (pl.atomAddr lseekAtom.id + 12#64) (leBytes32 svc0InstrWord) ∗ ctx) ⊢
      CodeAtomLoaded lseekAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hlt_thresh : BitVec.ofNat 64 newPos < syscallErrThreshold := by
    have hnp : newPos < FS_SAFE_MAX_FILESIZE := by dsimp only [newPos, rb_svc]; omega
    unfold syscallErrThreshold FS_SAFE_MAX_FILESIZE at *
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  sym_step
  let rb1 : MachineRegs := { rb_svc with x0 := BitVec.ofNat 64 newPos }
  have htail := AbiCallOk.def_iff.mp hret rb1 32 hsp (Nat.le_refl _)
  dsimp only [syscallRetOkSpec] at htail
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_)
    (Reaches.frame (fdOwn fd .full { desc with offset := newPos } ∗ fsEntries dqFs entries) htail))
  · refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp 32 ∗
        fdOwn fd .full { desc with offset := newPos } ∗ fsEntries dqFs entries) ∗ _) ?_
    refine Entails.trans (sepConj_mono (pure_intro (show rb1.x0 < syscallErrThreshold from hlt_thresh))
      (sepConj_elim_left _ _)) (by sep_perm)
  · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb2 => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜CalleeSavedPreserved rb1 rb2⌝ ∗ regsOwn rb2 ∗ StackBelow rb0.sp 32 ∗
        ⌜rb2.x0 = BitVec.ofNat 64 newPos⌝ ∗
        fdOwn fd .full { desc with offset := newPos } ∗ fsEntries dqFs entries) ?_
    exact sepConj_mono (pure_elim fun hcs => pure_intro (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))
      Entails.rfl

@[fn_spec "lseek"]
theorem musl_lseek_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (entries : FsPath → Option FsEntry) (base : Nat)
    (hsym : pl.symAddr "lseek" = pl.atomAddr lseekAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded lseekAtom pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hven10 : pl.veneerAt lseekAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.symAddr "lseek") ctx
      (muslLseekFileSpec fd dqFs desc entries base) := by
  rw [hsym]
  exact musl_lseek_file_atom_ok fd dqFs desc entries base hcode hret hven10

/-! ## 5. `isatty` (`84 B`) -/

/-- Contract for `isatty(fd)` on a local file (returns `0`, preserves `ErrnoOwn`). -/
@[expose] def muslIsattyFileSpec (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).slt 0#32 = false ∧
      (rb.x0.truncate 32).zeroExtend 64 = fd ∧
      entry.kind = .localFile⌝ ∗
    ErrnoOwn ∗
    fdOwn fd dq entry
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = 0#32⌝ ∗
    ErrnoOwn ∗
    fdOwn fd dq entry

#derive_abi_frames muslIsattyFileSpec

theorem musl_isatty_file_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry)
    (hcode : ctx ⊢ CodeAtomLoaded isattyAtom pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (herrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocationSpec tp))
    (hven1c : pl.veneerAt isattyAtom.id 0x1c = none)
    (hven24 : pl.veneerAt isattyAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.atomAddr isattyAtom.id) ctx
      (muslIsattyFileSpec fd dq entry) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslIsattyFileSpec]
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).slt 0#32 = false ∧
        (rb0.x0.truncate 32).zeroExtend 64 = fd ∧
        entry.kind = .localFile⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 64 ∗ ErrnoOwn ∗ fdOwn fd dq entry))
    (by sep_perm) (Reaches.pure_left fun ⟨hnn, hfd, hkind⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  refine Reaches.mono_pre (by sep_perm)
    (reaches_with_svc0 (atom := isattyAtom) (pl := pl) (off := 0x18) hcode (hcont := fun halign => ?_))
  let rb_svc : MachineRegs :=
    { rb0 with
      x0 := rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
      x1 := 0x5413#64,
      x2 := rb0.sp - 32#64 + 24#64,
      x8 := 29#64,
      x29 := rb0.sp - 32#64,
      sp := rb0.sp - 32#64 }
  have hsimd_eq :
      (SimdRegs.mk rb0.simd.v0 rb0.simd.v1 rb0.simd.v2 rb0.simd.v3 rb0.simd.v4 rb0.simd.v5 rb0.simd.v6 rb0.simd.v7
        rb0.simd.v8 rb0.simd.v9 rb0.simd.v10 rb0.simd.v11 rb0.simd.v12 rb0.simd.v13 rb0.simd.v14 rb0.simd.v15
        rb0.simd.v16 rb0.simd.v17 rb0.simd.v18 rb0.simd.v19 rb0.simd.v20 rb0.simd.v21 rb0.simd.v22 rb0.simd.v23
        rb0.simd.v24 rb0.simd.v25 rb0.simd.v26 rb0.simd.v27 rb0.simd.v28 rb0.simd.v29 rb0.simd.v30 rb0.simd.v31) =
      rb0.simd := rfl
  rw [hsimd_eq]
  have hrb_eq :
      (MachineRegs.mk rb_svc.x0 21523#64 (rb0.sp - 32#64 + 24#64) rb0.x3 rb0.x4 rb0.x5 rb0.x6 rb0.x7 29#64
        rb0.x9 rb0.x10 rb0.x11 rb0.x12 rb0.x13 rb0.x14 rb0.x15 rb0.x16 rb0.x17 rb0.x18 rb0.x19 rb0.x20 rb0.x21
        rb0.x22 rb0.x23 rb0.x24 rb0.x25 rb0.x26 rb0.x27 rb0.x28 (rb0.sp - 32#64) rb0.x30 (rb0.sp - 32#64)
        rb0.pstate rb0.fpsr rb0.simd) =
      rb_svc := rfl
  rw [hrb_eq]
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_ioctl_file_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr isattyAtom.id + 24#64) (leBytes32 svc0InstrWord))
      (rb := rb_svc)
      (fd := fd)
      (dq := dq)
      (R := ctx ∗ ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64 + 16#64) 16 ∗ StackBelow (rb0.sp - 32#64) 32 ∗ ErrnoOwn)
      (hcode := sepConj_elim_right _ _)
      (halign := halign)
      (hnr := rfl)
      (hnonneg := by dsimp only [rb_svc]; rw [sxtw64_truncate32]; exact hnn)
      (hfd := by dsimp only [rb_svc]; rw [sxtw64_truncate32]; exact hfd)
      (hkind := hkind)
      (hcmd := by dsimp only [rb_svc]; decide)
      ?_)
  rw [show pl.atomAddr isattyAtom.id + 24#64 + 4#64 = pl.atomAddr isattyAtom.id + 28#64 by bv_solve]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn { rb_svc with x0 := -ENOTTY } ∗ fdOwn fd dq entry ∗
      ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsToUninit (rb0.sp - 32#64 + 16#64) 16 ∗ StackBelow (rb0.sp - 32#64) 32 ∗ ErrnoOwn)
    (Entails.trans (by sep_perm : _ ⊢
      (ctx ∗ regsOwn { rb_svc with x0 := -ENOTTY } ∗ fdOwn fd dq entry ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 32#64 + 16#64) 16 ∗ StackBelow (rb0.sp - 32#64) 32 ∗ ErrnoOwn) ∗ _)
      (sepConj_elim_left _ _))
    ?_
  sym_call (hret)
  refine Reaches.mono_pre
    (P' := ⌜rb_ret.x0 = (if (-ENOTTY : BitVec 64) < syscallErrThreshold then -ENOTTY else -1#64)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  have hnot_lt : ((-ENOTTY : BitVec 64) < syscallErrThreshold) = false := by decide
  simp only [hnot_lt, Bool.false_eq_true, ↓reduceIte] at h_ret
  dsimp only [ErrnoOwn]
  refine Reaches.mono_pre
    (P' := (∃ₛ tp', ∃ₛ err, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full err) ∗ _)
    (by sep_perm)
    (Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun tp' =>
      Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun err => ?_)))
  sym_branch h0
  · exfalso; rw [h_ret] at h0; bv_solve
  · have hcode_tp : ctx ∗ tpidrOwn .discarded tp' ⊢ CodeAtomLoaded isattyAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herrno tp')
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp' - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
    rw [← h_ret_1]
    sym_steps
    sym_branch hebadf
    · sym_steps
      sym_stack_free
      sym_ret!
      · rw [h_ret_1]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ tp')
        refine Entails.trans ?_ (sepExists_intro _ err)
        exact Entails.trans (by sep_perm : _ ⊢ (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full err) ∗ _)
          (sepConj_elim_left _ _)
    · sym_steps
      sym_stack_free
      sym_ret!
      · rw [h_ret_1]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ tp')
        refine Entails.trans ?_ (sepExists_intro _ 25#32)
        exact Entails.trans (by sep_perm : _ ⊢ (tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full 25#32) ∗ _)
          (sepConj_elim_left _ _)

@[fn_spec "isatty"]
theorem musl_isatty_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry)
    (hsym : pl.symAddr "isatty" = pl.atomAddr isattyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded isattyAtom pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (herrno : ∀ tp, AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocationSpec tp))
    (hven1c : pl.veneerAt isattyAtom.id 0x1c = none)
    (hven24 : pl.veneerAt isattyAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "isatty") ctx
      (muslIsattyFileSpec fd dq entry) := by
  rw [hsym]
  exact musl_isatty_file_atom_ok fd dq entry hcode hret herrno hven1c hven24

end

end VerifiedLibraries.MuslRust
