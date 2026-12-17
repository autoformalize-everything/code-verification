/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `FILE` Struct Invariant & Wave-0 Stdio / Runtime Leaves

Defines the per-field separation-logic representation `muslFilePtsTo` of musl 1.2.5's
232-byte (`0xe8`) AArch64 `struct _IO_FILE`, matching musl's `ldp`/`stp` field pairs,
together with machine-code proofs of 10 Wave-0 stdio & runtime leaves:
- `aio_close` (1 insn), `unlist_locked_file` (1 insn), `__cxa_finalize` (1 insn),
  `malloc_allzerop` (2 insns)
- `__fseterr` (4 insns), `__fpending` (8 insns), `__shlim` (11 insns),
  `__towrite` (18 insns), `setvbuf` (27 insns), `__ofl_add` (15 insns)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Musl 1.2.5 `struct _IO_FILE` Layout & Pure Transitions -/

public section

/-- Musl `FILE` flag bitmasks (`src/internal/stdio_impl.h`). -/
@[expose] def muslF_PERM : BitVec 32 := 0x01#32
@[expose] def muslF_NORD : BitVec 32 := 0x04#32
@[expose] def muslF_NOWR : BitVec 32 := 0x08#32
@[expose] def muslF_EOF  : BitVec 32 := 0x10#32
@[expose] def muslF_ERR  : BitVec 32 := 0x20#32
@[expose] def muslF_SVB  : BitVec 32 := 0x40#32
@[expose] def muslF_APP  : BitVec 32 := 0x80#32

/-- Standard `setvbuf` buffering modes (`<stdio.h>`). -/
@[expose] def muslIOFBF : BitVec 32 := 0#32
@[expose] def muslIOLBF : BitVec 32 := 1#32
@[expose] def muslIONBF : BitVec 32 := 2#32

/-- Field-by-field model of musl 1.2.5's 232-byte (`0xe8`) AArch64 `struct _IO_FILE`. -/
structure MuslFileState where
  flags       : BitVec 32
  pad0        : BitVec 32 := 0#32
  rpos        : BitVec 64
  rend        : BitVec 64
  closeFn     : BitVec 64
  wend        : BitVec 64
  wpos        : BitVec 64
  mustbezero1 : BitVec 64 := 0#64
  wbase       : BitVec 64
  readFn      : BitVec 64
  writeFn     : BitVec 64
  seekFn      : BitVec 64
  buf         : BitVec 64
  bufSize     : BitVec 64
  prev        : BitVec 64 := 0#64
  next        : BitVec 64 := 0#64
  fd          : BitVec 32
  pipePid     : BitVec 32 := 0#32
  lockcount   : BitVec 64 := 0#64
  mode        : BitVec 32 := 0#32
  lock        : BitVec 32 := 0xffffffff#32  -- `< 0` for single-threaded fast path
  lbf         : BitVec 32 := 0xffffffff#32  -- `-1` full/unbuf, `10` (`'\n'`) line-buffered
  pad1        : BitVec 32 := 0#32
  cookie      : BitVec 64 := 0#64
  off         : BitVec 64 := 0#64
  getlnBuf    : BitVec 64 := 0#64
  mustbezero2 : BitVec 64 := 0#64
  shend       : BitVec 64 := 0#64
  shlim       : BitVec 64 := 0#64
  shcnt       : BitVec 64 := 0#64
  prevLocked  : BitVec 64 := 0#64
  nextLocked  : BitVec 64 := 0#64
  locale      : BitVec 64 := 0#64

/-- Per-field separation-logic ownership of musl's 232-byte `struct _IO_FILE` at `f`.
    16-byte pairs (`+0x08`, `+0x20`, `+0x58`, `+0xc0`) match musl's `ldp`/`stp` accesses. -/
@[expose] def muslFilePtsTo (f : BitVec 64) (dq : Dfrac) (st : MuslFileState) : SepProp :=
  ptsTo f dq (leBytes32 st.flags) ∗
  ptsTo (f + 0x04#64) dq (leBytes32 st.pad0) ∗
  ptsTo (f + 0x08#64) dq (leBytes64 st.rpos ++ leBytes64 st.rend) ∗
  ptsTo (f + 0x18#64) dq (leBytes64 st.closeFn) ∗
  ptsTo (f + 0x20#64) dq (leBytes64 st.wend ++ leBytes64 st.wpos) ∗
  ptsTo (f + 0x30#64) dq (leBytes64 st.mustbezero1) ∗
  ptsTo (f + 0x38#64) dq (leBytes64 st.wbase) ∗
  ptsTo (f + 0x40#64) dq (leBytes64 st.readFn) ∗
  ptsTo (f + 0x48#64) dq (leBytes64 st.writeFn) ∗
  ptsTo (f + 0x50#64) dq (leBytes64 st.seekFn) ∗
  ptsTo (f + 0x58#64) dq (leBytes64 st.buf ++ leBytes64 st.bufSize) ∗
  ptsTo (f + 0x68#64) dq (leBytes64 st.prev) ∗
  ptsTo (f + 0x70#64) dq (leBytes64 st.next) ∗
  ptsTo (f + 0x78#64) dq (leBytes32 st.fd) ∗
  ptsTo (f + 0x7c#64) dq (leBytes32 st.pipePid) ∗
  ptsTo (f + 0x80#64) dq (leBytes64 st.lockcount) ∗
  ptsTo (f + 0x88#64) dq (leBytes32 st.mode) ∗
  ptsTo (f + 0x8c#64) dq (leBytes32 st.lock) ∗
  ptsTo (f + 0x90#64) dq (leBytes32 st.lbf) ∗
  ptsTo (f + 0x94#64) dq (leBytes32 st.pad1) ∗
  ptsTo (f + 0x98#64) dq (leBytes64 st.cookie) ∗
  ptsTo (f + 0xa0#64) dq (leBytes64 st.off) ∗
  ptsTo (f + 0xa8#64) dq (leBytes64 st.getlnBuf) ∗
  ptsTo (f + 0xb0#64) dq (leBytes64 st.mustbezero2) ∗
  ptsTo (f + 0xb8#64) dq (leBytes64 st.shend) ∗
  ptsTo (f + 0xc0#64) dq (leBytes64 st.shlim ++ leBytes64 st.shcnt) ∗
  ptsTo (f + 0xd0#64) dq (leBytes64 st.prevLocked) ∗
  ptsTo (f + 0xd8#64) dq (leBytes64 st.nextLocked) ∗
  ptsTo (f + 0xe0#64) dq (leBytes64 st.locale)

/-- Pure state transition of `__shlim(f, lim)`. -/
@[expose] def shlimState (st : MuslFileState) (lim : BitVec 64) : MuslFileState :=
  let shend' :=
    if lim = 0#64 then st.rend
    else if BitVec.slt lim (st.rend - st.rpos) then st.rpos + lim
    else st.rend
  { st with shlim := lim, shcnt := st.buf - st.rpos, shend := shend' }

/-- Pure state transition and return code of `setvbuf(f, buf, type, size)`. -/
@[expose] def setvbufState (st : MuslFileState) (bufPtr : BitVec 64)
    (btype : BitVec 32) (size : BitVec 64) : MuslFileState × BitVec 64 :=
  if btype = muslIONBF then
    ({ st with lbf := 0xffffffff#32, bufSize := 0#64, flags := st.flags ||| muslF_SVB }, 0#64)
  else if btype = muslIOFBF ∨ btype = muslIOLBF then
    let useBuf := bufPtr ≠ 0#64 ∧ 8 ≤ size.toNat
    let buf' := if useBuf then bufPtr + 8#64 else st.buf
    let sz'  := if useBuf then size - 8#64 else st.bufSize
    let lbf' := if btype = muslIOLBF ∧ sz' ≠ 0#64 then 10#32 else 0xffffffff#32
    ({ st with buf := buf', bufSize := sz', lbf := lbf', flags := st.flags ||| muslF_SVB }, 0#64)
  else
    ({ st with lbf := 0xffffffff#32 }, 0xffffffff#64)

/-- Pure state transition and return code of `__towrite(f)`. -/
@[expose] def towriteState (st : MuslFileState) : MuslFileState × BitVec 64 :=
  let mode' := (st.mode - 1#32) ||| st.mode
  if (st.flags &&& muslF_NOWR) ≠ 0#32 then
    ({ st with mode := mode', flags := st.flags ||| muslF_ERR }, 0xffffffff#64)
  else
    ({ st with mode := mode', rpos := 0#64, rend := 0#64,
               wbase := st.buf, wpos := st.buf, wend := st.buf + st.bufSize }, 0#64)

/-! ## 2. Public `AbiSpec` Contracts -/

/-- `AbiSpec` for no-op void/dummy stubs (`aio_close`, `unlist_locked_file`, `__cxa_finalize`). -/
@[expose] def noopVoidSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ _ := emp

/-- `AbiSpec` for `malloc_allzerop(p) -> int` (always returns `0`). -/
@[expose] def mallocAllzeropSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = 0#64⌝

/-- `AbiSpec` for `__fseterr(f)` (sets `F_ERR = 0x20` in `f->flags`). -/
@[expose] def fseterrSpec (f : BitVec 64) (flags : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = f⌝ ∗ ptsTo f .full (leBytes32 flags)
  post _ _ := ptsTo f .full (leBytes32 (flags ||| muslF_ERR))

/-- `AbiSpec` for `__fpending(f) -> size_t` (`wend == 0 ? 0 : wpos - wbase`). -/
@[expose] def fpendingSpec (f : BitVec 64) (dq : Dfrac) (wend wpos wbase : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo (f + 0x20#64) dq (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x38#64) dq (leBytes64 wbase)
  post _ rb' :=
    ⌜rb'.x0 = if wend = 0#64 then 0#64 else wpos - wbase⌝ ∗
    ptsTo (f + 0x20#64) dq (leBytes64 wend ++ leBytes64 wpos) ∗
    ptsTo (f + 0x38#64) dq (leBytes64 wbase)

/-- `AbiSpec` for `__shlim(f, lim)` over a full `MuslFileState`. -/
@[expose] def shlimSpec (f : BitVec 64) (st : MuslFileState) (lim : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = f ∧ rb.x1 = lim⌝ ∗ muslFilePtsTo f .full st
  post _ _ := muslFilePtsTo f .full (shlimState st lim)

/-- `AbiSpec` for `setvbuf(f, buf, type, size) -> int` over a full `MuslFileState`. -/
@[expose] def setvbufSpec (f : BitVec 64) (st : MuslFileState)
    (bufPtr : BitVec 64) (btype : BitVec 32) (size : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ rb.x1 = bufPtr ∧ BitVec.truncate 32 rb.x2 = btype ∧ rb.x3 = size⌝ ∗
    muslFilePtsTo f .full st
  post _ rb' :=
    let res := setvbufState st bufPtr btype size
    ⌜rb'.x0 = res.2⌝ ∗ muslFilePtsTo f .full res.1

/-- `AbiSpec` for `__towrite(f) -> int` over a full `MuslFileState`. -/
@[expose] def towriteSpec (f : BitVec 64) (st : MuslFileState) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = f⌝ ∗ muslFilePtsTo f .full st
  post _ rb' :=
    let res := towriteState st
    ⌜rb'.x0 = res.2⌝ ∗ muslFilePtsTo f .full res.1

/-- `AbiSpec` for `__ofl_lock() -> FILE **` returning the head-pointer slot address. -/
@[expose] def oflLockSpec (headSlot : BitVec 64) (R : SepProp) (stackNeed : Nat := 16) : AbiSpec where
  stackNeed := stackNeed
  pre _ := R
  post _ rb' := ⌜rb'.x0 = headSlot⌝ ∗ R

/-- `AbiSpec` for `__ofl_unlock()`. -/
@[expose] def oflUnlockSpec (R : SepProp) : AbiSpec where
  stackNeed := 0
  pre _ := R
  post _ _ := R

/-- `AbiSpec` for `__ofl_add(f) -> FILE *` prepending `f` to the open-file list at `headSlot`. -/
@[expose] def oflAddSpec (f headSlot oldHead oldNext oldHeadPrev : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo headSlot .full (leBytes64 oldHead) ∗
    ptsTo (f + 0x70#64) .full (leBytes64 oldNext) ∗
    (if oldHead = 0#64 then emp else ptsTo (oldHead + 0x68#64) .full (leBytes64 oldHeadPrev))
  post _ rb' :=
    ⌜rb'.x0 = f⌝ ∗
    ptsTo headSlot .full (leBytes64 f) ∗
    ptsTo (f + 0x70#64) .full (leBytes64 oldHead) ∗
    (if oldHead = 0#64 then emp else ptsTo (oldHead + 0x68#64) .full (leBytes64 f))

end

/-! ## 3. Helper Lemmas -/

private theorem leBytes32_len_f (v : BitVec 32) : (leBytes32 v).length = 4 := by simp [leBytes32]
private theorem leBytes64_len_f (v : BitVec 64) : (leBytes64 v).length = 8 := by simp [leBytes64]

private theorem trunc32_or_imm (a : BitVec 32) (m : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| m) = a ||| BitVec.truncate 32 m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem writeSlice_pair_hi (a b c : BitVec 64) :
    writeSlice (leBytes64 a ++ leBytes64 b) 8 (leBytes64 c) = leBytes64 a ++ leBytes64 c := by
  simp [writeSlice, leBytes64]

/-! ## 4. Machine-Code Proofs of Wave-0 Leaves -/

private theorem aio_close_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr aio_closeAtom.id)
      (CodeAtomLoaded aio_closeAtom pl) noopVoidSpec := by
  intro rb0 cap hsp hcap
  dsimp only [noopVoidSpec]
  sym_ret

private theorem unlist_locked_file_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr unlist_locked_fileAtom.id)
      (CodeAtomLoaded unlist_locked_fileAtom pl) noopVoidSpec := by
  intro rb0 cap hsp hcap
  dsimp only [noopVoidSpec]
  sym_ret

private theorem cxa_finalize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cxa_finalizeAtom.id)
      (CodeAtomLoaded cxa_finalizeAtom pl) noopVoidSpec := by
  intro rb0 cap hsp hcap
  dsimp only [noopVoidSpec]
  sym_ret

private theorem malloc_allzerop_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr malloc_allzeropAtom.id)
      (CodeAtomLoaded malloc_allzeropAtom pl) mallocAllzeropSpec := by
  intro rb0 cap hsp hcap
  dsimp only [mallocAllzeropSpec]
  sym_steps
  sym_ret

public theorem fseterr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr fseterrAtom.id)
      (CodeAtomLoaded fseterrAtom pl) (fseterrSpec f flags) := by
  intro rb0 cap hsp hcap
  dsimp only [fseterrSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen : (leBytes32 flags).length = 4 := leBytes32_len_f flags
  rw [← hx0]
  sym_steps
  rw [trunc32_or_imm]
  sym_ret

public theorem fpending_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (dq : Dfrac) (wend wpos wbase : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr fpendingAtom.id)
      (CodeAtomLoaded fpendingAtom pl) (fpendingSpec f dq wend wpos wbase) := by
  intro rb0 cap hsp hcap
  dsimp only [fpendingSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen16 : (leBytes64 wend ++ leBytes64 wpos).length = 16 := by simp [leBytes64]
  have hlen8 : (leBytes64 wbase).length = 8 := leBytes64_len_f wbase
  rw [← hx0]
  sym_steps
  sym_branch
  · -- cbz x1 taken: wend = 0
    have hw0 : wend = 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    simp only [hw0, ↓reduceIte]
    sym_ret
  · -- cbz x1 not taken: wend ≠ 0
    have hwne : wend ≠ 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    simp only [hwne, ↓reduceIte]
    sym_ret

public theorem shlim_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (st : MuslFileState) (lim : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr shlimAtom.id)
      (CodeAtomLoaded shlimAtom pl) (shlimSpec f st lim) := by
  intro rb0 cap hsp hcap
  dsimp only [shlimSpec, muslFilePtsTo]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ rb0.x1 = lim⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hlen_rp : (leBytes64 st.rpos ++ leBytes64 st.rend).length = 16 := by simp [leBytes64]
  have hlen_buf : (leBytes64 st.buf ++ leBytes64 st.bufSize).length = 16 := by simp [leBytes64]
  have hlen_sh : (leBytes64 st.shlim ++ leBytes64 st.shcnt).length = 16 := by simp [leBytes64]
  have hlen_se : (leBytes64 st.shend).length = 8 := leBytes64_len_f st.shend
  rw [← hx0, ← hx1]
  sym_steps
  sym_branch
  · -- cbz x1 taken: lim = 0
    have hl0 : rb0.x1 = 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    dsimp only [shlimState]
    simp only [hl0, ↓reduceIte]
    sym_ret
  · -- cbz x1 not taken: lim ≠ 0
    have hlne : rb0.x1 ≠ 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    dsimp only [shlimState]
    simp only [hlne, ↓reduceIte]
    sym_ret

public theorem towrite_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (st : MuslFileState) :
    AbiCallOk onExit (pl.atomAddr towriteAtom.id)
      (CodeAtomLoaded towriteAtom pl) (towriteSpec f st) := by
  intro rb0 cap hsp hcap
  dsimp only [towriteSpec, muslFilePtsTo]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen_fl : (leBytes32 st.flags).length = 4 := leBytes32_len_f st.flags
  have hlen_md : (leBytes32 st.mode).length = 4 := leBytes32_len_f st.mode
  have hlen_rp : (leBytes64 st.rpos ++ leBytes64 st.rend).length = 16 := by simp [leBytes64]
  have hlen_wp : (leBytes64 st.wend ++ leBytes64 st.wpos).length = 16 := by simp [leBytes64]
  have hlen_wb : (leBytes64 st.wbase).length = 8 := leBytes64_len_f st.wbase
  have hlen_bf : (leBytes64 st.buf ++ leBytes64 st.bufSize).length = 16 := by simp [leBytes64]
  rw [← hx0]
  sym_steps
  rw [trunc32_or_imm]
  have hmode_eq : st.mode - BitVec.truncate 32 1#64 ||| BitVec.truncate 32 (BitVec.zeroExtend 64 st.mode) =
      (st.mode - 1#32) ||| st.mode := by
    rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 st.mode) = st.mode by bv_omega]; rfl
  rw [hmode_eq]
  sym_branch
  · -- tbnz w3, #3 taken: F_NOWR set -> set F_ERR, return -1
    have hnowr : (st.flags &&& muslF_NOWR) ≠ 0#32 := by
      unfold muslF_NOWR
      intro h0
      have h3 : st.flags.getLsbD 3 = true := by
        simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hbr
      have := congrArg (fun v : BitVec 32 => v.getLsbD 3) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h3, Bool.true_and] at this
      exact absurd this (by decide)
    clear hbr
    sym_steps
    rw [trunc32_or_imm]
    have hres : towriteState st =
        ({ st with mode := (st.mode - 1#32) ||| st.mode, flags := st.flags ||| muslF_ERR }, 0xffffffff#64) := by
      simp [towriteState, hnowr]
    rw [hres]
    sym_ret
  · -- tbnz w3, #3 not taken: writable -> init write pointers, return 0
    have hwr : (st.flags &&& muslF_NOWR) = 0#32 := by
      unfold muslF_NOWR
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi3 : i = 3
      · subst hi3
        simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 3 < 64 by decide, decide_true, Bool.true_and] at hbr
        rw [hbr]; rfl
      · have h0 : (0x08#32 : BitVec 32).getLsbD i = false := by
          have : ∀ j : Fin 32, j.val ≠ 3 → (0x08#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨i, hi⟩ hi3
        simp [h0]
    clear hbr
    sym_steps
    have hres : towriteState st =
        ({ st with mode := (st.mode - 1#32) ||| st.mode, rpos := 0#64, rend := 0#64,
                   wbase := st.buf, wpos := st.buf, wend := st.buf + st.bufSize }, 0#64) := by
      simp [towriteState, hwr]
    rw [hres]
    sym_ret

public theorem setvbuf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (st : MuslFileState) (bufPtr : BitVec 64) (btype : BitVec 32) (size : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr setvbufAtom.id)
      (CodeAtomLoaded setvbufAtom pl) (setvbufSpec f st bufPtr btype size) := by
  intro rb0 cap hsp hcap
  dsimp only [setvbufSpec, muslFilePtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = bufPtr ∧ BitVec.truncate 32 rb0.x2 = btype ∧ rb0.x3 = size⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3⟩ => ?_)
  have hlen_fl : (leBytes32 st.flags).length = 4 := leBytes32_len_f st.flags
  have hlen_lbf : (leBytes32 st.lbf).length = 4 := leBytes32_len_f st.lbf
  have hlen_bf : (leBytes64 st.buf ++ leBytes64 st.bufSize).length = 16 := by simp [leBytes64]
  rw [← hx0, ← hx1, ← hx3]
  sym_steps
  sym_branch
  · -- btype == 2 (_IONBF)
    have ht2 : btype = muslIONBF := by
      unfold muslIONBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    try rw [writeSlice_pair_hi]
    rw [trunc32_or_imm]
    dsimp only [setvbufState]
    simp only [ht2, ↓reduceIte]
    sym_ret
  · -- btype ≠ 2
    have hnt2 : btype ≠ muslIONBF := by
      unfold muslIONBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
    clear hbr
    sym_steps
    sym_branch
    · -- b.hi taken: btype > 1 (so neither 0 nor 1) -> return -1
      have hgt1 : ¬(btype = muslIOFBF ∨ btype = muslIOLBF) := by
        unfold muslIOFBF muslIOLBF
        rw [← hx2]
        rintro (h | h) <;> simp [h] at hbr
      clear hbr
      dsimp only [setvbufState]
      simp only [hnt2, hgt1, ↓reduceIte]
      sym_ret
    · -- btype = 0 (_IOFBF) or btype = 1 (_IOLBF)
      have h01 : btype = muslIOFBF ∨ btype = muslIOLBF := by
        unfold muslIOFBF muslIOLBF
        have hle : (BitVec.truncate 32 rb0.x2).toNat ≤ 1 := by
          simp only [decide_eq_false_iff_not] at hbr; bv_omega
        rw [← hx2]
        by_cases h0 : BitVec.truncate 32 rb0.x2 = 0#32
        · exact Or.inl h0
        · right; bv_omega
      clear hbr
      sym_steps
      sym_step
      by_cases hbuf0 : rb0.x1 = 0#64
      · simp only [hbuf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        sym_steps
        sym_branch
        · -- btype == 1 (_IOLBF)
          have ht1 : btype = muslIOLBF := by
            unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
          clear hbr
          sym_steps
          sym_branch
          · -- bufSize == 0 -> lbf stays -1
            have hsz0 : st.bufSize = 0#64 := by simpa [beq_iff_eq] using hbr
            clear hbr
            sym_steps
            rw [trunc32_or_imm]
            have hres : setvbufState st 0#64 btype rb0.x3 =
                ({ st with lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
              simp [setvbufState, ht1, hsz0, muslIOLBF, muslIONBF]
            rw [hres]; sym_ret
          · -- bufSize ≠ 0 -> lbf := 10
            have hszne : st.bufSize ≠ 0#64 := by simpa [beq_iff_eq] using hbr
            clear hbr
            sym_steps
            rw [trunc32_or_imm]
            have hres : setvbufState st 0#64 btype rb0.x3 =
                ({ st with lbf := 10#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
              simp [setvbufState, ht1, hszne, muslIOLBF, muslIONBF]
            rw [hres]; sym_ret
        · -- btype == 0 (_IOFBF)
          have hnt1 : btype ≠ muslIOLBF := by
            unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
          have ht0 : btype = muslIOFBF := h01.resolve_right hnt1
          clear hbr
          sym_steps
          rw [trunc32_or_imm]
          have hres : setvbufState st 0#64 btype rb0.x3 =
              ({ st with lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
            simp [setvbufState, ht0, muslIOFBF, muslIOLBF, muslIONBF]
          rw [hres]; sym_ret
      · simp only [show (rb0.x1 != 0#64) = true from bne_iff_ne.2 hbuf0, ↓reduceIte]
        sym_branch
        · -- b.ls taken: size ≤ 7 (skip buffer update)
          have hnoBuf : ¬(rb0.x1 ≠ 0#64 ∧ 8 ≤ rb0.x3.toNat) := by
            rintro ⟨_, hsz⟩
            simp only [decide_eq_true_eq] at hbr
            bv_omega
          clear hbr
          sym_steps
          sym_branch
          · -- btype == 1 (_IOLBF)
            have ht1 : btype = muslIOLBF := by
              unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
            clear hbr
            sym_steps
            sym_branch
            · -- bufSize == 0 -> lbf stays -1
              have hsz0 : st.bufSize = 0#64 := by simpa [beq_iff_eq] using hbr
              clear hbr
              sym_steps
              rw [trunc32_or_imm]
              have hres : setvbufState st rb0.x1 btype rb0.x3 =
                  ({ st with lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
                simp [setvbufState, ht1, hnoBuf, hsz0, muslIOLBF, muslIONBF]
              rw [hres]; sym_ret
            · -- bufSize ≠ 0 -> lbf := 10
              have hszne : st.bufSize ≠ 0#64 := by simpa [beq_iff_eq] using hbr
              clear hbr
              sym_steps
              rw [trunc32_or_imm]
              have hres : setvbufState st rb0.x1 btype rb0.x3 =
                  ({ st with lbf := 10#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
                simp [setvbufState, ht1, hnoBuf, hszne, muslIOLBF, muslIONBF]
              rw [hres]; sym_ret
          · -- btype == 0 (_IOFBF)
            have hnt1 : btype ≠ muslIOLBF := by
              unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
            have ht0 : btype = muslIOFBF := h01.resolve_right hnt1
            clear hbr
            sym_steps
            rw [trunc32_or_imm]
            have hres : setvbufState st rb0.x1 btype rb0.x3 =
                ({ st with lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
              simp [setvbufState, ht0, hnoBuf, muslIOFBF, muslIOLBF, muslIONBF]
            rw [hres]; sym_ret
        · -- b.ls not taken: buf ≠ 0 ∧ 8 ≤ size -> set buf + 8, size - 8
          have huseBuf : rb0.x1 ≠ 0#64 ∧ 8 ≤ rb0.x3.toNat := by
            refine ⟨hbuf0, ?_⟩
            simp only [decide_eq_false_iff_not] at hbr
            bv_omega
          clear hbr
          sym_steps
          sym_branch
          · -- btype == 1 (_IOLBF)
            have ht1 : btype = muslIOLBF := by
              unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
            clear hbr
            sym_steps
            sym_branch
            · -- size - 8 == 0
              have hsz0 : rb0.x3 - 8#64 = 0#64 := by simpa [beq_iff_eq] using hbr
              clear hbr
              sym_steps
              rw [trunc32_or_imm]
              have hres : setvbufState st rb0.x1 btype rb0.x3 =
                  ({ st with buf := rb0.x1 + 8#64, bufSize := rb0.x3 - 8#64,
                             lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
                simp [setvbufState, ht1, huseBuf, hsz0, muslIOLBF, muslIONBF]
              rw [hres]; sym_ret
            · -- size - 8 ≠ 0
              have hszne : rb0.x3 - 8#64 ≠ 0#64 := by simpa [beq_iff_eq] using hbr
              clear hbr
              sym_steps
              rw [trunc32_or_imm]
              have hres : setvbufState st rb0.x1 btype rb0.x3 =
                  ({ st with buf := rb0.x1 + 8#64, bufSize := rb0.x3 - 8#64,
                             lbf := 10#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
                simp [setvbufState, ht1, huseBuf, hszne, muslIOLBF, muslIONBF]
              rw [hres]; sym_ret
          · -- btype == 0 (_IOFBF)
            have hnt1 : btype ≠ muslIOLBF := by
              unfold muslIOLBF; rw [← hx2]; simpa [beq_iff_eq] using hbr
            have ht0 : btype = muslIOFBF := h01.resolve_right hnt1
            clear hbr
            sym_steps
            rw [trunc32_or_imm]
            have hres : setvbufState st rb0.x1 btype rb0.x3 =
                ({ st with buf := rb0.x1 + 8#64, bufSize := rb0.x3 - 8#64,
                           lbf := 0xffffffff#32, flags := st.flags ||| muslF_SVB }, 0#64) := by
              simp [setvbufState, ht0, huseBuf, muslIOFBF, muslIOLBF, muslIONBF]
            rw [hres]; sym_ret

public theorem ofl_add_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (f headSlot oldHead oldNext oldHeadPrev : BitVec 64)
    (hVen1 : pl.veneerAt ofl_addAtom.id 16 = none)
    (hVen2 : pl.veneerAt ofl_addAtom.id 40 = none)
    (hLock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxLock (oflLockSpec headSlot R))
    (hUnlock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxUnlock (oflUnlockSpec R)) :
    AbiCallOk onExit (pl.atomAddr ofl_addAtom.id)
      (CodeAtomLoaded ofl_addAtom pl ∗ ctxLock ∗ ctxUnlock)
      (oflAddSpec f headSlot oldHead oldNext oldHeadPrev) := by
  intro rb0 cap hsp hcap
  dsimp only [oflAddSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap32 : 32 ≤ cap := by omega
  have hcap16 : 16 ≤ cap - 32 := by omega
  sym_stack_alloc 32
  sym_steps
  have hlk := hLock emp
  dsimp only [oflLockSpec] at hlk
  sym_call hlk
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = headSlot⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hhead => ?_)
  have hlen1 : (leBytes64 oldHead).length = 8 := leBytes64_len_f oldHead
  have hlen2 : (leBytes64 oldNext).length = 8 := leBytes64_len_f oldNext
  rw [hhead, hx0]
  sym_steps
  by_cases hold0 : oldHead = 0#64
  · simp only [hold0, ↓reduceIte]
    sym_branch
    sym_steps
    have hulk := hUnlock emp
    dsimp only [oflUnlockSpec] at hulk
    sym_call hulk
    sym_steps
    sym_stack_free
    sym_ret
  · simp only [hold0, ↓reduceIte]
    sym_branch
    · simp [hold0] at hbr
    · clear hbr
      have hlen3 : (leBytes64 oldHeadPrev).length = 8 := leBytes64_len_f oldHeadPrev
      sym_steps
      have hulk := hUnlock emp
      dsimp only [oflUnlockSpec] at hulk
      sym_call hulk
      sym_steps
      sym_stack_free
      sym_ret

/-! ## 5. Public Interface -/

public section

/-- Persistent code context for the 10 Wave-0 stdio & runtime leaves. -/
@[expose] def fileLeafCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded aio_closeAtom pl ∗
  CodeAtomLoaded unlist_locked_fileAtom pl ∗
  CodeAtomLoaded cxa_finalizeAtom pl ∗
  CodeAtomLoaded malloc_allzeropAtom pl ∗
  CodeAtomLoaded fseterrAtom pl ∗
  CodeAtomLoaded fpendingAtom pl ∗
  CodeAtomLoaded shlimAtom pl ∗
  CodeAtomLoaded towriteAtom pl ∗
  CodeAtomLoaded setvbufAtom pl ∗
  CodeAtomLoaded ofl_addAtom pl

instance instSepPersistentFileLeafCodeCtx (pl : LinkPlacement) :
    SepPersistent (fileLeafCodeCtx pl) := by
  unfold fileLeafCodeCtx; infer_instance

/-- Placement conditions for the 10 Wave-0 stdio & runtime leaves. -/
@[expose] def FileLeafPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__aio_close" = pl.atomAddr aio_closeAtom.id ∧
  pl.symAddr "__unlist_locked_file" = pl.atomAddr unlist_locked_fileAtom.id ∧
  pl.symAddr "__cxa_finalize" = pl.atomAddr cxa_finalizeAtom.id ∧
  pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtom.id ∧
  pl.symAddr "__fseterr" = pl.atomAddr fseterrAtom.id ∧
  pl.symAddr "__fpending" = pl.atomAddr fpendingAtom.id ∧
  pl.symAddr "__shlim" = pl.atomAddr shlimAtom.id ∧
  pl.symAddr "__towrite" = pl.atomAddr towriteAtom.id ∧
  pl.symAddr "setvbuf" = pl.atomAddr setvbufAtom.id ∧
  pl.symAddr "__ofl_add" = pl.atomAddr ofl_addAtom.id ∧
  pl.veneerAt ofl_addAtom.id 16 = none ∧
  pl.veneerAt ofl_addAtom.id 40 = none

/-- Existential interface bundle for the 10 Wave-0 stdio & runtime leaves. -/
structure FileLeafIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  aio_close_ok : AbiCallOk onExit (pl.symAddr "__aio_close") Ctx noopVoidSpec
  unlist_locked_file_ok : AbiCallOk onExit (pl.symAddr "__unlist_locked_file") Ctx noopVoidSpec
  cxa_finalize_ok : AbiCallOk onExit (pl.symAddr "__cxa_finalize") Ctx noopVoidSpec
  malloc_allzerop_ok : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") Ctx mallocAllzeropSpec
  fseterr_ok : ∀ f flags, AbiCallOk onExit (pl.symAddr "__fseterr") Ctx (fseterrSpec f flags)
  fpending_ok : ∀ f dq wend wpos wbase,
    AbiCallOk onExit (pl.symAddr "__fpending") Ctx (fpendingSpec f dq wend wpos wbase)
  shlim_ok : ∀ f st lim, AbiCallOk onExit (pl.symAddr "__shlim") Ctx (shlimSpec f st lim)
  towrite_ok : ∀ f st, AbiCallOk onExit (pl.symAddr "__towrite") Ctx (towriteSpec f st)
  setvbuf_ok : ∀ f st bufPtr btype size,
    AbiCallOk onExit (pl.symAddr "setvbuf") Ctx (setvbufSpec f st bufPtr btype size)
  ofl_add_ok : ∀ f oldHead oldNext oldHeadPrev,
    AbiCallOk onExit (pl.symAddr "__ofl_add") Ctx (oflAddSpec f (pl.symAddr "ofl_head") oldHead oldNext oldHeadPrev)

attribute [instance] FileLeafIface.isPers

/-- Build `FileLeafIface` from `FileLeafPlacement` and open-file-list lock/unlock contracts. -/
def mkFileLeafIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (hPl : FileLeafPlacement pl)
    (hLock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxLock (oflLockSpec (pl.symAddr "ofl_head") R))
    (hUnlock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxUnlock (oflUnlockSpec R)) :
    FileLeafIface onExit pl where
  Ctx := fileLeafCodeCtx pl ∗ ctxLock ∗ ctxUnlock
  aio_close_ok := by
    obtain ⟨h, _⟩ := hPl; rw [h]
    exact (aio_close_atom_ok onExit pl).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  unlist_locked_file_ok := by
    obtain ⟨_, h, _⟩ := hPl; rw [h]
    exact (unlist_locked_file_atom_ok onExit pl).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  cxa_finalize_ok := by
    obtain ⟨_, _, h, _⟩ := hPl; rw [h]
    exact (cxa_finalize_atom_ok onExit pl).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  malloc_allzerop_ok := by
    obtain ⟨_, _, _, h, _⟩ := hPl; rw [h]
    exact (malloc_allzerop_atom_ok onExit pl).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  fseterr_ok f flags := by
    obtain ⟨_, _, _, _, h, _⟩ := hPl; rw [h]
    exact (fseterr_atom_ok onExit pl f flags).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  fpending_ok f dq wend wpos wbase := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (fpending_atom_ok onExit pl f dq wend wpos wbase).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  shlim_ok f st lim := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (shlim_atom_ok onExit pl f st lim).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  towrite_ok f st := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (towrite_atom_ok onExit pl f st).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  setvbuf_ok f st bufPtr btype size := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (setvbuf_atom_ok onExit pl f st bufPtr btype size).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)
  ofl_add_ok f oldHead oldNext oldHeadPrev := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, hv1, hv2⟩ := hPl; rw [h]
    exact (ofl_add_atom_ok onExit pl f (pl.symAddr "ofl_head") oldHead oldNext oldHeadPrev hv1 hv2
      hLock hUnlock).mono_ctx (by unfold fileLeafCodeCtx; sep_cancel)

theorem mkFileLeafIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (hPl : FileLeafPlacement pl)
    (hLock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxLock (oflLockSpec (pl.symAddr "ofl_head") R))
    (hUnlock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxUnlock (oflUnlockSpec R)) :
    (mkFileLeafIface onExit pl hPl hLock hUnlock).Ctx =
      fileLeafCodeCtx pl ∗ ctxLock ∗ ctxUnlock := by rfl

@[fn_spec "__aio_close"]
theorem aio_close_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__aio_close" = pl.atomAddr aio_closeAtom.id) :
    AbiCallOk onExit (pl.symAddr "__aio_close")
      (CodeAtomLoaded aio_closeAtom pl) noopVoidSpec := by
  rw [hsym]; exact aio_close_atom_ok onExit pl

@[fn_spec "__unlist_locked_file"]
theorem unlist_locked_file_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__unlist_locked_file" = pl.atomAddr unlist_locked_fileAtom.id) :
    AbiCallOk onExit (pl.symAddr "__unlist_locked_file")
      (CodeAtomLoaded unlist_locked_fileAtom pl) noopVoidSpec := by
  rw [hsym]; exact unlist_locked_file_atom_ok onExit pl

@[fn_spec "__cxa_finalize"]
theorem cxa_finalize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__cxa_finalize" = pl.atomAddr cxa_finalizeAtom.id) :
    AbiCallOk onExit (pl.symAddr "__cxa_finalize")
      (CodeAtomLoaded cxa_finalizeAtom pl) noopVoidSpec := by
  rw [hsym]; exact cxa_finalize_atom_ok onExit pl

@[fn_spec "__malloc_allzerop"]
theorem malloc_allzerop_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtom.id) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop")
      (CodeAtomLoaded malloc_allzeropAtom pl) mallocAllzeropSpec := by
  rw [hsym]; exact malloc_allzerop_atom_ok onExit pl

@[fn_spec "__fseterr"]
theorem fseterr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (flags : BitVec 32)
    (hsym : pl.symAddr "__fseterr" = pl.atomAddr fseterrAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fseterr")
      (CodeAtomLoaded fseterrAtom pl) (fseterrSpec f flags) := by
  rw [hsym]; exact fseterr_atom_ok onExit pl f flags

@[fn_spec "__fpending"]
theorem fpending_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (dq : Dfrac) (wend wpos wbase : BitVec 64)
    (hsym : pl.symAddr "__fpending" = pl.atomAddr fpendingAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fpending")
      (CodeAtomLoaded fpendingAtom pl) (fpendingSpec f dq wend wpos wbase) := by
  rw [hsym]; exact fpending_atom_ok onExit pl f dq wend wpos wbase

@[fn_spec "__shlim"]
theorem shlim_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (st : MuslFileState) (lim : BitVec 64)
    (hsym : pl.symAddr "__shlim" = pl.atomAddr shlimAtom.id) :
    AbiCallOk onExit (pl.symAddr "__shlim")
      (CodeAtomLoaded shlimAtom pl) (shlimSpec f st lim) := by
  rw [hsym]; exact shlim_atom_ok onExit pl f st lim

@[fn_spec "__towrite"]
theorem towrite_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (st : MuslFileState)
    (hsym : pl.symAddr "__towrite" = pl.atomAddr towriteAtom.id) :
    AbiCallOk onExit (pl.symAddr "__towrite")
      (CodeAtomLoaded towriteAtom pl) (towriteSpec f st) := by
  rw [hsym]; exact towrite_atom_ok onExit pl f st

@[fn_spec "setvbuf"]
theorem setvbuf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (st : MuslFileState) (bufPtr : BitVec 64) (btype : BitVec 32) (size : BitVec 64)
    (hsym : pl.symAddr "setvbuf" = pl.atomAddr setvbufAtom.id) :
    AbiCallOk onExit (pl.symAddr "setvbuf")
      (CodeAtomLoaded setvbufAtom pl) (setvbufSpec f st bufPtr btype size) := by
  rw [hsym]; exact setvbuf_atom_ok onExit pl f st bufPtr btype size

@[fn_spec "__ofl_add"]
theorem ofl_add_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxLock ctxUnlock : SepProp} [SepPersistent ctxLock] [SepPersistent ctxUnlock]
    (f headSlot oldHead oldNext oldHeadPrev : BitVec 64)
    (hsym : pl.symAddr "__ofl_add" = pl.atomAddr ofl_addAtom.id)
    (hv1 : pl.veneerAt ofl_addAtom.id 16 = none)
    (hv2 : pl.veneerAt ofl_addAtom.id 40 = none)
    (hLock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_lock") ctxLock (oflLockSpec headSlot R))
    (hUnlock : ∀ R, AbiCallOk onExit (pl.symAddr "__ofl_unlock") ctxUnlock (oflUnlockSpec R)) :
    AbiCallOk onExit (pl.symAddr "__ofl_add")
      (CodeAtomLoaded ofl_addAtom pl ∗ ctxLock ∗ ctxUnlock)
      (oflAddSpec f headSlot oldHead oldNext oldHeadPrev) := by
  rw [hsym]
  exact ofl_add_atom_ok onExit pl f headSlot oldHead oldNext oldHeadPrev hv1 hv2 hLock hUnlock

/-- Persistent code context for musl `__stdio_read` and `__syscall_ret`. -/
@[expose] def stdioReadCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdio_readAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStdioReadCtx (pl : LinkPlacement) :
    SepPersistent (stdioReadCtx pl) := by
  unfold stdioReadCtx; infer_instance

/-- Placement hypotheses for musl `__stdio_read`. -/
@[expose] def StdioReadPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__stdio_read" = pl.atomAddr stdio_readAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt stdio_readAtom.id 0x50 = none ∧
  pl.veneerAt stdio_readAtom.id 0xa0 = none

end

end VerifiedLibraries.MuslRust
