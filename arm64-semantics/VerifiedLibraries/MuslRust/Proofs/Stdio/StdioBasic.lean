/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl Stdio Locking & Buffer Query Primitives

Machine-code correctness proofs for 9 musl 1.2.5 stdio locking and stream-buffer
inspection primitives in `VerifiedLibraries/MuslRust/Generated/MuslRustAtoms.lean`:
- `__lockfile` (46 insns, LL/SC via `Reaches.intro_exclFuel`)
- `__unlockfile` (18 insns, LL/SC via `Reaches.intro_exclFuel`)
- `__fsetlocking` (2 insns), `__freading` (8 insns), `__freadable` (4 insns)
- `__freadahead` (7 insns), `__freadptr` (9 insns), `__freadptrinc` (4 insns)
- `getc_unlocked` (`iO_getc_unlocked`, 9 insns, buffered fast path + tail-jump `__uflow`)
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications -/

public section

/-- Ownership of the musl `pthread.tid` field at `TPIDR_EL0 - 0xa8` (168 bytes). -/
@[expose] def muslTlsTidPtsTo (tp : BitVec 64) (dq : Dfrac) (tid : BitVec 32) : SepProp :=
  tpidrOwn dq tp ∗ ptsTo (tp - 0xa8#64) dq (leBytes32 tid)

/-- Single-threaded valid musl TID: positive, fits in bits `0..29` (`tid ≠ 0`,
    bits `30` and `31` clear so `tid &&& 0x3fffffff = tid` and no waiter bit). -/
@[expose] def ValidMuslTid (tid : BitVec 32) : Prop :=
  tid ≠ 0#32 ∧ tid.getLsbD 30 = false ∧ tid.getLsbD 31 = false

/-- `AbiSpec` for `__lockfile(f) -> int` on an unlocked (`lock = 0`) or already-owned
    (`lock = tid`) stream with 4-byte-aligned `f + 0x8c`.
    Returns `1` when acquiring from `0` (updating `lock := tid`), `0` when already held. -/
@[expose] def lockfileSpec (tp f : BitVec 64) (dqTid : Dfrac) (tid lock : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ ValidMuslTid tid ∧ (lock = 0#32 ∨ lock = tid) ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ rb' :=
    ⌜rb'.x0 = if lock = 0#32 then 1#64 else 0#64⌝ ∗
    muslTlsTidPtsTo tp dqTid tid ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 tid)

/-- `AbiSpec` for `__unlockfile(f)` on a stream with no waiters (`lock.getLsbD 30 = false`)
    and 4-byte-aligned `f + 0x8c`. Resets `lock := 0`. -/
@[expose] def unlockfileSpec (f : BitVec 64) (lock : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ lock.getLsbD 30 = false ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
    ptsTo (f + 0x8c#64) .full (leBytes32 lock)
  post _ _ :=
    ptsTo (f + 0x8c#64) .full (leBytes32 0#32)

/-- `AbiSpec` for `__fsetlocking(f, type) -> int` (musl stub: always returns `0`). -/
@[expose] def fsetlockingSpec : AbiSpec where
  stackNeed := 0
  pre _ := emp
  post _ rb' := ⌜rb'.x0 = 0#64⌝

/-- `AbiSpec` for `__freading(f) -> int` (`(flags & F_NOWR) != 0 || rend != 0`). -/
@[expose] def freadingSpec (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32)
    (rpos rend : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo f dq (leBytes32 flags) ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend)
  post _ rb' :=
    ⌜rb'.x0 = if (flags &&& muslF_NOWR) ≠ 0#32 ∨ rend ≠ 0#64 then 1#64 else 0#64⌝ ∗
    ptsTo f dq (leBytes32 flags) ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend)

/-- `AbiSpec` for `__freadable(f) -> int` (`(flags & F_NORD) == 0`). -/
@[expose] def freadableSpec (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = f⌝ ∗ ptsTo f dq (leBytes32 flags)
  post _ rb' :=
    ⌜rb'.x0 = if (flags &&& muslF_NORD) = 0#32 then 1#64 else 0#64⌝ ∗
    ptsTo f dq (leBytes32 flags)

/-- `AbiSpec` for `__freadahead(f) -> size_t` (`rend == 0 ? 0 : rend - rpos`). -/
@[expose] def freadaheadSpec (f : BitVec 64) (dq : Dfrac) (rpos rend : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend)
  post _ rb' :=
    ⌜rb'.x0 = if rend = 0#64 then 0#64 else rend - rpos⌝ ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend)

/-- `AbiSpec` for `__freadptr(f, sizep) -> const char *`.
    Returns `NULL` when `rpos = rend`; otherwise writes `rend - rpos` to `*sizep` and returns `rpos`. -/
@[expose] def freadptrSpec (f sizep : BitVec 64) (dq : Dfrac)
    (rpos rend oldSize : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ rb.x1 = sizep⌝ ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend) ∗
    ptsTo sizep .full (leBytes64 oldSize)
  post _ rb' :=
    ⌜rb'.x0 = if rpos = rend then 0#64 else rpos⌝ ∗
    ptsTo (f + 0x08#64) dq (leBytes64 rpos ++ leBytes64 rend) ∗
    ptsTo sizep .full (leBytes64 (if rpos = rend then oldSize else rend - rpos))

/-- `AbiSpec` for `__freadptrinc(f, inc)` (advances `f->rpos` by `inc`). -/
@[expose] def freadptrincSpec (f : BitVec 64) (rpos rend inc : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ rb.x1 = inc⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend)
  post _ _ :=
    ptsTo (f + 0x08#64) .full (leBytes64 (rpos + inc) ++ leBytes64 rend)

/-- Fast-path `AbiSpec` for `getc_unlocked(f)` when buffered bytes are available (`rpos ≠ rend`). -/
@[expose] def getcUnlockedFastSpec (f : BitVec 64) (dqBuf : Dfrac)
    (rpos rend : BitVec 64) (b : BitVec 8) (rest : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre rb :=
    ⌜rb.x0 = f ∧ rpos ≠ rend⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
    ptsTo rpos dqBuf (b :: rest)
  post _ rb' :=
    ⌜rb'.x0 = BitVec.zeroExtend 64 b⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 (rpos + 1#64) ++ leBytes64 rend) ∗
    ptsTo rpos dqBuf (b :: rest)

/-- Refill-path `AbiSpec` for `getc_unlocked(f)` when buffer is empty (`rpos = rend`),
    delegating via tail-jump to `__uflow(f)`. -/
@[expose] def getcUnlockedRefillSpec (f rpos : BitVec 64) (uflowStack : Nat)
    (preUflow : SepProp) (postUflow : MachineRegs → SepProp) : AbiSpec where
  stackNeed := uflowStack
  pre rb :=
    ⌜rb.x0 = f⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
    preUflow
  post _ rb' :=
    ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
    postUflow rb'

end

/-! ## 2. BitVec & Byte-Slice Helpers -/

private theorem leBytes32_len_sb (v : BitVec 32) : (leBytes32 v).length = 4 := by simp [leBytes32]
private theorem leBytes64_len_sb (v : BitVec 64) : (leBytes64 v).length = 8 := by simp [leBytes64]

private theorem mask_bfffffff_bit (j : Fin 32) :
    (13835058054208421887#64 : BitVec 64).getLsbD j.val = decide (j.val ≠ 30) := by
  revert j; decide

private theorem tid_and_bfffffff (v : BitVec 32) (h30 : v.getLsbD 30 = false) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v &&& 13835058054208421887#64) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hi64, decide_true, Bool.true_and, mask_bfffffff_bit ⟨i, hi⟩]
  by_cases h30' : i = 30
  · subst h30'
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
    exact h30.symm
  · simp [h30']

private theorem zero_and_bfffffff :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 13835058054208421887#64) = 0#32 := by
  decide

private theorem reaches_perm_tail_sb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {Q : BitVec 64 → SepProp} {rb : MachineRegs}
    (hr : Reaches onExit pc (A ∗ regsOwn rb ∗ C) Q) (h : B ⊢ C) :
    Reaches onExit pc (A ∗ regsOwn rb ∗ B) Q :=
  Reaches.mono_pre (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl h)) hr

private theorem ubfx_bit2_xor4 (flags : BitVec 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 flags ^^^ 4#64)) >>> 2 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1))) =
      if (flags &&& muslF_NORD) = 0#32 then 1#64 else 0#64 := by
  unfold muslF_NORD
  by_cases hbit : flags.getLsbD 2 = false
  · have hand0 : flags &&& 0x04#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi2 : i = 2
      · subst hi2; rw [hbit]; rfl
      · have h0 : (0x04#32 : BitVec 32).getLsbD i = false := by
          have : ∀ j : Fin 32, j.val ≠ 2 → (0x04#32 : BitVec 32).getLsbD j.val = false := by decide
          exact this ⟨i, hi⟩ hi2
        rw [h0, Bool.and_false]
    simp only [hand0, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, show (0 : Nat) < 64 by decide,
        show (0 : Nat) < 32 by decide, show (2 : Nat) < 64 by decide, show (2 : Nat) < 32 by decide,
        decide_true, Bool.true_and, Nat.add_zero, hbit]
      decide
    · have h1 : (1#64 : BitVec 64).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (1#64 : BitVec 64).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      have hm : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      rw [h1]
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        hm, Bool.and_false]
  · have hbt : flags.getLsbD 2 = true := by cases hf : flags.getLsbD 2 <;> simp_all
    have handne : flags &&& 0x04#32 ≠ 0#32 := by
      intro h0
      have := congrArg (fun v : BitVec 32 => v.getLsbD 2) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hbt, Bool.true_and] at this
      exact absurd this (by decide)
    simp only [handne, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        show (0 : Nat) < 64 by decide, show (0 : Nat) < 32 by decide,
        show (2 : Nat) < 64 by decide, show (2 : Nat) < 32 by decide,
        decide_true, Bool.true_and, Nat.add_zero, hbt]
      decide
    · have hm : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = false := by
        have : ∀ j : Fin 64, j.val ≠ 0 → (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD j.val = false := by decide
        exact this ⟨i, hi⟩ hi0
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        BitVec.getLsbD_zero, hm, Bool.and_false]

/-! ## 3. Machine-Code Proofs -/

private theorem lockfile_llsc_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid : BitVec 32)
    (hal : (f + 0x8c#64).toNat % 4 = 0) (_hbnd : (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x4 = f + 0x8c#64 →
      rb.x5 = BitVec.zeroExtend 64 tid →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr lockfileAtom.id + 28#64)
        (CodeAtomLoaded lockfileAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗
         exclFuel k ∗ (tpidrOwn dqTid tp ∗ ptsTo (tp - 0xa8#64) dqTid (leBytes32 tid)) ∗
         ptsTo (f + 0x8c#64) .full (leBytes32 0#32))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = 1#64⌝ ∗ (tpidrOwn dqTid tp ∗ ptsTo (tp - 0xa8#64) dqTid (leBytes32 tid)) ∗
          ptsTo (f + 0x8c#64) .full (leBytes32 tid)) := by
  intro k
  induction k with
  | zero =>
    intro rb hx4 hx5 hx30 hcs
    have hrb : rb = { rb with x4 := f + 0x8c#64, x5 := BitVec.zeroExtend 64 tid, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hlen : (leBytes32 0#32).length = 4 := leBytes32_len_sb 0#32
    sym_steps
    sym_step
    · -- stlxr succeeded (w0 = 0)
      sym_steps
      sym_ret
    · -- stlxr failed: impossible with k = 0
      omega
  | succ k' ih =>
    intro rb hx4 hx5 hx30 hcs
    have hrb : rb = { rb with x4 := f + 0x8c#64, x5 := BitVec.zeroExtend 64 tid, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hlen : (leBytes32 0#32).length = 4 := leBytes32_len_sb 0#32
    sym_steps
    sym_step
    · -- stlxr succeeded (w0 = 0)
      sym_steps
      sym_ret
    · -- stlxr failed (w0 = 1): retry with fuel k'
      sym_step
      refine reaches_perm_tail_sb (ih _ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · rfl
      · exact { hcs with }

public theorem lockfile_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr lockfileAtom.id)
      (CodeAtomLoaded lockfileAtom pl) (lockfileSpec tp f dqTid tid lock) := by
  intro rb0 cap hsp hcap
  dsimp only [lockfileSpec, muslTlsTidPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧ (lock = 0#32 ∨ lock = tid) ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, ⟨htne0, ht30, _⟩, hlock, hal, hbnd⟩ => ?_)
  have hlenTid : (leBytes32 tid).length = 4 := leBytes32_len_sb tid
  have hlenLock : (leBytes32 lock).length = 4 := leBytes32_len_sb lock
  have htp_sub : tp + (0xffffffffffffff58#64 : BitVec 64) = tp - 0xa8#64 := by bv_omega
  rw [← hx0]
  rcases hlock with rfl | hlt
  · -- lock = 0: acquire via LL/SC
    refine Reaches.intro_exclFuel fun k => ?_
    sym_steps
    rw [zero_and_bfffffff]
    sym_branch
    · exfalso; exact htne0 (beq_iff_eq.1 hbr).symm
    · clear hbr
      sym_step
      simp only [↓reduceIte]
      refine reaches_perm_tail_sb
        (lockfile_llsc_loop_ok onExit pl tp rb0.x0 dqTid tid (by rwa [hx0]) (by rwa [hx0]) rb0 cap k _
          ?_ ?_ ?_ ?_) (by sep_cancel)
      · rfl
      · rfl
      · rfl
      · exact {}
  · -- lock = tid: already owned -> return 0
    subst hlt
    sym_steps
    rw [tid_and_bfffffff lock ht30]
    sym_branch
    sym_steps
    simp only [htne0, ↓reduceIte]
    sym_ret

private theorem unlockfile_llsc_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (lock : BitVec 32) (h30 : lock.getLsbD 30 = false)
    (hal : (f + 0x8c#64).toNat % 4 = 0) (_hbnd : (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1 = 0#64 →
      rb.x3 = f + 0x8c#64 →
      rb.x30 = rb0.x30 →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr unlockfileAtom.id + 8#64)
        (CodeAtomLoaded unlockfileAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗
         exclFuel k ∗ ptsTo (f + 0x8c#64) .full (leBytes32 lock))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsTo (f + 0x8c#64) .full (leBytes32 0#32)) := by
  intro k
  induction k with
  | zero =>
    intro rb hx1 hx3 hx30 hcs
    have hrb : rb = { rb with x1 := 0#64, x3 := f + 0x8c#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hlen : (leBytes32 lock).length = 4 := leBytes32_len_sb lock
    sym_steps
    sym_step
    · -- stlxr succeeded: tbz w2, #30 -> ret
      have hbit30 : (BitVec.zeroExtend 64 lock).getLsbD 30 = false := by
        simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 30 < 64 by decide, decide_true, Bool.true_and]
        exact h30
      sym_steps
      sym_ret
    · omega
  | succ k' ih =>
    intro rb hx1 hx3 hx30 hcs
    have hrb : rb = { rb with x1 := 0#64, x3 := f + 0x8c#64, x30 := rb0.x30 } := by
      cases rb; simp_all
    rw [hrb]
    have hlen : (leBytes32 lock).length = 4 := leBytes32_len_sb lock
    sym_steps
    sym_step
    · have hbit30 : (BitVec.zeroExtend 64 lock).getLsbD 30 = false := by
        simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, show 30 < 64 by decide, decide_true, Bool.true_and]
        exact h30
      sym_steps
      sym_ret
    · sym_step
      refine reaches_perm_tail_sb (ih _ ?_ ?_ ?_ ?_) (by sep_perm)
      · rfl
      · rfl
      · rfl
      · exact { hcs with }

public theorem unlockfile_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (lock : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr unlockfileAtom.id)
      (CodeAtomLoaded unlockfileAtom pl) (unlockfileSpec f lock) := by
  intro rb0 cap hsp hcap
  dsimp only [unlockfileSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ lock.getLsbD 30 = false ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, h30, hal, hbnd⟩ => ?_)
  refine Reaches.intro_exclFuel fun k => ?_
  sym_step
  sym_step
  refine reaches_perm_tail_sb
    (unlockfile_llsc_loop_ok onExit pl f lock h30 hal hbnd rb0 cap k _ ?_ ?_ ?_ ?_) (by sep_cancel)
  · rfl
  · dsimp only; rw [hx0]
  · rfl
  · exact {}

private theorem fsetlocking_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fsetlockingAtom.id)
      (CodeAtomLoaded fsetlockingAtom pl) fsetlockingSpec := by
  intro rb0 cap hsp hcap
  dsimp only [fsetlockingSpec]
  sym_steps
  sym_ret

private theorem freading_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32) (rpos rend : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr freadingAtom.id)
      (CodeAtomLoaded freadingAtom pl) (freadingSpec f dq flags rpos rend) := by
  intro rb0 cap hsp hcap
  dsimp only [freadingSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen4 : (leBytes32 flags).length = 4 := leBytes32_len_sb flags
  have hlen16 : (leBytes64 rpos ++ leBytes64 rend).length = 16 := by simp [leBytes64]
  rw [← hx0]
  sym_steps
  sym_branch
  · -- tbnz w1, #3 taken: F_NOWR set -> return 1
    have hnowr : (flags &&& muslF_NOWR) ≠ 0#32 := by
      unfold muslF_NOWR; intro h0
      have h3 : flags.getLsbD 3 = true := by
        simpa [BitVec.zeroExtend, BitVec.getLsbD_setWidth] using hbr
      have := congrArg (fun v : BitVec 32 => v.getLsbD 3) h0
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h3, Bool.true_and] at this
      exact absurd this (by decide)
    clear hbr
    sym_steps
    have hor : (flags &&& muslF_NOWR) ≠ 0#32 ∨ rend ≠ 0#64 := Or.inl hnowr
    simp only [hor, ↓reduceIte]
    sym_ret
  · -- tbnz w1, #3 not taken: F_NOWR clear -> return (rend != 0)
    have hwr : (flags &&& muslF_NOWR) = 0#32 := by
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
        rw [h0, Bool.and_false]
    clear hbr
    sym_steps
    by_cases hr0 : rend = 0#64
    · simp only [hwr, hr0, ne_eq, not_true_eq_false, or_self, ↓reduceIte, beq_self_eq_true]
      sym_ret
    · simp only [hwr, hr0, ne_eq, not_true_eq_false, not_false_eq_true, false_or, ↓reduceIte,
        beq_false_of_ne hr0, Bool.false_eq_true]
      sym_ret

private theorem freadable_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32) :
    AbiCallOk onExit (pl.atomAddr freadableAtom.id)
      (CodeAtomLoaded freadableAtom pl) (freadableSpec f dq flags) := by
  intro rb0 cap hsp hcap
  dsimp only [freadableSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen4 : (leBytes32 flags).length = 4 := leBytes32_len_sb flags
  rw [← hx0]
  sym_steps
  rw [ubfx_bit2_xor4]
  sym_ret

private theorem freadahead_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (dq : Dfrac) (rpos rend : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr freadaheadAtom.id)
      (CodeAtomLoaded freadaheadAtom pl) (freadaheadSpec f dq rpos rend) := by
  intro rb0 cap hsp hcap
  dsimp only [freadaheadSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen16 : (leBytes64 rpos ++ leBytes64 rend).length = 16 := by simp [leBytes64]
  rw [← hx0]
  sym_steps
  sym_branch
  · have hr0 : rend = 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr; sym_steps; simp only [hr0, ↓reduceIte]; sym_ret
  · have hrne : rend ≠ 0#64 := by simpa [beq_iff_eq] using hbr
    clear hbr; sym_steps; simp only [hrne, ↓reduceIte]; sym_ret

private theorem freadptr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f sizep : BitVec 64) (dq : Dfrac) (rpos rend oldSize : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr freadptrAtom.id)
      (CodeAtomLoaded freadptrAtom pl) (freadptrSpec f sizep dq rpos rend oldSize) := by
  intro rb0 cap hsp hcap
  dsimp only [freadptrSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ rb0.x1 = sizep⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hlen16 : (leBytes64 rpos ++ leBytes64 rend).length = 16 := by simp [leBytes64]
  have hlen8 : (leBytes64 oldSize).length = 8 := leBytes64_len_sb oldSize
  rw [← hx0, ← hx1]
  sym_steps
  sym_branch
  · have heq : rpos = rend := by simpa [beq_iff_eq] using hbr
    clear hbr; sym_steps; simp only [heq, ↓reduceIte]; sym_ret
  · have hne : rpos ≠ rend := by simpa [beq_iff_eq] using hbr
    clear hbr; sym_steps; simp only [hne, ↓reduceIte]; sym_ret

private theorem freadptrinc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (rpos rend inc : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr freadptrincAtom.id)
      (CodeAtomLoaded freadptrincAtom pl) (freadptrincSpec f rpos rend inc) := by
  intro rb0 cap hsp hcap
  dsimp only [freadptrincSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ rb0.x1 = inc⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hlen16 : (leBytes64 rpos ++ leBytes64 rend).length = 16 := by simp [leBytes64]
  rw [← hx0, ← hx1]
  sym_steps
  sym_ret

public theorem getc_unlocked_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f : BitVec 64) (dqBuf : Dfrac) (rpos rend : BitVec 64)
    (b : BitVec 8) (rest : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr iO_getc_unlockedAtom.id)
      (CodeAtomLoaded iO_getc_unlockedAtom pl)
      (getcUnlockedFastSpec f dqBuf rpos rend b rest) := by
  intro rb0 cap hsp hcap
  dsimp only [getcUnlockedFastSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ rpos ≠ rend⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  have hlen16 : (leBytes64 rpos ++ leBytes64 rend).length = 16 := by simp [leBytes64]
  have hlenBuf : 1 ≤ (b :: rest).length := Nat.succ_le_succ (Nat.zero_le _)
  rw [← hx0]
  sym_steps
  sym_branch
  · exfalso; exact hne (by simpa [beq_iff_eq] using hbr)
  · clear hbr
    sym_steps
    sym_ret

public theorem getc_unlocked_refill_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUflow : SepProp} [SepPersistent ctxUflow]
    (f rpos : BitVec 64) (uflowStack : Nat)
    (preUflow : SepProp) (postUflow : MachineRegs → SepProp)
    (hVen : pl.veneerAt iO_getc_unlockedAtom.id 32 = none)
    (hUflow : AbiCallOk onExit (pl.symAddr "__uflow") ctxUflow
      { stackNeed := uflowStack, pre := fun rb => ⌜rb.x0 = f⌝ ∗ preUflow, post := fun _ rb' => postUflow rb' }) :
    AbiCallOk onExit (pl.atomAddr iO_getc_unlockedAtom.id)
      (CodeAtomLoaded iO_getc_unlockedAtom pl ∗ ctxUflow)
      (getcUnlockedRefillSpec f rpos uflowStack preUflow postUflow) := by
  intro rb0 cap hsp hcap
  dsimp only [getcUnlockedRefillSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hlen16 : (leBytes64 rpos ++ leBytes64 rpos).length = 16 := by simp [leBytes64]
  rw [← hx0] at hUflow ⊢
  sym_steps
  sym_step
  let rb1 : MachineRegs := { rb0 with x1 := rb0.x0, x2 := rpos, x3 := rpos, pstate := subPState rpos rpos }
  have hcs01 : CalleeSavedPreserved rb0 rb1 :=
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
      x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
      x29_eq := rfl, sp_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl,
      d11_eq := rfl, d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
  have hx0_ent : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x0⌝ := pure_intro rfl
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (Reaches.frame (ptsTo (rb0.x0 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos))
      (hUflow rb1 cap hsp hcap))
  · dsimp only
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hx0_ent Entails.rfl) (by sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    have hcs_ent : (emp : SepProp) ⊢ ⌜CalleeSavedPreserved rb0 rb'⌝ :=
      pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hcs_ent Entails.rfl) (by sep_perm))

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for the 9 stdio locking and buffer query primitives. -/
@[expose] def stdioBasicCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded lockfileAtom pl ∗
  CodeAtomLoaded unlockfileAtom pl ∗
  CodeAtomLoaded fsetlockingAtom pl ∗
  CodeAtomLoaded freadingAtom pl ∗
  CodeAtomLoaded freadableAtom pl ∗
  CodeAtomLoaded freadaheadAtom pl ∗
  CodeAtomLoaded freadptrAtom pl ∗
  CodeAtomLoaded freadptrincAtom pl ∗
  CodeAtomLoaded iO_getc_unlockedAtom pl

instance instSepPersistentStdioBasicCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioBasicCodeCtx pl) := by
  unfold stdioBasicCodeCtx; infer_instance

/-- Placement conditions for the 9 stdio locking and buffer query primitives. -/
@[expose] def StdioBasicPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__lockfile" = pl.atomAddr lockfileAtom.id ∧
  pl.symAddr "__unlockfile" = pl.atomAddr unlockfileAtom.id ∧
  pl.symAddr "__fsetlocking" = pl.atomAddr fsetlockingAtom.id ∧
  pl.symAddr "__freading" = pl.atomAddr freadingAtom.id ∧
  pl.symAddr "__freadable" = pl.atomAddr freadableAtom.id ∧
  pl.symAddr "__freadahead" = pl.atomAddr freadaheadAtom.id ∧
  pl.symAddr "__freadptr" = pl.atomAddr freadptrAtom.id ∧
  pl.symAddr "__freadptrinc" = pl.atomAddr freadptrincAtom.id ∧
  pl.symAddr "getc_unlocked" = pl.atomAddr iO_getc_unlockedAtom.id ∧
  pl.veneerAt iO_getc_unlockedAtom.id 32 = none

/-- Existential interface bundle for the 9 stdio locking and buffer query primitives. -/
structure StdioBasicIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  lockfile_ok : ∀ tp f dqTid tid lock,
    AbiCallOk onExit (pl.symAddr "__lockfile") Ctx (lockfileSpec tp f dqTid tid lock)
  unlockfile_ok : ∀ f lock,
    AbiCallOk onExit (pl.symAddr "__unlockfile") Ctx (unlockfileSpec f lock)
  fsetlocking_ok : AbiCallOk onExit (pl.symAddr "__fsetlocking") Ctx fsetlockingSpec
  freading_ok : ∀ f dq flags rpos rend,
    AbiCallOk onExit (pl.symAddr "__freading") Ctx (freadingSpec f dq flags rpos rend)
  freadable_ok : ∀ f dq flags,
    AbiCallOk onExit (pl.symAddr "__freadable") Ctx (freadableSpec f dq flags)
  freadahead_ok : ∀ f dq rpos rend,
    AbiCallOk onExit (pl.symAddr "__freadahead") Ctx (freadaheadSpec f dq rpos rend)
  freadptr_ok : ∀ f sizep dq rpos rend oldSize,
    AbiCallOk onExit (pl.symAddr "__freadptr") Ctx (freadptrSpec f sizep dq rpos rend oldSize)
  freadptrinc_ok : ∀ f rpos rend inc,
    AbiCallOk onExit (pl.symAddr "__freadptrinc") Ctx (freadptrincSpec f rpos rend inc)
  getc_unlocked_fast_ok : ∀ f dqBuf rpos rend b rest,
    AbiCallOk onExit (pl.symAddr "getc_unlocked") Ctx (getcUnlockedFastSpec f dqBuf rpos rend b rest)
  getc_unlocked_refill_ok : ∀ {ctxUflow : SepProp} [SepPersistent ctxUflow]
      (f rpos : BitVec 64) (uflowStack : Nat) (preUflow : SepProp) (postUflow : MachineRegs → SepProp),
    AbiCallOk onExit (pl.symAddr "__uflow") ctxUflow
      { stackNeed := uflowStack, pre := fun rb => ⌜rb.x0 = f⌝ ∗ preUflow, post := fun _ rb' => postUflow rb' } →
    AbiCallOk onExit (pl.symAddr "getc_unlocked") (Ctx ∗ ctxUflow)
      (getcUnlockedRefillSpec f rpos uflowStack preUflow postUflow)

attribute [instance] StdioBasicIface.isPers

/-- Build `StdioBasicIface` from `StdioBasicPlacement`. -/
def mkStdioBasicIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioBasicPlacement pl) : StdioBasicIface onExit pl where
  Ctx := stdioBasicCodeCtx pl
  lockfile_ok tp f dqTid tid lock := by
    obtain ⟨h, _⟩ := hPl; rw [h]
    exact (lockfile_atom_ok onExit pl tp f dqTid tid lock).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  unlockfile_ok f lock := by
    obtain ⟨_, h, _⟩ := hPl; rw [h]
    exact (unlockfile_atom_ok onExit pl f lock).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  fsetlocking_ok := by
    obtain ⟨_, _, h, _⟩ := hPl; rw [h]
    exact (fsetlocking_atom_ok onExit pl).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  freading_ok f dq flags rpos rend := by
    obtain ⟨_, _, _, h, _⟩ := hPl; rw [h]
    exact (freading_atom_ok onExit pl f dq flags rpos rend).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  freadable_ok f dq flags := by
    obtain ⟨_, _, _, _, h, _⟩ := hPl; rw [h]
    exact (freadable_atom_ok onExit pl f dq flags).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  freadahead_ok f dq rpos rend := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (freadahead_atom_ok onExit pl f dq rpos rend).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  freadptr_ok f sizep dq rpos rend oldSize := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (freadptr_atom_ok onExit pl f sizep dq rpos rend oldSize).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  freadptrinc_ok f rpos rend inc := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (freadptrinc_atom_ok onExit pl f rpos rend inc).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  getc_unlocked_fast_ok f dqBuf rpos rend b rest := by
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hPl; rw [h]
    exact (getc_unlocked_fast_atom_ok onExit pl f dqBuf rpos rend b rest).mono_ctx (by unfold stdioBasicCodeCtx; sep_cancel)
  getc_unlocked_refill_ok f rpos uflowStack preUflow postUflow hUflow := by
    obtain ⟨_, _, _, _, _, _, _, _, h, hv⟩ := hPl; rw [h]
    exact (getc_unlocked_refill_atom_ok onExit pl f rpos uflowStack preUflow postUflow hv hUflow).mono_ctx
      (by unfold stdioBasicCodeCtx; sep_cancel)

theorem mkStdioBasicIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioBasicPlacement pl) :
    (mkStdioBasicIface onExit pl hPl).Ctx = stdioBasicCodeCtx pl := by rfl

@[fn_spec "__lockfile"]
theorem lockfile_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock : BitVec 32)
    (hsym : pl.symAddr "__lockfile" = pl.atomAddr lockfileAtom.id) :
    AbiCallOk onExit (pl.symAddr "__lockfile")
      (CodeAtomLoaded lockfileAtom pl) (lockfileSpec tp f dqTid tid lock) := by
  rw [hsym]; exact lockfile_atom_ok onExit pl tp f dqTid tid lock

@[fn_spec "__unlockfile"]
theorem unlockfile_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (lock : BitVec 32)
    (hsym : pl.symAddr "__unlockfile" = pl.atomAddr unlockfileAtom.id) :
    AbiCallOk onExit (pl.symAddr "__unlockfile")
      (CodeAtomLoaded unlockfileAtom pl) (unlockfileSpec f lock) := by
  rw [hsym]; exact unlockfile_atom_ok onExit pl f lock

@[fn_spec "__fsetlocking"]
theorem fsetlocking_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__fsetlocking" = pl.atomAddr fsetlockingAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fsetlocking")
      (CodeAtomLoaded fsetlockingAtom pl) fsetlockingSpec := by
  rw [hsym]; exact fsetlocking_atom_ok onExit pl

@[fn_spec "__freading"]
theorem freading_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32) (rpos rend : BitVec 64)
    (hsym : pl.symAddr "__freading" = pl.atomAddr freadingAtom.id) :
    AbiCallOk onExit (pl.symAddr "__freading")
      (CodeAtomLoaded freadingAtom pl) (freadingSpec f dq flags rpos rend) := by
  rw [hsym]; exact freading_atom_ok onExit pl f dq flags rpos rend

@[fn_spec "__freadable"]
theorem freadable_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (dq : Dfrac) (flags : BitVec 32)
    (hsym : pl.symAddr "__freadable" = pl.atomAddr freadableAtom.id) :
    AbiCallOk onExit (pl.symAddr "__freadable")
      (CodeAtomLoaded freadableAtom pl) (freadableSpec f dq flags) := by
  rw [hsym]; exact freadable_atom_ok onExit pl f dq flags

@[fn_spec "__freadahead"]
theorem freadahead_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (dq : Dfrac) (rpos rend : BitVec 64)
    (hsym : pl.symAddr "__freadahead" = pl.atomAddr freadaheadAtom.id) :
    AbiCallOk onExit (pl.symAddr "__freadahead")
      (CodeAtomLoaded freadaheadAtom pl) (freadaheadSpec f dq rpos rend) := by
  rw [hsym]; exact freadahead_atom_ok onExit pl f dq rpos rend

@[fn_spec "__freadptr"]
theorem freadptr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f sizep : BitVec 64) (dq : Dfrac) (rpos rend oldSize : BitVec 64)
    (hsym : pl.symAddr "__freadptr" = pl.atomAddr freadptrAtom.id) :
    AbiCallOk onExit (pl.symAddr "__freadptr")
      (CodeAtomLoaded freadptrAtom pl) (freadptrSpec f sizep dq rpos rend oldSize) := by
  rw [hsym]; exact freadptr_atom_ok onExit pl f sizep dq rpos rend oldSize

@[fn_spec "__freadptrinc"]
theorem freadptrinc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f rpos rend inc : BitVec 64)
    (hsym : pl.symAddr "__freadptrinc" = pl.atomAddr freadptrincAtom.id) :
    AbiCallOk onExit (pl.symAddr "__freadptrinc")
      (CodeAtomLoaded freadptrincAtom pl) (freadptrincSpec f rpos rend inc) := by
  rw [hsym]; exact freadptrinc_atom_ok onExit pl f rpos rend inc

@[fn_spec "getc_unlocked"]
theorem getc_unlocked_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f : BitVec 64) (dqBuf : Dfrac) (rpos rend : BitVec 64) (b : BitVec 8) (rest : List (BitVec 8))
    (hsym : pl.symAddr "getc_unlocked" = pl.atomAddr iO_getc_unlockedAtom.id) :
    AbiCallOk onExit (pl.symAddr "getc_unlocked")
      (CodeAtomLoaded iO_getc_unlockedAtom pl) (getcUnlockedFastSpec f dqBuf rpos rend b rest) := by
  rw [hsym]; exact getc_unlocked_fast_atom_ok onExit pl f dqBuf rpos rend b rest

@[fn_spec "getc_unlocked"]
theorem getc_unlocked_refill_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxUflow : SepProp} [SepPersistent ctxUflow]
    (f rpos : BitVec 64) (uflowStack : Nat) (preUflow : SepProp) (postUflow : MachineRegs → SepProp)
    (hsym : pl.symAddr "getc_unlocked" = pl.atomAddr iO_getc_unlockedAtom.id)
    (hv : pl.veneerAt iO_getc_unlockedAtom.id 32 = none)
    (hUflow : AbiCallOk onExit (pl.symAddr "__uflow") ctxUflow
      { stackNeed := uflowStack, pre := fun rb => ⌜rb.x0 = f⌝ ∗ preUflow, post := fun _ rb' => postUflow rb' }) :
    AbiCallOk onExit (pl.symAddr "getc_unlocked")
      (CodeAtomLoaded iO_getc_unlockedAtom pl ∗ ctxUflow)
      (getcUnlockedRefillSpec f rpos uflowStack preUflow postUflow) := by
  rw [hsym]; exact getc_unlocked_refill_atom_ok onExit pl f rpos uflowStack preUflow postUflow hv hUflow

end

end VerifiedLibraries.MuslRust
