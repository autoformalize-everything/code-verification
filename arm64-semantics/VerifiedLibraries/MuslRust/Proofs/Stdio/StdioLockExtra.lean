/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Proofs.Stdio.StdioBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `FILE` Recursive Locking (`flockfile`, `funlockfile`, `ftrylockfile`, `__unlist_locked_file`)

Placement-generic AtomSep specifications and proofs for 4 musl 1.2.5 locking atoms:
- `ftrylockfile_unlist_locked_file` (12 insns): unlinks `f` from the thread's locked-file list when `lockcount ≠ 0`
- `ftrylockfile` (39 insns): acquires `f->lock` via LL/SC (or increments `lockcount` if already owned by `tid`)
- `flockfile` (17 insns): calls `ftrylockfile(f)`; on contention calls `__lockfile(f)` + `__register_locked_file(f, tp - 0xc8)`
- `funlockfile` (18 insns): decrements `lockcount`, or if `lockcount = 1`, unlists `f`, zeroes `lockcount`, and tail-calls `__unlockfile(f)`
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications -/

public section

/-- `ftrylockfile_unlist_locked_file(f)` when `lockcount = 0`: no-op. -/
@[expose] def ftryUnlistNoopSpec (f : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 0#64),
    post := fun _ _ => ptsTo (f + 0x80#64) .full (leBytes64 0#64) }

/-- `ftrylockfile_unlist_locked_file(f)` when `lockcount ≠ 0` and `f` is the sole head of the thread's locked-file list (`prevLocked = 0, nextLocked = 0`). -/
@[expose] def ftryUnlistHeadSoloSpec (tp f : BitVec 64) (dqTp : Dfrac) (lockcount : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ lockcount ≠ 0#64⌝ ∗
      tpidrOwn dqTp tp ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 f) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 lockcount) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64),
    post := fun _ _ =>
      tpidrOwn dqTp tp ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 0#64) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 lockcount) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) }

/-- `ftrylockfile(f)` re-entrant path: `f->lock` already owned by current thread (`(lock &&& 0x3fffffff) = tid`) and `lockcount ≠ INT64_MAX`. -/
@[expose] def ftrylockfileReentrantSpec (tp f : BitVec 64) (dqTid : Dfrac)
    (tid lock : BitVec 32) (lockcount : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ (lock &&& 0xbfffffff#32) = tid ∧ lockcount ≠ 0x7fffffffffffffff#64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (f + 0x80#64) .full (leBytes64 lockcount) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 lock),
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (f + 0x80#64) .full (leBytes64 (lockcount + 1#64)) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 lock) }

/-- `ftrylockfile(f)` fresh acquisition from `lock = 0` onto an empty thread locked-file list (`[tp - 0x18] = 0`). -/
@[expose] def ftrylockfileAcquireSpec (tp f : BitVec 64) (dqTid : Dfrac)
    (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ ValidMuslTid tid ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 0#64) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 oldLc) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev ++ leBytes64 oldNext),
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 f) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 tid) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) }

/-- `ftrylockfile(f)` fresh acquisition from `lock = -1` (`0xffffffff#32`, uninitialized stream lock) onto an empty thread locked-file list (`[tp - 0x18] = 0`). -/
@[expose] def ftrylockfileInitAcquireSpec (tp f : BitVec 64) (dqTid : Dfrac)
    (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ ValidMuslTid tid ∧
        (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 0#64) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 oldLc) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 0xffffffff#32) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev ++ leBytes64 oldNext),
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗
      muslTlsTidPtsTo tp dqTid tid ∗
      ptsTo (tp - 0x18#64) .full (leBytes64 f) ∗
      ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 tid) ∗
      ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) }

/-- `flockfile(f)` fast path when `ftrylockfile(f)` succeeds (`ret = 0`). -/
@[expose] def flockfileFastSpec (f : BitVec 64) (tryStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 32 + tryStk,
    pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
    post := fun _ _ => Q }

/-- `funlockfile(f)` decrement path (`lockcount ≠ 1`): decrements `f->lockcount` and returns. -/
@[expose] def funlockfileDecSpec (f lockcount : BitVec 64) : AbiSpec :=
  { stackNeed := 32,
    pre := fun rb => ⌜rb.x0 = f ∧ lockcount ≠ 1#64⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 lockcount),
    post := fun _ _ => ptsTo (f + 0x80#64) .full (leBytes64 (lockcount - 1#64)) }

/-- `funlockfile(f)` release path (`lockcount = 1`): unlists `f`, zeroes `lockcount`, tail-calls `__unlockfile(f)`. -/
@[expose] def funlockfileReleaseSpec (f : BitVec 64) (unStk ulkStk : Nat)
    (P : SepProp) (Q : MachineRegs → SepProp) : AbiSpec :=
  { stackNeed := max (32 + unStk) ulkStk,
    pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ P,
    post := fun _ rb' => Q rb' }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_lk (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_lk (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_pair_len_lk (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [leBytes64]

private theorem split_ptsTo_8_8_lk (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x ++ leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_lk]; exact Entails.rfl

private theorem merge_ptsTo_8_8_lk (a : BitVec 64) (x y : BitVec 64) :
    ptsTo a .full (leBytes64 x) ∗ ptsTo (a + 8#64) .full (leBytes64 y) ⊢
      ptsTo a .full (leBytes64 x ++ leBytes64 y) := by
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := leBytes64 x) (bs2 := leBytes64 y) (by simp [leBytes64])
  rw [h, leBytes64_len_lk]; exact Entails.rfl

private theorem split_ptsToUninit_32_lk (base : BitVec 64) :
    ptsToUninit base 32 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 := by
  have h1 := ptsToUninit_split base 16 16 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 8 8 (by decide)
  have ha : base + 16#64 + BitVec.ofNat 64 8 = base + 24#64 := by bv_omega
  rw [ha] at h2
  rw [show (32 : Nat) = 16 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]
  exact Entails.rfl

private theorem and_bfffffff_lk (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v &&& 13835058054208421887#64) = v &&& 0xbfffffff#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  have hbit : (13835058054208421887#64 : BitVec 64).getLsbD i = (0xbfffffff#32 : BitVec 32).getLsbD i := by
    have : ∀ j : Fin 32, (13835058054208421887#64 : BitVec 64).getLsbD j.val = (0xbfffffff#32 : BitVec 32).getLsbD j.val := by decide
    exact this ⟨i, hi⟩
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    hi, hi64, decide_true, Bool.true_and, hbit]

/-! ## 3. Machine-Code Proofs -/

private theorem ftry_unlist_noop_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (f : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ftrylockfile_unlist_locked_fileAtom.id)
      (CodeAtomLoaded ftrylockfile_unlist_locked_fileAtom pl) (ftryUnlistNoopSpec f) := by
  intro rb0 cap hsp hcap
  dsimp only [ftryUnlistNoopSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  rw [← hx0]
  have hlen0 : (leBytes64 0#64).length = 8 := leBytes64_len_lk _
  sym_steps
  sym_ret

public theorem ftry_unlist_head_solo_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTp : Dfrac) (lockcount : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ftrylockfile_unlist_locked_fileAtom.id)
      (CodeAtomLoaded ftrylockfile_unlist_locked_fileAtom pl)
      (ftryUnlistHeadSoloSpec tp f dqTp lockcount) := by
  intro rb0 cap hsp hcap
  dsimp only [ftryUnlistHeadSoloSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ lockcount ≠ 0#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  rw [← hx0]
  have hlenLc : (leBytes64 lockcount).length = 8 := leBytes64_len_lk _
  have hlenPr : (leBytes64 0#64 ++ leBytes64 0#64).length = 16 := leBytes64_pair_len_lk _ _
  have hlenTp : (leBytes64 rb0.x0).length = 8 := leBytes64_len_lk _
  sym_steps
  have hne0 : (lockcount == 0#64) = false := beq_false_of_ne hne
  sym_branch
  sym_steps
  sym_ret

private theorem ftrylockfile_reentrant_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock : BitVec 32) (lockcount : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ftrylockfileAtom.id)
      (CodeAtomLoaded ftrylockfileAtom pl)
      (ftrylockfileReentrantSpec tp f dqTid tid lock lockcount) := by
  intro rb0 cap hsp hcap
  dsimp only [ftrylockfileReentrantSpec, muslTlsTidPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ (lock &&& 0xbfffffff#32) = tid ∧ lockcount ≠ 0x7fffffffffffffff#64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hown, hneMax⟩ => ?_)
  rw [← hx0]
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_lk _
  have hlenTid : (leBytes32 tid).length = 4 := leBytes32_len_lk _
  have hlenLc : (leBytes64 lockcount).length = 8 := leBytes64_len_lk _
  sym_steps
  rw [and_bfffffff_lk, hown]
  sym_steps
  have hneM : (lockcount == 0x7fffffffffffffff#64) = false := beq_false_of_ne hneMax
  sym_branch
  sym_steps
  sym_ret

private theorem ftrylockfile_llsc_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64)
    (hal : (f + 0x8c#64).toNat % 4 = 0) (_hbnd : (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64)
    (rb0 : MachineRegs) (cap : Nat) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x1 = BitVec.zeroExtend 64 tid →
      rb.x2 = f + 0x8c#64 →
      rb.x4 = f →
      rb.x5 = tp →
      rb.x30 = rb0.x30 → rb.sp = rb0.sp →
      CalleeSavedPreserved rb0 rb →
      Reaches onExit (pl.atomAddr ftrylockfileAtom.id + 44#64)
        (CodeAtomLoaded ftrylockfileAtom pl ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ exclFuel k ∗
         tpidrOwn dqTid tp ∗ ptsTo (tp - 0xa8#64) dqTid (leBytes32 tid) ∗
         ptsTo (tp - 0x18#64) .full (leBytes64 0#64) ∗
         ptsTo (f + 0x80#64) .full (leBytes64 oldLc) ∗
         ptsTo (f + 0x8c#64) .full (leBytes32 0#32) ∗
         ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev ++ leBytes64 oldNext))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = 0#64⌝ ∗ tpidrOwn dqTid tp ∗ ptsTo (tp - 0xa8#64) dqTid (leBytes32 tid) ∗
          ptsTo (tp - 0x18#64) .full (leBytes64 f) ∗
          ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗
          ptsTo (f + 0x8c#64) .full (leBytes32 tid) ∗
          ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64)) := by
  intro k
  induction k with
  | zero =>
    intro rb h1 h2 h4 h5 h30 hsp hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 tid, x2 := f + 0x8c#64, x4 := f,
                              x5 := tp, x30 := rb0.x30, sp := rb0.sp } := by
      cases rb; dsimp only at h1 h2 h4 h5 h30 hsp; subst h1 h2 h4 h5 h30 hsp; rfl
    rw [hrb]
    have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_lk _
    have hlenLc : (leBytes64 oldLc).length = 8 := leBytes64_len_lk _
    have hlenTp : (leBytes64 0#64).length = 8 := leBytes64_len_lk _
    sym_steps
    sym_step
    · refine Reaches.mono_pre
        (P' := (ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev) ∗
                ptsTo (f + 0xd0#64 + 8#64) .full (leBytes64 oldNext)) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_lk (f + 0xd0#64) oldPrev oldNext) Entails.rfl)) ?_
      have hd8 : f + 0xd0#64 + 8#64 = f + 0xd8#64 := by bv_omega
      rw [hd8]
      have hlenP : (leBytes64 oldPrev).length = 8 := leBytes64_len_lk _
      have hlenN : (leBytes64 oldNext).length = 8 := leBytes64_len_lk _
      sym_steps
      have hm := merge_ptsTo_8_8_lk (f + 0xd0#64) 0#64 0#64
      rw [hd8] at hm
      refine Reaches.mono_pre
        (P' := ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
      sym_ret
    · omega
  | succ k' ih =>
    intro rb h1 h2 h4 h5 h30 hsp hcs
    have hrb : rb = { rb with x1 := BitVec.zeroExtend 64 tid, x2 := f + 0x8c#64, x4 := f,
                              x5 := tp, x30 := rb0.x30, sp := rb0.sp } := by
      cases rb; dsimp only at h1 h2 h4 h5 h30 hsp; subst h1 h2 h4 h5 h30 hsp; rfl
    rw [hrb]
    have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_lk _
    have hlenLc : (leBytes64 oldLc).length = 8 := leBytes64_len_lk _
    have hlenTp : (leBytes64 0#64).length = 8 := leBytes64_len_lk _
    sym_steps
    sym_step
    · refine Reaches.mono_pre
        (P' := (ptsTo (f + 0xd0#64) .full (leBytes64 oldPrev) ∗
                ptsTo (f + 0xd0#64 + 8#64) .full (leBytes64 oldNext)) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono (split_ptsTo_8_8_lk (f + 0xd0#64) oldPrev oldNext) Entails.rfl)) ?_
      have hd8 : f + 0xd0#64 + 8#64 = f + 0xd8#64 := by bv_omega
      rw [hd8]
      have hlenP : (leBytes64 oldPrev).length = 8 := leBytes64_len_lk _
      have hlenN : (leBytes64 oldNext).length = 8 := leBytes64_len_lk _
      sym_steps
      have hm := merge_ptsTo_8_8_lk (f + 0xd0#64) 0#64 0#64
      rw [hd8] at hm
      refine Reaches.mono_pre
        (P' := ptsTo (f + 0xd0#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hm Entails.rfl)) ?_
      sym_ret
    · sym_step
      refine Reaches.mono_pre (by sep_cancel) (ih _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { hcs with sp_eq := rfl }

private theorem ftrylockfile_acquire_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ftrylockfileAtom.id)
      (CodeAtomLoaded ftrylockfileAtom pl)
      (ftrylockfileAcquireSpec tp f dqTid tid oldLc oldPrev oldNext) := by
  intro rb0 cap hsp hcap
  dsimp only [ftrylockfileAcquireSpec, muslTlsTidPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, ⟨htne0, _, _⟩, hal, hbnd⟩ => ?_)
  rw [← hx0] at hal hbnd ⊢
  have hlen0 : (leBytes32 0#32).length = 4 := leBytes32_len_lk _
  have hlenTid : (leBytes32 tid).length = 4 := leBytes32_len_lk _
  refine Reaches.intro_exclFuel fun k => ?_
  sym_steps
  rw [and_bfffffff_lk]
  have h0b : (BitVec.truncate 32 0#64 &&& 0xbfffffff#32 : BitVec 32) = 0#32 := by decide
  sym_branch
  · exfalso; rw [h0b] at hbr; exact htne0 (beq_iff_eq.1 hbr).symm
  sym_step; sym_step; sym_step; sym_step
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      sep_perm)
    (ftrylockfile_llsc_loop_ok onExit pl tp rb0.x0 dqTid tid oldLc oldPrev oldNext hal hbnd rb0 cap k _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact {}

public theorem ftrylockfile_init_acquire_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp f : BitVec 64) (dqTid : Dfrac) (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr ftrylockfileAtom.id)
      (CodeAtomLoaded ftrylockfileAtom pl)
      (ftrylockfileInitAcquireSpec tp f dqTid tid oldLc oldPrev oldNext) := by
  intro rb0 cap hsp hcap
  dsimp only [ftrylockfileInitAcquireSpec, muslTlsTidPtsTo]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ ValidMuslTid tid ∧
      (f + 0x8c#64).toNat % 4 = 0 ∧ (f + 0x8c#64).toNat + 4 ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, ⟨htne0, ht30, ht31⟩, hal, hbnd⟩ => ?_)
  rw [← hx0] at hal hbnd ⊢
  have hlenNeg : (leBytes32 0xffffffff#32).length = 4 := leBytes32_len_lk _
  have hlenTid : (leBytes32 tid).length = 4 := leBytes32_len_lk _
  refine Reaches.intro_exclFuel fun k => ?_
  sym_steps
  rw [and_bfffffff_lk]
  have hfb : (BitVec.truncate 32 0xffffffff#64 &&& 0xbfffffff#32 : BitVec 32) = 0xbfffffff#32 := by decide
  sym_branch
  · exfalso
    rw [hfb] at hbr
    have heq := beq_iff_eq.1 hbr
    have hbit : (0xbfffffff#32 : BitVec 32).getLsbD 31 = true := by decide
    rw [heq] at hbit; exact Bool.false_ne_true (ht31.symm.trans hbit)
  sym_steps to 0x2c
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine sepConj_mono Entails.rfl (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      sep_perm)
    (ftrylockfile_llsc_loop_ok onExit pl tp rb0.x0 dqTid tid oldLc oldPrev oldNext hal hbnd rb0 cap k _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact {}

private theorem flockfile_fast_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTry : SepProp} [SepPersistent ctxTry]
    (f : BitVec 64) (tryStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt flockfileAtom.id 16 = none)
    (hTry : AbiCallOk onExit (pl.symAddr "ftrylockfile") ctxTry
      { stackNeed := tryStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr flockfileAtom.id)
      (CodeAtomLoaded flockfileAtom pl ∗ ctxTry)
      (flockfileFastSpec f tryStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [flockfileFastSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap32 : 32 ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hTry ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 32#64 + 24#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_32_lk (rb0.sp - 32#64)) Entails.rfl)) ?_
  sym_steps
  sym_call hTry
  refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret0 => ?_)
  sym_branch
  · exfalso; simp [hret0] at hbr
  have hlenX19 : (leBytes64 rb0.x19).length = 8 := leBytes64_len_lk _
  sym_steps
  sym_stack_free
  sym_ret

private theorem funlockfile_dec_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f lockcount : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr funlockfileAtom.id)
      (CodeAtomLoaded funlockfileAtom pl) (funlockfileDecSpec f lockcount) := by
  intro rb0 cap hsp hcap
  dsimp only [funlockfileDecSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f ∧ lockcount ≠ 1#64⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hne1⟩ => ?_)
  have hcap32 : 32 ≤ cap := hcap
  sym_stack_alloc 32
  rw [← hx0]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 32#64 + 24#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_32_lk (rb0.sp - 32#64)) Entails.rfl)) ?_
  have hlenLc : (leBytes64 lockcount).length = 8 := leBytes64_len_lk _
  have hlenX19 : (leBytes64 rb0.x19).length = 8 := leBytes64_len_lk _
  sym_steps
  have hne : (lockcount == 1#64) = false := beq_false_of_ne hne1
  sym_branch
  sym_steps
  sym_stack_free
  sym_ret

private theorem funlockfile_release_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUn ctxUlk : SepProp} [SepPersistent ctxUn] [SepPersistent ctxUlk]
    (f : BitVec 64) (unStk ulkStk : Nat) (P M : SepProp) (Q : MachineRegs → SepProp)
    (hVenUn : pl.veneerAt funlockfileAtom.id 48 = none)
    (hVenUlk : pl.veneerAt funlockfileAtom.id 68 = none)
    (hUn : AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUn
      { stackNeed := unStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ P,
        post := fun _ _ => ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ M })
    (hUlk : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
      { stackNeed := ulkStk,
        pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 0#64) ∗ M,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.atomAddr funlockfileAtom.id)
      (CodeAtomLoaded funlockfileAtom pl ∗ ctxUn ∗ ctxUlk)
      (funlockfileReleaseSpec f unStk ulkStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [funlockfileReleaseSpec] at hcap ⊢
  refine Reaches.mono_pre (P' := ⌜rb0.x0 = f⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap32 : 32 ≤ cap := by omega
  have hcapUlk : ulkStk ≤ cap := by omega
  sym_stack_alloc 32
  rw [← hx0] at hUn hUlk ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 32#64 + 16#64) 8 ∗
            ptsToUninit (rb0.sp - 32#64 + 24#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_32_lk (rb0.sp - 32#64)) Entails.rfl)) ?_
  have hlen1 : (leBytes64 1#64).length = 8 := leBytes64_len_lk _
  have hlenX19 : (leBytes64 rb0.x19).length = 8 := leBytes64_len_lk _
  sym_steps
  sym_call hUn
  sym_steps
  sym_stack_free
  sym_step
  let rb1 : MachineRegs := { rb_ret with x0 := rb0.x0, x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
                                         x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
                                         x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
                                         x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  have hcs01 : CalleeSavedPreserved rb0 rb1 :=
    { x19_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
      x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
      x28_eq := rfl, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
      d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq,
      d15_eq := hcs.d15_eq }
  have hUlkInst := hUlk rb1 cap hsp hcapUlk
  have hpre : (emp : SepProp) ⊢ ⌜rb1.x0 = rb0.x0⌝ := pure_intro rfl
  refine Reaches.conseq ?_ (fun pc' => ?_) hUlkInst
  · exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono hpre Entails.rfl) (by dsimp only [rb1]; sep_cancel))
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono Entails.rfl ?_
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (Q := ⌜CalleeSavedPreserved rb1 rb'⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hcs1 => ?_
    exact Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (Entails.trans (sepConj_mono (pure_intro (CalleeSavedPreserved.trans hcs01 hcs1)) Entails.rfl) (by sep_perm))

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `ftrylockfile_unlist_locked_file`, `ftrylockfile`, `flockfile`, `funlockfile`. -/
@[expose] def stdioLockExtraCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded ftrylockfile_unlist_locked_fileAtom pl ∗
  CodeAtomLoaded ftrylockfileAtom pl ∗
  CodeAtomLoaded flockfileAtom pl ∗
  CodeAtomLoaded funlockfileAtom pl

instance instSepPersistentStdioLockExtraCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioLockExtraCodeCtx pl) := by
  unfold stdioLockExtraCodeCtx; infer_instance

/-- Placement conditions for `ftrylockfile`, `flockfile`, `funlockfile`, and `ftrylockfile`'s `__unlist_locked_file`. -/
@[expose] def StdioLockExtraPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "ftrylockfile" = pl.atomAddr ftrylockfileAtom.id ∧
  pl.symAddr "flockfile" = pl.atomAddr flockfileAtom.id ∧
  pl.symAddr "funlockfile" = pl.atomAddr funlockfileAtom.id ∧
  pl.veneerAt flockfileAtom.id 16 = none ∧
  pl.veneerAt funlockfileAtom.id 48 = none ∧
  pl.veneerAt funlockfileAtom.id 68 = none

/-- Existential interface bundle for `ftrylockfile`, `flockfile`, `funlockfile`, and `ftrylockfile_unlist_locked_file`. -/
structure StdioLockExtraIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  ftrylockfile_reentrant_ok : ∀ tp f dqTid tid lock lockcount,
    AbiCallOk onExit (pl.symAddr "ftrylockfile") Ctx
      (ftrylockfileReentrantSpec tp f dqTid tid lock lockcount)
  ftrylockfile_acquire_ok : ∀ tp f dqTid tid oldLc oldPrev oldNext,
    AbiCallOk onExit (pl.symAddr "ftrylockfile") Ctx
      (ftrylockfileAcquireSpec tp f dqTid tid oldLc oldPrev oldNext)
  flockfile_fast_ok : ∀ {ctxTry : SepProp} [SepPersistent ctxTry]
      (f : BitVec 64) (tryStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "ftrylockfile") ctxTry
      { stackNeed := tryStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "flockfile") (Ctx ∗ ctxTry) (flockfileFastSpec f tryStk P Q)
  funlockfile_dec_ok : ∀ f lockcount,
    AbiCallOk onExit (pl.symAddr "funlockfile") Ctx (funlockfileDecSpec f lockcount)
  funlockfile_release_ok : ∀ {ctxUn ctxUlk : SepProp} [SepPersistent ctxUn] [SepPersistent ctxUlk]
      (f : BitVec 64) (unStk ulkStk : Nat) (P M : SepProp) (Q : MachineRegs → SepProp),
    AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUn
      { stackNeed := unStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ P,
        post := fun _ _ => ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ M } →
    AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
      { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 0#64) ∗ M,
        post := fun _ rb' => Q rb' } →
    AbiCallOk onExit (pl.symAddr "funlockfile") (Ctx ∗ ctxUn ∗ ctxUlk)
      (funlockfileReleaseSpec f unStk ulkStk P Q)

attribute [instance] StdioLockExtraIface.isPers

/-- Build `StdioLockExtraIface` from `StdioLockExtraPlacement`. -/
def mkStdioLockExtraIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioLockExtraPlacement pl) : StdioLockExtraIface onExit pl where
  Ctx := stdioLockExtraCodeCtx pl
  ftrylockfile_reentrant_ok tp f dqTid tid lock lockcount := by
    obtain ⟨hTry, _⟩ := hPl; rw [hTry]
    exact (ftrylockfile_reentrant_atom_ok onExit pl tp f dqTid tid lock lockcount).mono_ctx
      (by unfold stdioLockExtraCodeCtx; sep_cancel)
  ftrylockfile_acquire_ok tp f dqTid tid oldLc oldPrev oldNext := by
    obtain ⟨hTry, _⟩ := hPl; rw [hTry]
    exact (ftrylockfile_acquire_atom_ok onExit pl tp f dqTid tid oldLc oldPrev oldNext).mono_ctx
      (by unfold stdioLockExtraCodeCtx; sep_cancel)
  flockfile_fast_ok f tryStk P Q hTry := by
    obtain ⟨_, hFlk, _, hvFlk, _⟩ := hPl; rw [hFlk]
    exact (flockfile_fast_atom_ok onExit pl f tryStk P Q hvFlk hTry).mono_ctx
      (by unfold stdioLockExtraCodeCtx; sep_cancel)
  funlockfile_dec_ok f lockcount := by
    obtain ⟨_, _, hUlk, _⟩ := hPl; rw [hUlk]
    exact (funlockfile_dec_atom_ok onExit pl f lockcount).mono_ctx
      (by unfold stdioLockExtraCodeCtx; sep_cancel)
  funlockfile_release_ok f unStk ulkStk P M Q hUn hUlk := by
    obtain ⟨_, _, hFun, _, hv1, hv2⟩ := hPl; rw [hFun]
    exact (funlockfile_release_atom_ok onExit pl f unStk ulkStk P M Q hv1 hv2 hUn hUlk).mono_ctx
      (by unfold stdioLockExtraCodeCtx; sep_cancel)

theorem mkStdioLockExtraIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioLockExtraPlacement pl) :
    (mkStdioLockExtraIface onExit pl hPl).Ctx = stdioLockExtraCodeCtx pl := by
  unfold mkStdioLockExtraIface; rfl

@[fn_spec "ftrylockfile"]
theorem ftrylockfile_reentrant_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp f : BitVec 64) (dqTid : Dfrac) (tid lock : BitVec 32) (lockcount : BitVec 64)
    (hsym : pl.symAddr "ftrylockfile" = pl.atomAddr ftrylockfileAtom.id) :
    AbiCallOk onExit (pl.symAddr "ftrylockfile")
      (CodeAtomLoaded ftrylockfileAtom pl)
      (ftrylockfileReentrantSpec tp f dqTid tid lock lockcount) := by
  rw [hsym]; exact ftrylockfile_reentrant_atom_ok onExit pl tp f dqTid tid lock lockcount

@[fn_spec "ftrylockfile"]
theorem ftrylockfile_acquire_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp f : BitVec 64) (dqTid : Dfrac) (tid : BitVec 32) (oldLc oldPrev oldNext : BitVec 64)
    (hsym : pl.symAddr "ftrylockfile" = pl.atomAddr ftrylockfileAtom.id) :
    AbiCallOk onExit (pl.symAddr "ftrylockfile")
      (CodeAtomLoaded ftrylockfileAtom pl)
      (ftrylockfileAcquireSpec tp f dqTid tid oldLc oldPrev oldNext) := by
  rw [hsym]; exact ftrylockfile_acquire_atom_ok onExit pl tp f dqTid tid oldLc oldPrev oldNext

@[fn_spec "flockfile"]
theorem flockfile_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTry : SepProp} [SepPersistent ctxTry]
    (f : BitVec 64) (tryStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "flockfile" = pl.atomAddr flockfileAtom.id)
    (hvFlk : pl.veneerAt flockfileAtom.id 16 = none)
    (hTry : AbiCallOk onExit (pl.symAddr "ftrylockfile") ctxTry
      { stackNeed := tryStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "flockfile")
      (CodeAtomLoaded flockfileAtom pl ∗ ctxTry) (flockfileFastSpec f tryStk P Q) := by
  rw [hsym]; exact flockfile_fast_atom_ok onExit pl f tryStk P Q hvFlk hTry

@[fn_spec "funlockfile"]
theorem funlockfile_dec_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (f lockcount : BitVec 64)
    (hsym : pl.symAddr "funlockfile" = pl.atomAddr funlockfileAtom.id) :
    AbiCallOk onExit (pl.symAddr "funlockfile")
      (CodeAtomLoaded funlockfileAtom pl) (funlockfileDecSpec f lockcount) := by
  rw [hsym]; exact funlockfile_dec_atom_ok onExit pl f lockcount

@[fn_spec "funlockfile"]
theorem funlockfile_release_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxUn ctxUlk : SepProp} [SepPersistent ctxUn] [SepPersistent ctxUlk]
    (f : BitVec 64) (unStk ulkStk : Nat) (P M : SepProp) (Q : MachineRegs → SepProp)
    (hsym : pl.symAddr "funlockfile" = pl.atomAddr funlockfileAtom.id)
    (hv1 : pl.veneerAt funlockfileAtom.id 48 = none)
    (hv2 : pl.veneerAt funlockfileAtom.id 68 = none)
    (hUn : AbiCallOk onExit (pl.symAddr "__unlist_locked_file") ctxUn
      { stackNeed := unStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ P,
        post := fun _ _ => ptsTo (f + 0x80#64) .full (leBytes64 1#64) ∗ M })
    (hUlk : AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
      { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ ptsTo (f + 0x80#64) .full (leBytes64 0#64) ∗ M,
        post := fun _ rb' => Q rb' }) :
    AbiCallOk onExit (pl.symAddr "funlockfile")
      (CodeAtomLoaded funlockfileAtom pl ∗ ctxUn ∗ ctxUlk)
      (funlockfileReleaseSpec f unStk ulkStk P Q) := by
  rw [hsym]; exact funlockfile_release_atom_ok onExit pl f unStk ulkStk P M Q hv1 hv2 hUn hUlk

end

end VerifiedLibraries.MuslRust
