/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Io.StdinRead
import ProofLib.Pure.Bytes

/-!
# Rust `StdinLock::read_vectored` Proof (`VerifiedLibraries.RustStd.Proofs.Io.StdinReadVectored`)

Placement-generic `AtomSep` specification for `<std::io::StdinLock as Read>::read_vectored`
(`660 B`), covering all small `iovec` arrays (`iovs.length < 5`, where the scalar `iov_len` sum
loop runs and bypasses NEON) on the direct `readv` bypass path (`pos = filled ∧ cap ≤ sum(iov_len)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Alias & Private Helpers -/

public abbrev stdinLockReadVectoredAtom : CodeAtom :=
  rNvXs6_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_4Read13read_vectoredAtom

private theorem word64_readSlice_pair0_rv (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 0).take 8 = leBytes64 a := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem word64_readSlice_pair8_rv (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 8) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 8).take 8 = leBytes64 b := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

public section

@[expose] def stdinLockReadVectoredCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stdinLockReadVectoredAtom pl

instance instSepPersistentStdinLockReadVectoredCode (pl : LinkPlacement) :
    SepPersistent (stdinLockReadVectoredCode pl) := by
  unfold stdinLockReadVectoredCode; infer_instance

@[expose] def stdinLockReadVectoredPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdinLockReadVectoredSym = pl.atomAddr stdinLockReadVectoredAtom.id ∧
  pl.veneerAt stdinLockReadVectoredAtom.id 0xec = none

/-- Separation-logic ownership of the `iov_len` fields (`[base + 16*i + 8]`) of a list of
    `iovec` length entries starting at `lenPtr = iovPtr + 8`. -/
@[expose] def IovLenFields : BitVec 64 → Dfrac → List (BitVec 64) → SepProp
  | _, _, [] => emp
  | p, dq, l :: ls => ptsToU64 p dq l ∗ IovLenFields (p + 16#64) dq ls

/-- Wrapping sum of `iov_len` entries in a `List (BitVec 64)`. -/
@[expose] def iovLenSum : List (BitVec 64) → BitVec 64
  | [] => 0#64
  | l :: ls => l + iovLenSum ls

private theorem iov_sum_loop {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded stdinLockReadVectoredAtom pl)
    (dq : Dfrac) (ls : List (BitVec 64)) (hpos : 0 < ls.length) (hlt5 : ls.length < 5)
    (p acc : BitVec 64) (rb : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hcont : ∀ rb',
      rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x2 = rb.x2 →
      rb'.x9 = iovLenSum ls + acc →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
      rb'.sp = rb.sp → rb'.simd = rb.simd →
      Reaches onExit (pl.atomAddr stdinLockReadVectoredAtom.id + 0xb8#64)
        (ctx ∗ regsOwn rb' ∗ IovLenFields p dq ls ∗ R) post) :
    Reaches onExit (pl.atomAddr stdinLockReadVectoredAtom.id + 0xa8#64)
      (ctx ∗ regsOwn { rb with x8 := BitVec.ofNat 64 ls.length, x9 := acc, x10 := p } ∗
        IovLenFields p dq ls ∗ R) post := by
  induction ls generalizing p acc rb R with
  | nil => simp at hpos
  | cons l rest ih =>
    dsimp only [IovLenFields, iovLenSum] at hcont ⊢
    cases rest with
    | nil =>
      sym_step; sym_step; sym_step; sym_step
      refine Reaches.mono_pre
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (show ptsToU64 p dq l ∗ IovLenFields (p + 16#64) dq [] ∗ R ⊢
            (ptsToU64 p dq l ∗ IovLenFields (p + 16#64) dq []) ∗ R by sep_perm))) ?_
      refine hcont _ rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      simp only [iovLenSum]; bv_omega
    | cons l2 rest2 =>
      simp only [List.length_cons]
      sym_step; sym_step; sym_step
      have hrest2 : rest2.length < 3 := by simp at hlt5; omega
      have hsub : BitVec.ofNat 64 (rest2.length + 1 + 1) - 1#64 =
          BitVec.ofNat 64 (rest2.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      sym_branch hne
      · refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn { rb with
              x8 := BitVec.ofNat 64 (l2 :: rest2).length,
              x9 := l + acc, x10 := p + 16#64, x11 := l,
              pstate := subPState (BitVec.ofNat 64 (rest2.length + 1 + 1)) 1#64 } ∗
            IovLenFields (p + 16#64) dq (l2 :: rest2) ∗ (ptsToU64 p dq l ∗ R))
          (by simp only [List.length_cons, hsub]; sep_perm) ?_
        refine ih (by simp) (by simp; omega) (p + 16#64) (l + acc)
          { rb with x11 := l, pstate := subPState (BitVec.ofNat 64 (rest2.length + 1 + 1)) 1#64 }
          (ptsToU64 p dq l ∗ R) ?_
        intro rb' h0 h1 h2 h9 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 hsp hsimd
        have h9' : rb'.x9 = l + iovLenSum (l2 :: rest2) + acc := by
          rw [h9]; bv_omega
        exact (hcont rb' h0 h1 h2 h9' h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 hsp hsimd).mono_pre
          (by sep_perm)
      · exfalso
        have heq : BitVec.ofNat 64 (rest2.length + 1 + 1) = 1#64 := by simpa using hne
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega

/-- Small-iovec (`iovLens.length < 5`) direct bypass spec for `StdinLock::read_vectored`:
    when `pos = filled` and `cap ≤ iovLenSum iovLens`, resets `pos := 0, filled := 0`,
    calls `readv(0, iovPtr, iovLens.length)`, and returns `Ok(nread)`. -/
@[expose] def stdinLockReadVectoredSpec (innerStack : Nat)
    (lockPtr mutexPtr bufPtr cap pos iovPtr nread : BitVec 64)
    (dqLock dqIov : Dfrac) (iovLens : List (BitVec 64))
    (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 96 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = iovPtr ∧ rb.x2 = BitVec.ofNat 64 iovLens.length ∧
      iovLens.length < 5 ∧ cap ≤ iovLenSum iovLens ∧ nread + 1#64 ≠ 0#64⌝ ∗
    ptsToU64 lockPtr dqLock mutexPtr ∗
    BufReaderStdinHdr (mutexPtr + 8#64) bufPtr cap pos pos ∗
    IovLenFields (iovPtr + 8#64) dqIov iovLens ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = nread⌝ ∗
    ptsToU64 lockPtr dqLock mutexPtr ∗
    BufReaderStdinHdr (mutexPtr + 8#64) bufPtr cap 0#64 0#64 ∗
    IovLenFields (iovPtr + 8#64) dqIov iovLens ∗ postIo

#derive_abi_frames stdinLockReadVectoredSpec

@[fn_spec "_RNvXs6_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_4Read13read_vectored"]
theorem stdin_lock_read_vectored_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (lockPtr mutexPtr bufPtr cap pos iovPtr nread : BitVec 64)
    (dqLock dqIov : Dfrac) (iovLens : List (BitVec 64))
    (preIo postIo : SepProp)
    (hpl : stdinLockReadVectoredPlacementOk pl)
    (hcode : ctx ⊢ stdinLockReadVectoredCode pl)
    (hreadv : AbiCallOk onExit (pl.symAddr "readv") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1 = iovPtr ∧ rb.x2 = BitVec.ofNat 64 iovLens.length⌝ ∗
          preIo
        post := fun _ rb' =>
          ⌜rb'.x0 = nread⌝ ∗ postIo }) :
    AbiCallOk onExit (pl.symAddr stdinLockReadVectoredSym) ctx
      (stdinLockReadVectoredSpec innerStack lockPtr mutexPtr bufPtr cap pos iovPtr nread
        dqLock dqIov iovLens preIo postIo) := by
  obtain ⟨hsym, hven_ec⟩ := hpl
  unfold stdinLockReadVectoredCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdinLockReadVectoredSpec, BufReaderStdinHdr]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = lockPtr ∧ rb0.x1 = iovPtr ∧ rb0.x2 = BitVec.ofNat 64 iovLens.length ∧
        iovLens.length < 5 ∧ cap ≤ iovLenSum iovLens ∧ nread + 1#64 ≠ 0#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + innerStack) ∗
        ptsToU64 lockPtr dqLock mutexPtr ∗
        ptsToU64 (mutexPtr + 8#64) .full bufPtr ∗
        ptsToU64 (mutexPtr + 8#64 + 8#64) .full cap ∗
        ptsToU64 (mutexPtr + 8#64 + 16#64) .full pos ∗
        ptsToU64 (mutexPtr + 8#64 + 24#64) .full pos ∗
        IovLenFields (iovPtr + 8#64) dqIov iovLens ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlt5, hcap, hne⟩ => ?_)
  have h16 : mutexPtr + 8#64 + 8#64 = mutexPtr + 16#64 := by bv_omega
  have h24 : mutexPtr + 8#64 + 16#64 = mutexPtr + 24#64 := by bv_omega
  have h32 : mutexPtr + 8#64 + 24#64 = mutexPtr + 32#64 := by bv_omega
  have h24_8 : mutexPtr + 24#64 + 8#64 = mutexPtr + 32#64 := by bv_omega
  have h24_m8 : mutexPtr + 24#64 + (-8#64) = mutexPtr + 16#64 := by bv_omega
  simp only [h16, h24, h32]
  have hpos_pair : ptsToU64 (mutexPtr + 24#64) .full pos ∗ ptsToU64 (mutexPtr + 32#64) .full pos =
      ptsTo (mutexPtr + 24#64) .full (leBytes64 pos ++ leBytes64 pos) := by
    rw [← h24_8]
    have h := ptsTo_append (addr := mutexPtr + 24#64) (dq := .full)
      (bs1 := leBytes64 pos) (bs2 := leBytes64 pos) (by simp [leBytes64])
    simpa [ptsToU64, leBytes64] using h.symm
  have hzero_pair : ptsTo (mutexPtr + 24#64) .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 (mutexPtr + 24#64) .full 0#64 ∗ ptsToU64 (mutexPtr + 32#64) .full 0#64 := by
    rw [← h24_8]
    have h := ptsTo_append (addr := mutexPtr + 24#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp [leBytes64])
    simpa [ptsToU64, leBytes64] using h
  -- Allocate stack first so `96 ≤ rb0.sp.toNat` is in scope for `hjoin`.
  rw [← hx0]
  sym_stack_alloc 96
  sym_steps
  rw [hx0, hx1, hx2]
  have hjoin : ∀ (rb1 : MachineRegs),
      rb1.x2 = BitVec.ofNat 64 iovLens.length →
      rb1.x9 = iovLenSum iovLens →
      rb1.x19 = iovPtr →
      rb1.x22 = mutexPtr →
      rb1.x29 = rb0.sp - 96#64 →
      rb1.sp = rb0.sp - 96#64 →
      rb1.simd = rb0.simd →
      Reaches onExit (pl.atomAddr stdinLockReadVectoredAtom.id + 0xb8#64)
        (ctx ∗ regsOwn rb1 ∗
          StackBelow (rb0.sp - 96#64) (96 + innerStack - 96) ∗
          ptsTo (rb0.sp - 96#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
          ptsTo (rb0.sp - 96#64 + 16#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
          ptsTo (rb0.sp - 96#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
          ptsTo (rb0.sp - 96#64 + 16#64 + 16#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
          ptsTo (rb0.sp - 96#64 + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
          ptsTo (rb0.sp - 96#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToU64 lockPtr dqLock mutexPtr ∗
          ptsToU64 (mutexPtr + 8#64) .full bufPtr ∗
          ptsToU64 (mutexPtr + 16#64) .full cap ∗
          ptsTo (mutexPtr + 24#64) .full (leBytes64 pos ++ leBytes64 pos) ∗
          IovLenFields (iovPtr + 8#64) dqIov iovLens ∗ preIo)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
            regsOwn rb' ∗
            StackBelow rb0.sp (96 + innerStack) ∗
            ⌜rb'.x0 = 0#64 ∧ rb'.x1 = nread⌝ ∗
            ptsToU64 lockPtr dqLock mutexPtr ∗
            (ptsToU64 (mutexPtr + 8#64) .full bufPtr ∗
              ptsToU64 (mutexPtr + 16#64) .full cap ∗
              ptsToU64 (mutexPtr + 24#64) .full 0#64 ∗
              ptsToU64 (mutexPtr + 32#64) .full 0#64) ∗
            IovLenFields (iovPtr + 8#64) dqIov iovLens ∗ postIo) := by
    intro rb1 h2 h9 h19 h22 h29 hsp1 hsimd1
    have hrb1 : rb1 = { rb1 with
        x2 := BitVec.ofNat 64 iovLens.length, x9 := iovLenSum iovLens,
        x19 := iovPtr, x22 := mutexPtr, x29 := rb0.sp - 96#64,
        sp := rb0.sp - 96#64, simd := rb0.simd } := by
      cases rb1; simp_all
    rw [hrb1]
    sym_steps
    sym_branch hlo
    · exfalso
      have hlt : iovLenSum iovLens < cap := by simpa using hlo
      exact (BitVec.not_le.mpr hlt) hcap
    · have hlt1024 : BitVec.ofNat 64 iovLens.length < 1024#64 := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
      sym_steps
      simp only [hlt1024, decide_true, ↓reduceIte]
      sym_call (hreadv)
      apply Reaches.assert_pure (φ := rb_ret.x0 = nread) (by sep_frame); intro hret
      rw [hret]
      sym_steps
      sym_branch hcmn
      · exfalso; exact hne (beq_iff_eq.mp hcmn)
      · sym_steps
        sym_stack_free
        rw [hzero_pair]
        simp only [word64_readSlice_pair0_rv, word64_readSlice_pair8_rv]
        sym_ret!
  have hpos_ent : ptsToU64 (mutexPtr + 24#64) .full pos ∗ ptsToU64 (mutexPtr + 32#64) .full pos ⊢
      ptsTo (mutexPtr + 24#64) .full (leBytes64 pos ++ leBytes64 pos) := by
    rw [hpos_pair]; exact Entails.rfl
  refine Reaches.mono_pre
    (P' := ptsTo (mutexPtr + 24#64) .full (leBytes64 pos ++ leBytes64 pos) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hpos_ent Entails.rfl)) ?_
  cases iovLens with
  | nil =>
    sym_step; sym_step; sym_step
    let rbNil : MachineRegs :=
      { rb0 with
        x0 := lockPtr, x1 := iovPtr, x2 := 0#64, x9 := 0#64,
        x19 := iovPtr, x22 := mutexPtr, x29 := rb0.sp - 96#64, sp := rb0.sp - 96#64 }
    exact (hjoin rbNil rfl rfl rfl rfl rfl rfl rfl).mono_pre (by sep_perm)
  | cons l rest =>
    have hrest_lt4 : rest.length < 4 := by simp at hlt5; omega
    have hlt5_bv : ¬ (5#64 ≤ BitVec.ofNat 64 (rest.length + 1)) := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    sym_branch hcbz
    · exfalso
      have heq : BitVec.ofNat 64 (rest.length + 1) = 0#64 := beq_iff_eq.mp hcbz
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    · sym_steps
      sym_branch hhs
      · exfalso; exact hlt5_bv (by simpa using hhs)
      · sym_steps
        have hlen_eq : BitVec.ofNat 64 (rest.length + 1) = BitVec.ofNat 64 (l :: rest).length := by
          simp [List.length_cons]
        let rbLoop : MachineRegs :=
          { rb0 with
            x0 := lockPtr, x1 := iovPtr, x2 := BitVec.ofNat 64 (l :: rest).length,
            x19 := iovPtr, x22 := mutexPtr, x29 := rb0.sp - 96#64, sp := rb0.sp - 96#64,
            pstate := subPState (BitVec.ofNat 64 (rest.length + 1)) 5#64 }
        refine (iov_sum_loop hcode dqIov (l :: rest) (by simp) hlt5 (iovPtr + 8#64) 0#64 rbLoop _ _ ?_).mono_pre
          (by simp only [rbLoop, hlen_eq]; sep_perm)
        intro rb' _ _ h2' h9 h19 _ _ h22 _ _ _ _ _ _ h29 _ hsp' hsimd'
        have h9' : rb'.x9 = iovLenSum (l :: rest) := by rw [h9]; bv_omega
        exact (hjoin rb' h2' h9' h19 h22 h29 hsp' (by simpa [rbLoop] using hsimd')).mono_pre (by sep_perm)

end

end VerifiedLibraries.RustStd
