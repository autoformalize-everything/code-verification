/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import CaseStudies.Hashbrown.Proofs.Base
import VerifiedLibraries.RustStd.Proofs.Io.Stderr

/-!
# `std::io::Stderr::write_all` Verification (`CaseStudies.Hashbrown.Proofs.V2.Stderr`)

Adapts `VerifiedLibraries.RustStd.Proofs.Io.Stderr` to the `hashbrown_cli` `stderrStream` write path:

1. Musl `write(2, buf, count)` (`muslStderrWriteSpec`, composing `__syscall_cp_c` /
   `__syscall_cp` via `step_atom_svc_write_stderr_noReloc` with `__syscall_ret`).
2. `<std::sys::stdio::unix::Stderr as std::io::Write>::write_all` (`unixStderrWriteAllAtom`).
3. `<&std::io::Stderr as std::io::Write>::write_all` (`stderrRefWriteAllAtom`), acquiring and
   releasing the uncontended `ReentrantLock<RefCell<StderrRaw>>` in `stderr::INSTANCE`
   (`BssDataAtomInit stderrInstanceDataAtom pl`).
4. `<std::io::Stderr as std::io::Write>::write_all` (`stderrWriteAllAtom`, `@[fn_spec]`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Static Placement & Persistent Code Context -/

/-- Mangled symbol for `<&std::io::Stderr as std::io::Write>::write_all`. -/
abbrev stderrRefWriteAllSym : String :=
  "_RNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"

/-- Static symbol-to-atom, alignment/bounds, and non-veneer placement invariants for `Stderr`. -/
structure StderrPlacement (pl : LinkPlacement) : Prop where
  sym_stderr_write_all : pl.symAddr stderrWriteAllSym = pl.atomAddr stderrWriteAllAtom.id := by decide
  sym_stderr_ref_write_all :
    pl.symAddr stderrRefWriteAllSym = pl.atomAddr stderrRefWriteAllAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_syscall_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_syscall_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_syscall_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_syscall_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_cas4_acq :
    pl.symAddr "__aarch64_cas4_acq" =
      pl.atomAddr VerifiedLibraries.RustStd.aarch64_cas4_acqAtom.id := by decide
  sym_swp4_rel :
    pl.symAddr "__aarch64_swp4_rel" =
      pl.atomAddr VerifiedLibraries.RustStd.aarch64_swp4_relAtom.id := by decide
  stderr_align : (pl.atomAddr stderrInstanceDataAtom.id).toNat % 8 = 0 := by decide
  stderr_bound : (pl.atomAddr stderrInstanceDataAtom.id).toNat + 24 ≤ 2 ^ 64 := by decide
  ven_cp_c : pl.veneerAt syscall_cpAtom.id 0x0 = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by decide
  ven_unix_write : pl.veneerAt unixStderrWriteAllAtom.id 0x64 = none := by decide
  ven_ref_cas : pl.veneerAt stderrRefWriteAllAtom.id 0xc4 = none := by decide
  ven_ref_unix : pl.veneerAt stderrRefWriteAllAtom.id 0xf0 = none := by decide
  ven_ref_swp : pl.veneerAt stderrRefWriteAllAtom.id 0x158 = none := by decide
  ven_stderr_ref : pl.veneerAt stderrWriteAllAtom.id 0x14 = none := by decide

/-- Persistent code and GOT context required by `Stderr::write_all`. -/
@[expose] def StderrCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stderrWriteAllAtom pl ∗
  CodeAtomLoaded stderrRefWriteAllAtom pl ∗
  CodeAtomLoaded unixStderrWriteAllAtom pl ∗
  GotSlotFrozen pl (.sym VerifiedLibraries.RustStd.osFunctionsSym false) ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_cas4_acqAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_swp4_relAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentStderrCodeCtx (pl : LinkPlacement) :
    SepPersistent (StderrCodeCtx pl) := by
  unfold StderrCodeCtx; infer_instance

/-! ## 2. Musl `write(2, buf, count)` on `stderrStream` -/

/-- Contract for `__syscall_cp_c(SYS_write, 2, buf, count, ...)` on `stderrStream`. -/
@[expose] def sccpWriteStderrSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stderrStream errBytes
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x3⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames sccpWriteStderrSpec

/-- `syscall_cp_cAtom` satisfies `sccpWriteStderrSpec dq bs errBytes`. -/
theorem syscall_cp_c_write_stderr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteStderrSpec dq bs errBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [sccpWriteStderrSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    (CodeAtomLoaded syscall_cp_cAtom pl ∗ regsOwn rb ∗
      ptsTo rb.x2 dq bs ∗ stderrStream errBytes ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hlen, hpos, hmax⟩
  sym_steps
  apply step_atom_svc_write_stderr_noReloc (atom := syscall_cp_cAtom) (pl := pl) (off := 0x1c)
    (hmax := hmax) (hzero := fun hnil => by subst hnil; simp at hpos) (Entails.refl _)
  · exact hx0
  · exact hx1
  · exact hlen
  · have hpc : (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64 =
        pl.atomAddr syscall_cp_cAtom.id + 32#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc]
    sym_steps
    sym_ret

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteStderrSpec dq bs errBytes`. -/
theorem syscall_cp_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteStderrSpec dq bs errBytes) := by
  rw [hsym]
  intro rb cap hsp hcap
  sym_jump
  rw [hsym_c]
  exact Reaches.mono_pre (by sep_frame)
    (syscall_cp_c_write_stderr_atom_ok onExit pl dq bs errBytes rb cap hsp hcap)

/-- Contract for `write(2, buf, count)` (`stackNeed := 32`). -/
@[expose] def muslStderrWriteSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧ rb.x2 < syscallErrThreshold ∧
      0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stderrStream errBytes
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x2⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames muslStderrWriteSpec

attribute [local simp]
  sccpWriteStderrSpec_frameX16 sccpWriteStderrSpec_frameX30
  muslStderrWriteSpec_frameX16 muslStderrWriteSpec_frameX30

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

/-- Musl `write` (`writeAtom`) satisfies `muslStderrWriteSpec dq bs errBytes`. -/
theorem musl_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hcode_w : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl) :
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes) := by
  rw [hpl.sym_write]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStderrWriteSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hlen, hcnt, hpos, hmax⟩
  have hcp_ctx : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl := by
    have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
    exact Entails.trans hdup (sepConj_mono hcode_cp hcode_cpc)
  have hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpWriteStderrSpec dq bs errBytes) :=
    AbiCallOk.mono_ctx hcp_ctx
      (syscall_cp_write_stderr_sym_ok dq bs errBytes
        hpl.sym_syscall_cp hpl.sym_syscall_cp_c hpl.ndef_syscall_cp_c hpl.ven_cp_c)
  have hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx hcode_ret (syscall_ret_sym_fast_ok hpl.sym_syscall_ret)
  have hven_cp := hpl.ven_write_cp
  have hven_ret := hpl.ven_write_ret
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 2#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  apply Reaches.assert_pure (φ := rb_ret.x0 = rb.x2) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_call hret

/-! ## 3. Placement Transport Helper & `<unix::Stderr as Write>::write_all` -/

/-- Rebind only the internal symbol `unixStderrWriteAllSym` to `pl.atomAddr unixStderrWriteAllAtom.id`,
    leaving every atom address, GOT slot, veneer, and every other symbol unchanged. -/
private def withUnixStderrSym (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == VerifiedLibraries.RustStd.unixStderrWriteAllSym then
        pl.atomAddr unixStderrWriteAllAtom.id
      else pl.symAddr s }

private theorem codeAtomLoaded_withUnixStderrSym {atom : CodeAtom} {pl : LinkPlacement}
    (hno : atom.relocs.all (fun r =>
      match r.target with
      | .sym s _ => s != VerifiedLibraries.RustStd.unixStderrWriteAllSym
      | .atom _ _ => true) = true)
    (hpa : relocPairTargetsAgree atom.relocs atom.relocs = true) :
    CodeAtomLoaded atom (withUnixStderrSym pl) = CodeAtomLoaded atom pl := by
  refine CodeAtomLoaded.eq_of_transport rfl rfl rfl ?_ hpa
  have hmem : ∀ r ∈ atom.relocs,
      RelocCompat (withUnixStderrSym pl) pl atom.id atom.id r r := by
    intro r hr
    have hne := List.all_eq_true.mp hno r hr
    refine ⟨rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    cases ht : r.target with
    | atom id secOff => rfl
    | sym s weak =>
      rw [ht] at hne
      have hne_s : s ≠ VerifiedLibraries.RustStd.unixStderrWriteAllSym := by
        simpa [bne] using hne
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, withUnixStderrSym, hne_s]
  clear hno
  generalize atom.relocs = rs at hmem ⊢
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    exact .cons (hmem r (List.mem_cons_self ..))
      (ih fun r' hr' => hmem r' (List.mem_cons_of_mem _ hr'))

private theorem stderrWriteFd2FullSpec_of_musl {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hmax : bs.length ≤ MAX_RW_COUNT)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes)) :
    AbiCallOk onExit (pl.symAddr "write") ctx
      (VerifiedLibraries.RustStd.stderrWriteFd2FullSpec 32 bufPtr dq bs
        (stderrStream errBytes) (stderrStream (errBytes ++ bs))) := by
  intro rb cap hsp hcap
  dsimp only [VerifiedLibraries.RustStd.stderrWriteFd2FullSpec]
  refine Reaches.mono_pre (P' :=
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      0 < bs.length ∧ bs.length < 2 ^ 63⌝ ∗
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo bufPtr dq bs ∗ stderrStream errBytes))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hx1, hx2, hpos, _⟩ => ?_)
  have hlt64 : bs.length < 2 ^ 64 := by unfold MAX_RW_COUNT at hmax; omega
  have hx2_toNat : rb.x2.toNat = bs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hlt_thr : rb.x2 < syscallErrThreshold := by
    rw [BitVec.lt_def, hx2_toNat]
    unfold syscallErrThreshold MAX_RW_COUNT at *
    bv_omega
  have hw := hwrite rb cap hsp hcap
  dsimp only [muslStderrWriteSpec] at hw
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧ rb.x2 < syscallErrThreshold ∧
        0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT⌝ ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes))
      ?_ hw)
  · rw [hx1, hx2]; exact Entails.rfl
  · rw [hx1]
    exact Entails.trans (pure_sepConj_intro_left (φ := rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧
        rb.x2 < syscallErrThreshold ∧ 0 < bs.length ∧ bs.length ≤ MAX_RW_COUNT)
      ⟨hfd, hx2_toNat, hlt_thr, hpos, hmax⟩ Entails.rfl) (by sep_perm)

/-- Contract for `<std::sys::stdio::unix::Stderr as std::io::Write>::write_all`:
    `x0` (`&mut unix::Stderr`) is unused, `(x1, x2) = (bufPtr, bs.length)`. -/
@[expose] def unixStderrWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo bufPtr dq bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dq bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames unixStderrWriteAllSpec

/-- `unixStderrWriteAllAtom` satisfies `unixStderrWriteAllSpec bufPtr dq bs errBytes`. -/
theorem unix_stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym VerifiedLibraries.RustStd.osFunctionsSym false))
    (hven_write : pl.veneerAt unixStderrWriteAllAtom.id 0x64 = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes)) :
    AbiCallOk onExit (pl.atomAddr unixStderrWriteAllAtom.id) ctx
      (unixStderrWriteAllSpec bufPtr dq bs errBytes) := by
  by_cases hmax : bs.length ≤ MAX_RW_COUNT
  · let pl' := withUnixStderrSym pl
    have hcode' : ctx ⊢ VerifiedLibraries.RustStd.unixStderrWriteAllCode pl' := by
      unfold VerifiedLibraries.RustStd.unixStderrWriteAllCode
      rw [codeAtomLoaded_withUnixStderrSym (by decide) (by decide)]
      refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono hcode ?_)
      exact hgot
    have hsym_ok := VerifiedLibraries.RustStd.unix_stderr_write_all_sym_ok
      (onExit := onExit) (pl := pl') 32 bufPtr dq bs (stderrStream errBytes) (stderrStream (errBytes ++ bs))
      ⟨by simp [pl', withUnixStderrSym], hven_write⟩ hcode'
      (fun _ => stderrWriteFd2FullSpec_of_musl bufPtr dq bs errBytes hmax hwrite)
    have haddr : pl'.symAddr VerifiedLibraries.RustStd.unixStderrWriteAllSym =
        pl.atomAddr unixStderrWriteAllAtom.id := by
      simp [pl', withUnixStderrSym]
    rw [haddr] at hsym_ok
    refine hsym_ok.conseq (Nat.le_refl 144) (fun rb => ?_)
      (fun _ _ => by
        dsimp only [unixStderrWriteAllSpec, VerifiedLibraries.RustStd.unixStderrWriteAllParamSpec]
        exact Entails.rfl)
    dsimp only [unixStderrWriteAllSpec, VerifiedLibraries.RustStd.unixStderrWriteAllParamSpec]
    apply pure_sepConj_elim_left
    rintro ⟨hx1, hx2, _, _⟩
    exact pure_sepConj_intro_left
      ⟨hx1, hx2, by unfold MAX_RW_COUNT at hmax; omega, fun hnil => by subst hnil; simp⟩
      Entails.rfl
  · intro rb cap _ _
    dsimp only [unixStderrWriteAllSpec]
    refine Reaches.mono_pre extract_pre_pure (Reaches.pure_left fun ⟨_, _, _, hle⟩ =>
      False.elim (hmax hle))

/-! ## 4. `stderr::INSTANCE` Layout & `<&Stderr as Write>::write_all` (`stderrRefWriteAllAtom`) -/

/-- Decompose the 24 zero bytes of `BssDataAtomInit stderrInstanceDataAtom pl` into its 4
    `ReentrantLock<RefCell<StderrRaw>>` fields (`owner`, `lock.state`, `rc`, `borrow`). -/
theorem bss_stderr_instance_eq (pl : LinkPlacement) :
    BssDataAtomInit stderrInstanceDataAtom pl =
      (ptsToU64 (pl.atomAddr stderrInstanceDataAtom.id) .full 0#64 ∗
        ptsToU32 (pl.atomAddr stderrInstanceDataAtom.id + 8#64) .full 0#32 ∗
        ptsToU32 (pl.atomAddr stderrInstanceDataAtom.id + 12#64) .full 0#32 ∗
        ptsToU64 (pl.atomAddr stderrInstanceDataAtom.id + 16#64) .full 0#64) := by
  let a := pl.atomAddr stderrInstanceDataAtom.id
  change ptsTo a .full (List.replicate 24 0#8) =
    (ptsTo a .full (leBytes64 0#64) ∗
      ptsTo (a + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (a + 12#64) .full (leBytes32 0#32) ∗
      ptsTo (a + 16#64) .full (leBytes64 0#64))
  have hrep : List.replicate 24 (0#8 : BitVec 8) =
      leBytes64 0#64 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes64 0#64)) := rfl
  have hadd12 : a + 8#64 + 4#64 = a + 12#64 := by simp only [BitVec.add_assoc]; rfl
  have hadd16 : a + 12#64 + 4#64 = a + 16#64 := by simp only [BitVec.add_assoc]; rfl
  rw [hrep,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, hadd12,
    ptsTo_append (by decide),
    show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, hadd16]

/-- Pure invariants for `<&Stderr as Write>::write_all`. -/
@[expose] def StderrRefWriteAllInvs (pl : LinkPlacement)
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64) (bsLen : Nat) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧
  stderrPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufPtr.toNat + bsLen ≤ 2 ^ 64 ∧
  bsLen ≤ MAX_RW_COUNT

/-- Contract for `<&std::io::Stderr as std::io::Write>::write_all`. -/
@[expose] def stderrRefWriteAllSpec (pl : LinkPlacement)
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrRefWriteAllInvs pl selfRefPtr stderrPtr bufPtr tp tid bs.length⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrPtr ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrPtr ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames stderrRefWriteAllSpec

private theorem stderr_ref_write_all_param_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hmax : bs.length ≤ MAX_RW_COUNT)
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr stderrRefWriteAllSym) ctx
      (VerifiedLibraries.RustStd.stderrRefWriteAllParamSpec pl 32 selfRefPtr stderrPtr
        (pl.atomAddr stderrInstanceDataAtom.id) bufPtr tp tid
        dqRef dqStd dqTp dqTid dqLse dqBuf lseFlag bs
        (stderrStream errBytes) (stderrStream (errBytes ++ bs))) := by
  let pl' := withUnixStderrSym pl
  have hcode_ref : ctx ⊢ VerifiedLibraries.RustStd.stderrRefWriteAllCode pl' := by
    unfold VerifiedLibraries.RustStd.stderrRefWriteAllCode
    rw [codeAtomLoaded_withUnixStderrSym (by decide) (by decide)]
    exact Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_u : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hgot : ctx ⊢ GotSlotFrozen pl (.sym VerifiedLibraries.RustStd.osFunctionsSym false) :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_cas4_acqAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_swp4_relAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_w : ctx ⊢ CodeAtomLoaded writeAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_cp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_cpc : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcode_ret : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans hctx (by unfold StderrCodeCtx; sep_cancel)
  have hcas4 : AbiCallOk onExit (pl'.symAddr "__aarch64_cas4_acq") ctx
      (VerifiedLibraries.RustStd.aarch64Cas4AcqSpec (pl'.symAddr "__aarch64_have_lse_atomics")
        dqLse lseFlag 0#32) :=
    AbiCallOk.mono_ctx hcode_cas
      (VerifiedLibraries.RustStd.aarch64_cas4_acq_sym_ok dqLse lseFlag 0#32 hpl.sym_cas4_acq)
  have hswp4 : AbiCallOk onExit (pl'.symAddr "__aarch64_swp4_rel") ctx
      (VerifiedLibraries.RustStd.aarch64Swp4RelSpec (pl'.symAddr "__aarch64_have_lse_atomics")
        dqLse lseFlag 1#32) :=
    AbiCallOk.mono_ctx hcode_swp
      (VerifiedLibraries.RustStd.aarch64_swp4_rel_sym_ok dqLse lseFlag 1#32 hpl.sym_swp4_rel)
  have hwrite := musl_write_stderr_sym_ok (onExit := onExit) dqBuf bs errBytes
    hpl hcode_w hcode_cp hcode_cpc hcode_ret
  have hcode_u' : ctx ⊢ VerifiedLibraries.RustStd.unixStderrWriteAllCode pl' := by
    unfold VerifiedLibraries.RustStd.unixStderrWriteAllCode
    rw [codeAtomLoaded_withUnixStderrSym (by decide) (by decide)]
    exact Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono hcode_u hgot)
  have hunix : AbiCallOk onExit (pl'.symAddr VerifiedLibraries.RustStd.unixStderrWriteAllSym) ctx
      (VerifiedLibraries.RustStd.unixStderrWriteAllParamSpec 32 bufPtr dqBuf bs
        (stderrStream errBytes) (stderrStream (errBytes ++ bs))) :=
    VerifiedLibraries.RustStd.unix_stderr_write_all_sym_ok
      (onExit := onExit) (pl := pl') 32 bufPtr dqBuf bs (stderrStream errBytes) (stderrStream (errBytes ++ bs))
      ⟨by simp [pl', withUnixStderrSym], hpl.ven_unix_write⟩ hcode_u'
      (fun _ => stderrWriteFd2FullSpec_of_musl bufPtr dqBuf bs errBytes hmax hwrite)
  exact VerifiedLibraries.RustStd.stderr_ref_write_all_sym_ok (onExit := onExit) (pl := pl') 32
    selfRefPtr stderrPtr (pl.atomAddr stderrInstanceDataAtom.id) bufPtr tp tid
    dqRef dqStd dqTp dqTid dqLse dqBuf lseFlag bs
    (stderrStream errBytes) (stderrStream (errBytes ++ bs))
    ⟨hpl.sym_stderr_ref_write_all, by simp [pl', withUnixStderrSym],
      hpl.ven_ref_cas, hpl.ven_ref_unix, hpl.ven_ref_swp⟩
    hcode_ref hcas4 hswp4 hunix

/-- `stderrRefWriteAllAtom` satisfies `stderrRefWriteAllSpec`. -/
theorem stderr_ref_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stderrPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr stderrRefWriteAllAtom.id) ctx
      (stderrRefWriteAllSpec pl selfRefPtr stderrPtr bufPtr tp tid
        dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  by_cases hmax : bs.length ≤ MAX_RW_COUNT
  · have hok := stderr_ref_write_all_param_ok (onExit := onExit) selfRefPtr stderrPtr bufPtr tp tid
      dqRef dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hmax hpl hctx
    rw [hpl.sym_stderr_ref_write_all] at hok
    refine hok.conseq (Nat.le_refl 224) (fun rb => ?_) (fun _ rb' => ?_)
    · dsimp only [stderrRefWriteAllSpec, VerifiedLibraries.RustStd.stderrRefWriteAllParamSpec,
        VerifiedLibraries.RustStd.StderrLockIdle]
      rw [bss_stderr_instance_eq pl]
      apply pure_sepConj_elim_left
      rintro ⟨hx0, hx1, hx2, _, _, htid_ne0, _, _, _⟩
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, htid_ne0, by unfold MAX_RW_COUNT at hmax; omega,
          fun hnil => by subst hnil; simp⟩ ?_
      refine Entails.trans (pure_sepConj_intro_left hpl.stderr_align Entails.rfl) ?_
      sep_perm
    · dsimp only [stderrRefWriteAllSpec, VerifiedLibraries.RustStd.stderrRefWriteAllParamSpec,
        VerifiedLibraries.RustStd.StderrLockIdle]
      rw [bss_stderr_instance_eq pl]
      apply pure_sepConj_elim_left; intro hr0
      refine pure_sepConj_intro_left hr0 ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(pl.atomAddr stderrInstanceDataAtom.id).toNat % 8 = 0⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; intro _
      sep_perm
  · intro rb cap _ _
    dsimp only [stderrRefWriteAllSpec]
    refine Reaches.mono_pre extract_pre_pure (Reaches.pure_left fun ⟨_, _, _, _, _, _, _, _, hle⟩ =>
      False.elim (hmax hle))

/-! ## 5. `<Stderr as Write>::write_all` (`stderrWriteAllAtom`, `@[fn_spec]`) -/

/-- Pure invariants for `<std::io::Stderr as std::io::Write>::write_all`. -/
@[expose] def StderrWriteAllInvs (pl : LinkPlacement)
    (stderrPtr bufPtr tp tid : BitVec 64) (bsLen : Nat) : Prop :=
  stderrPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧
  (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufPtr.toNat + bsLen ≤ 2 ^ 64 ∧
  bsLen ≤ MAX_RW_COUNT

/-- Contract for `<std::io::Stderr as std::io::Write>::write_all(stderrPtr, bufPtr, bs.length)`. -/
@[expose] def stderrWriteAllSpec (pl : LinkPlacement)
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = stderrPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      StderrWriteAllInvs pl stderrPtr bufPtr tp tid bs.length⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 stderrPtr dqStd (pl.atomAddr stderrInstanceDataAtom.id) ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + VerifiedLibraries.RustStd.currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    BssDataAtomInit stderrInstanceDataAtom pl ∗
    ptsTo bufPtr dqBuf bs ∗
    stderrStream (errBytes ++ bs)

#derive_abi_frames stderrWriteAllSpec

/-- `stderrWriteAllAtom` satisfies `stderrWriteAllSpec`. -/
theorem stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr stderrWriteAllAtom.id) ctx
      (stderrWriteAllSpec pl stderrPtr bufPtr tp tid
        dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  by_cases hmax : bs.length ≤ MAX_RW_COUNT
  · have hcode : ctx ⊢ VerifiedLibraries.RustStd.stderrWriteAllCode pl :=
      Entails.trans hctx (sepConj_elim_left _ _)
    have hok := VerifiedLibraries.RustStd.stderr_write_all_sym_ok (onExit := onExit) (pl := pl) 32
      stderrPtr (pl.atomAddr stderrInstanceDataAtom.id) bufPtr tp tid
      dqStd dqTp dqTid dqLse dqBuf lseFlag bs
      (stderrStream errBytes) (stderrStream (errBytes ++ bs))
      ⟨hpl.sym_stderr_write_all, hpl.ven_stderr_ref⟩ hcode
      (fun selfRefPtr => stderr_ref_write_all_param_ok (onExit := onExit) selfRefPtr stderrPtr bufPtr tp tid
        .full dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hmax hpl hctx)
    rw [hpl.sym_stderr_write_all] at hok
    refine hok.conseq (Nat.le_refl 256) (fun rb => ?_) (fun _ rb' => ?_)
    · dsimp only [stderrWriteAllSpec, VerifiedLibraries.RustStd.stderrWriteAllParamSpec,
        VerifiedLibraries.RustStd.StderrLockIdle]
      rw [bss_stderr_instance_eq pl]
      apply pure_sepConj_elim_left
      rintro ⟨hx0, hx1, hx2, _, htid_ne0, _, _, _⟩
      refine pure_sepConj_intro_left
        ⟨hx0, hx1, hx2, htid_ne0, by unfold MAX_RW_COUNT at hmax; omega,
          fun hnil => by subst hnil; simp⟩ ?_
      refine Entails.trans (pure_sepConj_intro_left hpl.stderr_align Entails.rfl) ?_
      sep_perm
    · dsimp only [stderrWriteAllSpec, VerifiedLibraries.RustStd.stderrWriteAllParamSpec,
        VerifiedLibraries.RustStd.StderrLockIdle]
      rw [bss_stderr_instance_eq pl]
      apply pure_sepConj_elim_left; intro hr0
      refine pure_sepConj_intro_left hr0 ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(pl.atomAddr stderrInstanceDataAtom.id).toNat % 8 = 0⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; intro _
      sep_perm
  · intro rb cap _ _
    dsimp only [stderrWriteAllSpec]
    refine Reaches.mono_pre extract_pre_pure (Reaches.pure_left fun ⟨_, _, _, _, _, _, _, hle⟩ =>
      False.elim (hmax hle))

@[fn_spec "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"]
theorem stderr_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (stderrPtr bufPtr tp tid : BitVec 64)
    (dqStd dqBuf dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bs errBytes : List (BitVec 8))
    (hpl : StderrPlacement pl)
    (hctx : ctx ⊢ StderrCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllSpec pl stderrPtr bufPtr tp tid
        dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes) := by
  rw [hpl.sym_stderr_write_all]
  exact stderr_write_all_atom_ok stderrPtr bufPtr tp tid
    dqStd dqBuf dqTp dqTid dqLse lseFlag bs errBytes hpl hctx

end CaseStudies.Hashbrown.Proofs.V2

end
