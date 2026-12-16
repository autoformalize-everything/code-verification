/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.WriteDecomp

/-!
# Musl `write` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes` via ProofLib V4 (`IoSyscallsV4`), composing
`syscall_cp_write_sym_ok` (`bl __syscall_cp` at `+0x28`) and `syscall_ret_sym_fast_ok`
(`b __syscall_ret` tail-call at `+0x30`, `stackNeed := 32`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.WriteDecomp

private theorem writeCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem writeCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private def writeV4Spec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
      ⌜fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧ cnt < syscallErrThreshold ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 buf, .int .w64 _], [.int .w64 r] =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n)
    | _, _ => ⌜False⌝

private def sccpWriteCalleeV4Spec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 fd, .int .w64 buf, .int .w64 cnt, .int .w64 _, .int .w64 _, .int .w64 _] =>
      ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 _, .int .w64 _, .int .w64 buf, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _],
      [.int .w64 r] =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n)
    | _, _ => ⌜False⌝

private def syscallRetOkV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 x0] => ⌜x0 < syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 x0], .int .w64 r => ⌜r = x0⌝
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private theorem shl32_ashr32_eq_one (fd : BitVec 64) (hfd : fd.truncate 32 = 1#32) :
    (fd <<< 32).sshiftRight 32 = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have h1 : ¬ (64 ≤ i) := by omega
  by_cases hlt : i < 32
  · have hb := congrArg (fun x : BitVec 32 => x.getLsbD i) hfd
    change (fd.setWidth 32).getLsbD i = (1#32).getLsbD i at hb
    rw [BitVec.getLsbD_setWidth] at hb
    have hfb : fd.getLsbD i = decide (i = 0) := by simpa [hlt, BitVec.getLsbD_one] using hb
    have h2 : 32 + i < 64 := by omega
    have h3 : ¬ (32 + i < 32) := by omega
    have h4 : 32 + i - 32 = i := by omega
    simp [h1, h2, h3, h4]
    exact hfb
  · have hb := congrArg (fun x : BitVec 32 => x.getLsbD 31) hfd
    change (fd.setWidth 32).getLsbD 31 = (1#32).getLsbD 31 at hb
    rw [BitVec.getLsbD_setWidth] at hb
    have h31 : (1#32 : BitVec 32).getLsbD 31 = false := by decide
    have hfb : fd.getLsbD 31 = false := by simpa [h31] using hb
    have h2 : ¬ (32 + i < 64) := by omega
    have hi0 : i ≠ 0 := by omega
    simp [h1, h2, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_one, hi0]
    exact hfb

public section

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  let ctx := CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let cpSpec := sccpWriteCalleeV4Spec dq bs outBytes
  let retSpec := syscallRetOkV4Spec
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ writeAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x28 ∨ r.offset = 0x30 := by decide
    rcases hall r hr hk with h28 | h30
    · rw [h28]; exact hven_cp
    · rw [h30]; exact hven_ret
  have hLower := write_lowerSound onExit pl ctx envCtx
    (sepConj_elim_left _ _) hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [write_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · change some cc7_1 = some calleeCc at hCc; cases hCc
        rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
        · refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero] using
            fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
              (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
              (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (AbiCallOk.mono_ctx (writeCtx_entails_cp pl)
                (syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
        · cases h01
      · change some cc1_1 = some calleeCc at hCc; cases hCc
        rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
        rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
        · cases h10
        · refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero] using
            fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
              (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
              (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
              (AbiCallOk.mono_ctx (writeCtx_entails_ret pl) (syscall_ret_sym_fast_ok hsym_ret)))
  have hAlloc : write_l2.allocas = [] := by
    rw [write_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := write_cc) (v4Spec := writeV4Spec dq bs outBytes)
    hAlloc (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [writeV4Spec]
  split
  · rename_i fd buf cnt
    refine pure_sepConj_elim_left fun ⟨hfd, hlen, _hcnt, hzero⟩ => ?_
    wp_erased_enter
    wp_erased_steps
    let n := min bs.length MAX_RW_COUNT
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec) (F := emp)
      (postBody := fun r =>
        ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n))
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteCalleeV4Spec]
        rw [shl32_ashr32_eq_one fd hfd]
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono_left emp (pure_sepConj_intro_left ⟨trivial, by decide, hlen, hzero⟩ (Entails.refl _))))
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteCalleeV4Spec]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, cpSpec, sccpWriteCalleeV4Spec]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
    subst hr
    have hlt_ret : BitVec.ofNat 64 n < syscallErrThreshold := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)) (by decide)
    wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := retSpec)
      (F := ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n))
      (Or.inr ⟨rfl, rfl, rfl⟩)
      (by
        simp only [retSpec, syscallRetOkV4Spec]
        exact pure_sepConj_intro_left hlt_ret (Entails.refl _))
      (fun rets => by
        simp only [retSpec, syscallRetOkV4Spec]
        rcases rets with _ | ⟨v, _ | _⟩
        · exact pure_sepConj_elim_left False.elim
        · cases v with
          | int w rv =>
            cases w
            · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left False.elim
            · refine pure_sepConj_elim_left fun hrv => ?_
              exact pure_sepConj_intro_left hrv (Entails.refl _)
          | bool _ => exact pure_sepConj_elim_left False.elim
          | v128 _ => exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim)
  · exact pure_elim False.elim

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write")
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact write_atom_ok onExit pl dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end -- public section

end VerifiedLibraries.MuslRust
