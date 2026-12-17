/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.VmSyscallsV4
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomViews
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.BV.Decode
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Pure.Bytes
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomRules
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering & Generic WP Theorems for MuslRust VM Syscalls

Synthesizes and kernel-verifies (`decide +kernel`) L0 → L1 (`checkMuslAtom`) and L1 → L2
(`checkRaise`) lowering certificates ONCE for the four virtual-memory syscall atoms:
- `mprotectAtom` (`mprotect`)
- `munmapAtom` (`munmap`)
- `mremapAtom` (`mremap`)
- `mmapAtom` (`mmap`, anonymous and `MAP_FIXED` paths)

Exports `@[expose] def *_l2`, placement-generic `*_lower_l2` theorems, and parameterized
generic V4 WP theorems (`mprotect_v4_generic`, `munmap_v4_generic`, `mremap_v4_generic`,
`mmap_anon_v4_generic`) so `Mprotect`, `Munmap`, `Mremap`, `Mmap`, `VmaSyscalls`, and
`AllocDepsAt` reduce to short, clean instantiations with zero `sym_*`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Shared Private Helpers -/

private def vmSavedInReg : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def vmSavedX19X29 (spX19 spX29 : Int) : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled spX19 .w64), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled spX29 .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def vmSavedX29 (spX29 : Int) : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled spX29 .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def vmSavedX19X20X29 (spX19 spX20 spX29 : Int) : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled spX19 .w64), (.x 20, .spilled spX20 .w64), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled spX29 .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def vmSavedX19To22X29 (spX19 spX20 spX21 spX22 spX29 : Int) :
    List (Arm64Loc × SavedLocState) :=
  [(.x 19, .spilled spX19 .w64), (.x 20, .spilled spX20 .w64),
   (.x 21, .spilled spX21 .w64), (.x 22, .spilled spX22 .w64),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled spX29 .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  sep_cancel

private theorem adrp_add_lo12_cancel (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  have hhi_eq : a &&& 0xfffffffffffff000#64 = (a >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h12 : i < 12
    · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
        revert i h12; decide
      simp [hmask, h12]
    · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
        revert i h12 hi; decide
      have hge : 12 ≤ i := by omega
      have hlt : i - 12 + 12 = i := by omega
      have hnot : ¬ (i < 12) := h12
      simp only [hmask, Bool.and_true, hnot, decide_false, Bool.not_false, Bool.true_and, hi,
        decide_true]
      congr 1; omega
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
    rw [hhi_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have hlt := a.isLt
    change (a.toNat / 4096 * 4096) % 2 ^ 64 = a.toNat / 4096 * 4096
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have hlt := a.isLt
  have hdiv : a.toNat / 4096 * 4096 + a.toNat % 4096 = a.toNat := by omega
  rw [hdiv]
  exact Nat.mod_eq_of_lt hlt

local macro "dsimp_env" : tactic =>
  `(tactic| try simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.getD_some, List.reverse, List.reverseAux,
    evalCorePureOp, argAt, Val.asInt, Val.asBool, Val.as64, Val.ty,
    ↓reduceDIte, ↓reduceIte, beq_self_eq_true])

private theorem evalBinOp_sxtw32 (x : BitVec 64) (w : BitVec 32) (h : x.truncate 32 = w) :
    evalBinOp .ashr .w64 (evalBinOp .shl .w64 x 0x20#64) 0x20#64 = w.signExtend 64 := by
  subst h
  simp only [evalBinOp]
  have hshl : (0x20#64 : BitVec 64).toNat % 64 = 32 := rfl
  rw [hshl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 64 at hi
  dsimp only [W.bits]
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.truncate]
  have hnot64 : ¬ (64 ≤ i) := by omega
  by_cases h32 : i < 32
  · have hlt : 32 + i < 64 := by omega
    have hge : ¬ (32 + i < 32) := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp only [hnot64, decide_false, Bool.not_false, Bool.true_and, hlt, ↓reduceIte, h32,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, decide_true, hge, hsub, hi]
  · have hge : ¬ (32 + i < 64) := by omega
    simp only [hnot64, decide_false, Bool.not_false, Bool.true_and, hge, ↓reduceIte, h32, hi,
      decide_true, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have h63 : (64 - 1 : Nat) = 63 := rfl
    have h31 : (32 - 1 : Nat) = 31 := rfl
    rw [h63, h31]
    simp

private theorem evalBinOp_sxtw32_zext (x : BitVec 64) (w : BitVec 32) (h : x.truncate 32 = w) :
    evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((x.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 =
      w.signExtend 64 := by
  refine evalBinOp_sxtw32 ((x.truncate 32).zeroExtend 64) w ?_
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem ugt_off_max_false {len : BitVec 64} (hle : len.toNat ≤ USER_VA_LIMIT) :
    evalCmpPred .ugt .w64 len 0x7ffffffffffffffe#64 = false := by
  simp only [evalCmpPred, BitVec.ult, decide_eq_false_iff_not]
  have h1 : len.toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat :=
    Pure.le_off_max_of_le_user_va hle
  omega

private theorem readCallConvArgs_cc1_1 (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvRets_cc1_1 (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvArgs_cc2_1 (rb : MachineRegs) :
    readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readCallConvRets_cc2_1 (rb : MachineRegs) :
    readCallConvRets cc2_1 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvArgs_cc3_1 (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readCallConvRets_cc3_1 (rb : MachineRegs) :
    readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvArgs_cc5_1 (rb : MachineRegs) :
    readCallConvArgs cc5_1 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readCallConvRets_cc5_1 (rb : MachineRegs) :
    readCallConvRets cc5_1 rb = [.int .w64 rb.x0] := rfl
private theorem readCallConvArgs_cc6_1 (rb : MachineRegs) :
    readCallConvArgs cc6_1 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
       .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] := rfl
private theorem readCallConvRets_cc6_1 (rb : MachineRegs) :
    readCallConvRets cc6_1 rb = [.int .w64 rb.x0] := rfl

private def syscallRet_ok_v4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r] ∧ r < syscallErrThreshold⌝
  post := fun args rets => ⌜rets = args⌝

private theorem fnSpecAt_syscallRetOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hRetAtom : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) syscallRet_ok_v4Spec) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (abiSpec := syscallRetOkSpec)
    (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
    (fun rb => by
      rw [readCallConvArgs_cc1_1]
      dsimp only [syscallRet_ok_v4Spec, syscallRetOkSpec]
      refine pure_elim fun ⟨r, hargs, hlt⟩ => ?_
      have hr : r = rb.x0 := by
        injection hargs with h0
        injection h0 with _ h1
        exact h1.symm
      rw [← hr]
      exact pure_intro hlt)
    (fun rb rb' => by
      rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
      dsimp only [syscallRet_ok_v4Spec, syscallRetOkSpec]
      refine pure_elim fun hx0 => pure_intro (by rw [hx0]))
    (AbiCallOk.mono_ctx hRetAtom (syscall_ret_sym_fast_ok hsym_ret))

private def dummyNoop_v4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args => ⌜args = []⌝
  post := fun _ rets => ⌜rets = []⌝

private theorem fnSpecAt_vmWait {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hVwAtom : ctx ⊢ CodeAtomLoaded vm_waitAtom pl)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__vm_wait")
      (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) dummyNoop_v4Spec) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0) (abiSpec := dummyNoopSpec)
    (callConvToCallSig?_cc0_0 0) rfl (Nat.le_refl 0)
    (fun _ => by
      dsimp only [dummyNoop_v4Spec, dummyNoopSpec]
      exact pure_elim fun _ => Entails.refl emp)
    (fun _ _ => by
      dsimp only [dummyNoop_v4Spec, dummyNoopSpec, readCallConvRets, cc0_0, aapcs64CallConv]
      exact pure_intro rfl)
    (AbiCallOk.mono_ctx hVwAtom (vm_wait_sym_ok hsym_vw))

private def syscallRet_full_v4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => ⌜∃ r : BitVec 64, args = [.int .w64 r]⌝ ∗ ErrnoOwn
  post := fun args rets =>
    ⌜∃ r : BitVec 64, args = [.int .w64 r] ∧
      rets = [.int .w64 (if r < syscallErrThreshold then r else -1#64)]⌝ ∗ ErrnoOwn

private theorem fnSpecAt_syscallRetFull {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hRetAtom : ctx ⊢ (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) syscallRet_full_v4Spec) := by
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (abiSpec := syscallRetSpec)
    (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
    (fun rb => by
      dsimp only [syscallRet_full_v4Spec, syscallRetSpec]
      exact sepConj_elim_right _ _)
    (fun rb rb' => by
      rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
      dsimp only [syscallRet_full_v4Spec, syscallRetSpec]
      rw [sepConj_comm]
      refine pure_sepConj_elim_left fun hx0 => ?_
      exact pure_sepConj_intro_left ⟨rb.x0, rfl, by rw [hx0]⟩ (Entails.refl _))
    (AbiCallOk.mono_ctx hRetAtom (syscall_ret_sym_full_ok hsym_ret hsym_errno hven_errno))

private theorem svc_reaches_frame_tpidr {onExit : ProcessOutcome → Prop} {pc0 : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {tp0 : BitVec 64} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc0
      (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ P)
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗ Q r)) :
    Reaches onExit pc0
      (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ P)
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗ Q r) := by
  have hF := Reaches.frame (tpidrOwn .discarded tp0 ∗ ctx) h
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hF
  refine Entails.trans (by sep_perm :
    ((⌜pc' = pc0 + 4#64⌝ ∗ ∃ₛ r, regsOwn { rb with x0 := r } ∗ Q r) ∗
      (tpidrOwn .discarded tp0 ∗ ctx)) ⊢
    ((⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
      ∃ₛ r, regsOwn { rb with x0 := r } ∗ Q r) ∗ ctx)) ?_
  exact sepConj_elim_left _ _

public section

/-- Every `MunmapRegion` is built from `emp`, `ptsToUninit`, `ptsToLazyFree`, `protNoneRange`,
    `ptsTo`, and `∗`, so it never owns `TPIDR_EL0`. -/
theorem MunmapRegion.sepNoTpidr {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) : SepNoTpidr P := by
  induction h with
  | emp => infer_instance
  | uninit => infer_instance
  | lazyFree => infer_instance
  | protNone => infer_instance
  | ptsTo => infer_instance
  | sep _ _ _ ih1 ih2 => exact @sepNoTpidr_sepConj _ _ ih1 ih2

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into an `AbiSpec` whose `SepNoTpidr`
    proofs may depend on the pure precondition `φ rb` (e.g., `MunmapRegion P ...`). -/
theorem abiCallOk_of_v4_tpidr_guarded {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {abiSpec : AbiSpec} {φ : MachineRegs → Prop} {preSep : MachineRegs → SepProp}
    {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢ ⌜φ rb⌝ ∗ preSep rb)
    (hNoTpidrPre : ∀ rb, φ rb → SepNoTpidr (preSep rb))
    (hNoTpidrPost : ∀ rb rets, φ rb → SepNoTpidr (post rb rets))
    (hPost : ∀ rb rb', φ rb → post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), φ rb →
      (preSep rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine Reaches.mono_pre (P' := ⌜φ rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preSep rb))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hφ => ?_
  haveI : SepNoTpidr (preSep rb) := hNoTpidrPre rb hφ
  haveI : ∀ rets, SepNoTpidr (post rb rets) := fun rets => hNoTpidrPost rb rets hφ
  have hR : Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preSep rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ post rb (readCallConvRets cc rb')) := by
    refine reaches_elim_tpidr_discarded fun tp => ?_
    obtain ⟨ab, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
    refine Reaches.conseq
      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepImp_intro (hWp tp rb ab hφ))))))
      (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hR
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb' hφ)))

end -- public section

/-! ## 2. Dead-Block Veneer Masking for `mremapAtom` and `mmapAtom` -/

private def mremapMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == mremapAtom.id && (off == 0x44 || off == 0x64) then none else pl.veneerAt id off
    symAddr := fun s =>
      if s == "___errno_location" then (pl.veneerAt mremapAtom.id 0x44).getD (pl.symAddr s)
      else if s == "__vm_wait" then (pl.veneerAt mremapAtom.id 0x64).getD (pl.symAddr s)
      else pl.symAddr s }

private theorem mremapAtom_relocs_props :
    ∀ r ∈ mremapAtom.relocs,
      r.kind = .call26 ∧ r.addend = 0 ∧
      ((r.offset = 0x34 ∧ r.target = .sym "__syscall_ret" false) ∨
       (r.offset = 0x44 ∧ r.target = .sym "___errno_location" false) ∨
       (r.offset = 0x64 ∧ r.target = .sym "__vm_wait" true)) := by
  decide

private theorem mremapAtom_noPair (off : Nat) :
    relaxableAdrpAddAt mremapAtom off = none ∧
    relaxableGotPairAt mremapAtom off = none ∧
    relaxableTlsIePairAt mremapAtom off = none := by
  have hk : ∀ r, relocSiteAt mremapAtom.relocs off = some r → r.kind = .call26 := fun r h =>
    (mremapAtom_relocs_props r (relocSiteAt_some h).1).1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt mremapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt mremapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt mremapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rw [hk r h]; rfl

private theorem mremapAtom_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt mremapAtom.relocs off = some r) :
    singleRelocRealizesWord mremapAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord mremapAtom.id (mremapMaskPl pl) pc off w0 wElf0 r := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hkind, hadd, hcases⟩ := mremapAtom_relocs_props r hmem
  subst hoff
  rcases hcases with ⟨h34, htgt⟩ | ⟨h44, htgt⟩ | ⟨h64, htgt⟩
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h34, mremapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h44, mremapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [singleRelocRealizesWord, hkind, htgt, hadd, h64, mremapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      beq_self_eq_true, Bool.true_and, Bool.or_true, ↓reduceIte,
      show ("__vm_wait" == "___errno_location") = false by decide,
      h0, BitVec.add_zero, Option.getD_none]
    split <;> rfl

private theorem mremapAtom_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords mremapAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords mremapAtom (mremapMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases h : relocSiteAt mremapAtom.relocs off with
    | none => rfl
    | some r => exact mremapAtom_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := mremapAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3]
    congr 1
    · cases h : relocSiteAt mremapAtom.relocs off with
      | none => rfl
      | some r => exact mremapAtom_singleReloc_mask pl _ off _ _ h
    · exact mremapAtom_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem mremap_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded mremapAtom pl ⊢ CodeAtomLoaded mremapAtom (mremapMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  simpa [mremapMaskPl, mremapAtom_realizesWords_mask pl (pl.atomAddr mremapAtom.id)] using hreal

private theorem mremap_veneers_mask (pl : LinkPlacement)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none) :
    emp ⊢ AtomVeneersLoaded mremapAtom (mremapMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have ⟨_, _, hcases⟩ := mremapAtom_relocs_props r hr
  rcases hcases with ⟨h34, _⟩ | ⟨h44, _⟩ | ⟨h64, _⟩
  · simp [mremapMaskPl, h34, hven_ret]
  · simp [mremapMaskPl, h44]
  · simp [mremapMaskPl, h64]

private def mmapMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == mmapAtom.id && (off == 0x7c || off == 0x94 || off == 0xac) then none
      else pl.veneerAt id off
    symAddr := fun s =>
      if s == "__mmap_dead_7c" then (pl.veneerAt mmapAtom.id 0x7c).getD (pl.symAddr "___errno_location")
      else if s == "__mmap_dead_94" then (pl.veneerAt mmapAtom.id 0x94).getD (pl.symAddr "___errno_location")
      else if s == "__vm_wait" then (pl.veneerAt mmapAtom.id 0xac).getD (pl.symAddr "__vm_wait")
      else pl.symAddr s }

private theorem mmapAtom_relocs_props :
    ∀ r ∈ mmapAtom.relocs,
      r.addend = 0 ∧
      ((r.offset = 0x78 ∧ r.kind = .jump26 ∧ r.target = .sym "__syscall_ret" false) ∨
       (r.offset = 0x7c ∧ r.kind = .call26 ∧ r.target = .sym "___errno_location" false) ∨
       (r.offset = 0x94 ∧ r.kind = .call26 ∧ r.target = .sym "___errno_location" false) ∨
       (r.offset = 0xac ∧ r.kind = .call26 ∧ r.target = .sym "__vm_wait" true)) := by
  decide

private theorem mmapMaskAtom_relocs_props :
    ∀ r ∈ mmapMaskAtom.relocs,
      r.addend = 0 ∧
      ((r.offset = 0x78 ∧ r.kind = .jump26 ∧ r.target = .sym "__syscall_ret" false) ∨
       (r.offset = 0x7c ∧ r.kind = .call26 ∧ r.target = .sym "__mmap_dead_7c" false) ∨
       (r.offset = 0x94 ∧ r.kind = .call26 ∧ r.target = .sym "__mmap_dead_94" false) ∨
       (r.offset = 0xac ∧ r.kind = .call26 ∧ r.target = .sym "__vm_wait" true)) := by
  decide

private theorem mmapAtom_noPair (off : Nat) :
    relaxableAdrpAddAt mmapAtom off = none ∧
    relaxableGotPairAt mmapAtom off = none ∧
    relaxableTlsIePairAt mmapAtom off = none := by
  have hk : ∀ r, relocSiteAt mmapAtom.relocs off = some r →
      r.kind = .jump26 ∨ r.kind = .call26 := fun r h => by
    have ⟨_, hc⟩ := mmapAtom_relocs_props r (relocSiteAt_some h).1
    rcases hc with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h1]
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt mmapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt mmapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt mmapAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl

private theorem mmapMaskAtom_noPair (off : Nat) :
    relaxableAdrpAddAt mmapMaskAtom off = none ∧
    relaxableGotPairAt mmapMaskAtom off = none ∧
    relaxableTlsIePairAt mmapMaskAtom off = none := by
  have hk : ∀ r, relocSiteAt mmapMaskAtom.relocs off = some r →
      r.kind = .jump26 ∨ r.kind = .call26 := fun r h => by
    have ⟨_, hc⟩ := mmapMaskAtom_relocs_props r (relocSiteAt_some h).1
    rcases hc with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> simp [h1]
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt
    cases h : relocSiteAt mmapMaskAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl
  · unfold relaxableGotPairAt
    cases h : relocSiteAt mmapMaskAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt mmapMaskAtom.relocs off with
    | none => rfl
    | some r => dsimp only; rcases hk r h with h1 | h1 <;> rw [h1] <;> rfl

private theorem mmapMaskAtom_relocSiteAt (off : Nat) :
    relocSiteAt mmapMaskAtom.relocs off =
      (relocSiteAt mmapAtom.relocs off).map fun r =>
        if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
        else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
        else r := by
  unfold mmapMaskAtom relocSiteAt
  generalize mmapAtom.relocs = rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hoff : (if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
        else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
        else r).offset = r.offset := by
      split
      · rfl
      · split <;> rfl
    rw [hoff]
    cases (r.offset == off)
    · exact ih
    · rfl

private theorem mmapAtom_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt mmapAtom.relocs off = some r) :
    singleRelocRealizesWord mmapAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord mmapMaskAtom.id (mmapMaskPl pl) pc off w0 wElf0
        (if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
         else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
         else r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hadd, hcases⟩ := mmapAtom_relocs_props r hmem
  subst hoff
  have hid : mmapMaskAtom.id = mmapAtom.id := rfl
  rw [hid]
  rcases hcases with ⟨h78, hkind, htgt⟩ | ⟨h7c, hkind, htgt⟩ | ⟨h94, hkind, htgt⟩ | ⟨hac, hkind, htgt⟩
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h78, mmapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h7c, mmapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h94, mmapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · have hiff : (if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
        else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
        else r) = r := by rw [hac]; rfl
    rw [hiff]
    have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [singleRelocRealizesWord, hkind, htgt, hadd, hac, mmapMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      beq_self_eq_true, Bool.true_and, Bool.or_true, ↓reduceIte,
      show ("__vm_wait" == "__mmap_dead_7c") = false by decide,
      show ("__vm_wait" == "__mmap_dead_94") = false by decide,
      h0, BitVec.add_zero, Option.getD_none]
    split <;> rfl

private theorem mmapAtom_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords mmapAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords mmapMaskAtom (mmapMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords, mmapMaskAtom_relocSiteAt]
    cases h : relocSiteAt mmapAtom.relocs off with
    | none => rfl
    | some r => exact mmapAtom_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := mmapAtom_noPair off
    have ⟨m1, m2, m3⟩ := mmapMaskAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3, m1, m2, m3, mmapMaskAtom_relocSiteAt]
    congr 1
    · cases h : relocSiteAt mmapAtom.relocs off with
      | none => rfl
      | some r => exact mmapAtom_singleReloc_mask pl _ off _ _ h
    · exact mmapAtom_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem mmap_realizesSlice_mask (pl : LinkPlacement) (slice : List (BitVec 8)) :
    codeAtomRealizesSlice mmapAtom pl slice =
      codeAtomRealizesSlice mmapMaskAtom (mmapMaskPl pl) slice := by
  have h1 : mmapMaskAtom.bytes = mmapAtom.bytes := rfl
  have h2 : mmapMaskAtom.id = mmapAtom.id := rfl
  have h3 : mmapMaskAtom.align = mmapAtom.align := rfl
  have h4 : (mmapMaskPl pl).atomAddr mmapAtom.id = pl.atomAddr mmapAtom.id := rfl
  have h5 : ∀ n : Nat, (mmapMaskAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) =
    (mmapAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) := fun _ => rfl
  unfold codeAtomRealizesSlice
  simp only [h1, h2, h3, h4, h5]
  rw [mmapAtom_realizesWords_mask]

private theorem mmap_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded mmapAtom pl ⊢ CodeAtomLoaded mmapMaskAtom (mmapMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  rw [← mmap_realizesSlice_mask pl slice]
  exact hreal

private theorem mmap_veneers_mask (pl : LinkPlacement)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none) :
    emp ⊢ AtomVeneersLoaded mmapMaskAtom (mmapMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have ⟨_, hcases⟩ := mmapMaskAtom_relocs_props r hr
  have hid : mmapMaskAtom.id = mmapAtom.id := rfl
  rw [hid]
  rcases hcases with ⟨h78, _⟩ | ⟨h7c, _⟩ | ⟨h94, _⟩ | ⟨hac, _⟩
  · simp [mmapMaskPl, h78, hven_ret]
  · simp [mmapMaskPl, h7c]
  · simp [mmapMaskPl, h94]
  · simp [mmapMaskPl, hac]

/-! ## 3. `mprotectAtom` V4 Certificates & Generic WP Theorem -/

public section

/-- Placement-generic L0 → L1 → L2 V4 lowering theorem for `mprotectAtom`. -/
theorem mprotect_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded mprotectAtom pl)
    (hVen : pl.veneerAt mprotectAtom.id 0x3c = none)
    (hData : envCtx.symAddr 10 = pl.symAddr "__libc" + 0x30#64)
    (hRet : ∀ spec, envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ spec, envCtx.calls 2 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr mprotectAtom.id) ctx envCtx cc3_1 48 .sysv
      mprotect_l2 := by
  have hVen' : ctx ⊢ AtomVeneersLoaded mprotectAtom pl :=
    Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have h3c : r.offset = 0x3c := by
        have hprops : ∀ r ∈ mprotectAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x3c := by decide
        exact hprops r hr hkind
      rw [h3c]; exact hVen)
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit mprotectAtom pl ctx muslCcTable
    cc3_1 mprotect_hints mprotect_l1 envCtx rfl (fun _ h => h) hCode hVen' mprotect_cert1
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [mprotect_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
      have hsigEq : sig = CallSig.c 1 1 32 .sysv := by
        rw [callConvToCallSig?_cc1_1] at hsig
        exact (Option.some.inj hsig).symm
      subst hsigEq
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRet spec hcall⟩)
    (hDataRefs := by
      intro d hd
      simp only [mprotect_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hData)
    (hSvcCalls := by
      intro d spec hd _ hcall pc0 rb tp0 hpc
      simp only [mprotect_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact hSvc spec hcall pc0 rb tp0 hpc)
    (hSvcExiting := by
      intro d _ hd hexit
      simp only [mprotect_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; cases hexit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mprotect_l2 mprotect_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mprotect_l1 mprotect_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      mprotect_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := mprotect_l1) rfl (Entails.refl _) hRef hLower1

/-- Generic V4 proof of `mprotectAtom` for any `SYS_mprotect` (`226`) pre/post transition. -/
theorem mprotect_v4_generic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (dqLibc : Dfrac) (abiSpec : AbiSpec)
    (φ : MachineRegs → Prop) (preR postR : MachineRegs → SepProp)
    (prot32 : MachineRegs → BitVec 32)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven : pl.veneerAt mprotectAtom.id 0x3c = none)
    (hStack : 48 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢
      ⌜φ rb⌝ ∗ (ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ preR rb))
    (hFacts : ∀ rb, φ rb →
      rb.x0.toNat % PAGE_SIZE = 0 ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = prot32 rb)
    (hNoTpidrPre : ∀ rb, φ rb → SepNoTpidr (preR rb))
    (hNoTpidrPost : ∀ rb, φ rb → SepNoTpidr (postR rb))
    (hPost : ∀ rb rb', φ rb →
      (⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb) ⊢
        abiSpec.post rb rb')
    (hSvc : ∀ (pc0 : BitVec 64) (rb : MachineRegs) (rbEntry : MachineRegs),
      pc0.toNat % 4 = 0 → φ rbEntry →
      rb.x8 = 226#64 →
      rb.x0 = rbEntry.x0 →
      rb.x1 = BitVec.ofNat 64 (Arm64.pageAlignUp rbEntry.x1.toNat) →
      rb.x2 = (prot32 rbEntry).signExtend 64 →
      Reaches onExit pc0
        (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR rbEntry)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ postR rbEntry)) :
    AbiCallOk onExit (pl.atomAddr mprotectAtom.id)
      (CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) abiSpec := by
  let ctx := CodeAtomLoaded mprotectAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let svcSpec (rbE : MachineRegs) : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        ⌜φ rbE ∧ args = [.int .w64 226#64, .int .w64 rbE.x0,
          .int .w64 (BitVec.ofNat 64 (Arm64.pageAlignUp rbE.x1.toNat)),
          .int .w64 ((prot32 rbE).signExtend 64)]⌝ ∗ preR rbE
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ postR rbE }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => if s == 10 then pl.symAddr "__libc" + 0x30#64 else 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = 3 ∧ spec = syscallRet_ok_v4Spec) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ rbE, spec = svcSpec rbE)
      callsInd := fun _ _ _ => False }
  have hLower := mprotect_lower_l2 (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hven (by simp [envCtx])
    (by
      intro spec hc
      rcases hc with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
      · exact fnSpecAt_syscallRetOk (sepConj_elim_right _ _) hsym_ret
      · cases h1)
    (by
      intro spec hc pc0 rb tp0 hpc
      rcases hc with ⟨h2, _, _⟩ | ⟨_, _, rbE, rfl⟩
      · cases h2
      · dsimp only [svcSpec]
        refine Reaches.mono_pre (P' := ⌜φ rbE ∧
            [Val.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] =
              [Val.int .w64 226#64, .int .w64 rbE.x0,
               .int .w64 (BitVec.ofNat 64 (Arm64.pageAlignUp rbE.x1.toNat)),
               .int .w64 ((prot32 rbE).signExtend 64)]⌝ ∗
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ preR rbE)) (by sep_perm) ?_
        refine Reaches.pure_left fun ⟨hφ, hargs⟩ => ?_
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        rcases hargs with ⟨hx8, hx0, hx1, hx2⟩
        refine svc_reaches_frame_tpidr (Q := fun r => ⌜[Val.int .w64 r] = [.int .w64 0#64]⌝ ∗ postR rbE) ?_
        refine Reaches.mono_post (fun pc' => sepConj_mono_right _ ?_) (hSvc pc0 rb rbE hpc hφ hx8 hx0 hx1 hx2)
        refine Entails.trans ?_ (sepExists_intro _ 0#64)
        refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))
  refine abiCallOk_of_v4_tpidr_guarded (cc := cc3_1) (fn := mprotect_l2)
    (φ := φ)
    (preSep := fun rb => ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ preR rb)
    (post := fun rb rets =>
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb)
    hStack hPreSplit
    (fun rb hφ => @sepNoTpidr_sepConj _ _ inferInstance (hNoTpidrPre rb hφ))
    (fun rb rets hφ => @sepNoTpidr_sepConj _ _ inferInstance
      (@sepNoTpidr_sepConj _ _ inferInstance (hNoTpidrPost rb hφ)))
    (fun rb rb' hφ => by
      rw [readCallConvRets_cc3_1]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 0#64 := by simpa using hret
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (hPost rb rb' hφ))
    hLower ?_
  intro tp rb ab hφ
  obtain ⟨hpg, hlim, hprot⟩ := hFacts rb hφ
  rw [readCallConvArgs_cc3_1]
  dsimp only [mprotect_l2, allocaRes, wpFnTerm]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  -- Load `4096#64` from `__libc + 0x30`
  have hAddrEq : ((arm64V4Arch.symAddr envCtx 10 &&& 0xfffffffffffff000#64) +
      (arm64V4Arch.symAddr envCtx 10 &&& 0xfff#64)) =
      pl.symAddr "__libc" + 0x30#64 := by
    change ((envCtx.symAddr 10 &&& 0xfffffffffffff000#64) + (envCtx.symAddr 10 &&& 0xfff#64)) = _
    simp only [envCtx, beq_self_eq_true, ↓reduceIte, adrp_add_lo12_cancel]
  refine Entails.trans (by sep_perm :
    ((ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ preR rb) ∗ emp) ⊢
    (ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (Arm64.leBytes64 4096#64) ∗ preR rb)) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
    (a := pl.symAddr "__libc" + 0x30#64) (dq := dqLibc) (bs := Arm64.leBytes64 4096#64)
    ?_ rfl ?_
  · dsimp_env; exact hAddrEq
  rw [val_decodeLE_w64]
  change (ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (Arm64.leBytes64 4096#64) ∗ preR rb) ⊢ _
  wp_erased_pure
  -- Call 2 1 (`SVC #0` `SYS_mprotect`)
  have hOr0 : evalBinOp .or .w64 0#64 rb.x0 = rb.x0 := BitVec.zero_or
  have hSub1 : (4096#64 : BitVec 64) - 1#64 = 4095#64 := rfl
  have hNeg4k : (0#64 : BitVec 64) - 4096#64 = -4096#64 := rfl
  have hAddrAl : evalBinOp .and .w64 (evalBinOp .or .w64 0#64 rb.x0) (0#64 - 4096#64) = rb.x0 := by
    rw [hOr0, hNeg4k]; exact Pure.and_neg_pageSize_eq_self hpg
  have hLenAl :
      evalBinOp .sub .w64
        (evalBinOp .and .w64
          (evalBinOp .add .w64 (evalBinOp .or .w64 0#64 rb.x0)
            (evalBinOp .add .w64 (4096#64 - 1#64) rb.x1))
          (0#64 - 4096#64))
        (evalBinOp .and .w64 (evalBinOp .or .w64 0#64 rb.x0) (0#64 - 4096#64)) =
      BitVec.ofNat 64 (Arm64.pageAlignUp rb.x1.toNat) := by
    rw [hOr0, hSub1, hNeg4k]
    exact Pure.mprotect_aligned_len_eq hpg hlim
  have hProtExt :
      evalBinOp .ashr .w64 (evalBinOp .shl .w64 rb.x2 0x20#64) 0x20#64 = (prot32 rb).signExtend 64 :=
    evalBinOp_sxtw32 rb.x2 (prot32 rb) hprot
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec rb)
    (F := ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64)
    (postBody := fun rv => ⌜rv = 0#64⌝ ∗ postR rb)
    (hCall := Or.inr ⟨rfl, rfl, rb, rfl⟩)
    (hPre := by
      dsimp only [svcSpec]
      dsimp_env
      rw [hLenAl, hAddrAl, hProtExt]
      refine Entails.trans (Q := preR rb ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64)
        (by sep_perm) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hφ, rfl⟩ (Entails.refl _)))
    (hPost := fun rv => by
      dsimp only [svcSpec]
      refine pure_sepConj_elim_left fun hrv => ?_
      have h0 : rv = 0#64 := by simpa using hrv
      exact pure_sepConj_intro_left h0 (Entails.refl _))
    (hPostOther := fun rets hne => by
      dsimp only [svcSpec]
      refine pure_sepConj_elim_left fun h0 => False.elim (hne 0#64 h0))
    fun rv => ?_
  change ((⌜rv = 0#64⌝ ∗ postR rb) ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64) ⊢ _
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  -- Call 1 3 (`__syscall_ret` fast path on `0#64`)
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := syscallRet_ok_v4Spec)
    (F := ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb)
    (postBody := fun rv => ⌜rv = 0#64⌝)
    (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
    (hPre := by
      dsimp only [syscallRet_ok_v4Spec]
      dsimp_env
      refine Entails.trans (by sep_perm :
        (postR rb ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64) ⊢
        emp ∗ (ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb)) ?_
      exact sepConj_mono_left _ (pure_intro ⟨0#64, rfl, by decide⟩))
    (hPost := fun rv => by
      dsimp only [syscallRet_ok_v4Spec]
      refine pure_elim fun hrv => ?_
      have h0 : rv = 0#64 := by simpa using hrv
      exact pure_intro h0)
    (hPostOther := fun rets hne => by
      dsimp only [syscallRet_ok_v4Spec]
      exact pure_elim fun h0 => False.elim (hne 0#64 h0))
    fun rv => ?_
  dsimp only [wpOps]
  refine wpTerm_ret_bupd_erased (A := arm64V4Arch) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  dsimp only [allocaRes, allocaResAux]
  dsimp_env
  refine Entails.trans (by sep_perm :
    (ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb) ⊢
    emp ∗ (ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ postR rb)) ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left trivial (Entails.refl _))

end -- public section

/-! ## 4. `munmapAtom` V4 Certificates & Generic WP Theorem -/

public section

/-- Placement-generic L0 → L1 → L2 V4 lowering theorem for `munmapAtom`. -/
theorem munmap_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded munmapAtom pl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (hVw : ∀ spec, envCtx.calls 0 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__vm_wait")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hRet : ∀ spec, envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ spec, envCtx.calls 2 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr munmapAtom.id) ctx envCtx cc2_1 64 .sysv
      munmap_l2 := by
  have hVen' : ctx ⊢ AtomVeneersLoaded munmapAtom pl :=
    Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_of_relocs fun r hr _ => by
      have hprops : ∀ r ∈ munmapAtom.relocs, r.offset = 0x14 ∨ r.offset = 0x28 := by decide
      rcases hprops r hr with h14 | h28
      · rw [h14]; exact hven_vw
      · rw [h28]; exact hven_ret)
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit munmapAtom pl ctx muslCcTable
    cc2_1 munmap_hints munmap_l1 envCtx rfl (fun _ h => h) hCode hVen' munmap_cert1
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      simp only [munmap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        have hsigEq : sig = CallSig.c 0 0 0 .sysv := by
          rw [callConvToCallSig?_cc0_0] at hsig
          exact (Option.some.inj hsig).symm
        subst hsigEq
        exact ⟨by simpa [LinkPlacement.isUndefWeakTarget] using hndef_vw,
               by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hVw spec hcall⟩
      · simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        have hsigEq : sig = CallSig.c 1 1 32 .sysv := by
          rw [callConvToCallSig?_cc1_1] at hsig
          exact (Option.some.inj hsig).symm
        subst hsigEq
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRet spec hcall⟩)
    (hSvcCalls := by
      intro d spec hd _ hcall pc0 rb tp0 hpc
      simp only [munmap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact hSvc spec hcall pc0 rb tp0 hpc)
    (hSvcExiting := by
      intro d _ hd hexit
      simp only [munmap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; cases hexit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      munmap_l2 munmap_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      munmap_l1 munmap_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      munmap_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := munmap_l1) rfl (Entails.refl _) hRef hLower1

/-- Generic V4 proof of `munmapAtom` for any `SYS_munmap` (`215`) pre/post transition. -/
theorem munmap_v4_generic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (abiSpec : AbiSpec) (φ : MachineRegs → Prop) (preR postR : MachineRegs → SepProp)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (hStack : 64 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢ ⌜φ rb⌝ ∗ preR rb)
    (hNoTpidrPre : ∀ rb, φ rb → SepNoTpidr (preR rb))
    (hNoTpidrPost : ∀ rb, φ rb → SepNoTpidr (postR rb))
    (hPost : ∀ rb rb', φ rb → (⌜rb'.x0 = 0#64⌝ ∗ postR rb) ⊢ abiSpec.post rb rb')
    (hSvc : ∀ (pc0 : BitVec 64) (rb rbEntry : MachineRegs),
      pc0.toNat % 4 = 0 → φ rbEntry →
      rb.x8 = 215#64 → rb.x0 = rbEntry.x0 → rb.x1 = rbEntry.x1 →
      Reaches onExit pc0
        (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR rbEntry)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ postR rbEntry)) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl) abiSpec := by
  let ctx := CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
    CodeAtomLoaded syscall_retAtom pl
  let svcSpec (rbE : MachineRegs) : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        ⌜φ rbE ∧ args = [.int .w64 215#64, .int .w64 rbE.x0, .int .w64 rbE.x1]⌝ ∗ preR rbE
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ postR rbE }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 0 ∧ spec = dummyNoop_v4Spec) ∨
        (sym = 1 ∧ cc = 3 ∧ spec = syscallRet_ok_v4Spec) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ rbE, spec = svcSpec rbE)
      callsInd := fun _ _ _ => False }
  have hLower := munmap_lower_l2 (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hndef_vw hven_vw hven_ret
    (by
      intro spec hc
      rcases hc with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact fnSpecAt_vmWait (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)) hsym_vw
      · cases h0
      · cases h0)
    (by
      intro spec hc
      rcases hc with ⟨h1, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
      · cases h1
      · exact fnSpecAt_syscallRetOk (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)) hsym_ret
      · cases h1)
    (by
      intro spec hc pc0 rb tp0 hpc
      rcases hc with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, rbE, rfl⟩
      · cases h2
      · cases h2
      · dsimp only [svcSpec]
        refine Reaches.mono_pre (P' := ⌜φ rbE ∧
            [Val.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] =
              [Val.int .w64 215#64, .int .w64 rbE.x0, .int .w64 rbE.x1]⌝ ∗
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ preR rbE)) (by sep_perm) ?_
        refine Reaches.pure_left fun ⟨hφ, hargs⟩ => ?_
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        rcases hargs with ⟨hx8, hx0, hx1⟩
        refine svc_reaches_frame_tpidr (Q := fun r => ⌜[Val.int .w64 r] = [.int .w64 0#64]⌝ ∗ postR rbE) ?_
        refine Reaches.mono_post (fun pc' => sepConj_mono_right _ ?_) (hSvc pc0 rb rbE hpc hφ hx8 hx0 hx1)
        refine Entails.trans ?_ (sepExists_intro _ 0#64)
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))
  refine abiCallOk_of_v4_tpidr_guarded (cc := cc2_1) (fn := munmap_l2)
    (φ := φ) (preSep := preR)
    (post := fun rb rets => ⌜rets = [.int .w64 0#64]⌝ ∗ postR rb)
    hStack hPreSplit hNoTpidrPre
    (fun rb rets hφ => @sepNoTpidr_sepConj _ _ inferInstance (hNoTpidrPost rb hφ))
    (fun rb rb' hφ => by
      rw [readCallConvRets_cc2_1]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = 0#64 := by simpa using hret
      exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (hPost rb rb' hφ))
    hLower ?_
  intro tp rb ab hφ
  rw [readCallConvArgs_cc2_1]
  dsimp only [munmap_l2, allocaRes, wpFnTerm]
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  -- Call 0 0 (`__vm_wait`)
  refine wpOps_call_void_erased (A := arm64V4Arch) (spec := dummyNoop_v4Spec) (F := preR rb) (postBody := emp)
    (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
    (hPre := by
      dsimp only [dummyNoop_v4Spec]
      dsimp_env
      refine Entails.trans (by sep_perm : (preR rb ∗ emp) ⊢ emp ∗ preR rb) ?_
      exact sepConj_mono_left _ (pure_intro trivial))
    (hPost := by dsimp only [dummyNoop_v4Spec]; exact pure_elim fun _ => Entails.refl emp)
    (hPostNonNil := fun _ _ => by dsimp only [dummyNoop_v4Spec]; exact pure_elim fun h => nomatch h) ?_
  wp_erased_pure
  -- Call 2 1 (`SVC #0` `SYS_munmap`)
  have hOr0 (x : BitVec 64) : evalBinOp .or .w64 0#64 x = x := BitVec.zero_or
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec rb) (F := emp)
    (postBody := fun rv => ⌜rv = 0#64⌝ ∗ postR rb)
    (hCall := Or.inr (Or.inr ⟨rfl, rfl, rb, rfl⟩))
    (hPre := by
      dsimp only [svcSpec]
      dsimp_env
      rw [hOr0, hOr0, hOr0, hOr0]
      refine Entails.trans (by sep_perm : (emp ∗ preR rb) ⊢ preR rb ∗ emp) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hφ, rfl⟩ (Entails.refl _)))
    (hPost := fun rv => by
      dsimp only [svcSpec]
      refine pure_sepConj_elim_left fun hrv => ?_
      have h0 : rv = 0#64 := by simpa using hrv
      exact pure_sepConj_intro_left h0 (Entails.refl _))
    (hPostOther := fun rets hne => by
      dsimp only [svcSpec]
      exact pure_sepConj_elim_left fun h0 => False.elim (hne 0#64 h0))
    fun rv => ?_
  change ((⌜rv = 0#64⌝ ∗ postR rb) ∗ emp) ⊢ _
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  -- Call 1 3 (`__syscall_ret` fast path on `0#64`)
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := syscallRet_ok_v4Spec) (F := postR rb)
    (postBody := fun rv => ⌜rv = 0#64⌝)
    (hCall := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (hPre := by
      dsimp only [syscallRet_ok_v4Spec]
      dsimp_env
      refine Entails.trans (by sep_perm : (postR rb ∗ emp) ⊢ emp ∗ postR rb) ?_
      exact sepConj_mono_left _ (pure_intro ⟨0#64, rfl, by decide⟩))
    (hPost := fun rv => by
      dsimp only [syscallRet_ok_v4Spec]
      refine pure_elim fun hrv => ?_
      have h0 : rv = 0#64 := by simpa using hrv
      exact pure_intro h0)
    (hPostOther := fun rets hne => by
      dsimp only [syscallRet_ok_v4Spec]
      exact pure_elim fun h0 => False.elim (hne 0#64 h0))
    fun rv => ?_
  dsimp only [wpOps]
  refine wpTerm_ret_bupd_erased (A := arm64V4Arch) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  subst hrv
  dsimp only [allocaRes, allocaResAux]
  dsimp_env
  refine Entails.trans (by sep_perm : postR rb ⊢ emp ∗ postR rb) ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left trivial (Entails.refl _))

end -- public section

/-! ## 5. `mremapAtom` V4 Certificates & Generic WP Theorem -/

public section

/-- Placement-generic L0 → L1 → L2 V4 lowering theorem for `mremapAtom`. -/
theorem mremap_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded mremapAtom pl)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hRet : ∀ spec, envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ spec, envCtx.calls 2 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1,
                      .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1,
                         .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr mremapAtom.id) ctx envCtx cc5_1 144 .sysv
      mremap_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded mremapAtom (mremapMaskPl pl) :=
    Entails.trans hCode (mremap_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded mremapAtom (mremapMaskPl pl) :=
    Entails.trans (ctx_entails_emp ctx) (mremap_veneers_mask pl hven_ret)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr mremapAtom.id) ctx envCtx
      cc5_1 144 .sysv mremap_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit mremapAtom (mremapMaskPl pl) ctx muslCcTable
      cc5_1 mremap_hints mremap_l1 envCtx rfl (fun _ h => h) hCode' hVen' mremap_cert1
      (by
        intro d calleeCc sig spec hd hcc hsig hcall
        simp only [mremap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        have hsigEq : sig = CallSig.c 1 1 32 .sysv := by
          rw [callConvToCallSig?_cc1_1] at hsig
          exact (Option.some.inj hsig).symm
        subst hsigEq
        exact ⟨rfl, by
          simpa [mremapMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            hRet spec hcall⟩)
      (hSvcCalls := by
        intro d spec hd _ hcall pc0 rb tp0 hpc
        simp only [mremap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        exact hSvc spec hcall pc0 rb tp0 hpc)
      (hSvcExiting := by
        intro d _ hd hexit
        simp only [mremap_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; cases hexit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mremap_l2 mremap_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mremap_l1 mremap_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      mremap_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := mremap_l1) rfl (Entails.refl _) hRef hLower1

/-- Generic V4 proof of `mremapAtom` (`MREMAP_MAYMOVE = 1`) for any `SYS_mremap` (`216`)
    success-or-error transition, threading `ErrnoOwn` through `__syscall_ret`. -/
theorem mremap_v4_generic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (abiSpec : AbiSpec) (φ : MachineRegs → Prop)
    (preR : MachineRegs → SepProp) (postOk : MachineRegs → BitVec 64 → SepProp)
    (postErr : MachineRegs → SepProp)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_ret : pl.veneerAt mremapAtom.id 0x34 = none)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x24 = none)
    (hStack : 144 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢ ⌜φ rb⌝ ∗ preR rb ∗ ErrnoOwn)
    (hFacts : ∀ rb, φ rb →
      rb.x2.toNat ≤ USER_VA_LIMIT ∧ rb.x3.truncate 32 = 1#32)
    (hPostOk : ∀ rb rb', φ rb →
      (ErrnoOwn ∗ postOk rb rb'.x0) ⊢ abiSpec.post rb rb')
    (hPostErr : ∀ rb rb', φ rb → rb'.x0 = -1#64 →
      (ErrnoOwn ∗ postErr rb) ⊢ abiSpec.post rb rb')
    (hSvc : ∀ (pc0 : BitVec 64) (rb rbEntry : MachineRegs),
      pc0.toNat % 4 = 0 → φ rbEntry →
      rb.x8 = 216#64 → rb.x0 = rbEntry.x0 → rb.x1 = rbEntry.x1 →
      rb.x2 = rbEntry.x2 → rb.x3 = 1#64 → rb.x4 = 0#64 →
      Reaches onExit pc0
        (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR rbEntry)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
            ((⌜r < syscallErrThreshold⌝ ∗ postOk rbEntry r) ∨ₛ
             (⌜¬ r < syscallErrThreshold⌝ ∗ postErr rbEntry)))) :
    AbiCallOk onExit (pl.atomAddr mremapAtom.id)
      (CodeAtomLoaded mremapAtom pl ∗
        (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)) abiSpec := by
  let ctx := CodeAtomLoaded mremapAtom pl ∗
    (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
  let svcSpec (rbE : MachineRegs) : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        ⌜φ rbE ∧ args = [.int .w64 216#64, .int .w64 rbE.x0, .int .w64 rbE.x1,
          .int .w64 rbE.x2, .int .w64 1#64, .int .w64 0#64]⌝ ∗ preR rbE
      post := fun _ rets =>
        ∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r]⌝ ∗
          ((⌜r < syscallErrThreshold⌝ ∗ postOk rbE r) ∨ₛ
           (⌜¬ r < syscallErrThreshold⌝ ∗ postErr rbE)) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = 3 ∧ spec = syscallRet_full_v4Spec) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ rbE, spec = svcSpec rbE)
      callsInd := fun _ _ _ => False }
  have hLower := mremap_lower_l2 (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hven_ret
    (by
      intro spec hc
      rcases hc with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
      · exact fnSpecAt_syscallRetFull (sepConj_elim_right _ _) hsym_ret hsym_errno hven_errno
      · cases h1)
    (by
      intro spec hc pc0 rb tp0 hpc
      rcases hc with ⟨h2, _, _⟩ | ⟨_, _, rbE, rfl⟩
      · cases h2
      · dsimp only [svcSpec]
        refine Reaches.mono_pre (P' := ⌜φ rbE ∧
            [Val.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1,
             .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] =
              [Val.int .w64 216#64, .int .w64 rbE.x0, .int .w64 rbE.x1,
               .int .w64 rbE.x2, .int .w64 1#64, .int .w64 0#64]⌝ ∗
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ preR rbE)) (by sep_perm) ?_
        refine Reaches.pure_left fun ⟨hφ, hargs⟩ => ?_
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3, hx4⟩
        refine svc_reaches_frame_tpidr (Q := fun r =>
          ∃ₛ r0 : BitVec 64, ⌜[Val.int .w64 r] = [.int .w64 r0]⌝ ∗
            ((⌜r0 < syscallErrThreshold⌝ ∗ postOk rbE r0) ∨ₛ
             (⌜¬ r0 < syscallErrThreshold⌝ ∗ postErr rbE))) ?_
        refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun r => ?_))
          (hSvc pc0 rb rbE hpc hφ hx8 hx0 hx1 hx2 hx3 hx4)
        refine Entails.trans ?_ (sepExists_intro _ r)
        refine sepConj_mono_right _ ?_
        refine Entails.trans ?_ (sepExists_intro _ r)
        exact pure_sepConj_intro_left rfl (Entails.refl _))
  let splitSpec : AbiSpec :=
    { stackNeed := abiSpec.stackNeed
      pre := fun rb => ⌜φ rb⌝ ∗ preR rb ∗ ErrnoOwn
      post := abiSpec.post }
  have hSplitOk : AbiCallOk onExit (pl.atomAddr mremapAtom.id) ctx splitSpec := by
    refine abiCallOk_of_v4_with_tpidr (cc := cc5_1) (fn := mremap_l2) (abiSpec := splitSpec)
      (post := fun _ rb rets =>
        ⌜φ rb⌝ ∗ ErrnoOwn ∗
          ((∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r]⌝ ∗ postOk rb r) ∨ₛ
           (⌜rets = [.int .w64 (-1#64)]⌝ ∗ postErr rb)))
      hStack
      (fun rb => by
        dsimp only [splitSpec]
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ errnoOwn_dup_tpidr)) ?_
        rw [sepExists_sepConj_right, sepExists_sepConj_right]
        refine sepExists_elim fun tp => Entails.trans (by sep_perm) (sepExists_intro _ tp))
      (fun _ rb rb' _ => by
        rw [readCallConvRets_cc5_1]
        dsimp only [splitSpec]
        refine pure_sepConj_elim_left fun hφ => ?_
        rw [sepOr_sepConj_right]
        refine sepOr_elim ?_ ?_
        · rw [sepExists_sepConj_right]
          refine sepExists_elim fun r => ?_
          refine Entails.trans (by sep_perm :
            (ErrnoOwn ∗ ⌜[Val.int .w64 rb'.x0] = [.int .w64 r]⌝ ∗ postOk rb r) ⊢
            (⌜[Val.int .w64 rb'.x0] = [.int .w64 r]⌝ ∗ ErrnoOwn ∗ postOk rb r)) ?_
          refine pure_sepConj_elim_left fun hret => ?_
          have hr : rb'.x0 = r := by simpa using hret
          rw [← hr]
          exact hPostOk rb rb' hφ
        · refine Entails.trans (by sep_perm :
            (ErrnoOwn ∗ ⌜[Val.int .w64 rb'.x0] = [.int .w64 (-1#64)]⌝ ∗ postErr rb) ⊢
            (⌜[Val.int .w64 rb'.x0] = [.int .w64 (-1#64)]⌝ ∗ ErrnoOwn ∗ postErr rb)) ?_
          refine pure_sepConj_elim_left fun hret => ?_
          have hr : rb'.x0 = -1#64 := by simpa using hret
          exact hPostErr rb rb' hφ hr)
      hLower ?_
    intro tp rb ab
    dsimp only [splitSpec, mremap_l2]
    simp only [allocaRes, allocaResAux]
    refine Entails.trans (by sep_perm :
      ((⌜φ rb⌝ ∗ preR rb ∗ ErrnoOwn) ∗ (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ emp)) ⊢
      (⌜φ rb⌝ ∗ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 8 ∗ preR rb ∗ ErrnoOwn))) ?_
    refine pure_sepConj_elim_left fun hφ => pure_sepConj_elim_left fun hab0 => ?_
    obtain ⟨hnew_lim, hflags⟩ := hFacts rb hφ
    rw [readCallConvArgs_cc5_1]
    dsimp only [wpFnTerm]
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := ab 0) ?_ ?_
    · dsimp_env
    dsimp_env
    rw [val_encodeLE_w64]
    change (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ preR rb ∗ ErrnoOwn) ⊢ _
    wp_erased_pure
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by dsimp_env; exact ugt_off_max_false hnew_lim) ?_
    -- Block 1: check `MREMAP_FIXED` bit 1
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    have hNoFixed :
        evalCmpPred .ne .w64 (evalBinOp .and .w64 ((rb.x3.truncate 32).zeroExtend 64) 2#64) 0#64 = false := by
      rw [hflags]; decide
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by dsimp_env; exact hNoFixed) ?_
    -- Block 2: `sxtw x3, w19`, `svc #0`, `bl __syscall_ret`
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    have hFlagsExt :
        evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = 1#64 :=
      evalBinOp_sxtw32_zext rb.x3 1#32 hflags
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec rb)
      (F := ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ ErrnoOwn)
      (postBody := fun r =>
        (⌜r < syscallErrThreshold⌝ ∗ postOk rb r) ∨ₛ
        (⌜¬ r < syscallErrThreshold⌝ ∗ postErr rb))
      (hCall := Or.inr ⟨rfl, rfl, rb, rfl⟩)
      (hPre := by
        dsimp only [svcSpec]
        dsimp_env
        rw [hFlagsExt]
        refine Entails.trans (by sep_perm :
          (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ preR rb ∗ ErrnoOwn) ⊢
          preR rb ∗ (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ ErrnoOwn)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hφ, rfl⟩ (Entails.refl _)))
      (hPost := fun r => by
        dsimp only [svcSpec]
        refine sepExists_elim fun r0 => pure_sepConj_elim_left fun hr => ?_
        have heq : r = r0 := by simpa using hr
        rw [heq]; exact Entails.refl _)
      (hPostOther := fun rets hne => by
        dsimp only [svcSpec]
        refine sepExists_elim fun r0 => pure_sepConj_elim_left fun hr =>
          False.elim (hne r0 hr))
      fun r => ?_
    -- Split on success vs error BEFORE calling `__syscall_ret`
    change (((⌜r < syscallErrThreshold⌝ ∗ postOk rb r) ∨ₛ (⌜¬ r < syscallErrThreshold⌝ ∗ postErr rb)) ∗
      (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ ErrnoOwn)) ⊢ _
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · -- Success branch: `r < syscallErrThreshold`
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hlt => ?_
      refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := syscallRet_full_v4Spec)
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postOk rb r)
        (postBody := fun rv => ⌜rv = r⌝ ∗ ErrnoOwn)
        (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
        (hPre := by
          dsimp only [syscallRet_full_v4Spec]
          dsimp_env
          refine Entails.trans (by sep_perm :
            (postOk rb r ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ ErrnoOwn) ⊢
            ErrnoOwn ∗ (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postOk rb r)) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨r, rfl⟩ (Entails.refl _)))
        (hPost := fun rv => by
          dsimp only [syscallRet_full_v4Spec]
          refine pure_sepConj_elim_left fun ⟨r0, harg, hret⟩ => ?_
          have hr0 : r0 = r := by simpa using harg.symm
          simp only [hr0, hlt, ↓reduceIte] at hret
          have hrv : rv = r := by simpa using hret
          exact pure_sepConj_intro_left hrv (Entails.refl _))
        (hPostOther := fun rets hne => by
          dsimp only [syscallRet_full_v4Spec]
          refine pure_sepConj_elim_left fun ⟨r0, _, hret⟩ =>
            False.elim (hne (if r0 < syscallErrThreshold then r0 else -1#64) hret))
        fun rv => ?_
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      change ((⌜rv = r⌝ ∗ ErrnoOwn) ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postOk rb r) ⊢ _
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hrv => ?_
      subst rv
      dsimp_env
      refine Entails.trans (by sep_perm :
        (ErrnoOwn ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postOk rb r) ⊢
        ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ (ErrnoOwn ∗ postOk rb r)) ?_
      refine Entails.trans
        (sepConj_mono (ptsTo_uninit_of_full (ab 0) (Arm64.leBytes64 rb.x4)) (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hlen8 : (Arm64.leBytes64 rb.x4).length = 8 := rfl
      rw [hlen8]
      refine Entails.trans (by sep_perm :
        (ptsToUninit (ab 0) 8 ∗ ErrnoOwn ∗ postOk rb r) ⊢
        (ptsToUninit (ab 0) 8 ∗ emp) ∗ (ErrnoOwn ∗ postOk rb r)) ?_
      refine sepConj_mono (pure_sepConj_intro_left hab0 (Entails.refl _))
        (pure_sepConj_intro_left hφ (sepConj_mono_right _ ?_))
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine Entails.trans ?_ (sepExists_intro _ r)
      exact pure_sepConj_intro_left rfl (Entails.refl _)
    · -- Error branch: `¬ r < syscallErrThreshold`
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hnlt => ?_
      refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := syscallRet_full_v4Spec)
        (F := ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postErr rb)
        (postBody := fun rv => ⌜rv = -1#64⌝ ∗ ErrnoOwn)
        (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
        (hPre := by
          dsimp only [syscallRet_full_v4Spec]
          dsimp_env
          refine Entails.trans (by sep_perm :
            (postErr rb ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ ErrnoOwn) ⊢
            ErrnoOwn ∗ (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postErr rb)) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨r, rfl⟩ (Entails.refl _)))
        (hPost := fun rv => by
          dsimp only [syscallRet_full_v4Spec]
          refine pure_sepConj_elim_left fun ⟨r0, harg, hret⟩ => ?_
          have hr0 : r0 = r := by simpa using harg.symm
          simp only [hr0, hnlt, ↓reduceIte] at hret
          have hrv : rv = -1#64 := by simpa using hret
          exact pure_sepConj_intro_left hrv (Entails.refl _))
        (hPostOther := fun rets hne => by
          dsimp only [syscallRet_full_v4Spec]
          refine pure_sepConj_elim_left fun ⟨r0, _, hret⟩ =>
            False.elim (hne (if r0 < syscallErrThreshold then r0 else -1#64) hret))
        fun rv => ?_
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      change ((⌜rv = -1#64⌝ ∗ ErrnoOwn) ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postErr rb) ⊢ _
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hrv => ?_
      subst hrv
      dsimp_env
      refine Entails.trans (by sep_perm :
        (ErrnoOwn ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ postErr rb) ⊢
        ptsTo (ab 0) .full (Arm64.leBytes64 rb.x4) ∗ (ErrnoOwn ∗ postErr rb)) ?_
      refine Entails.trans
        (sepConj_mono (ptsTo_uninit_of_full (ab 0) (Arm64.leBytes64 rb.x4)) (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hlen8 : (Arm64.leBytes64 rb.x4).length = 8 := rfl
      rw [hlen8]
      refine Entails.trans (by sep_perm :
        (ptsToUninit (ab 0) 8 ∗ ErrnoOwn ∗ postErr rb) ⊢
        (ptsToUninit (ab 0) 8 ∗ emp) ∗ (ErrnoOwn ∗ postErr rb)) ?_
      refine sepConj_mono (pure_sepConj_intro_left hab0 (Entails.refl _))
        (pure_sepConj_intro_left hφ (sepConj_mono_right _ ?_))
      exact Entails.trans (pure_sepConj_intro_left trivial (Entails.refl _)) (sepOr_intro_right _ _)
  exact AbiCallOk.conseq (spec := splitSpec) (spec' := abiSpec)
    (Nat.le_refl _) hPreSplit (fun _ _ => Entails.refl _) hSplitOk

end -- public section

/-! ## 6. `mmapAtom` Anonymous Path V4 Certificates & Generic WP Theorem -/

public section

/-- Placement-generic L0 → L1 → L2 V4 lowering theorem for `mmapAtom` (anonymous path). -/
theorem mmap_anon_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded mmapAtom pl)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hRet : ∀ spec, envCtx.calls 1 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ spec, envCtx.calls 2 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1,
                      .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1,
                         .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5]
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr mmapAtom.id) ctx envCtx cc6_1 64 .sysv
      mmapAnon_l2 := by
  have hCode' : ctx ⊢ CodeAtomLoaded mmapMaskAtom (mmapMaskPl pl) :=
    Entails.trans hCode (mmap_codeAtom_mask pl)
  have hVen' : ctx ⊢ AtomVeneersLoaded mmapMaskAtom (mmapMaskPl pl) :=
    Entails.trans (ctx_entails_emp ctx) (mmap_veneers_mask pl hven_ret)
  have hLower1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr mmapAtom.id) ctx envCtx
      cc6_1 64 .sysv mmapAnon_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit mmapMaskAtom (mmapMaskPl pl) ctx muslCcTable
      cc6_1 mmapAnon_hints mmapAnon_l1 envCtx rfl (fun _ h => h) hCode' hVen' mmapAnon_cert1
      (by
        intro d calleeCc sig spec hd hcc hsig hcall
        simp only [mmapAnon_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        simp only [muslCcTable, Option.some.injEq] at hcc; subst hcc
        have hsigEq : sig = CallSig.c 1 1 32 .sysv := by
          rw [callConvToCallSig?_cc1_1] at hsig
          exact (Option.some.inj hsig).symm
        subst hsigEq
        exact ⟨rfl, by
          simpa [mmapMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
            hRet spec hcall⟩)
      (hSvcCalls := by
        intro d spec hd _ hcall pc0 rb tp0 hpc
        simp only [mmapAnon_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        exact hSvc spec hcall pc0 rb tp0 hpc)
      (hSvcExiting := by
        intro d _ hd hexit
        simp only [mmapAnon_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; cases hexit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mmapAnon_l2 mmapAnon_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      mmapAnon_l1 mmapAnon_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      mmapAnon_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := mmapAnon_l1) rfl (Entails.refl _) hRef hLower1

/-- Generic V4 proof of `mmapAtom` for any anonymous (`addr = 0`, `off = 0`, `fd = -1`,
    `flags ∈ {0x22, 0x20022}`) `SYS_mmap` (`222`) contract. -/
theorem mmap_anon_v4_generic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (abiSpec : AbiSpec) (φ : MachineRegs → Prop)
    (preR : MachineRegs → SepProp) (postR : MachineRegs → BitVec 64 → SepProp)
    (prot32 : BitVec 32)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hStack : 64 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢ ⌜φ rb⌝ ∗ preR rb)
    (hFacts : ∀ rb, φ rb →
      rb.x0 = 0#64 ∧
      rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = prot32 ∧
      (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64)
    (hNoTpidrPre : ∀ rb, φ rb → SepNoTpidr (preR rb))
    (hNoTpidrPost : ∀ rb base, φ rb → SepNoTpidr (postR rb base))
    (hPost : ∀ rb rb', φ rb → postR rb rb'.x0 ⊢ abiSpec.post rb rb')
    (hSvc : ∀ (pc0 : BitVec 64) (rb rbEntry : MachineRegs),
      pc0.toNat % 4 = 0 → φ rbEntry →
      rb.x8 = 222#64 → rb.x0 = 0#64 → rb.x1 = rbEntry.x1 →
      rb.x2 = prot32.signExtend 64 →
      (rb.x3 = 0x22#64 ∨ rb.x3 = 0x20022#64) →
      rb.x4 = -1#64 → rb.x5 = 0#64 →
      Reaches onExit pc0
        (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR rbEntry)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ base : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := base } ∗ postR rbEntry base)) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) abiSpec := by
  let ctx := CodeAtomLoaded mmapAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let svcSpec (rbE : MachineRegs) : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        ⌜φ rbE ∧ ∃ flg : BitVec 64, (flg = 0x22#64 ∨ flg = 0x20022#64) ∧
          args = [.int .w64 222#64, .int .w64 0#64, .int .w64 rbE.x1,
            .int .w64 (prot32.signExtend 64), .int .w64 flg, .int .w64 (-1#64),
            .int .w64 0#64]⌝ ∗ preR rbE
      post := fun _ rets =>
        ∃ₛ base : BitVec 64,
          ⌜rets = [.int .w64 base] ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat ≤ USER_VA_LIMIT⌝ ∗
          postR rbE base }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = 3 ∧ spec = syscallRet_ok_v4Spec) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ rbE, spec = svcSpec rbE)
      callsInd := fun _ _ _ => False }
  have hLower := mmap_anon_lower_l2 (onExit := onExit) pl ctx envCtx
    (sepConj_elim_left _ _) hven_ret
    (by
      intro spec hc
      rcases hc with ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
      · exact fnSpecAt_syscallRetOk (sepConj_elim_right _ _) hsym_ret
      · cases h1)
    (by
      intro spec hc pc0 rb tp0 hpc
      rcases hc with ⟨h2, _, _⟩ | ⟨_, _, rbE, rfl⟩
      · cases h2
      · dsimp only [svcSpec]
        refine Reaches.mono_pre (P' := ⌜φ rbE ∧ ∃ flg : BitVec 64, (flg = 0x22#64 ∨ flg = 0x20022#64) ∧
            [Val.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
             .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] =
              [Val.int .w64 222#64, .int .w64 0#64, .int .w64 rbE.x1,
               .int .w64 (prot32.signExtend 64), .int .w64 flg, .int .w64 (-1#64),
               .int .w64 0#64]⌝ ∗
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗ preR rbE)) (by sep_perm) ?_
        refine Reaches.pure_left fun ⟨hφ, flg, hflg, hargs⟩ => ?_
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5⟩
        rw [← hx3] at hflg
        refine svc_reaches_frame_tpidr (Q := fun r =>
          ∃ₛ base : BitVec 64,
            ⌜[Val.int .w64 r] = [.int .w64 base] ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
              base.toNat ≤ USER_VA_LIMIT⌝ ∗ postR rbE base) ?_
        refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_elim fun base =>
          pure_sepConj_elim_left fun ⟨hmin, hlim⟩ => ?_))
          (hSvc pc0 rb rbE hpc hφ hx8 hx0 hx1 hx2 hflg hx4 hx5)
        refine Entails.trans ?_ (sepExists_intro _ base)
        refine sepConj_mono_right _ ?_
        refine Entails.trans ?_ (sepExists_intro _ base)
        exact pure_sepConj_intro_left ⟨rfl, hmin, hlim⟩ (Entails.refl _))
  refine abiCallOk_of_v4_tpidr_guarded (cc := cc6_1) (fn := mmapAnon_l2)
    (φ := φ) (preSep := preR)
    (post := fun rb rets => ∃ₛ base : BitVec 64, ⌜rets = [.int .w64 base]⌝ ∗ postR rb base)
    hStack hPreSplit hNoTpidrPre
    (fun rb rets hφ => @sepNoTpidr_sepExists _ _ fun base =>
      @sepNoTpidr_sepConj _ _ inferInstance (hNoTpidrPost rb base hφ))
    (fun rb rb' hφ => by
      rw [readCallConvRets_cc6_1]
      refine sepExists_elim fun base => pure_sepConj_elim_left fun hret => ?_
      have hb : rb'.x0 = base := by simpa using hret
      rw [← hb]
      exact hPost rb rb' hφ)
    hLower ?_
  intro tp rb ab hφ
  obtain ⟨hx0, hlen_lim, hprot, hflg, hfd, hoff⟩ := hFacts rb hφ
  rw [readCallConvArgs_cc6_1]
  dsimp only [mmapAnon_l2, allocaRes, wpFnTerm]
  -- Block 0: check `off & 0xfff == 0`
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  have hOffAligned : evalCmpPred .ne .w64 (evalBinOp .and .w64 rb.x5 0xfff#64) 0#64 = false := by
    rw [hoff]; decide
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by dsimp_env; exact hOffAligned) ?_
  -- Block 1: check `len <= 0x7ffffffffffffffe`
  dsimp_env
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by dsimp_env; exact ugt_off_max_false hlen_lim) ?_
  -- Block 2: zero-extend `w3, w2, w4`, check `MAP_FIXED` bit 4 = 0
  dsimp_env
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  have hNoFixed :
      evalCmpPred .ne .w64 (evalBinOp .and .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x10#64) 0#64 = false := by
    rcases hflg with h | h <;> rw [h] <;> decide
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by dsimp_env; exact hNoFixed) ?_
  -- Block 3: sign-extend `prot, fd, flags`, `svc #0`, check `!(addr == 0 && base + 1 == 0)`
  dsimp_env
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  wp_erased_pure
  have hAddr0 : evalBinOp .or .w64 0#64 (evalBinOp .or .w64 0#64 rb.x0) = 0#64 := by
    rw [hx0]; decide
  have hProtExt :
      evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x2.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 =
        prot32.signExtend 64 :=
    evalBinOp_sxtw32_zext rb.x2 prot32 hprot
  have hFdExt :
      evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x4.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 =
        -1#64 :=
    evalBinOp_sxtw32_zext rb.x4 0xffffffff#32 hfd
  have hFlgExt :
      evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = 0x22#64 ∨
      evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = 0x20022#64 := by
    rcases hflg with h | h
    · left; exact evalBinOp_sxtw32_zext rb.x3 0x22#32 h
    · right; exact evalBinOp_sxtw32_zext rb.x3 0x20022#32 h
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec rb) (F := emp)
    (postBody := fun base =>
      ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat ≤ USER_VA_LIMIT⌝ ∗ postR rb base)
    (hCall := Or.inr ⟨rfl, rfl, rb, rfl⟩)
    (hPre := by
      dsimp only [svcSpec]
      dsimp_env
      rw [hAddr0, hProtExt, hFdExt, hoff]
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hφ, _, hFlgExt, rfl⟩ (Entails.refl _)))
    (hPost := fun base => by
      dsimp only [svcSpec]
      refine sepExists_elim fun b0 => pure_sepConj_elim_left fun ⟨hb, hmin, hlim⟩ => ?_
      have heq : base = b0 := by simpa using hb
      rw [heq]; exact pure_sepConj_intro_left ⟨hmin, hlim⟩ (Entails.refl _))
    (hPostOther := fun rets hne => by
      dsimp only [svcSpec]
      refine sepExists_elim fun b0 => pure_sepConj_elim_left fun ⟨hb, _, _⟩ =>
        False.elim (hne b0 hb))
    fun base => ?_
  change ((⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat ≤ USER_VA_LIMIT⌝ ∗ postR rb base) ∗ emp) ⊢ _
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hmin, hlim⟩ => ?_
  have ⟨hlt_err, _, hne_neg1⟩ := Pure.user_va_mmap_facts hmin hlim
  wp_erased_pure
  dsimp only [wpOps]
  refine wpTerm_condBr_false_erased (A := arm64V4Arch)
    (by
      dsimp_env
      have hEq0 : (base + 1#64 == 0#64) = false := beq_false_of_ne hne_neg1
      cases evalCmpPred .eq .w64 (evalBinOp .or .w64 0#64 rb.x0) 0#64 <;> simp [hEq0]) ?_
  -- Block 5: tail call `__syscall_ret(base)`
  dsimp_env
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  dsimp only [wpOps]
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := syscallRet_ok_v4Spec) (F := postR rb base)
    (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
    (hPre := by
      dsimp only [syscallRet_ok_v4Spec]
      dsimp_env
      refine Entails.trans (by sep_perm : (postR rb base ∗ emp) ⊢ emp ∗ postR rb base) ?_
      exact sepConj_mono_left _ (pure_intro ⟨base, rfl, hlt_err⟩))
    fun rets => ?_
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [syscallRet_ok_v4Spec]
  dsimp_env
  refine pure_sepConj_elim_left fun hrets => ?_
  refine Entails.trans (by sep_perm : postR rb base ⊢ emp ∗ postR rb base) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ base)
  exact pure_sepConj_intro_left hrets (Entails.refl _)

end -- public section

/-! ## 7. `mmapAtom` `MAP_FIXED` Path V4 Certificates & Generic WP Theorem -/

private def mmapFixedMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun name =>
      if name == "__mmap_dead_7c" then (pl.veneerAt mmapAtom.id 0x7c).getD (pl.symAddr "___errno_location")
      else if name == "__mmap_dead_94" then (pl.veneerAt mmapAtom.id 0x94).getD (pl.symAddr "___errno_location")
      else pl.symAddr name
    veneerAt := fun aid off =>
      if aid == mmapAtom.id && (off == 0x7c || off == 0x94) then none
      else pl.veneerAt aid off }

private theorem mmapFixed_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64)
    (off : Nat) (w0 wElf : BitVec 32) {r : RelocSite}
    (hr : relocSiteAt mmapAtom.relocs off = some r) :
    singleRelocRealizesWord mmapAtom.id pl pc off w0 wElf r =
      singleRelocRealizesWord mmapMaskAtom.id (mmapFixedMaskPl pl) pc off w0 wElf
        (if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
         else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
         else r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have ⟨hadd, hcases⟩ := mmapAtom_relocs_props r hmem
  subst hoff
  have hid : mmapMaskAtom.id = mmapAtom.id := rfl
  rw [hid]
  rcases hcases with ⟨h78, hkind, htgt⟩ | ⟨h7c, hkind, htgt⟩ | ⟨h94, hkind, htgt⟩ | ⟨hac, hkind, htgt⟩
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h78, mmapFixedMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h7c, mmapFixedMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · simp [singleRelocRealizesWord, hkind, htgt, hadd, h94, mmapFixedMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · have hiff : (if r.offset == 0x7c then { r with target := .sym "__mmap_dead_7c" false }
        else if r.offset == 0x94 then { r with target := .sym "__mmap_dead_94" false }
        else r) = r := by rw [hac]; rfl
    rw [hiff]
    have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [singleRelocRealizesWord, hkind, htgt, hadd, hac, mmapFixedMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      show ("__vm_wait" == "__mmap_dead_7c") = false by decide,
      show ("__vm_wait" == "__mmap_dead_94") = false by decide,
      show (0xac == 0x7c) = false by decide,
      show (0xac == 0x94) = false by decide,
      Bool.or_false, Bool.and_false, h0, BitVec.add_zero]
    split <;> rfl

private theorem mmapFixed_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (k off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords mmapAtom pl base k off atomRest sliceRest =
        codeAtomRealizesWords mmapMaskAtom (mmapFixedMaskPl pl) base k off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords, mmapMaskAtom_relocSiteAt]
    cases h : relocSiteAt mmapAtom.relocs off with
    | none => rfl
    | some r => exact mmapFixed_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
    have ⟨h1, h2, h3⟩ := mmapAtom_noPair off
    have ⟨m1, m2, m3⟩ := mmapMaskAtom_noPair off
    simp only [codeAtomRealizesWords, h1, h2, h3, m1, m2, m3, mmapMaskAtom_relocSiteAt]
    congr 1
    · cases h : relocSiteAt mmapAtom.relocs off with
      | none => rfl
      | some r => exact mmapFixed_singleReloc_mask pl _ off _ _ h
    · exact mmapFixed_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem mmapFixed_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded mmapAtom pl ⊢ CodeAtomLoaded mmapMaskAtom (mmapFixedMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  have h1 : mmapMaskAtom.bytes = mmapAtom.bytes := rfl
  have h2 : mmapMaskAtom.id = mmapAtom.id := rfl
  have h3 : mmapMaskAtom.align = mmapAtom.align := rfl
  have h4 : (mmapFixedMaskPl pl).atomAddr mmapAtom.id = pl.atomAddr mmapAtom.id := rfl
  have h5 : ∀ n : Nat, (mmapMaskAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) =
    (mmapAtom.relocs.all fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) := fun _ => rfl
  unfold codeAtomRealizesSlice at hreal ⊢
  simp only [h1, h2, h3, h4, h5] at hreal ⊢
  rw [← mmapFixed_realizesWords_mask]
  exact hreal

private theorem mmapFixed_veneers_mask (pl : LinkPlacement)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none) :
    (emp : SepProp) ⊢ AtomVeneersLoaded mmapMaskAtom (mmapFixedMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hmem : ∃ r0 ∈ mmapAtom.relocs,
      (if r0.offset == 0x7c then { r0 with target := .sym "__mmap_dead_7c" false }
       else if r0.offset == 0x94 then { r0 with target := .sym "__mmap_dead_94" false }
       else r0) = r := by
    simpa [mmapMaskAtom] using hr
  rcases hmem with ⟨r0, hr0, rfl⟩
  have ⟨_, hcases⟩ := mmapAtom_relocs_props r0 hr0
  rcases hcases with ⟨h78, _, _⟩ | ⟨h7c, _, _⟩ | ⟨h94, _, _⟩ | ⟨hac, _, _⟩
  · have hid : mmapMaskAtom.id = mmapAtom.id := rfl
    simp [mmapFixedMaskPl, hid, h78, hven_ret]
  · have hid : mmapMaskAtom.id = mmapAtom.id := rfl
    simp [mmapFixedMaskPl, hid, h7c]
  · have hid : mmapMaskAtom.id = mmapAtom.id := rfl
    simp [mmapFixedMaskPl, hid, h94]
  · have hid : mmapMaskAtom.id = mmapAtom.id := rfl
    simp [mmapFixedMaskPl, hid, hac, hven_vw]

/-- Cert 1 checker for `mmapFixed` (identical to `checkMuslAtom` on the subset of features used by
    `mmapFixed`, allowing `.localAlloca 0 16` to be reclaimed into `StackBelow` before the tail
    `b __syscall_ret` at `+0x78`). -/
private def checkMmapFixedTailJump26 (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (off : Nat) (st : Arm64StepState)
    (remOps : List Op) (term : Term) : Bool :=
  match remOps, term with
  | [], .tailCall sym ccId argVars =>
      match relocSiteAt atom.relocs off with
      | none => false
      | some r =>
          match hints.callees.find? fun c =>
              (c.sym == sym) && (c.ccId == ccId) &&
              (c.target == r.target) && (c.addend == r.addend) with
          | none => false
          | some desc =>
              match ccTable.lookup ccId with
              | none => false
              | some calleeCc =>
                  let w0 := word32OfBytesLE atom.bytes off
                  (r.kind == .jump26) &&
                  decide (r.offset = off) &&
                  ((w0 &&& 0xfc000000#32) == 0x14000000#32) &&
                  !cc.callerReturnSlot &&
                  !calleeCc.callerReturnSlot &&
                  decide (calleeCc.stackAlign = 16) &&
                  decide (st.spOffset = 0) &&
                  decide (desc.stackNeed ≤ hints.frameSize + hints.maxCalleeStack) &&
                  (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                  SavedLocState.beq st.retState .inReg &&
                  arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) &&
                  arm64LocListEq calleeCc.retLocs cc.retLocs &&
                  checkLocsVars st.locMap calleeCc.argLocs argVars
  | _, _ => false

private def checkMmapFixedNoRelocStep (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : Instr) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op) :
    Option (Arm64StepState × List Int × List Op) :=
  match checkArm64PrologueStpSpill cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        match removeSlot? eaOff freeSlots with
        | some fs1 =>
            match removeSlot? (eaOff + 8) fs1 with
            | some fs2 => some (st', fs2, remOps)
            | none => none
        | none => none
      else none
  | none =>
  match checkArm64EpilogueLdpReload cc insn st with
  | some (eaOff, st') =>
      if decide (st.spOffset % 16 = 0) then
        some (st', eaOff :: (eaOff + 8) :: freeSlots, remOps)
      else none
  | none =>
  if insnPcIrrel insn then
    match findArm64InsnSplit .erased cc 0#64 insn st remOps with
    | some (st', _ops1, ops2) => some (st', freeSlots, ops2)
    | none =>
        match findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
        | some (st', _ops1, ops2) => some (st', freeSlots, ops2)
        | none => none
  else none

private def isSvc0Insn : Instr → Bool
  | .system false 0#16 => true
  | _ => false

private def isMmapFixedNonRetTerm : Term → Bool
  | .br _ _ | .condBr _ _ _ _ _ | .unreachable => true
  | _ => false

private def checkMmapFixedBlockInsns (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (term : Term) :
    Nat → Nat → Arm64StepState → List Int → List Op → Bool
  | 0, curOff, st, freeSlots, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      checkArm64Fallthrough mcfg0 entryLocs blkSpOff blkSaved blkRetState
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
  | n + 1, curOff, st, freeSlots, remOps =>
      let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
      let blkSpOff : BlockId → Int := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
      let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
      let blkRetState : BlockId → SavedLocState := fun b =>
        (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
      match relocSiteAt atom.relocs curOff with
      | some r =>
          if r.kind == .jump26 then
            (n == 0) &&
            checkMmapFixedTailJump26 atom ccTable cc hints curOff st remOps term &&
            checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term
          else
            match remOps with
            | op :: opsRest =>
                match checkArm64AtomCall26 atom ccTable cc hints.toArm64Hints curOff st op with
                | some st' =>
                    (st.savedMap.all fun p =>
                      (Arm64Loc.aapcs64Preserved.any fun l => arm64LocEq l p.1) &&
                      (match p with | (.v _, .spilled _ _) => false | _ => true)) &&
                    (Arm64Loc.aapcs64Preserved.all fun l =>
                      match l with | .v _ => st.savedMap.any (fun p => arm64LocEq p.1 l && SavedLocState.beq p.2 .inReg) | _ => true) &&
                    (st'.locMap.all fun p =>
                      (Arm64Loc.aapcs64Preserved.any fun l => arm64LocEq l p.1) &&
                      (match p.1 with | .v _ => false | _ => true)) &&
                    checkMmapFixedBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                      n (curOff + 4) st' freeSlots opsRest
                | none => false
            | [] => false
      | none =>
          let w := word32OfBytesLE atom.bytes curOff
          if w == AtomSep.svc0InstrWord then
            match checkMuslAtomSvcCall cc hints curOff st remOps with
            | some (st', opsRest) =>
                checkMmapFixedBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                  n (curOff + 4) st' freeSlots opsRest
            | none => false
          else
            match _root_.Arm64.decode w with
            | none => false
            | some insn =>
                if isSvc0Insn insn then false
                else
                    match n with
                    | 0 =>
                        if checkArm64Term cc mcfg0 entryLocs blkSpOff blkSaved blkRetState
                            (BitVec.ofNat 64 curOff) insn st remOps term &&
                            checkMuslTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                            isMmapFixedNonRetTerm term then
                          true
                        else
                          match checkMmapFixedNoRelocStep cc (some (-16)) insn st freeSlots remOps with
                          | some (st', fs', opsRest) =>
                              checkMmapFixedBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                                0 (curOff + 4) st' fs' opsRest
                          | none => false
                    | n' + 1 =>
                        match checkMmapFixedNoRelocStep cc (some (-16)) insn st freeSlots remOps with
                        | some (st', fs', opsRest) =>
                            checkMmapFixedBlockInsns atom ccTable cc hints mcfg0 initFreeSlots term
                              (n' + 1) (curOff + 4) st' fs' opsRest
                        | none => false

private def checkMmapFixedBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else
    decide (h.off % 4 = 0) &&
    decide (h.off + 4 * h.insnsLen ≤ atom.bytes.length) &&
    checkMmapFixedBlockInsns atom ccTable cc hints mcfg0 initFreeSlots blk.term
      h.insnsLen h.off
      { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
        retState := h.retState, spills := hints.spills }
      h.freeSlots blk.ops

private def checkMmapFixedBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : MuslAtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
      checkMmapFixedBlock atom ccTable cc hints mcfg0 initFreeSlots h b &&
      checkMmapFixedBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs
  | _, _ => false

private theorem mmapFixed_cert1 :
    checkMmapFixedBlocksAux mmapMaskAtom muslCcTable cc6_1 mmapFixed_hints
      (mcfgOfBase 0#64 mmapFixed_l1.entry mmapFixed_hints.blocks)
      [-64, -56, -48, -40, -32, -24] mmapFixed_hints.blocks mmapFixed_l1.blocks = true := by
  decide +kernel

private theorem mmapFixed_stack_split {sp : BitVec 64} {cap : Nat} (hle : 64 ≤ cap) :
    StackBelow sp cap ⊢
      (⌜64 ≤ sp.toNat⌝ ∗
       StackBelow (sp - 64#64) (cap - 64) ∗
       freeSlotsRes sp [-64, -56, -48, -40, -32, -24] ∗
       allocaRes [{ size := 16, align := 8 }] (fun _ => sp - 16#64)) := by
  refine Entails.trans (stackBelow_alloc (frame := 64) hle) ?_
  refine pure_sepConj_elim_left fun hsp64 => ?_
  refine pure_sepConj_intro_left hsp64 (sepConj_mono_right _ ?_)
  have hab16 : (sp - 16#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
  have h64 : ptsToUninit (sp - 64#64) 64 =
      (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
       ptsToUninit (sp + intToBv64 (-56)) 8 ∗
       ptsToUninit (sp + intToBv64 (-48)) 8 ∗
       ptsToUninit (sp + intToBv64 (-40)) 8 ∗
       ptsToUninit (sp + intToBv64 (-32)) 8 ∗
       ptsToUninit (sp + intToBv64 (-24)) 8 ∗
       ptsToUninit (sp - 16#64) 16) := by
    change ptsToUninit (sp - 64#64) (8 + (8 + (8 + (8 + (8 + (8 + 16)))))) = _
    rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    have a0 : sp - 64#64 = sp + intToBv64 (-64) := by simp only [intToBv64]; bv_omega
    have a1 : sp - 64#64 + 8#64 = sp + intToBv64 (-56) := by simp only [intToBv64]; bv_omega
    have a2 : sp - 64#64 + 8#64 + 8#64 = sp + intToBv64 (-48) := by simp only [intToBv64]; bv_omega
    have a3 : sp - 64#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-40) := by simp only [intToBv64]; bv_omega
    have a4 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-32) := by simp only [intToBv64]; bv_omega
    have a5 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-24) := by simp only [intToBv64]; bv_omega
    have a6 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp - 16#64 := by
      rw [a5]; simp only [intToBv64]; bv_omega
    rw [a6, a5, a4, a3, a2, a1, a0]
  rw [h64]
  simp only [freeSlotsRes, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
    (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
     ptsToUninit (sp + intToBv64 (-56)) 8 ∗
     ptsToUninit (sp + intToBv64 (-48)) 8 ∗
     ptsToUninit (sp + intToBv64 (-40)) 8 ∗
     ptsToUninit (sp + intToBv64 (-32)) 8 ∗
     ptsToUninit (sp + intToBv64 (-24)) 8 ∗
     ptsToUninit (sp - 16#64) 16) ⊢
    (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
     ptsToUninit (sp + intToBv64 (-56)) 8 ∗
     ptsToUninit (sp + intToBv64 (-48)) 8 ∗
     ptsToUninit (sp + intToBv64 (-40)) 8 ∗
     ptsToUninit (sp + intToBv64 (-32)) 8 ∗
     ptsToUninit (sp + intToBv64 (-24)) 8 ∗ emp) ∗
    (ptsToUninit (sp - 16#64) 16 ∗ emp)) ?_
  exact sepConj_mono_right _ (pure_sepConj_intro_left hab16 (Entails.refl _))

private theorem mmapFixed_stack_merge {sp : BitVec 64} {cap : Nat}
    (hle : 64 ≤ cap) (hsp64 : 64 ≤ sp.toNat) :
    (StackBelow (sp - 64#64) (cap - 64) ∗
     freeSlotsRes sp [-64, -56, -48, -40, -32, -24] ∗
     allocaRes [{ size := 16, align := 8 }] (fun _ => sp - 16#64)) ⊢
    StackBelow sp cap := by
  have h64 :
      (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
       ptsToUninit (sp + intToBv64 (-56)) 8 ∗
       ptsToUninit (sp + intToBv64 (-48)) 8 ∗
       ptsToUninit (sp + intToBv64 (-40)) 8 ∗
       ptsToUninit (sp + intToBv64 (-32)) 8 ∗
       ptsToUninit (sp + intToBv64 (-24)) 8 ∗
       ptsToUninit (sp - 16#64) 16) =
      ptsToUninit (sp - 64#64) 64 := by
    change _ = ptsToUninit (sp - 64#64) (8 + (8 + (8 + (8 + (8 + (8 + 16))))))
    rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    have a0 : sp - 64#64 = sp + intToBv64 (-64) := by simp only [intToBv64]; bv_omega
    have a1 : sp - 64#64 + 8#64 = sp + intToBv64 (-56) := by simp only [intToBv64]; bv_omega
    have a2 : sp - 64#64 + 8#64 + 8#64 = sp + intToBv64 (-48) := by simp only [intToBv64]; bv_omega
    have a3 : sp - 64#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-40) := by simp only [intToBv64]; bv_omega
    have a4 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-32) := by simp only [intToBv64]; bv_omega
    have a5 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp + intToBv64 (-24) := by simp only [intToBv64]; bv_omega
    have a6 : sp - 64#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 = sp - 16#64 := by
      rw [a5]; simp only [intToBv64]; bv_omega
    rw [a6, a5, a4, a3, a2, a1, a0]
  simp only [freeSlotsRes, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm :
    (StackBelow (sp - 64#64) (cap - 64) ∗
     (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
      ptsToUninit (sp + intToBv64 (-56)) 8 ∗
      ptsToUninit (sp + intToBv64 (-48)) 8 ∗
      ptsToUninit (sp + intToBv64 (-40)) 8 ∗
      ptsToUninit (sp + intToBv64 (-32)) 8 ∗
      ptsToUninit (sp + intToBv64 (-24)) 8 ∗ emp) ∗
     (⌜(sp - 16#64).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (sp - 16#64) 16 ∗ emp)) ⊢
    ⌜(sp - 16#64).toNat + 16 ≤ 2 ^ 64⌝ ∗
      (StackBelow (sp - 64#64) (cap - 64) ∗
       (ptsToUninit (sp + intToBv64 (-64)) 8 ∗
        ptsToUninit (sp + intToBv64 (-56)) 8 ∗
        ptsToUninit (sp + intToBv64 (-48)) 8 ∗
        ptsToUninit (sp + intToBv64 (-40)) 8 ∗
        ptsToUninit (sp + intToBv64 (-32)) 8 ∗
        ptsToUninit (sp + intToBv64 (-24)) 8 ∗
        ptsToUninit (sp - 16#64) 16))) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [h64, stackBelow_free_uninit hsp64]
  have hcap : cap - 64 + 64 = cap := by omega
  rw [hcap]
  exact Entails.refl _

private theorem removeSlot?_sound (sp : BitVec 64) (x : Int) :
    ∀ (xs ys : List Int), removeSlot? x xs = some ys →
      freeSlotsRes sp xs = (ptsToUninit (sp + intToBv64 x) 8 ∗ freeSlotsRes sp ys)
  | [], _, h => by cases h
  | y :: rest, ys, h => by
      dsimp only [removeSlot?] at h
      by_cases hxy : (y == x) = true
      · simp [hxy] at h
        subst h
        have heq : y = x := beq_iff_eq.mp hxy
        subst heq; rfl
      · have hxyF : (y == x) = false := Bool.eq_false_iff.mpr hxy
        simp only [hxyF, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : removeSlot? x rest with
        | none => rw [hr] at h; cases h
        | some rest' =>
            rw [hr] at h; injection h with hEq; subst hEq
            simp only [freeSlotsRes]
            rw [removeSlot?_sound sp x rest rest' hr]
            sep_perm

private theorem permSlots_sound_local (sp : BitVec 64) :
    ∀ {xs ys : List Int}, permSlots xs ys = true → freeSlotsRes sp xs = freeSlotsRes sp ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, ys, h => by
      simp only [permSlots] at h
      cases hr : removeSlot? x ys with
      | none => simp [hr] at h
      | some ys' =>
          simp only [hr] at h
          rw [removeSlot?_sound sp x ys ys' hr, freeSlotsRes, permSlots_sound_local sp h]

private theorem findArm64MemExtInsnSplitAux_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (ops1 ops2 : List Op) :
    ∀ (revPref rem : List Op),
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rem = some (st', ops1, ops2) →
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
      ops1 ++ ops2 = revPref.reverse ++ rem
  | revPref, [], h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hc : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | none => simp [hc] at h
      | some s1 =>
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hc, by simp⟩
  | revPref, op :: more, h => by
      simp only [findArm64MemExtInsnSplitAux] at h
      cases hc : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some s1 =>
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨hc, rfl⟩
      | none =>
          simp only [hc] at h
          have ⟨h1, h2⟩ := findArm64MemExtInsnSplitAux_sound cc localBaseOff? insn st st' ops1 ops2
            (op :: revPref) more h
          exact ⟨h1, by simpa [List.reverse_cons, List.append_assoc] using h2⟩

private theorem mcfgOfBase_getElem?_local (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (b : BlockId) :
    (mcfgOfBase base entry blocks).blocks[b]? =
      blocks[b]?.map fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] } := by
  simp [mcfgOfBase]

private theorem checkBranchTarget_shiftBase_local (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (entryLocs : BlockId → LocMap Arm64Loc)
    (blkSpOff : BlockId → Int) (blkSaved : BlockId → PreservedMap Arm64Loc)
    (blkRetState : BlockId → SavedLocState) (locMap : LocMap Arm64Loc)
    (st : Arm64StepState) (off expected : BitVec 64) (tgt : BlockId) (argVars : List VarId)
    (hExp : expected = base + off)
    (h : checkBranchTarget (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved
      blkRetState locMap st off tgt argVars = true) :
    checkBranchTarget (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved
      blkRetState locMap st expected tgt argVars = true := by
  subst hExp
  unfold checkBranchTarget at h ⊢
  rw [mcfgOfBase_getElem?_local] at h ⊢
  cases hb : blocks[tgt]? with
  | none => simp [hb] at h
  | some bh =>
      simp only [hb, Option.map_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
      have h0 : BitVec.ofNat 64 bh.off = off := by simpa using h.1.1.1.1
      rw [h0]

private theorem checkArm64Fallthrough_shiftBase_local (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (entryLocs : BlockId → LocMap Arm64Loc)
    (blkSpOff : BlockId → Int) (blkSaved : BlockId → PreservedMap Arm64Loc)
    (blkRetState : BlockId → SavedLocState) (off : BitVec 64)
    (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved
      blkRetState off st ops term = true) :
    checkArm64Fallthrough (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved
      blkRetState (base + off) st ops term = true := by
  cases term with
  | br tgt tArgs =>
      cases ops with
      | nil =>
          exact checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
            blkRetState st.locMap st off (base + off) tgt tArgs rfl h
      | cons _ _ => simp [checkArm64Fallthrough] at h
  | _ => simp [checkArm64Fallthrough] at h

private theorem checkArm64Term_shiftBase_local (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (cc : CallConv Arm64Loc)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (off : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Term cc (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved
      blkRetState off insn st ops term = true) :
    checkArm64Term cc (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved
      blkRetState (base + off) insn st ops term = true := by
  cases term with
  | unreachable =>
      cases ops with
      | nil => simp [checkArm64Term]
      | cons op more =>
          cases insn with
          | system isHalt imm =>
              cases isHalt with
              | true => simp [checkArm64Term] at h
              | false =>
                  by_cases himm : imm = 0#16
                  · subst himm; simpa [checkArm64Term] using h
                  · simp [checkArm64Term, himm] at h
          | _ => simp [checkArm64Term] at h
  | br tgt tArgs =>
      cases ops with
      | cons _ _ => simp [checkArm64Term] at h
      | nil =>
          cases insn with
          | b delta =>
              exact checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                blkRetState st.locMap st (off + delta) (base + off + delta) tgt tArgs (by bv_omega) h
          | _ => simp [checkArm64Term] at h
  | condBr cv tBlk tArgs eBlk eArgs =>
      cases insn with
      | bCond cond delta =>
          unfold checkArm64Term at h ⊢
          cases hChk : arm64CondOps cond st.locMap with
          | none => simp [hChk] at h
          | some p =>
              simp only [hChk, Bool.and_eq_true] at h ⊢
              exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + delta) (base + off + delta) tBlk tArgs (by bv_omega) h.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + 4#64) (base + off + 4#64) eBlk eArgs (by bv_omega) h.2⟩
      | tbz _ isNonZero rt bit delta =>
          unfold checkArm64Term at h ⊢
          cases hChk : arm64TbzOps isNonZero rt bit st.locMap with
          | none => simp [hChk] at h
          | some p =>
              simp only [hChk, Bool.and_eq_true] at h ⊢
              exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + delta) (base + off + delta) tBlk tArgs (by bv_omega) h.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + 4#64) (base + off + 4#64) eBlk eArgs (by bv_omega) h.2⟩
      | cbz w isNonZero rt delta =>
          unfold checkArm64Term at h ⊢
          cases hChk : arm64CbzOps w isNonZero rt st.locMap with
          | none => simp [hChk] at h
          | some p =>
              simp only [hChk, Bool.and_eq_true] at h ⊢
              exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + delta) (base + off + delta) tBlk tArgs (by bv_omega) h.1.2⟩,
                checkBranchTarget_shiftBase_local base entry blocks entryLocs blkSpOff blkSaved
                  blkRetState _ st (off + 4#64) (base + off + 4#64) eBlk eArgs (by bv_omega) h.2⟩
      | _ => simp [checkArm64Term] at h
  | ret retVars =>
      cases ops with
      | cons _ _ => simp [checkArm64Term] at h
      | nil =>
          cases insn with
          | ret rn =>
              cases rn with
              | gpr idx => simpa [checkArm64Term] using h
              | _ => simp [checkArm64Term] at h
          | _ => simp [checkArm64Term] at h
  | _ => simp [checkArm64Term] at h

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = □P := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = (∃ₛ x, Φ x) := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl
private theorem l0_readLoc : arm64L0Machine.readLoc = Arm64Loc.readLoc := rfl
private theorem l0_readSp : arm64L0Machine.readSp = fun s => s.sp := rfl
private theorem l0_readTls : arm64L0Machine.readTls = fun s => s.tpidrEl0 := rfl
private theorem l0_stateOwn : arm64L0Machine.stateOwn = arm64StateOwn := rfl
private theorem l0_lrLoc : arm64L0Machine.lrLoc? = some Arm64Loc.x30 := rfl
private theorem l0_spLoc : arm64L0Machine.spLoc = Arm64Loc.sp := rfl

private theorem arm64LocEq_sound_local {a b : Arm64Loc} (h : arm64LocEq a b = true) : a = b := by
  simp only [arm64LocEq, beq_iff_eq] at h
  exact arm64LocIdx_inj h

private theorem savedLocState_beq_sound_local {a b : SavedLocState}
    (h : SavedLocState.beq a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [SavedLocState.beq, Bool.and_eq_true, decide_eq_true_eq] at h <;>
    try exact False.elim (Bool.false_ne_true h)
  · rfl
  · rename_i o1 w1 o2 w2
    rcases h with ⟨ho, hw⟩; subst ho
    cases w1 <;> cases w2 <;> simp only [memWEq] at hw <;>
      try exact False.elim (Bool.false_ne_true hw)
    all_goals rfl

private theorem arm64SavedMapEq_sound_local :
    ∀ {m1 m2 : PreservedMap Arm64Loc}, arm64SavedMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | (l1, s1) :: xs, (l2, s2) :: ys, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      have hl := arm64LocEq_sound_local h.1.1
      have hs := savedLocState_beq_sound_local h.1.2
      have ht := arm64SavedMapEq_sound_local h.2
      subst hl; subst hs; subst ht; rfl
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h

private theorem arm64WpSyscall_frame_local (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4Arch.wpSyscall lm cfg onExit nr args (fun v => R ∗ k v) :=
  arm64WpSyscall_frame lm cfg onExit R nr args k

private theorem l1Ctx_dup_extract_local {ctx P : SepProp} [SepPersistent ctx] (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ P) := by
  haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) :=
    l1Ctx_pers arm64L0Machine .erased (effErased ∗ ctx)
  have h1 : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ P := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) h))
  have hM : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ arm64ModeCtx .erased := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_left _ _) effErased_to_channels))
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ ?_)
  refine Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono hM h1)

private theorem mmapFixed_fs_spAligned {sp0 : BitVec 64} {off : Int}
    (hSp0 : sp0.toNat % 16 = 0) (hOff : off % 16 = 0) :
    ((sp0 + intToBv64 off) &&& 0xf#64) == 0#64 := by
  simp only [beq_iff_eq]
  have h0 : (sp0 + intToBv64 off).toNat % 16 = 0 := by
    simp only [intToBv64, BitVec.toNat_add, BitVec.toNat_ofInt]
    have h264 : (2 ^ 64 : Nat) % 16 = 0 := rfl
    have hoff16 : (off % (2 ^ 64 : Int)).toNat % 16 = 0 := by omega
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h15 : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h0

local instance : DecidableEq Arm64Loc := arm64LocDecEq

private theorem arm64Lookup_eq_lookup (lm : LocMap Arm64Loc) (l : Arm64Loc) :
    arm64Lookup lm l = @LocMap.lookup Arm64Loc arm64LocDecEq lm l := by
  induction lm with
  | nil => rfl
  | cons hd tl ih =>
      unfold arm64Lookup LocMap.lookup
      by_cases h : hd.1 = l
      · subst h; simp
      · simp [h]

private theorem arm64Surviving_of_pres_nonV {l : Arm64Loc}
    (hl : l ∈ Arm64Loc.aapcs64Preserved)
    (hnotV : (match l with | .v _ => false | _ => true) = true) :
    arm64AtomCallSurvivingLoc l = true := by
  simp only [Arm64Loc.aapcs64Preserved, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | (simp at hnotV)

private theorem arm64MemAny_sound {xs : List Arm64Loc} {l : Arm64Loc}
    (h : (xs.any fun l' => arm64LocEq l' l) = true) : l ∈ xs := by
  rw [List.any_eq_true] at h
  rcases h with ⟨l', hmem, heq⟩
  rw [← arm64LocEq_sound_local heq]
  exact hmem

private theorem ptsToUninit_to_wpWritable_local (a : BitVec 64) (n : Nat) :
    ptsToUninit a n ⊢ wpWritable arm64V4Arch.logic a n :=
  sepOr_intro_left _ _

private theorem arm64Loc_readMachineRegs_ty (rb : MachineRegs) (l : Arm64Loc) :
    (Arm64Loc.readMachineRegs rb l).ty = l.ty := by
  cases l <;> rfl

private def MmapFixedFsCompat (rb0 : MachineRegs) (fs : FrameState Arm64Loc) : Prop :=
  fs.entrySp = rb0.sp ∧
  fs.retAddr = rb0.x30 ∧
  fs.ab = (fun _ => rb0.sp - 16#64) ∧
  (∀ l ∈ Arm64Loc.aapcs64Preserved,
    match l with
    | .v _ => (fs.savedPreserved l).as128.truncate 64 = (Arm64Loc.readMachineRegs rb0 l).as128.truncate 64
    | _ => fs.savedPreserved l = Arm64Loc.readMachineRegs rb0 l) ∧
  (∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty)

private theorem mmapFixed_calleeSaved_of_compat {rb0 rb1 : MachineRegs} {fs : FrameState Arm64Loc}
    (hCompat : MmapFixedFsCompat rb0 fs)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved,
      Arm64Loc.readMachineRegs rb1 l = fs.savedPreserved l)
    (hSp : rb1.sp = rb0.sp) : CalleeSavedPreserved rb0 rb1 := by
  have hx : ∀ i (hi : i < 31), Arm64Loc.x ⟨i, hi⟩ ∈ Arm64Loc.aapcs64Preserved →
      Arm64Loc.readMachineRegs rb1 (.x ⟨i, hi⟩) = Arm64Loc.readMachineRegs rb0 (.x ⟨i, hi⟩) := by
    intro i hi hm; rw [hPres _ hm]; exact hCompat.2.2.2.1 _ hm
  have hv : ∀ i (hi : i < 32), Arm64Loc.v ⟨i, hi⟩ ∈ Arm64Loc.aapcs64Preserved →
      (Arm64Loc.readMachineRegs rb1 (.v ⟨i, hi⟩)).as128.truncate 64 =
      (Arm64Loc.readMachineRegs rb0 (.v ⟨i, hi⟩)).as128.truncate 64 := by
    intro i hi hm; rw [hPres _ hm]; exact hCompat.2.2.2.1 _ hm
  have hx19 := hx 19 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx20 := hx 20 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx21 := hx 21 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx22 := hx 22 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx23 := hx 23 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx24 := hx 24 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx25 := hx 25 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx26 := hx 26 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx27 := hx 27 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx28 := hx 28 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hx29 := hx 29 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv8 := hv 8 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv9 := hv 9 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv10 := hv 10 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv11 := hv 11 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv12 := hv 12 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv13 := hv 13 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv14 := hv 14 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  have hv15 := hv 15 (by omega) (by simp [Arm64Loc.aapcs64Preserved])
  simp only [Arm64Loc.readMachineRegs, Val.int.injEq, Val.as128, heq_eq_eq, true_and] at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15
  constructor
  · exact hx19
  · exact hx20
  · exact hx21
  · exact hx22
  · exact hx23
  · exact hx24
  · exact hx25
  · exact hx26
  · exact hx27
  · exact hx28
  · exact hx29
  · exact hSp
  · exact hv8
  · exact hv9
  · exact hv10
  · exact hv11
  · exact hv12
  · exact hv13
  · exact hv14
  · exact hv15

private theorem mmapFixed_calleeSaved_trans {rb0 rb1 rb2 : MachineRegs}
    (h1 : CalleeSavedPreserved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    CalleeSavedPreserved rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all

private theorem mmapFixed_calleeSaved_readGpr {rb1 rb2 : MachineRegs}
    (hPres : CalleeSavedPreserved rb1 rb2) {l : Arm64Loc}
    (hl : l ∈ Arm64Loc.aapcs64Preserved) (hnotV : (match l with | .v _ => false | _ => true) = true) :
    Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  simp only [Arm64Loc.aapcs64Preserved, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x19_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x20_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x21_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x22_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x23_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x24_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x25_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x26_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x27_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x28_eq]
  · simp [Arm64Loc.readMachineRegs, MachineRegs.readGpr, hPres.x29_eq]
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp at hnotV
  · simp [Arm64Loc.readMachineRegs, hPres.sp_eq]

private theorem mmapFixed_preservedMap_transport
    (fs : FrameState Arm64Loc) (rb0 rb2 : MachineRegs) (s : _root_.Arm64.State)
    (_hCompat : MmapFixedFsCompat rb0 fs)
    (_hPres2 : CalleeSavedPreserved { MachineRegs.ofState s with x30 := rb2.x30 } rb2)
    (hPres2_base : CalleeSavedPreserved (MachineRegs.ofState s) rb2) :
    let fs2 : FrameState Arm64Loc :=
      { fs with savedPreserved := fun l =>
          match l with | .v _ => Arm64Loc.readMachineRegs rb2 l | _ => fs.savedPreserved l }
    let s2 := arm64ApplyRegs rb2 s
    ∀ (m : PreservedMap Arm64Loc),
      (m.all fun p => match p with | (.v _, .spilled _ _) => false | _ => true) = true →
      (∀ l st, (l, st) ∈ m → l ∈ Arm64Loc.aapcs64Preserved) →
      PreservedMap.interp arm64L0Machine (fs.withSpOffset fs.spOffset) m s ⊢
        (⌜∀ l, (l, .inReg) ∈ m → Arm64Loc.readLoc s l = fs.savedPreserved l⌝ ∗
         PreservedMap.interp arm64L0Machine (fs2.withSpOffset fs.spOffset) m s2) := by
  intro fs2 s2 m hNoVSpill hAllPres
  induction m with
  | nil =>
      simp only [PreservedMap.interp]
      exact pure_sepConj_intro_left (fun _ h => nomatch h) (Entails.refl _)
  | cons hd tl ih =>
      rcases hd with ⟨l, st⟩
      simp only [List.all_cons, Bool.and_eq_true] at hNoVSpill
      have hLmem : l ∈ Arm64Loc.aapcs64Preserved := hAllPres l st (List.Mem.head _)
      have ih' := ih hNoVSpill.2 (fun l' st' hm => hAllPres l' st' (List.Mem.tail _ hm))
      simp only [PreservedMap.interp, v4_sepConj]
      refine Entails.trans (sepConj_mono_right _ ih') ?_
      cases st with
      | inReg =>
          simp only [PreservedMap.entryRes, l0_readLoc, v4_pure]
          have hSwap : ∀ A B C : SepProp, (A ∗ (B ∗ C)) ⊢ (A ∗ B ∗ C) := fun _ _ _ => by sep_perm
          refine Entails.trans (hSwap _ _ _) ?_
          refine pure_sepConj_elim_left fun hReadS => pure_sepConj_elim_left fun hTl => ?_
          refine pure_sepConj_intro_left (fun l' hm => by
            cases hm with
            | head => exact hReadS
            | tail _ h' => exact hTl l' h') ?_
          refine pure_sepConj_intro_left ?_ (Entails.refl _)
          cases l with
          | v idx =>
              simp [s2, fs2, FrameState.withSpOffset, arm64ApplyRegs_readLoc]
          | _ =>
              have hEq := mmapFixed_calleeSaved_readGpr hPres2_base hLmem rfl
              simp only [s2, fs2, arm64ApplyRegs_readLoc, hEq, Arm64Loc.readMachineRegs_ofState]
              exact hReadS
      | spilled off w =>
          cases l with
          | v idx => simp at hNoVSpill
          | _ =>
              have hSwap : ∀ A B C : SepProp, (A ∗ (B ∗ C)) ⊢ (B ∗ (A ∗ C)) := fun _ _ _ => by sep_perm
              refine Entails.trans (hSwap _ _ _) ?_
              refine pure_sepConj_elim_left fun hTl => ?_
              refine pure_sepConj_intro_left (fun l' hm => by
                cases hm with
                | tail _ h' => exact hTl l' h') ?_
              refine sepConj_mono_left _ ?_
              simp only [PreservedMap.entryRes, FrameState.withSpOffset, fs2]
              exact Entails.refl _

private theorem mmapFixed_calleeSaved_of_x30_update {rb1 rb2 : MachineRegs} {x : BitVec 64}
    (h : CalleeSavedPreserved { rb1 with x30 := x } rb2) : CalleeSavedPreserved rb1 rb2 := by
  cases h; constructor <;> assumption

private theorem wpAtEff_of_reaches_erased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (h : Reaches onExit pc P Q) :
    (effErased ∗ P) ⊢ WpAtEff (fun out _ => onExit out) pc Q :=
  wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp h)

private theorem reaches_of_wpAtEff_erased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : (effErased ∗ P) ⊢ WpAtEff (fun out _ => onExit out) pc post) :
    Reaches onExit pc P post :=
  reaches_iff_reachesEff_erased.mpr (reachesEff_of_wpAtEff h)

private theorem wpAtEff_frame_l {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {Q : BitVec 64 → SepProp} (R : SepProp) (h : P ⊢ WpAtEff onExit pc Q) :
    (P ∗ R) ⊢ WpAtEff onExit pc (fun pc' => Q pc' ∗ R) :=
  Entails.trans (sepConj_mono_left R h) (wpAtEff_frame R)

private theorem wpAtEff_frame_at {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 : BitVec 64}
    {P mid : SepProp} (R : SepProp)
    (h : P ⊢ WpAtEff onExit pc (fun pc' => ⌜pc' = pc1⌝ ∗ mid)) :
    (P ∗ R) ⊢ WpAtEff onExit pc (fun pc' => ⌜pc' = pc1⌝ ∗ (mid ∗ R)) :=
  Entails.trans (wpAtEff_frame_l R h) (wpAtEff_mono fun _ => by sep_perm)

private theorem wpAtEff_bind_at {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 : BitVec 64}
    {P mid : SepProp} {Q : BitVec 64 → SepProp}
    (h1 : P ⊢ WpAtEff onExit pc (fun pc' => ⌜pc' = pc1⌝ ∗ mid))
    (h2 : mid ⊢ WpAtEff onExit pc1 Q) :
    P ⊢ WpAtEff onExit pc Q := by
  refine Entails.trans (Entails.of_eq (sepConj_emp P).symm) ?_
  refine Entails.trans (sepConj_mono h1 (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (Entails.of_eq (emp_sepConj _)) ?_
  exact pure_sepConj_elim_left fun hEq => by subst hEq; exact h2

private theorem wpAtEff_bupd_post {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} :
    WpAtEff onExit pc (fun pc' => |==> Q pc') ⊢ WpAtEff onExit pc Q := by
  unfold WpAtEff
  refine sepImp_intro ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) (sepImp_mp _ _)
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) ?_
  exact ExecAtEff.bupd

private theorem checkMmapFixedBlockInsns_sound
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {rb0 : MachineRegs} {cap : Nat} {blkId : BlockId} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : 64 ≤ cap) (hSp64 : 64 ≤ rb0.sp.toNat)
    (hCode : ctx ⊢ CodeAtomLoaded mmapMaskAtom (mmapFixedMaskPl pl))
    (hVen : ctx ⊢ AtomVeneersLoaded mmapMaskAtom (mmapFixedMaskPl pl))
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hVmWait : ∀ spec, envCtx.calls 0 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__vm_wait") (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hSyscallRet : ∀ spec, envCtx.calls 1 3 spec →
      ∃ specRaw : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢
          |==> (allocaRes [{ size := 16, align := 8 }] (fun _ => rb0.sp - 16#64) ∗ specRaw.pre args)) ∧
        (∀ args rets, specRaw.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
          (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw)))
    (hSvcCalls : ∀ (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ mmapFixed_hints.svcCalls → desc.exiting = false →
      envCtx.calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb)) [.int .w64 r]))
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      pc' = rb0.x30 → CalleeSavedPreserved rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc6_1 rb2) ∗ tpidrOwn .discarded tp) ⊢ cont pc')
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (fs : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term → mmapFixed_hints.blocks[tgt]? = some bh →
      MmapFixedFsCompat rb0 fs →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        StackBelow (rb0.sp - 64#64) (cap - 64) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr mmapAtom.id + BitVec.ofNat 64 bh.off) cont) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      curOff % 4 = 0 → curOff + 4 * count ≤ mmapMaskAtom.bytes.length →
      MmapFixedFsCompat rb0 fs →
      checkMmapFixedBlockInsns mmapMaskAtom muslCcTable cc6_1 mmapFixed_hints
        (mcfgOfBase 0#64 mmapFixed_l1.entry mmapFixed_hints.blocks)
        [-64, -56, -48, -40, -32, -24] term count curOff st freeSlots remOps = true →
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        StackBelow (rb0.sp - 64#64) (cap - 64) ∗
        freeSlotsRes rb0.sp freeSlots ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' =>
            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr mmapAtom.id + BitVec.ofNat 64 curOff) cont := by
  let base := pl.atomAddr mmapAtom.id
  let plM := mmapFixedMaskPl pl
  have hBaseEq : plM.atomAddr mmapMaskAtom.id = base := rfl
  let mcfg0 := mcfgOfBase 0#64 mmapFixed_l1.entry mmapFixed_hints.blocks
  let mcfg := mcfgOfBase base mmapFixed_l1.entry mmapFixed_hints.blocks
  let initFreeSlots : List Int := [-64, -56, -48, -40, -32, -24]
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (mmapFixed_hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (mmapFixed_hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (mmapFixed_hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (mmapFixed_hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  have hAlignAtom : Nat.max mmapMaskAtom.align 4 % 4 = 0 := by decide
  intro count
  induction count with
  | zero =>
      intro curOff st freeSlots remOps fs env tr s _ _ hCompat hChk
      simp only [checkMmapFixedBlockInsns, Bool.and_eq_true] at hChk
      rcases hChk with ⟨hFall0, hTermFs⟩
      have hFall := checkArm64Fallthrough_shiftBase_local base mmapFixed_l1.entry
        mmapFixed_hints.blocks entryLocs blkSpOff blkSaved blkRetState
        (BitVec.ofNat 64 curOff) st remOps term hFall0
      let R := StackBelow (rb0.sp - 64#64) (cap - 64) ∗ freeSlotsRes rb0.sp freeSlots
      have hFrameWp :
          (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId
                (fun b vs => R ∗ jump b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
                term env') :=
        Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
          (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
            arm64WpSyscall_frame_local .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
          R remOps env _)
          (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
            remOps env (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R term env'))
      have hSim := checkArm64Fallthrough_sound .erased (effErased ∗ ctx) cc6_1 mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
        st remOps term hFall envCtx { tlsBase := tp } fs
        (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
        (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
        (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
          rw [mcfgOfBase_getElem?_local, Option.map_eq_some_iff] at hMb
          rcases hMb with ⟨bh, hBh, rfl⟩
          have hPerm0 : permSlots freeSlots bh.freeSlots = true := by
            cases term with
            | br t _ =>
                simp only [termTargets, List.mem_singleton] at hMem
                subst hMem
                simpa [checkMuslTermFreeSlots, hBh] using hTermFs
            | condBr _ t _ e _ =>
                simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
                simp only [checkMuslTermFreeSlots] at hTermFs
                rcases hMem with rfl | rfl
                · rw [hBh] at hTermFs
                  cases he : mmapFixed_hints.blocks[e]? with
                  | none => simp [he] at hTermFs
                  | some bhe => simp [he] at hTermFs; exact hTermFs.1
                · rw [hBh] at hTermFs
                  cases ht : mmapFixed_hints.blocks[t]? with
                  | none => simp [ht] at hTermFs
                  | some bht => simp [ht] at hTermFs; exact hTermFs.2
            | switch _ _ _ => simp [checkMuslTermFreeSlots] at hTermFs
            | _ => simp [termTargets] at hMem
          have hPerm := permSlots_sound_local rb0.sp hPerm0
          simp only [entryLocs, blkSpOff, blkSaved, blkRetState, hBh, Option.map_some, Option.getD_some]
          refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat)
          dsimp only [R]; rw [hPerm]; sep_perm)
      simp only [arm64L0Machine_wpAtEff_eq] at hSim
      refine Entails.trans ?_ hSim
      refine Entails.trans (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' =>
              wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
        (by dsimp only [R]; sep_perm)
        (sepConj_mono_right _ (sepConj_mono_right _ hFrameWp))
  | succ n ih =>
      intro curOff st freeSlots remOps fs env tr s hOffAl hOffBnd hCompat hChk
      have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := by
        bv_omega
      unfold checkMmapFixedBlockInsns at hChk
      cases hRel : relocSiteAt mmapMaskAtom.relocs curOff with
      | some r =>
          simp only [hRel] at hChk
          by_cases hJmp : (r.kind == .jump26) = true
          · -- Tail jump26 (`+0x78: b __syscall_ret`)
            simp only [hJmp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
            rcases hChk with ⟨⟨hn0, hTailChk⟩, hTermFs⟩
            subst hn0
            cases remOps with
            | cons _ _ => simp [checkMmapFixedTailJump26] at hTailChk
            | nil =>
                cases term with
                | tailCall sym ccId argVars =>
                    have hPerm := permSlots_sound_local rb0.sp (by simpa [checkMuslTermFreeSlots] using hTermFs)
                    simp only [checkMmapFixedTailJump26, hRel] at hTailChk
                    cases hFind : mmapFixed_hints.callees.find? (fun c =>
                        (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) &&
                        (c.addend == r.addend)) with
                    | none => simp [hFind] at hTailChk
                    | some desc =>
                        simp only [hFind] at hTailChk
                        cases hCc : muslCcTable.lookup ccId with
                        | none => simp [hCc] at hTailChk
                        | some calleeCc =>
                            simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                              Bool.not_eq_true'] at hTailChk
                            rcases hTailChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffR⟩, hw0⟩, hNoSlot⟩, hNoSlotC⟩,
                              _⟩, hSp0⟩, _⟩, _⟩, hRetInReg⟩, hSavedAll⟩, _⟩, hArgsChk⟩
                            have hDescMem := List.mem_of_find?_eq_some hFind
                            have hFindP := List.find?_some hFind
                            simp only [Bool.and_eq_true, beq_iff_eq] at hFindP
                            rcases hFindP with ⟨⟨⟨hSymEq, hCcEq⟩, hTgtEq⟩, hAddEq⟩
                            let retDesc : Arm64AtomCalleeDesc :=
                              { sym := 1, target := .sym "__syscall_ret" false, addend := 0,
                                ccId := 3, stackNeed := 32, flavor := .sysv }
                            have hIsRet : desc = retDesc := by
                              simp only [mmapFixed_hints, List.mem_cons, List.not_mem_nil, or_false] at hDescMem
                              rcases hDescMem with rfl | rfl
                              · have ⟨_, hcases⟩ := mmapMaskAtom_relocs_props r (relocSiteAt_some hRel).1
                                rcases hcases with ⟨_, _, ht⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;>
                                  simp_all
                              · rfl
                            subst hIsRet
                            have hSym1 : sym = 1 := hSymEq.symm
                            have hCc3 : ccId = 3 := hCcEq.symm
                            have hTgtRet : r.target = .sym "__syscall_ret" false := hTgtEq.symm
                            have hAdd0 : r.addend = 0 := hAddEq.symm
                            have hCcVal : calleeCc = cc1_1 := by
                              rw [hCc3] at hCc; injection hCc with he; exact he.symm
                            subst hSym1; subst hCc3; subst hCcVal
                            have hCurOff : curOff = 0x78 := by
                              have ⟨_, hcases⟩ := mmapMaskAtom_relocs_props r (relocSiteAt_some hRel).1
                              rcases hcases with ⟨ho, _, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩
                              · exact hOffR.symm.trans ho
                              · simp [hk] at hKind
                              · simp [hk] at hKind
                              · simp [hk] at hKind
                            subst hCurOff
                            have hStand : isStandaloneRelocOffset mmapMaskAtom 0x78 = true := by decide
                            -- Unpack `wpOps [] ... (.tailCall 1 3 argVars)`
                            simp only [wpOps, wpTerm, v4_hasCall, v4_sepExistsT, v4_sepConj,
                              v4_pure, v4_sepForallT, v4_sepImp]
                            rw [sepExists_sepConj_right, sepExists_sepConj_right,
                              sepExists_sepConj_right, sepExists_sepConj_right]
                            refine sepExists_elim fun spec => ?_
                            have hPull : ∀ A B C D E F : SepProp,
                                (A ∗ B ∗ C ∗ D ∗ (E ∗ F)) ⊢ (E ∗ A ∗ B ∗ C ∗ D ∗ F) :=
                              fun _ _ _ _ _ _ => by sep_perm
                            refine Entails.trans (hPull _ _ _ _ _ _) ?_
                            refine pure_sepConj_elim_left fun hCall1 => ?_
                            obtain ⟨specRaw, hPreRaw, hPostRaw, hFnRaw⟩ := hSyscallRet spec hCall1
                            have hFnDest : ctx ⊢ FnSpecAt onExit
                                (plM.callTargetAddend mmapMaskAtom.id 0x78 r.target r.addend)
                                (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) := by
                              have hRes : plM.resolveTarget r.target r.addend = pl.symAddr "__syscall_ret" := by
                                simp [LinkPlacement.resolveTarget, hTgtRet, hAdd0, plM, mmapFixedMaskPl]
                              have hMemR := (relocSiteAt_some hRel).1
                              have hStepV := atomVeneersLoaded_callTargetAddend (onExit := onExit)
                                (atom := mmapMaskAtom) (pl := plM) (r := r)
                                (spec := V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw)
                                hMemR (Or.inr hKind)
                              rw [hRes, hOffR] at hStepV
                              have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
                              exact Entails.trans hDup (Entails.trans (sepConj_mono hVen hFnRaw) hStepV)
                            have hCtxEx :
                                l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                                  (effErased ∗ arm64ModeCtx .erased ∗
                                    CodeAtomLoaded mmapMaskAtom plM ∗
                                    FnSpecAt onExit (plM.callTargetAddend mmapMaskAtom.id 0x78 r.target r.addend)
                                      (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw)) := by
                              haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) := by
                                dsimp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
                                infer_instance
                              have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
                                simp only [l1Ctx, v4_sepConj, v4_pers]
                                exact Entails.trans (sepConj_elim_left _ _)
                                  (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
                              have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
                                simp only [l1Ctx, v4_sepConj, v4_pers]
                                exact Entails.trans (sepConj_elim_left _ _)
                                  (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
                              refine Entails.trans (Entails.of_eq (pers_dup _))
                                (sepConj_mono hEff ?_)
                              refine Entails.trans (Entails.of_eq (pers_dup _))
                                (sepConj_mono (Entails.trans hEff effErased_to_channels) ?_)
                              refine Entails.trans (Entails.of_eq (pers_dup _))
                                (sepConj_mono (Entails.trans hCtx' hCode) (Entails.trans hCtx' hFnDest))
                            refine Entails.trans (sepConj_mono_left _ hCtxEx) ?_
                            refine Entails.trans (Q := CodeAtomLoaded mmapMaskAtom plM ∗ _)
                              (by sep_perm) ?_
                            refine Entails.trans (sepConj_mono_left _
                              (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
                            rw [sepExists_sepConj_left]; refine sepExists_elim fun wElf => ?_
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
                            have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
                            have hNotUndef : plM.isUndefWeakTarget r.target = false := by
                              simp [LinkPlacement.isUndefWeakTarget, hTgtRet]
                            simp only [singleRelocRealizesWord, hKind, hNotUndef,
                              Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                              branchInRangeBV_iff, beq_iff_eq] at hSingleComp
                            rcases hSingleComp with ⟨hRange, hWElfEq⟩
                            let pc := base + 0x78#64
                            let dest := plM.callTargetAddend mmapMaskAtom.id 0x78 r.target r.addend
                            have hDecB : _root_.Arm64.decode wElf = some (.b (dest - pc)) := by
                              rw [hWElfEq]; exact decode_branchWord_b hw0 hRange
                            have hDecodedB : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.b (dest - pc)) := by
                              unfold arm64DecodedAt
                              refine Entails.trans ?_ (sepExists_intro _ wElf)
                              exact pure_sepConj_intro_left ⟨hPcAl, hDecB, fun h => by cases h⟩ Entails.rfl
                            have hRetEq := savedLocState_beq_sound_local hRetInReg
                            have hSavEq := arm64SavedMapEq_sound_local hSavedAll
                            rw [hRetEq, hSavEq]
                            simp only [L1StepRel, retAddrRes, l0_readLoc, l0_readSp, l0_readTls,
                              l0_stateOwn, l0_lrLoc, v4_tlsBase, arm64L0Machine_leakRes_erased,
                              v4_sepConj, v4_pure, hNoSlot, Bool.false_eq_true, ↓reduceIte]
                            have hToPres := PreservedMap.to_preservedMatch arm64L0Machine cc6_1
                              (fs.withSpOffset st.spOffset) s
                            simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
                            rw [hPerm]
                            refine Entails.trans
                              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
                                 (PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset)
                                    (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc6_1) s ∗
                                  (spec.pre (envGetList env argVars) ∗
                                   (codeAt pc (leBytes32 wElf) ∗
                                    effErased ∗ arm64ModeCtx .erased ∗
                                    FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                                    arm64StateOwn s ∗
                                    StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                    freeSlotsRes rb0.sp initFreeSlots ∗
                                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))))))
                              (by dsimp only [pc, dest, hBaseEq]; sep_perm)
                              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                                pure_sepConj_elim_left fun hLrEq =>
                                  Entails.trans (sepConj_mono_left _ hToPres)
                                    (pure_sepConj_elim_left fun hPresS => ?_))
                            refine Entails.trans (sepConj_mono_left _ (hPreRaw (envGetList env argVars))) ?_
                            refine Entails.trans (bupd_frame_r _ _) ?_
                            rw [← arm64L0Machine_wpAtEff_eq]
                            refine arm64L0Machine.wpAtEff_bupd_left (Entails.refl _) ?_
                            rw [arm64L0Machine_wpAtEff_eq]
                            refine Entails.trans
                              (Q := (StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                     freeSlotsRes rb0.sp initFreeSlots ∗
                                     allocaRes [{ size := 16, align := 8 }] (fun _ => rb0.sp - 16#64)) ∗
                                (codeAt pc (leBytes32 wElf) ∗
                                 effErased ∗ arm64ModeCtx .erased ∗
                                 FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                                 arm64StateOwn s ∗
                                 specRaw.pre (envGetList env argVars) ∗
                                 (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
                              (by sep_perm) ?_
                            refine Entails.trans (sepConj_mono_left _ (mmapFixed_stack_merge hCap hSp64)) ?_
                            let rb1 := MachineRegs.ofState s
                            have hSp1 : rb1.sp = rb0.sp := by
                              have h1 : rb1.sp = s.sp := rfl
                              rw [h1, hSpEq]
                              simp only [FrameState.withSpOffset, FrameState.currentSp, hSp0, hCompat.1, intToBv64]
                              bv_omega
                            have hX30_1 : rb1.x30 = rb0.x30 := by
                              have h1 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
                                rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
                              rw [h1] at hLrEq
                              injection hLrEq with _ hV
                              exact hV.trans hCompat.2.1
                            have hPres01 : CalleeSavedPreserved rb0 rb1 := by
                              refine mmapFixed_calleeSaved_of_compat hCompat (fun l hl => ?_) hSp1
                              by_cases hsp : l = .sp
                              · subst hsp
                                rw [Arm64Loc.readMachineRegs_ofState]
                                simp only [Arm64Loc.readLoc]
                                have hSpS : s.sp = rb0.sp := hSp1
                                have hFsSp : fs.savedPreserved .sp = .int .w64 rb0.sp := by
                                  have h0 := hCompat.2.2.2.1 .sp (by simp [Arm64Loc.aapcs64Preserved])
                                  simpa [Arm64Loc.readMachineRegs] using h0
                                rw [hSpS, hFsSp]
                              · rw [Arm64Loc.readMachineRegs_ofState]
                                exact hPresS l hl hsp
                            have hArgsEq : ((CallSig.c 1 1 32 .sysv).readArgs rb1).map abiValToValExact =
                                envGetList env argVars := by
                              have hCc1Arg : cc1_1.argLocs = [.x 0] := rfl
                              rw [hCc1Arg] at hArgsChk
                              cases argVars with
                              | nil => simp [checkLocsVars] at hArgsChk
                              | cons v vs =>
                                  cases vs with
                                  | cons _ _ => simp [checkLocsVars] at hArgsChk
                                  | nil =>
                                      simp only [checkLocsVars, Bool.and_true, beq_iff_eq] at hArgsChk
                                      have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .x0 = some v := by
                                        rw [← arm64Lookup_eq_lookup]; exact hArgsChk
                                      have hEv := hMatch .x0 v hLu
                                      have hRead0 :
                                          ((CallSig.c 1 1 32 .sysv).readArgs rb1).map
                                            abiValToValExact = [.int .w64 rb1.x0] := rfl
                                      rw [hRead0]
                                      simp only [envGetList, List.map]
                                      have hr0 : Arm64Loc.readLoc s .x0 = .int .w64 rb1.x0 := by
                                        rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
                                      rw [← hEv, hr0]
                            have hEvalB : evalPureInstr? pc (.b (dest - pc)) rb1 = some (dest, rb1) := by
                              have hPcAdd : pc + (dest - pc) = dest := by bv_omega
                              change some (pc + (dest - pc), rb1) = some (dest, rb1)
                              rw [hPcAdd]
                            have hStepB0 := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
                              (pc := pc) (nextPc := dest) (insn := .b (dest - pc)) (s := s)
                              (rb' := rb1) (tr := tr) hEvalB rfl
                              (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                            have hStepB :
                                (arm64ModeCtx .erased ∗ emp ∗ arm64DecodedAt pc (.b (dest - pc)) ∗
                                  arm64StateOwn s) ⊢
                                WpAtEff (fun out _ => onExit out) pc (fun pc' =>
                                  ⌜pc' = dest⌝ ∗ arm64StateOwn (arm64ApplyRegs rb1 s)) := by
                              change _ ⊢ WpAtEff _ _ _
                              simp only [L0Machine.wpAtEffAt, arm64L0Machine_ditCtx_erased,
                                arm64L0Machine_leakRes_erased, arm64L0Machine_wpAtEff_eq,
                                v4_sepConj, v4_pure] at hStepB0
                              exact Entails.trans (by sep_perm)
                                (Entails.trans hStepB0 (wpAtEff_mono fun _ => by sep_perm))
                            have hCallWp :
                                (effErased ∗
                                  FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                                  regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
                                  specRaw.pre (envGetList env argVars)) ⊢
                                WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                                  ⌜pc' = rb0.x30⌝ ∗
                                  ∃ₛ rb2, ⌜CalleeSavedPreserved rb1 rb2⌝ ∗
                                    regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
                                    specRaw.post (envGetList env argVars) (readCallConvRets cc6_1 rb2)) := by
                              have hAbi := abiCallOk_of_fnSpecAt (onExit := onExit) (entry := dest)
                                (ctx := FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw))
                                (spec := V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw)
                                (Entails.refl _)
                              have hInst := hAbi rb1 cap (by rw [hSp1]; exact hSp0Al)
                                (by dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, CallSig.c]; omega)
                              rw [hSp1, hX30_1] at hInst
                              have hInstW := wpAtEff_of_reaches_erased hInst
                              refine Entails.trans (Q := effErased ∗
                                  (FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                                    regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
                                    (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw).toAbiSpec.pre rb1))
                                ?_ (Entails.trans hInstW (wpAtEff_mono fun pc' => ?_))
                              · dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec]; rw [hArgsEq]; sep_perm
                              · refine sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)
                                refine Entails.trans ?_ (sepExists_intro _ rb2)
                                refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                                dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec]
                                rw [hArgsEq]
                                have hRets : ((CallSig.c 1 1 32 .sysv).readRets rb2).map abiValToValExact =
                                    readCallConvRets cc6_1 rb2 := rfl
                                rw [hRets]; exact Entails.refl _
                            let FrameB :=
                              effErased ∗
                              FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                              StackBelow rb0.sp cap ∗
                              specRaw.pre (envGetList env argVars) ∗
                              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
                            refine wpAtEff_bind_at (pc1 := dest)
                              (mid := arm64StateOwn (arm64ApplyRegs rb1 s) ∗ FrameB) ?_ ?_
                            · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDecodedB)) ?_
                              refine Entails.trans (Q := (arm64ModeCtx .erased ∗ emp ∗
                                  arm64DecodedAt pc (.b (dest - pc)) ∗ arm64StateOwn s) ∗ FrameB)
                                (by dsimp only [FrameB]; sep_perm) ?_
                              exact wpAtEff_frame_at FrameB hStepB
                            · have hSt1 : arm64StateOwn (arm64ApplyRegs rb1 s) =
                                  (regsOwn rb1 ∗ tpidrOwn .discarded tp) := by
                                simp [arm64StateOwn, rb1, hTlsEq]
                              rw [hSt1]
                              let FrameCall :=
                                tpidrOwn .discarded tp ∗
                                (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
                              refine Entails.trans (Q := (effErased ∗
                                  FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw) ∗
                                  regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
                                  specRaw.pre (envGetList env argVars)) ∗ FrameCall)
                                (by dsimp only [FrameB, FrameCall]; sep_perm) ?_
                              refine Entails.trans (wpAtEff_frame_l FrameCall hCallWp)
                                (wpAtEff_mono fun pc' => ?_)
                              have hSwapA : ∀ A B C : SepProp, ((A ∗ B) ∗ C) ⊢ (A ∗ (B ∗ C)) :=
                                fun _ _ _ => by sep_perm
                              refine Entails.trans (hSwapA _ _ _) ?_
                              refine pure_sepConj_elim_left fun hPc' => ?_
                              rw [sepExists_sepConj_left]
                              refine sepExists_elim fun rb2 => ?_
                              rw [sepConj_assoc]
                              refine pure_sepConj_elim_left fun hPres12 => ?_
                              refine Entails.trans ?_ (hTailPost pc' rb2 hPc'
                                (mmapFixed_calleeSaved_trans hPres01 hPres12))
                              refine Entails.trans (Q :=
                                (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗ tpidrOwn .discarded tp) ∗
                                (specRaw.post (envGetList env argVars) (readCallConvRets cc6_1 rb2) ∗
                                 (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
                                (by dsimp only [FrameCall]; sep_perm) ?_
                              refine Entails.trans (sepConj_mono_right _
                                (sepConj_mono_left _ (hPostRaw _ _))) ?_
                              refine Entails.trans (sepConj_mono_right _
                                (Entails.trans (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc6_1 rb2)))
                                  (sepImp_mp_symm _ _))) (by sep_perm)
                | _ => simp [checkMmapFixedTailJump26] at hTailChk
          · -- Direct `.call26` (`+0xac: bl __vm_wait`)
            have hJmpF : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hJmp
            simp only [hJmpF, Bool.false_eq_true, ↓reduceIte] at hChk
            cases remOps with
            | nil => simp at hChk
            | cons op opsRest =>
                cases hCallChk : checkArm64AtomCall26 mmapMaskAtom muslCcTable cc6_1
                    mmapFixed_hints.toArm64Hints curOff st op with
                | none => simp [hCallChk] at hChk
                | some st' =>
                    simp only [hCallChk, Bool.and_eq_true] at hChk
                    rcases hChk with ⟨⟨⟨hSavAll, hVInReg⟩, hLocNoV⟩, hChk⟩
                    cases op with
                    | call sym ccId argVars =>
                        simp only [checkArm64AtomCall26, hRel] at hCallChk
                        cases hFind : mmapFixed_hints.toArm64Hints.callees.find? (fun c =>
                            (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) &&
                            (c.addend == r.addend)) with
                        | none => simp [hFind] at hCallChk
                        | some desc =>
                            simp only [hFind] at hCallChk
                            cases hCc : muslCcTable.lookup ccId with
                            | none => simp [hCc] at hCallChk
                            | some calleeCc =>
                                simp only [hCc] at hCallChk
                                split at hCallChk
                                · rename_i hCond
                                  simp only [Option.some.injEq] at hCallChk
                                  have hSt'Eq : st' = { st with
                                    locMap := arm64AtomCallNextLocMap st.locMap calleeCc } := hCallChk.symm
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                                    Bool.not_eq_true'] at hCond
                                  rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffR⟩, hw0⟩, _⟩, _⟩,
                                    hSpFrame⟩, _⟩, _⟩, _⟩, hArgsChk⟩, hRetClr⟩, hPresC⟩, hNoVSpill⟩
                                  have hDescMem := List.mem_of_find?_eq_some hFind
                                  have hFindP := List.find?_some hFind
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hFindP
                                  rcases hFindP with ⟨⟨⟨hSymEq, hCcEq⟩, hTgtEq⟩, hAddEq⟩
                                  let vwDesc : Arm64AtomCalleeDesc :=
                                    { sym := 0, target := .sym "__vm_wait" true, addend := 0,
                                      ccId := 0, stackNeed := 0, flavor := .sysv }
                                  have hIsVw : desc = vwDesc := by
                                    simp only [mmapFixed_hints, MuslAtomHints.toArm64Hints,
                                      List.mem_cons, List.not_mem_nil, or_false] at hDescMem
                                    rcases hDescMem with rfl | rfl
                                    · rfl
                                    · have ⟨_, hcases⟩ := mmapMaskAtom_relocs_props r (relocSiteAt_some hRel).1
                                      rcases hcases with ⟨_, hk, _⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ <;>
                                        simp_all
                                  subst hIsVw
                                  have hSym0 : sym = 0 := hSymEq.symm
                                  have hCc0 : ccId = 0 := hCcEq.symm
                                  have hTgtVw : r.target = .sym "__vm_wait" true := hTgtEq.symm
                                  have hAdd0 : r.addend = 0 := hAddEq.symm
                                  have hCcVal : calleeCc = cc0_0 := by
                                    rw [hCc0] at hCc; injection hCc with he; exact he.symm
                                  subst hSym0; subst hCc0; subst hCcVal
                                  have hCurOff : curOff = 0xac := by
                                    have ⟨_, hcases⟩ := mmapMaskAtom_relocs_props r (relocSiteAt_some hRel).1
                                    rcases hcases with ⟨_, hk, _⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ | ⟨ho, _, _⟩
                                    · simp [hk] at hKind
                                    · simp [ht] at hTgtVw
                                    · simp [ht] at hTgtVw
                                    · exact hOffR.symm.trans ho
                                  subst hCurOff
                                  have hStand : isStandaloneRelocOffset mmapMaskAtom 0xac = true := by decide
                                  have hArgsNil : argVars = [] := by
                                    have hCc0Arg : cc0_0.argLocs = [] := rfl
                                    rw [hCc0Arg] at hArgsChk
                                    cases argVars with
                                    | nil => rfl
                                    | cons _ _ => simp [checkLocsVars] at hArgsChk
                                  subst hArgsNil
                                  -- Unpack `wpOps (.call 0 0 [] :: opsRest)`
                                  simp only [wpOps, wpOp, v4_hasCall, v4_sepExistsT, v4_sepConj,
                                    v4_pure, v4_sepForallT, v4_sepImp]
                                  rw [sepExists_sepConj_right, sepExists_sepConj_right,
                                    sepExists_sepConj_right, sepExists_sepConj_right]
                                  refine sepExists_elim fun spec => ?_
                                  have hPull : ∀ A B C D E F : SepProp,
                                      (A ∗ B ∗ C ∗ D ∗ (E ∗ F)) ⊢ (E ∗ A ∗ B ∗ C ∗ D ∗ F) :=
                                    fun _ _ _ _ _ _ => by sep_perm
                                  refine Entails.trans (hPull _ _ _ _ _ _) ?_
                                  refine pure_sepConj_elim_left fun hCall0 => ?_
                                  have hFnRaw := hVmWait spec hCall0
                                  have hFnDest : ctx ⊢ FnSpecAt onExit
                                      (plM.callTargetAddend mmapMaskAtom.id 0xac r.target r.addend)
                                      (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec) := by
                                    have hRes : plM.resolveTarget r.target r.addend = pl.symAddr "__vm_wait" := by
                                      simp [LinkPlacement.resolveTarget, hTgtVw, hAdd0, plM, mmapFixedMaskPl]
                                    have hMemR := (relocSiteAt_some hRel).1
                                    have hStepV := atomVeneersLoaded_callTargetAddend (onExit := onExit)
                                      (atom := mmapMaskAtom) (pl := plM) (r := r)
                                      (spec := V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec)
                                      hMemR (Or.inl hKind)
                                    rw [hRes, hOffR] at hStepV
                                    have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
                                    exact Entails.trans hDup (Entails.trans (sepConj_mono hVen hFnRaw) hStepV)
                                  have hCtxEx :
                                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢
                                        (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                         effErased ∗ arm64ModeCtx .erased ∗
                                         CodeAtomLoaded mmapMaskAtom plM ∗
                                         FnSpecAt onExit (plM.callTargetAddend mmapMaskAtom.id 0xac r.target r.addend)
                                           (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec)) := by
                                    haveI : SepPersistent (l1Ctx arm64L0Machine .erased (effErased ∗ ctx)) := by
                                      dsimp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
                                      infer_instance
                                    have hEff : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ effErased := by
                                      simp only [l1Ctx, v4_sepConj, v4_pers]
                                      exact Entails.trans (sepConj_elim_left _ _)
                                        (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
                                    have hCtx' : l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ⊢ ctx := by
                                      simp only [l1Ctx, v4_sepConj, v4_pers]
                                      exact Entails.trans (sepConj_elim_left _ _)
                                        (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
                                    refine Entails.trans (Entails.of_eq (pers_dup _))
                                      (sepConj_mono_right _ ?_)
                                    refine Entails.trans (Entails.of_eq (pers_dup _))
                                      (sepConj_mono hEff ?_)
                                    refine Entails.trans (Entails.of_eq (pers_dup _))
                                      (sepConj_mono (Entails.trans hEff effErased_to_channels) ?_)
                                    refine Entails.trans (Entails.of_eq (pers_dup _))
                                      (sepConj_mono (Entails.trans hCtx' hCode) (Entails.trans hCtx' hFnDest))
                                  refine Entails.trans (sepConj_mono_left _ hCtxEx) ?_
                                  refine Entails.trans (Q := CodeAtomLoaded mmapMaskAtom plM ∗ _)
                                    (by sep_perm) ?_
                                  refine Entails.trans (sepConj_mono_left _
                                    (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
                                  rw [sepExists_sepConj_left]; refine sepExists_elim fun wElf => ?_
                                  rw [sepConj_assoc]
                                  refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
                                  have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
                                  have hNotUndef : plM.isUndefWeakTarget r.target = false := by
                                    simp [LinkPlacement.isUndefWeakTarget, hTgtVw, plM, mmapFixedMaskPl, hndef_vw]
                                  simp only [singleRelocRealizesWord, hKind, hNotUndef,
                                    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                                    branchInRangeBV_iff, beq_iff_eq] at hSingleComp
                                  rcases hSingleComp with ⟨hRange, hWElfEq⟩
                                  let pc := base + 0xac#64
                                  let dest := plM.callTargetAddend mmapMaskAtom.id 0xac r.target r.addend
                                  have hDecBl : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
                                    rw [hWElfEq]; exact decode_branchWord_bl hw0 hRange
                                  have hDecodedBl : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
                                    unfold arm64DecodedAt
                                    refine Entails.trans ?_ (sepExists_intro _ wElf)
                                    exact pure_sepConj_intro_left ⟨hPcAl, hDecBl, fun h => by cases h⟩ Entails.rfl
                                  -- Unpack `L1StepRel`
                                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                                    l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased,
                                    v4_sepConj, v4_pure]
                                  refine Entails.trans
                                    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                      (codeAt pc (leBytes32 wElf) ∗ effErased ∗ arm64ModeCtx .erased ∗
                                       FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec) ∗
                                       arm64StateOwn s ∗
                                       PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                       retAddrRes arm64L0Machine cc6_1 (fs.withSpOffset st.spOffset) st.retState s ∗
                                       l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                       StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                       freeSlotsRes rb0.sp freeSlots ∗
                                       spec.pre (envGetList env []) ∗
                                       (∀ₛ retVals : List Val, spec.post (envGetList env []) retVals -∗
                                         wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                           opsRest (retVals.reverse ++ env) (fun env' =>
                                             wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'))))
                                    (by dsimp only [pc, dest, hBaseEq]; sep_perm) ?_
                                  refine pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
                                  let rb1 := MachineRegs.ofState s
                                  let rbCall := { rb1 with x30 := pc + 4#64 }
                                  have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) rb1 = some (dest, rbCall) := by
                                    have hPcAdd : pc + (dest - pc) = dest := by bv_omega
                                    change some (pc + (dest - pc), { rb1 with x30 := pc + 4#64 }) = some (dest, rbCall)
                                    rw [hPcAdd]
                                  have hStepBl0 := arm64_step_pure_erased_wp (onExit := fun out _ => onExit out)
                                    (pc := pc) (nextPc := dest) (insn := .bl (dest - pc)) (s := s)
                                    (rb' := rbCall) (tr := tr) hEvalBl rfl
                                    (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                                  have hStepBl :
                                      (arm64ModeCtx .erased ∗ emp ∗ arm64DecodedAt pc (.bl (dest - pc)) ∗
                                        arm64StateOwn s) ⊢
                                      WpAtEff (fun out _ => onExit out) pc (fun pc' =>
                                        ⌜pc' = dest⌝ ∗ arm64StateOwn (arm64ApplyRegs rbCall s)) := by
                                    simp only [L0Machine.wpAtEffAt, arm64L0Machine_ditCtx_erased,
                                      arm64L0Machine_leakRes_erased, arm64L0Machine_wpAtEff_eq,
                                      v4_sepConj, v4_pure] at hStepBl0
                                    exact Entails.trans (by sep_perm)
                                      (Entails.trans hStepBl0 (wpAtEff_mono fun _ => by sep_perm))
                                  have hSpCallAl : rbCall.sp.toNat % 16 = 0 := by
                                    have hSpMod : st.spOffset % 16 = 0 := by
                                      rw [hSpFrame]; decide
                                    have h1 : rbCall.sp = s.sp := rfl
                                    rw [h1, hSpEq]
                                    simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                    have hbv := mmapFixed_fs_spAligned hSp0Al hSpMod
                                    simp only [beq_iff_eq] at hbv
                                    have hto := congrArg BitVec.toNat hbv
                                    rw [BitVec.toNat_and] at hto
                                    have h15 : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
                                    rw [h15, Nat.and_two_pow_sub_one_eq_mod] at hto
                                    simpa using hto
                                  have hCallWp :
                                      (effErased ∗
                                        FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec) ∗
                                        regsOwn rbCall ∗ spec.pre []) ⊢
                                      WpAtEff (fun out _ => onExit out) dest (fun pc' =>
                                        ⌜pc' = pc + 4#64⌝ ∗
                                        ∃ₛ rb2, ⌜CalleeSavedPreserved rbCall rb2⌝ ∗
                                          regsOwn rb2 ∗ spec.post [] []) := by
                                    have hAbi := abiCallOk_of_fnSpecAt (onExit := onExit) (entry := dest)
                                      (ctx := FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
                                      (spec := V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec)
                                      (Entails.refl _)
                                    have hInst := hAbi rbCall 0 hSpCallAl (Nat.le_refl 0)
                                    have hRArgs : ((CallSig.c 0 0 0 .sysv).readArgs rbCall).map abiValToValExact = [] := rfl
                                    have hRRets : ∀ rb2, ((CallSig.c 0 0 0 .sysv).readRets rb2).map abiValToValExact = [] :=
                                      fun _ => rfl
                                    simp only [stackBelow_zero, CallSpec.toAbiSpec, V4CallSpec.toCallSpec,
                                      hRArgs, hRRets] at hInst
                                    have hInstW := wpAtEff_of_reaches_erased hInst
                                    refine Entails.trans (by sep_perm) (Entails.trans hInstW (wpAtEff_mono fun pc' => ?_))
                                    refine sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)
                                    refine Entails.trans ?_ (sepExists_intro _ rb2)
                                    sep_perm
                                  let FrameBl :=
                                    effErased ∗
                                    FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec) ∗
                                    PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                    retAddrRes arm64L0Machine cc6_1 (fs.withSpOffset st.spOffset) st.retState s ∗
                                    l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                    StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                    freeSlotsRes rb0.sp freeSlots ∗
                                    spec.pre [] ∗
                                    (∀ₛ retVals : List Val, spec.post [] retVals -∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                        opsRest (retVals.reverse ++ env) (fun env' =>
                                          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'))
                                  refine wpAtEff_bind_at (pc1 := dest)
                                    (mid := arm64StateOwn (arm64ApplyRegs rbCall s) ∗ FrameBl) ?_ ?_
                                  · refine Entails.trans (sepConj_mono_left _ hDecodedBl) ?_
                                    refine Entails.trans (Q := (arm64ModeCtx .erased ∗ emp ∗
                                        arm64DecodedAt pc (.bl (dest - pc)) ∗ arm64StateOwn s) ∗ FrameBl)
                                      (by dsimp only [FrameBl, envGetList, List.map]; sep_perm) ?_
                                    exact wpAtEff_frame_at FrameBl hStepBl
                                  · have hStCall : arm64StateOwn (arm64ApplyRegs rbCall s) =
                                        (regsOwn rbCall ∗ tpidrOwn .discarded tp) := by
                                      simp [arm64StateOwn, rbCall, hTlsEq]
                                    rw [hStCall]
                                    let FrameCall :=
                                      tpidrOwn .discarded tp ∗
                                      PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                      retAddrRes arm64L0Machine cc6_1 (fs.withSpOffset st.spOffset) st.retState s ∗
                                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                      freeSlotsRes rb0.sp freeSlots ∗
                                      (∀ₛ retVals : List Val, spec.post [] retVals -∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                          opsRest (retVals.reverse ++ env) (fun env' =>
                                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'))
                                    refine wpAtEff_bind_at (pc1 := pc + 4#64)
                                      (mid := (∃ₛ rb2, ⌜CalleeSavedPreserved rbCall rb2⌝ ∗
                                        regsOwn rb2 ∗ spec.post [] []) ∗ FrameCall) ?_ ?_
                                    · refine Entails.trans (Q := (effErased ∗
                                          FnSpecAt onExit dest (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec) ∗
                                          regsOwn rbCall ∗ spec.pre []) ∗ FrameCall)
                                        (by dsimp only [FrameBl, FrameCall]; sep_perm) ?_
                                      exact wpAtEff_frame_at FrameCall hCallWp
                                    · rw [sepExists_sepConj_left]
                                      refine sepExists_elim fun rb2 => ?_
                                      rw [sepConj_assoc]
                                      refine pure_sepConj_elim_left fun hPres2 => ?_
                                      let s2 := arm64ApplyRegs rb2 s
                                      have hPres2_base : CalleeSavedPreserved (MachineRegs.ofState s) rb2 :=
                                        mmapFixed_calleeSaved_of_x30_update hPres2
                                      have hSt2 : (regsOwn rb2 ∗ tpidrOwn .discarded tp) = arm64StateOwn s2 := by
                                        simp [arm64StateOwn, s2, hTlsEq]
                                      have hSp2 : s2.sp = (fs.withSpOffset st.spOffset).currentSp := by
                                        have h1 : s2.sp = rb2.sp := by
                                          have := congrArg MachineRegs.sp (arm64ApplyRegs_ofState rb2 s)
                                          simpa [MachineRegs.ofState] using this
                                        rw [h1, hPres2.sp_eq]; exact hSpEq
                                      have hTls2 : s2.tpidrEl0 = tp := by simp [s2, hTlsEq]
                                      let fs2 : FrameState Arm64Loc :=
                                        { fs with
                                          savedPreserved := fun l =>
                                            match l with
                                            | .v _ => Arm64Loc.readMachineRegs rb2 l
                                            | _ => fs.savedPreserved l }
                                      have hNoVSpill : (st.savedMap.all fun p =>
                                          match p with | (.v _, .spilled _ _) => false | _ => true) = true := by
                                        rw [List.all_eq_true] at hSavAll ⊢
                                        intro p hp; exact (Bool.and_eq_true _ _ |>.mp (hSavAll p hp)).2
                                      have hAllPres : ∀ l s0, (l, s0) ∈ st.savedMap → l ∈ Arm64Loc.aapcs64Preserved := by
                                        rw [List.all_eq_true] at hSavAll
                                        intro l s0 hp
                                        exact arm64MemAny_sound (Bool.and_eq_true _ _ |>.mp (hSavAll (l, s0) hp)).1
                                      have hTransP := mmapFixed_preservedMap_transport
                                        (fs.withSpOffset st.spOffset) rb0 rb2 s
                                        (by exact ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, hCompat.2.2.2.1, hCompat.2.2.2.2⟩)
                                        (by
                                          have h1 : { MachineRegs.ofState s with x30 := rb2.x30 } =
                                              { rb1 with x30 := rb2.x30 } := rfl
                                          cases hPres2_base; constructor <;> assumption)
                                        hPres2_base st.savedMap hNoVSpill hAllPres
                                      -- Extract `PreservedMap.interp` transport
                                      refine Entails.trans
                                        (Q := PreservedMap.interp arm64L0Machine (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                          (regsOwn rb2 ∗ tpidrOwn .discarded tp ∗
                                           retAddrRes arm64L0Machine cc6_1 (fs.withSpOffset st.spOffset) st.retState s ∗
                                           l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                           StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                           freeSlotsRes rb0.sp freeSlots ∗
                                           (spec.post [] [] ∗
                                            (∀ₛ retVals : List Val, spec.post [] retVals -∗
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                                opsRest (retVals.reverse ++ env) (fun env' =>
                                                  wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))))
                                        (by dsimp only [FrameCall]; sep_perm) ?_
                                      refine Entails.trans (sepConj_mono_left _ hTransP) ?_
                                      rw [sepConj_assoc]
                                      refine pure_sepConj_elim_left fun hInRegS => ?_
                                      have hCompat2 : MmapFixedFsCompat rb0 fs2 := by
                                        refine ⟨hCompat.1, hCompat.2.1, hCompat.2.2.1, fun l hl => ?_, fun l => ?_⟩
                                        · cases l with
                                          | v idx =>
                                              have hmemV : (.v idx, SavedLocState.inReg) ∈ st.savedMap := by
                                                rw [List.all_eq_true] at hVInReg
                                                have h1 := hVInReg (.v idx) hl
                                                simp only [List.any_eq_true, Bool.and_eq_true] at h1
                                                rcases h1 with ⟨⟨l', s'⟩, hmem, hl', hs'⟩
                                                have hl'' := arm64LocEq_sound_local hl'
                                                subst hl''
                                                have hs'' := savedLocState_beq_sound_local hs'
                                                subst hs''; exact hmem
                                              have hReadS : Arm64Loc.readLoc s (.v idx) = fs.savedPreserved (.v idx) :=
                                                hInRegS (.v idx) hmemV
                                              have hOrig := hCompat.2.2.2.1 (.v idx) hl
                                              have hd :
                                                  (Arm64Loc.readMachineRegs rb2 (.v idx)).as128.truncate 64 =
                                                  (Arm64Loc.readMachineRegs rb1 (.v idx)).as128.truncate 64 := by
                                                simp only [Arm64Loc.aapcs64Preserved, List.mem_cons,
                                                  List.not_mem_nil, or_false] at hl
                                                rcases hl with h | h | h | h | h | h | h | h | h | h |
                                                  h | h | h | h | h | h | h | h | h | h <;>
                                                  try cases h
                                                · exact hPres2_base.d8_eq
                                                · exact hPres2_base.d9_eq
                                                · exact hPres2_base.d10_eq
                                                · exact hPres2_base.d11_eq
                                                · exact hPres2_base.d12_eq
                                                · exact hPres2_base.d13_eq
                                                · exact hPres2_base.d14_eq
                                                · exact hPres2_base.d15_eq
                                              dsimp only [fs2]
                                              rw [← hOrig, ← hReadS, ← Arm64Loc.readMachineRegs_ofState s]
                                              exact hd
                                          | _ => exact hCompat.2.2.2.1 _ hl
                                        · cases l with
                                          | v idx => exact arm64Loc_readMachineRegs_ty rb2 (.v idx)
                                          | _ => exact hCompat.2.2.2.2 _
                                      -- `retAddrRes` is `.spilled` (since `hRetClr` forbids `.inReg`), so unchanged
                                      have hRetRes :
                                          retAddrRes arm64L0Machine cc6_1 (fs.withSpOffset st.spOffset) st.retState s =
                                          retAddrRes arm64L0Machine cc6_1 (fs2.withSpOffset st.spOffset) st.retState s2 := by
                                        cases hrS : st.retState with
                                        | inReg =>
                                            rw [hrS] at hRetClr
                                            exact False.elim (by revert hRetClr; decide)
                                        | spilled off w =>
                                            simp [retAddrRes, FrameState.withSpOffset, fs2]
                                      -- `LocMap.EnvMatches` for `st'.locMap` on `s2` (all entries are preserved non-V GPRs)
                                      have hSt'Sp : st'.spOffset = st.spOffset := by rw [hSt'Eq]
                                      have hSt'Sav : st'.savedMap = st.savedMap := by rw [hSt'Eq]
                                      have hSt'Ret : st'.retState = st.retState := by rw [hSt'Eq]
                                      have hMatch2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                          st'.locMap env s2 := by
                                        intro l v hLu
                                        have hMem : (l, v) ∈ st'.locMap := by
                                          clear hNoVSpill hAllPres hVInReg hTransP
                                          generalize st'.locMap = lm at hLu ⊢
                                          induction lm with
                                          | nil => simp [LocMap.lookup] at hLu
                                          | cons hd tl ihL =>
                                              simp only [LocMap.lookup] at hLu
                                              split at hLu
                                              · rename_i heq; injection hLu with hv; subst heq; subst hv; exact List.Mem.head _
                                              · exact List.Mem.tail _ (ihL hLu)
                                        rw [List.all_eq_true] at hLocNoV
                                        have hP := Bool.and_eq_true _ _ |>.mp (hLocNoV (l, v) hMem)
                                        dsimp only at hP
                                        have hLPres : l ∈ Arm64Loc.aapcs64Preserved := arm64MemAny_sound hP.1
                                        have hGpr := mmapFixed_calleeSaved_readGpr hPres2_base hLPres
                                          (by cases l <;> simp_all)
                                        -- `st'.locMap` is `st.locMap.filter ...` (`cc0_0.retLocs = []`)
                                        have hStLoc : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := by
                                          have hF : st'.locMap =
                                              (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) := by
                                            rw [hSt'Eq]
                                            have hRetNil : cc0_0.retLocs = [] := rfl
                                            simp [arm64AtomCallNextLocMap, hRetNil, LocMap.pushLocs,
                                              LocMap.pushLocsAux]
                                          rw [hF] at hLu
                                          have hSurv : arm64AtomCallSurvivingLoc l = true :=
                                            arm64Surviving_of_pres_nonV hLPres (by cases l <;> simp_all)
                                          clear hNoVSpill hAllPres hVInReg hTransP hMem hP hF hLocNoV hLPres
                                          generalize st.locMap = lm at hLu ⊢
                                          induction lm with
                                          | nil => simp [LocMap.lookup] at hLu
                                          | cons hd tl ihL =>
                                              simp only [List.filter_cons] at hLu
                                              by_cases hf : arm64AtomCallSurvivingLoc hd.1 = true
                                              · simp only [hf, ↓reduceIte, LocMap.lookup] at hLu ⊢
                                                split at hLu
                                                · rename_i heq; simp only [heq, ↓reduceIte]; exact hLu
                                                · rename_i hne; simp only [hne, ↓reduceIte]; exact ihL hLu
                                              · have hff : arm64AtomCallSurvivingLoc hd.1 = false :=
                                                  Bool.eq_false_iff.mpr hf
                                                simp only [hff, Bool.false_eq_true, ↓reduceIte] at hLu
                                                have hne : hd.1 ≠ l := by
                                                  intro heq; subst heq
                                                  exact hf hSurv
                                                simp only [LocMap.lookup, hne, ↓reduceIte]
                                                exact ihL hLu
                                        have hOld := hMatch l v hStLoc
                                        simp only [s2, arm64ApplyRegs_readLoc, hGpr,
                                          Arm64Loc.readMachineRegs_ofState]
                                        exact hOld
                                      -- Assemble `L1StepRel` for `s2` and apply `ih`!
                                      have hStepRel2 :
                                          (PreservedMap.interp arm64L0Machine (fs2.withSpOffset st.spOffset) st.savedMap s2 ∗
                                           arm64StateOwn s2 ∗
                                           retAddrRes arm64L0Machine cc6_1 (fs2.withSpOffset st.spOffset) st.retState s2) ⊢
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                            (fs2.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                            st'.retState ([] ++ env) tr s2 := by
                                        rw [hSt'Sp, hSt'Sav, hSt'Ret]
                                        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                                          l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased,
                                          v4_sepConj, v4_pure, List.nil_append]
                                        refine pure_sepConj_intro_left ⟨hMatch2, hSp2, hTls2⟩ ?_
                                        sep_perm
                                      have hNext0xac : pc + 4#64 = base + BitVec.ofNat 64 (0xac + 4) := by
                                        dsimp only [pc]; bv_omega
                                      rw [hNext0xac]
                                      refine Entails.trans ?_
                                        (ih (0xac + 4) st' freeSlots opsRest fs2 env tr s2
                                          (by omega) (by omega) hCompat2 hChk)
                                      refine Entails.trans
                                        (Q := (PreservedMap.interp arm64L0Machine (fs2.withSpOffset st.spOffset) st.savedMap s2 ∗
                                           arm64StateOwn s2 ∗
                                           retAddrRes arm64L0Machine cc6_1 (fs2.withSpOffset st.spOffset) st.retState s2) ∗
                                           (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                            StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                            freeSlotsRes rb0.sp freeSlots ∗
                                            (spec.post [] [] ∗
                                             (∀ₛ retVals : List Val, spec.post [] retVals -∗
                                               wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs2.ab (fun out _ => onExit out)
                                                 opsRest (retVals.reverse ++ env) (fun env' =>
                                                   wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))))
                                        (by rw [← hSt2, hRetRes]; dsimp only [fs2]; sep_perm) ?_
                                      refine Entails.trans (sepConj_mono_left _ hStepRel2) ?_
                                      refine Entails.trans (sepConj_mono_right _
                                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                          (Entails.trans (sepConj_mono_right _ (sepForall_elim _ [])) (sepImp_mp_symm _ _)))))) ?_
                                      simp only [List.reverse_nil, List.nil_append]
                                      sep_perm
                                · simp at hCallChk
                    | _ => simp [checkArm64AtomCall26] at hCallChk
      | none =>
          simp only [hRel] at hChk
          let w := word32OfBytesLE mmapMaskAtom.bytes curOff
          have hOffBnd4 : curOff + 4 ≤ mmapMaskAtom.bytes.length := by omega
          by_cases hSvcW : (w == AtomSep.svc0InstrWord) = true
          · have hSvcW' : (word32OfBytesLE mmapMaskAtom.bytes curOff == AtomSep.svc0InstrWord) = true := hSvcW
            simp only [hSvcW', ↓reduceIte] at hChk
            cases hSvcChk : checkMuslAtomSvcCall cc6_1 mmapFixed_hints curOff st remOps with
            | none => simp [hSvcChk] at hChk
            | some p =>
                rcases p with ⟨st', opsRest⟩
                simp only [hSvcChk] at hChk
                cases remOps with
                | nil => simp [checkMuslAtomSvcCall] at hSvcChk
                | cons op0 opsTail =>
                    have hTailAndSingle : opsRest = opsTail ∧
                        checkMuslAtomSvcCall cc6_1 mmapFixed_hints curOff st [op0] = some (st', []) := by
                      cases op0 with
                      | call sym ccId argVars =>
                          unfold checkMuslAtomSvcCall at hSvcChk ⊢
                          cases hf : mmapFixed_hints.svcCalls.find? (fun sv =>
                              (sv.off == curOff) && (sv.sym == sym) && (sv.ccId == ccId) && !sv.exiting) with
                          | none => simp [hf] at hSvcChk
                          | some desc =>
                              simp only [hf] at hSvcChk ⊢
                              split at hSvcChk
                              · rename_i hc
                                simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true] at hSvcChk ⊢
                                rcases hSvcChk with ⟨h1, h2⟩
                                exact ⟨h2.symm, h1⟩
                              · simp at hSvcChk
                      | _ => simp [checkMuslAtomSvcCall] at hSvcChk
                    rcases hTailAndSingle with ⟨rfl, hSvcSingle⟩
                    let FrameSvc := StackBelow (rb0.sp - 64#64) (cap - 64) ∗ freeSlotsRes rb0.sp freeSlots
                    have hFrameWp :
                        (FrameSvc ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) [op0] env (fun env' =>
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) opsRest env' (fun env'' =>
                                wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))) ⊢
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          [op0] env (fun env' => FrameSvc ∗
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) opsRest env' (fun env'' =>
                                wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'')) :=
                      wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out)
                        (fun R0 nr0 args0 k0 =>
                          arm64WpSyscall_frame_local .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                        FrameSvc [op0] env _
                    have hStep := checkMuslAtomSvcCall_step (atom := mmapMaskAtom) (pl := plM) (ctx := ctx)
                      (cc := cc6_1) (hints := mmapFixed_hints) (off := curOff)
                      (st := st) (st' := st') (remOps := [op0]) (opsRest := [])
                      (onExit := onExit) (envCtx := envCtx) (tp := tp) (fs := fs) (env := env)
                      (tr := tr) (s := s)
                      (k := fun env' => FrameSvc ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) opsRest env' (fun env'' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                      (cont := cont)
                      hAlignAtom hCode hOffAl hOffBnd4 hRel (beq_iff_eq.mp hSvcW) hSvcCalls hSvcSingle
                      (fun s' env' => by
                        rw [hBaseEq, hNextPc]
                        simp only [wpOps]
                        refine Entails.trans (by dsimp only [FrameSvc]; sep_perm)
                          (ih (curOff + 4) st' freeSlots opsRest fs env' tr s' (by omega) (by omega)
                            hCompat hChk))
                    have hSplitWp :
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          (op0 :: opsRest) env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') =
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          [op0] env (fun env' =>
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              opsRest env' (fun env'' =>
                                wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'')) := rfl
                    rw [hSplitWp]
                    refine Entails.trans ?_ (by rw [hBaseEq] at hStep; exact hStep)
                    refine Entails.trans (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        (FrameSvc ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) [op0] env (fun env' =>
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) opsRest env' (fun env'' =>
                                wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))))
                      (by dsimp only [FrameSvc]; sep_perm)
                      (sepConj_mono_right _ (sepConj_mono_right _ hFrameWp))
          · have hSvcWF : (word32OfBytesLE mmapMaskAtom.bytes curOff == AtomSep.svc0InstrWord) = false :=
              Bool.eq_false_iff.mpr hSvcW
            simp only [hSvcWF, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hDec : _root_.Arm64.decode (word32OfBytesLE mmapMaskAtom.bytes curOff) with
            | none => simp [hDec] at hChk
            | some insn =>
                simp only [hDec] at hChk
                have hIsSvcF : isSvc0Insn insn = false := by
                  cases hSv : isSvc0Insn insn with
                  | false => rfl
                  | true => simp [hSv] at hChk
                have hNotSvc : insn ≠ .system false 0#16 := by
                  intro hEq; subst hEq; simp [isSvc0Insn] at hIsSvcF
                simp only [hIsSvcF, Bool.false_eq_true, ↓reduceIte] at hChk
                have hChk' := hChk
                have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn := by
                  have hW := codeAtomLoaded_word_noReloc (atom := mmapMaskAtom) (pl := plM)
                    (off := curOff) hOffAl hOffBnd4 hRel hAlignAtom
                  rw [hBaseEq] at hW
                  refine Entails.trans hCode (Entails.trans hW ?_)
                  refine pure_sepConj_elim_left fun hPcAl => ?_
                  unfold arm64DecodedAt
                  refine Entails.trans ?_ (sepExists_intro _ w)
                  exact pure_sepConj_intro_left ⟨hPcAl, hDec, fun h => False.elim (hNotSvc h)⟩ Entails.rfl
                have hNoRelocStep :
                    ∀ (st' : Arm64StepState) (fs' : List Int) (opsRest : List Op),
                      checkMmapFixedNoRelocStep cc6_1 (some (-16)) insn st freeSlots remOps =
                        some (st', fs', opsRest) →
                      checkMmapFixedBlockInsns mmapMaskAtom muslCcTable cc6_1 mmapFixed_hints
                        mcfg0 initFreeSlots term n (curOff + 4) st' fs' opsRest = true →
                      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                        freeSlotsRes rb0.sp freeSlots ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
                      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
                  intro st' fs' opsRest hStepChk hRestChk
                  unfold checkMmapFixedNoRelocStep at hStepChk
                  -- 1. Prologue STP spill
                  cases hPro : checkArm64PrologueStpSpill cc6_1 insn st with
                  | some p =>
                      rcases p with ⟨eaOff, st1⟩
                      simp only [hPro] at hStepChk
                      split at hStepChk
                      · rename_i hSp16
                        have hSpMod : st.spOffset % 16 = 0 := of_decide_eq_true hSp16
                        cases hRm1 : removeSlot? eaOff freeSlots with
                        | none => simp [hRm1] at hStepChk
                        | some fs1 =>
                            simp only [hRm1] at hStepChk
                            cases hRm2 : removeSlot? (eaOff + 8) fs1 with
                            | none => simp [hRm2] at hStepChk
                            | some fs2 =>
                                simp only [hRm2, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                have hFsSplit : freeSlotsRes rb0.sp freeSlots =
                                    (ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
                                     ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 ∗
                                     freeSlotsRes rb0.sp fs2) := by
                                  rw [removeSlot?_sound rb0.sp eaOff freeSlots fs1 hRm1,
                                    removeSlot?_sound rb0.sp (eaOff + 8) fs1 fs2 hRm2]
                                have hSpPeek :
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                      st.retState env tr s ⊢
                                    ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                      st.retState env tr s := by
                                  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                                    l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased,
                                    v4_sepConj, v4_pure]
                                  refine pure_sepConj_elim_left fun hStP => ?_
                                  have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                    rw [hStP.2.1]
                                    simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                    exact mmapFixed_fs_spAligned hSp0Al hSpMod
                                  exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                                rw [sepConj_assoc, sepConj_left_comm]
                                refine pure_sepConj_elim_left fun hSpAl => ?_
                                have hProSound := checkArm64PrologueStpSpill_sound .erased
                                  (effErased ∗ ctx) { tlsBase := tp } cc6_1 (fun out _ => onExit out)
                                  (base + BitVec.ofNat 64 curOff) insn st st1 eaOff fs env tr s
                                  hPro hSpAl
                                let FrameStep :=
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                  freeSlotsRes rb0.sp fs2 ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) remOps env (fun env' =>
                                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')
                                refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                  (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                  (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                      { fs with spOffset := st1.spOffset }
                                      st1.locMap st1.savedMap st1.retState env tr' s') ∗ FrameStep) ?_ ?_
                                · rw [hFsSplit]
                                  have hSlot1 : ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ⊢
                                      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 := by
                                    rw [hCompat.1]; exact ptsToUninit_to_wpWritable_local _ _
                                  have hSlot2 : ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 ⊢
                                      wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8 := by
                                    rw [hCompat.1]; exact ptsToUninit_to_wpWritable_local _ _
                                  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeAt)) ?_
                                  refine Entails.trans
                                    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                      emp ∗ L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                        { fs with spOffset := st.spOffset }
                                        st.locMap st.savedMap st.retState env tr s ∗
                                      ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
                                      ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8) ∗ FrameStep)
                                    (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                                  refine Entails.trans (sepConj_mono_left _
                                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                      (sepConj_mono_right _ (sepConj_mono_right _
                                        (sepConj_mono hSlot1 hSlot2))))))) ?_
                                  exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hProSound
                                · rw [hNextPc]
                                  simp only [sepExists_sepConj_left]
                                  refine sepExists_elim fun s' => sepExists_elim fun tr' => ?_
                                  rw [arm64L0Machine_wpAtEff_eq]
                                  refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm)
                                    (ih (curOff + 4) st1 fs2 remOps fs env tr' s' (by omega) (by omega)
                                      hCompat hRestChk)
                      · simp at hStepChk
                  | none =>
                      simp only [hPro] at hStepChk
                      -- 2. Epilogue LDP reload
                      cases hEpi : checkArm64EpilogueLdpReload cc6_1 insn st with
                      | some p =>
                          rcases p with ⟨eaOff, st1⟩
                          simp only [hEpi] at hStepChk
                          split at hStepChk
                          · rename_i hSp16
                            have hSpMod : st.spOffset % 16 = 0 := of_decide_eq_true hSp16
                            simp only [Option.some.injEq, Prod.mk.injEq] at hStepChk
                            rcases hStepChk with ⟨rfl, rfl, rfl⟩
                            have hSpPeek :
                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                  st.retState env tr s ⊢
                                ⌜(s.sp &&& 0xf#64) == 0#64⌝ ∗
                                L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap
                                  st.retState env tr s := by
                              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                                l0_stateOwn, v4_tlsBase, arm64L0Machine_leakRes_erased,
                                v4_sepConj, v4_pure]
                              refine pure_sepConj_elim_left fun hStP => ?_
                              have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                                rw [hStP.2.1]
                                simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                                exact mmapFixed_fs_spAligned hSp0Al hSpMod
                              exact pure_sepConj_intro_left hSpAl (pure_sepConj_intro_left hStP Entails.rfl)
                            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hSpPeek)) ?_
                            rw [sepConj_assoc, sepConj_left_comm]
                            refine pure_sepConj_elim_left fun hSpAl => ?_
                            have hEpiSound := checkArm64EpilogueLdpReload_sound .erased
                              (effErased ∗ ctx) { tlsBase := tp } cc6_1 (fun out _ => onExit out)
                              (base + BitVec.ofNat 64 curOff) insn st st1 eaOff fs env tr s
                              hEpi hSpAl hCompat.2.2.2.2
                            let FrameStep :=
                              l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                              StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                              freeSlotsRes rb0.sp freeSlots ∗
                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                (fun out _ => onExit out) remOps env (fun env' =>
                                  wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')
                            refine L0Machine.wpAtEffAt_bind arm64L0Machine
                              (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                              (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                ∃ₛ bs1 bs2 : List (BitVec 8),
                                  ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                    { fs with spOffset := st1.spOffset }
                                    st1.locMap st1.savedMap st1.retState env tr' s' ∗
                                  ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                  ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ FrameStep) ?_ ?_
                            · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeAt)) ?_
                              refine Entails.trans
                                (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                  emp ∗ L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                    { fs with spOffset := st.spOffset }
                                    st.locMap st.savedMap st.retState env tr s) ∗ FrameStep)
                                (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                              exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hEpiSound
                            · rw [hNextPc]
                              simp only [sepExists_sepConj_left]
                              refine sepExists_elim fun s' => sepExists_elim fun tr' =>
                                sepExists_elim fun bs1 => sepExists_elim fun bs2 => ?_
                              rw [sepConj_assoc]
                              refine pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_
                              refine L0Machine.wpAtEff_bupd_left arm64L0Machine
                                (P' := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                    (fs.withSpOffset st1.spOffset)
                                    st1.locMap st1.savedMap st1.retState env tr' s' ∗
                                  StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                  freeSlotsRes rb0.sp (eaOff :: (eaOff + 8) :: freeSlots) ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) remOps env (fun env' =>
                                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ?_
                                (by rw [arm64L0Machine_wpAtEff_eq]
                                    exact ih (curOff + 4) st1 (eaOff :: (eaOff + 8) :: freeSlots)
                                      remOps fs env tr' s' (by omega) (by omega) hCompat hRestChk)
                              have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
                                  |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                                rw [hCompat.1, ← hl1]; exact ptsTo_uninit_of_full _ _
                              have hb2 : ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ⊢
                                  |==> ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 := by
                                rw [hCompat.1, ← hl2]; exact ptsTo_uninit_of_full _ _
                              simp only [freeSlotsRes]
                              refine Entails.trans (Q :=
                                (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                                 ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗
                                (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                 L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                   (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap
                                   st1.retState env tr' s' ∗
                                 StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                 freeSlotsRes rb0.sp freeSlots ∗
                                 wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                   (fun out _ => onExit out) remOps env (fun env' =>
                                     wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
                                (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                              refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono hb1 hb2) (bupd_sepConj _ _))
                                (bupd_intro _)) ?_
                              exact Entails.trans (bupd_sepConj _ _) (bupd_mono (by sep_perm))
                          · simp at hStepChk
                      | none =>
                          simp only [hEpi] at hStepChk
                          -- 3. Standard insn or extended mem insn
                          split at hStepChk
                          · rename_i hPcIrr
                            cases hStd : findArm64InsnSplit .erased cc6_1 0#64 insn st remOps with
                            | some tup =>
                                rcases tup with ⟨st1, ops1, ops2⟩
                                simp only [hStd, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                have ⟨hChk1, hApp⟩ := findArm64InsnSplit_sound .erased cc6_1 0#64
                                  insn st st1 remOps ops1 ops2 hStd
                                have hChkPc : checkArm64Insn .erased cc6_1
                                    (base + BitVec.ofNat 64 curOff) insn st ops1 = some st1 := by
                                  unfold checkArm64Insn checkArm64MemInsn at hChk1 ⊢
                                  cases insn with
                                  | adr _ _ _ => simp [insnPcIrrel] at hPcIrr
                                  | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> exact hChk1
                                  | stp w _ _ _ => cases w <;> exact hChk1
                                  | ldarStlr _ isLoad _ _ => cases isLoad <;> exact hChk1
                                  | _ => exact hChk1
                                have hSim := checkArm64Insn_sound .erased (effErased ∗ ctx) cc6_1
                                  (base + BitVec.ofNat 64 curOff) insn st st1 ops1 hChkPc
                                  envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp }
                                    fs.ab (fun out _ => onExit out) ops2 env' (fun env'' =>
                                      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                let FrameStep :=
                                  l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                  StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                  freeSlotsRes rb0.sp freeSlots
                                refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                  (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                  (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                    ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                    L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                      { fs with spOffset := st1.spOffset }
                                      st1.locMap st1.savedMap st1.retState env' tr' s' ∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) ops2 env' (fun env'' =>
                                        wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'')) ∗
                                    FrameStep) ?_ ?_
                                · rw [← hApp]
                                  rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) ops1 ops2 env]
                                  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeAt)) ?_
                                  refine Entails.trans
                                    (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                        { fs with spOffset := st.spOffset }
                                        st.locMap st.savedMap st.retState env tr s ∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) ops1 env (fun env' =>
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) ops2 env' (fun env'' =>
                                              wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))) ∗
                                      FrameStep)
                                    (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                                  exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSim
                                · rw [hNextPc]
                                  simp only [sepExists_sepConj_left]
                                  refine sepExists_elim fun s' => sepExists_elim fun env' =>
                                    sepExists_elim fun tr' => ?_
                                  rw [arm64L0Machine_wpAtEff_eq]
                                  refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm)
                                    (ih (curOff + 4) st1 freeSlots ops2 fs env' tr' s' (by omega) (by omega)
                                      hCompat hRestChk)
                            | none =>
                                simp only [hStd] at hStepChk
                                cases hExt : findArm64MemExtInsnSplit cc6_1 (some (-16)) insn st remOps with
                                | none => simp [hExt] at hStepChk
                                | some tup =>
                                    rcases tup with ⟨st1, ops1, ops2⟩
                                    simp only [hExt, Option.some.injEq, Prod.mk.injEq] at hStepChk
                                    rcases hStepChk with ⟨rfl, rfl, rfl⟩
                                    have ⟨hChk1, hApp⟩ := findArm64MemExtInsnSplitAux_sound cc6_1
                                      (some (-16)) insn st st1 ops1 ops2 [] remOps hExt
                                    simp only [List.reverse_nil, List.nil_append] at hApp
                                    have hAbBase : ∀ baseOff, some (-16 : Int) = some baseOff →
                                        fs.ab 0 = fs.entrySp + intToBv64 baseOff ∧ fs.entrySp.toNat % 16 = 0 := by
                                      intro baseOff hEq; injection hEq with hB; subst hB
                                      refine ⟨?_, by rw [hCompat.1]; exact hSp0Al⟩
                                      rw [hCompat.1, hCompat.2.2.1]; simp only [intToBv64]; bv_omega
                                    have hSim := checkArm64MemExtInsn_sound .erased (effErased ∗ ctx) cc6_1
                                      (some (-16)) (base + BitVec.ofNat 64 curOff) insn st st1 ops1 hChk1
                                      envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                                      (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp }
                                        fs.ab (fun out _ => onExit out) ops2 env' (fun env'' =>
                                          wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                      hAbBase
                                    let FrameStep :=
                                      l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                      StackBelow (rb0.sp - 64#64) (cap - 64) ∗
                                      freeSlotsRes rb0.sp freeSlots
                                    refine L0Machine.wpAtEffAt_bind arm64L0Machine
                                      (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                      (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                        ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                          { fs with spOffset := st1.spOffset }
                                          st1.locMap st1.savedMap st1.retState env' tr' s' ∗
                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) ops2 env' (fun env'' =>
                                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'')) ∗
                                        FrameStep) ?_ ?_
                                    · rw [← hApp]
                                      rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) ops1 ops2 env]
                                      refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeAt)) ?_
                                      refine Entails.trans
                                        (Q := (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                                          arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                          L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                                            { fs with spOffset := st.spOffset }
                                            st.locMap st.savedMap st.retState env tr s ∗
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                            (fun out _ => onExit out) ops1 env (fun env' =>
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) ops2 env' (fun env'' =>
                                                  wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))) ∗
                                          FrameStep)
                                        (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
                                      exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameStep hSim
                                    · rw [hNextPc]
                                      simp only [sepExists_sepConj_left]
                                      refine sepExists_elim fun s' => sepExists_elim fun env' =>
                                        sepExists_elim fun tr' => ?_
                                      rw [arm64L0Machine_wpAtEff_eq]
                                      refine Entails.trans (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm)
                                        (ih (curOff + 4) st1 freeSlots ops2 fs env' tr' s' (by omega) (by omega)
                                          hCompat hRestChk)
                          · simp at hStepChk
                by_cases hn0 : n = 0
                · subst hn0
                  dsimp only at hChk'
                  by_cases hTermBoth :
                      (checkArm64Term cc6_1 mcfg0 entryLocs blkSpOff blkSaved blkRetState
                          (BitVec.ofNat 64 curOff) insn st remOps term &&
                        checkMuslTermFreeSlots mmapFixed_hints.blocks initFreeSlots freeSlots term &&
                        isMmapFixedNonRetTerm term) = true
                  · simp only [Bool.and_eq_true] at hTermBoth
                    rcases hTermBoth with ⟨⟨hTerm0, hTermFs⟩, hNoRet⟩
                    have hTerm := checkArm64Term_shiftBase_local base mmapFixed_l1.entry
                      mmapFixed_hints.blocks cc6_1 entryLocs blkSpOff blkSaved blkRetState
                      (BitVec.ofNat 64 curOff) insn st remOps term hTerm0
                    let R := StackBelow (rb0.sp - 64#64) (cap - 64) ∗ freeSlotsRes rb0.sp freeSlots
                    have hTermEq : ∀ env',
                        wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                          (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs) term env' =
                        wpTerm arm64V4Arch .erased envCtx blkId (fun b vs => R ∗ jump b vs)
                          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) term env' := by
                      intro env'
                      cases term <;> simp [isMmapFixedNonRetTerm] at hNoRet <;> rfl
                    have hFrameWp :
                        (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) remOps env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          remOps env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId
                              (fun b vs => R ∗ jump b vs) (fun _ => ⌜False⌝)
                              (fun _ => ⌜False⌝) term env') :=
                      Entails.trans (wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) (fun R0 nr0 args0 k0 =>
                          arm64WpSyscall_frame_local .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                        R remOps env _)
                        (wpOps_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h)
                          remOps env (fun env' => by
                            rw [← hTermEq env']
                            exact wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost R term env'))
                    have hSim := checkArm64Term_sound .erased (effErased ∗ ctx) cc6_1 mcfg
                      entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                      insn st remOps term hTerm envCtx { tlsBase := tp } fs
                      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                      (fun out _ => onExit out) (fun b vs => R ∗ jump b vs) cont env tr s
                      (fun tgt tgtArgs tgtMb tr' s' hMem hMb => by
                        rw [mcfgOfBase_getElem?_local, Option.map_eq_some_iff] at hMb
                        rcases hMb with ⟨bh, hBh, rfl⟩
                        have hPerm0 : permSlots freeSlots bh.freeSlots = true := by
                          cases term with
                          | br t _ =>
                              simp only [termTargets, List.mem_singleton] at hMem
                              subst hMem
                              simpa [checkMuslTermFreeSlots, hBh] using hTermFs
                          | condBr _ t _ e _ =>
                              simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
                              simp only [checkMuslTermFreeSlots] at hTermFs
                              rcases hMem with rfl | rfl
                              · rw [hBh] at hTermFs
                                cases he : mmapFixed_hints.blocks[e]? with
                                | none => simp [he] at hTermFs
                                | some bhe => simp [he] at hTermFs; exact hTermFs.1
                              · rw [hBh] at hTermFs
                                cases ht : mmapFixed_hints.blocks[t]? with
                                | none => simp [ht] at hTermFs
                                | some bht => simp [ht] at hTermFs; exact hTermFs.2
                          | switch _ _ _ => simp [checkMuslTermFreeSlots] at hTermFs
                          | _ => simp [termTargets] at hMem
                        have hPerm := permSlots_sound_local rb0.sp hPerm0
                        simp only [entryLocs, blkSpOff, blkSaved, blkRetState, hBh,
                          Option.map_some, Option.getD_some]
                        refine Entails.trans ?_ (hJump tgt tgtArgs bh fs tr' s' hMem hBh hCompat)
                        dsimp only [R]; rw [hPerm]; sep_perm)
                      (fun pc' => by
                        unfold L1ExitRel
                        refine sepOr_elim ?_ ?_ <;>
                          (simp only [L1TailRel, L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure];
                           refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ => ?_;
                           exact Entails.trans (sepConj_elim_right _ _)
                             (Entails.trans (sepConj_elim_right _ _)
                               (Entails.trans (sepConj_elim_right _ _)
                                 (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))))))
                    simp only [arm64L0Machine_wpAtEff_eq] at hSim
                    refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_local hCodeAt)) ?_
                    refine Entails.trans ?_ hSim
                    refine Entails.trans
                      (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                        L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        (R ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) remOps env (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
                      (by dsimp only [R]; sep_perm)
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_right _ hFrameWp))))
                  · have hTermF := Bool.eq_false_iff.mpr hTermBoth
                    dsimp only [mcfg0, entryLocs, blkSpOff, blkSaved, blkRetState, initFreeSlots] at hTermF
                    simp only [hTermF, Bool.false_eq_true, ↓reduceIte] at hChk'
                    cases hStep : checkMmapFixedNoRelocStep cc6_1 (some (-16)) insn st freeSlots remOps with
                    | none => simp [hStep] at hChk'
                    | some tup =>
                        rcases tup with ⟨st', fs', opsRest⟩
                        simp only [hStep] at hChk'
                        exact hNoRelocStep st' fs' opsRest hStep hChk'
                · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
                  dsimp only at hChk'
                  cases hStep : checkMmapFixedNoRelocStep cc6_1 (some (-16)) insn st freeSlots remOps with
                  | none => simp [hStep] at hChk'
                  | some tup =>
                      rcases tup with ⟨st', fs', opsRest⟩
                      simp only [hStep] at hChk'
                      exact hNoRelocStep st' fs' opsRest hStep hChk'

private theorem checkMmapFixedBlocksAux_getElem?
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkMmapFixedBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (b : V4Block), bs[i]? = some b →
        ∃ h : Arm64AtomBlockHint, hs[i]? = some h ∧
          checkMmapFixedBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true
  | [], [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp [checkMmapFixedBlocksAux] at h
  | [], _ :: _, h, _, _, _ => by simp [checkMmapFixedBlocksAux] at h
  | h0 :: hs, b0 :: bs, hChk, 0, b, hEq => by
      simp only [checkMmapFixedBlocksAux, Bool.and_eq_true] at hChk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hEq
      subst hEq
      exact ⟨h0, rfl, hChk.1⟩
  | _ :: hs, _ :: bs, hChk, i + 1, b, hEq => by
      simp only [checkMmapFixedBlocksAux, Bool.and_eq_true] at hChk
      exact checkMmapFixedBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots
        hs bs hChk.2 i b hEq

private theorem mmapFixed_lower_l1
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded mmapAtom pl)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (tp : BitVec 64) (rb : MachineRegs) (cap : Nat)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (post tailPost : List Val → SepProp)
    (hSp0Al : rb.sp.toNat % 16 = 0) (hCap : 64 ≤ cap)
    (hVmWait : ∀ ab spec, (envCtx ab).calls 0 0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__vm_wait") (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hSyscallRet : ∀ ab spec, (envCtx ab).calls 1 3 spec →
      ∃ specRaw : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes [{ size := 16, align := 8 }] ab ∗ specRaw.pre args)) ∧
        (∀ args rets, specRaw.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
          (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) specRaw)))
    (hSvcCalls : ∀ ab (desc : MuslSvcCallDesc) (spec : V4CallSpec SepProp),
      desc ∈ mmapFixed_hints.svcCalls → desc.exiting = false →
      (envCtx ab).calls desc.sym desc.ccId spec →
      ∀ (pc0 : BitVec 64) (rb1 : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb1 ∗ tpidrOwn .discarded tp0 ∗
            spec.pre (desc.argLocs.map (Arm64Loc.readMachineRegs rb1)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb1 with x0 := r } ∗
              spec.post (desc.argLocs.map (Arm64Loc.readMachineRegs rb1)) [.int .w64 r])) :
    let ab : AllocaId → BitVec 64 := fun _ => rb.sp - 16#64
    Reaches onExit (pl.atomAddr mmapAtom.id)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes mmapFixed_l1.allocas ab -∗
          wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l1 ab
            (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc6_1 rb))) ∗
        tpidrOwn .discarded tp)
      (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (post (readCallConvRets cc6_1 rb') ∨ₛ tailPost (readCallConvRets cc6_1 rb'))) ∗
        tpidrOwn .discarded tp) := by
  intro ab
  have hCodeM : ctx ⊢ CodeAtomLoaded mmapMaskAtom (mmapFixedMaskPl pl) :=
    Entails.trans hCode (mmapFixed_codeAtom_mask pl)
  have hVenM : ctx ⊢ AtomVeneersLoaded mmapMaskAtom (mmapFixedMaskPl pl) :=
    Entails.trans (ctx_entails_emp ctx) (mmapFixed_veneers_mask pl hven_ret hven_vw)
  refine Reaches.mono_pre (P' := ⌜64 ≤ rb.sp.toNat⌝ ∗
      ((ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 64#64) (cap - 64) ∗
        freeSlotsRes rb.sp [-64, -56, -48, -40, -32, -24] ∗
        allocaRes mmapFixed_l1.allocas ab ∗
        (allocaRes mmapFixed_l1.allocas ab -∗
          wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l1 ab
            (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc6_1 rb))) ∗
        tpidrOwn .discarded tp)) ?_ ?_
  · refine Entails.trans (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (mmapFixed_stack_split hCap))))) ?_
    sep_perm
  refine Reaches.pure_left fun hSp64 => ?_
  let retTarget : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗
      (post (readCallConvRets cc6_1 rb') ∨ₛ tailPost (readCallConvRets cc6_1 rb'))) ∗
    tpidrOwn .discarded tp
  let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
  refine reaches_of_wpAtEff_erased (post := retTarget) ?_
  let Φ : BlockId → List Val → SepProp := fun b vs =>
    ∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc,
      ∀ₛ tr : List (AsmCore.Effect RegWidth), ∀ₛ s : _root_.Arm64.State,
      ⌜mmapFixed_hints.blocks[b]? = some bh ∧ MmapFixedFsCompat rb fs⌝ -∗
      (l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
       L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs.withSpOffset bh.spOff)
         bh.entryLocs bh.saved bh.retState vs.reverse tr s ∗
       StackBelow (rb.sp - 64#64) (cap - 64) ∗
       freeSlotsRes rb.sp bh.freeSlots) -∗
      WpAtEff (fun out _ => onExit out) (pl.atomAddr mmapAtom.id + BitVec.ofNat 64 bh.off) innerTarget
  have hIndStep : ∀ (b : BlockId) (vs : List Val),
      wpBlockStep arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l1 ab
        (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
    intro b vs
    simp only [Φ, wpBlockStep, v4_pure]
    apply sepForall_intro; intro bh
    apply sepForall_intro; intro fs
    apply sepForall_intro; intro tr
    apply sepForall_intro; intro s
    apply sepImp_intro
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun ⟨hBh, hCompat⟩ => ?_)
    apply sepImp_intro
    cases hBlk : mmapFixed_l1.blocks[b]? with
    | none =>
        simp only []
        exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | some blk =>
        have hEmit : arm64V4Arch.emitLeak .erased (.blockEntry b) = emp := rfl
        have hBlkUnf :
            (arm64V4Arch.logic.sepConj (arm64V4Arch.emitLeak .erased (.blockEntry b))
              (wpOps arm64V4Arch .erased (envCtx ab) { tlsBase := tp } ab (fun out _ => onExit out)
                blk.ops vs.reverse fun env' =>
                  wpTerm arm64V4Arch .erased (envCtx ab) b Φ
                    (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
                    (fun rets => |==> tailPost rets) blk.term env')) =
            wpOps arm64V4Arch .erased (envCtx ab) { tlsBase := tp } ab (fun out _ => onExit out)
              blk.ops vs.reverse (fun env' =>
                wpTerm arm64V4Arch .erased (envCtx ab) b Φ
                  (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
                  (fun rets => |==> tailPost rets) blk.term env') := by
          rw [v4_sepConj, hEmit, emp_sepConj]
        dsimp only
        rw [hBlkUnf]
        have ⟨bh', hBh', hBlkOk⟩ := checkMmapFixedBlocksAux_getElem? mmapMaskAtom muslCcTable cc6_1
          mmapFixed_hints (mcfgOfBase 0#64 mmapFixed_l1.entry mmapFixed_hints.blocks)
          [-64, -56, -48, -40, -32, -24] mmapFixed_hints.blocks mmapFixed_l1.blocks
          mmapFixed_cert1 b blk hBlk
        rw [hBh] at hBh'; injection hBh' with hEq; subst hEq
        unfold checkMmapFixedBlock at hBlkOk
        cases hDead : bh.dead with
        | true =>
            simp only [hDead, ↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
            rcases hBlkOk with ⟨hOpsNil, hTermUnr⟩
            cases hT : blk.term <;> simp [hT] at hTermUnr
            rw [hOpsNil]
            simp only [wpOps, wpTerm, v4_pure]
            exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
        | false =>
            simp only [hDead, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq] at hBlkOk
            rcases hBlkOk with ⟨⟨hOffAl, hOffBnd⟩, hInsnsOk⟩
            have hBlockSim := checkMmapFixedBlockInsns_sound (pl := pl) (ctx := ctx)
              (onExit := onExit) (envCtx := envCtx ab) (tp := tp) (rb0 := rb) (cap := cap)
              (blkId := b) (term := blk.term)
              (post := fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
              (tailPost := fun rets => |==> tailPost rets)
              (jump := Φ) (cont := innerTarget)
              hSp0Al hCap hSp64 hCodeM hVenM hndef_vw
              (hVmWait ab) (hSyscallRet ab) (hSvcCalls ab)
              (fun pc' rb2 hPc2 hPres2 => by
                dsimp only [innerTarget, retTarget]
                refine Entails.trans (by sep_perm :
                  (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ (|==> tailPost (readCallConvRets cc6_1 rb2)) ∗
                    tpidrOwn .discarded tp) ⊢
                  (|==> tailPost (readCallConvRets cc6_1 rb2)) ∗
                    (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp)) ?_
                refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
                refine Entails.trans (by sep_perm :
                  (tailPost (readCallConvRets cc6_1 rb2) ∗ regsOwn rb2 ∗ StackBelow rb.sp cap ∗
                    tpidrOwn .discarded tp) ⊢
                  (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc6_1 rb2)) ∗
                    tpidrOwn .discarded tp) ?_
                refine sepConj_mono_left _ (pure_sepConj_intro_left hPc2 ?_)
                refine Entails.trans ?_ (sepExists_intro _ rb2)
                refine pure_sepConj_intro_left hPres2 ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
              (fun tgt tgtArgs bhT fsT trT sT _ hBhT hCompatT => by
                dsimp only [Φ]
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _
                    (Entails.trans (sepForall_elim _ bhT)
                      (Entails.trans (sepForall_elim _ fsT)
                        (Entails.trans (sepForall_elim _ trT)
                          (sepForall_elim _ sT)))))))) ?_
                have hElimPure : ∀ (φ : Prop) (Q : SepProp), φ → (⌜φ⌝ -∗ Q) ⊢ Q := fun _ _ hp =>
                  Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                    (Entails.trans (sepConj_mono_right _ (pure_intro hp)) (sepImp_mp _ _))
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (hElimPure _ _ ⟨hBhT, hCompatT⟩))))) ?_
                have hPullImp : ∀ A B C D E : SepProp,
                    (A ∗ B ∗ C ∗ D ∗ E) ⊢ (E ∗ (A ∗ B ∗ C ∗ D)) :=
                  fun _ _ _ _ _ => by sep_perm
                exact Entails.trans (hPullImp _ _ _ _ _) (sepImp_mp _ _))
              bh.insnsLen bh.off
              { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                retState := bh.retState, spills := mmapFixed_hints.spills }
              bh.freeSlots blk.ops fs vs.reverse tr s hOffAl hOffBnd hCompat hInsnsOk
            have hAbFs : fs.ab = ab := hCompat.2.2.1
            rw [hAbFs] at hBlockSim
            exact Entails.trans (by sep_perm) hBlockSim
  have hWpInd := wpBlockTerm_ind arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l1 ab
    (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
    (fun rets => |==> tailPost rets)
    (fun out _ => onExit out) Φ hIndStep 0 (readCallConvArgs cc6_1 rb)
  -- Initial state at block 0
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
      savedPreserved := Arm64Loc.readMachineRegs rb }
  have hCompat0 : MmapFixedFsCompat rb fs0 := by
    refine ⟨rfl, rfl, rfl, fun l _ => ?_, fun l => arm64Loc_readMachineRegs_ty rb l⟩
    cases l <;> rfl
  have hRb0Eq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
  have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
    intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
  have hS0Sp : s0.sp = rb.sp := by
    have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
  have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
  have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      [(.x 5, 0), (.x 4, 1), (.x 3, 2), (.x 2, 3), (.x 1, 4), (.x 0, 5)]
      (readCallConvArgs cc6_1 rb).reverse s0 := by
    have hNodup : cc6_1.argLocs.Nodup := by decide
    have hMapEq : cc6_1.argLocs.map (Arm64Loc.readLoc s0) = readCallConvArgs cc6_1 rb := by
      apply List.map_congr_left; intro l _; exact hS0Read l
    exact @LocMap.envMatches_ofParams _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      cc6_1.argLocs (readCallConvArgs cc6_1 rb) s0 hNodup hMapEq
  have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp arm64L0Machine fs0 vmSavedInReg s0 :=
    PreservedMap.of_preservedMatch arm64L0Machine cc6_1 fs0 s0 (fun l _ _ => hS0Read l)
  have hEntryRet : (emp : SepProp) ⊢ retAddrRes arm64L0Machine cc6_1 fs0 .inReg s0 := by
    simp only [retAddrRes, l0_readLoc, l0_lrLoc, v4_pure, cc6_1]
    have hX30 : Arm64Loc.readLoc s0 .x30 = .int .w64 rb.x30 := by rw [hS0Read]; rfl
    exact pure_intro hX30
  have hEntryStepRel : (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs0.withSpOffset 0)
        [(.x 5, 0), (.x 4, 1), (.x 3, 2), (.x 2, 3), (.x 1, 4), (.x 0, 5)]
        vmSavedInReg .inReg (readCallConvArgs cc6_1 rb).reverse [] s0 := by
    have hFs0 : fs0.withSpOffset 0 = fs0 := rfl
    rw [hFs0]
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, v4_sepConj, v4_pure]
    refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
    · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
    · have hState0 : arm64StateOwn s0 = (regsOwn rb ∗ tpidrOwn .discarded tp) := by
        simp [arm64StateOwn, hRb0Eq, hS0Tls]
      rw [hState0]
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (sepConj_mono hEntrySaved hEntryRet)))))
  have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx arm64L0Machine .erased (effErased ∗ ctx) := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased, v4_sepConj, v4_pers]
    exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
      (Entails.of_eq (sepConj_emp _).symm)
  refine Entails.trans ?_ wpAtEff_bupd_post
  let bh0 : Arm64AtomBlockHint :=
    { off := 0, insnsLen := 4,
      entryLocs := [(.x 5, 0), (.x 4, 1), (.x 3, 2), (.x 2, 3), (.x 1, 4), (.x 0, 5)],
      spOff := 0, saved := vmSavedInReg, retState := .inReg,
      freeSlots := [-64, -56, -48, -40, -32, -24], dead := false }
  have hBh0 : mmapFixed_hints.blocks[0]? = some bh0 := rfl
  have hAddr0 : pl.atomAddr mmapAtom.id + BitVec.ofNat 64 0 = pl.atomAddr mmapAtom.id := by bv_omega
  rw [← hAddr0]
  refine Entails.trans
    (Q := l1Ctx arm64L0Machine .erased (effErased ∗ ctx) ∗
      L1StepRel arm64L0Machine .erased { tlsBase := tp } cc6_1 (fs0.withSpOffset 0)
        [(.x 5, 0), (.x 4, 1), (.x 3, 2), (.x 2, 3), (.x 1, 4), (.x 0, 5)]
        vmSavedInReg .inReg (readCallConvArgs cc6_1 rb).reverse [] s0 ∗
      StackBelow (rb.sp - 64#64) (cap - 64) ∗
      freeSlotsRes rb.sp [-64, -56, -48, -40, -32, -24] ∗
      Φ 0 (readCallConvArgs cc6_1 rb)) ?_ ?_
  · refine Entails.trans
      (Q := (effErased ∗ ctx) ∗ (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        StackBelow (rb.sp - 64#64) (cap - 64) ∗
        freeSlotsRes rb.sp [-64, -56, -48, -40, -32, -24] ∗
        (allocaRes mmapFixed_l1.allocas ab ∗
         (allocaRes mmapFixed_l1.allocas ab -∗
           wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l1 ab
             (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ post rets))
             (fun rets => |==> tailPost rets)
             (fun out _ => onExit out) (readCallConvArgs cc6_1 rb))))
      (by sep_perm) ?_
    refine sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact Entails.trans (sepImp_mp_symm _ _) hWpInd
  · dsimp only [Φ]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _
        (Entails.trans (sepForall_elim _ bh0)
          (Entails.trans (sepForall_elim _ fs0)
            (Entails.trans (sepForall_elim _ [])
              (sepForall_elim _ s0)))))))) ?_
    have hElimPure : ∀ (φ : Prop) (Q : SepProp), φ → (⌜φ⌝ -∗ Q) ⊢ Q := fun _ _ hp =>
      Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro hp)) (sepImp_mp _ _))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (hElimPure _ _ ⟨hBh0, hCompat0⟩))))) ?_
    have hPullImp : ∀ A B C D E : SepProp,
        (A ∗ B ∗ C ∗ D ∗ E) ⊢ (E ∗ (A ∗ B ∗ C ∗ D)) :=
      fun _ _ _ _ _ => by sep_perm
    exact Entails.trans (hPullImp _ _ _ _ _) (sepImp_mp _ _)

public section

/-- Generic V4 WP theorem for `mmapAtom` on the `MAP_FIXED` path (`flags = 0x32`, `prot = 0`,
    calling `bl __vm_wait` + `svc #0` SYS_mmap + tail-call `b __syscall_ret`), verified against
    `mmapFixed_l2` via kernel-checked Cert 1 (`checkMmapFixedBlocksAux`) + Cert 2 (`checkRaise`). -/
theorem mmap_fixed_v4_generic {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (abiSpec : AbiSpec) (φ : MachineRegs → Prop)
    (preR postR : MachineRegs → SepProp)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt mmapAtom.id 0xac = none)
    (hven_ret : pl.veneerAt mmapAtom.id 0x78 = none)
    (hStack : 64 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb, abiSpec.pre rb ⊢ ⌜φ rb⌝ ∗ preR rb)
    (hFacts : ∀ rb, φ rb →
      MMAP_MIN_ADDR ≤ rb.x0.toNat ∧
      rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
      rb.x2.truncate 32 = 0#32 ∧
      rb.x3.truncate 32 = 0x32#32 ∧
      rb.x4.truncate 32 = 0xffffffff#32 ∧
      rb.x5 = 0#64)
    (hNoTpidrPre : ∀ rb, φ rb → SepNoTpidr (preR rb))
    (hNoTpidrPost : ∀ rb, φ rb → SepNoTpidr (postR rb))
    (hPost : ∀ rb rb', φ rb → (⌜rb'.x0 = rb.x0⌝ ∗ postR rb) ⊢ abiSpec.post rb rb')
    (hSvc : ∀ (pc0 : BitVec 64) (rb rbEntry : MachineRegs),
      pc0.toNat % 4 = 0 → φ rbEntry →
      rb.x8 = 222#64 → rb.x0 = rbEntry.x0 → rb.x1 = rbEntry.x1 →
      rb.x2 = 0#64 → rb.x3 = 0x32#64 → rb.x4 = -1#64 → rb.x5 = 0#64 →
      Reaches onExit pc0
        (codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗ regsOwn rb ∗ preR rbEntry)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := rbEntry.x0 } ∗ postR rbEntry)) :
    AbiCallOk onExit (pl.atomAddr mmapAtom.id)
      (CodeAtomLoaded mmapAtom pl ∗
        (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl))
      abiSpec := by
  let ctx := CodeAtomLoaded mmapAtom pl ∗
    (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
  let svcSpec (rbE : MachineRegs) : V4CallSpec SepProp :=
    { cc := 1
      pre := fun args =>
        ⌜φ rbE ∧ args = [.int .w64 222#64, .int .w64 rbE.x0, .int .w64 rbE.x1,
          .int .w64 0#64, .int .w64 0x32#64, .int .w64 (-1#64), .int .w64 0#64]⌝ ∗ preR rbE
      post := fun _ rets => ⌜rets = [.int .w64 rbE.x0]⌝ ∗ postR rbE }
  let retWithAlloca (ab : AllocaId → BitVec 64) : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args => |==> (allocaRes [{ size := 16, align := 8 }] ab ∗ syscallRet_ok_v4Spec.pre args)
      post := fun args rets => syscallRet_ok_v4Spec.post args rets }
  let envCtx (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 0 ∧ spec = dummyNoop_v4Spec) ∨
        (sym = 1 ∧ cc = 3 ∧ spec = retWithAlloca ab) ∨
        (sym = 2 ∧ cc = 1 ∧ ∃ rbE, spec = svcSpec rbE)
      callsInd := fun _ _ _ => False }
  intro rb cap hsp hcap
  refine Reaches.mono_pre (P' := ⌜φ rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb)) ?_ ?_
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
    dsimp only [ctx]; sep_perm
  refine Reaches.pure_left fun hφ => ?_
  haveI : SepNoTpidr (preR rb) := hNoTpidrPre rb hφ
  haveI : SepNoTpidr (postR rb) := hNoTpidrPost rb hφ
  let postAbi : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ (⌜rb'.x0 = rb.x0⌝ ∗ postR rb)
  refine Reaches.mono_post (fun pc' => (by
    dsimp only [postAbi]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb' hφ))) :
    postAbi pc' ⊢ _)) ?_
  refine reaches_elim_tpidr_discarded (P := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preR rb)
    (post := postAbi) ?_
  intro tp
  have hLowerL1 := mmapFixed_lower_l1 (onExit := onExit) pl ctx (sepConj_elim_left _ _)
    hndef_vw hven_ret hven_vw tp rb cap envCtx
    (fun rets => ⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb)
    (fun rets => ⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb)
    hsp (Nat.le_trans hStack hcap)
    (fun ab spec hc => by
      rcases hc with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact fnSpecAt_vmWait (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)) hsym_vw
      · cases h0
      · cases h0)
    (fun ab spec hc => by
      rcases hc with ⟨h1, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h1, _, _⟩
      · cases h1
      · refine ⟨syscallRet_ok_v4Spec, fun _ => Entails.refl _, fun _ _ => Entails.refl _, ?_⟩
        exact fnSpecAt_syscallRetOk (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)) hsym_ret
      · cases h1)
    (fun ab desc spec hDescMem _ hc pc0 rb1 tp0 hpc => by
      simp only [mmapFixed_hints, List.mem_singleton] at hDescMem
      subst hDescMem
      rcases hc with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨_, _, rbE, rfl⟩
      · cases h2
      · cases h2
      · dsimp only [svcSpec]
        refine Reaches.mono_pre (P' := ⌜φ rbE ∧
            [Val.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1, .int .w64 rb1.x2,
             .int .w64 rb1.x3, .int .w64 rb1.x4, .int .w64 rb1.x5] =
              [Val.int .w64 222#64, .int .w64 rbE.x0, .int .w64 rbE.x1,
               .int .w64 0#64, .int .w64 0x32#64, .int .w64 (-1#64), .int .w64 0#64]⌝ ∗
          (ctx ∗ codeAt pc0 (Arm64.leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb1 ∗ tpidrOwn .discarded tp0 ∗ preR rbE)) (by
              simp only [List.map, Arm64Loc.readMachineRegs, MachineRegs.readGpr]; sep_perm) ?_
        refine Reaches.pure_left fun ⟨hφE, hargs⟩ => ?_
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        rcases hargs with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5⟩
        refine svc_reaches_frame_tpidr (Q := fun r => ⌜[Val.int .w64 r] = [.int .w64 rbE.x0]⌝ ∗ postR rbE) ?_
        refine Reaches.mono_post (fun pc' => sepConj_mono_right _ ?_)
          (hSvc pc0 rb1 rbE hpc hφE hx8 hx0 hx1 hx2 hx3 hx4 hx5)
        refine Entails.trans ?_ (sepExists_intro _ rbE.x0)
        exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _)))
  dsimp only at hLowerL1
  let ab : AllocaId → BitVec 64 := fun _ => rb.sp - 16#64
  -- Cert 2 refinement: `mmapFixed_l2` refines `mmapFixed_l1`
  have hRef : FnRefinesTerm arm64V4Arch .erased (emp : SepProp) (inferInstance : SepPersistent emp)
      mmapFixed_l2 mmapFixed_l1 :=
    checkRaise_sound_term arm64V4Arch .erased (emp : SepProp) (inferInstance : SepPersistent emp)
      mmapFixed_l1 mmapFixed_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      mmapFixed_cert2
  -- Prove the L2 WP on `mmapFixed_l2`
  have hWpL2 :
      (preR rb ∗ allocaRes mmapFixed_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } mmapFixed_l2 ab
        (fun rets => |==> (allocaRes mmapFixed_l2.allocas ab ∗ (⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb)))
        (fun rets => |==> (⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb))
        (fun out _ => onExit out) (readCallConvArgs cc6_1 rb) := by
    obtain ⟨hmin, hlim, hprot, hflg, hfd, hoff⟩ := hFacts rb hφ
    have hlen_lim : rb.x1.toNat ≤ USER_VA_LIMIT := by
      have hle : rb.x1.toNat ≤ Arm64.pageAlignUp rb.x1.toNat := by unfold Arm64.pageAlignUp PAGE_SIZE; omega
      omega
    have ⟨hlt_err, hne0, _⟩ := Pure.user_va_mmap_facts hmin
      (Nat.le_trans (Nat.le_add_right _ _) hlim)
    rw [readCallConvArgs_cc6_1]
    dsimp only [mmapFixed_l2, wpFnTerm]
    simp only [allocaRes, allocaResAux]
    refine Entails.trans (by sep_perm :
      (preR rb ∗ ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ⊢
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ (ptsToUninit (ab 0) 16 ∗ preR rb)) ?_
    refine pure_sepConj_elim_left fun hab16 => ?_
    -- Block 0: check `off & 0xfff != 0`
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    have hOffOk : evalCmpPred .ne .w64 (evalBinOp .and .w64 rb.x5 0xfff#64) 0#64 = false := by
      rw [hoff]; decide
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by dsimp_env; exact hOffOk) ?_
    -- Block 1: check `len > 0x7ffffffffffffffe`
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by dsimp_env; exact ugt_off_max_false hlen_lim) ?_
    -- Block 2: check `MAP_FIXED` bit 4 (TAKEN -> Block 8!)
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    have hFixedT :
        evalCmpPred .ne .w64 (evalBinOp .and .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x10#64) 0#64 = true := by
      rw [hflg]; decide
    dsimp only [wpOps]
    refine wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by dsimp_env; exact hFixedT) ?_
    -- Block 8: spill `x1, x5` to `ab 0`, `bl __vm_wait`, reload `x1, x5`, `b 3`
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    have hSplit16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
      have h16 : (16 : Nat) = 8 + 8 := rfl
      rw [h16, ptsToUninit_add (by omega)]
    rw [hSplit16]
    refine Entails.trans (by sep_perm :
      ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗ preR rb) ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ preR rb) ?_
    wp_erased_pure
    refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := ab 0) ?_ ?_
    · dsimp_env
    dsimp_env
    rw [val_encodeLE_w64]
    change (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ preR rb) ⊢ _
    wp_erased_pure
    refine Entails.trans (by sep_perm :
      (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ preR rb) ⊢
      ptsToUninit (ab 0 + 8#64) 8 ∗ ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ preR rb) ?_
    refine wpOps_store_uninit_erased (A := arm64V4Arch) (w := .w64) (a := ab 0 + 8#64) ?_ ?_
    · dsimp_env
    dsimp_env
    rw [val_encodeLE_w64]
    change (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ∗
      ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ preR rb) ⊢ _
    -- Lift the 2-slot spill alloca + `preR rb` into `Shallow` `WorldState SepProp`
    let o0 : Origin := ⟨.mut, ⟨ab 0, 8⟩⟩
    let o1 : Origin := ⟨.mut, ⟨ab 0 + 8#64, 8⟩⟩
    let stSpill : MemState := memState2 o0 (Arm64.leBytes64 rb.x1) o1 (Arm64.leBytes64 rb.x5)
    let wSpill : WorldState SepProp := ⟨stSpill, preR rb⟩
    have hWsSpill : wSpill.mem.WellSized := by
      refine memStateOfEntries_wellSized _ fun i o bs hi => ?_
      match i with
      | 0 => simp at hi; rcases hi with ⟨rfl, rfl⟩; rfl
      | 1 => simp at hi; rcases hi with ⟨rfl, rfl⟩; rfl
      | _ + 2 => simp at hi
    have hNw0 : o0.ext.NoWrap := by
      show (ab 0).toNat + 8 ≤ 2 ^ 64; omega
    have hNw1 : o1.ext.NoWrap := by
      show (ab 0 + 8#64).toNat + 8 ≤ 2 ^ 64
      have h8 : (ab 0 + 8#64).toNat = (ab 0).toNat + 8 := by
        rw [BitVec.toNat_add]; change ((ab 0).toNat + 8) % 2 ^ 64 = _; omega
      omega
    refine Entails.trans (by
      change (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ∗
        ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ preR rb) ⊢
        ((ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗
          ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ∗ emp) ∗ preR rb) ∗ emp
      sep_perm :
      (ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ∗
        ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗ preR rb) ⊢
      (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wSpill ∗ emp)) ?_
    refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := wSpill)
      (spec := dummyNoop_v4Spec)
      (F' := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wSpill)
      (hCall := Or.inl ⟨rfl, rfl, rfl⟩)
      (hPre := by
        dsimp only [dummyNoop_v4Spec]; dsimp_env
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) ?_
        exact sepConj_mono_left _ (pure_intro trivial))
      fun rets => ?_
    dsimp only [dummyNoop_v4Spec]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    dsimp only [List.reverse_nil, List.nil_append]
    refine Entails.trans (by sep_perm :
      Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wSpill ⊢
      Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wSpill ∗ emp) ?_
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := wSpill)
      (oid := 0) (o := o0) (off := 0) (hO := rfl) (hNw := hNw0) (hWs := hWsSpill)
      (hAddr := by simp [envGet, Val.as64, o0, BitVec.add_zero]) (hBnd := Nat.le_refl 8) ?_
    have hLoad0 : wSpill.mem.loadVal .w64 ⟨0, 0, MemW.w64.bytes⟩ = .int .w64 rb.x1 := by
      simp only [MemState.loadVal, MemState.readSlice, wSpill, stSpill, memState2, memStateOfEntries,
        MemW.bytes, List.getElem?_cons_zero, List.drop_zero]
      rw [List.take_of_length_le (by simp), val_decodeLE_w64]
    rw [hLoad0]
    wp_erased_pure
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := wSpill)
      (oid := 1) (o := o1) (off := 0) (hO := rfl) (hNw := hNw1) (hWs := hWsSpill)
      (hAddr := by simp [envGet, Val.as64, evalBinOp, o1, BitVec.add_zero]) (hBnd := Nat.le_refl 8) ?_
    have hLoad1 : wSpill.mem.loadVal .w64 ⟨1, 0, MemW.w64.bytes⟩ = .int .w64 rb.x5 := by
      simp only [MemState.loadVal, MemState.readSlice, wSpill, stSpill, memState2, memStateOfEntries,
        MemW.bytes, List.getElem?_cons_succ, List.getElem?_cons_zero, List.drop_zero]
      rw [List.take_of_length_le (by simp), val_decodeLE_w64]
    rw [hLoad1]
    dsimp only [wpOps]
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    -- Block 3: `sxtw` prot/flags/fd, `svc #0` SYS_mmap, check return value
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    wp_erased_pure
    have hAddrEq : evalBinOp .or .w64 0#64 (evalBinOp .or .w64 0#64 rb.x0) = rb.x0 := by
      simp [evalBinOp, BitVec.zero_or]
    have hProtExt :
        evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x2.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = 0#64 :=
      evalBinOp_sxtw32_zext rb.x2 0#32 hprot
    have hFlgExt :
        evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x3.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = 0x32#64 :=
      evalBinOp_sxtw32_zext rb.x3 0x32#32 hflg
    have hFdExt :
        evalBinOp .ashr .w64 (evalBinOp .shl .w64 ((rb.x4.truncate 32).zeroExtend 64) 0x20#64) 0x20#64 = -1#64 :=
      evalBinOp_sxtw32_zext rb.x4 0xffffffff#32 hfd
    refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := wSpill)
      (spec := svcSpec rb)
      (F' := Shallow.interp (L := arm64V4Arch.logic) stSpill)
      (hCall := Or.inr (Or.inr ⟨rfl, rfl, rb, rfl⟩))
      (hPre := by
        dsimp only [svcSpec]; dsimp_env
        rw [hAddrEq, hProtExt, hFlgExt, hFdExt, hoff]
        refine Entails.trans (by
          rw [shallow_interpWorld_sep]; sep_perm :
          (Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep wSpill ∗ emp) ⊢
          preR rb ∗ Shallow.interp (L := arm64V4Arch.logic) stSpill) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hφ, rfl⟩ (Entails.refl _)))
      fun rets => ?_
    dsimp only [svcSpec]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    dsimp only [wpOps]
    refine wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by
        dsimp_env
        have hOr : evalBinOp .or .w64 0#64 rb.x0 = rb.x0 := by simp [evalBinOp, BitVec.zero_or]
        simp [hOr, hne0]) ?_
    -- Block 5: degrade the 16-byte alloca back to `ptsToUninit (ab 0) 16` via `bupd` and tail-call `__syscall_ret`
    dsimp_env
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
    dsimp only [wpOps]
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := retWithAlloca ab) (F := postR rb)
      (hCall := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (hPre := by
        dsimp only [retWithAlloca, syscallRet_ok_v4Spec]; dsimp_env
        have h1 : ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ⊢ |==> ptsToUninit (ab 0) 8 := by
          simpa using ptsTo_uninit_of_full (ab 0) (Arm64.leBytes64 rb.x1)
        have h2 : ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
          simpa using ptsTo_uninit_of_full (ab 0 + 8#64) (Arm64.leBytes64 rb.x5)
        refine Entails.trans (by
          change (postR rb ∗ (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗
            ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5) ∗ emp)) ⊢ _
          sep_perm :
          (postR rb ∗ Shallow.interp (L := arm64V4Arch.logic) stSpill) ⊢
          (ptsTo (ab 0) .full (Arm64.leBytes64 rb.x1) ∗
           ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 rb.x5)) ∗ postR rb) ?_
        refine sepConj_mono_left _ ?_
        refine Entails.trans (Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)) (bupd_mono ?_)
        simp only [allocaRes, allocaResAux]
        rw [← hSplit16]
        refine Entails.trans (by sep_perm :
          ptsToUninit (ab 0) 16 ⊢ (ptsToUninit (ab 0) 16 ∗ emp) ∗ emp) ?_
        exact sepConj_mono (pure_sepConj_intro_left hab16 (Entails.refl _))
          (pure_intro ⟨rb.x0, rfl, hlt_err⟩))
      (fun rets => by
        refine Entails.trans ?_ (bupd_intro _)
        dsimp only [retWithAlloca, syscallRet_ok_v4Spec]; dsimp_env
        exact Entails.refl _)
  -- Combine L2 WP + Cert 2 refinement + Cert 1 lowering!
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hLowerL1)
  · intro pc'
    dsimp only [postAbi]
    refine sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    rw [readCallConvRets_cc6_1]
    refine sepOr_elim ?_ ?_
    · refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = rb.x0 := by simpa using hret
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
    · refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb'.x0 = rb.x0 := by simpa using hret
      exact pure_sepConj_intro_left hx0 (Entails.refl _)
  · refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepImp_intro ?_
    have hRefInst := hRef (envCtx ab) { tlsBase := tp } ab
      (fun rets => |==> (allocaRes mmapFixed_l1.allocas ab ∗ (⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb)))
      (fun rets => |==> (⌜rets = [.int .w64 rb.x0]⌝ ∗ postR rb))
      (fun out _ => onExit out) (readCallConvArgs cc6_1 rb)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (SepPersistent.persistent (P := emp))) ?_
    refine Entails.trans (by sep_perm :
      ((preR rb ∗ allocaRes mmapFixed_l1.allocas ab) ∗ □emp) ⊢
      □emp ∗ (preR rb ∗ allocaRes mmapFixed_l2.allocas ab)) ?_
    exact Entails.trans (sepConj_mono_right _ hWpL2) hRefInst

end -- public section

end VerifiedLibraries.MuslRust.V4
