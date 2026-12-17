/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.GetHandlerSetDecomp
import VerifiedLibraries.MuslRust.Generated.SigactionDecomp

/-!
# `__get_handler_set` and `sigaction` / `__sigaction` (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper`)

Verifies:
- `get_handler_setAtom` (`@[fn_spec "__get_handler_set"]`, `16` bytes, `.jump26` to `memcpy`) via
  ProofLib V4 (`getHandlerSet_l2` + `get_handler_set_lower_l2`), and
- `sigactionAtom` (`@[fn_spec "sigaction"]` and `@[fn_spec "__sigaction"]`, `180` bytes,
  `stackNeed := 224`, covering `QueryNull`, `QueryOldUninit`, `QueryOldOwnUninit`, `QueryOld`,
  `SetNull`, `SetOldUninit`, and `SetOld`) via ProofLib V4 (`sigaction_l2` + `sigaction_lower_l2` +
  `wp_sigaction_delegate`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.GetHandlerSetDecomp
open VerifiedLibraries.MuslRust.Generated.SigactionDecomp

/-! ## 1. `__get_handler_set` (`get_handler_setAtom`, `stackNeed := 0`) -/

public section

/-- Persistent code context required by `__get_handler_set`. -/
@[expose] def getHandlerSetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded get_handler_setAtom pl ∗ CodeAtomLoaded memcpyAtom pl

instance instSepPersistentGetHandlerSetCodeCtx (pl : LinkPlacement) :
    SepPersistent (getHandlerSetCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `__get_handler_set(set)` writing into `ptsToUninit set 8`. -/
@[expose] def getHandlerSetUninitSpec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 8 ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetUninitSpec

/-- Contract for `__get_handler_set(set)` overwriting `ptsTo set .full dstBs` (`dstBs.length = 8`). -/
@[expose] def getHandlerSetSpec (pl : LinkPlacement) (dstBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full dstBs ∗
    MuslSigactionGlobals pl
  post := fun rb rb' =>
    ∃ₛ setBytes : List (BitVec 8),
      ⌜setBytes.length = 8 ∧ rb'.x0 = rb.x0⌝ ∗
      ptsTo rb.x0 .full setBytes ∗
      MuslSigactionGlobals pl

#derive_abi_frames getHandlerSetSpec

end -- public section

private def getHandlerSetUninitV4Spec (pl : LinkPlacement) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    ∃ₛ dst : BitVec 64,
      ⌜args = [.int .w64 dst] ∧ dst.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 8 ∗
      MuslSigactionGlobals pl
  post := fun args rets =>
    ∃ₛ dst : BitVec 64, ∃ₛ setBytes : List (BitVec 8),
      ⌜args = [.int .w64 dst] ∧ rets = [.int .w64 dst] ∧ setBytes.length = 8⌝ ∗
      ptsTo dst .full setBytes ∗
      MuslSigactionGlobals pl

private def memcpyUninit8V4Spec (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ dst src : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 8#64] ∧
        srcBs.length = 8 ∧ dst.toNat + 8 ≤ 2 ^ 64 ∧ src.toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst 8 ∗
      ptsTo src .full srcBs
  post := fun args rets =>
    ∃ₛ dst src len : BitVec 64,
      ⌜args = [.int .w64 dst, .int .w64 src, .int .w64 len] ∧ rets = [.int .w64 dst]⌝ ∗
      ptsTo dst .full srcBs ∗
      ptsTo src .full srcBs

private def getHandlerSetEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s = 0 then pl.atomAddr handler_setAtom.id else 0#64
  calls := fun sym ccId spec =>
    sym = 1 ∧ ccId = 1 ∧ ∃ srcBs : List (BitVec 8), spec = memcpyUninit8V4Spec srcBs
  callsInd := fun _ _ _ => False

private theorem adrp_add_recombine (a : BitVec 64) :
    (a &&& 18446744073709547520#64) + (a &&& 4095#64) = a := by
  bv_solve

private theorem wp_getHandlerSetUninit (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((getHandlerSetUninitV4Spec pl).pre args ∗ allocaRes getHandlerSet_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (getHandlerSetEnvCtx pl) { tlsBase := 0#64 } getHandlerSet_l2 ab
        (fun rets => |==> (allocaRes getHandlerSet_l2.allocas ab ∗
          (getHandlerSetUninitV4Spec pl).post args rets))
        (fun rets => |==> (allocaRes getHandlerSet_l2.allocas ab ∗
          (getHandlerSetUninitV4Spec pl).post args rets))
        (fun out _ => onExit out) args := by
  dsimp only [getHandlerSetUninitV4Spec]
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun dst => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hargs, hdst_nw⟩ => ?_
  subst hargs
  refine Entails.trans (Q := MuslSigactionGlobals pl ∗
      (ptsToUninit dst 8 ∗ allocaRes getHandlerSet_l2.allocas ab)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (by dsimp only [MuslSigactionGlobals]; exact Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hs0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hs1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun unmask => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun eintr => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩ => ?_
  have hmerge_hs :
      (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
       ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1) =
        ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1) := by
    dsimp only [ptsToU32]
    rw [ptsTo_append (by simp only [leBytes32, List.length_cons, List.length_nil]; omega)]
    rfl
  let srcBs : List (BitVec 8) := leBytes32 hs0 ++ leBytes32 hs1
  have hsrc_len : srcBs.length = 8 := rfl
  wp_erased_enter_l2
  wp_erased_steps
  have hrecomb :
      (arm64V4Arch.symAddr (getHandlerSetEnvCtx pl) 0 &&& 18446744073709547520#64) +
        (arm64V4Arch.symAddr (getHandlerSetEnvCtx pl) 0 &&& 4095#64) =
      pl.atomAddr handler_setAtom.id := by
    change (pl.atomAddr handler_setAtom.id &&& 18446744073709547520#64) +
      (pl.atomAddr handler_setAtom.id &&& 4095#64) = _
    exact adrp_add_recombine _
  rw [hrecomb]
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := memcpyUninit8V4Spec srcBs)
    (F := ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
          allocaRes getHandlerSet_l2.allocas ab)
    ⟨rfl, rfl, srcBs, rfl⟩ ?_ fun rets => ?_
  · dsimp only [memcpyUninit8V4Spec, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ dst))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ (pl.atomAddr handler_setAtom.id)))
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsrc_len, hdst_nw, hhs_nw⟩ (Entails.refl _)))
    change _ ⊢ (ptsToUninit dst 8 ∗ ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1)) ∗ _
    rw [← hmerge_hs]
    sep_perm
  · change (_ ∗ _) ⊢ _
    dsimp only [memcpyUninit8V4Spec, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun dst' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun src' => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun _len' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨heq, hrets⟩ => ?_
    have hdst_eq : dst' = dst := by
      have h := List.cons.inj heq
      exact Val.int.inj h.1 |>.2 |> eq_of_heq |>.symm
    have hsrc_eq : src' = pl.atomAddr handler_setAtom.id := by
      have h := List.cons.inj (List.cons.inj heq).2
      exact Val.int.inj h.1 |>.2 |> eq_of_heq |>.symm
    rw [hdst_eq] at hrets ⊢
    rw [hsrc_eq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ dst)
    refine Entails.trans ?_ (sepExists_intro _ srcBs)
    refine pure_sepConj_intro_left ⟨rfl, hrets, hsrc_len⟩ ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
    unfold MuslSigactionGlobals
    refine Entails.trans ?_ (sepExists_intro _ hs0)
    refine Entails.trans ?_ (sepExists_intro _ hs1)
    refine Entails.trans ?_ (sepExists_intro _ unmask)
    refine Entails.trans ?_ (sepExists_intro _ eintr)
    refine pure_sepConj_intro_left ⟨hinv, hhs_al, hhs_nw, hun_al, hei_al⟩ ?_
    change (ptsTo (pl.atomAddr handler_setAtom.id) .full (leBytes32 hs0 ++ leBytes32 hs1) ∗ _) ⊢ _
    rw [← hmerge_hs]
    sep_perm

public section

/-- `get_handler_setAtom` satisfies `getHandlerSetUninitSpec pl`. -/
theorem get_handler_set_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (_hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  have hVen : getHandlerSetCodeCtx pl ⊢ AtomVeneersLoaded get_handler_setAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => by
      have h0c : r.offset = 0x0c := by
        revert r hr hk; decide
      rw [h0c]; exact hven_0c)
  have hLower := getHandlerSet_lowerSound onExit pl (getHandlerSetCodeCtx pl)
    (getHandlerSetEnvCtx pl)
    (by dsimp only [getHandlerSetCodeCtx]; exact sepConj_elim_left _ _)
    hVen
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [getHandlerSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      change some cc3_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc3_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, srcBs, rfl⟩
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero] using by
        rw [hsym_memcpy]
        refine fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0) ?_ ?_
          (AbiCallOk.mono_ctx (ctx := CodeAtomLoaded memcpyAtom pl)
            (by dsimp only [getHandlerSetCodeCtx]; exact sepConj_elim_right _ _)
            (memcpy_uninit_atom_ok onExit pl .full srcBs))
        · intro rb
          have hargs : readCallConvArgs cc3_1 rb =
              [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
          dsimp only [memcpyUninit8V4Spec, memcpyUninitSpec]
          rw [hargs]
          refine sepExists_elim fun dst => sepExists_elim fun src =>
            pure_sepConj_elim_left fun ⟨heq, hlen, hdnw, hsnw⟩ => ?_
          have h1 : dst = rb.x0 := by
            have h := List.cons.inj heq
            exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
          have h2 : src = rb.x1 := by
            have h := List.cons.inj (List.cons.inj heq).2
            exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
          have h3 : rb.x2 = 8#64 := by
            have h := List.cons.inj (List.cons.inj (List.cons.inj heq).2).2
            exact Val.int.inj h.1 |>.2 |> eq_of_heq
          rw [h1] at hdnw ⊢
          rw [h2] at hsnw ⊢
          rw [h3]
          refine pure_sepConj_intro_left ⟨hlen, hdnw, hsnw⟩ ?_
          sep_perm
        · intro rb rb'
          have hargs : readCallConvArgs cc3_1 rb =
              [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
          have hrets : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
          dsimp only [memcpyUninit8V4Spec, memcpyUninitSpec]
          rw [hargs, hrets]
          refine Entails.trans (Q := ⌜rb'.x0 = rb.x0⌝ ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 .full srcBs)) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun hx0 => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb.x0)
          refine Entails.trans ?_ (sepExists_intro _ rb.x1)
          refine Entails.trans ?_ (sepExists_intro _ rb.x2)
          refine pure_sepConj_intro_left ⟨rfl, by rw [hx0]⟩ ?_
          sep_perm)
    (by
      intro desc hMem
      simp only [getHandlerSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simp only [getHandlerSetEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        handler_setAtomId, BitVec.ofInt_ofNat, BitVec.add_zero, ite_true]
      rfl)
  refine abiCallOk_of_v4_noTpidr (v4Spec := getHandlerSetUninitV4Spec pl) (Nat.le_refl 0) ?_ ?_
    hLower (wp_getHandlerSetUninit onExit pl)
  · intro rb
    dsimp only [getHandlerSetUninitSpec, getHandlerSetUninitV4Spec, readCallConvArgs, cc1_1,
      aapcs64CallConv, Arm64Loc.readMachineRegs]
    refine pure_sepConj_elim_left fun hnw => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine pure_sepConj_intro_left ⟨rfl, hnw⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [getHandlerSetUninitSpec, getHandlerSetUninitV4Spec, readCallConvArgs,
      readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
    refine sepExists_elim fun dst => sepExists_elim fun setBytes =>
      pure_sepConj_elim_left fun ⟨hargs, hrets, hlen⟩ => ?_
    have hdst : dst = rb.x0 := by
      have h := List.cons.inj hargs
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hret : rb'.x0 = dst := by
      have h := List.cons.inj hrets
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    subst hdst
    refine Entails.trans ?_ (sepExists_intro _ setBytes)
    exact pure_sepConj_intro_left ⟨hlen, hret⟩ (Entails.refl _)

/-- `get_handler_setAtom` satisfies `getHandlerSetSpec pl dstBs`. -/
theorem get_handler_set_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dstBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr get_handler_setAtom.id)
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getHandlerSetSpec]
  apply Reaches.mono_pre (P' :=
    ⌜dstBs.length = 8 ∧ rb.x0.toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ptsTo rb.x0 .full dstBs ∗
        (getHandlerSetCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ MuslSigactionGlobals pl)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hdst_len, hdst_nw⟩
  have huninit : ptsTo rb.x0 .full dstBs ⊢ |==> ptsToUninit rb.x0 8 := by
    rw [← hdst_len]
    exact ptsTo_uninit_of_full rb.x0 dstBs
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono huninit Entails.rfl) (bupd_frame_r _ _)) ?_
  have hcall :=
    get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c
      rb 0 hsp (Nat.le_refl 0)
  dsimp only [getHandlerSetUninitSpec] at hcall
  refine Reaches.mono_pre ?_ hcall
  sep_cancel

@[fn_spec "__get_handler_set"]
theorem get_handler_set_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetUninitSpec pl) := by
  rw [hsym]
  exact get_handler_set_uninit_atom_ok onExit pl hsym_memcpy hndef_memcpy hven_0c

@[fn_spec "__get_handler_set"]
theorem get_handler_set_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dstBs : List (BitVec 8))
    (hsym : pl.symAddr "__get_handler_set" = pl.atomAddr get_handler_setAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_0c : pl.veneerAt get_handler_setAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__get_handler_set")
      (getHandlerSetCodeCtx pl) (getHandlerSetSpec pl dstBs) := by
  rw [hsym]
  exact get_handler_set_atom_ok onExit pl dstBs hsym_memcpy hndef_memcpy hven_0c

/-! ## 2. `sigaction` & `__sigaction` (`sigactionAtom`, `stackNeed := 224`) -/

/-- Persistent code context required by `sigaction` / `__sigaction`. -/
@[expose] def sigactionCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded sigactionAtom pl ∗ libcSigactionCodeCtx pl

instance instSepPersistentSigactionCodeCtx (pl : LinkPlacement) :
    SepPersistent (sigactionCodeCtx pl) :=
  inferInstanceAs (SepPersistent (_ ∗ _))

/-- Contract for `sigaction(sig, NULL, NULL)` (`stackNeed := 224`). -/
@[expose] def sigactionQueryNullSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryNullSpec.pre
  post := libcSigactionQueryNullSpec.post

#derive_abi_frames sigactionQueryNullSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldUninitSpec : AbiSpec where
  stackNeed := 224
  pre := libcSigactionQueryOldUninitSpec.pre
  post := libcSigactionQueryOldUninitSpec.post

#derive_abi_frames sigactionQueryOldUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` into uninitialized `oldact` slices
    under exclusive `sigActionsOwn acts` (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldOwnUninitSpec (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldOwnUninitSpec acts).pre
  post := (libcSigactionQueryOldOwnUninitSpec acts).post

#derive_abi_frames sigactionQueryOldOwnUninitSpec

/-- Contract for `sigaction(sig, NULL, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
@[expose] def sigactionQueryOldSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionQueryOldSpec oldBs).pre
  post := (libcSigactionQueryOldSpec oldBs).post

#derive_abi_frames sigactionQueryOldSpec

/-- Contract for `sigaction(sig, act, NULL)` (`stackNeed := 224`). -/
@[expose] def sigactionSetNullSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetNullSpec

/-- Contract for `sigaction(sig, act, oldact)` into uninitialized `oldact` slices (`stackNeed := 224`). -/
@[expose] def sigactionSetOldUninitSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).pre
  post := (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs).post

#derive_abi_frames sigactionSetOldUninitSpec

/-- Contract for `sigaction(sig, act, oldact)` overwriting 152-byte `oldBs` (`stackNeed := 224`). -/
@[expose] def sigactionSetOldSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).pre
  post := (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs).post

#derive_abi_frames sigactionSetOldSpec

end -- public section

/-! ## 3. Parameterized ProofLib V4 WP Proof for `sigaction_l2` -/

private theorem ValidMuslSignum.sigaction_v4_conds {sig : BitVec 32} (h : ValidMuslSignum sig) :
    (sig - 1#32).ule 63#32 = true ∧
    (sig - 32#32 == 2#32) = false ∧
    (2#32 : BitVec 32).ule (sig - 32#32) = true ∧
    (sig == 6#32) = false := by
  obtain ⟨hlo, hhi, hne_abrt, _, _, hnon_internal⟩ := h
  simp only [BitVec.ule_iff_le, beq_eq_false_iff_ne]
  have h1le : (1#32 : BitVec 32) ≤ sig := by rw [BitVec.le_def]; change 1 ≤ sig.toNat; omega
  refine ⟨?_, ?_, ?_, hne_abrt⟩
  · rw [BitVec.le_def, BitVec.toNat_sub_of_le h1le]
    change sig.toNat - 1 ≤ 63
    omega
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rcases hnon_internal with hlt32 | hge35
    · rw [BitVec.toNat_sub] at hnat
      change (4294967296 - 32 + sig.toNat) % 4294967296 = 2 at hnat
      omega
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ sig.toNat; omega)] at hnat
      change sig.toNat - 32 = 2 at hnat
      omega
  · rw [BitVec.le_def]
    rcases hnon_internal with hlt32 | hge35
    · rw [BitVec.toNat_sub]
      change 2 ≤ (4294967296 - 32 + sig.toNat) % 4294967296
      omega
    · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ sig.toNat; omega)]
      change 2 ≤ sig.toNat - 32
      omega

private def sigactionDelegateV4Spec
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ x0 x1 x2 : BitVec 64,
      ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2]⌝ ∗ Pre x0 x1 x2
  post := fun args rets =>
    ∃ₛ x0 x1 x2 : BitVec 64,
      ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2] ∧ rets = [.int .w64 0#64]⌝ ∗
      Post x0 x1 x2

private def sigactionDelegateEnvCtx
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym ccId spec =>
    sym = 0 ∧ ccId = 1 ∧ spec = sigactionDelegateV4Spec Pre Post
  callsInd := fun _ _ _ => False

/-- Parameterized V4 WP proof for `sigaction_l2`: verifies that for any `(Pre, Post)` whose
    precondition entails `ValidMuslSignum (x0.truncate 32)`, `sigaction_l2` skips both cold
    branches (`+0x44` invalid signum, `+0x58` `SIGABRT`), delegates to `__libc_sigaction`, and
    returns `0#64`. -/
private theorem wp_sigaction_delegate {onExit : ProcessOutcome → Prop}
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝)
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((sigactionDelegateV4Spec Pre Post).pre args ∗ allocaRes sigaction_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (sigactionDelegateEnvCtx Pre Post) { tlsBase := 0#64 }
        sigaction_l2 ab
        (fun rets => |==> (allocaRes sigaction_l2.allocas ab ∗
          (sigactionDelegateV4Spec Pre Post).post args rets))
        (fun rets => |==> (allocaRes sigaction_l2.allocas ab ∗
          (sigactionDelegateV4Spec Pre Post).post args rets))
        (fun out _ => onExit out) args := by
  dsimp only [sigactionDelegateV4Spec]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun x0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun x1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun x2 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hargs => ?_
  subst hargs
  have hAssert : (Pre x0 x1 x2 ∗ allocaRes sigaction_l2.allocas ab) ⊢
      ⌜ValidMuslSignum (x0.truncate 32)⌝ ∗ (Pre x0 x1 x2 ∗ allocaRes sigaction_l2.allocas ab) :=
    Entails.trans (sepConj_mono_left _ (assert_pure_left (hvalid_pre x0 x1 x2))) (by sep_perm)
  refine Entails.trans hAssert (pure_sepConj_elim_left fun hvalid => ?_)
  obtain ⟨hule, hne2, huge2, hne6⟩ := hvalid.sigaction_v4_conds
  -- Block 0 (+0x00): range check + ccmp
  wp_erased_enter_l2
  wp_erased_steps
  simp only [hule, ↓reduceIte, hne2, huge2, Bool.not_false, Bool.and_self]
  -- Block 1 (+0x20): SIGABRT check (`sig == 6`)
  wp_erased_enter_l2
  wp_erased_steps
  -- Block 2 (+0x2c): call `__libc_sigaction`, trunc/zext `0#64`, ret
  wp_erased_enter_l2
  refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := sigactionDelegateV4Spec Pre Post)
    (F := allocaRes sigaction_l2.allocas ab)
    (postBody := fun rv => ⌜rv = 0#64⌝ ∗ Post x0 x1 x2)
    ⟨rfl, rfl, rfl⟩ ?_ ?_ ?_ fun rv => ?_
  · dsimp only [sigactionDelegateV4Spec, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ x0))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ x1))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ x2))
    exact sepConj_mono_left _ (pure_sepConj_intro_left rfl (Entails.refl _))
  · intro rv
    dsimp only [sigactionDelegateV4Spec, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine sepExists_elim fun y0 => sepExists_elim fun y1 => sepExists_elim fun y2 =>
      pure_sepConj_elim_left fun ⟨heq, hret⟩ => ?_
    have hy0 : y0 = x0 := by
      have h := List.cons.inj heq
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hy1 : y1 = x1 := by
      have h := List.cons.inj (List.cons.inj heq).2
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hy2 : y2 = x2 := by
      have h := List.cons.inj (List.cons.inj (List.cons.inj heq).2).2
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hrv : rv = 0#64 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    subst hy0 hy1 hy2
    exact pure_sepConj_intro_left hrv (Entails.refl _)
  · intro rets hne
    dsimp only [sigactionDelegateV4Spec]
    refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
      pure_sepConj_elim_left fun ⟨_, hret⟩ => ?_
    exact pure_intro (hne 0#64 hret)
  · change ((⌜rv = 0#64⌝ ∗ Post x0 x1 x2) ∗ allocaRes sigaction_l2.allocas ab) ⊢ _
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hrv => ?_
    subst hrv
    wp_erased_steps
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ x0)
    refine Entails.trans ?_ (sepExists_intro _ x1)
    refine Entails.trans ?_ (sepExists_intro _ x2)
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _)

private def mkDelegatedAbiSpec (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (sn : Nat) : AbiSpec where
  stackNeed := sn
  pre := fun rb => Pre rb.x0 rb.x1 rb.x2
  post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Post rb.x0 rb.x1 rb.x2

private theorem sigaction_delegates_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (Pre Post : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (mkDelegatedAbiSpec Pre Post 144))
    (hvalid_pre : ∀ x0 x1 x2, Pre x0 x1 x2 ⊢ ⌜ValidMuslSignum (x0.truncate 32)⌝) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (mkDelegatedAbiSpec Pre Post 224) := by
  have hVenLive : sigactionCodeCtx pl ⊢ AtomLiveVeneersLoaded sigactionAtom sigaction_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hall : ∀ r' ∈ sigactionAtom.relocs, r'.offset = 0x2c ∨
          ∀ b ∈ sigaction_hints.blocks, b.dead = true ∨ r'.offset < b.off ∨
            b.off + 4 * b.insnsLen ≤ r'.offset := by
        decide
      rcases hall r hr with h2c | hdead
      · rw [h2c]; exact hven_2c
      · exfalso
        rcases hLive with ⟨b, hb, hnd, hlo, hhi⟩
        rcases hdead b hb with hd | hlt | hge
        · rw [hd] at hnd; simp at hnd
        · omega
        · omega)
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionDelegateEnvCtx Pre Post) sigaction_cc 224 .sysv sigaction_l2 :=
    (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := sigaction_l2) (fnLo := sigaction_l1)
      (hPers := (inferInstance : SepPersistent (sigactionCodeCtx pl)))
      rfl (Entails.refl _)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased (sigactionCodeCtx pl)
        (inferInstance : SepPersistent (sigactionCodeCtx pl)) sigaction_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch (sigactionCodeCtx pl))
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit sigactionAtom pl
        (sigactionCodeCtx pl) sigaction_ccTable sigaction_cc sigaction_hints sigaction_l1
        (sigactionDelegateEnvCtx Pre Post) 144 (fun _ => 144)
        rfl (fun _ h => h) (by decide)
        (by dsimp only [sigactionCodeCtx]; exact sepConj_elim_left _ _)
        hVenLive sigaction_atom_ok (fun _ _ => Nat.le_refl _)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [sigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          change some cc3_1 = some calleeCc at hCc; cases hCc
          rw [callConvToCallSig?_cc3_1] at hSig; cases hSig
          rcases hCall with ⟨_, _, rfl⟩
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
            BitVec.add_zero] using
            fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 144) rfl (Nat.le_refl 144)
              (fun rb => by
                dsimp only [sigactionDelegateV4Spec, mkDelegatedAbiSpec, readCallConvArgs, cc3_1,
                  aapcs64CallConv, Arm64Loc.readMachineRegs]
                refine sepExists_elim fun y0 => sepExists_elim fun y1 => sepExists_elim fun y2 =>
                  pure_sepConj_elim_left fun heq => ?_
                have hy0 : rb.x0 = y0 := by
                  have h := List.cons.inj heq
                  exact Val.int.inj h.1 |>.2 |> eq_of_heq
                have hy1 : rb.x1 = y1 := by
                  have h := List.cons.inj (List.cons.inj heq).2
                  exact Val.int.inj h.1 |>.2 |> eq_of_heq
                have hy2 : rb.x2 = y2 := by
                  have h := List.cons.inj (List.cons.inj (List.cons.inj heq).2).2
                  exact Val.int.inj h.1 |>.2 |> eq_of_heq
                subst hy0 hy1 hy2
                exact Entails.refl _)
              (fun rb rb' => by
                have hargs : readCallConvArgs cc3_1 rb =
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
                have hrets : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
                dsimp only [sigactionDelegateV4Spec, mkDelegatedAbiSpec]
                rw [hargs, hrets]
                refine pure_sepConj_elim_left fun hx0 => ?_
                refine Entails.trans ?_ (sepExists_intro _ rb.x0)
                refine Entails.trans ?_ (sepExists_intro _ rb.x1)
                refine Entails.trans ?_ (sepExists_intro _ rb.x2)
                exact pure_sepConj_intro_left ⟨rfl, by rw [hx0]⟩ (Entails.refl _))
              (AbiCallOk.mono_ctx (ctx := libcSigactionCodeCtx pl)
                (by dsimp only [sigactionCodeCtx]; exact sepConj_elim_right _ _)
                hcallee)))).forget
  refine abiCallOk_of_v4_noTpidr (v4Spec := sigactionDelegateV4Spec Pre Post) (Nat.le_refl 224) ?_ ?_
    hLower (wp_sigaction_delegate Pre Post hvalid_pre)
  · intro rb
    dsimp only [mkDelegatedAbiSpec, sigactionDelegateV4Spec, readCallConvArgs, cc3_1,
      aapcs64CallConv, Arm64Loc.readMachineRegs]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb rb'
    dsimp only [mkDelegatedAbiSpec, sigactionDelegateV4Spec, readCallConvArgs, readCallConvRets,
      cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
    refine sepExists_elim fun y0 => sepExists_elim fun y1 => sepExists_elim fun y2 =>
      pure_sepConj_elim_left fun ⟨heq, hret⟩ => ?_
    have hy0 : y0 = rb.x0 := by
      have h := List.cons.inj heq
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hy1 : y1 = rb.x1 := by
      have h := List.cons.inj (List.cons.inj heq).2
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hy2 : y2 = rb.x2 := by
      have h := List.cons.inj (List.cons.inj (List.cons.inj heq).2).2
      exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
    have hx0 : rb'.x0 = 0#64 := by
      have h := List.cons.inj hret
      exact Val.int.inj h.1 |>.2 |> eq_of_heq
    subst hy0 hy1 hy2
    exact pure_sepConj_intro_left hx0 (Entails.refl _)

private theorem abiCallOk_pull_exists_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat}
    {Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {α : Type} {Post : α → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (h : AbiCallOk onExit entry ctx
      (mkDelegatedAbiSpec Pre (fun x0 x1 x2 => ∃ₛ a : α, Post a x0 x1 x2) sn)) :
    AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ∃ₛ a : α, ⌜rb'.x0 = 0#64⌝ ∗ Post a rb.x0 rb.x1 rb.x2 } := by
  refine AbiCallOk.conseq (Nat.le_refl sn) (fun _ => by exact Entails.refl _) (fun rb rb' => ?_) h
  dsimp only [mkDelegatedAbiSpec]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun _ => Entails.of_eq (sepConj_comm _ _)

private theorem abiCallOk_push_exists_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat}
    {Pre : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {α : Type} {Post : α → BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := sn
        pre := fun rb => Pre rb.x0 rb.x1 rb.x2
        post := fun rb rb' => ∃ₛ a : α, ⌜rb'.x0 = 0#64⌝ ∗ Post a rb.x0 rb.x1 rb.x2 }) :
    AbiCallOk onExit entry ctx
      (mkDelegatedAbiSpec Pre (fun x0 x1 x2 => ∃ₛ a : α, Post a x0 x1 x2) sn) := by
  refine AbiCallOk.conseq (Nat.le_refl sn) (fun _ => by exact Entails.refl _) (fun rb rb' => ?_) h
  dsimp only [mkDelegatedAbiSpec]
  refine sepExists_elim fun a => ?_
  refine sepConj_mono_right _ (sepExists_intro (fun a => Post a rb.x0 rb.x1 rb.x2) a)

/-! ## 4. Public `sigaction` Atom & Symbol Theorems -/

public section

/-- `sigactionAtom` satisfies `sigactionQueryNullSpec`. -/
theorem sigaction_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  have hcall : AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (mkDelegatedAbiSpec
        (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
        (fun _ _ _ => emp) 144) :=
    AbiCallOk.conseq (spec := libcSigactionQueryNullSpec) (Nat.le_refl 144)
      (fun _ => by exact Entails.refl _)
      (fun _ _ => by dsimp only [mkDelegatedAbiSpec, libcSigactionQueryNullSpec]; sep_perm)
      (libc_sigaction_query_null_sym_ok (onExit := onExit) hsym_libc hsym_ret hven_170)
  have hdel := sigaction_delegates_v4
    (fun x0 x1 x2 => ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 = 0#64⌝)
    (fun _ _ _ => emp) hven_2c hcall
    (fun _ _ _ => pure_elim fun ⟨hv, _, _⟩ => pure_intro hv)
  exact AbiCallOk.conseq (Nat.le_refl 224) (fun _ => by exact Entails.refl _)
    (fun _ _ => by dsimp only [sigactionQueryNullSpec, libcSigactionQueryNullSpec, mkDelegatedAbiSpec]; sep_perm)
    hdel

/-- `sigactionAtom` satisfies `sigactionQueryOldUninitSpec`. -/
theorem sigaction_query_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun _ _ x2 =>
      ∃ₛ oldSa : SigAction,
        ptsTo x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
        ptsTo (x2 + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_query_old_uninit_sym_ok hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionQueryOldOwnUninitSpec acts`. -/
theorem sigaction_query_old_own_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (acts : BitVec 32 → SigAction)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  exact sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
      sigActionsOwn acts ∗
      ptsToUninit x2 16 ∗ ptsToUninit (x2 + 0x88#64) 4)
    (fun x0 _ x2 =>
      sigActionsOwn acts ∗
      ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
        leBytes64 (acts (x0.truncate 32)).mask) ∗
      ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (libc_sigaction_query_old_own_uninit_sym_ok acts
      hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0)
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionQueryOldSpec oldBs`. -/
theorem sigaction_query_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜ValidMuslSignum (x0.truncate 32) ∧ x1 = 0#64 ∧ x2 ≠ 0#64 ∧
        x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
      ptsTo x2 .full oldBs)
    (fun _ _ x2 => ∃ₛ oldSa : SigAction, ptsTo x2 .full (muslWriteOldSigaction oldBs oldSa))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_query_old_sym_ok oldBs hsym_libc hsym_memcpy hsym_ret hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨hv, _⟩ => pure_intro hv))

/-- `sigactionAtom` satisfies `sigactionSetNullSpec`. -/
theorem sigaction_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  exact sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 = 0#64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    (fun x0 x1 _ =>
      (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa)) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs)
    hven_2c
    (libc_sigaction_set_null_sym_ok dqThr dqAct thrByte acts actBs
      hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170)
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, hv⟩ => pure_intro hv.2.1))

/-- `sigactionAtom` satisfies `sigactionSetOldUninitSpec`. -/
theorem sigaction_set_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsToUninit x2 16 ∗
      ptsToUninit (x2 + 0x88#64) 4)
    (fun x0 x1 x2 =>
      ∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo x1 dqAct actBs ∗
        ptsTo x2 .full (leBytes64 (acts (x0.truncate 32)).handler ++
          leBytes64 (acts (x0.truncate 32)).mask) ∗
        ptsTo (x2 + 0x88#64) .full (leBytes32 ((acts (x0.truncate 32)).flags.truncate 32)))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_set_old_uninit_sym_ok dqThr dqAct thrByte acts actBs
        hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, _, hv⟩ => pure_intro hv.2.1))

/-- `sigactionAtom` satisfies `sigactionSetOldSpec`. -/
theorem sigaction_set_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr sigactionAtom.id)
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  exact abiCallOk_pull_exists_post <| sigaction_delegates_v4
    (fun x0 x1 x2 =>
      ⌜x1 ≠ 0#64 ∧ x1.toNat + 152 ≤ 2 ^ 64 ∧ x2 ≠ 0#64 ∧ x2.toNat + 152 ≤ 2 ^ 64 ∧
        oldBs.length = 152 ∧
        ValidMuslSigactionSet (x0.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo x1 dqAct actBs ∗
      ptsTo x2 .full oldBs)
    (fun x0 x1 x2 =>
      ∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions acts (x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo x1 dqAct actBs ∗
        ptsTo x2 .full (muslWriteOldSigaction oldBs (acts (x0.truncate 32))))
    hven_2c
    (abiCallOk_push_exists_post
      (libc_sigaction_set_old_sym_ok dqThr dqAct thrByte acts actBs oldBs
        hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0))
    (fun _ _ _ => Entails.trans (sepConj_elim_left _ _) (pure_elim fun ⟨_, _, _, _, _, hv⟩ => pure_intro hv.2.1))

@[fn_spec "sigaction"]
theorem sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryNullSpec := by
  rw [hsym]
  exact sigaction_query_null_atom_ok onExit pl hsym_libc hsym_ret hven_2c hven_170

@[fn_spec "sigaction"]
theorem sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) sigactionQueryOldUninitSpec := by
  rw [hsym]
  exact sigaction_query_old_uninit_atom_ok onExit pl
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact sigaction_query_old_atom_ok onExit pl oldBs
    hsym_libc hsym_memcpy hsym_ret hven_2c hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170

@[fn_spec "sigaction"]
theorem sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "sigaction"]
theorem sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

@[fn_spec "__sigaction"]
theorem dunder_sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__sigaction" = pl.atomAddr sigactionAtom.id)
    (hsym_libc : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_2c : pl.veneerAt sigactionAtom.id 0x2c = none)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__sigaction")
      (sigactionCodeCtx pl) (sigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_libc hsym_memcpy hsym_eintr hsym_ret hven_2c hven_138 hven_170 hven_1a0

end -- public section

end VerifiedLibraries.MuslRust
