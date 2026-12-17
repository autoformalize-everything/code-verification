/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b
import LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1

/-!
# Bounded & Direct `<spqr::Error as Display>::fmt` Proofs (`Cli.LinkExtProtocol3b`)

Proves `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) in two modes for
`alloc::fmt::format::format_inner`:
1. `bfmt_spqr_error_non_param_ok`: all 15 non-`invalidParams` `spqr::Error` variants on any
   `BoundedFmtVtable` with `71 ≤ rem` (max total formatted output across all 15 variants is `71` B);
2. `direct_spqr_error_invalid_params_ok`: the `.invalidParams msg` variant on any non-failing
   `preRecv → midRecv → postRecv` state triple for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded Reaches
  SepPersistent SepProp StackBelow affine_elim bupd_intro emp emp_sepConj
  pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64
  pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_elim_left sepConj_elim_right
  sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (defaultFmtFlags formatterBytes)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Proofs.Protocol.Placement2 (displayStrSym)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrErrorOwn reaches_pull_pure_4 spqrErrorFmtSym spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement displayRefStrAtom displayRefU32Atom displayRefU64Atom
  encErrRefFmtAtom litEncErr litEpochRange litInvalidParams litKeyJump0 litKeyJump1 litKeyReq
  litKeyTrimmed litSendDec0 litSendDec1 litSerErr serErrRefFmtAtom spqrErrorFmtAtom
  spqrErrorFmtJtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt1 (exec_abi_tail_jump intro_pure_in_tail_pre)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (BoundedFmtVtable bfmtArgSpec)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (
  bfmt_write1_ok fmtStepArgSpec fmtStepWsSpec fmt_write_tpl1_custom_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4b (bfmt_write2_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2b1 (
  directStrDisplaySpec directWriteStrSpec direct_str_display_ok
  runtimeFormatterPadAtom runtimeStrDisplayAtom
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1 (
  bfmt_err_stk bfmt_spqr_error_0_ok display_ref_u32_bfmt_ok display_ref_u64_bfmt_ok
  encoding_error_ref_fmt_bfmt_ok extract1_of_getElem1 extract2_concat formatterBytes_read0
  formatterBytes_read8 liftVt mk_non_param_err_own nat_max_eq nonParamBucket ptsTo_pair32
  ptsTo_pair64 ptsTo_split_extract reaches_congr_pc reaches_pull_exists_4 reaches_with_roData
  reassoc_args2_stack self_off_bound serialize_error_ref_fmt_bfmt_ok stack_off_align8
  stack_off_bound x29_sub16_eq
)
open LibsignalBinary.Generated.Spqr (
  str1_1_offafdAtom str1_1_offb1aAtom str1_1_offb2dAtom str1_1_offb3fAtom
  str1_1_offb51Atom str1_1_offb61Atom str1_1_offb7bAtom str1_1_offba0Atom
)

attribute [local simp] formatterBytes_read0 formatterBytes_read8

/-! ## 1. Bounded `<spqr::Error as Display>::fmt` (Buckets 1 & 2, and Combined 15-Variant Export) -/

set_option hygiene false in
local macro "with_ro" ctxTerm:term:max hcode:ident hro:ident hsub:ident hcodeP:ident hroBd:ident : tactic =>
  `(tactic| refine reaches_with_roData (by sep_rw [Entails.of_eq (pers_dup $ctxTerm)]; sep_perm)
    $hcode $hro fun $hsub $hcodeP $hroBd => ?_)

set_option hygiene false in
local macro "bfmt_err_fmt1_arm" armOff:term:max strAtom:ident lit0:ident venProj:ident
    hspBs:term:max argStack:term:max argBud:term:max argResFn:term:max
    cbAtom:ident cbOkFn:term:max : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hven := hpl.$venProj; have hsp_bs : ptsTo rb.x0 dq bs = _ := $hspBs
    have ⟨hlit1, hlit2⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    have htot_le : List.length $lit0 + $argBud ≤ 71 := by decide
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff)
      (by try rw [BitVec.add_assoc]; rfl) ?_
    sym_steps; rw [x29_sub16_eq, hsp_bs]
    have hstk : 112 + Nat.max $argStack (liftVt vt hsub0).stackNeed ≤ (448 + vt.stackNeed) - 80 := by
      dsimp only [liftVt]; exact bfmt_err_stk (by simp)
    have hfw := bfmt_write1_ok (liftVt vt hsub0) $argStack $argBud $argResFn $strAtom $lit0
      dataPtr (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 48#64)
      (pl.atomAddr (CodeAtom.id $cbAtom)) .full rem (by omega) rfl rfl (by decide)
      (Entails.trans hsub0 hro) hplPh (Entails.trans hsub0 hctxPh)
      (fun fmtPtr0 hfAl hfBd => AbiCallOk.mono_ctx hsub0 ($cbOkFn fmtPtr0 hfAl hfBd))
    sym_call hfw; dsimp only [liftVt]
    sep_rw [Entails.of_eq hsp_bs.symm]; sym_steps; sym_stack_free; sym_ret
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71)
      (r2 := rem - (List.length $lit0 + $argBud)) (by omega)
    have herr := mk_non_param_err_own (dq := dq) hself24 hm trivial
    (try sep_rw [affine_elim (ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes)])
    (try sep_rw [hmono]); sep_rw [herr] <;> (first | exact bupd_intro _ _ (by sep_cancel) | sep_cancel) })

set_option hygiene false in
local macro "bfmt_err_fmt2_arm" armOff:term:max strAtom:ident lit0:ident lit1:ident lit2:term:max
    venProj:ident hspBs:term:max hpairTerm:term:max off0:term:max argStack:term:max
    argBud:term:max argRes0:term:max argRes1:term:max cbAtom:ident cbOk0:term:max
    cbOk1:term:max : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $strAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hven := hpl.$venProj; have hsp_bs : ptsTo rb.x0 dq bs = _ := $hspBs
    have hpair := $hpairTerm
    have ⟨hlit0a, hlit0b⟩ : 1 ≤ List.length $lit0 ∧ List.length $lit0 < 128 := by decide
    have ⟨hlit1a, hlit1b⟩ : 1 ≤ List.length $lit1 ∧ List.length $lit1 < 128 := by decide
    have hlit2b : List.length $lit2 < 128 := by decide
    have htot_le : List.length $lit0 + $argBud + List.length $lit1 + $argBud +
        List.length $lit2 ≤ 71 := by decide
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff)
      (by try rw [BitVec.add_assoc]; rfl) ?_
    sym_steps; rw [x29_sub16_eq, hsp_bs, hpair]
    have hstk : 112 + Nat.max (Nat.max $argStack $argStack) (liftVt vt hsub0).stackNeed ≤
        (448 + vt.stackNeed) - 80 := by
      dsimp only [liftVt]
      rw [show Nat.max $argStack $argStack = $argStack by simp [Nat.max_def]]
      exact bfmt_err_stk (by simp)
    sep_rw [Entails.of_eq (reassoc_args2_stack (rb.sp - 80#64) (rb.x0 + $off0)
      (pl.atomAddr (CodeAtom.id $cbAtom)))]
    have hfw := bfmt_write2_ok (liftVt vt hsub0) $argStack $argStack $argBud $argBud
      $argRes0 $argRes1 $strAtom $lit0 $lit1 $lit2 dataPtr (rb.sp - 80#64 + 16#64)
      (rb.sp - 80#64 + 8#64) (pl.atomAddr (CodeAtom.id $cbAtom)) (rb.sp - 80#64 + 48#64)
      (pl.atomAddr (CodeAtom.id $cbAtom)) .full rem (by omega) rfl rfl (by decide)
      (Entails.trans hsub0 hro) hplPh (Entails.trans hsub0 hctxPh)
      (fun fmtPtr0 hfAl hfBd => AbiCallOk.mono_ctx hsub0 ($cbOk0 fmtPtr0 hfAl hfBd))
      (fun fmtPtr1 hfAl hfBd => AbiCallOk.mono_ctx hsub0 ($cbOk1 fmtPtr1 hfAl hfBd))
    sym_call hfw; dsimp only [liftVt]; sym_steps; sym_stack_free; sym_ret
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71)
      (r2 := rem - (List.length $lit0 + $argBud + List.length $lit1 + $argBud + List.length $lit2))
      (by omega)
    have herr := mk_non_param_err_own (dq := dq) hself24 hm trivial
    sep_rw [Entails.of_eq hpair.symm]; sep_rw [Entails.of_eq hsp_bs.symm]
    (try sep_rw [affine_elim (ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes)])
    (try sep_rw [hmono]); sep_rw [herr] <;> (first | exact bupd_intro _ _ (by sep_cancel) | sep_cancel) })

set_option maxHeartbeats 400000 in
private theorem bfmt_spqr_error_1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hrem : 71 ≤ rem)
    (_hfmtAl : fmtPtr.toNat % 8 = 0) (_hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hb : nonParamBucket err = 1) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hstk_80 : 80 ≤ 448 + vt.stackNeed := by omega
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
  have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by
    rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have harg_al : (rb.sp - 80#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80
  have href48_bd : (rb.sp - 80#64 + 48#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80
  have hbd1 : (rb.x0 + 1#64).toNat + 1 ≤ 2 ^ 64 := self_off_bound hself24
  have hbd4 : (rb.x0 + 4#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
  have hbd8 : (rb.x0 + 8#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
  cases err with
  | keyTrimmed atIdx =>
    bfmt_err_fmt1_arm 0x2b0#64 str1_1_offb51Atom litKeyTrimmed ven_err_2d8
      (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl)
      (32 + Nat.max 160 vt.stackNeed) 10
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq atIdx)
      displayRefU32Atom
      (fun f0 hfAl hfBd => display_ref_u32_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 4#64)
        .full dq atIdx f0 dataPtr (rem - litKeyTrimmed.length) href48_bd hbd4 hfAl hfBd
        (by change 10 ≤ rem - 13; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
  | keyAlreadyRequested atIdx =>
    bfmt_err_fmt1_arm 0x80#64 str1_1_offb61Atom litKeyReq ven_err_a8
      (ptsTo_split_extract 4 4 hlen24 (by decide) hm.2.2 rfl)
      (32 + Nat.max 160 vt.stackNeed) 10
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq atIdx)
      displayRefU32Atom
      (fun f0 hfAl hfBd => display_ref_u32_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 4#64)
        .full dq atIdx f0 dataPtr (rem - litKeyReq.length) href48_bd hbd4 hfAl hfBd
        (by change 10 ≤ rem - 23; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
  | epochOutOfRange ep =>
    bfmt_err_fmt1_arm 0xb8#64 str1_1_offafdAtom litEpochRange ven_err_e0
      (ptsTo_split_extract 8 8 hlen24 (by decide) hm.2.2 rfl)
      (80 + Nat.max 160 vt.stackNeed) 20
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 8#64) ∗ ptsToU64 (rb.x0 + 8#64) dq ep)
      displayRefU64Atom
      (fun f0 hfAl hfBd => display_ref_u64_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 8#64)
        .full dq ep f0 dataPtr (rem - litEpochRange.length) href48_bd hbd8 hfAl hfBd
        (by change 20 ≤ rem - 26; omega) hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
  | encodingDecoding =>
    rcases hm.2.2 with ⟨sub, _hsub_le, hsub_at1⟩
    bfmt_err_fmt1_arm 0x1f8#64 str1_1_offb1aAtom litEncErr ven_err_220
      (ptsTo_split_extract 1 1 hlen24 (by decide) (extract1_of_getElem1 hlen24 hsub_at1) rfl)
      (160 + vt.stackNeed) 55
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 1#64) ∗ ptsToU8 (rb.x0 + 1#64) dq sub)
      encErrRefFmtAtom
      (fun f0 hfAl hfBd => encoding_error_ref_fmt_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 1#64)
        .full dq sub f0 dataPtr (rem - litEncErr.length) href48_bd hbd1 hfAl hfBd
        (by change 55 ≤ rem - 16; omega) hpl hplPh hplEx hctx hctxPh hctxEx)
  | serialization =>
    rcases hm.2.2 with ⟨sub, _hsub_le, hsub_at1⟩
    bfmt_err_fmt1_arm 0x278#64 str1_1_offb2dAtom litSerErr ven_err_2a0
      (ptsTo_split_extract 1 1 hlen24 (by decide) (extract1_of_getElem1 hlen24 hsub_at1) rfl)
      vt.stackNeed 40
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 1#64) ∗ ptsToU8 (rb.x0 + 1#64) dq sub)
      serErrRefFmtAtom
      (fun f0 hfAl hfBd => serialize_error_ref_fmt_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 1#64)
        .full dq sub f0 dataPtr (rem - litSerErr.length) href48_bd hbd1 hfAl hfBd
        (by change 40 ≤ rem - 15; omega) hpl hplEx hctx hctxEx)
  | _ => cases hb

set_option maxHeartbeats 400000 in
private theorem bfmt_spqr_error_2_non_param_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hnp : match err with | .invalidParams _ => False | _ => True)
    (hrem : 71 ≤ rem)
    (_hfmtAl : fmtPtr.toNat % 8 = 0) (_hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (hb : nonParamBucket err = 2) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u32 : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_u64 : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hstk_80 : 80 ≤ 448 + vt.stackNeed := by omega
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
  have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by
    rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have harg_al : (rb.sp - 80#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80
  have harg32_bd : (rb.sp - 80#64 + 16#64).toNat + 32 ≤ 2 ^ 64 := stack_off_bound hsp80
  have href08_bd : (rb.sp - 80#64 + 8#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80
  have href48_bd : (rb.sp - 80#64 + 48#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp80
  have hbd4_4 : (rb.x0 + 4#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
  have hbd8_4 : (rb.x0 + 8#64).toNat + 4 ≤ 2 ^ 64 := self_off_bound hself24
  have hbd8_8 : (rb.x0 + 8#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
  have hbd16_8 : (rb.x0 + 16#64).toNat + 8 ≤ 2 ^ 64 := self_off_bound hself24
  cases err with
  | keyJump ctr atIdx =>
    bfmt_err_fmt2_arm 0x110#64 str1_1_offb3fAtom litKeyJump0 litKeyJump1 ([] : List (BitVec 8))
      ven_err_148 (ptsTo_split_extract 4 8 hlen24 (by decide) (extract2_concat 4 4 4 hm.2.2.1 hm.2.2.2) rfl)
      (ptsTo_pair32 rb.x0 dq ctr atIdx) 4#64 (32 + Nat.max 160 vt.stackNeed) 10
      (ptsToU64 (rb.sp - 80#64 + 8#64) .full (rb.x0 + 4#64) ∗ ptsToU32 (rb.x0 + 4#64) dq ctr)
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 8#64) ∗ ptsToU32 (rb.x0 + 8#64) dq atIdx)
      displayRefU32Atom
      (fun f0 hfAl hfBd => display_ref_u32_bfmt_ok vt (rb.sp - 80#64 + 8#64) (rb.x0 + 4#64)
        .full dq ctr f0 dataPtr (rem - litKeyJump0.length) href08_bd hbd4_4 hfAl hfBd
        (by change 10 ≤ rem - 10; omega) hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
      (fun f1 hfAl hfBd => display_ref_u32_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 8#64)
        .full dq atIdx f1 dataPtr (rem - litKeyJump0.length - 10 - litKeyJump1.length)
        href48_bd hbd8_4 hfAl hfBd (by change 10 ≤ rem - 10 - 10 - 3; omega)
        hcode_u32 hpl.ven_ref_u32 hplPh hplEx hctxPh hctxEx)
  | sendKeyEpochDecreased sendEp ep =>
    bfmt_err_fmt2_arm 0x230#64 str1_1_offb7bAtom litSendDec0 litSendDec1 ([0x29#8] : List (BitVec 8))
      ven_err_268 (ptsTo_split_extract 8 16 hlen24 (by decide) (extract2_concat 8 8 8 hm.2.2.1 hm.2.2.2) rfl)
      (ptsTo_pair64 rb.x0 dq sendEp ep) 8#64 (80 + Nat.max 160 vt.stackNeed) 20
      (ptsToU64 (rb.sp - 80#64 + 8#64) .full (rb.x0 + 8#64) ∗ ptsToU64 (rb.x0 + 8#64) dq sendEp)
      (ptsToU64 (rb.sp - 80#64 + 48#64) .full (rb.x0 + 16#64) ∗ ptsToU64 (rb.x0 + 16#64) dq ep)
      displayRefU64Atom
      (fun f0 hfAl hfBd => display_ref_u64_bfmt_ok vt (rb.sp - 80#64 + 8#64) (rb.x0 + 8#64)
        .full dq sendEp f0 dataPtr (rem - litSendDec0.length) href08_bd hbd8_8 hfAl hfBd
        (by change 20 ≤ rem - 26; omega) hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
      (fun f1 hfAl hfBd => display_ref_u64_bfmt_ok vt (rb.sp - 80#64 + 48#64) (rb.x0 + 16#64)
        .full dq ep f1 dataPtr (rem - litSendDec0.length - 20 - litSendDec1.length)
        href48_bd hbd16_8 hfAl hfBd (by change 20 ≤ rem - 26 - 20 - 4; omega)
        hcode_u64 hpl.ven_ref_u64 hplPh hctxPh)
  | invalidParams _ => cases hnp
  | _ => cases hb

/-- `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) on any `BoundedFmtVtable` across all 15
non-`invalidParams` `Error` variants (`71 ≤ rem`). -/
theorem bfmt_spqr_error_non_param_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hnp : match err with | .invalidParams _ => False | _ => True)
    (hrem : 71 ≤ rem)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  rw [hpl.sym_err_fmt]
  by_cases h0 : nonParamBucket err = 0
  · exact bfmt_spqr_error_0_ok vt selfPtr fmtPtr dataPtr dq err rem hrem hfmtAl hfmt24
      hpl hplEx hctx hctxEx h0
  · by_cases h1 : nonParamBucket err = 1
    · exact bfmt_spqr_error_1_ok vt selfPtr fmtPtr dataPtr dq err rem hrem hfmtAl hfmt24
        hpl hplPh hplEx hctx hctxPh hctxEx h1
    · exact bfmt_spqr_error_2_non_param_ok vt selfPtr fmtPtr dataPtr dq err rem hnp hrem
        hfmtAl hfmt24 hpl hplPh hplEx hctx hctxPh hctxEx
        (by cases err <;> simp [nonParamBucket] at h0 h1 ⊢)

/-! ## 2. Direct `<spqr::Error as Display>::fmt` on `.invalidParams msg` -/

private theorem reaches_hoist_ip {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {S U ctx R X0 Sstr X1 V : SepProp} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : Q → Reaches onExit pc (S ∗ U ∗ (ctx ∗ Sstr) ∗ R ∗ X0 ∗ X1 ∗ V) post) :
    Reaches onExit pc (S ∗ U ∗ ctx ∗ R ∗ X0 ∗ (⌜Q⌝ ∗ Sstr) ∗ X1 ∗ V) post :=
  Reaches.mono_pre (P' := ⌜Q⌝ ∗ (S ∗ U ∗ (ctx ∗ Sstr) ∗ R ∗ X0 ∗ X1 ∗ V))
    (by sep_perm) (Reaches.pure_left hk)

private theorem display_ref_str_spqr_direct_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (wsStackNeed : Nat) (preRecv postRecv : SepProp)
    (refPtr strPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (bs : List (BitVec 8))
    (href_align : refPtr.toNat % 8 = 0) (href_bnd : refPtr.toNat + 16 ≤ 2 ^ 64)
    (hfmt_align : fmtPtr.toNat % 8 = 0) (hfmt_bnd : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hcode_ref : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl)
    (hstr_ctx : ctx ⊢ ptsTo strPtr .discarded bs)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws : AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed preRecv postRecv dataPtr strPtr .discarded bs)) :
    AbiCallOk onExit (pl.atomAddr displayRefStrAtom.id) ctx
      (fmtStepArgSpec (Nat.max 80 wsStackNeed)
        (ptsTo refPtr .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
        preRecv postRecv refPtr fmtPtr dataPtr vtablePtr) := by
  have hstr_disp := direct_str_display_ok wsStackNeed preRecv postRecv strPtr .discarded bs
    fmtPtr dataPtr vtablePtr writeStrFn hno_ven hsym_pad hsym_str hcode_pad hcode_str
    hvt_align hvt_slot hws
  have _hven := hno_ven displayRefStrAtom.id 0x10
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [fmtStepArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0
  have hdup : ctx ⊢ ctx ∗ ptsTo strPtr .discarded bs :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hstr_ctx)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hdup) (by sep_perm :
    ((ctx ∗ ptsTo strPtr .discarded bs) ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 80 wsStackNeed) ∗
      (ptsTo rb.x0 .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv)) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 80 wsStackNeed) ∗
      (ptsTo rb.x0 .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo strPtr .discarded bs ∗
        ptsTo fmtPtr .full (formatterBytes dataPtr vtablePtr defaultFmtFlags 0#16 0#16) ∗ preRecv)))) ?_
  sym_steps 4; sym_jump
  refine exec_abi_tail_jump (rb0 := rb)
    (R := ptsTo rb.x0 .full (leBytes64 strPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)))
    ?_ ?_ hsp (Nat.le_refl _) hstr_disp ?_ ?_ ?_
  · dsimp only [directStrDisplaySpec]
    exact intro_pure_in_tail_pre ⟨rfl, rfl, hx1, hfmt_align, hfmt_bnd, hstr_bnd⟩ (by sep_perm)
  · intro _ _; dsimp only [directStrDisplaySpec]
    have hdrop : ptsTo strPtr .discarded bs ⊢ emp := affine_elim _
    sep_rw [hdrop]; sep_perm
  all_goals first | rfl | exact {}

/-- `<spqr::Error as Display>::fmt` (`spqrErrorFmtSym`) on `.invalidParams msg` over any
`preRecv → midRecv → postRecv` state triple (`litInvalidParams` then `msg.toUTF8`). -/
theorem direct_spqr_error_invalid_params_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (wsStackNeed : Nat) (preRecv midRecv postRecv : SepProp)
    (selfPtr fmtPtr dataPtr vtablePtr writeStrFn : BitVec 64)
    (dq : Dfrac) (msg : String)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr runtimeFormatterPadAtom.id)
    (hsym_str : pl.symAddr displayStrSym = pl.atomAddr runtimeStrDisplayAtom.id)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hcode_pad : ctx ⊢ CodeAtomLoaded runtimeFormatterPadAtom pl)
    (hcode_str : ctx ⊢ CodeAtomLoaded runtimeStrDisplayAtom pl)
    (hvt_align : (vtablePtr + 0x18#64).toNat % 8 = 0)
    (hvt_slot : ctx ⊢ ptsTo (vtablePtr + 0x18#64) .discarded (leBytes64 writeStrFn))
    (hws_lit : AbiCallOk onExit writeStrFn ctx
      (fmtStepWsSpec wsStackNeed preRecv midRecv dataPtr
        (pl.atomAddr str1_1_offba0Atom.id + 1#64) .discarded litInvalidParams))
    (hws_msg : ∀ sPtr, AbiCallOk onExit writeStrFn ctx
      (directWriteStrSpec wsStackNeed midRecv postRecv dataPtr sPtr .discarded
        (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat))) :
    AbiCallOk onExit (pl.symAddr spqrErrorFmtSym) ctx
      (fmtStepArgSpec (272 + wsStackNeed) (SpqrErrorOwn selfPtr dq (.invalidParams msg))
        preRecv postRecv selfPtr fmtPtr dataPtr vtablePtr) := by
  rw [hpl.sym_err_fmt]
  let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
  have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded str1_1_offba0Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hcode_ref : ctx ⊢ CodeAtomLoaded displayRefStrAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven := hpl.ven_err_70
  have hstk_80 : 80 ≤ 272 + wsStackNeed := by omega
  have hstk : 112 + Nat.max (Nat.max 80 wsStackNeed) wsStackNeed ≤ (272 + wsStackNeed) - 80 := by
    simp only [nat_max_eq]; omega
  have ⟨hlit1, hlit2⟩ : 1 ≤ litInvalidParams.length ∧ litInvalidParams.length < 128 := by decide
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [fmtStepArgSpec]
  conv => arg 3; dsimp only [SpqrErrorOwn]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
  refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]
  refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
  have hlen24 : bs.length = 24 := hm.1
  have htag0 : bs[0]? = some (spqrErrorTag (.invalidParams msg)) := hm.2.1
  have hbs_cons : bs = spqrErrorTag (.invalidParams msg) :: bs.drop 1 := by
    rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
  dsimp only [spqrErrorTag] at hbs_cons
  sym_stack_alloc 80; have hsp80 : 80 ≤ rb.sp.toNat := by assumption
  have harg_al : (rb.sp - 80#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80
  have href48_al : (rb.sp - 80#64 + 48#64).toNat % 8 = 0 := stack_off_align8 hsp hsp80
  have href48_16 : (rb.sp - 80#64 + 48#64).toNat + 16 ≤ 2 ^ 64 := stack_off_bound hsp80
  (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
  refine Reaches.exists_left fun sPtr => reaches_hoist_ip (post := _) fun ⟨hs8, hs16, hsBd⟩ => ?_
  have hsp_bs := ptsTo_split_extract (ptr := rb.x0) (dq := dq) 8 16 hlen24 (by decide)
    (extract2_concat 8 8 8 hs8 hs16) rfl
  with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
  refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + 0x48#64)
    (by try rw [BitVec.add_assoc]; rfl) ?_
  rw [hsp_bs]; sym_steps; rw [x29_sub16_eq]
  let ctxF := ctx ∗
    ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗
    ptsTo sPtr .discarded msgBytes
  have hsubF : ctxF ⊢ ctx := sepConj_elim_left _ _
  have hcodeF := Entails.trans hsubF hcode
  have hstrF : ctxF ⊢ ptsTo sPtr .discarded msgBytes :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hfw := fmt_write_tpl1_custom_ok wsStackNeed (Nat.max 80 wsStackNeed)
    (ptsTo (rb.sp - 80#64 + 48#64) .full (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 msgBytes.length)))
    preRecv midRecv postRecv str1_1_offba0Atom litInvalidParams dataPtr vtablePtr writeStrFn
    (rb.sp - 80#64 + 16#64) (rb.sp - 80#64 + 48#64) (pl.atomAddr displayRefStrAtom.id) .full
    rfl rfl (by decide) hvt_align (Entails.trans hsubF hvt_slot) (Entails.trans hsubF hro)
    hplPh (Entails.trans hsubF hctxPh) (AbiCallOk.mono_ctx hsubF hws_lit)
    (fun fmtPtr0 hfAl hfBd => display_ref_str_spqr_direct_ok wsStackNeed midRecv postRecv
      (rb.sp - 80#64 + 48#64) sPtr fmtPtr0 dataPtr vtablePtr writeStrFn msgBytes
      href48_al href48_16 hfAl hfBd hsBd hno_ven hsym_pad hsym_str
      (Entails.trans hsubF hcode_ref) hstrF (Entails.trans hsubF hcode_pad)
      (Entails.trans hsubF hcode_str) hvt_align (Entails.trans hsubF hvt_slot)
      (AbiCallOk.mono_ctx hsubF (hws_msg sPtr)))
  dsimp only [ctxF, msgBytes] at hcodeF hfw
  sym_call hfw; sep_rw [Entails.of_eq hsp_bs.symm]; sym_steps; sym_stack_free; sym_ret
  have herr : (ptsTo sPtr .discarded msgBytes ∗ ptsTo rb.x0 dq bs) ⊢
      SpqrErrorOwn rb.x0 dq (.invalidParams msg) := by
    dsimp only [SpqrErrorOwn]; refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hself24, hm⟩ ?_
    refine Entails.trans (by sep_perm :
      (ptsTo sPtr .discarded msgBytes ∗ ptsTo rb.x0 dq bs) ⊢
        (ptsTo rb.x0 dq bs ∗ ptsTo sPtr .discarded msgBytes))
      (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ sPtr)))
    exact pure_sepConj_intro_left ⟨hs8, hs16, hsBd⟩ Entails.rfl
  (try sep_rw [affine_elim (ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes)])
  sep_rw [herr]; sep_cancel

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3b
