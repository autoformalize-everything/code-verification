/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.AbortV4
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.AbortDecomp
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# MuslRust `__block_app_sigs`, `__block_all_sigs`, `__restore_sigs`, `raise`, & `abort` (`Abort`)

ProofLib V4 verification of the single-threaded musl signal-masking and `SIGABRT` termination chain:
- `block_app_sigsAtom` (`@[fn_spec "__block_app_sigs"]`, `32` bytes),
- `block_all_sigsAtom` (`@[fn_spec "__block_all_sigs"]`, `32` bytes),
- `restore_sigsAtom` (`@[fn_spec "__restore_sigs"]`, `28` bytes: normal return + `.Signaled 6#7` delivery),
- `raiseAtom` (`@[fn_spec "raise"]`, `80` bytes, `stackNeed := 192`), and
- `abortAtom` (`@[fn_spec "abort"]`, `124` bytes, `stackNeed := 256`),
plus additive `MuslRustAbortPlacement` and `MuslRustAbortCtx` bundles so existing `MuslRustLeavesCtx`
callers remain untouched unless they invoke `raise` or `abort`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AsmCore (leBytes32)
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.AbortDecomp

/-! ## 1. Pure Bitmask & Stack Helpers -/

private theorem wpOps_call_ret64_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    {postBody : BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rv : BitVec 64, spec.post (envGetList env argVars) [.int .w64 rv] ⊢ postBody rv)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      spec.post (envGetList env argVars) rets ⊢ ⌜False⌝)
    (hCont : ∀ rv : BitVec 64,
      (postBody rv ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_ret64_erased (A := arm64V4Arch) hCall hPre hPost hPostOther hCont

private theorem wpOps_ret_bupd_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {rArgs : List VarId} {env : List Val} {P : SepProp}
    (hCont : P ⊢ post (envGetList env rArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump
        (fun rets => |==> post rets) tailPost (.ret rArgs) env') :=
  wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_bupd_erased (A := arm64V4Arch) hCont)

private theorem app_mask_bytes_len : app_maskAtom.bytes.length = app_maskAtom.size := rfl
private theorem all_mask_bytes_len : all_maskAtom.bytes.length = all_maskAtom.size := rfl

private theorem eval_block_app_mask (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 0#32 mask ((app_maskAtom.bytes.drop 0).take 8) =
      (mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem eval_block_all_mask (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 0#32 mask ((all_maskAtom.bytes.drop 0).take 8) =
      (mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem eval_restore_mask (setBs : List (BitVec 8)) (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 2#32 mask setBs =
      word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem sigabrt_deliver_of_unblocked {oldMask mask : BitVec 64}
    (hunblk : (oldMask &&& SIGABRT_BIT) = 0#64) :
    (SIGABRT_BIT &&& ~~~evalRtSigprocmaskUpdate 2#32 mask (leBytes64 oldMask)) = SIGABRT_BIT := by
  rw [eval_restore_mask, word64OfBytesLE_leBytes64]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi5 : i = 5
  · subst hi5
    have h5 : (oldMask &&& SIGABRT_BIT)[5] = (0#64 : BitVec 64)[5] := congrArg (·[5]) hunblk
    simp [SIGABRT_BIT, SIGABRT_MASK, SIG_UNBLOCKABLE_MASK] at h5 ⊢
    exact h5
  · have hs : SIGABRT_BIT[i] = false := by
      clear hunblk
      revert i hi hi5
      decide
    simp [hs]

private theorem app_mask_blocks_sigabrt (mask : BitVec 64) :
    (((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) &&& SIGABRT_BIT) ≠ 0#64 := by
  intro h0
  have h5 : (((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) &&& SIGABRT_BIT)[5] =
      (0#64 : BitVec 64)[5] :=
    congrArg (·[5]) h0
  have hm5 : muslAppMaskRaw[5] = true := by decide
  have hu5 : SIG_UNBLOCKABLE_MASK[5] = false := by decide
  have hs5 : SIGABRT_BIT[5] = true := by decide
  simp [hm5, hu5, hs5] at h5

private theorem bv64_hi_add_lo (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a :=
  pageOf_add_lo12Of a

private theorem split_alloca_128 (p : BitVec 64) :
    ptsToUninit p 128 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 120) := by
  rw [show (128 : Nat) = 8 + 120 from rfl, ptsToUninit_add (by decide)]

private theorem readCallConvArgs_cc1_1 (rb : MachineRegs) :
    readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvRets_cc1_1 (rb : MachineRegs) :
    readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvArgs_cc0_0 (rb : MachineRegs) :
    readCallConvArgs cc0_0 rb = [] := rfl

private theorem sepNoTpidr_match_one64 (P : BitVec 64 → SepProp) [∀ x, SepNoTpidr (P x)] :
    ∀ args : List Val, SepNoTpidr (match args with | [.int .w64 x] => P x | _ => ⌜False⌝) := by
  intro args
  rcases args with _ | ⟨v0, _ | ⟨_, _⟩⟩
  · infer_instance
  · cases v0 with
    | int w _ => cases w <;> infer_instance
    | bool _ | v128 _ => infer_instance
  · cases v0 with
    | int w _ => cases w <;> infer_instance
    | bool _ | v128 _ => infer_instance

private theorem sepNoTpidr_match_one64_two (P : BitVec 64 → BitVec 64 → SepProp)
    [∀ x y, SepNoTpidr (P x y)] :
    ∀ args rets : List Val,
      SepNoTpidr (match args, rets with | [.int .w64 x], [.int .w64 y] => P x y | _, _ => ⌜False⌝) := by
  intro args rets
  rcases args with _ | ⟨v0, _ | ⟨_, _⟩⟩
  · infer_instance
  · cases v0 with
    | int w _ =>
      cases w with
      | w64 =>
        rcases rets with _ | ⟨r0, _ | ⟨_, _⟩⟩
        · infer_instance
        · cases r0 with
          | int w' _ => cases w' <;> infer_instance
          | bool _ | v128 _ => infer_instance
        · cases r0 with
          | int w' _ => cases w' <;> infer_instance
          | bool _ | v128 _ => infer_instance
      | w8 | w16 | w32 => infer_instance
    | bool _ | v128 _ => infer_instance
  · cases v0 with
    | int w _ => cases w <;> infer_instance
    | bool _ | v128 _ => infer_instance

local macro "close_non_w64_rets" r:ident h:ident : tactic =>
  `(tactic| (
    rcases $r:ident with _ | ⟨r0, _ | ⟨_, _⟩⟩
    · exact Entails.rfl
    · cases r0 with
      | int w rv =>
        cases w with
        | w64 => exact False.elim ($h:ident rv rfl)
        | w8 | w16 | w32 => exact Entails.rfl
      | bool _ | v128 _ => exact Entails.rfl
    · cases r0 with
      | int w _ => cases w <;> exact Entails.rfl
      | bool _ | v128 _ => exact Entails.rfl))

local macro "intro_one64" a:ident : tactic =>
  `(tactic| (
    cases $a:ident
    · exact pure_sepConj_elim_left False.elim
    rename_i v0 rest
    cases rest
    rotate_left 1
    · cases v0
      · rename_i w _; cases w <;> exact pure_sepConj_elim_left False.elim
      · exact pure_sepConj_elim_left False.elim
      · exact pure_sepConj_elim_left False.elim
    cases v0
    rotate_left 1
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    rename_i w _
    cases w
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim))

private theorem step_restore_pure {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (off : Nat) (inst : Instr) {rb rb' : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hoff4 : off % 4 = 0 := by decide)
    (hoffBnd : off + 4 ≤ restore_sigsAtom.bytes.length := by decide)
    (hnoReloc : relocSiteAt restore_sigsAtom.relocs off = none := by decide)
    (hdec : Arm64.decode (word32OfBytesLE restore_sigsAtom.bytes off) = some inst := by decide)
    (heval : evalPureInstr? (pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 off) inst rb =
      some (pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 (off + 4), rb'))
    (hcont : Reaches onExit (pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 (off + 4))
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ R) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := restore_sigsAtom) (pl := pl)
    (off := off) hoff4 hoffBnd hnoReloc (by decide)
  have hpure : (ctx ∗ regsOwn rb ∗ R) ⊢
      ⌜(pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ _)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hcode : ctx ⊢ codeAt (pl.atomAddr restore_sigsAtom.id + BitVec.ofNat 64 off)
      (leBytes32 (word32OfBytesLE restore_sigsAtom.bytes off)) :=
    Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure fun halign =>
    Reaches.step_pure_in_ctx hcode halign hdec heval hcont

private theorem with_restore_svc {onExit : ProcessOutcome → Prop} {ctx Q : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr restore_sigsAtom.id + 20#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr restore_sigsAtom.id + 20#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr restore_sigsAtom.id + 20#64) (ctx ∗ Q) post) :
    Reaches onExit (pl.atomAddr restore_sigsAtom.id + 20#64) (ctx ∗ Q) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := restore_sigsAtom) (pl := pl)
    (off := 20) (by decide) (by decide) (by decide) (by decide)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr restore_sigsAtom.id + 20#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE restore_sigsAtom.bytes 20 = svc0InstrWord := by decide
  have hcode : ctx ⊢ codeAt (pl.atomAddr restore_sigsAtom.id + 20#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

/-! ## 2. `__block_app_sigs` & `__block_all_sigs` (`block_app_sigsAtom`, `block_all_sigsAtom`) -/

public section

@[expose] def blockAppSigsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded block_app_sigsAtom pl ∗ RODataAtomLoaded app_maskAtom pl

instance instSepPersistentBlockAppSigsCodeCtx (pl : LinkPlacement) :
    SepPersistent (blockAppSigsCodeCtx pl) := by
  unfold blockAppSigsCodeCtx; infer_instance

theorem block_app_sigs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mask pend : BitVec 64)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64) :
    AbiCallOk onExit (pl.atomAddr block_app_sigsAtom.id)
      (blockAppSigsCodeCtx pl) (blockAppSigsUninitSpec mask pend) := by
  let appAddr := pl.atomAddr app_maskAtom.id
  let newMask := (mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK
  let svcSpec : V4CallSpec SepProp :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 how, .int .w64 setPtr, .int .w64 oldPtr, .int .w64 sz] =>
            ⌜nr = 135#64 ∧ how = 0#64 ∧ setPtr = appAddr ∧ oldPtr ≠ 0#64 ∧ sz = 8#64 ∧
              (pend &&& ~~~newMask) = 0#64⌝ ∗
            sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsToUninit oldPtr 8
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [_, _, _, .int .w64 oldPtr, _], [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend ∗ ptsTo oldPtr .full (leBytes64 mask)
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then appAddr else 0#64
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 10 ∧ sp = svcSpec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 oldPtr] =>
            ⌜oldPtr ≠ 0#64 ∧ (pend &&& ~~~newMask) = 0#64⌝ ∗
            sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsToUninit oldPtr 8
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 oldPtr], [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend ∗ ptsTo oldPtr .full (leBytes64 mask)
        | _, _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := sepNoTpidr_match_one64 _
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := sepNoTpidr_match_one64_two _
  have hro : RODataAtomLoaded app_maskAtom pl ⊢
      ptsTo appAddr .discarded ((app_maskAtom.bytes.drop 0).take 8) := by
    have h := roDataAtomLoaded_extract_slice (atom := app_maskAtom) (pl := pl)
      (off := 0) (len := 8) (by decide) rfl app_mask_bytes_len
    simpa [appAddr, BitVec.add_zero] using h
  have hctx_ro : blockAppSigsCodeCtx pl ⊢
      blockAppSigsCodeCtx pl ∗
        ptsTo appAddr .discarded ((app_maskAtom.bytes.drop 0).take 8) := by
    have hdup : blockAppSigsCodeCtx pl ⊢ blockAppSigsCodeCtx pl ∗ blockAppSigsCodeCtx pl := by
      sep_cancel
    exact Entails.trans hdup (sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) hro))
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_app_sigsAtom.id)
      (blockAppSigsCodeCtx pl) envCtx cc1_1 0 .sysv blockAppSigs_l2 :=
    block_app_sigs_lower_l2 pl (blockAppSigsCodeCtx pl) envCtx
      (sepConj_elim_left _ _) rfl (by
        intro sp ⟨_, _, hsp⟩ pc0 rb tp0 halign
        subst hsp
        dsimp only [svcSpec, List.map, Arm64Loc.readMachineRegs]
        apply Reaches.mono_pre (P' :=
          ⌜rb.x8 = 135#64 ∧ rb.x0 = 0#64 ∧ rb.x1 = appAddr ∧ rb.x2 ≠ 0#64 ∧ rb.x3 = 8#64 ∧
            (pend &&& ~~~newMask) = 0#64⌝ ∗
          ((blockAppSigsCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ∗
            regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
            ptsTo appAddr .discarded ((app_maskAtom.bytes.drop 0).take 8) ∗
            ptsToUninit rb.x2 8 ∗ tpidrOwn .discarded tp0))
        · refine Entails.trans (sepConj_mono_left _ hctx_ro) ?_; sep_perm
        apply Reaches.pure_left
        rintro ⟨hx8, hx0, hx1, hx2, hx3, hnodeliv⟩
        have hcode : (blockAppSigsCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ⊢
            codeAt pc0 (leBytes32 svc0InstrWord) := sepConj_elim_right _ _
        rw [← hx1]
        refine Reaches.step_sys_rt_sigprocmask_set_mask_old_in_ctx hcode halign hx8
          (Or.inl (by rw [hx0]; rfl)) (by rw [hx1]; exact happ_ne0) rfl hx2 hx3
          (by rw [hx0, show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_app_mask]; exact hnodeliv) ?_
        rw [hx0, show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_app_mask]
        refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_
          (pure_sepConj_intro_left rfl
            (sepConj_mono_right _ (sepExists_intro _ 0#64)))
        sep_cancel)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [blockAppSigsUninitSpec, v4Spec]; sep_perm)
    (fun rb rb' => by
      rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
      dsimp only [blockAppSigsUninitSpec, v4Spec]; sep_perm)
    hLower ?_
  intro tp args ab
  dsimp only [v4Spec]
  intro_one64 args
  rename_i oldPtr
  dsimp only [blockAppSigs_l2, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hold_ne, hnodeliv⟩
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_ret64_arm64 (spec := svcSpec) (F := emp)
    (postBody := fun rv =>
      ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend ∗ ptsTo oldPtr .full (leBytes64 mask))
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp, arm64V4Arch, envCtx]
    rw [BitVec.zero_or, bv64_hi_add_lo]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hold_ne, rfl, hnodeliv⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    rw [BitVec.zero_or]; exact Entails.rfl
  · intro rets hne
    dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    close_non_w64_rets rets hne
  · intro rv
    apply wpOps_ret_bupd_arm64
    dsimp only [envGetList, List.map, envGet_zero, envGet_succ, allocaRes, allocaResAux]
    sep_perm

@[fn_spec "__block_app_sigs"]
theorem block_app_sigs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mask pend : BitVec 64)
    (hsym : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide) :
    AbiCallOk onExit (pl.symAddr "__block_app_sigs")
      (blockAppSigsCodeCtx pl) (blockAppSigsUninitSpec mask pend) := by
  rw [hsym]
  exact block_app_sigs_atom_ok onExit pl mask pend happ_ne0

@[expose] def blockAllSigsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded block_all_sigsAtom pl ∗ RODataAtomLoaded all_maskAtom pl

instance instSepPersistentBlockAllSigsCodeCtx (pl : LinkPlacement) :
    SepPersistent (blockAllSigsCodeCtx pl) := by
  unfold blockAllSigsCodeCtx; infer_instance

theorem block_all_sigs_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mask pend : BitVec 64)
    (hall_ne0 : pl.atomAddr all_maskAtom.id ≠ 0#64) :
    AbiCallOk onExit (pl.atomAddr block_all_sigsAtom.id)
      (blockAllSigsCodeCtx pl) (blockAllSigsNullSpec mask pend) := by
  let allAddr := pl.atomAddr all_maskAtom.id
  let newMask := (mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK
  let svcSpec : V4CallSpec SepProp :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 how, .int .w64 setPtr, .int .w64 oldPtr, .int .w64 sz] =>
            ⌜nr = 135#64 ∧ how = 0#64 ∧ setPtr = allAddr ∧ oldPtr = 0#64 ∧ sz = 8#64 ∧
              (pend &&& ~~~newMask) = 0#64⌝ ∗
            sigMaskOwn mask ∗ sigPendingOwn pend
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 rv] => ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s => if s == 0 then allAddr else 0#64
      calls := fun sym ccId sp => sym = 1 ∧ ccId = 10 ∧ sp = svcSpec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 oldPtr] =>
            ⌜oldPtr = 0#64 ∧ (pend &&& ~~~newMask) = 0#64⌝ ∗
            sigMaskOwn mask ∗ sigPendingOwn pend
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 rv] => ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend
        | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := sepNoTpidr_match_one64 _
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun _ => sepNoTpidr_match_one64 _
  have hro : RODataAtomLoaded all_maskAtom pl ⊢
      ptsTo allAddr .discarded ((all_maskAtom.bytes.drop 0).take 8) := by
    have h := roDataAtomLoaded_extract_slice (atom := all_maskAtom) (pl := pl)
      (off := 0) (len := 8) (by decide) rfl all_mask_bytes_len
    simpa [allAddr, BitVec.add_zero] using h
  have hctx_ro : blockAllSigsCodeCtx pl ⊢
      blockAllSigsCodeCtx pl ∗
        ptsTo allAddr .discarded ((all_maskAtom.bytes.drop 0).take 8) := by
    have hdup : blockAllSigsCodeCtx pl ⊢ blockAllSigsCodeCtx pl ∗ blockAllSigsCodeCtx pl := by
      sep_cancel
    exact Entails.trans hdup (sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) hro))
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr block_all_sigsAtom.id)
      (blockAllSigsCodeCtx pl) envCtx cc1_1 0 .sysv blockAllSigs_l2 :=
    block_all_sigs_lower_l2 pl (blockAllSigsCodeCtx pl) envCtx
      (sepConj_elim_left _ _) rfl (by
        intro sp ⟨_, _, hsp⟩ pc0 rb tp0 halign
        subst hsp
        dsimp only [svcSpec, List.map, Arm64Loc.readMachineRegs]
        apply Reaches.mono_pre (P' :=
          ⌜rb.x8 = 135#64 ∧ rb.x0 = 0#64 ∧ rb.x1 = allAddr ∧ rb.x2 = 0#64 ∧ rb.x3 = 8#64 ∧
            (pend &&& ~~~newMask) = 0#64⌝ ∗
          ((blockAllSigsCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ∗
            regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
            ptsTo allAddr .discarded ((all_maskAtom.bytes.drop 0).take 8) ∗
            tpidrOwn .discarded tp0))
        · refine Entails.trans (sepConj_mono_left _ hctx_ro) ?_; sep_perm
        apply Reaches.pure_left
        rintro ⟨hx8, hx0, hx1, hx2, hx3, hnodeliv⟩
        have hcode : (blockAllSigsCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ⊢
            codeAt pc0 (leBytes32 svc0InstrWord) := sepConj_elim_right _ _
        rw [← hx1]
        refine Reaches.step_sys_rt_sigprocmask_set_mask_in_ctx hcode halign hx8
          (Or.inl (by rw [hx0]; rfl)) (by rw [hx1]; exact hall_ne0) rfl hx2 hx3
          (by rw [hx0, show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_all_mask]; exact hnodeliv) ?_
        rw [hx0, show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_all_mask]
        refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_
          (pure_sepConj_intro_left rfl
            (sepConj_mono_right _ (sepExists_intro _ 0#64)))
        sep_cancel)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [blockAllSigsNullSpec, v4Spec]; sep_perm)
    (fun rb rb' => by
      rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
      dsimp only [blockAllSigsNullSpec, v4Spec]; sep_perm)
    hLower ?_
  intro tp args ab
  dsimp only [v4Spec]
  intro_one64 args
  rename_i oldPtr
  dsimp only [blockAllSigs_l2, blockAppSigs_l2, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hold_eq, hnodeliv⟩
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_ret64_arm64 (spec := svcSpec) (F := emp)
    (postBody := fun rv => ⌜rv = 0#64⌝ ∗ sigMaskOwn newMask ∗ sigPendingOwn pend)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp, arm64V4Arch, envCtx]
    rw [BitVec.zero_or, bv64_hi_add_lo]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hold_eq, rfl, hnodeliv⟩ Entails.rfl))
    sep_perm
  · intro rv; dsimp only [svcSpec]; exact Entails.rfl
  · intro rets hne
    dsimp only [svcSpec]
    close_non_w64_rets rets hne
  · intro rv
    apply wpOps_ret_bupd_arm64
    dsimp only [envGetList, List.map, envGet_zero, envGet_succ, allocaRes, allocaResAux]
    sep_perm

@[fn_spec "__block_all_sigs"]
theorem block_all_sigs_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mask pend : BitVec 64)
    (hsym : pl.symAddr "__block_all_sigs" = pl.atomAddr block_all_sigsAtom.id)
    (hall_ne0 : pl.atomAddr all_maskAtom.id ≠ 0#64 := by decide) :
    AbiCallOk onExit (pl.symAddr "__block_all_sigs")
      (blockAllSigsCodeCtx pl) (blockAllSigsNullSpec mask pend) := by
  rw [hsym]
  exact block_all_sigs_null_atom_ok onExit pl mask pend hall_ne0

/-! ## 3. `__restore_sigs` (`restore_sigsAtom`) -/

theorem restore_sigs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl) (restoreSigsSpec dqSet setBs mask pend) := by
  let newMask := word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK
  let svcSpec : V4CallSpec SepProp :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 how, .int .w64 setPtr, .int .w64 oldPtr, .int .w64 sz] =>
            ⌜nr = 135#64 ∧ how = 2#64 ∧ setPtr ≠ 0#64 ∧ setBs.length = 8 ∧
              oldPtr = 0#64 ∧ sz = 8#64 ∧ (pend &&& ~~~newMask) = 0#64⌝ ∗
            ptsTo setPtr dqSet setBs ∗ sigMaskOwn mask ∗ sigPendingOwn pend
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [_, _, .int .w64 setPtr, _, _], [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ ptsTo setPtr dqSet setBs ∗ sigMaskOwn newMask ∗ sigPendingOwn pend
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 10 ∧ sp = svcSpec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 setPtr] =>
            ⌜setPtr ≠ 0#64 ∧ setBs.length = 8 ∧ (pend &&& ~~~newMask) = 0#64⌝ ∗
            ptsTo setPtr dqSet setBs ∗ sigMaskOwn mask ∗ sigPendingOwn pend
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 setPtr], [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ ptsTo setPtr dqSet setBs ∗ sigMaskOwn newMask ∗ sigPendingOwn pend
        | _, _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := sepNoTpidr_match_one64 _
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := sepNoTpidr_match_one64_two _
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl) envCtx cc1_1 0 .sysv restoreSigs_l2 :=
    restore_sigs_lower_l2 pl (CodeAtomLoaded restore_sigsAtom pl) envCtx Entails.rfl (by
      intro sp ⟨_, _, hsp⟩ pc0 rb tp0 halign
      subst hsp
      dsimp only [svcSpec, List.map, Arm64Loc.readMachineRegs]
      apply Reaches.mono_pre (P' :=
        ⌜rb.x8 = 135#64 ∧ rb.x0 = 2#64 ∧ rb.x1 ≠ 0#64 ∧ setBs.length = 8 ∧
          rb.x2 = 0#64 ∧ rb.x3 = 8#64 ∧ (pend &&& ~~~newMask) = 0#64⌝ ∗
        ((CodeAtomLoaded restore_sigsAtom pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ∗
          regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
          ptsTo rb.x1 dqSet setBs ∗ tpidrOwn .discarded tp0))
      · sep_perm
      apply Reaches.pure_left
      rintro ⟨hx8, hx0, hx1, hlen, hx2, hx3, hnodeliv⟩
      have hcode : (CodeAtomLoaded restore_sigsAtom pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ⊢
          codeAt pc0 (leBytes32 svc0InstrWord) := sepConj_elim_right _ _
      refine Reaches.step_sys_rt_sigprocmask_set_mask_in_ctx hcode halign hx8
        (Or.inr (Or.inr (by rw [hx0]; rfl))) hx1 hlen hx2 hx3
        (by rw [hx0, show BitVec.truncate 32 2#64 = 2#32 from rfl, eval_restore_mask]; exact hnodeliv) ?_
      rw [hx0, show BitVec.truncate 32 2#64 = 2#32 from rfl, eval_restore_mask]
      refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
      refine Entails.trans ?_
        (pure_sepConj_intro_left rfl
          (sepConj_mono_right _ (sepExists_intro _ 0#64)))
      sep_cancel)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [restoreSigsSpec, v4Spec]; sep_perm)
    (fun rb rb' => by
      rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
      dsimp only [restoreSigsSpec, v4Spec]; sep_perm)
    hLower ?_
  intro tp args ab
  dsimp only [v4Spec]
  intro_one64 args
  rename_i setPtr
  dsimp only [restoreSigs_l2, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hset_ne, hset_len, hnodeliv⟩
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_ret64_arm64 (spec := svcSpec) (F := emp)
    (postBody := fun rv =>
      ⌜rv = 0#64⌝ ∗ ptsTo setPtr dqSet setBs ∗ sigMaskOwn newMask ∗ sigPendingOwn pend)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    rw [BitVec.zero_or]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hset_ne, hset_len, rfl, rfl, hnodeliv⟩ Entails.rfl))
    sep_perm
  · intro rv
    dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    rw [BitVec.zero_or]; exact Entails.rfl
  · intro rets hne
    dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    close_non_w64_rets rets hne
  · intro rv
    apply wpOps_ret_bupd_arm64
    dsimp only [envGetList, List.map, envGet_zero, envGet_succ, allocaRes, allocaResAux]
    sep_perm

@[fn_spec "__restore_sigs"]
theorem restore_sigs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64)
    (hsym : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__restore_sigs")
      (CodeAtomLoaded restore_sigsAtom pl) (restoreSigsSpec dqSet setBs mask pend) := by
  rw [hsym]
  exact restore_sigs_atom_ok onExit pl dqSet setBs mask pend

theorem restore_sigs_deliver_sigabrt_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {dqSet dqFs : Dfrac} {oldMask mask : BitVec 64}
    {acts : BitVec 32 → SigAction}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hset_ne : rb.x0 ≠ 0#64)
    (hunblk : (oldMask &&& SIGABRT_BIT) = 0#64)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr restore_sigsAtom.id)
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 dqSet (leBytes64 oldMask) ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  rw [← BitVec.add_zero (pl.atomAddr restore_sigsAtom.id)]
  refine step_restore_pure 0 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0) hctx
    (rb := rb) (rb' := { rb with x1 := rb.x0 })
    (heval := by
      change some ((pl.atomAddr restore_sigsAtom.id + 0#64) + 4#64,
        { rb with x1 := 0#64 ||| (rb.x0 <<< 0) }) = _
      rw [BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.add_assoc]; rfl) (hcont := ?_)
  refine step_restore_pure 4 (.moveWide .W64 .MOVZ (.gpr 8#5) 135#16 0) hctx
    (rb := { rb with x1 := rb.x0 }) (rb' := { rb with x1 := rb.x0, x8 := 135#64 })
    (heval := by
      dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
      rw [BitVec.add_assoc]; rfl) (hcont := ?_)
  refine step_restore_pure 8 (.moveWide .W64 .MOVZ (.gpr 0#5) 2#16 0) hctx
    (rb := { rb with x1 := rb.x0, x8 := 135#64 })
    (rb' := { rb with x0 := 2#64, x1 := rb.x0, x8 := 135#64 })
    (heval := by
      dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
      rw [BitVec.add_assoc]; rfl) (hcont := ?_)
  refine step_restore_pure 12 (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) hctx
    (rb := { rb with x0 := 2#64, x1 := rb.x0, x8 := 135#64 })
    (rb' := { rb with x0 := 2#64, x1 := rb.x0, x2 := 0#64, x8 := 135#64 })
    (heval := by
      dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
      rw [BitVec.add_assoc]; rfl) (hcont := ?_)
  refine step_restore_pure 16 (.moveWide .W64 .MOVZ (.gpr 3#5) 8#16 0) hctx
    (rb := { rb with x0 := 2#64, x1 := rb.x0, x2 := 0#64, x8 := 135#64 })
    (rb' := { rb with x0 := 2#64, x1 := rb.x0, x2 := 0#64, x3 := 8#64, x8 := 135#64 })
    (heval := by
      dsimp only [evalPureInstr?, evalMoveWidePure, MachineRegs.writeReg]
      rw [BitVec.add_assoc]; rfl) (hcont := ?_)
  refine with_restore_svc hctx fun hcode halign => ?_
  exact Reaches.step_sys_rt_sigprocmask_deliver_sigabrt_in_ctx post hcode halign rfl
    (Or.inr (Or.inr rfl)) hset_ne rfl rfl rfl (sigabrt_deliver_of_unblocked hunblk) hdfl hexit

theorem restore_sigs_deliver_sigabrt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqSet dqFs : Dfrac) (oldMask mask : BitVec 64)
    (acts : BitVec 32 → SigAction)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl)
      (restoreSigsDeliverSigabrtSpec onExit dqSet dqFs oldMask mask acts outBytes errBytes entries) := by
  let exitProp : Prop :=
    ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }
  let svcSpec : V4CallSpec SepProp :=
    { cc := 10
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 how, .int .w64 setPtr, .int .w64 oldPtr, .int .w64 sz] =>
            ⌜nr = 135#64 ∧ how = 2#64 ∧ setPtr ≠ 0#64 ∧ oldPtr = 0#64 ∧ sz = 8#64 ∧
              (oldMask &&& SIGABRT_BIT) = 0#64 ∧
              (acts LINUX_SIGABRT).handler = SIG_DFL ∧ exitProp⌝ ∗
            ptsTo setPtr dqSet (leBytes64 oldMask) ∗
            sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 10 ∧ sp = svcSpec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 setPtr] =>
            ⌜setPtr ≠ 0#64 ∧ (oldMask &&& SIGABRT_BIT) = 0#64 ∧
              (acts LINUX_SIGABRT).handler = SIG_DFL ∧ exitProp⌝ ∗
            ptsTo setPtr dqSet (leBytes64 oldMask) ∗
            sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := sepNoTpidr_match_one64 _
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := by
    intro _ _; dsimp only [v4Spec]; infer_instance
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl) envCtx cc1_1 0 .sysv restoreSigs_l2 :=
    restore_sigs_lower_l2 pl (CodeAtomLoaded restore_sigsAtom pl) envCtx Entails.rfl (by
      intro sp ⟨_, _, hsp⟩ pc0 rb tp0 halign
      subst hsp
      dsimp only [svcSpec, List.map, Arm64Loc.readMachineRegs]
      apply Reaches.mono_pre (P' :=
        ⌜rb.x8 = 135#64 ∧ rb.x0 = 2#64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = 0#64 ∧ rb.x3 = 8#64 ∧
          (oldMask &&& SIGABRT_BIT) = 0#64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL ∧ exitProp⌝ ∗
        ((CodeAtomLoaded restore_sigsAtom pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ∗
          regsOwn rb ∗ ptsTo rb.x1 dqSet (leBytes64 oldMask) ∗
          sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗
          tpidrOwn .discarded tp0))
      · sep_perm
      apply Reaches.pure_left
      rintro ⟨hx8, hx0, hx1, hx2, hx3, hunblk, hdfl, hexit⟩
      have hcode : (CodeAtomLoaded restore_sigsAtom pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ⊢
          codeAt pc0 (leBytes32 svc0InstrWord) := sepConj_elim_right _ _
      exact Reaches.step_sys_rt_sigprocmask_deliver_sigabrt_in_ctx _ hcode halign hx8
        (Or.inr (Or.inr (by rw [hx0]; rfl))) hx1 rfl hx2 hx3
        (by rw [hx0, show BitVec.truncate 32 2#64 = 2#32 from rfl]; exact sigabrt_deliver_of_unblocked hunblk)
        hdfl hexit)
  refine abiCallOk_of_v4_tpidr (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [restoreSigsDeliverSigabrtSpec, v4Spec]; sep_perm)
    (fun _ _ => by dsimp only [restoreSigsDeliverSigabrtSpec, v4Spec]; exact Entails.rfl)
    hLower ?_
  intro tp args ab
  dsimp only [v4Spec]
  intro_one64 args
  rename_i setPtr
  dsimp only [restoreSigs_l2, allocaRes, allocaResAux]
  refine Entails.trans (by sep_perm) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hset_ne, hunblk, hdfl, hexit⟩
  wp_erased_enter
  wp_erased_pure
  refine wpOps_call_ret64_arm64 (spec := svcSpec) (F := emp) (postBody := fun _ => ⌜False⌝)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only [svcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
    rw [BitVec.zero_or]
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hset_ne, rfl, rfl, hunblk, hdfl, hexit⟩ Entails.rfl))
    sep_perm
  · intro _; exact Entails.rfl
  · intro _ _; exact Entails.rfl
  · intro _; exact pure_sepConj_elim_left False.elim

@[fn_spec "__restore_sigs"]
theorem restore_sigs_deliver_sigabrt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqSet dqFs : Dfrac) (oldMask mask : BitVec 64)
    (acts : BitVec 32 → SigAction)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__restore_sigs")
      (CodeAtomLoaded restore_sigsAtom pl)
      (restoreSigsDeliverSigabrtSpec onExit dqSet dqFs oldMask mask acts outBytes errBytes entries) := by
  rw [hsym]
  exact restore_sigs_deliver_sigabrt_atom_ok onExit pl dqSet dqFs oldMask mask acts outBytes errBytes entries

/-! ## 4. `raise(SIGABRT)` (`raiseAtom`, `stackNeed := 192`) -/

abbrev raiseCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded raiseAtom pl ∗
  blockAppSigsCodeCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded restore_sigsAtom pl

instance instSepPersistentRaiseCodeCtx (pl : LinkPlacement) :
    SepPersistent (raiseCodeCtx pl) := by
  unfold raiseCodeCtx; infer_instance

theorem raise_sigabrt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr raiseAtom.id)
      (raiseCodeCtx pl)
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  let blockedMask := (mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK
  let exitProp : Prop :=
    ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }
  let blkV4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 p] =>
            ⌜p ≠ 0#64 ∧ (0#64 &&& ~~~blockedMask) = 0#64⌝ ∗
            sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ ptsToUninit p 8
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 p], [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ sigMaskOwn blockedMask ∗ sigPendingOwn 0#64 ∗ ptsTo p .full (leBytes64 mask)
        | _, _ => ⌜False⌝ }
  let retV4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 r] => ⌜r < syscallErrThreshold⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 r], [.int .w64 rv] => ⌜rv = r⌝
        | _, _ => ⌜False⌝ }
  let restV4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 p] =>
            ⌜p ≠ 0#64 ∧ (mask &&& SIGABRT_BIT) = 0#64 ∧
              (acts LINUX_SIGABRT).handler = SIG_DFL ∧ exitProp⌝ ∗
            ptsTo p .full (leBytes64 mask) ∗
            sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn SIGABRT_BIT ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let tkillSvcSpec : V4CallSpec SepProp :=
    { cc := 7
      pre := fun args =>
        match args with
        | [.int .w64 nr, .int .w64 tid, .int .w64 sig] =>
            ⌜nr = 130#64 ∧ tid = 1#64 ∧ sig = 6#64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL⌝ ∗
            sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn 0#64
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 rv] =>
            ⌜rv = 0#64⌝ ∗ sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn SIGABRT_BIT
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId sp =>
        (sym = 0 ∧ ccId = 3 ∧ sp = blkV4Spec) ∨
        (sym = 1 ∧ ccId = 3 ∧ sp = retV4Spec) ∨
        (sym = 2 ∧ ccId = 3 ∧ sp = restV4Spec) ∨
        (sym = 3 ∧ ccId = 7 ∧ sp = tkillSvcSpec)
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 x0] =>
            ⌜x0.truncate 32 = LINUX_SIGABRT ∧
              (acts LINUX_SIGABRT).handler = SIG_DFL ∧
              (mask &&& SIGABRT_BIT) = 0#64 ∧ exitProp⌝ ∗
            ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
            sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  have hctx_code : raiseCodeCtx pl ⊢ CodeAtomLoaded raiseAtom pl := by
    unfold raiseCodeCtx; sep_cancel
  have hctx_block : raiseCodeCtx pl ⊢ blockAppSigsCodeCtx pl := by
    unfold raiseCodeCtx; sep_cancel
  have hctx_ret : raiseCodeCtx pl ⊢ CodeAtomLoaded syscall_retAtom pl := by
    unfold raiseCodeCtx; sep_cancel
  have hctx_restore : raiseCodeCtx pl ⊢ CodeAtomLoaded restore_sigsAtom pl := by
    unfold raiseCodeCtx; sep_cancel
  have hBlkFn : raiseCodeCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "__block_app_sigs")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) blkV4Spec) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) rfl rfl (Nat.le_refl _)
      (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [blkV4Spec, blockAppSigsUninitSpec]; sep_perm)
      (fun rb rb' => by
        rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
        dsimp only [blkV4Spec, blockAppSigsUninitSpec]; sep_perm)
      (AbiCallOk.mono_ctx hctx_block (block_app_sigs_sym_ok mask 0#64 hsym_block happ_ne0))
  have hRetFn : raiseCodeCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) retV4Spec) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) rfl rfl (Nat.le_refl _)
      (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [retV4Spec, syscallRetOkSpec]; exact Entails.rfl)
      (fun rb rb' => by
        rw [readCallConvArgs_cc1_1, readCallConvRets_cc1_1]
        dsimp only [retV4Spec, syscallRetOkSpec]; exact Entails.rfl)
      (AbiCallOk.mono_ctx hctx_ret (syscall_ret_sym_fast_ok hsym_ret))
  have hRestFn : raiseCodeCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "__restore_sigs")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) restV4Spec) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) rfl rfl (Nat.le_refl _)
      (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [restV4Spec, restoreSigsDeliverSigabrtSpec]; sep_perm)
      (fun _ _ => by dsimp only [restV4Spec, restoreSigsDeliverSigabrtSpec]; exact Entails.rfl)
      (AbiCallOk.mono_ctx hctx_restore
        (restore_sigs_deliver_sigabrt_sym_ok .full dqFs mask blockedMask acts outBytes errBytes entries hsym_restore))
  have hLower := raise_lower_l2 pl (raiseCodeCtx pl) envCtx hctx_code
    hven_block hven_ret hven_restore
    (fun sp hcall => by
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact hBlkFn
      · cases h
      · cases h
      · cases h)
    (fun sp hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · cases h
      · exact hRetFn
      · cases h
      · cases h)
    (fun sp hcall => by
      rcases hcall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
      · cases h
      · cases h
      · exact hRestFn
      · cases h)
    (fun sp hcall pc0 rb tp0 halign => by
      rcases hcall with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · cases h
      · dsimp only [tkillSvcSpec, List.map, Arm64Loc.readMachineRegs]
        apply Reaches.mono_pre (P' :=
          ⌜rb.x8 = 130#64 ∧ rb.x0 = 1#64 ∧ rb.x1 = 6#64 ∧ (acts LINUX_SIGABRT).handler = SIG_DFL⌝ ∗
          ((raiseCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ∗
            regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn 0#64 ∗
            tpidrOwn .discarded tp0))
        · sep_perm
        apply Reaches.pure_left
        rintro ⟨hx8, hx0, hx1, hdfl⟩
        have hcode : (raiseCodeCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord)) ⊢
            codeAt pc0 (leBytes32 svc0InstrWord) := sepConj_elim_right _ _
        refine Reaches.step_sys_tkill_sigabrt_blocked_in_ctx hcode halign hx8
          (by rw [hx0]; rfl) (by rw [hx1]; rfl)
          hdfl (app_mask_blocks_sigabrt mask) ?_
        rw [BitVec.zero_or]
        refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
        refine Entails.trans ?_
          (pure_sepConj_intro_left rfl
            (sepConj_mono_right _ (sepExists_intro _ 0#64)))
        sep_cancel)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower (by
    intro args ab hAb
    dsimp only [v4Spec]
    intro_one64 args
    rename_i x0
    have hab0_ne0 : ab 0 ≠ 0#64 := hAb.alloca_ne_zero 0 (by decide) (by decide)
    dsimp only [raise_l2, allocaRes, allocaResAux]
    rw [split_alloca_128 (ab 0)]
    refine Entails.trans (by sep_perm) ?_
    apply pure_sepConj_elim_left
    rintro ⟨hx0_sig, hdfl, hunblk, hexit⟩
    wp_erased_enter
    wp_erased_pure
    refine wpOps_call_ret64_arm64 (spec := blkV4Spec)
      (F := ptsToUninit (ab 0 + 8#64) 120 ∗
        ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
        sigActionsOwn acts ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dqFs entries ∗ tpidrOwn .discarded tp)
      (postBody := fun rv =>
        ⌜rv = 0#64⌝ ∗ sigMaskOwn blockedMask ∗ sigPendingOwn 0#64 ∗
        ptsTo (ab 0) .full (leBytes64 mask))
      ?_ ?_ ?_ ?_ ?_
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · dsimp only [blkV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hab0_ne0, BitVec.zero_and⟩ Entails.rfl))
      sep_perm
    · intro rv
      dsimp only [blkV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
      exact Entails.rfl
    · intro rets hne
      dsimp only [blkV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
      close_non_w64_rets rets hne
    · intro _rvBlk
      wp_erased_pure
      refine Entails.trans (Q :=
        ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
        (ptsToUninit (ab 0 + 8#64) 120 ∗
          sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn 0#64 ∗
          ptsTo (ab 0) .full (leBytes64 mask) ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗
          fsEntries dqFs entries ∗ tpidrOwn .discarded tp))
        (by dsimp only [ptsToU32]; sep_cancel) ?_
      refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
        (hAddr := by
          dsimp only [envGet_zero, envGet_succ, evalBinOp, Val.as64]
          change tp + -0xa8#64 = tp - 0xa8#64
          exact (BitVec.sub_eq_add_neg tp 0xa8#64).symm)
        (hLen := rfl) ?_
      rw [val_decodeLE_w32]
      wp_erased_pure
      refine wpOps_call_ret64_arm64 (spec := tkillSvcSpec)
        (F := ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
          ptsToUninit (ab 0 + 8#64) 120 ∗
          ptsTo (ab 0) .full (leBytes64 mask) ∗
          stdoutStream outBytes ∗ stderrStream errBytes ∗
          fsEntries dqFs entries ∗ tpidrOwn .discarded tp)
        (postBody := fun rv =>
          ⌜rv = 0#64⌝ ∗ sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn SIGABRT_BIT)
        ?_ ?_ ?_ ?_ ?_
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      · dsimp only [tkillSvcSpec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
        have hsext1 : BitVec.signExtend 64 (1#32 : BitVec 32) = 1#64 := rfl
        have hsig6 :
            ((BitVec.zeroExtend 64 (BitVec.truncate 32 x0) <<< (0x20#64 : BitVec 64).toNat).sshiftRight
              (0x20#64 : BitVec 64).toNat) = 6#64 := by
          rw [hx0_sig]; decide
        refine Entails.trans ?_
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hsext1, hsig6, hdfl⟩ Entails.rfl))
        sep_perm
      · intro _; dsimp only [tkillSvcSpec]; exact Entails.rfl
      · intro rets hne
        dsimp only [tkillSvcSpec]
        close_non_w64_rets rets hne
      · intro rvTk
        refine Entails.trans (by sep_perm) ?_
        apply pure_sepConj_elim_left
        intro hrvTk
        subst hrvTk
        refine wpOps_call_ret64_arm64 (spec := retV4Spec)
          (F := sigActionsOwn acts ∗ sigMaskOwn blockedMask ∗ sigPendingOwn SIGABRT_BIT ∗
            ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
            ptsToUninit (ab 0 + 8#64) 120 ∗
            ptsTo (ab 0) .full (leBytes64 mask) ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗
            fsEntries dqFs entries ∗ tpidrOwn .discarded tp)
          (postBody := fun rv => ⌜rv = 0#64⌝)
          ?_ ?_ ?_ ?_ ?_
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · dsimp only [retV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
          exact pure_sepConj_intro_left (by decide) Entails.rfl
        · intro _; dsimp only [retV4Spec, envGetList, List.map, envGet_zero, envGet_succ]; exact Entails.rfl
        · intro rets hne
          dsimp only [retV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
          close_non_w64_rets rets hne
        · intro _rvRet
          wp_erased_pure
          refine wpOps_call_ret64_arm64 (spec := restV4Spec)
            (F := ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
              ptsToUninit (ab 0 + 8#64) 120 ∗ tpidrOwn .discarded tp)
            (postBody := fun _ => ⌜False⌝)
            ?_ ?_ ?_ ?_ ?_
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          · dsimp only [restV4Spec, envGetList, List.map, envGet_zero, envGet_succ, evalBinOp]
            rw [BitVec.zero_or]
            refine Entails.trans ?_
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hab0_ne0, hunblk, hdfl, hexit⟩ Entails.rfl))
            sep_cancel
          · intro _; exact Entails.rfl
          · intro _ _; exact Entails.rfl
          · intro _; exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 192) ?_ ?_ hOk
  · intro rb
    dsimp only [raiseSigabrtSpec]
    rw [readCallConvArgs_cc1_1]
    dsimp only [v4Spec]
    sep_perm
  · intro _ _
    dsimp only [raiseSigabrtSpec, v4Spec]
    exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)

@[fn_spec "raise"]
theorem raise_sigabrt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "raise")
      (raiseCodeCtx pl)
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hsym]
  exact raise_sigabrt_atom_ok onExit pl tp dqTid dqFs acts mask outBytes errBytes entries
    hsym_block hsym_ret hsym_restore happ_ne0 hven_block hven_ret hven_restore

/-! ## 5. `abort()` (`abortAtom`, `stackNeed := 256`) & Additive Placement/Context Bundles -/

abbrev MuslRustAbortCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded abortAtom pl ∗ raiseCodeCtx pl

instance instSepPersistentMuslRustAbortCtx (pl : LinkPlacement) :
    SepPersistent (MuslRustAbortCtx pl) := by
  unfold MuslRustAbortCtx; infer_instance

theorem abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64)
    (hven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr abortAtom.id)
      (MuslRustAbortCtx pl)
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  let exitProp : Prop :=
    ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }
  let raiseV4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args =>
        match args with
        | [.int .w64 sig] =>
            ⌜sig.truncate 32 = LINUX_SIGABRT ∧
              (acts LINUX_SIGABRT).handler = SIG_DFL ∧
              (mask &&& SIGABRT_BIT) = 0#64 ∧ exitProp⌝ ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
            sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 1 ∧ sp = { raiseV4Spec with cc := 1 }
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [] =>
            ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧
              (mask &&& SIGABRT_BIT) = 0#64 ∧ exitProp⌝ ∗
            tpidrOwn .discarded tp ∗
            ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
            sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
            stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries
        | _ => ⌜False⌝
      post := fun _ _ => ⌜False⌝ }
  have hctx_code : MuslRustAbortCtx pl ⊢ CodeAtomLoaded abortAtom pl := sepConj_elim_left _ _
  have hctx_raise : MuslRustAbortCtx pl ⊢ raiseCodeCtx pl := sepConj_elim_right _ _
  have hRaiseFn : MuslRustAbortCtx pl ⊢
      FnSpecAt onExit (pl.symAddr "raise")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 192 .sysv) { raiseV4Spec with cc := 1 }) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) rfl rfl (Nat.le_refl _)
      (fun rb => by rw [readCallConvArgs_cc1_1]; dsimp only [raiseV4Spec, raiseSigabrtSpec]; sep_perm)
      (fun _ _ => by dsimp only [raiseV4Spec, raiseSigabrtSpec]; exact Entails.rfl)
      (AbiCallOk.mono_ctx hctx_raise
        (raise_sigabrt_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
          hsym_raise hsym_block hsym_ret hsym_restore happ_ne0 hven_block hven_ret hven_restore))
  have hVenLive : MuslRustAbortCtx pl ⊢ AtomLiveVeneersLoaded abortAtom abort_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => ?_)
    have h0c : ∀ r ∈ abortAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) →
        isLiveAtomOffset abort_hints r.offset → r.offset = 0x0c := by
      unfold isLiveAtomOffset; decide
    rw [h0c r hr hk hlive]; exact hven_abort_raise
  have hLower := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := abort_l2) (fnLo := abort_l1)
    (hPers := (inferInstance : SepPersistent (MuslRustAbortCtx pl))) rfl (Entails.refl _)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased (MuslRustAbortCtx pl)
      (inferInstance : SepPersistent (MuslRustAbortCtx pl)) abort_l1 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch (MuslRustAbortCtx pl))
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit abortAtom pl (MuslRustAbortCtx pl)
      abort_ccTable abort_cc abort_hints abort_l1 envCtx
      rfl (fun _ h => h) (by decide) hctx_code hVenLive Generated.AbortDecomp.abort_atom_ok
      (fun desc calleeCc sig spec hMem hCc hSig hCall => by
        simp only [abort_hints, List.mem_singleton] at hMem
        subst hMem
        change some cc1_1 = some calleeCc at hCc; cases hCc
        rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
        rcases hCall with ⟨_, _, rfl⟩
        refine ⟨rfl, ?_⟩
        simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
          BitVec.add_zero] using hRaiseFn))
  have hAlloc : abort_l2.allocas = [] := by
    rw [abort_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (v4Spec := v4Spec) hAlloc (Nat.le_refl 256)
    (fun rb => by dsimp only [abortSpec, readCallConvArgs, abort_cc, v4Spec, List.map]; sep_perm)
    (fun _ _ => by dsimp only [abortSpec, v4Spec]; exact Entails.rfl)
    hLower ?_
  intro args ab
  match args with
  | [] =>
    dsimp only [v4Spec]
    apply pure_sepConj_elim_left
    rintro ⟨hdfl, hunblk, hexit⟩
    wp_erased_enter_l2
    wp_erased_pure
    refine wpOps_call_ret64_arm64 (spec := { raiseV4Spec with cc := 1 }) (F := emp)
      (postBody := fun _ => ⌜False⌝) ?_ ?_ ?_ ?_ ?_
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only [raiseV4Spec, envGetList, List.map, envGet_zero, envGet_succ]
      refine Entails.trans ?_
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hdfl, hunblk, hexit⟩ Entails.rfl))
      sep_perm
    · intro _; exact Entails.rfl
    · intro _ _; exact Entails.rfl
    · intro _; exact pure_sepConj_elim_left False.elim
  | _ :: _ =>
    exact pure_elim False.elim

@[fn_spec "abort"]
theorem abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "abort" = pl.atomAddr abortAtom.id)
    (hsym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide)
    (hven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "abort")
      (MuslRustAbortCtx pl)
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hsym]
  exact abort_atom_ok onExit pl tp dqTid dqFs acts mask outBytes errBytes entries
    hsym_raise hsym_block hsym_ret hsym_restore happ_ne0
    hven_abort_raise hven_block hven_ret hven_restore

/-- Additive symbol-resolution, `.rodata` non-null, and veneer-absence placement bundle for
    `MuslRust`'s `raise(SIGABRT)` and `abort()` chain (`D1.A`). -/
structure MuslRustAbortPlacement (pl : LinkPlacement) : Prop where
  sym_abort : pl.symAddr "abort" = pl.atomAddr abortAtom.id := by decide
  sym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id := by decide
  sym_block_app : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id := by decide
  sym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  app_mask_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide
  ven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none := by decide
  ven_raise_block : pl.veneerAt raiseAtom.id 0x18 = none := by decide
  ven_raise_ret : pl.veneerAt raiseAtom.id 0x30 = none := by decide
  ven_raise_restore : pl.veneerAt raiseAtom.id 0x3c = none := by decide

theorem muslRust_raise_sigabrt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustAbortPlacement pl) (hctx : ctx ⊢ raiseCodeCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "raise") ctx
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (raise_sigabrt_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
      hpl.sym_raise hpl.sym_block_app hpl.sym_ret hpl.sym_restore hpl.app_mask_ne0
      hpl.ven_raise_block hpl.ven_raise_ret hpl.ven_raise_restore)

theorem muslRust_abort_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustAbortPlacement pl) (hctx : ctx ⊢ MuslRustAbortCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "abort") ctx
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (abort_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
      hpl.sym_abort hpl.sym_raise hpl.sym_block_app hpl.sym_ret hpl.sym_restore hpl.app_mask_ne0
      hpl.ven_abort_raise hpl.ven_raise_block hpl.ven_raise_ret hpl.ven_raise_restore)

end -- public section

end VerifiedLibraries.MuslRust
