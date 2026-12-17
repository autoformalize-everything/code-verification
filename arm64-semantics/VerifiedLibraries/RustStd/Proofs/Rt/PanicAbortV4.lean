/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Rt.PanicAbortV4

import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics

/-!
# ProofLib V4 Certificates for `PanicAbort` (`PanicAbortV4`)

Certifies L0→L1 (`checkArm64Atom`) and L1→L2 (`checkRaise`) lowering for all five
`libpanic_abort` / `std::process::abort` wrappers:
- `abort_internal` (`12` B, `16` B frame → `abort`),
- `std::process::abort` (`12` B, `16` B frame → `abort_internal`),
- `__rust_abort` (`12` B, `16` B frame → `std::process::abort`),
- `__rust_start_panic` (`12` B, `16` B frame → `__rust_abort`),
- `rust_panic` (`64` B, `48` B frame → `__rust_start_panic`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Arm64.V4

private theorem checkRaise_refines_emp {fn1 fn2 : V4Fn}
    (h : checkRaise .erased fn1 L2Hints.default fn2 = true) :
    FnRefinesTerm arm64V4Arch .erased emp (inferInstance : SepPersistent emp) fn2 fn1 :=
  checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp) fn1 fn2 L2Hints.default
    (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu) h

private theorem ctx_entails_emp (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ emp :=
  affine_elim ctx

private theorem atomLiveVeneers_of_single {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (off : Nat)
    (honly : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (∃ b ∈ hints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
      r.offset = off)
    (hVen : pl.veneerAt atom.id off = none) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl :=
  Entails.trans (ctx_entails_emp ctx)
    (atomLiveVeneersLoaded_of_relocs fun r hmem hk hlive => by
      rw [honly r hmem hk hlive]; exact hVen)

private theorem abortWrapper_lower_l2 {onExit : ProcessOutcome → Prop} {atom : CodeAtom}
    {tgt : TargetRef} {hints : Arm64AtomHints} {l1 l2 : V4Fn}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} (s : Nat)
    (hFs : hints.frameSize = 16)
    (hCal : hints.callees = [{ sym := 0, target := tgt, addend := 0, ccId := 0, stackNeed := 0, flavor := .sysv }])
    (hData : hints.dataRefs = [])
    (hInd : hints.indCallees = [])
    (hIndC : hints.indCalls = [])
    (hGot : hints.gotPairs = [])
    (hGotR : hints.gotRefs = [])
    (hSyms : hints.syms = [])
    (hTailAlloc : hints.tailAllocCallees = [])
    (hIndExt : hints.indCalleesExt = [])
    (hTailInd : hints.tailAllocIndCallees = [])
    (hJumpExt : hints.jumpTablesExt = [])
    (hChunks : frameChunksNoLocalAllocas hints.chunks = true)
    (hCc : rustStdCallConvTable.lookup l1.cc = some cc0_0)
    (hTls : hints.tlsDescRefs = [])
    (hNoTls : fnUsesTlsBase l1 = false)
    (hAlloc : l2.allocas = l1.allocas)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hCert1 : checkArm64Atom atom rustStdCallConvTable hints l1 = true)
    (hCert2 : checkRaise .erased l1 L2Hints.default l2 = true)
    (hWeak : pl.isUndefWeakTarget tgt = false)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget tgt 0) (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc0_0 (16 + s) .sysv l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx
    rustStdCallConvTable cc0_0 hints l1 envCtx s (fun _ => s)
    hCc (fun l hl => hl) hNoTls hCode hVen hCert1 (fun _ _ => Nat.le_refl s)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      have hdesc : desc = { sym := 0, target := tgt, addend := 0, ccId := 0, stackNeed := 0, flavor := .sysv } := by
        simpa [hCal] using hmem
      subst hdesc
      have hcc' : calleeCc = cc0_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
      subst hcc'
      have hsig' : sig = CallSig.c 0 0 s .sysv := by simpa using hsig.symm
      subst hsig'
      exact ⟨hWeak, hCall spec hcall⟩)
    (by intro desc hmem; simp [hData] at hmem)
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [hInd] at hmem)
    (by intro desc _ _ _ _ hmem; simp [hInd] at hmem)
    (hTailTop := Or.inl hChunks)
    (hIndCalls := by intro desc _ _ _ hmem; simp [hIndC] at hmem)
    (by intro desc hmem; simp [hGot] at hmem)
    (by intro desc hmem; simp [hTls] at hmem)
    (hGotRefs := by intro desc hmem; simp [hGotR] at hmem)
    (hSyms := by intro desc hmem; simp [hSyms] at hmem)
    (hNoTailAlloc := by intro d hmem; simp [hTailAlloc] at hmem)
    (hNoIndExt := by intro d hmem; simp [hIndExt] at hmem)
    (hNoTailInd := hTailInd)
    (hJumpTablesExt := by intro d hmem; simp [hJumpExt] at hmem)
  rw [hFs] at hL1
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAlloc (ctx_entails_emp ctx)
    (checkRaise_refines_emp hCert2) hL1
  exact hL2.forget

public section

theorem abortInternal_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (s : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom pl)
    (hVen : pl.veneerAt rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom.id 0x08 = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "abort") (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom.id)
      ctx envCtx cc0_0 (16 + s) .sysv abortInternal_l2 :=
  abortWrapper_lower_l2 (hints := abortInternal_hints) (l1 := abortInternal_l1) (l2 := abortInternal_l2)
    s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl hCode
    (atomLiveVeneers_of_single 0x08 (by decide) hVen) abortInternal_cert1 abortInternal_cert2
    (by simp [LinkPlacement.isUndefWeakTarget])
    (fun spec hc => by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall spec hc)

theorem stdProcessAbort_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (s : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std7process5abortAtom pl)
    (hVen : pl.veneerAt rNvNtCsiKaSbYLw9fL_3std7process5abortAtom.id 0x08 = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtCsiKaSbYLw9fL_3std7process5abortAtom.id)
      ctx envCtx cc0_0 (16 + s) .sysv stdProcessAbort_l2 :=
  abortWrapper_lower_l2 (hints := stdProcessAbort_hints) (l1 := stdProcessAbort_l1) (l2 := stdProcessAbort_l2)
    s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl hCode
    (atomLiveVeneers_of_single 0x08 (by decide) hVen) stdProcessAbort_cert1 stdProcessAbort_cert2
    (by simp [LinkPlacement.isUndefWeakTarget])
    (fun spec hc => by
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        (congrArg (fun a => ctx ⊢ FnSpecAt onExit a (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec))
          (congrArg pl.atomAddr (by decide : rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom.id = _))).mp
          (hCall spec hc))

theorem rustAbort_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (s : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom.id 0x08 = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std7process5abort")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom.id)
      ctx envCtx cc0_0 (16 + s) .sysv rustAbort_l2 :=
  abortWrapper_lower_l2 (hints := rustAbort_hints) (l1 := rustAbort_l1) (l2 := rustAbort_l2)
    s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl hCode
    (atomLiveVeneers_of_single 0x08 (by decide) hVen) rustAbort_cert1 rustAbort_cert2
    (by simp [LinkPlacement.isUndefWeakTarget])
    (fun spec hc => by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall spec hc)

theorem rustStartPanic_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (s : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom.id 0x08 = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom.id)
      ctx envCtx cc0_0 (16 + s) .sysv rustStartPanic_l2 :=
  abortWrapper_lower_l2 (hints := rustStartPanic_hints) (l1 := rustStartPanic_l1) (l2 := rustStartPanic_l2)
    s rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl hCode
    (atomLiveVeneers_of_single 0x08 (by decide) hVen) rustStartPanic_cert1 rustStartPanic_cert2
    (by simp [LinkPlacement.isUndefWeakTarget])
    (fun spec hc => by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall spec hc)

theorem rustPanic_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (s : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom pl)
    (hVen : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom.id 0x0c = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 s .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom.id)
      ctx envCtx cc0_0 (48 + s) .sysv rustPanic_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom pl ctx rustStdCallConvTable cc0_0
    rustPanic_hints rustPanic_l1 envCtx s (fun _ => s)
    rfl (fun l hl => hl) (by decide) hCode
    (atomLiveVeneers_of_single 0x0c (by decide) hVen)
    rustPanic_cert1 (fun _ _ => Nat.le_refl s)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      have hdesc : desc = { sym := 0, target := .sym "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic" false,
                            addend := 0, ccId := 0, stackNeed := 0, flavor := .sysv } := by
        simpa [rustPanic_hints] using hmem
      subst hdesc
      have hcc' : calleeCc = cc0_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
      subst hcc'
      have hsig' : sig = CallSig.c 0 0 s .sysv := by simpa using hsig.symm
      subst hsig'
      refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall spec hcall)
    (by intro desc hmem; simp [rustPanic_hints] at hmem)
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [rustPanic_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [rustPanic_hints] at hmem)
    (by intro desc hmem; simp [rustPanic_hints] at hmem)
    (by intro desc hmem; simp [rustPanic_hints] at hmem)
  have hL2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines rfl (ctx_entails_emp ctx)
    (checkRaise_refines_emp rustPanic_cert2) hL1
  exact hL2.forget

/-- V4 WP proof for any 16-byte diverging abort wrapper (`abortInternal_l2` .. `rustStartPanic_l2`). -/
theorem abortWrapper_wpFn {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {P : SepProp} {post tailPost : List Val → SepProp}
    {args : List Val}
    (hCall : envCtx.calls 0 (ccId_gpr 0 0) { cc := ccId_gpr 0 0, pre := fun _ => P, post := fun _ _ => ⌜False⌝ }) :
    (P ∗ allocaRes abortInternal_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg abortInternal_l2 ab post tailPost (fun out _ => onExit out) args := by
  apply wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := abortInternal_l2.blocks[0]!) rfl
  refine wpOps_call_erased_rule (A := arm64V4Arch)
    (spec := { cc := ccId_gpr 0 0, pre := fun _ => P, post := fun _ _ => ⌜False⌝ })
    (F := allocaRes abortInternal_l2.allocas ab) (hCall := hCall)
    (hPre := by rw [arm64V4Arch_logic_sepConj]; exact Entails.rfl)
    (hCont := fun _ => ?_)
  rw [arm64V4Arch_logic_sepConj]
  exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

/-- V4 WP proof for `rust_panic` (`rustPanic_l2`). -/
theorem rustPanic_wpFn {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {P : SepProp} {post tailPost : List Val → SepProp}
    {args : List Val}
    (hCall : envCtx.calls 0 (ccId_gpr 0 0) { cc := ccId_gpr 0 0, pre := fun _ => P, post := fun _ _ => ⌜False⌝ }) :
    (P ∗ allocaRes rustPanic_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg rustPanic_l2 ab post tailPost (fun out _ => onExit out) args := by
  apply wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := rustPanic_l2.blocks[0]!) rfl
  refine wpOps_call_erased_rule (A := arm64V4Arch)
    (spec := { cc := ccId_gpr 0 0, pre := fun _ => P, post := fun _ _ => ⌜False⌝ })
    (F := allocaRes rustPanic_l2.allocas ab) (hCall := hCall)
    (hPre := by rw [arm64V4Arch_logic_sepConj]; exact Entails.rfl)
    (hCont := fun _ => ?_)
  rw [arm64V4Arch_logic_sepConj]
  exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

end

end VerifiedLibraries.RustStd
