/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Snprintf.Atoms
public import VerifiedLibraries.Musl.Proofs.Snprintf.Defs

import ProofLib.Sep.Tactics
import ProofLib.BV.Solve
import ProofLib.Pure.Bytes
import ProofLib.ABI.RodataReloc
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.Musl.Proofs.Snprintf.WpFast
import VerifiedLibraries.Musl.Generated.SnprintfV4Certs

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.SnprintfV4Certs

private theorem towrite_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded towriteAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded towriteAtom pl)
    (hStackLe : ∀ d ∈ towrite_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ towrite_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ towrite_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr towriteAtom.id) ctx envCtx
      (snprintfCcC 1 1)
      (towrite_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout towrite_hints.frameSize towrite_hints.chunks) towrite_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers towrite_l2 towrite_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      towrite_l1 towrite_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) towrite_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := towrite_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit towriteAtom pl ctx snprintfCcTable
      (snprintfCcC 1 1)
      towrite_hints towrite_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen towrite_cert1
      hStackLe hCalls hDataRefs)

private theorem snWrite_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded sn_writeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded sn_writeAtom pl)
    (hStackLe : ∀ d ∈ snWrite_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ snWrite_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ snWrite_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr sn_writeAtom.id) ctx envCtx
      (snprintfCcC 3 1)
      (snWrite_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout snWrite_hints.frameSize snWrite_hints.chunks) snWrite_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers snWrite_l2 snWrite_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      snWrite_l1 snWrite_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) snWrite_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := snWrite_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit sn_writeAtom pl ctx snprintfCcTable
      (snprintfCcC 3 1)
      snWrite_hints snWrite_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen snWrite_cert1
      hStackLe hCalls hDataRefs)

private theorem fwritex_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded fwritexAtom pl)
    (hStackLe : ∀ d ∈ fwritex_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ fwritex_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ fwritex_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr fwritexAtom.id) ctx envCtx
      (snprintfCcC 3 1)
      (fwritex_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout fwritex_hints.frameSize fwritex_hints.chunks) fwritex_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers fwritex_l2 fwritex_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      fwritex_l1 fwritex_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) fwritex_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := fwritex_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit fwritexAtom pl ctx snprintfCcTable
      (snprintfCcC 3 1)
      fwritex_hints fwritex_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen fwritex_cert1
      hStackLe hCalls hDataRefs)

private theorem popArg_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCalleeDesc → Nat := fun d => d.stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded pop_argAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded pop_argAtom pl)
    (hStackLe : ∀ d ∈ popArg_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndStackLe : ∀ d ∈ popArg_hints.indCalleesExt, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ popArg_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (tgt : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ popArg_hints.indCalleesExt →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd tgt desc.ccId spec →
      ctx ⊢ FnSpecAt onExit tgt (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ popArg_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hJumpTables : ∀ (d : Arm64JumpTableDesc), d ∈ popArg_hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr pop_argAtom.id) ctx envCtx
      (snprintfCcC 3 0)
      (popArg_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout popArg_hints.frameSize popArg_hints.chunks) popArg_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers popArg_l2 popArg_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      popArg_l1 popArg_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) popArg_cert2
  have hLow : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr pop_argAtom.id) ctx envCtx
      (snprintfCcC 3 0)
      (popArg_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout popArg_hints.frameSize popArg_hints.chunks) popArg_l1 :=
    Arm64AbiLowerSoundTermTpidrWithEnv.to_with
      (arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit pop_argAtom pl ctx snprintfCcTable
        (snprintfCcC 3 0)
        popArg_hints popArg_l1 (fun _ => envCtx) maxCalleeStack calleeStack
        (indCalleeStack := indCalleeStack)
        (hcc := rfl) (hPres := fun _ hl => hl) (hCode := hCode) (hVen := hVen) (hChk := popArg_cert1)
        (hStackLe := hStackLe) (hIndStackLe := hIndStackLe)
        (hCalls := fun _ d cc s sp _ hd hcc hsig hc => hCalls d cc s sp hd hcc hsig hc)
        (hCallsInd := fun _ d cc s t sp _ hd hcc hsig hc => hCallsInd d cc s t sp hd hcc hsig hc)
        (hDataRefs := fun _ d _ hd => hDataRefs d hd)
        (hJumpTables := fun _ d _ hd => hJumpTables d hd))
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := popArg_l1) rfl Entails.rfl hRef hLow

private theorem padPart0_lower
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded pad_part_0Atom pl)
    (hStackLe : ∀ d ∈ padPart0_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ padPart0_hints.callees →
      snprintfCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ padPart0_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr pad_part_0Atom.id) ctx envCtx
      (snprintfCcC 4 0)
      (padPart0_hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout padPart0_hints.frameSize padPart0_hints.chunks) padPart0_l2 := by
  have hPers : arm64V4Arch.logic.Persistent ctx := ‹SepPersistent ctx›
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPers padPart0_l2 padPart0_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx hPers
      padPart0_l1 padPart0_l2 (L2Hints.canonical .erased)
      (fun _ _ h => by cases h)
      (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) padPart0_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := padPart0_l1) rfl Entails.rfl hRef
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit pad_part_0Atom pl ctx snprintfCcTable
      (snprintfCcC 4 0)
      padPart0_hints padPart0_l1 envCtx maxCalleeStack calleeStack
      rfl (fun _ hl => hl) hCode hVen padPart0_cert1
      hStackLe hCalls hDataRefs)

/-! ## Local WP Macros & Callee V4 Spec Adapters -/

local macro "wp_blk" : tactic =>
  `(tactic| (apply wpBlockTerm_step_erased rfl; simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, List.reverse, List.reverseAux]))

local macro "wp_pure_run" : tactic =>
  `(tactic| repeat wp_pure_fast_step)

local macro "wp_arg_clean" : tactic =>
  `(tactic| (simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Val.as64, Val.asInt, Val.asBool, evalCmpPred, W.bits, ↓reduceDIte, BitVec.zero_or]))

private theorem pure_sep_intro' {φ : Prop} {P Q : SepProp} (h : φ) (hPQ : P ⊢ Q) :
    P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm) (sepConj_mono (pure_intro h) hPQ)

private theorem emp_to_ven_none {pl : LinkPlacement} {ctx : SepProp} {atom : CodeAtom}
    (hpl : SnprintfPlacement pl) : ctx ⊢ AtomVeneersLoaded atom pl := by
  have h1 : ctx ⊢ emp := by
    have := sepConj_elim_right ctx emp
    rwa [sepConj_emp] at this
  exact Entails.trans h1 (atomVeneersLoaded_of_noVeneers (hpl.veneer_none atom.id))

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 dst, .int .w64 src, .int .w64 len =>
        ⌜srcBs.length = len.toNat ∧
          dst.toNat + len.toNat ≤ 2 ^ 64 ∧
          src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst len.toNat ∗
        ptsTo src dq srcBs
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [a0, a1, _], [r0] =>
      match a0, a1, r0 with
      | .int .w64 dst, .int .w64 src, .int .w64 ret =>
        ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret = dst⌝
      | _, _, _ => ⌜False⌝
    | _, _ => ⌜False⌝

private theorem memcpyV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sig : CallSig}
    (hsig : callConvToCallSig? (snprintfCcC 3 1) 0 .sysv = some sig)
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (V4CallSpec.toCallSpec sig (memcpyV4Spec dq srcBs)) := by
  have hsigEq : sig = CallSig.c 3 1 0 := by
    simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
    exact hsig.symm
  subst hsigEq
  refine fnSpecAt_v4_of_abiCallOk_bupd_pre (abi := snprintfMemcpyUninitSpec dq srcBs)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hmemcpy
  · change (memcpyV4Spec dq srcBs).pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
      |==> (snprintfMemcpyUninitSpec dq srcBs).pre rb
    dsimp only [memcpyV4Spec, snprintfMemcpyUninitSpec]
    exact bupd_intro _
  · change (snprintfMemcpyUninitSpec dq srcBs).post rb rb' ⊢
      (memcpyV4Spec dq srcBs).post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
    dsimp only [memcpyV4Spec, snprintfMemcpyUninitSpec]
    exact Entails.rfl

private def memsetV4Spec : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 dst, .int .w64 _, .int .w64 len =>
        ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst len.toNat
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [a0, a1, a2], [r0] =>
      match a0, a1, a2, r0 with
      | .int .w64 dst, .int .w64 ch, .int .w64 len, .int .w64 ret =>
        ptsTo dst .full (List.replicate len.toNat (ch.truncate 8)) ∗ ⌜ret = dst⌝
      | _, _, _, _ => ⌜False⌝
    | _, _ => ⌜False⌝

private theorem memsetV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sig : CallSig}
    (hsig : callConvToCallSig? (snprintfCcC 3 1) 0 .sysv = some sig)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (V4CallSpec.toCallSpec sig memsetV4Spec) := by
  have hsigEq : sig = CallSig.c 3 1 0 := by
    simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
    exact hsig.symm
  subst hsigEq
  refine fnSpecAt_v4_of_abiCallOk_bupd_pre (abi := snprintfMemsetUninitSpec)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hmemset
  · change memsetV4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
      |==> snprintfMemsetUninitSpec.pre rb
    dsimp only [memsetV4Spec, snprintfMemsetUninitSpec]
    exact bupd_intro _
  · change snprintfMemsetUninitSpec.post rb rb' ⊢
      memsetV4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
    dsimp only [memsetV4Spec, snprintfMemsetUninitSpec]
    exact Entails.rfl

private def fwritexBufV4Spec (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac)
    (written addBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = srcPtr ∧
          x1 = BitVec.ofNat 64 addBs.length ∧
          x2 = fPtr ∧
          written.length + addBs.length ≤ 80 ∧
          srcPtr.toNat + addBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo srcPtr dq addBs ∗
        SnBufFileOwn fPtr bufPtr written
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = BitVec.ofNat 64 addBs.length⌝ ∗
        ptsTo srcPtr dq addBs ∗
        SnBufFileOwn fPtr bufPtr (written ++ addBs)
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_fwritexBufV4Spec_pre (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac)
    (written addBs : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((fwritexBufV4Spec fPtr bufPtr srcPtr dq written addBs).pre args) := by
  dsimp only [fwritexBufV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> infer_instance
  · infer_instance

private instance sepNoTpidr_fwritexBufV4Spec_post (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac)
    (written addBs : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((fwritexBufV4Spec fPtr bufPtr srcPtr dq written addBs).post args rets) := by
  dsimp only [fwritexBufV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> infer_instance
  · infer_instance

/-! ## 1. `__towrite` (`towriteAtom`) -/

private def towriteV4Spec (fPtr bufPtr : BitVec 64) : V4CallSpec SepProp where
  cc := ccIdC1_1
  pre := fun args =>
    match args with
    | [a0] =>
      match a0 with
      | .int .w64 x0 =>
        ⌜x0 = fPtr⌝ ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (List.replicate 16 0#8) ∗
        ptsTo (fPtr + 32#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsToU64 (fPtr + 56#64) .full 0#64 ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 96#64) .full 80#64 ∗
        ptsToU32 (fPtr + 136#64) .full 0#32
      | _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = 0#64⌝ ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo (fPtr + 8#64) .full (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
        ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
        ptsToU64 (fPtr + 40#64) .full bufPtr ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 96#64) .full 80#64 ∗
        ptsToU32 (fPtr + 136#64) .full 0xffffffff#32
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_towriteV4Spec_pre (fPtr bufPtr : BitVec 64) (args : List Val) :
    SepNoTpidr ((towriteV4Spec fPtr bufPtr).pre args) := by
  dsimp only [towriteV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU32 ptsToU64; infer_instance)
  · infer_instance

private instance sepNoTpidr_towriteV4Spec_post (fPtr bufPtr : BitVec 64) (args rets : List Val) :
    SepNoTpidr ((towriteV4Spec fPtr bufPtr).post args rets) := by
  dsimp only [towriteV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU32 ptsToU64; infer_instance)
  · infer_instance

private theorem ptsTo_pair64_split (p a b : BitVec 64) :
    ptsTo p .full (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  have hlen : (Arm64.leBytes64 a).length = 8 := by simp [Arm64.leBytes64]
  have hlenb : (Arm64.leBytes64 b).length = 8 := by simp [Arm64.leBytes64]
  unfold ptsToU64
  rw [ptsTo_append (by rw [hlen, hlenb]; decide), hlen]

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64 := by
  decide

public theorem towrite_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded towriteAtom pl)
    (fPtr bufPtr : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr towriteAtom.id) ctx (towriteSpec fPtr bufPtr) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False, callsInd := fun _ _ _ => False, symAddr := fun _ => 0#64 }
  have hLower := towrite_lower (onExit := onExit) pl ctx envCtx 0 (fun _ => 0)
    hcode (emp_to_ven_none hpl)
    (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
  refine abiCallOk_of_v4_noTpidr (spec := towriteV4Spec fPtr bufPtr) (target := towriteSpec fPtr bufPtr)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · change (towriteSpec fPtr bufPtr).pre rb ⊢ (towriteV4Spec fPtr bufPtr).pre [.int .w64 rb.x0]
    dsimp only [towriteSpec, towriteV4Spec]
    exact Entails.rfl
  · change (towriteV4Spec fPtr bufPtr).post [.int .w64 rb.x0] [.int .w64 rb'.x0] ⊢
      (towriteSpec fPtr bufPtr).post rb rb'
    dsimp only [towriteSpec, towriteV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [towriteV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨_, _⟩
    · cases a0 <;> try (dsimp only [towriteV4Spec]; exact pure_sepConj_elim_left False.elim)
      rename_i w0 x0
      cases w0 <;> try (dsimp only [towriteV4Spec]; exact pure_sepConj_elim_left False.elim)
      dsimp only [towriteV4Spec]
      conv => lhs; simp only [towrite_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
      refine pure_sepConj_elim_left fun hx0 => ?_
      subst x0
      -- Block 0
      wp_blk
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr + 136#64) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := fPtr + 136#64) (old := 0#32) (v := 0xffffffff#32)
        (by wp_arg_clean) (by wp_arg_clean; decide) ?_)
      wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_
      -- Block 1
      wp_blk
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 88#64) (dq := .full) (v := bufPtr)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 96#64) (dq := .full) (v := 80#64)
        (by wp_arg_clean; bv_omega) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_cons_store_full_erased (addr := fPtr + 8#64)
        (oldBs := List.replicate 16 0#8) (by wp_arg_clean) (by decide) ?_)
      rw [show envGet _ 0 = .v128 0#128 by rfl, encodeLE_w128_zero]
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 56#64) (old := 0#64) (v := bufPtr)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      rw [ptsTo_pair64_split (fPtr + 32#64) 0#64 0#64,
          show fPtr + 32#64 + 8#64 = fPtr + 40#64 by bv_omega]
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 32#64) (old := 0#64) (v := bufPtr + 80#64)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 40#64) (old := 0#64) (v := bufPtr)
        (by wp_arg_clean; try bv_omega) (by wp_arg_clean) ?_)
      apply wpOps_nil_erased
      apply wpTerm_ret_erased
      simp only [towrite_l2, allocaRes, allocaResAux, emp_sepConj,
        envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      refine Entails.trans ?_ (bupd_intro _)
      exact pure_sep_intro' trivial (by sep_perm)
    · dsimp only [towriteV4Spec]; exact pure_sepConj_elim_left False.elim

/-! ## 2. `sn_write` (`sn_writeAtom`) -/

private def snWriteFlushV4Spec (fPtr cPtr bufPtr dstPtr : BitVec 64)
    (written : List (BitVec 8)) (remCap : Nat) : V4CallSpec SepProp where
  cc := ccIdC3_1
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = fPtr ∧ x1 = 0#64 ∧ x2 = 0#64 ∧
          1 ≤ written.length ∧ written.length ≤ remCap ∧
          remCap < 2 ^ 64 ∧
          bufPtr.toNat + written.length ≤ 2 ^ 64 ∧
          dstPtr.toNat + (written.length + 1) ≤ 2 ^ 64⌝ ∗
        ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full dstPtr ∗
        ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 remCap) ∗
        ptsTo bufPtr .full written ∗
        ptsToUninit dstPtr (written.length + 1)
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [r0] =>
      match r0 with
      | .int .w64 ret =>
        ⌜ret = 0#64⌝ ∗
        ptsToU64 (fPtr + 40#64) .full bufPtr ∗
        ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗
        ptsToU64 cPtr .full (dstPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 (remCap - written.length)) ∗
        ptsTo bufPtr .full written ∗
        ptsTo dstPtr .full (written ++ [0#8])
      | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_snWriteFlushV4Spec_pre (fPtr cPtr bufPtr dstPtr : BitVec 64)
    (written : List (BitVec 8)) (remCap : Nat) (args : List Val) :
    SepNoTpidr ((snWriteFlushV4Spec fPtr cPtr bufPtr dstPtr written remCap).pre args) := by
  dsimp only [snWriteFlushV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try (unfold ptsToU64; infer_instance)
  · infer_instance

private instance sepNoTpidr_snWriteFlushV4Spec_post (fPtr cPtr bufPtr dstPtr : BitVec 64)
    (written : List (BitVec 8)) (remCap : Nat) (args rets : List Val) :
    SepNoTpidr ((snWriteFlushV4Spec fPtr cPtr bufPtr dstPtr written remCap).post args rets) := by
  dsimp only [snWriteFlushV4Spec]
  rcases rets with _ | ⟨r0, rets1⟩; · infer_instance
  rcases rets1 with _ | ⟨_, _⟩
  · cases r0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try (unfold ptsToU64; infer_instance)
  · infer_instance

public theorem sn_write_flush_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded sn_writeAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (fPtr cPtr bufPtr dstPtr : BitVec 64) (written : List (BitVec 8)) (remCap : Nat) :
    AbiCallOk onExit (pl.atomAddr sn_writeAtom.id) ctx
      (snWriteFlushSpec fPtr cPtr bufPtr dstPtr written remCap) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec => sym = 0 ∧ cc = ccIdC3_1 ∧ spec = memcpyV4Spec .full written
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hLower := snWrite_lower (onExit := onExit) pl ctx envCtx 0 (fun _ => 0)
    hcode (emp_to_ven_none hpl)
    (fun d hd => by
      simp only [snWrite_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; exact Nat.le_refl 0)
    (fun desc calleeCc sig spec hd hcc hsig hcall => by
      simp only [snWrite_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      obtain ⟨_, _, hsp⟩ := hcall
      subst hsp
      have hccEq : calleeCc = snprintfCcC 3 1 := by
        dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
        injection hcc with h; exact h.symm
      subst hccEq
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
        memcpyV4Spec_fnSpecAt hsig .full written (hmemcpy .full written))
  refine abiCallOk_of_v4_noTpidr
    (spec := snWriteFlushV4Spec fPtr cPtr bufPtr dstPtr written remCap)
    (target := snWriteFlushSpec fPtr cPtr bufPtr dstPtr written remCap)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · change (snWriteFlushSpec fPtr cPtr bufPtr dstPtr written remCap).pre rb ⊢
      (snWriteFlushV4Spec fPtr cPtr bufPtr dstPtr written remCap).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    dsimp only [snWriteFlushSpec, snWriteFlushV4Spec]
    exact Entails.rfl
  · change (snWriteFlushV4Spec fPtr cPtr bufPtr dstPtr written remCap).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0] ⊢
      (snWriteFlushSpec fPtr cPtr bufPtr dstPtr written remCap).post rb rb'
    dsimp only [snWriteFlushSpec, snWriteFlushV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [snWriteFlushV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [snWriteFlushV4Spec]
    conv => lhs; simp only [snWrite_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hpos, hle, hcap_lt, hbuf_va, hdst_va⟩ => ?_
    subst x0; subst x1; subst x2
    have hsub : bufPtr + BitVec.ofNat 64 written.length - bufPtr = BitVec.ofNat 64 written.length := by
      bv_omega
    have hule1 : (BitVec.ofNat 64 written.length).ule (BitVec.ofNat 64 remCap) = true := by
      rw [BitVec.ule_eq_decide]
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : written.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : remCap < 2 ^ 64)]
      omega
    have hremSub : BitVec.ofNat 64 remCap - BitVec.ofNat 64 written.length =
        BitVec.ofNat 64 (remCap - written.length) := by bv_omega
    -- Block 0
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 152#64) (dq := .full) (v := cPtr)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 40#64) (dq := .full)
      (v := bufPtr + BitVec.ofNat 64 written.length)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 56#64) (dq := .full) (v := bufPtr)
      (by wp_arg_clean) ?_)
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := cPtr) (dq := .full) (v := dstPtr)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := cPtr + 8#64) (dq := .full)
      (v := BitVec.ofNat 64 remCap)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_true_erased ?_ ?_
    · wp_arg_clean
      simp only [hule1, ↓reduceIte, hsub, bne_iff_ne]
      intro h; bv_omega
    -- Block 3
    wp_blk
    wp_pure_run
    rw [ptsToUninit_add (addr := dstPtr) (m := written.length) (n := 1) (by omega)]
    refine Entails.trans ?_ (wpOps_cons_call_erased (spec := memcpyV4Spec .full written)
      ⟨rfl, rfl, rfl⟩ (P := ptsToU64 (cPtr + 8#64) .full (BitVec.ofNat 64 remCap) ∗
        ptsToU64 cPtr .full dstPtr ∗ ptsToU64 (fPtr + 56#64) .full bufPtr ∗
        ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (fPtr + 152#64) .full cPtr ∗ ptsToU64 (fPtr + 88#64) .full bufPtr ∗
        ptsToUninit (dstPtr + BitVec.ofNat 64 written.length) 1) fun rets => ?_)
    · dsimp only [memcpyV4Spec]
      wp_arg_clean
      simp only [hule1, ↓reduceIte, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : written.length < 2 ^ 64)]
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨trivial, by omega, hbuf_va⟩ Entails.rfl) Entails.rfl)
      sep_perm
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv
      cases wr <;> try (dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [memcpyV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_arg_clean
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = dstPtr⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := cPtr) (dq := .full) (v := dstPtr)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := cPtr + 8#64) (dq := .full)
        (v := BitVec.ofNat 64 remCap)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := cPtr) (old := dstPtr)
        (v := dstPtr + BitVec.ofNat 64 written.length)
        (by wp_arg_clean) (by wp_arg_clean; simp only [hule1, ↓reduceIte, hsub]) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := cPtr + 8#64)
        (old := BitVec.ofNat 64 remCap)
        (v := BitVec.ofNat 64 (remCap - written.length))
        (by wp_arg_clean) (by wp_arg_clean; simp only [hule1, ↓reduceIte, hsub, hremSub]) ?_)
      apply wpOps_nil_erased
      apply wpTerm_br_erased
      -- Block 1
      wp_blk
      wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_false_erased ?_ ?_
      · wp_arg_clean
        simp only [hule1, ↓reduceIte, hsub]
        have h0ule : (0#64 : BitVec 64).ule (BitVec.ofNat 64 remCap - BitVec.ofNat 64 written.length) = true := by
          rw [BitVec.ule_eq_decide]; simp
        simp only [h0ule, ↓reduceIte]; decide
      -- Block 2
      wp_blk
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU8_uninit
        (addr := dstPtr + BitVec.ofNat 64 written.length) (b := 0#8)
        (by wp_arg_clean; simp only [hule1, ↓reduceIte, hsub])
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 88#64) (dq := .full) (v := bufPtr)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 40#64)
        (old := bufPtr + BitVec.ofNat 64 written.length) (v := bufPtr)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 56#64)
        (old := bufPtr) (v := bufPtr)
        (by wp_arg_clean) (by wp_arg_clean) ?_)
      apply wpOps_nil_erased
      apply wpTerm_ret_erased
      simp only [snWrite_l2, allocaRes, allocaResAux, emp_sepConj,
        envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      have hjoin : (ptsTo dstPtr .full written ∗
          ptsToU8 (dstPtr + BitVec.ofNat 64 written.length) .full 0#8) =
          ptsTo dstPtr .full (written ++ [0#8]) := by
        unfold ptsToU8
        exact (ptsTo_append (by simp; omega)).symm
      refine Entails.trans ?_ (bupd_intro _)
      rw [← hjoin]
      exact pure_sep_intro' trivial (by sep_perm)

/-! ## 3. `__fwritex` (`fwritexAtom`) -/

public theorem fwritex_buf_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (fPtr bufPtr srcPtr : BitVec 64) (dq : Dfrac) (written addBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr fwritexAtom.id) ctx
      (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec => sym = 0 ∧ cc = ccIdC3_1 ∧ spec = memcpyV4Spec dq addBs
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hLower := fwritex_lower (onExit := onExit) pl ctx envCtx 0 (fun _ => 0)
    hcode (emp_to_ven_none hpl)
    (fun d hd => by
      simp only [fwritex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; exact Nat.le_refl 0)
    (fun desc calleeCc sig spec hd hcc hsig hcall => by
      simp only [fwritex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      obtain ⟨_, _, hsp⟩ := hcall
      subst hsp
      have hccEq : calleeCc = snprintfCcC 3 1 := by
        dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
        injection hcc with h; exact h.symm
      subst hccEq
      refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
        memcpyV4Spec_fnSpecAt hsig dq addBs (hmemcpy dq addBs))
  refine abiCallOk_of_v4_noTpidr
    (spec := fwritexBufV4Spec fPtr bufPtr srcPtr dq written addBs)
    (target := fwritexBufSpec fPtr bufPtr srcPtr dq written addBs)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · change (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs).pre rb ⊢
      (fwritexBufV4Spec fPtr bufPtr srcPtr dq written addBs).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    dsimp only [fwritexBufSpec, fwritexBufV4Spec]
    exact Entails.rfl
  · change (fwritexBufV4Spec fPtr bufPtr srcPtr dq written addBs).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0] ⊢
      (fwritexBufSpec fPtr bufPtr srcPtr dq written addBs).post rb rb'
    dsimp only [fwritexBufSpec, fwritexBufV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [fwritexBufV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [fwritexBufV4Spec]
    conv => lhs; simp only [fwritex_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hfit, hsrc_va⟩ => ?_
    subst x0; subst x1; subst x2
    conv => lhs; unfold SnBufFileOwn; simp only [sepConj_assoc]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜written.length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun ⟨hw_le, hbuf_va⟩ => ?_)
    -- Block 0
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 32#64) (dq := .full) (v := bufPtr + 80#64)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased ?_ ?_
    · wp_arg_clean
      rw [beq_eq_false_iff_ne]
      intro h; bv_omega
    -- Block 1
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 40#64) (dq := .full)
      (v := bufPtr + BitVec.ofNat 64 written.length)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased ?_ ?_
    · wp_arg_clean
      rw [BitVec.ult_eq_decide]
      simp only [decide_eq_false_iff_not]
      intro h; bv_omega
    -- Block 2
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr + 144#64) (dq := .full) (v := 0xffffffff#32)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_
    -- Block 3 -> Block 7
    wp_blk
    apply wpOps_nil_erased
    apply wpTerm_br_erased
    -- Block 7
    wp_blk
    wp_pure_run
    have hsplit_len : 80 - written.length = addBs.length + (80 - (written ++ addBs).length) := by
      simp only [List.length_append]; omega
    have hpos_eq : (bufPtr + BitVec.ofNat 64 written.length) + BitVec.ofNat 64 addBs.length =
        bufPtr + BitVec.ofNat 64 (written ++ addBs).length := by
      simp only [List.length_append]; bv_omega
    have huninit_split : ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (80 - written.length) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) addBs.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (written ++ addBs).length)
           (80 - (written ++ addBs).length)) := by
      rw [hsplit_len, ptsToUninit_add (by simp only [List.length_append]; omega), hpos_eq]
    rw [huninit_split]
    refine Entails.trans ?_ (wpOps_cons_call_erased (spec := memcpyV4Spec dq addBs)
      ⟨rfl, rfl, rfl⟩ (P := ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
        ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
        ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
        ptsToU32 fPtr .full 0#32 ∗
        ptsTo bufPtr .full written ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (written ++ addBs).length)
          (80 - (written ++ addBs).length)) fun rets => ?_)
    · dsimp only [memcpyV4Spec]
      wp_arg_clean
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addBs.length < 2 ^ 64)]
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨rfl, by bv_omega, hsrc_va⟩ Entails.rfl) Entails.rfl)
      sep_cancel
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv
      cases wr <;> try (dsimp only [memcpyV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [memcpyV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_arg_clean
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = bufPtr + BitVec.ofNat 64 written.length⌝ ∗ _)
        (pure_sepConj_elim_left fun _ => ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := fPtr + 40#64) (dq := .full)
        (v := bufPtr + BitVec.ofNat 64 written.length)
        (by wp_arg_clean) ?_)
      wp_pure_run
      refine Entails.trans (by sep_perm) (wpOps_storeU64_full (addr := fPtr + 40#64)
        (old := bufPtr + BitVec.ofNat 64 written.length)
        (v := bufPtr + BitVec.ofNat 64 (written ++ addBs).length)
        (by wp_arg_clean) (by wp_arg_clean; exact hpos_eq) ?_)
      apply wpOps_nil_erased
      apply wpTerm_ret_erased
      simp only [fwritex_l2, allocaRes, allocaResAux, emp_sepConj,
        envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [sn_bufFile_eq (by simp only [List.length_append]; omega) hbuf_va]
      have hjoin : (ptsTo bufPtr .full written ∗
          ptsTo (bufPtr + BitVec.ofNat 64 written.length) .full addBs) =
          ptsTo bufPtr .full (written ++ addBs) :=
        (ptsTo_append (by omega)).symm
      refine Entails.trans ?_ (bupd_intro _)
      rw [← hjoin]
      exact pure_sep_intro' trivial (by sep_perm)

/-! ## 4. `pop_arg` (`pop_argAtom`, with Fused Jump Table) -/

private theorem popArg_jt_bytes_eq :
    ∀ d ∈ popArg_hints.jumpTablesExt,
      d.entries.flatMap AsmCore.leBytes16 = vfprintf_pop_argAtom.bytes := by
  decide +kernel

private def popArgUintV4Spec (argPtr apPtr stackPtr grTop : BitVec 64) (dq : Dfrac) (cp : Nat) :
    V4CallSpec SepProp where
  cc := ccIdC3_0
  pre := fun args =>
    match args with
    | [a0, a1, a2] =>
      match a0, a1, a2 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2 =>
        ⌜x0 = argPtr ∧ x1.truncate 32 = 11#32 ∧ x2 = apPtr ∧ cp < 2 ^ 32⌝ ∗
        ptsToUninit argPtr 8 ∗
        ptsToU64 apPtr .full stackPtr ∗
        ptsToU64 (apPtr + 8#64) .full grTop ∗
        ptsToU32 (apPtr + 24#64) .full 0xffffffd8#32 ∗
        ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)
      | _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [] =>
      ptsToU64 argPtr .full (BitVec.ofNat 64 cp) ∗
      ptsToU64 apPtr .full stackPtr ∗
      ptsToU64 (apPtr + 8#64) .full grTop ∗
      ptsToU32 (apPtr + 24#64) .full 0xffffffe0#32 ∗
      ptsToU32 (grTop - 40#64) dq (BitVec.ofNat 32 cp)
    | _ => ⌜False⌝

private instance sepNoTpidr_popArgUintV4Spec_pre (argPtr apPtr stackPtr grTop : BitVec 64)
    (dq : Dfrac) (cp : Nat) (args : List Val) :
    SepNoTpidr ((popArgUintV4Spec argPtr apPtr stackPtr grTop dq cp).pre args) := by
  dsimp only [popArgUintV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try (unfold ptsToU64 ptsToU32; infer_instance)
  · infer_instance

private instance sepNoTpidr_popArgUintV4Spec_post (argPtr apPtr stackPtr grTop : BitVec 64)
    (dq : Dfrac) (cp : Nat) (args rets : List Val) :
    SepNoTpidr ((popArgUintV4Spec argPtr apPtr stackPtr grTop dq cp).post args rets) := by
  dsimp only [popArgUintV4Spec]
  rcases rets with _ | ⟨_, _⟩
  · unfold ptsToU64 ptsToU32; infer_instance
  · infer_instance

public theorem pop_arg_uint_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded pop_argAtom pl)
    (hjt : ctx ⊢ RODataAtomLoaded vfprintf_pop_argAtom pl)
    (argPtr apPtr stackPtr grTop : BitVec 64) (dq : Dfrac) (cp : Nat) :
    AbiCallOk onExit (pl.atomAddr pop_argAtom.id) ctx
      (popArgUintSpec argPtr apPtr stackPtr grTop dq cp) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      symAddr := fun _ => pl.atomAddr vfprintf_pop_argAtomId }
  have hLower := popArg_lower (onExit := onExit) pl ctx envCtx 0 (fun _ => 0)
    (hCode := hcode) (hVen := emp_to_ven_none hpl)
    (hStackLe := fun _ h => by cases h)
    (hCalls := fun _ _ _ _ h => by cases h)
    (hDataRefs := fun d hd => by
      simp only [popArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simp only [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl)
    (hJumpTables := fun d hd => by
      have hbytes := popArg_jt_bytes_eq d hd
      simp only [popArg_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      have haddr : envCtx.symAddr 0 + BitVec.ofInt 64 0 = pl.atomAddr vfprintf_pop_argAtom.id := by
        simp only [envCtx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      rw [haddr, hbytes]
      have hrel : realizeRODataBytes vfprintf_pop_argAtom pl = vfprintf_pop_argAtom.bytes := rfl
      rw [← hrel]
      exact Entails.trans hjt (roDataAtomLoaded_realizes_bytes vfprintf_pop_argAtom pl (by decide)))
  refine abiCallOk_of_v4_noTpidr
    (spec := popArgUintV4Spec argPtr apPtr stackPtr grTop dq cp)
    (target := popArgUintSpec argPtr apPtr stackPtr grTop dq cp)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab _ => ?_)
  · change (popArgUintSpec argPtr apPtr stackPtr grTop dq cp).pre rb ⊢
      (popArgUintV4Spec argPtr apPtr stackPtr grTop dq cp).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    dsimp only [popArgUintSpec, popArgUintV4Spec]
    exact Entails.rfl
  · change (popArgUintV4Spec argPtr apPtr stackPtr grTop dq cp).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [] ⊢
      (popArgUintSpec argPtr apPtr stackPtr grTop dq cp).post rb rb'
    dsimp only [popArgUintSpec, popArgUintV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [popArgUintV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [popArgUintV4Spec]
    conv => lhs; simp only [popArg_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hcp⟩ => ?_
    subst x0; subst x2
    -- Block 0
    wp_blk
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased ?_ ?_
    · wp_arg_clean
      change (BitVec.ult 17#32 (x1.truncate 32 - 9#32)) = false
      rw [hx1]; decide
    -- Block 1 (switch)
    wp_blk
    apply wpOps_nil_erased
    refine wpTerm_switch_arm_erased (tgt := 3) (armArgs := [2, 0]) ?_ ?_
    · have hsc : (envGet [Val.int W.w64 apPtr, Val.int W.w64 ((x1.truncate 32 - 9#32).zeroExtend 64),
          Val.int W.w64 argPtr] 1).asNat = 2 := by
        simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, Val.asNat, hx1]; decide
      rw [hsc]; rfl
    -- Block 3
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := apPtr + 24#64) (dq := .full) (v := 0xffffffd8#32)
      (by wp_arg_clean) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr) (dq := .full) (v := stackPtr)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_true_erased (by wp_arg_clean; decide) ?_
    -- Block 6
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU32_full (addr := apPtr + 24#64)
      (old := 0xffffffd8#32) (v := 0xffffffe0#32) (by wp_arg_clean) (by wp_arg_clean; decide) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased (by wp_arg_clean; decide) ?_
    -- Block 7
    wp_blk
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_loadU64 (addr := apPtr + 8#64) (dq := .full) (v := grTop)
      (by wp_arg_clean) ?_)
    wp_pure_run
    apply wpOps_nil_erased
    apply wpTerm_br_erased
    -- Block 5
    wp_blk
    refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := grTop - 40#64) (dq := dq) (v := BitVec.ofNat 32 cp)
      (by
        wp_arg_clean
        have hse : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0xffffffd8#32)) = -40#64 := by decide
        rw [hse]; bv_omega) ?_)
    wp_pure_run
    refine Entails.trans (by sep_perm) (wpOps_storeU64_uninit (addr := argPtr)
      (v := BitVec.ofNat 64 cp) (by wp_arg_clean) (by wp_arg_clean; bv_omega) ?_)
    apply wpOps_nil_erased
    apply wpTerm_ret_erased
    simp only [popArg_l2, allocaRes, allocaResAux, emp_sepConj, envGetList, List.map_nil]
    refine Entails.trans ?_ (bupd_intro _)
    sep_perm

/-! ## 5. `pad.part.0` (`pad_part_0Atom`) -/

private def padPart0BufV4Spec (fPtr bufPtr : BitVec 64) (ch : BitVec 8)
    (written : List (BitVec 8)) (w l : Nat) : V4CallSpec SepProp where
  cc := ccIdC4_0
  pre := fun args =>
    match args with
    | [a0, a1, a2, a3] =>
      match a0, a1, a2, a3 with
      | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
        ⌜x0 = fPtr ∧
          x1.truncate 8 = ch ∧
          x2.truncate 32 = BitVec.ofNat 32 w ∧
          x3.truncate 32 = BitVec.ofNat 32 l ∧
          l < w ∧ w < 2 ^ 31 ∧ w - l < 256 ∧
          written.length + (w - l) ≤ 80⌝ ∗
        SnBufFileOwn fPtr bufPtr written
      | _, _, _, _ => ⌜False⌝
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [] => SnBufFileOwn fPtr bufPtr (written ++ List.replicate (w - l) ch)
    | _ => ⌜False⌝

private instance sepNoTpidr_padPart0BufV4Spec_pre (fPtr bufPtr : BitVec 64) (ch : BitVec 8)
    (written : List (BitVec 8)) (w l : Nat) (args : List Val) :
    SepNoTpidr ((padPart0BufV4Spec fPtr bufPtr ch written w l).pre args) := by
  dsimp only [padPart0BufV4Spec]
  rcases args with _ | ⟨a0, args1⟩; · infer_instance
  rcases args1 with _ | ⟨a1, args2⟩; · infer_instance
  rcases args2 with _ | ⟨a2, args3⟩; · infer_instance
  rcases args3 with _ | ⟨a3, args4⟩; · infer_instance
  rcases args4 with _ | ⟨_, _⟩
  · cases a0 <;> try infer_instance
    rename_i w0 _; cases w0 <;> try infer_instance
    cases a1 <;> try infer_instance
    rename_i w1 _; cases w1 <;> try infer_instance
    cases a2 <;> try infer_instance
    rename_i w2 _; cases w2 <;> try infer_instance
    cases a3 <;> try infer_instance
    rename_i w3 _; cases w3 <;> infer_instance
  · infer_instance

private instance sepNoTpidr_padPart0BufV4Spec_post (fPtr bufPtr : BitVec 64) (ch : BitVec 8)
    (written : List (BitVec 8)) (w l : Nat) (args rets : List Val) :
    SepNoTpidr ((padPart0BufV4Spec fPtr bufPtr ch written w l).post args rets) := by
  dsimp only [padPart0BufV4Spec]
  rcases rets with _ | ⟨_, _⟩
  · infer_instance
  · infer_instance

private theorem sxtw_lt256 (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 32 n).zeroExtend 64 <<< ((32#64).toNat % 64)).sshiftRight ((32#64).toNat % 64) =
      BitVec.ofNat 64 n := by
  have hsh : ((32#64 : BitVec 64).toNat % 64) = 32 := rfl
  rw [hsh]
  have hmsb : ((BitVec.ofNat 32 n).zeroExtend 64 <<< (32 : Nat)).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp only [show ¬ (63 < 32) by omega, decide_false,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, show (63 - 32 : Nat) = 31 by rfl,
      show (31 : Nat) < 64 by omega, decide_true, Bool.true_and, BitVec.getLsbD_ofNat,
      show (31 : Nat) < 32 by omega, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (show n < 2 ^ 31 by omega)]
    rfl
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, hmsb]
  by_cases hi32 : i < 32
  · simp only [show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
      show 32 + i < 64 by omega, ↓reduceIte, BitVec.getLsbD_shiftLeft,
      show ¬ (32 + i < 32) by omega, show 32 + i - 32 = i by omega,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      show i < 32 by omega, decide_true, BitVec.getLsbD_ofNat, hi]
  · simp only [show ¬ (64 ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and,
      show ¬ (32 + i < 64) by omega, ↓reduceIte, BitVec.getLsbD_ofNat, hi, decide_true,
      Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 256 ≤ 2 ^ i := calc
      256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]; rfl

public theorem pad_part_0_buf_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : SnprintfPlacement pl)
    (hpad : ctx ⊢ CodeAtomLoaded pad_part_0Atom pl)
    (hfw : ctx ⊢ CodeAtomLoaded fwritexAtom pl)
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (snprintfMemcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx snprintfMemsetUninitSpec)
    (fPtr bufPtr : BitVec 64) (ch : BitVec 8) (written : List (BitVec 8)) (w l : Nat) :
    AbiCallOk onExit (pl.atomAddr pad_part_0Atom.id) ctx
      (padPart0BufSpec fPtr bufPtr ch written w l) := by
  have hfw_sym : ∀ (srcPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__fwritex") ctx
        (fwritexBufSpec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch)) := fun srcPtr =>
    sn_abiCallOk_sym hpl.sym_fwritex
      (fwritex_buf_abi_ok hpl hfw hmemcpy fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch))
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccIdC3_1 ∧ spec = memsetV4Spec) ∨
        (sym = 1 ∧ cc = ccIdC3_1 ∧ ∃ srcPtr,
          spec = fwritexBufV4Spec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch))
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hLower := padPart0_lower (onExit := onExit) pl ctx envCtx 48
    (fun d => d.stackNeed)
    hpad (emp_to_ven_none hpl)
    (fun d hd => by
      simp only [padPart0_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hd hcc hsig hcall => by
      simp only [padPart0_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rcases hcall with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
        · have hccEq : calleeCc = snprintfCcC 3 1 := by
            dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
            injection hcc with h; exact h.symm
          subst hccEq
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
            memsetV4Spec_fnSpecAt hsig hmemset
        · cases h0
      · rcases hcall with ⟨h0, _, _⟩ | ⟨_, _, srcPtr, rfl⟩
        · cases h0
        · have hccEq : calleeCc = snprintfCcC 3 1 := by
            dsimp only [snprintfCcTable, CallConvTable.lookup, List.find?] at hcc
            injection hcc with h; exact h.symm
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 48 := by
            simp only [callConvToCallSig?_snprintfCcC, Option.some.injEq] at hsig
            exact hsig.symm
          subst hsigEq
          refine ⟨rfl, ?_⟩
          simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using
            fnSpecAt_v4_of_abiCallOk_bupd_pre
              (abi := fwritexBufSpec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch))
              (Nat.le_refl _)
              (fun rb => by
                change (fwritexBufV4Spec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch)).pre
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
                  |==> (fwritexBufSpec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch)).pre rb
                dsimp only [fwritexBufV4Spec, fwritexBufSpec]
                exact bupd_intro _)
              (fun rb rb' _ => by
                change (fwritexBufSpec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch)).post rb rb' ⊢
                  (fwritexBufV4Spec fPtr bufPtr srcPtr .full written (List.replicate (w - l) ch)).post
                    [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
                dsimp only [fwritexBufV4Spec, fwritexBufSpec]
                exact Entails.rfl)
              (hfw_sym srcPtr))
  refine abiCallOk_of_v4_noTpidr
    (spec := padPart0BufV4Spec fPtr bufPtr ch written w l)
    (target := padPart0BufSpec fPtr bufPtr ch written w l)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun _ args ab hab => ?_)
  · change (padPart0BufSpec fPtr bufPtr ch written w l).pre rb ⊢
      (padPart0BufV4Spec fPtr bufPtr ch written w l).pre
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
    dsimp only [padPart0BufSpec, padPart0BufV4Spec]
    exact Entails.rfl
  · change (padPart0BufV4Spec fPtr bufPtr ch written w l).post
        [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] [] ⊢
      (padPart0BufSpec fPtr bufPtr ch written w l).post rb rb'
    dsimp only [padPart0BufSpec, padPart0BufV4Spec]
    exact Entails.rfl
  · rcases args with _ | ⟨a0, args1⟩
    · dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args1 with _ | ⟨a1, args2⟩
    · dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args2 with _ | ⟨a2, args3⟩
    · dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args3 with _ | ⟨a3, args4⟩
    · dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim
    rcases args4 with _ | ⟨_, _⟩
    rotate_left
    · dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim
    cases a0 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w0 x0; cases w0 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a1 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w1 x1; cases w1 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a2 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w2 x2; cases w2 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    cases a3 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    rename_i w3 x3; cases w3 <;> try (dsimp only [padPart0BufV4Spec]; exact pure_sepConj_elim_left False.elim)
    dsimp only [padPart0BufV4Spec]
    conv => lhs; simp only [padPart0_l2, allocaRes, allocaResAux, sepConj_emp, sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hlt, hw_lt, hdiff, hfit⟩ => ?_
    subst x0
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 256 ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hab_va => ?_)
    have hdiff32 : x2.truncate 32 - x3.truncate 32 = BitVec.ofNat 32 (w - l) := by
      rw [hx2, hx3]; bv_omega
    have hsle : (BitVec.ofNat 32 (w - l)).sle 256#32 = true := by
      rw [BitVec.sle]
      have h1 : (BitVec.ofNat 32 (w - l)).toInt = ((w - l : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (256#32 : BitVec 32).toInt = 256 := by decide
      rw [h1, h2]; simp; omega
    have hashr := sxtw_lt256 (w - l) hdiff
    have hch_eq : ((x1.truncate 32 &&& 255#32).zeroExtend 64).truncate 8 = ch := by
      rw [← hx1]
      apply BitVec.eq_of_getLsbD_eq; intro i hi8
      have hm : (255#32 : BitVec 32).getLsbD i = true := by
        have hall : ∀ k : Fin 8, (255#32 : BitVec 32).getLsbD k.val = true := by decide
        exact hall ⟨i, hi8⟩
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        hi8, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and, hm, Bool.and_true]
    -- Block 0
    wp_blk
    wp_pure_run
    -- Split 256-byte alloca into (w - l) + (256 - (w - l)) for memset
    have h256_split : ptsToUninit (ab 0) 256 =
        (ptsToUninit (ab 0) (w - l) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (w - l)) (256 - (w - l))) := by
      have heq : (256 : Nat) = (w - l) + (256 - (w - l)) := by omega
      conv => lhs; rw [heq]
      exact ptsToUninit_add (by omega)
    rw [h256_split]
    refine Entails.trans ?_ (wpOps_cons_call_erased (spec := memsetV4Spec)
      (Or.inl ⟨rfl, rfl, rfl⟩) (P := SnBufFileOwn fPtr bufPtr written ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (w - l)) (256 - (w - l))) fun rets => ?_)
    · dsimp only [memsetV4Spec]
      wp_arg_clean
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdiff32, hsle, ↓reduceIte,
        hashr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w - l < 2 ^ 64)]
      refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' (by omega) Entails.rfl) Entails.rfl)
      sep_cancel
    · rcases rets with _ | ⟨r0, rets1⟩
      · dsimp only [memsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      rcases rets1 with _ | ⟨_, _⟩
      rotate_left
      · dsimp only [memsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
      cases r0 <;> try (dsimp only [memsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      rename_i wr rv
      cases wr <;> try (dsimp only [memsetV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
      dsimp only [memsetV4Spec]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      wp_arg_clean
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdiff32, hsle, ↓reduceIte,
        hashr, hch_eq]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w - l < 2 ^ 64)]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = ab 0⌝ ∗ _) (pure_sepConj_elim_left fun _ => ?_)
      -- Unpack SnBufFileOwn just to read f->flags (0#32)
      conv => lhs; unfold SnBufFileOwn; simp only [sepConj_assoc]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜written.length ≤ 80 ∧ bufPtr.toNat + 80 < 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun ⟨hw_le, hbuf_va⟩ => ?_)
      refine Entails.trans (by sep_perm) (wpOps_loadU32 (addr := fPtr) (dq := .full) (v := 0#32)
        (by wp_arg_clean) ?_)
      wp_pure_run
      apply wpOps_nil_erased
      apply wpTerm_br_erased
      -- Block 2
      have htr1 : ((BitVec.ofNat 32 (w - l)).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (w - l) := by
        bv_omega
      have hand255 : BitVec.ofNat 32 (w - l) &&& 255#32 = BitVec.ofNat 32 (w - l) := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi32
        by_cases hi8 : i < 8
        · have hm : (255#32 : BitVec 32).getLsbD i = true :=
            (by decide : ∀ k : Fin 8, (255#32 : BitVec 32).getLsbD k.val = true) ⟨i, hi8⟩
          simp [hm]
        · simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi32, decide_true, Bool.true_and,
            Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 256 ≤ 2 ^ i := calc
            256 = 2 ^ 8 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.div_eq_of_lt (by omega)]; rfl
      wp_blk
      wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased ?_ ?_
      · wp_arg_clean
        rw [htr1, hand255, htr1]; simp
      -- Block 5
      wp_blk
      wp_pure_run
      apply wpOps_nil_erased
      refine wpTerm_condBr_true_erased ?_ ?_
      · wp_arg_clean; decide
      -- Block 7
      wp_blk
      wp_pure_run
      -- Re-pack SnBufFileOwn before calling __fwritex
      have hbuf_pack : (ptsToU32 fPtr .full 0#32 ∗
          ptsToU64 (fPtr + 32#64) .full (bufPtr + 80#64) ∗
          ptsToU64 (fPtr + 40#64) .full (bufPtr + BitVec.ofNat 64 written.length) ∗
          ptsToU32 (fPtr + 144#64) .full 0xffffffff#32 ∗
          ptsTo bufPtr .full written ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 written.length) (80 - written.length)) =
          SnBufFileOwn fPtr bufPtr written := (sn_bufFile_eq hw_le hbuf_va).symm
      refine Entails.trans ?_ (wpOps_cons_call_erased
        (spec := fwritexBufV4Spec fPtr bufPtr (ab 0) .full written (List.replicate (w - l) ch))
        (Or.inr ⟨rfl, rfl, ab 0, rfl⟩)
        (P := ptsToUninit (ab 0 + BitVec.ofNat 64 (w - l)) (256 - (w - l))) fun rets => ?_)
      · dsimp only [fwritexBufV4Spec]
        wp_arg_clean
        simp only [List.length_replicate]
        have hlen_arg : (((((BitVec.ofNat 32 (w - l)).zeroExtend 64).truncate 32 &&& 255#32).zeroExtend 64 <<< ((32#64).toNat % 64)).sshiftRight ((32#64).toNat % 64)) =
            BitVec.ofNat 64 (w - l) := by
          rw [htr1, hand255]; exact hashr
        rw [hlen_arg]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' ⟨trivial, rfl, trivial, hfit, by omega⟩ Entails.rfl) Entails.rfl)
        rw [← hbuf_pack]
        sep_cancel
      · rcases rets with _ | ⟨r0, rets1⟩
        · dsimp only [fwritexBufV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        rcases rets1 with _ | ⟨_, _⟩
        rotate_left
        · dsimp only [fwritexBufV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim
        cases r0 <;> try (dsimp only [fwritexBufV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        rename_i wr rv
        cases wr <;> try (dsimp only [fwritexBufV4Spec]; refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_; exact pure_sepConj_elim_left False.elim)
        dsimp only [fwritexBufV4Spec]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = BitVec.ofNat 64 (List.replicate (w - l) ch).length⌝ ∗ _)
          (pure_sepConj_elim_left fun _ => ?_)
        apply wpOps_nil_erased
        apply wpTerm_br_erased
        -- Block 6
        wp_blk
        apply wpOps_nil_erased
        apply wpTerm_ret_erased
        simp only [padPart0_l2, allocaRes, allocaResAux, sepConj_emp, envGetList, List.map_nil]
        -- Reclaim 256-byte local alloca
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full (List.replicate (w - l) ch) ∗ _) ?_
        refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full (ab 0) (List.replicate (w - l) ch)) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        rw [List.length_replicate]
        refine Entails.trans ?_ (sepConj_mono (pure_sep_intro' hab_va Entails.rfl) Entails.rfl)
        rw [h256_split]
        sep_perm

end VerifiedLibraries.Musl.Snprintf
