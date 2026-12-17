/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.IoSyscallsV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomViews
import ProofLib.Core.V4.L2.Raise
import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesAlu
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Effects.Hoare
import ProofLib.IPM
import ProofLib.Object.ElfSlice

/-!
# ProofLib V4 Cert 1 + Cert 2 Lowering for Musl `SVC #0` I/O & `sigaltstack` Syscall Wrappers

Synthesized via `VerifiedLibraries.MuslRust.V4.synthMuslAtomL2` and kernel-verified
(`decide +kernel`) via `checkMuslAtom` (L0 → L1) and `checkRaise` (L1 → L2) for:
1. `syscall_cp_cAtom` (`__syscall_cp_c`, `9` insns, `0` stack, returning `SVC #0` at `+0x1c`),
2. `sigaltstackAtom` (`sigaltstack`, `15` live insns across `5` live blocks + `2` cold dead blocks
   at `+0x3c`/`+0x54`, `16`-byte frame + `32`-byte `__syscall_ret` stack = `48`, returning
   `SVC #0` at `+0x2c`, exporting both standard `sigaltstack_lower_l2` and SP-aware
   `sigaltstack_lower_l2_sp` exposing `rb.sp = rb0.sp - 16#64` at `SVC #0`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process
open AsmCore (leBytes32)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

private def ioSavedInReg : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private def ioSavedSpilled16 : List (Arm64Loc × SavedLocState) :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg),
   (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg),
   (.x 27, .inReg), (.x 28, .inReg), (.x 29, .spilled (-16) .w64),
   (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg),
   (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

private theorem sigaltstackLiveAtom_noPair (off : Nat) (w0 w1 : BitVec 32) :
    relaxableAdrpAddAt sigaltstackLiveAtom off = none ∧
    relaxableGotPairAt sigaltstackLiveAtom off = none ∧
    relaxableTlsIePairAt sigaltstackLiveAtom off = none ∧
    relaxableAdrpAddWords sigaltstackLiveAtom.relocs off w0 w1 = none ∧
    relaxableGotPairWords sigaltstackLiveAtom.relocs off w0 w1 = none ∧
    relaxableTlsIePairWords sigaltstackLiveAtom.relocs off w0 w1 = none := by
  have hk : ∀ r, relocSiteAt sigaltstackLiveAtom.relocs off = some r → r.kind = .call26 := by
    intro r hr
    have hm := (relocSiteAt_some hr).1
    simp only [sigaltstackLiveAtom, List.mem_singleton] at hm
    subst hm; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairAt; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairAt; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableAdrpAddWords; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableGotPairWords; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl
  · unfold relaxableTlsIePairWords; cases h : relocSiteAt sigaltstackLiveAtom.relocs off with
    | none => rfl | some r => dsimp only; rw [hk r h]; rfl

private theorem sigaltstackLiveAtom_words_eq (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeRangeRealizesWords sigaltstackLiveAtom.id sigaltstackLiveAtom.relocs pl base n off
        atomRest sliceRest =
      codeAtomRealizesWords sigaltstackLiveAtom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨h1, h2, h3, h4, h5, h6⟩ :=
        sigaltstackLiveAtom_noPair off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4)
      simp only [codeRangeRealizesWords, codeAtomRealizesWords, h1, h2, h3, h4, h5, h6]
      congr 1
      exact sigaltstackLiveAtom_words_eq pl base (k' + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)

private theorem sigaltstack_codeAtom_live (pl : LinkPlacement) :
    CodeAtomLoaded sigaltstackAtom pl ⊢ CodeAtomLoaded sigaltstackLiveAtom pl := by
  have hslice : CodeAtomLoaded sigaltstackAtom pl ⊢ CodeAtomRangeLoaded sigaltstackLiveAtom pl 0 60 :=
    CodeAtomLoaded.sliceRangeLoaded (parent := sigaltstackAtom) (sub := sigaltstackLiveAtom)
      (startOff := 0) (endOff := 60) (by decide +kernel)
  refine Entails.trans hslice ?_
  unfold CodeAtomRangeLoaded CodeAtomLoaded
  refine sepExists_elim fun sl => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ sl)
  have hreal' : codeAtomRealizesSlice sigaltstackLiveAtom pl sl = true := by
    unfold codeAtomRangeRealizesSlice at hreal
    unfold codeAtomRealizesSlice
    dsimp only at hreal ⊢
    have hrbytes : sigaltstackLiveAtom.rangeBytes 0 60 = sigaltstackLiveAtom.bytes := rfl
    have hlen : sigaltstackLiveAtom.bytes.length = 60 := rfl
    rw [hrbytes] at hreal
    rw [hlen]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Nat.sub_zero] at hreal ⊢
    rcases hreal with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hslen⟩, halign⟩, hb48⟩, _⟩, hwords⟩
    refine ⟨⟨⟨⟨⟨by decide, hslen⟩, halign⟩, hb48⟩, ?_⟩, ?_⟩
    · intro r hr
      simp only [sigaltstackLiveAtom, List.mem_singleton] at hr
      subst hr; decide
    · rw [← sigaltstackLiveAtom_words_eq]
      exact hwords
  refine pure_sepConj_intro_left hreal' ?_
  simpa using Entails.refl (codeAt (pl.atomAddr sigaltstackLiveAtom.id) sl)

/-! ## 2. Exported Placement-Generic Lowering Theorems -/

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `syscall_cp_cAtom`. -/
theorem syscall_cp_c_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                      .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
                         .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr syscall_cp_cAtom.id) ctx envCtx cc7_1
      0 .sysv syscall_cp_c_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cp_cAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs rfl)
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit syscall_cp_cAtom pl ctx
    muslCcTable cc7_1 syscall_cp_c_hints syscall_cp_c_l1 envCtx
    rfl (fun _ h => h) hCode hVen syscall_cp_c_cert1
    (by intro _ _ _ _ h; cases h)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [syscall_cp_c_hints, List.mem_singleton] at hMem
      subst hMem
      exact hSvc spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hExit
      simp only [syscall_cp_c_hints, List.mem_singleton] at hMem
      subst hMem; cases hExit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      syscall_cp_c_l2 syscall_cp_c_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      syscall_cp_c_l1 syscall_cp_c_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      syscall_cp_c_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := syscall_cp_c_l1) rfl (Entails.refl _) hRef hLower1

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `sigaltstackAtom`
    (`stackNeed := 48`, standard SP-independent `SVC #0` contract for `sigaltstack(NULL, NULL)`). -/
theorem sigaltstack_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded sigaltstackAtom pl)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none)
    (hCallRet : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hSvc : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr sigaltstackAtom.id) ctx envCtx cc2_1
      48 .sysv sigaltstack_l2 := by
  have hCodeLive : ctx ⊢ CodeAtomLoaded sigaltstackLiveAtom pl :=
    Entails.trans hCode (sigaltstack_codeAtom_live pl)
  have hVenLive : ctx ⊢ AtomVeneersLoaded sigaltstackLiveAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        simp only [sigaltstackLiveAtom, List.mem_singleton] at hr
        subst hr; exact hven_ret
  have hLower1 := muslAtomBridge_abiLowerSoundTermTpidr onExit sigaltstackLiveAtom pl ctx
    muslCcTable cc2_1 sigaltstack_hints sigaltstack_l1 envCtx
    rfl (fun _ h => h) hCodeLive hVenLive sigaltstack_cert1
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [sigaltstack_hints, List.mem_singleton] at hMem
      subst hMem
      simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
      rw [callConvToCallSig?_cc1_1] at hSig
      injection hSig with hSigEq; subst hSigEq
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallRet spec hCall⟩)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [sigaltstack_hints, List.mem_singleton] at hMem
      subst hMem
      exact hSvc spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hExit
      simp only [sigaltstack_hints, List.mem_singleton] at hMem
      subst hMem; cases hExit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      sigaltstack_l2 sigaltstack_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      sigaltstack_l1 sigaltstack_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      sigaltstack_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := sigaltstack_l1) rfl (Entails.refl _) hRef hLower1

end -- public section

/-! ## 5. SP-Aware V4 Lowering for `sigaltstackAtom` (`rb.sp = rb0.sp - 16#64` at `SVC #0`) -/

private theorem io_codeAtomLoaded_decoded {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {insn : _root_.Arm64.Instr}
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : _root_.Arm64.decode (word32OfBytesLE atom.bytes off) = some insn := by decide)
    (hsvc : insn = .system false 0#16 →
      word32OfBytesLE atom.bytes off = AtomSep.svc0InstrWord := by decide) :
    CodeAtomLoaded atom pl ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) insn := by
  refine Entails.trans (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom) ?_
  refine pure_sepConj_elim_left fun hAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE atom.bytes off))
  exact pure_sepConj_intro_left ⟨hAl, hdec, hsvc⟩ Entails.rfl

private theorem io_l1Ctx_dup_extract {ctx P : SepProp} (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine .erased ctx ⊢ (l1Ctx arm64L0Machine .erased ctx ∗ P) := by
  dsimp only [l1Ctx]
  have hDup : (□ ctx) ⊢ (□ ctx ∗ P) :=
    Entails.trans (Entails.of_eq (pers_dup (□ ctx)))
      (sepConj_mono (Entails.refl _) (Entails.trans (pers_elim ctx) h))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  change ((□ ctx ∗ P) ∗ emp) ⊢ ((□ ctx ∗ emp) ∗ P)
  sep_perm

private theorem io_arm64_sim_insn_chain
    {ctx : SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : _root_.Arm64.Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (h1 : Arm64InsnSimOk .erased ctx cc pc nextPc insn st st' ops1)
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont)
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine .erased ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc nextPc st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep := h1 envCtx cfg fs onExit env tr s
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by io_l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD] consuming hCtx1 by io_l1Ctx_dup_extract hCode
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

private theorem io_arm64_sim_term
    {ctx : SepProp} {cc : CallConv Arm64Loc}
    {mcfg : MachCFG _root_.Arm64.Instr}
    {entryLocs : BlockId → LocMap Arm64Loc} {blkSpOff : BlockId → Int}
    {blkSaved : BlockId → PreservedMap Arm64Loc} {blkRetState : BlockId → SavedLocState}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    {blkId : BlockId} {pc : BitVec 64} {insn : _root_.Arm64.Instr}
    {st : Arm64StepState} {ops : List Op} {term : Term}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    (hT : Arm64TermSimOk .erased ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
      blkId pc insn st ops term)
    (hMode : ctx ⊢ arm64ModeCtx .erased)
    (hCode : ctx ⊢ arm64DecodedAt pc insn)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock _root_.Arm64.Instr)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine .erased ctx ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine .erased cfg cc fs post tailPost pc' ⊢ cont pc') :
    (l1Ctx arm64L0Machine .erased ctx ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops env fun env' =>
        wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  have hStep := hT envCtx cfg fs post tailPost onExit jump cont env tr s hJump hExit
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by io_l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD] consuming hCtx1 by io_l1Ctx_dup_extract hCode
  ipm goal apply by hStep
  ipm frame!

private theorem wpAtEff_elim_wand_frame
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P R : SepProp} {cont : BitVec 64 → SepProp}
    (h : P ⊢ WpAtEff onExit pc (fun pc' => R -∗ WpAtEff onExit pc' cont)) :
    (P ∗ R) ⊢ WpAtEff onExit pc cont := by
  refine Entails.trans (Entails.trans (sepConj_mono_left R h) (wpAtEff_frame R)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  exact Entails.trans (sepConj_elim_right _ _) (sepImp_mp R (WpAtEff onExit pc' cont))

private theorem io_l1ExitRel_false (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (pc' : BitVec 64) (Q : SepProp) :
    L1ExitRel arm64L0Machine .erased cfg cc fs (fun _ => ⌜False⌝) (fun _ => ⌜False⌝) pc' ⊢ Q := by
  simp only [L1ExitRel, L1RetRel, L1TailRel]
  refine sepOr_elim ?_ ?_
  · apply sepExists_elim; intro sRet
    apply sepExists_elim; intro retVals
    apply sepExists_elim; intro trRet
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))))
  · apply sepExists_elim; intro sRet
    apply sepExists_elim; intro retVals
    apply sepExists_elim; intro trRet
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))))

private theorem sigaltstack_epilogue_reaches {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {rb0 rb2 : MachineRegs} {cap : Nat} {tp : BitVec 64} {R : SepProp}
    {post tailPost : List Val → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded sigaltstackAtom pl)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : 48 ≤ cap)
    (hSp16 : 16 ≤ rb0.sp.toNat)
    (hSp2 : rb2.sp = rb0.sp - 16#64)
    (hX19 : rb2.x19 = rb0.x19) (hX20 : rb2.x20 = rb0.x20)
    (hX21 : rb2.x21 = rb0.x21) (hX22 : rb2.x22 = rb0.x22)
    (hX23 : rb2.x23 = rb0.x23) (hX24 : rb2.x24 = rb0.x24)
    (hX25 : rb2.x25 = rb0.x25) (hX26 : rb2.x26 = rb0.x26)
    (hX27 : rb2.x27 = rb0.x27) (hX28 : rb2.x28 = rb0.x28)
    (hD8 : rb2.simd.v8.truncate 64 = rb0.simd.v8.truncate 64)
    (hD9 : rb2.simd.v9.truncate 64 = rb0.simd.v9.truncate 64)
    (hD10 : rb2.simd.v10.truncate 64 = rb0.simd.v10.truncate 64)
    (hD11 : rb2.simd.v11.truncate 64 = rb0.simd.v11.truncate 64)
    (hD12 : rb2.simd.v12.truncate 64 = rb0.simd.v12.truncate 64)
    (hD13 : rb2.simd.v13.truncate 64 = rb0.simd.v13.truncate 64)
    (hD14 : rb2.simd.v14.truncate 64 = rb0.simd.v14.truncate 64)
    (hD15 : rb2.simd.v15.truncate 64 = rb0.simd.v15.truncate 64)
    (hRPost : R ⊢ |==> post [.int .w64 rb2.x0]) :
    Reaches onExit (pl.atomAddr sigaltstackAtom.id + 52#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo (rb0.sp - 8#64) .full (leBytes64 rb0.x30) ∗
        tpidrOwn .discarded tp ∗ R)
      (fun pc' => (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (post (readCallConvRets cc2_1 rb') ∨ₛ tailPost (readCallConvRets cc2_1 rb'))) ∗
        tpidrOwn .discarded tp) := by
  let base := pl.atomAddr sigaltstackAtom.id
  let insnLdp : _root_.Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
  let insnRet : _root_.Arm64.Instr := .ret (.gpr 30#5)
  have hDecLdp : ctx ⊢ arm64DecodedAt (base + 52#64) insnLdp :=
    Entails.trans hCode (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 52))
  have hWordRet : ctx ⊢ ⌜(base + 56#64).toNat % 4 = 0⌝ ∗
      codeAt (base + 56#64) (leBytes32 (word32OfBytesLE sigaltstackAtom.bytes 56)) :=
    Entails.trans hCode (codeAtomLoaded_word_noReloc (atom := sigaltstackAtom) (pl := pl) (off := 56)
      (by decide) (by decide) (by decide) (by decide))
  have hDecRet : _root_.Arm64.decode (word32OfBytesLE sigaltstackAtom.bytes 56) = some insnRet := by
    decide
  let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  have hRb2 : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 _
  have hSp2Al : checkAddrSPAlignedPure (MachineRegs.ofState s2) (.PostIndex .sp 16#64) = true := by
    rw [hRb2]
    change rb2.spAligned = true
    unfold MachineRegs.spAligned
    rw [hSp2, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hSp16)]
    change (rb0.sp.toNat - 16) &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hEa2 : (evalAddrModePure (MachineRegs.ofState s2) (.PostIndex .sp 16#64)).1 = rb0.sp - 16#64 := by
    rw [hRb2]; simp [evalAddrModePure, MachineRegs.readReg64, hSp2]
  have hLdpWp := arm64_ldp64_pair_wp .erased (onExit := fun out _ => onExit out)
    (pc := base + 52#64) (ea := rb0.sp - 16#64)
    (rt1 := .gpr 29#5) (rt2 := .gpr 30#5) (addr := .PostIndex .sp 16#64)
    (s := s2) (dq := .full) (bs1 := leBytes64 rb0.x29) (bs2 := leBytes64 rb0.x30) (tr := [])
    hSp2Al hEa2 (by simp [leBytes64]) (by simp [leBytes64])
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  have hSplit16 : (rb0.sp - 16#64) + 8#64 = rb0.sp - 8#64 := by bv_omega
  have hDup : ctx ⊢ ctx ∗ arm64DecodedAt (base + 52#64) insnLdp :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono (Entails.refl _) hDecLdp)
  have hTp2 : s2.tpidrEl0 = tp := arm64ApplyRegs_tpidr rb2 _
  have hState2 : arm64StateOwn s2 = (regsOwn rb2 ∗ tpidrOwn .discarded tp) := by
    simp [arm64StateOwn, hRb2, hTp2]
  let rb3 : MachineRegs := { rb2 with x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
  have hRb3Eq :
      ((applyAddrWritebackPure rb2 (evalAddrModePure rb2 (.PostIndex .sp 16#64)).2).writeReg
        .W64 (.gpr 29#5) rb0.x29).writeReg .W64 (.gpr 30#5) rb0.x30 = rb3 := by
    have hSpBack : rb2.sp + 16#64 = rb0.sp := by rw [hSp2]; bv_omega
    dsimp only [rb3, applyAddrWritebackPure, evalAddrModePure, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    change { rb2 with sp := rb2.sp + 16#64, x29 := rb0.x29, x30 := rb0.x30 } =
      { rb2 with x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp }
    rw [hSpBack]
  have hState3 :
      arm64StateOwn (arm64ApplyRegs
        (((applyAddrWritebackPure (MachineRegs.ofState s2)
            (evalAddrModePure (MachineRegs.ofState s2) (.PostIndex .sp 16#64)).2).writeReg
          .W64 (.gpr 29#5) (word64OfBytesLE (leBytes64 rb0.x29) 0)).writeReg
          .W64 (.gpr 30#5) (word64OfBytesLE (leBytes64 rb0.x30) 0)) s2) =
      (regsOwn rb3 ∗ tpidrOwn .discarded tp) := by
    rw [hRb2, word64OfBytesLE_leBytes64, word64OfBytesLE_leBytes64, hRb3Eq]
    simp [arm64StateOwn, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTp2]
  refine Entails.trans
    (Q := (effErased ∗ arm64DecodedAt (base + 52#64) insnLdp ∗
      arm64StateOwn s2 ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
      ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ∗
      (ctx ∗ StackBelow (rb0.sp - 16#64) (cap - 16) ∗ R))
    (by
      rw [hState2, hSplit16]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDup)) ?_
      sep_perm) ?_
  have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
  have hStep1 :
      (effErased ∗ arm64DecodedAt (base + 52#64) insnLdp ∗
        arm64StateOwn s2 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ⊢
      WpAtEff (fun out _ => onExit out) (base + 52#64) (fun pc' =>
        ⌜pc' = (base + 52#64) + 4#64⌝ ∗
        (regsOwn rb3 ∗ tpidrOwn .discarded tp ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
          ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30) ∗ effErased)) := by
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup effErased))
      (sepConj_mono_left _ hMode))) ?_
    refine Entails.trans
      (Q := (arm64ModeCtx .erased ∗ arm64L0Machine.ditCtx .erased ∗
        arm64DecodedAt (base + 52#64) insnLdp ∗ emp ∗
        arm64StateOwn s2 ∗ arm64L0Machine.leakRes .erased [] ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ∗ effErased)
      (by
        change ((arm64ModeCtx .erased ∗ effErased) ∗ arm64DecodedAt (base + 52#64) insnLdp ∗
          arm64StateOwn s2 ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
          ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ⊢
          (arm64ModeCtx .erased ∗ emp ∗ arm64DecodedAt (base + 52#64) insnLdp ∗ emp ∗
          arm64StateOwn s2 ∗ emp ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
          ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ∗ effErased
        sep_perm) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left _ hLdpWp) (wpAtEff_frame effErased)) ?_
    refine wpAtEff_mono (fun pc' => ?_)
    change (⌜pc' = (base + 52#64) + 4#64⌝ ∗
      (arm64StateOwn _ ∗ emp ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30))) ∗ effErased ⊢ _
    rw [hState3]
    sep_perm
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hStep1) (wpAtEff_frame _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPc56 => ?_
  subst hPc56
  rw [show (base + 52#64) + 4#64 = base + 56#64 by bv_omega]
  have hSp3 : rb3.sp = rb0.sp := rfl
  have hX03 : rb3.x0 = rb2.x0 := rfl
  have hX293 : rb3.x29 = rb0.x29 := rfl
  have hX303 : rb3.x30 = rb0.x30 := rfl
  have hCs3 : CalleeSavedPreservedFor .sysv rb0 rb3 := by
    change CalleeSavedPreserved rb0 rb3
    exact {
      x19_eq := hX19, x20_eq := hX20, x21_eq := hX21, x22_eq := hX22,
      x23_eq := hX23, x24_eq := hX24, x25_eq := hX25, x26_eq := hX26,
      x27_eq := hX27, x28_eq := hX28, x29_eq := hX293, sp_eq := hSp3,
      d8_eq := hD8, d9_eq := hD9, d10_eq := hD10, d11_eq := hD11,
      d12_eq := hD12, d13_eq := hD13, d14_eq := hD14, d15_eq := hD15 }
  -- Fold the two 8-byte stack slots back into `StackBelow rb0.sp cap` and resolve `|==> post`
  have hFoldStack :
      (StackBelow (rb0.sp - 16#64) (cap - 16) ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ⊢
      |==> StackBelow rb0.sp cap := by
    have hJoin : (ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
        ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) =
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) := by
      have hlen : (leBytes64 rb0.x29).length = 8 := by simp [leBytes64]
      rw [ptsTo_append (by rw [hlen]; simp [leBytes64]), hlen]
    rw [hJoin]
    have hUn : ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ⊢
        |==> ptsToUninit (rb0.sp - 16#64) 16 := by
      simpa [leBytes64] using ptsTo_uninit_of_full (rb0.sp - 16#64) (leBytes64 rb0.x29 ++ leBytes64 rb0.x30)
    refine Entails.trans (sepConj_mono_right _ hUn) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    have hCapEq : cap - 16 + 16 = cap := by omega
    have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 16) (frame := 16) hSp16
    rw [hCapEq] at hFree
    exact Entails.of_eq hFree
  refine Entails.trans
    (Q := effErased ∗ ((|==> StackBelow rb0.sp cap) ∗ (|==> post [.int .w64 rb2.x0]) ∗
      (ctx ∗ regsOwn rb3 ∗ tpidrOwn .discarded tp)))
    (by
      refine Entails.trans (Q := effErased ∗
        ((StackBelow (rb0.sp - 16#64) (cap - 16) ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29) ∗
          ptsTo ((rb0.sp - 16#64) + 8#64) .full (leBytes64 rb0.x30)) ∗
        R ∗ (ctx ∗ regsOwn rb3 ∗ tpidrOwn .discarded tp))) (by sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono hFoldStack (sepConj_mono hRPost (Entails.refl _)))) ?_
  refine wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp ?_)
  refine Reaches.bupd_elim_pre ?_
  refine Reaches.mono_pre
    (P' := (|==> post [.int .w64 rb2.x0]) ∗ (StackBelow rb0.sp cap ∗ ctx ∗ regsOwn rb3 ∗ tpidrOwn .discarded tp))
    (by sep_perm) (Reaches.bupd_elim_pre ?_)
  -- Step `+0x38: ret` back to `rb0.x30`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb3 ∗ (StackBelow rb0.sp cap ∗ post [.int .w64 rb2.x0] ∗ tpidrOwn .discarded tp))
    (by sep_perm) ?_
  have hDupRet : ctx ⊢ ⌜(base + 56#64).toNat % 4 = 0⌝ ∗ ctx :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_left _ (Entails.trans hWordRet (sepConj_elim_left _ _)))
  have hCodeRet : ctx ⊢ codeAt (base + 56#64) (leBytes32 (word32OfBytesLE sigaltstackAtom.bytes 56)) :=
    Entails.trans hWordRet (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (P' := ⌜(base + 56#64).toNat % 4 = 0⌝ ∗ (ctx ∗ regsOwn rb3 ∗
      (StackBelow rb0.sp cap ∗ post [.int .w64 rb2.x0] ∗ tpidrOwn .discarded tp)))
    (by
      refine Entails.trans (sepConj_mono_left _ hDupRet) ?_
      sep_perm)
    (Reaches.pure_left fun hAl56 => ?_)
  refine Reaches.step_pure_in_ctx hCodeRet hAl56 hDecRet (nextPc := rb0.x30) (rb' := rb3)
    (by
      change some (rb3.x30, rb3) = some (rb0.x30, rb3)
      rw [hX303]) ?_
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl _ _ _)
  refine Entails.trans (Q := (⌜pc' = rb0.x30⌝ ∗ (regsOwn rb3 ∗ StackBelow rb0.sp cap ∗ post [.int .w64 rb3.x0])) ∗
      tpidrOwn .discarded tp)
    (by
      rw [hX03]
      refine Entails.trans (Q := ctx ∗ ((⌜pc' = rb0.x30⌝ ∗ (regsOwn rb3 ∗ StackBelow rb0.sp cap ∗
          post [.int .w64 rb3.x0])) ∗ tpidrOwn .discarded tp)) (by sep_perm) (sepConj_elim_right _ _)) ?_
  refine sepConj_mono_left _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb3)
  refine pure_sepConj_intro_left hCs3 ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  exact sepOr_intro_left _ _

private theorem sigaltstack_lower_l1_sp {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : BitVec 64 → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded sigaltstackAtom pl)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none)
    (hCallRet : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 0 3 spec →
      AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
        (V4CallSpec.toAbiSpec cc1_1 32 spec) .sysv)
    (hSvc : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        rb.sp = spSvc →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r])) :
    ∀ (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → 48 ≤ cap →
      Reaches onExit (pl.atomAddr sigaltstackAtom.id)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          wpFnTerm arm64V4Arch .erased (envCtx (rb.sp - 16#64)) { tlsBase := tp }
            sigaltstack_l1 (fun _ => rb.sp - 16#64)
            (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc2_1 rb)) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc2_1 rb') ∨ₛ tailPost (readCallConvRets cc2_1 rb'))) ∗
          tpidrOwn .discarded tp) := by
  intro tp rb cap post tailPost hSpAl hCap
  let base := pl.atomAddr sigaltstackAtom.id
  let spSvc := rb.sp - 16#64
  let envC := envCtx spSvc
  let cfg : Arm64CallCfg := { tlsBase := tp }
  let ab : AllocaId → BitVec 64 := fun _ => spSvc
  let ctxEff : SepProp := effErased ∗ ctx
  have hModeEff : ctxEff ⊢ arm64ModeCtx .erased :=
    Entails.trans (sepConj_elim_left _ _) effErased_to_channels
  have hCodeEff : ctxEff ⊢ CodeAtomLoaded sigaltstackAtom pl :=
    Entails.trans (sepConj_elim_right _ _) hCode
  have hCodeLive : ctx ⊢ CodeAtomLoaded sigaltstackLiveAtom pl :=
    Entails.trans hCode (sigaltstack_codeAtom_live pl)
  let cont : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗
      (post (readCallConvRets cc2_1 rb') ∨ₛ tailPost (readCallConvRets cc2_1 rb'))) ∗
    tpidrOwn .discarded tp
  let onE : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop := fun out _ => onExit out
  let mcfg := mcfgOfBase base 0 sigaltstack_hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (sigaltstack_hints.blocks[b]?.map (·.entryLocs)).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (sigaltstack_hints.blocks[b]?.map (·.spOff)).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (sigaltstack_hints.blocks[b]?.map (·.saved)).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (sigaltstack_hints.blocks[b]?.map (·.retState)).getD .inReg
  let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
  have hRb0 : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState rb _
  have hTp0 : s0.tpidrEl0 = tp := arm64ApplyRegs_tpidr rb _
  have hSp0 : s0.sp = rb.sp := by
    have := congrArg MachineRegs.sp hRb0; simpa [MachineRegs.ofState] using this
  let fs0 : FrameState Arm64Loc :=
    { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
      savedPreserved := Arm64Loc.readMachineRegs rb }
  let StackRem := StackBelow spSvc (cap - 16)
  -- Carve 16 bytes from `StackBelow rb.sp cap`
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  refine Entails.trans
    (Q := StackBelow rb.sp cap ∗
      (ctxEff ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
        wpFnTerm arm64V4Arch .erased envC cfg sigaltstack_l1 ab
          (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
          onE (readCallConvArgs cc2_1 rb)))
    (by dsimp only [ctxEff]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (by omega : 16 ≤ cap))) ?_
  refine Entails.trans
    (Q := ⌜16 ≤ rb.sp.toNat⌝ ∗
      (StackRem ∗ ptsToUninit spSvc 16 ∗ ctxEff ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
        wpFnTerm arm64V4Arch .erased envC cfg sigaltstack_l1 ab
          (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
          onE (readCallConvArgs cc2_1 rb)))
    (by dsimp only [StackRem, spSvc]; sep_perm)
    (pure_sepConj_elim_left fun hSp16 => ?_)
  let jump := wpBlockTerm arm64V4Arch .erased envC cfg sigaltstack_l1 ab
    (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE
  -- Helper: Block 4 (`+0x28..+0x38`: `mov x8, #132; svc #0; bl __syscall_ret; ldp; ret`)
  have hBlk4 : ∀ (vs : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (-16))
          [(.x 1, 0), (.x 0, 1)] ioSavedSpilled16 (.spilled (-8) .w64) vs.reverse tr s ∗
        jump 4 vs ∗ StackRem) ⊢
      arm64L0Machine.wpAtEff onE (base + 40#64) cont := by
    intro vs tr s
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE 4 vs)))) ?_
    simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      arm64V4Arch_emitLeak_erased]
    let st4_0 : Arm64StepState :=
      { locMap := [(.x 1, 0), (.x 0, 1)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let st4_1 : Arm64StepState :=
      { locMap := [(.x 8, 0), (.x 1, 1), (.x 0, 2)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let insnMov8 : _root_.Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 0x84#16 0
    have hChkMov8 : checkArm64AluInsn .erased cc2_1 insnMov8 st4_0
        [.pure (.const .w64 0x84#64) []] = some st4_1 := by rfl
    have hCodeMov8 : ctxEff ⊢ arm64DecodedAt (base + 40#64) insnMov8 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 40))
    refine Entails.trans
      (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st4_0.spOffset)
          st4_0.locMap st4_0.savedMap st4_0.retState vs.reverse tr s ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE
          ([.pure (.const .w64 0x84#64) []] ++ [.call 1 1 [0, 2, 1], .call 0 3 [0]]) vs.reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 4 jump
            (fun rets => |==> post rets) (fun rets => |==> tailPost rets) (.ret [0]) env')) ∗ StackRem)
      (by
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st4_0.spOffset)
            st4_0.locMap st4_0.savedMap st4_0.retState vs.reverse tr s ∗
          (emp ∗ wpOps arm64V4Arch .erased envC cfg fs0.ab onE
            ([.pure (.const .w64 0x84#64) []] ++ [.call 1 1 [0, 2, 1], .call 0 3 [0]]) vs.reverse
            (fun env' => wpTerm arm64V4Arch .erased envC 4 jump
              (fun rets => |==> post rets) (fun rets => |==> tailPost rets) (.ret [0]) env')) ∗ StackRem) ⊢ _
        sep_perm) ?_
    refine wpAtEff_elim_wand_frame (io_arm64_sim_insn_chain
      (checkArm64AluInsn_sound .erased ctxEff cc2_1 (base + 40#64) insnMov8 st4_0 st4_1 _ hChkMov8)
      (cont := fun pc' => StackRem -∗ arm64L0Machine.wpAtEff onE pc' cont)
      (fun s1 env1 tr1 => ?_) hModeEff hCodeMov8)
    rw [show (base + 40#64) + 4#64 = base + 44#64 by bv_omega]
    refine Entails.trans ?_
      (Entails.trans (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
        (wpAtEff_mono (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))
    refine sepImp_intro ?_
    -- Unpack `L1StepRel` at `+0x2c` (`svc #0`)
    unfold L1StepRel
    simp only [arm64L0Machine, FrameState.withSpOffset, FrameState.currentSp, fs0, st4_1, cfg,
      arm64StateOwn, intToBv64, PreservedMap.interp, PreservedMap.entryRes, ioSavedSpilled16,
      retAddrRes, cc2_1, aapcs64CallConv, Arm64Loc.readLoc, Arm64Loc.readMachineRegs,
      MachineRegs.readGpr, MachineRegs.readVReg128]
    -- Extract pure register equalities + spilled x29/x30 + `svc` & `bl` specs
    let rb1 := MachineRegs.ofState s1
    have hSp1Eq : (rb.sp + BitVec.ofInt 64 (-16)) = spSvc := by dsimp only [spSvc]; bv_omega
    have hSp8Eq : (rb.sp + BitVec.ofInt 64 (-8)) = rb.sp - 8#64 := by bv_omega
    rw [hSp1Eq, hSp8Eq]
    -- Unfold `wpOps [.call 1 1 [0, 2, 1], .call 0 3 [0]]`
    simp only [wpOps, wpOp, arm64V4Arch]
    refine Entails.trans
      (Q := ⌜(@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
              [(.x 8, 0), (.x 1, 1), (.x 0, 2)] env1 s1 ∧ s1.sp = spSvc ∧ s1.tpidrEl0 = tp) ∧
            (Arm64Loc.readLoc s1 (.x 19) = .int .w64 rb.x19 ∧
             Arm64Loc.readLoc s1 (.x 20) = .int .w64 rb.x20 ∧
             Arm64Loc.readLoc s1 (.x 21) = .int .w64 rb.x21 ∧
             Arm64Loc.readLoc s1 (.x 22) = .int .w64 rb.x22 ∧
             Arm64Loc.readLoc s1 (.x 23) = .int .w64 rb.x23 ∧
             Arm64Loc.readLoc s1 (.x 24) = .int .w64 rb.x24 ∧
             Arm64Loc.readLoc s1 (.x 25) = .int .w64 rb.x25 ∧
             Arm64Loc.readLoc s1 (.x 26) = .int .w64 rb.x26 ∧
             Arm64Loc.readLoc s1 (.x 27) = .int .w64 rb.x27 ∧
             Arm64Loc.readLoc s1 (.x 28) = .int .w64 rb.x28 ∧
             Arm64Loc.readLoc s1 (.v 8) = .v128 rb.simd.v8 ∧
             Arm64Loc.readLoc s1 (.v 9) = .v128 rb.simd.v9 ∧
             Arm64Loc.readLoc s1 (.v 10) = .v128 rb.simd.v10 ∧
             Arm64Loc.readLoc s1 (.v 11) = .v128 rb.simd.v11 ∧
             Arm64Loc.readLoc s1 (.v 12) = .v128 rb.simd.v12 ∧
             Arm64Loc.readLoc s1 (.v 13) = .v128 rb.simd.v13 ∧
             Arm64Loc.readLoc s1 (.v 14) = .v128 rb.simd.v14 ∧
             Arm64Loc.readLoc s1 (.v 15) = .v128 rb.simd.v15)⌝ ∗
        ((∃ₛ svcSpec : V4CallSpec SepProp, ⌜envC.calls 1 1 svcSpec⌝ ∗
            svcSpec.pre (envGetList env1 [0, 2, 1]) ∗
            (∀ₛ retVals : List Val, svcSpec.post (envGetList env1 [0, 2, 1]) retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0])))) ∗
          (effErased ∗ ctx ∗ regsOwn rb1 ∗ tpidrOwn .discarded s1.tpidrEl0 ∗
            ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            StackRem)))
      ?_ ?_
    · -- Extract `effErased ∗ ctx` from `l1Ctx` and gather all pure equalities
      have hCtxOut : l1Ctx arm64L0Machine .erased ctxEff ⊢ effErased ∗ ctx := by
        simp only [l1Ctx, ctxEff]
        exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hCtxOut)) ?_
      change (((effErased ∗ ctx) ∗
        (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            [(.x 8, 0), (.x 1, 1), (.x 0, 2)] env1 s1 ∧ s1.sp = spSvc ∧ s1.tpidrEl0 = tp⌝ ∗
          (regsOwn rb1 ∗ tpidrOwn .discarded s1.tpidrEl0) ∗
          emp ∗
          (⌜Arm64Loc.readLoc s1 (.x 19) = .int .w64 rb.x19⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 20) = .int .w64 rb.x20⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 21) = .int .w64 rb.x21⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 22) = .int .w64 rb.x22⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 23) = .int .w64 rb.x23⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 24) = .int .w64 rb.x24⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 25) = .int .w64 rb.x25⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 26) = .int .w64 rb.x26⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 27) = .int .w64 rb.x27⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.x 28) = .int .w64 rb.x28⌝ ∗
           ptsTo spSvc .full (leBytes64 rb.x29) ∗
           ⌜Arm64Loc.readLoc s1 (.v 8) = .v128 rb.simd.v8⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 9) = .v128 rb.simd.v9⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 10) = .v128 rb.simd.v10⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 11) = .v128 rb.simd.v11⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 12) = .v128 rb.simd.v12⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 13) = .v128 rb.simd.v13⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 14) = .v128 rb.simd.v14⌝ ∗
           ⌜Arm64Loc.readLoc s1 (.v 15) = .v128 rb.simd.v15⌝ ∗ emp) ∗
          ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30)) ∗
        (∃ₛ svcSpec : V4CallSpec SepProp, ⌜envC.calls 1 1 svcSpec⌝ ∗
          svcSpec.pre (envGetList env1 [0, 2, 1]) ∗
          (∀ₛ retVals : List Val, svcSpec.post (envGetList env1 [0, 2, 1]) retVals -∗
            ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
              retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
              (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0]))))) ∗
        StackRem) ⊢ _
      refine Entails.trans (Q :=
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
            [(.x 8, 0), (.x 1, 1), (.x 0, 2)] env1 s1 ∧ s1.sp = spSvc ∧ s1.tpidrEl0 = tp⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 19) = .int .w64 rb.x19⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 20) = .int .w64 rb.x20⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 21) = .int .w64 rb.x21⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 22) = .int .w64 rb.x22⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 23) = .int .w64 rb.x23⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 24) = .int .w64 rb.x24⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 25) = .int .w64 rb.x25⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 26) = .int .w64 rb.x26⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 27) = .int .w64 rb.x27⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.x 28) = .int .w64 rb.x28⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 8) = .v128 rb.simd.v8⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 9) = .v128 rb.simd.v9⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 10) = .v128 rb.simd.v10⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 11) = .v128 rb.simd.v11⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 12) = .v128 rb.simd.v12⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 13) = .v128 rb.simd.v13⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 14) = .v128 rb.simd.v14⌝ ∗
        ⌜Arm64Loc.readLoc s1 (.v 15) = .v128 rb.simd.v15⌝ ∗
        ((∃ₛ svcSpec : V4CallSpec SepProp, ⌜envC.calls 1 1 svcSpec⌝ ∗
            svcSpec.pre (envGetList env1 [0, 2, 1]) ∗
            (∀ₛ retVals : List Val, svcSpec.post (envGetList env1 [0, 2, 1]) retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0])))) ∗
          (effErased ∗ ctx ∗ regsOwn rb1 ∗ tpidrOwn .discarded s1.tpidrEl0 ∗
            ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            StackRem))) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun h0 =>
        pure_sepConj_elim_left fun h19 => pure_sepConj_elim_left fun h20 =>
        pure_sepConj_elim_left fun h21 => pure_sepConj_elim_left fun h22 =>
        pure_sepConj_elim_left fun h23 => pure_sepConj_elim_left fun h24 =>
        pure_sepConj_elim_left fun h25 => pure_sepConj_elim_left fun h26 =>
        pure_sepConj_elim_left fun h27 => pure_sepConj_elim_left fun h28 =>
        pure_sepConj_elim_left fun hv8 => pure_sepConj_elim_left fun hv9 =>
        pure_sepConj_elim_left fun hv10 => pure_sepConj_elim_left fun hv11 =>
        pure_sepConj_elim_left fun hv12 => pure_sepConj_elim_left fun hv13 =>
        pure_sepConj_elim_left fun hv14 => pure_sepConj_elim_left fun hv15 => ?_
      exact pure_sepConj_intro_left ⟨h0, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
        hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ (Entails.refl _)
    refine pure_sepConj_elim_left fun ⟨⟨hMatch1, hS1Sp, hS1Tp⟩, hPres1⟩ => ?_
    rw [hS1Tp]
    rw [sepExists_sepConj_left]
    apply sepExists_elim; intro svcSpec
    refine Entails.trans
      (Q := ⌜envC.calls 1 1 svcSpec⌝ ∗
        (effErased ∗
          (ctx ∗ regsOwn rb1 ∗ tpidrOwn .discarded tp ∗
            svcSpec.pre (envGetList env1 [0, 2, 1]) ∗
            ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            StackRem ∗
            (∀ₛ retVals : List Val, svcSpec.post (envGetList env1 [0, 2, 1]) retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0]))))))
      (by sep_perm) (pure_sepConj_elim_left fun hSvcCall => ?_)
    have hArgs1 : envGetList env1 [0, 2, 1] =
        [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] := by
      have h8 := hMatch1 .x8 0 (by rfl)
      have h1 := hMatch1 .x1 1 (by rfl)
      have h0 := hMatch1 .x0 2 (by rfl)
      have hr8 : Arm64Loc.readLoc s1 .x8 = .int .w64 rb1.x8 := by
        rw [← Arm64Loc.readMachineRegs_ofState s1]; rfl
      have hr0 : Arm64Loc.readLoc s1 .x0 = .int .w64 rb1.x0 := by
        rw [← Arm64Loc.readMachineRegs_ofState s1]; rfl
      have hr1 : Arm64Loc.readLoc s1 .x1 = .int .w64 rb1.x1 := by
        rw [← Arm64Loc.readMachineRegs_ofState s1]; rfl
      simp only [envGetList, List.map_cons, List.map_nil]
      rw [← h8, ← h0, ← h1, hr8, hr0, hr1]
    rw [hArgs1]
    refine wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp ?_)
    -- Step 1: `+0x2c: svc #0` with `rb1.sp = spSvc`!
    have hWordSvc : ctx ⊢ ⌜(base + 44#64).toNat % 4 = 0⌝ ∗
        codeAt (base + 44#64) (leBytes32 AtomSep.svc0InstrWord) := by
      have hw : word32OfBytesLE sigaltstackAtom.bytes 44 = AtomSep.svc0InstrWord := by decide
      rw [← hw]
      exact Entails.trans hCode (codeAtomLoaded_word_noReloc (atom := sigaltstackAtom) (pl := pl)
        (off := 44) (by decide) (by decide) (by decide) (by decide))
    have hSvcStep := hSvc spSvc svcSpec hSvcCall (base + 44#64) rb1 tp
    refine Reaches.mono_pre
      (P' := ⌜(base + 44#64).toNat % 4 = 0⌝ ∗
        ((ctx ∗ codeAt (base + 44#64) (leBytes32 AtomSep.svc0InstrWord) ∗
          regsOwn rb1 ∗ tpidrOwn .discarded tp ∗
          svcSpec.pre [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1]) ∗
          (ctx ∗ ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            StackRem ∗
            (∀ₛ retVals : List Val, svcSpec.post [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0]))))))
      (by
        have hDup3 : ctx ⊢ ⌜(base + 44#64).toNat % 4 = 0⌝ ∗
            codeAt (base + 44#64) (leBytes32 AtomSep.svc0InstrWord) ∗ ctx ∗ ctx := by
          refine Entails.trans (Entails.of_eq (pers_dup ctx))
            (Entails.trans (sepConj_mono hWordSvc (Entails.of_eq (pers_dup ctx))) ?_)
          sep_perm
        refine Entails.trans (sepConj_mono_left _ hDup3) ?_
        sep_perm)
      (Reaches.pure_left fun hAl44 => ?_)
    refine Reaches.bind (Reaches.frame _ (hSvcStep hAl44 hS1Sp)) fun pc' => ?_
    refine Reaches.mono_pre
      (P' := ⌜pc' = (base + 44#64) + 4#64⌝ ∗
        ((∃ₛ r : BitVec 64, regsOwn { rb1 with x0 := r } ∗
            svcSpec.post [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] [.int .w64 r]) ∗
          (ctx ∗ tpidrOwn .discarded tp ∗ ptsTo spSvc .full (leBytes64 rb.x29) ∗
            ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗ StackRem ∗
            (∀ₛ retVals : List Val, svcSpec.post [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0]))))))
      (by sep_perm) (Reaches.pure_left fun hPc48 => ?_)
    subst hPc48
    rw [show (base + 44#64) + 4#64 = base + 48#64 by bv_omega]
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun r => ?_)
    -- Apply svcSpec wand to obtain `retSpec`
    refine Reaches.mono_pre
      (P' := (∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
          retSpec.pre [.int .w64 r] ∗
          (∀ₛ retVals2 : List Val, retSpec.post [.int .w64 r] retVals2 -∗
            |==> post (envGetList (retVals2.reverse ++ .int .w64 r :: env1) [0]))) ∗
        (ctx ∗ regsOwn { rb1 with x0 := r } ∗ StackRem ∗
          ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
          tpidrOwn .discarded tp))
      ?_ ?_
    · refine Entails.trans
        (Q := (svcSpec.post [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] [.int .w64 r] ∗
            (∀ₛ retVals : List Val, svcSpec.post [.int .w64 rb1.x8, .int .w64 rb1.x0, .int .w64 rb1.x1] retVals -∗
              ∃ₛ retSpec : V4CallSpec SepProp, ⌜envC.calls 0 3 retSpec⌝ ∗
                retSpec.pre (envGetList (retVals.reverse ++ env1) [0]) ∗
                (∀ₛ retVals2 : List Val, retSpec.post (envGetList (retVals.reverse ++ env1) [0]) retVals2 -∗
                  |==> post (envGetList (retVals2.reverse ++ (retVals.reverse ++ env1)) [0])))) ∗
          (ctx ∗ regsOwn { rb1 with x0 := r } ∗ StackRem ∗
            ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            tpidrOwn .discarded tp)) (by sep_perm) ?_
      refine sepConj_mono_left _ ?_
      refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ [.int .w64 r])) ?_
      simp only [List.reverse_singleton, List.singleton_append, envGetList, envGet,
        List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero, Option.getD_some]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_elim (Entails.refl _))
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun retSpec => ?_)
    refine Reaches.mono_pre
      (P' := ⌜envC.calls 0 3 retSpec⌝ ∗
        (ctx ∗ regsOwn { rb1 with x0 := r } ∗ StackRem ∗
          retSpec.pre [.int .w64 r] ∗
          (ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            tpidrOwn .discarded tp ∗
            (∀ₛ retVals2 : List Val, retSpec.post [.int .w64 r] retVals2 -∗
              |==> post (envGetList (retVals2.reverse ++ .int .w64 r :: env1) [0])))))
      (by sep_perm) (Reaches.pure_left fun hRetCall => ?_)
    -- Step 2: `+0x30: bl __syscall_ret` via `step_branchWord_bl`!
    let rBl : RelocSite := { offset := 0x30, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 }
    have hBlWord : ctx ⊢ ∃ₛ wElf : BitVec 32,
        ⌜SingleRelocProp sigaltstackLiveAtom.id pl (base + 48#64) 0x30
            (word32OfBytesLE sigaltstackLiveAtom.bytes 0x30) wElf rBl ∧
          (base + 48#64).toNat % 4 = 0⌝ ∗
        codeAt (base + 48#64) (leBytes32 wElf) :=
      Entails.trans hCodeLive (codeAtomLoaded_word_singleReloc (atom := sigaltstackLiveAtom) (pl := pl)
        (off := 0x30) (r := rBl) (by decide) (by decide) (by decide))
    refine Reaches.mono_pre
      (P' := (∃ₛ wElf : BitVec 32,
          ⌜SingleRelocProp sigaltstackLiveAtom.id pl (base + 48#64) 0x30
              (word32OfBytesLE sigaltstackLiveAtom.bytes 0x30) wElf rBl ∧
            (base + 48#64).toNat % 4 = 0⌝ ∗
          codeAt (base + 48#64) (leBytes32 wElf)) ∗
        (ctx ∗ regsOwn { rb1 with x0 := r } ∗ StackRem ∗
          retSpec.pre [.int .w64 r] ∗
          (ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            tpidrOwn .discarded tp ∗
            (∀ₛ retVals2 : List Val, retSpec.post [.int .w64 r] retVals2 -∗
              |==> post (envGetList (retVals2.reverse ++ .int .w64 r :: env1) [0])))))
      (by
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
          (sepConj_mono_left _ hBlWord))) ?_
        sep_perm) ?_
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun wElf => ?_)
    refine Reaches.mono_pre
      (P' := ⌜SingleRelocProp sigaltstackLiveAtom.id pl (base + 48#64) 0x30
            (word32OfBytesLE sigaltstackLiveAtom.bytes 0x30) wElf rBl ∧
          (base + 48#64).toNat % 4 = 0⌝ ∗
        ((ctx ∗ codeAt (base + 48#64) (leBytes32 wElf)) ∗
          regsOwn { rb1 with x0 := r } ∗ StackRem ∗
          (V4CallSpec.toAbiSpec cc1_1 32 retSpec).pre { { rb1 with x0 := r } with x30 := (base + 48#64) + 4#64 } ∗
          (ptsTo spSvc .full (leBytes64 rb.x29) ∗ ptsTo (rb.sp - 8#64) .full (leBytes64 rb.x30) ∗
            tpidrOwn .discarded tp ∗
            (∀ₛ retVals2 : List Val, retSpec.post [.int .w64 r] retVals2 -∗
              |==> post (envGetList (retVals2.reverse ++ .int .w64 r :: env1) [0])))))
      (by
        have hPreRetEq : (V4CallSpec.toAbiSpec cc1_1 32 retSpec).pre
            { { rb1 with x0 := r } with x30 := (base + 48#64) + 4#64 } =
            retSpec.pre [.int .w64 r] := rfl
        rw [hPreRetEq]
        sep_perm) (Reaches.pure_left fun ⟨hSing, hAl48⟩ => ?_)
    have hSingComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSing
    have hOfInt0 : BitVec.ofInt 64 0 = 0#64 := rfl
    simp only [singleRelocRealizesWord, rBl, LinkPlacement.isUndefWeakTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      sigaltstackLiveAtom, hven_ret, Option.getD_none, hOfInt0, BitVec.add_zero,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingComp
    rcases hSingComp with ⟨hRange, hWElfEq⟩
    subst hWElfEq
    have hSp1Al : ({ rb1 with x0 := r } : MachineRegs).sp.toNat % 16 = 0 := by
      change rb1.sp.toNat % 16 = 0
      rw [show rb1.sp = spSvc from hS1Sp]
      dsimp only [spSvc]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hSp16)]
      change (rb.sp.toNat - 16) % 16 = 0
      omega
    have hRetOkCtx : AbiCallOk onExit (pl.symAddr "__syscall_ret")
        (ctx ∗ codeAt (base + 48#64) (leBytes32 (Arm64.Obj.branchWord
          (word32OfBytesLE sigaltstackLiveAtom.bytes 0x30)
          (base + 48#64) (pl.symAddr "__syscall_ret"))))
        (V4CallSpec.toAbiSpec cc1_1 32 retSpec) .sysv :=
      AbiCallOk.mono_ctx (sepConj_elim_left _ _) (hCallRet spSvc retSpec hRetCall)
    have hSp1Eq' : ({ rb1 with x0 := r } : MachineRegs).sp = spSvc := hS1Sp
    dsimp only [StackRem]
    rw [← hSp1Eq']
    refine AbiCallOk.step_branchWord_bl (w := word32OfBytesLE sigaltstackLiveAtom.bytes 0x30)
      (sepConj_elim_right _ _) hAl48 (by decide) hRange
      hSp1Al (by omega : 32 ≤ cap - 16) hRetOkCtx fun rb2 hCs12 => ?_
    rw [hSp1Eq']
    rw [show (base + 48#64) + 4#64 = base + 52#64 by bv_omega]
    -- Step 3: `+0x34..+0x38` via `sigaltstack_epilogue_reaches`!
    have hSp2 : rb2.sp = rb.sp - 16#64 := by
      have := hCs12.sp_eq; rw [hSp1Eq'] at this; exact this
    have hReadGpr : ∀ (n : Nat) (hn : n < 31) (v : BitVec 64),
        Arm64Loc.readLoc s1 (.x ⟨n, hn⟩) = .int .w64 v →
        rb1.readGpr (BitVec.ofNat 5 n) = v := by
      intro n hn v h
      have h' : Arm64Loc.readMachineRegs rb1 (.x ⟨n, hn⟩) = .int .w64 v := by
        simpa [rb1, Arm64Loc.readMachineRegs_ofState] using h
      simpa [Arm64Loc.readMachineRegs] using h'
    have hReadV : ∀ (n : Nat) (hn : n < 32) (v : BitVec 128),
        Arm64Loc.readLoc s1 (.v ⟨n, hn⟩) = .v128 v →
        (rb1.readVReg128 (BitVec.ofNat 5 n)).truncate 64 = v.truncate 64 := by
      intro n hn v h
      have h' : Arm64Loc.readMachineRegs rb1 (.v ⟨n, hn⟩) = .v128 v := by
        simpa [rb1, Arm64Loc.readMachineRegs_ofState] using h
      have hv : rb1.readVReg128 (BitVec.ofNat 5 n) = v := by
        simpa [Arm64Loc.readMachineRegs] using h'
      rw [hv]
    rcases hPres1 with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
      hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    have hRPost :
        (retSpec.post [.int .w64 r] [.int .w64 rb2.x0] ∗
          (∀ₛ retVals2 : List Val, retSpec.post [.int .w64 r] retVals2 -∗
            |==> post (envGetList (retVals2.reverse ++ .int .w64 r :: env1) [0]))) ⊢
        |==> post [.int .w64 rb2.x0] := by
      refine Entails.trans (sepConj_mono_right _ (sepForall_elim _ [.int .w64 rb2.x0])) ?_
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_elim (Entails.refl _))
    refine Reaches.mono_pre ?_
      (sigaltstack_epilogue_reaches (onExit := onExit) (pl := pl) (ctx := ctx)
        (rb0 := rb) (rb2 := rb2) (cap := cap) (tp := tp)
        (post := post) (tailPost := tailPost)
        hCode hSpAl hCap hSp16 hSp2
        (hCs12.x19_eq.trans (hReadGpr 19 (by omega) _ h19))
        (hCs12.x20_eq.trans (hReadGpr 20 (by omega) _ h20))
        (hCs12.x21_eq.trans (hReadGpr 21 (by omega) _ h21))
        (hCs12.x22_eq.trans (hReadGpr 22 (by omega) _ h22))
        (hCs12.x23_eq.trans (hReadGpr 23 (by omega) _ h23))
        (hCs12.x24_eq.trans (hReadGpr 24 (by omega) _ h24))
        (hCs12.x25_eq.trans (hReadGpr 25 (by omega) _ h25))
        (hCs12.x26_eq.trans (hReadGpr 26 (by omega) _ h26))
        (hCs12.x27_eq.trans (hReadGpr 27 (by omega) _ h27))
        (hCs12.x28_eq.trans (hReadGpr 28 (by omega) _ h28))
        (hCs12.d8_eq.trans (hReadV 8 (by omega) _ hv8))
        (hCs12.d9_eq.trans (hReadV 9 (by omega) _ hv9))
        (hCs12.d10_eq.trans (hReadV 10 (by omega) _ hv10))
        (hCs12.d11_eq.trans (hReadV 11 (by omega) _ hv11))
        (hCs12.d12_eq.trans (hReadV 12 (by omega) _ hv12))
        (hCs12.d13_eq.trans (hReadV 13 (by omega) _ hv13))
        (hCs12.d14_eq.trans (hReadV 14 (by omega) _ hv14))
        (hCs12.d15_eq.trans (hReadV 15 (by omega) _ hv15))
        hRPost)
    have hPostRetEq : (V4CallSpec.toAbiSpec cc1_1 32 retSpec).post
        { { rb1 with x0 := r } with x30 := base + 52#64, sp := rb.sp - 16#64 } rb2 =
        retSpec.post [.int .w64 r] [.int .w64 rb2.x0] := rfl
    dsimp only [StackRem, spSvc]
    rw [hPostRetEq]
    sep_cancel
  -- Helper: dead blocks 5 & 6 (`Term.unreachable` → `False`)
  have hBlkDead : ∀ (b : BlockId) (hb : b = 5 ∨ b = 6) (vs : List Val) (pc : BitVec 64) (P : SepProp),
      (P ∗ jump b vs) ⊢ arm64L0Machine.wpAtEff onE pc cont := by
    intro b hb vs pc P
    refine Entails.trans (sepConj_mono_right _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE b vs)) ?_
    rcases hb with rfl | rfl <;>
      · simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
          arm64V4Arch_emitLeak_erased, wpOps, wpTerm]
        change (P ∗ (emp ∗ ⌜False⌝)) ⊢ _
        exact Entails.trans (by sep_perm : (P ∗ (emp ∗ ⌜False⌝)) ⊢ ⌜False⌝ ∗ P)
          (pure_sepConj_elim_left False.elim)
  let contWand : BitVec 64 → SepProp := fun pc' => StackRem -∗ arm64L0Machine.wpAtEff onE pc' cont
  -- Block 3 (`+0x24`: `tbnz w2, #0, 0x54`)
  have hBlk3 : ∀ (vs : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (-16))
          [(.x 2, 0), (.x 1, 1), (.x 0, 2)] ioSavedSpilled16 (.spilled (-8) .w64) vs.reverse tr s ∗
        jump 3 vs ∗ StackRem) ⊢
      arm64L0Machine.wpAtEff onE (base + 36#64) cont := by
    intro vs tr s
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE 3 vs)))) ?_
    simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      arm64V4Arch_emitLeak_erased]
    let st3 : Arm64StepState :=
      { locMap := [(.x 2, 0), (.x 1, 1), (.x 0, 2)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let insnTbnz0 : _root_.Arm64.Instr := .tbz .W32 true (.gpr 2#5) 0 48#64
    have hCodeTbnz0 : ctxEff ⊢ arm64DecodedAt (base + 36#64) insnTbnz0 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 36))
    have hChk3 : checkArm64Term cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState (base + 36#64)
        insnTbnz0 st3
        [.pure (.const .w64 1#64) [], .pure (.bin .and .w64) [1, 0],
         .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]
        (.condBr 0 6 [] 4 [6, 5]) = true := by
      have h1 : (base + 36#64) + 48#64 = base + 84#64 := by bv_omega
      have h2 : (base + 36#64) + 4#64 = base + 40#64 := by bv_omega
      simp only [checkArm64Term, checkBranchTarget, mcfg, mcfgOfBase, sigaltstack_hints, entryLocs,
        blkSpOff, blkSaved, blkRetState, insnTbnz0, st3, h1, h2, List.map, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, beq_self_eq_true, Bool.true_and]
      decide
    refine Entails.trans (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st3.spOffset)
          st3.locMap st3.savedMap st3.retState vs.reverse tr s ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE
          [.pure (.const .w64 1#64) [], .pure (.bin .and .w64) [1, 0],
           .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]] vs.reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 3 jump
            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
            (.condBr 0 6 [] 4 [6, 5]) env')) ∗ StackRem)
      (by
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st3.spOffset)
            st3.locMap st3.savedMap st3.retState vs.reverse tr s ∗
          (emp ∗ wpOps arm64V4Arch .erased envC cfg fs0.ab onE _ vs.reverse _) ∗ StackRem) ⊢ _
        sep_perm) ?_
    refine wpAtEff_elim_wand_frame (io_arm64_sim_term
      (checkArm64Term_sound .erased ctxEff cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState
        3 (base + 36#64) insnTbnz0 st3 _ _ hChk3)
      (post := fun _ => ⌜False⌝) (tailPost := fun _ => ⌜False⌝)
      (cont := contWand)
      hModeEff hCodeTbnz0
      (fun tgt tgtArgs tgtMb tr' s' hTgt hMb => by
        refine Entails.trans ?_
          (Entails.trans (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
            (wpAtEff_mono (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))
        refine sepImp_intro ?_
        simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hTgt
        rcases hTgt with rfl | rfl
        · exact Entails.trans (by sep_perm)
            (hBlkDead 6 (Or.inr rfl) tgtArgs tgtMb.addr
              (l1Ctx arm64L0Machine .erased ctxEff ∗
                L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (blkSpOff 6))
                  (entryLocs 6) (blkSaved 6) (blkRetState 6) tgtArgs.reverse tr' s' ∗ StackRem))
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk4 tgtArgs tr' s'))
      (fun pc' => io_l1ExitRel_false cfg cc2_1 fs0 pc' (contWand pc')))
  -- Block 2 (`+0x14..+0x20`: `ldr x4, [x0, #16]; mov x3, #0x17ff; cmp x4, x3; b.ls 0x3c`)
  have hBlk2 : ∀ (vs : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (-16))
          [(.x 2, 0), (.x 1, 1), (.x 0, 2)] ioSavedSpilled16 (.spilled (-8) .w64) vs.reverse tr s ∗
        jump 2 vs ∗ StackRem) ⊢
      arm64L0Machine.wpAtEff onE (base + 20#64) cont := by
    intro vs tr s
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE 2 vs)))) ?_
    simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      arm64V4Arch_emitLeak_erased]
    let st2_0 : Arm64StepState :=
      { locMap := [(.x 2, 0), (.x 1, 1), (.x 0, 2)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops2_0 : List Op := [.pure (.const .w64 0x10#64) [], .pure (.bin .add .w64) [3, 0], .load .w64 0]
    let st2_1 : Arm64StepState :=
      { locMap := [(.x 4, 0), (.x 2, 3), (.x 1, 4), (.x 0, 5)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops2_1 : List Op := [.pure (.const .w64 0x17ff#64) []]
    let st2_2 : Arm64StepState :=
      { locMap := [(.x 3, 0), (.x 4, 1), (.x 2, 4), (.x 1, 5), (.x 0, 6)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops2_2 : List Op :=
      [.pure (.bin .sub .w64) [1, 0], .pure (.const .w64 0#64) [],
       .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
       .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5]]
    let st2_3 : Arm64StepState :=
      { locMap := [(.flagV, 0), (.flagC, 1), (.flagZ, 2), (.flagN, 3),
                   (.x 3, 6), (.x 4, 7), (.x 2, 10), (.x 1, 11), (.x 0, 12)],
        spOffset := -16, savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops2_3 : List Op := [.pure .boolNot [2], .pure .boolAnd [2, 0], .pure .boolNot [0]]
    let insn2_0 : _root_.Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 16#64)
    let insn2_1 : _root_.Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0x17ff#16 0
    let insn2_2 : _root_.Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0
    let insn2_3 : _root_.Arm64.Instr := .bCond .LS 28#64
    have hCode2_0 : ctxEff ⊢ arm64DecodedAt (base + 20#64) insn2_0 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 20))
    have hCode2_1 : ctxEff ⊢ arm64DecodedAt (base + 24#64) insn2_1 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 24))
    have hCode2_2 : ctxEff ⊢ arm64DecodedAt (base + 28#64) insn2_2 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 28))
    have hCode2_3 : ctxEff ⊢ arm64DecodedAt (base + 32#64) insn2_3 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 32))
    have hChk2_0 : checkArm64MemInsn .erased cc2_1 (base + 20#64) insn2_0 st2_0 ops2_0 = some st2_1 := by rfl
    have hChk2_1 : checkArm64AluInsn .erased cc2_1 insn2_1 st2_1 ops2_1 = some st2_2 := by rfl
    have hChk2_2 : checkArm64FlagsInsn .erased cc2_1 insn2_2 st2_2 ops2_2 = some st2_3 := by rfl
    have hChk2_3 : checkArm64Term cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState (base + 32#64)
        insn2_3 st2_3 ops2_3 (.condBr 0 5 [] 3 [15, 14, 13]) = true := by
      have h1 : (base + 32#64) + 28#64 = base + 60#64 := by bv_omega
      have h2 : (base + 32#64) + 4#64 = base + 36#64 := by bv_omega
      simp only [checkArm64Term, checkBranchTarget, mcfg, mcfgOfBase, sigaltstack_hints, entryLocs,
        blkSpOff, blkSaved, blkRetState, insn2_3, st2_3, ops2_3, h1, h2, List.map,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        beq_self_eq_true, Bool.true_and]
      decide
    refine Entails.trans (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st2_0.spOffset)
          st2_0.locMap st2_0.savedMap st2_0.retState vs.reverse tr s ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops2_0 ++ (ops2_1 ++ (ops2_2 ++ ops2_3))) vs.reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 2 jump
            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
            (.condBr 0 5 [] 3 [15, 14, 13]) env')) ∗ StackRem)
      (by
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st2_0.spOffset)
            st2_0.locMap st2_0.savedMap st2_0.retState vs.reverse tr s ∗
          (emp ∗ wpOps arm64V4Arch .erased envC cfg fs0.ab onE
            (ops2_0 ++ (ops2_1 ++ (ops2_2 ++ ops2_3))) vs.reverse _) ∗ StackRem) ⊢ _
        sep_perm) ?_
    refine wpAtEff_elim_wand_frame ?_
    refine io_arm64_sim_insn_chain
      (checkArm64MemInsn_sound .erased ctxEff cc2_1 (base + 20#64) insn2_0 st2_0 st2_1 ops2_0 hChk2_0)
      (fun s1 env1 tr1 => ?_) hModeEff hCode2_0
    rw [show (base + 20#64) + 4#64 = base + 24#64 by bv_omega]
    refine io_arm64_sim_insn_chain
      (checkArm64AluInsn_sound .erased ctxEff cc2_1 (base + 24#64) insn2_1 st2_1 st2_2 ops2_1 hChk2_1)
      (fun s2 env2 tr2 => ?_) hModeEff hCode2_1
    rw [show (base + 24#64) + 4#64 = base + 28#64 by bv_omega]
    refine io_arm64_sim_insn_chain
      (checkArm64FlagsInsn_sound .erased ctxEff cc2_1 (base + 28#64) insn2_2 st2_2 st2_3 ops2_2 hChk2_2)
      (fun s3 env3 tr3 => ?_) hModeEff hCode2_2
    rw [show (base + 28#64) + 4#64 = base + 32#64 by bv_omega]
    exact io_arm64_sim_term
      (checkArm64Term_sound .erased ctxEff cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState
        2 (base + 32#64) insn2_3 st2_3 ops2_3 _ hChk2_3)
      (post := fun _ => ⌜False⌝) (tailPost := fun _ => ⌜False⌝)
      (cont := contWand) hModeEff hCode2_3
      (fun tgt tgtArgs tgtMb tr' s' hTgt hMb => by
        refine Entails.trans ?_
          (Entails.trans (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
            (wpAtEff_mono (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))
        refine sepImp_intro ?_
        simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hTgt
        rcases hTgt with rfl | rfl
        · exact Entails.trans (by sep_perm)
            (hBlkDead 5 (Or.inl rfl) tgtArgs tgtMb.addr
              (l1Ctx arm64L0Machine .erased ctxEff ∗
                L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (blkSpOff 5))
                  (entryLocs 5) (blkSaved 5) (blkRetState 5) tgtArgs.reverse tr' s' ∗ StackRem))
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk3 tgtArgs tr' s'))
      (fun pc' => io_l1ExitRel_false cfg cc2_1 fs0 pc' (contWand pc'))
  -- Block 1 (`+0x0c..+0x10`: `ldr w2, [x0, #8]; tbnz w2, #1, 0x24`)
  have hBlk1 : ∀ (vs : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset (-16))
          [(.x 1, 0), (.x 0, 1)] ioSavedSpilled16 (.spilled (-8) .w64) vs.reverse tr s ∗
        jump 1 vs ∗ StackRem) ⊢
      arm64L0Machine.wpAtEff onE (base + 12#64) cont := by
    intro vs tr s
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE 1 vs)))) ?_
    simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      arm64V4Arch_emitLeak_erased]
    let st1_0 : Arm64StepState :=
      { locMap := [(.x 1, 0), (.x 0, 1)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops1_0 : List Op :=
      [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w32 0, .pure (.zext .w32 .w64) [0]]
    let st1_1 : Arm64StepState :=
      { locMap := [(.x 2, 0), (.x 1, 4), (.x 0, 5)], spOffset := -16,
        savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
    let ops1_1 : List Op :=
      [.pure (.const .w64 2#64) [], .pure (.bin .and .w64) [1, 0],
       .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]
    let insn1_0 : _root_.Arm64.Instr := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 0#5) 8#64)
    let insn1_1 : _root_.Arm64.Instr := .tbz .W32 true (.gpr 2#5) 1 20#64
    have hCode1_0 : ctxEff ⊢ arm64DecodedAt (base + 12#64) insn1_0 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 12))
    have hCode1_1 : ctxEff ⊢ arm64DecodedAt (base + 16#64) insn1_1 :=
      Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 16))
    have hChk1_0 : checkArm64MemInsn .erased cc2_1 (base + 12#64) insn1_0 st1_0 ops1_0 = some st1_1 := by rfl
    have hChk1_1 : checkArm64Term cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState (base + 16#64)
        insn1_1 st1_1 ops1_1 (.condBr 0 3 [9, 8, 4] 2 [9, 8, 4]) = true := by
      have h1 : (base + 16#64) + 20#64 = base + 36#64 := by bv_omega
      have h2 : (base + 16#64) + 4#64 = base + 20#64 := by bv_omega
      simp only [checkArm64Term, checkBranchTarget, mcfg, mcfgOfBase, sigaltstack_hints, entryLocs,
        blkSpOff, blkSaved, blkRetState, insn1_1, st1_1, ops1_1, h1, h2, List.map,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        beq_self_eq_true, Bool.true_and]
      decide
    refine Entails.trans (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
        L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st1_0.spOffset)
          st1_0.locMap st1_0.savedMap st1_0.retState vs.reverse tr s ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops1_0 ++ ops1_1) vs.reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 1 jump
            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
            (.condBr 0 3 [9, 8, 4] 2 [9, 8, 4]) env')) ∗ StackRem)
      (by
        change (l1Ctx arm64L0Machine .erased ctxEff ∗
          L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st1_0.spOffset)
            st1_0.locMap st1_0.savedMap st1_0.retState vs.reverse tr s ∗
          (emp ∗ wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops1_0 ++ ops1_1) vs.reverse _) ∗
          StackRem) ⊢ _
        sep_perm) ?_
    refine wpAtEff_elim_wand_frame ?_
    refine io_arm64_sim_insn_chain
      (checkArm64MemInsn_sound .erased ctxEff cc2_1 (base + 12#64) insn1_0 st1_0 st1_1 ops1_0 hChk1_0)
      (fun s1 env1 tr1 => ?_) hModeEff hCode1_0
    rw [show (base + 12#64) + 4#64 = base + 16#64 by bv_omega]
    exact io_arm64_sim_term
      (checkArm64Term_sound .erased ctxEff cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState
        1 (base + 16#64) insn1_1 st1_1 ops1_1 _ hChk1_1)
      (post := fun _ => ⌜False⌝) (tailPost := fun _ => ⌜False⌝)
      (cont := contWand) hModeEff hCode1_1
      (fun tgt tgtArgs tgtMb tr' s' hTgt hMb => by
        refine Entails.trans ?_
          (Entails.trans (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
            (wpAtEff_mono (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))
        refine sepImp_intro ?_
        simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hTgt
        rcases hTgt with rfl | rfl
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk3 tgtArgs tr' s')
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk2 tgtArgs tr' s'))
      (fun pc' => io_l1ExitRel_false cfg cc2_1 fs0 pc' (contWand pc'))
  -- Block 0 (`+0x00..+0x08`: `stp x29, x30, [sp, #-16]!; mov x29, sp; cbz x0, 0x28`)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _
      (wpBlockTerm_elim arm64V4Arch .erased envC cfg sigaltstack_l1 ab
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets) onE 0
        (readCallConvArgs cc2_1 rb))))))) ?_
  simp only [wpBlockStep, sigaltstack_l1, List.getElem?_cons_zero,
    arm64V4Arch_emitLeak_erased]
  let st0_0 : Arm64StepState :=
    { locMap := [(.x 1, 0), (.x 0, 1)], spOffset := 0,
      savedMap := ioSavedInReg, retState := .inReg, spills := [] }
  let st0_1 : Arm64StepState :=
    { locMap := [(.x 1, 0), (.x 0, 1)], spOffset := -16,
      savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
  let ops0_1 : List Op := [.pure (.allocaAddr 0 0) []]
  let st0_2 : Arm64StepState :=
    { locMap := [(.x 29, 0), (.x 1, 1), (.x 0, 2)], spOffset := -16,
      savedMap := ioSavedSpilled16, retState := .spilled (-8) .w64, spills := [] }
  let ops0_2 : List Op := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0]]
  let insn0_0 : _root_.Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
  let insn0_1 : _root_.Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false
  let insn0_2 : _root_.Arm64.Instr := .cbz .W64 false (.gpr 0#5) 32#64
  have hCode0_0 : ctxEff ⊢ arm64DecodedAt base insn0_0 := by
    simpa [base] using Entails.trans hCodeEff
      (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 0))
  have hCode0_1 : ctxEff ⊢ arm64DecodedAt (base + 4#64) insn0_1 :=
    Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 4))
  have hCode0_2 : ctxEff ⊢ arm64DecodedAt (base + 8#64) insn0_2 :=
    Entails.trans hCodeEff (io_codeAtomLoaded_decoded (atom := sigaltstackAtom) (pl := pl) (off := 8))
  have hChk0_0 : checkArm64PrologueStpSpill cc2_1 insn0_0 st0_0 = some (-16, st0_1) := by rfl
  have hChk0_1 : checkArm64MemExtInsn cc2_1 (some (-16)) insn0_1 st0_1 ops0_1 = some st0_2 := by rfl
  have hChk0_2 : checkArm64Term cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState (base + 8#64)
      insn0_2 st0_2 ops0_2 (.condBr 0 4 [4, 3] 1 [4, 3]) = true := by
    have h1 : (base + 8#64) + 32#64 = base + 40#64 := by bv_omega
    have h2 : (base + 8#64) + 4#64 = base + 12#64 := by bv_omega
    simp only [checkArm64Term, checkBranchTarget, mcfg, mcfgOfBase, sigaltstack_hints, entryLocs,
      blkSpOff, blkSaved, blkRetState, insn0_2, st0_2, ops0_2, h1, h2, List.map,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      beq_self_eq_true, Bool.true_and]
    decide
  have hUninitSplit :
      ptsToUninit spSvc 16 ⊢
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
        wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16 : Int) + 8)) 8 := by
    have h1 : ptsToUninit spSvc 16 = (ptsToUninit spSvc 8 ∗ ptsToUninit (spSvc + 8#64) 8) :=
      ptsToUninit_split spSvc 8 8 (by omega)
    rw [h1]
    have ha0 : spSvc = fs0.entrySp + intToBv64 (-16) := by dsimp only [spSvc, fs0, intToBv64]; bv_omega
    have ha1 : spSvc + 8#64 = fs0.entrySp + intToBv64 ((-16 : Int) + 8) := by
      dsimp only [spSvc, fs0, intToBv64]; bv_omega
    rw [ha1, ha0]
    exact sepConj_mono (sepOr_intro_left _ _) (sepOr_intro_left _ _)
  have hEntryRel :
      (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
        L1StepRel arm64L0Machine .erased cfg cc2_1 { fs0 with spOffset := st0_0.spOffset }
          st0_0.locMap st0_0.savedMap st0_0.retState (readCallConvArgs cc2_1 rb).reverse [] s0 := by
    unfold L1StepRel
    have hStOwn : (regsOwn rb ∗ tpidrOwn .discarded tp) = arm64L0Machine.stateOwn s0 := by
      change (regsOwn rb ∗ tpidrOwn .discarded tp) =
        (regsOwn (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)
      rw [hRb0, hTp0]
    have hPres : emp ⊢ PreservedMap.interp arm64L0Machine { fs0 with spOffset := st0_0.spOffset }
        st0_0.savedMap s0 := by
      have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = fs0.savedPreserved l := fun l => by
        dsimp only [fs0]; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0]
      exact PreservedMap.of_preservedMatch arm64L0Machine cc2_1 { fs0 with spOffset := st0_0.spOffset } s0
        (fun l _ _ => hS0Read l)
    have hRet : emp ⊢ retAddrRes arm64L0Machine cc2_1 { fs0 with spOffset := st0_0.spOffset }
        st0_0.retState s0 := by
      unfold retAddrRes
      simp only [st0_0, cc2_1, aapcs64CallConv, arm64L0Machine, Arm64Loc.readLoc, fs0]
      exact pure_intro (by rw [← hRb0]; rfl)
    have hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        st0_0.locMap (readCallConvArgs cc2_1 rb).reverse s0 := by
      intro l v hLook
      have hS0Read : ∀ loc, Arm64Loc.readLoc s0 loc = Arm64Loc.readMachineRegs rb loc := fun loc => by
        rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0]
      simp only [st0_0, LocMap.lookup] at hLook
      split at hLook
      · rename_i hEq
        have hL : l = .x 1 := hEq.symm
        subst hL; injection hLook with hv; subst hv
        exact (hS0Read (.x 1)).symm
      · split at hLook
        · rename_i hEq
          have hL : l = .x 0 := hEq.symm
          subst hL; injection hLook with hv; subst hv
          exact (hS0Read (.x 0)).symm
        · cases hLook
    refine pure_sepConj_intro_left ⟨hMatch, ?_, hTp0⟩ ?_
    · simp only [arm64L0Machine, FrameState.currentSp, fs0, st0_0, intToBv64]; rw [hSp0]; bv_omega
    · rw [← hStOwn]
      refine Entails.trans (by sep_perm : (regsOwn rb ∗ tpidrOwn .discarded tp) ⊢
        (regsOwn rb ∗ tpidrOwn .discarded tp) ∗ emp ∗ emp ∗ emp) ?_
      exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono hPres hRet))
  have hL1Ctx : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff := by
    simp only [l1Ctx, arm64L0Machine_ditCtx_erased]
    exact Entails.trans (SepPersistent.persistent (P := ctxEff))
      (Entails.of_eq (sepConj_emp _).symm)
  have hSpAl0 : (s0.sp &&& 0xf#64) == 0#64 := by
    rw [hSp0, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change rb.sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact hSpAl
  have hStep0 := checkArm64PrologueStpSpill_sound .erased ctxEff cfg cc2_1
    onE base insn0_0 st0_0 st0_1 (-16) fs0 (readCallConvArgs cc2_1 rb).reverse [] s0 hChk0_0 hSpAl0
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt base insn0_0 ∗ emp ∗
      L1StepRel arm64L0Machine .erased cfg cc2_1 { fs0 with spOffset := st0_0.spOffset }
        st0_0.locMap st0_0.savedMap st0_0.retState (readCallConvArgs cc2_1 rb).reverse [] s0 ∗
      wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 (-16)) 8 ∗
      wpWritable arm64V4Arch.logic (fs0.entrySp + intToBv64 ((-16 : Int) + 8)) 8) ∗
      (l1Ctx arm64L0Machine .erased ctxEff ∗ StackRem ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops0_1 ++ ops0_2)
          (readCallConvArgs cc2_1 rb).reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 0 jump
            (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
            (.condBr 0 4 [4, 3] 1 [4, 3]) env')))
    (by
      have hCtx4 : ctxEff ⊢ l1Ctx arm64L0Machine .erased ctxEff ∗
          l1Ctx arm64L0Machine .erased ctxEff ∗
          arm64ModeCtx .erased ∗ arm64DecodedAt base insn0_0 := by
        refine Entails.trans (Entails.of_eq (pers_dup ctxEff)) (sepConj_mono hL1Ctx ?_)
        refine Entails.trans (Entails.of_eq (pers_dup ctxEff)) (sepConj_mono hL1Ctx ?_)
        exact Entails.trans (Entails.of_eq (pers_dup ctxEff)) (sepConj_mono hModeEff hCode0_0)
      change (StackRem ∗ ptsToUninit spSvc 16 ∗ ctxEff ∗ regsOwn rb ∗ tpidrOwn .discarded tp ∗
        (emp ∗ wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops0_1 ++ ops0_2)
          (readCallConvArgs cc2_1 rb).reverse _)) ⊢ _
      refine Entails.trans (Q := StackRem ∗ ptsToUninit spSvc 16 ∗ ctxEff ∗
        (regsOwn rb ∗ tpidrOwn .discarded tp) ∗
        wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops0_1 ++ ops0_2)
          (readCallConvArgs cc2_1 rb).reverse
          (fun env' => wpTerm arm64V4Arch .erased envC 0 jump
            (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
            (.condBr 0 4 [4, 3] 1 [4, 3]) env')) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _)
        (sepConj_mono hUninitSplit (sepConj_mono hCtx4 (sepConj_mono hEntryRel (Entails.refl _))))) ?_
      sep_perm) ?_
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hStep0) (wpAtEff_frame _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  change ((⌜pc' = base + 4#64⌝ ∗ _) ∗ _) ⊢ _
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPc4 => ?_
  subst hPc4
  simp only [sepExists_sepConj_left]
  apply sepExists_elim; intro s01
  apply sepExists_elim; intro tr01
  -- Step `+0x04: mov x29, sp` via `checkArm64MemExtInsn_sound` and `+0x08: cbz` via `checkArm64Term_sound`
  have hStep01 := checkArm64MemExtInsn_sound .erased ctxEff cc2_1 (some (-16)) (base + 4#64)
    insn0_1 st0_1 st0_2 ops0_1 hChk0_1 envC cfg fs0 onE
    (readCallConvArgs cc2_1 rb).reverse tr01 s01
    (fun env' => wpOps arm64V4Arch .erased envC cfg fs0.ab onE ops0_2 env'
      (fun env'' => wpTerm arm64V4Arch .erased envC 0 jump
        (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        (.condBr 0 4 [4, 3] 1 [4, 3]) env''))
    (fun baseOff hEq => by
      injection hEq with hB; subst hB
      dsimp only [fs0, ab, spSvc, intToBv64]; bv_omega)
  refine Entails.trans
    (Q := (l1Ctx arm64L0Machine .erased ctxEff ∗
      L1StepRel arm64L0Machine .erased cfg cc2_1 (fs0.withSpOffset st0_1.spOffset)
        st0_1.locMap st0_1.savedMap st0_1.retState (readCallConvArgs cc2_1 rb).reverse tr01 s01 ∗
      wpOps arm64V4Arch .erased envC cfg fs0.ab onE (ops0_1 ++ ops0_2)
        (readCallConvArgs cc2_1 rb).reverse
        (fun env'' => wpTerm arm64V4Arch .erased envC 0 jump
          (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
          (.condBr 0 4 [4, 3] 1 [4, 3]) env'')) ∗ StackRem)
    (by sep_perm) ?_
  refine wpAtEff_elim_wand_frame ?_
  refine sim_ops_append arm64L0Machine .erased ctxEff envC cfg cc2_1
    (fs0.withSpOffset st0_1.spOffset) (fs0.withSpOffset st0_2.spOffset) rfl
    onE (base + 4#64) ((base + 4#64) + 4#64)
    st0_1.locMap st0_2.locMap st0_1.savedMap st0_2.savedMap st0_1.retState st0_2.retState
    ops0_1 ops0_2 (readCallConvArgs cc2_1 rb).reverse tr01 s01
    (fun env'' => wpTerm arm64V4Arch .erased envC 0 jump
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (.condBr 0 4 [4, 3] 1 [4, 3]) env'') contWand ?_ (fun s02 env02 tr02 => ?_)
  · ipm enter as [hCtx, hRel, hWp]
    ipm have [hCtx1, hM] consuming hCtx by io_l1Ctx_dup_extract hModeEff
    ipm have [hCtx2, hD] consuming hCtx1 by io_l1Ctx_dup_extract hCode0_1
    ipm goal apply by hStep01
    ipm frame!
    ipm exit
    exact sepConj_elim_right _ _
  · rw [show (base + 4#64) + 4#64 = base + 8#64 by bv_omega]
    exact io_arm64_sim_term
      (checkArm64Term_sound .erased ctxEff cc2_1 mcfg entryLocs blkSpOff blkSaved blkRetState
        0 (base + 8#64) insn0_2 st0_2 ops0_2 _ hChk0_2)
      (post := fun _ => ⌜False⌝) (tailPost := fun _ => ⌜False⌝)
      (cont := contWand) hModeEff hCode0_2
      (fun tgt tgtArgs tgtMb tr' s' hTgt hMb => by
        refine Entails.trans ?_
          (Entails.trans (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
            (wpAtEff_mono (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact Entails.refl _)))
        refine sepImp_intro ?_
        simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hTgt
        rcases hTgt with rfl | rfl
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk4 tgtArgs tr' s')
        · simp only [mcfg, mcfgOfBase, sigaltstack_hints, List.getElem?_map,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hMb
          subst hMb
          exact Entails.trans (by sep_perm) (hBlk1 tgtArgs tr' s'))
      (fun pc' => io_l1ExitRel_false cfg cc2_1 fs0 pc' (contWand pc'))

public section

/-- SP-aware placement-generic V4 lowering theorem (L0 → L1 → L2) for `sigaltstackAtom`
    (`stackNeed := 48`), exposing `rb.sp = rb0.sp - 16#64` to the `SVC #0` `SYS_sigaltstack`
    handler at `+0x2c`. -/
theorem sigaltstack_lower_l2_sp {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : BitVec 64 → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded sigaltstackAtom pl)
    (hven_ret : pl.veneerAt sigaltstackAtom.id 0x30 = none)
    (hCallRet : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 0 3 spec →
      AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
        (V4CallSpec.toAbiSpec cc1_1 32 spec) .sysv)
    (hSvc : ∀ (spSvc : BitVec 64) (spec : V4CallSpec SepProp),
      (envCtx spSvc).calls 1 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
        pc0.toNat % 4 = 0 →
        rb.sp = spSvc →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post [.int .w64 rb.x8, .int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 r])) :
    ∀ (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → 48 ≤ cap →
      Reaches onExit (pl.atomAddr sigaltstackAtom.id)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          wpFnTerm arm64V4Arch .erased (envCtx (rb.sp - 16#64)) { tlsBase := tp }
            sigaltstack_l2 (fun _ => rb.sp - 16#64)
            (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc2_1 rb)) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc2_1 rb') ∨ₛ tailPost (readCallConvRets cc2_1 rb'))) ∗
          tpidrOwn .discarded tp) := by
  intro tp rb cap post tailPost hSpAl hCap
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      sigaltstack_l2 sigaltstack_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      sigaltstack_l1 sigaltstack_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      sigaltstack_cert2
  have hL1 := sigaltstack_lower_l1_sp pl ctx envCtx hCode hven_ret hCallRet hSvc
    tp rb cap post tailPost hSpAl hCap
  refine Reaches.mono_pre ?_ hL1
  have hLift := hRef (envCtx (rb.sp - 16#64)) { tlsBase := tp } (fun _ => rb.sp - 16#64)
    (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
    (fun out _ => onExit out) (readCallConvArgs cc2_1 rb)
  refine Entails.trans
    (Q := ((□ ctx) ∗ wpFnTerm arm64V4Arch .erased (envCtx (rb.sp - 16#64)) { tlsBase := tp }
        sigaltstack_l2 (fun _ => rb.sp - 16#64)
        (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc2_1 rb)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp))
    (by
      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
        (Entails.trans (Entails.of_eq (pers_dup ctx))
          (sepConj_mono_left _ (SepPersistent.persistent (P := ctx)))))) ?_
      sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hLift) ?_
  sep_perm

end -- public section

end VerifiedLibraries.MuslRust.V4
